import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 603` Hermite Multiplier (`gamma = 2107244 / 10000 = 210.724400`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x4 -> 170x2 -> 171x4 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `179534579` (`gamma_exact = 210.723617 <= 210.724400`).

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
def W14_GAMMA_NUM : Nat := 2107244
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 2 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1520584576, 3036117376, 4546598400, 6052027648, 7552405120, 9047730816, 10538004736, 12023226880, 13503397248,
  14978515840, 16448582656, 17913597696, 19373560960, 20828472448, 22278332160, 23723140096, 25162896256, 26597600640, 28027253248,
  29451854080, 30871403136, 32285900416, 33695345920, 35099739648, 36499081600, 37893371776, 39282610176, 40666796800, 42045931648,
  43420014720, 44789046016, 46153025536, 47511953280, 48865829248, 50214653440, 51558425856, 52897146496, 54230815360, 55559432448,
  56882997760, 58201511296, 59514973056, 60823383040, 62126741248, 63425047680, 64718302336, 66006505216, 67289656320, 68567755648,
  69840803200, 71108798976, 72371742976, 73629635200, 74882475648, 76130264320, 77373001216, 78610686336, 79843319680, 81070901248,
  82293431040, 83510909056, 84723335296, 85930709760, 87133032448, 88330303360, 89522522496, 90709689856, 91891805440, 93068869248,
  94240881280, 95407841536, 96569750016, 97726606720, 98878411648, 100025164800, 101166866176, 102303515776, 103435113600, 104561659648,
  105683153920, 106799596416, 107910987136, 109017326080, 110118613248, 111214848640, 112306032256, 113392164096, 114473244160, 115549272448,
  116620248960, 117686173696, 118747046656, 119802867840, 120853637248, 121899354880, 122940020736, 123975634816, 125006197120, 126031707648,
  127052166400, 128067573376, 129077928576, 130083232000, 131083483648, 132078683520, 133068831616, 134053927936, 135033972480, 136008965248,
  136978906240, 137943795456, 138903632896, 139858418560, 140808152448, 141752834560, 142692464896, 143627043456, 144556570240, 145481045248,
  146400468480, 147314839936, 148224159616, 149128427520, 150027643648, 150921808000, 151810920576, 152694981376, 153573990400, 154447947648,
  155316853120, 156180706816, 157039508736, 157893258880, 158741957248, 159585603840, 160424198656, 161257741696, 162086232960, 162909672448,
  163728060160, 164541396096, 165349680256, 166152912640, 166951093248, 167744222080, 168532299136, 169315324416, 170093297920, 170866219648,
  171634089600, 172396907776, 173154674176, 173907388800, 174655051648, 175397662720, 176135222016, 176867729536, 177595185280, 178317589248,
  179034941440, 179747241856, 180454490496, 181156687360, 181853832448, 182545925760, 183232967296, 183914957056, 184591895040, 185263781248,
  185930615680, 186592398336, 187249129216, 187900808320, 188547435648, 189189011200, 189825534976, 190457006976, 191083427200, 191704795648,
  192321112320, 192932377216, 193538590336, 194139751680, 194735861248, 195326919040, 195912925056, 196493879296, 197069781760, 197640632448,
  198206431360, 198767178496, 199322873856, 199873517440, 200419109248, 200959649280, 201495137536, 202025574016, 202550958720, 203071291648,
  203586572800, 204096802176, 204601979776, 205102105600, 205597179648, 206087201920, 206572172416, 207052091136, 207526958080, 207996773248,
  208461536640, 208921248256, 209375908096, 209825516160, 210270072448, 210709576960, 211144029696, 211573430656, 211997779840, 212417077248,
  212831322880, 213240516736, 213644658816, 214043749120, 214437787648, 214826774400, 215210709376, 215589592576, 215963424000, 216332203648,
  216695931520, 217054607616, 217408231936, 217756804480, 218100325248, 218438794240, 218772211456, 219100576896, 219423890560, 219742152448,
  220055362560, 220363520896, 220666627456, 220964682240, 221257685248, 221545636480, 221828535936, 222106383616, 222379179520, 222646923648,
  222909616000, 223167256576, 223419845376, 223667382400, 223909867648, 224147301120, 224379682816, 224607012736, 224829290880, 225046517248,
  225258691840, 225465814656, 225667885696, 225864904960, 226056872448, 226243788160, 226425652096, 226602464256, 226774224640, 226940933248,
  227102590080, 227259195136, 227410748416, 227557249920, 227698699648, 227835097600, 227966443776, 228092738176, 228213980800, 228330171648,
  228441310720, 228547398016, 228648433536, 228744417280, 228835349248, 228921229440, 229002057856, 229077834496, 229148559360, 229214232448,
  229274853760, 229330423296, 229380941056, 229426407040, 229466821248, 229502183680, 229532494336, 229557753216, 229577960320, 229593115648,
  229603219200, 229608270976, 229608270976, 229603219200, 229593115648, 229577960320, 229557753216, 229532494336, 229502183680, 229466821248,
  229426407040, 229380941056, 229330423296, 229274853760, 229214232448, 229148559360, 229077834496, 229002057856, 228921229440, 228835349248,
  228744417280, 228648433536, 228547398016, 228441310720, 228330171648, 228213980800, 228092738176, 227966443776, 227835097600, 227698699648,
  227557249920, 227410748416, 227259195136, 227102590080, 226940933248, 226774224640, 226602464256, 226425652096, 226243788160, 226056872448,
  225864904960, 225667885696, 225465814656, 225258691840, 225046517248, 224829290880, 224607012736, 224379682816, 224147301120, 223909867648,
  223667382400, 223419845376, 223167256576, 222909616000, 222646923648, 222379179520, 222106383616, 221828535936, 221545636480, 221257685248,
  220964682240, 220666627456, 220363520896, 220055362560, 219742152448, 219423890560, 219100576896, 218772211456, 218438794240, 218100325248,
  217756804480, 217408231936, 217054607616, 216695931520, 216332203648, 215963424000, 215589592576, 215210709376, 214826774400, 214437787648,
  214043749120, 213644658816, 213240516736, 212831322880, 212417077248, 211997779840, 211573430656, 211144029696, 210709576960, 210270072448,
  209825516160, 209375908096, 208921248256, 208461536640, 207996773248, 207526958080, 207052091136, 206572172416, 206087201920, 205597179648,
  205102105600, 204601979776, 204096802176, 203586572800, 203071291648, 202550958720, 202025574016, 201495137536, 200959649280, 200419109248,
  199873517440, 199322873856, 198767178496, 198206431360, 197640632448, 197069781760, 196493879296, 195912925056, 195326919040, 194735861248,
  194139751680, 193538590336, 192932377216, 192321112320, 191704795648, 191083427200, 190457006976, 189825534976, 189189011200, 188547435648,
  187900808320, 187249129216, 186592398336, 185930615680, 185263781248, 184591895040, 183914957056, 183232967296, 182545925760, 181853832448,
  181156687360, 180454490496, 179747241856, 179034941440, 178317589248, 177595185280, 176867729536, 176135222016, 175397662720, 174655051648,
  173907388800, 173154674176, 172396907776, 171634089600, 170866219648, 170093297920, 169315324416, 168532299136, 167744222080, 166951093248,
  166152912640, 165349680256, 164541396096, 163728060160, 162909672448, 162086232960, 161257741696, 160424198656, 159585603840, 158741957248,
  157893258880, 157039508736, 156180706816, 155316853120, 154447947648, 153573990400, 152694981376, 151810920576, 150921808000, 150027643648,
  149128427520, 148224159616, 147314839936, 146400468480, 145481045248, 144556570240, 143627043456, 142692464896, 141752834560, 140808152448,
  139858418560, 138903632896, 137943795456, 136978906240, 136008965248, 135033972480, 134053927936, 133068831616, 132078683520, 131083483648,
  130083232000, 129077928576, 128067573376, 127052166400, 126031707648, 125006197120, 123975634816, 122940020736, 121899354880, 120853637248,
  119802867840, 118747046656, 117686173696, 116620248960, 115549272448, 114473244160, 113392164096, 112306032256, 111214848640, 110118613248,
  109017326080, 107910987136, 106799596416, 105683153920, 104561659648, 103435113600, 102303515776, 101166866176, 100025164800, 98878411648,
  97726606720, 96569750016, 95407841536, 94240881280, 93068869248, 91891805440, 90709689856, 89522522496, 88330303360, 87133032448,
  85930709760, 84723335296, 83510909056, 82293431040, 81070901248, 79843319680, 78610686336, 77373001216, 76130264320, 74882475648,
  73629635200, 72371742976, 71108798976, 69840803200, 68567755648, 67289656320, 66006505216, 64718302336, 63425047680, 62126741248,
  60823383040, 59514973056, 58201511296, 56882997760, 55559432448, 54230815360, 52897146496, 51558425856, 50214653440, 48865829248,
  47511953280, 46153025536, 44789046016, 43420014720, 42045931648, 40666796800, 39282610176, 37893371776, 36499081600, 35099739648,
  33695345920, 32285900416, 30871403136, 29451854080, 28027253248, 26597600640, 25162896256, 23723140096, 22278332160, 20828472448,
  19373560960, 17913597696, 16448582656, 14978515840, 13503397248, 12023226880, 10538004736, 9047730816, 7552405120, 6052027648,
  4546598400, 3036117376, 1520584576, 0]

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
[0, 217517740, 434315926, 650394556, 865753626, 1080393134, 1294313077, 1507513452, 1719994258, 1931755492,
  2142797153, 2353119238, 2562721746, 2771604676, 2979768026, 3187211795, 3393935983, 3599940589, 3805225612, 4009791053,
  4213636911, 4416763188, 4619169883, 4820856998, 5021824534, 5222072492, 5421600874, 5620409682, 5818498918, 6015868585,
  6212518685, 6408449222, 6603660199, 6798151620, 6991923489, 7184975810, 7377308587, 7568921825, 7759815529, 7949989705,
  8139444358, 8328179494, 8516195119, 8703491239, 8890067861, 9075924991, 9261062636, 9445480804, 9629179502, 9812158737,
  9994418516, 10175958848, 10356779740, 10536881200, 10716263236, 10894925857, 11072869070, 11250092883, 11426597305, 11602382343,
  11777448006, 11951794301, 12125421236, 12298328819, 12470517057, 12641985957, 12812735526, 12982765771, 13152076697, 13320668311,
  13488540618, 13655693623, 13822127330, 13987841744, 14152836867, 14317112702, 14480669250, 14643506512, 14805624488, 14967023177,
  15127702577, 15287662685, 15446903496, 15605425005, 15763227205, 15920310086, 16076673639, 16232317852, 16387242710, 16541448199,
  16694934303, 16847701004, 16999748283, 17151076120, 17301684496, 17451573390, 17600742780, 17749192644, 17896922960, 18043933706,
  18190224859, 18335796397, 18480648297, 18624780537, 18768193096, 18910885952, 19052859083, 19194112469, 19334646090, 19474459927,
  19613553961, 19751928174, 19889582550, 20026517072, 20162731726, 20298226497, 20433001372, 20567056340, 20700391389, 20833006511,
  20964901697, 21096076940, 21226532234, 21356267575, 21485282959, 21613578385, 21741153853, 21868009364, 21994144920, 22119560526,
  22244256187, 22368231910, 22491487704, 22614023579, 22735839547, 22856935621, 22977311815, 23096968146, 23215904631, 23334121290,
  23451618143, 23568395211, 23684452518, 23799790089, 23914407949, 24028306126, 24141484648, 24253943544, 24365682845, 24476702582,
  24587002788, 24696583497, 24805444743, 24913586561, 25021008987, 25127712059, 25233695813, 25338960288, 25443505523, 25547331556,
  25650438427, 25752826175, 25854494841, 25955444464, 26055675084, 26155186741, 26253979475, 26352053324, 26449408328, 26546044526,
  26641961955, 26737160652, 26831640653, 26925401994, 27018444708, 27110768829, 27202374388, 27293261415, 27383429939, 27472879986,
  27561611580, 27649624744, 27736919498, 27823495860, 27909353845, 27994493465, 28078914729, 28162617643, 28245602210, 28327868429,
  28409416295, 28490245798, 28570356926, 28649749661, 28728423980, 28806379855, 28883617254, 28960136137, 29035936460, 29111018171,
  29185381213, 29259025521, 29331951023, 29404157639, 29475645280, 29546413850, 29616463242, 29685793341, 29754404020, 29822295141,
  29889466556, 29955918104, 30021649610, 30086660885, 30150951725, 30214521910, 30277371202, 30339499380, 30400906242, 30461591604,
  30521555297, 30580797169, 30639317083, 30697114924, 30754190586, 30810543978, 30866175024, 30921083661, 30975269842, 31028733531,
  31081474705, 31133493355, 31184789483, 31235363103, 31285214239, 31334342928, 31382749216, 31430433160, 31477394827, 31523634292,
  31569151640, 31613946965, 31658020369, 31701371962, 31744001862, 31785910193, 31827097087, 31867562682, 31907307123, 31946330560,
  31984633150, 32022215053, 32059076435, 32095217466, 32130638320, 32165339175, 32199320213, 32232581624, 32265123609, 32296946372,
  32328050117, 32358435051, 32388101378, 32417049306, 32445279040, 32472790785, 32499584751, 32525661146, 32551020176, 32575662045,
  32599586953, 32622795098, 32645286674, 32667061873, 32688120882, 32708463885, 32728091059, 32747002578, 32765198609, 32782679315,
  32799444853, 32815495372, 32830831018, 32845451930, 32859358239, 32872550068, 32885027530, 32896790730, 32907839762, 32918174712,
  32927795654, 32936702650, 32944895753, 32952375002, 32959140425, 32965192036, 32970529836, 32975153813, 32979063941, 32982260178,
  32984742465, 32986510729, 32987564878, 32987904803, 32987530377, 32986441454, 32984637868, 32982119434, 32978885944, 32974937169,
  32970272857, 32964892733, 32958796497, 32951983823, 32944454359, 32936207726, 32927243515, 32917561289, 32907160579, 32896040886,
  32884201675, 32871642377, 32858362386, 32844361057, 32829637706, 32814191605, 32798021984, 32781128025, 32763508863, 32745163582,
  32726091210, 32706290718, 32685761018, 32664500956, 32642509309, 32619784781, 32596325998, 32572131501, 32547199738, 32521529059,
  32495117702, 32467963786, 32440065293, 32411420055, 32382025727, 32351879754, 32320984259, 32289341410, 32256953256, 32223821682,
  32189948621, 32155335969, 32119986305, 32083900848, 32047081423, 32009529821, 31971247793, 31932237054, 31892499281, 31852036114,
  31810849156, 31768939927, 31726309955, 31682960730, 31638893704, 31594110292, 31548611871, 31502399732, 31455475175, 31407839463,
  31359493821, 31310439434, 31260677399, 31210208824, 31159034778, 31107156291, 31054574353, 31001289915, 30947303888, 30892617141,
  30837230452, 30781144610, 30724360363, 30666878420, 30608699445, 30549824063, 30490253531, 30429989622, 30369032700, 30307383202,
  30245041403, 30182007536, 30118281906, 30053864654, 29988755875, 29922956349, 29856466072, 29789284992, 29721413009, 29652849975,
  29583595692, 29513649913, 29443012470, 29371683013, 29299661139, 29226946391, 29153538397, 29079436591, 29004640352, 28929149144,
  28852962230, 28776079256, 28698499510, 28620222069, 28541245948, 28461570097, 28381193402, 28300114842, 28218333168, 28135847059,
  28052655125, 27968755903, 27884148027, 27798829881, 27712799769, 27626055915, 27538596725, 27450420391, 27361524618, 27271907438,
  27181566697, 27090499971, 26998705054, 26906179293, 26812920329, 26718925249, 26624191325, 26528715628, 26432495092, 26335526553,
  26237806683, 26139331985, 26040098843, 25940103487, 25839341987, 25737810261, 25635504011, 25532418939, 25428550357, 25323893366,
  25218442847, 25112193446, 25005139556, 24897275308, 24788594542, 24679090796, 24568757279, 24457586933, 24345572202, 24232705111,
  24118977233, 24004379639, 23888902848, 23772536772, 23655270643, 23537092963, 23417991314, 23297952289, 23176961339, 23055002566,
  22932058484, 22808109652, 22683134226, 22557107295, 22429999163, 22302415382, 22174363875, 22045831263, 21916798562, 21787273713,
  21657253835, 21526829624, 21395826779, 21264325587, 21132323035, 20999816071, 20866801600, 20733276483, 20599237538, 20464681540,
  20329599313, 20193993445, 20057860568, 19921197264, 19784000066, 19646265455, 19507983668, 19369157278, 19229782604, 19089855920,
  18949373418, 18808324775, 18666712552, 18524532783, 18381781414, 18238454336, 18094547374, 17950056284, 17804976751, 17659297460,
  17513020884, 17366142485, 17218657644, 17070561661, 16921849755, 16772604832, 16622895270, 16472539731, 16321547827, 16169899279,
  16017588587, 15864625537, 15710989042, 15556673309, 15401767454, 15246170285, 15089875621, 14932877186, 14775168542, 14616743134,
  14457594285, 14297732292, 14137132992, 13975789264, 13813693792, 13650857131, 13487253600, 13322875410, 13157733269, 12991800239,
  12825125513, 12657662232, 12489382140, 12320276232, 12150335230, 11979549638, 11807930566, 11635447103, 11462088967, 11287845618,
  11112706175, 10936681950, 10759738929, 10581865255, 10403048740, 10223311126, 10042623263, 9860919768, 9678241189, 9494561054,
  9309842248, 9124110630, 8937306040, 8749463902, 8560509821, 8370464998, 8179300641, 7986995927, 7793534946, 7598893425,
  7403045887, 7205973435, 7007652434, 6808058384, 6607167561, 6404947654, 6201394627, 5996453149, 5790091391, 5582275795,
  5372970627, 5162137692, 4949737210, 4735725627, 4520057516, 4302683539, 4083562250, 3862621785, 3639800346, 3415030904,
  3188239938, 2959346757, 2728262937, 2494889916, 2259122134, 2020828496, 1779868037, 1536078655, 1289270764, 1039221843,
  785660232, 528254153, 266583139, 0]

private def eVec130 : List Nat :=
[0, 7266432, 14515214, 21746183, 28959176, 36154032, 43330589, 50488689, 57628171, 64748878,
  71850653, 78933339, 85996781, 93040825, 100065317, 107070105, 114055037, 121019963, 127964733, 134889198,
  141793210, 148676623, 155539291, 162381068, 169201810, 176001375, 182779620, 189536405, 196271588, 202985032,
  209676596, 216346145, 222993541, 229618650, 236221337, 242801468, 249358911, 255893535, 262405208, 268893802,
  275359187, 281801236, 288219823, 294614821, 300986105, 307333553, 313657041, 319956448, 326231652, 332482534,
  338708975, 344910857, 351088063, 357240478, 363367985, 369470472, 375547825, 381599932, 387626682, 393627966,
  399603673, 405553696, 411477928, 417376262, 423248594, 429094819, 434914834, 440708537, 446475826, 452216601,
  457930763, 463618213, 469278854, 474912590, 480519325, 486098965, 491651416, 497176586, 502674382, 508144716,
  513587495, 519002634, 524390042, 529749634, 535081324, 540385028, 545660660, 550908138, 556127381, 561318307,
  566480836, 571614890, 576720389, 581797258, 586845419, 591864799, 596855322, 601816915, 606749508, 611653027,
  616527404, 621372569, 626188454, 630974992, 635732118, 640459765, 645157870, 649826371, 654465205, 659074311,
  663653629, 668203101, 672722668, 677212274, 681671863, 686101380, 690500772, 694869986, 699208970, 703517673,
  707796046, 712044040, 716261608, 720448703, 724605279, 728731292, 732826699, 736891457, 740925524, 744928861,
  748901427, 752843184, 756754095, 760634123, 764483232, 768301389, 772088560, 775844713, 779569815, 783263837,
  786926749, 790558523, 794159130, 797728545, 801266742, 804773696, 808249383, 811693781, 815106869, 818488624,
  821839028, 825158061, 828445707, 831701946, 834926764, 838120145, 841282076, 844412542, 847511531, 850579033,
  853615035, 856619529, 859592506, 862533957, 865443877, 868322258, 871169096, 873984385, 876768124, 879520308,
  882240936, 884930008, 887587523, 890213481, 892807885, 895370737, 897902041, 900401799, 902870018, 905306702,
  907711859, 910085496, 912427620, 914738242, 917017369, 919265014, 921481187, 923665900, 925819165, 927940998,
  930031411, 932090420, 934118041, 936114290, 938079185, 940012742, 941914982, 943785924, 945625587, 947433993,
  949211163, 950957119, 952671884, 954355482, 956007937, 957629274, 959219518, 960778697, 962306836, 963803963,
  965270107, 966705296, 968109560, 969482929, 970825434, 972137106, 973417976, 974668079, 975887448, 977076120,
  978234132, 979361522, 980458330, 981524596, 982560363, 983565674, 984540573, 985485105, 986399317, 987283257,
  988136973, 988960515, 989753933, 990517280, 991250608, 991953971, 992627423, 993271020, 993884819, 994468877,
  995023251, 995548002, 996043189, 996508873, 996945116, 997351980, 997729528, 998077824, 998396933, 998686921,
  998947853, 999179796, 999382818, 999556988, 999702374, 999819045, 999907072, 999966526, 999997478, 1000000000,
  999974165, 999920045, 999837715, 999727248, 999588720, 999422206, 999227781, 999005522, 998755505, 998477809,
  998172509, 997839685, 997479416, 997091779, 996676855, 996234723, 995765463, 995269156, 994745883, 994195725,
  993618764, 993015081, 992384759, 991727880, 991044528, 990334785, 989598735, 988836462, 988048049, 987233582,
  986393144, 985526820, 984634696, 983716856, 982773386, 981804372, 980809899, 979790053, 978744921, 977674589,
  976579144, 975458672, 974313261, 973142996, 971947966, 970728258, 969483958, 968215155, 966921937, 965604390,
  964262603, 962896664, 961506660, 960092680, 958654812, 957193144, 955707765, 954198762, 952666224, 951110239,
  949530897, 947928284, 946302490, 944653604, 942981713, 941286907, 939569273, 937828900, 936065877, 934280293,
  932472235, 930641792, 928789052, 926914105, 925017037, 923097938, 921156896, 919193998, 917209333, 915202989,
  913175055, 911125617, 909054764, 906962583, 904849162, 902714589, 900559027, 898382636, 896185578, 893968011,
  891730092, 889471979, 887193827, 884895790, 882578020, 880240671, 877883891, 875507831, 873112639, 870698463,
  868265448, 865813738, 863343479, 860854813, 858347880, 855822823, 853279779, 850718889, 848140288, 845544113,
  842930499, 840299580, 837651491, 834986361, 832304324, 829605508, 826890043, 824158056, 821409676, 818645028,
  815864236, 813067427, 810254721, 807426243, 804582113, 801722451, 798847378, 795957011, 793051468, 790130866,
  787195321, 784244948, 781279861, 778300173, 775305996, 772297442, 769274621, 766237643, 763186618, 760121652,
  757042854, 753950330, 750844184, 747724523, 744591450, 741445068, 738285480, 735112787, 731927090, 728728489,
  725517083, 722292971, 719056251, 715807019, 712545372, 709271405, 705985213, 702686890, 699376529, 696054224,
  692720065, 689374144, 686016552, 682647378, 679266712, 675874641, 672471254, 669056637, 665630877, 662194060,
  658746271, 655287594, 651818112, 648337910, 644847069, 641345671, 637833798, 634311530, 630778947, 627236128,
  623683153, 620120098, 616547043, 612964063, 609371235, 605768635, 602156338, 598534418, 594902950, 591262007,
  587611662, 583951987, 580283055, 576604935, 572917699, 569221418, 565516159, 561801994, 558078990, 554347215,
  550606736, 546857621, 543099936, 539333747, 535559119, 531776118, 527984807, 524185251, 520377513, 516561656,
  512737742, 508905833, 505065992, 501218278, 497362753, 493507228, 489651703, 485796178, 481940653, 478085128,
  474229603, 470374078, 466518553, 462663028, 458807503, 454951978, 451096453, 447240928, 443385403, 439529878,
  435674353, 431818828, 427963303, 424107778, 420252253, 416396728, 412541203, 408685678, 404830153, 400974628,
  397119103, 393263578, 389408053, 385552528, 381697003, 377841478, 373985953, 370130428, 366274903, 362419378,
  358563853, 354708328, 350852803, 346997278, 343141753, 339286228, 335430703, 331575178, 327719653, 323864128,
  320008603, 316153078, 312297553, 308442028, 304586503, 300730978, 296875453, 293019928, 289164403, 285308878,
  281453353, 277597828, 273742303, 269886778, 266031253, 262175728, 258320203, 254464678, 250609153, 246753628,
  242898103, 239042578, 235187053, 231331528, 227476003, 223620478, 219764953, 215909428, 212053903, 208198378,
  204342853, 200487328, 196631803, 192776278, 188920753, 185065228, 181209703, 177354178, 173498653, 169643128,
  165787603, 161932078, 158076553, 154221028, 150365503, 146509978, 142654453, 138798928, 134943403, 131087878,
  127232353, 123376828, 119521303, 115665778, 111810253, 107954728, 104099202, 100243676, 96388150, 92532624,
  88677098, 84821572, 80966046, 77110520, 73254994, 69399468, 65543942, 61688416, 57832890, 53977364,
  50121838, 46266312, 42410786, 38555260, 34699734, 30844208, 26988682, 23133156, 19277630, 15422104,
  11566578, 7711052, 3855526, 0]

private def u130 : List Nat :=
[0, 217517741, 434315927, 650394557, 865753627, 1080393135, 1294313079, 1507513454, 1719994260, 1931755494,
  2142797155, 2353119241, 2562721749, 2771604679, 2979768029, 3187211798, 3393935987, 3599940593, 3805225616, 4009791057,
  4213636915, 4416763193, 4619169888, 4820857003, 5021824539, 5222072497, 5421600879, 5620409688, 5818498924, 6015868591,
  6212518691, 6408449228, 6603660206, 6798151627, 6991923496, 7184975817, 7377308594, 7568921832, 7759815537, 7949989713,
  8139444366, 8328179502, 8516195127, 8703491247, 8890067870, 9075925000, 9261062645, 9445480813, 9629179511, 9812158746,
  9994418526, 10175958858, 10356779750, 10536881210, 10716263246, 10894925867, 11072869081, 11250092894, 11426597316, 11602382354,
  11777448017, 11951794312, 12125421248, 12298328831, 12470517069, 12641985969, 12812735538, 12982765783, 13152076710, 13320668324,
  13488540631, 13655693636, 13822127343, 13987841757, 14152836880, 14317112716, 14480669264, 14643506526, 14805624502, 14967023191,
  15127702591, 15287662700, 15446903511, 15605425020, 15763227220, 15920310101, 16076673654, 16232317867, 16387242726, 16541448215,
  16694934319, 16847701020, 16999748299, 17151076136, 17301684512, 17451573406, 17600742797, 17749192661, 17896922977, 18043933723,
  18190224876, 18335796414, 18480648314, 18624780555, 18768193114, 18910885970, 19052859101, 19194112487, 19334646108, 19474459945,
  19613553979, 19751928193, 19889582569, 20026517091, 20162731745, 20298226516, 20433001391, 20567056359, 20700391408, 20833006530,
  20964901717, 21096076960, 21226532254, 21356267595, 21485282979, 21613578405, 21741153873, 21868009384, 21994144941, 22119560547,
  22244256208, 22368231931, 22491487725, 22614023600, 22735839568, 22856935642, 22977311836, 23096968167, 23215904653, 23334121312,
  23451618165, 23568395233, 23684452540, 23799790111, 23914407971, 24028306148, 24141484670, 24253943566, 24365682868, 24476702605,
  24587002811, 24696583520, 24805444766, 24913586584, 25021009010, 25127712082, 25233695836, 25338960311, 25443505546, 25547331579,
  25650438451, 25752826199, 25854494865, 25955444488, 26055675108, 26155186765, 26253979499, 26352053348, 26449408352, 26546044550,
  26641961979, 26737160676, 26831640677, 26925402019, 27018444733, 27110768854, 27202374413, 27293261440, 27383429964, 27472880011,
  27561611605, 27649624769, 27736919523, 27823495885, 27909353870, 27994493490, 28078914754, 28162617668, 28245602235, 28327868455,
  28409416321, 28490245824, 28570356952, 28649749687, 28728424006, 28806379881, 28883617280, 28960136163, 29035936486, 29111018197,
  29185381239, 29259025547, 29331951049, 29404157665, 29475645306, 29546413876, 29616463268, 29685793367, 29754404046, 29822295168,
  29889466583, 29955918131, 30021649637, 30086660912, 30150951752, 30214521937, 30277371229, 30339499407, 30400906269, 30461591631,
  30521555324, 30580797196, 30639317110, 30697114951, 30754190613, 30810544005, 30866175051, 30921083688, 30975269869, 31028733558,
  31081474732, 31133493382, 31184789510, 31235363130, 31285214266, 31334342955, 31382749243, 31430433187, 31477394854, 31523634319,
  31569151667, 31613946992, 31658020396, 31701371989, 31744001889, 31785910220, 31827097114, 31867562709, 31907307150, 31946330587,
  31984633177, 32022215080, 32059076462, 32095217493, 32130638347, 32165339202, 32199320240, 32232581651, 32265123636, 32296946399,
  32328050144, 32358435078, 32388101405, 32417049333, 32445279067, 32472790812, 32499584778, 32525661173, 32551020203, 32575662072,
  32599586980, 32622795125, 32645286701, 32667061900, 32688120909, 32708463912, 32728091086, 32747002605, 32765198636, 32782679342,
  32799444880, 32815495399, 32830831045, 32845451957, 32859358266, 32872550095, 32885027557, 32896790757, 32907839789, 32918174739,
  32927795681, 32936702677, 32944895780, 32952375029, 32959140452, 32965192063, 32970529863, 32975153840, 32979063968, 32982260205,
  32984742492, 32986510756, 32987564905, 32987904830, 32987530404, 32986441481, 32984637895, 32982119461, 32978885971, 32974937196,
  32970272884, 32964892759, 32958796523, 32951983849, 32944454385, 32936207752, 32927243541, 32917561315, 32907160605, 32896040912,
  32884201701, 32871642403, 32858362412, 32844361083, 32829637732, 32814191631, 32798022010, 32781128051, 32763508889, 32745163608,
  32726091236, 32706290744, 32685761044, 32664500982, 32642509334, 32619784806, 32596326023, 32572131526, 32547199763, 32521529084,
  32495117727, 32467963811, 32440065318, 32411420080, 32382025752, 32351879779, 32320984284, 32289341435, 32256953281, 32223821707,
  32189948646, 32155335994, 32119986329, 32083900872, 32047081447, 32009529845, 31971247817, 31932237078, 31892499305, 31852036138,
  31810849180, 31768939951, 31726309979, 31682960754, 31638893728, 31594110316, 31548611895, 31502399755, 31455475198, 31407839486,
  31359493844, 31310439457, 31260677422, 31210208847, 31159034801, 31107156314, 31054574376, 31001289938, 30947303911, 30892617164,
  30837230475, 30781144632, 30724360385, 30666878442, 30608699467, 30549824085, 30490253553, 30429989644, 30369032722, 30307383224,
  30245041425, 30182007558, 30118281928, 30053864676, 29988755896, 29922956370, 29856466093, 29789285013, 29721413030, 29652849996,
  29583595713, 29513649934, 29443012491, 29371683034, 29299661160, 29226946412, 29153538417, 29079436611, 29004640372, 28929149164,
  28852962250, 28776079276, 28698499530, 28620222089, 28541245968, 28461570117, 28381193422, 28300114861, 28218333187, 28135847078,
  28052655144, 27968755922, 27884148046, 27798829900, 27712799788, 27626055934, 27538596744, 27450420410, 27361524636, 27271907456,
  27181566715, 27090499989, 26998705072, 26906179311, 26812920347, 26718925267, 26624191343, 26528715646, 26432495110, 26335526570,
  26237806700, 26139332002, 26040098860, 25940103504, 25839342004, 25737810278, 25635504028, 25532418956, 25428550374, 25323893382,
  25218442863, 25112193462, 25005139572, 24897275324, 24788594558, 24679090812, 24568757295, 24457586949, 24345572218, 24232705126,
  24118977248, 24004379654, 23888902863, 23772536787, 23655270658, 23537092978, 23417991329, 23297952304, 23176961354, 23055002580,
  22932058498, 22808109666, 22683134240, 22557107309, 22429999177, 22302415396, 22174363889, 22045831277, 21916798576, 21787273726,
  21657253848, 21526829637, 21395826792, 21264325600, 21132323048, 20999816084, 20866801613, 20733276496, 20599237550, 20464681552,
  20329599325, 20193993457, 20057860580, 19921197276, 19784000078, 19646265467, 19507983680, 19369157290, 19229782615, 19089855931,
  18949373429, 18808324786, 18666712563, 18524532794, 18381781425, 18238454347, 18094547385, 17950056294, 17804976761, 17659297470,
  17513020894, 17366142495, 17218657654, 17070561671, 16921849765, 16772604842, 16622895280, 16472539740, 16321547836, 16169899288,
  16017588596, 15864625546, 15710989051, 15556673318, 15401767463, 15246170294, 15089875630, 14932877194, 14775168550, 14616743142,
  14457594293, 14297732300, 14137133000, 13975789272, 13813693800, 13650857139, 13487253607, 13322875417, 13157733276, 12991800246,
  12825125520, 12657662239, 12489382147, 12320276239, 12150335237, 11979549645, 11807930572, 11635447109, 11462088973, 11287845624,
  11112706181, 10936681956, 10759738935, 10581865261, 10403048746, 10223311131, 10042623268, 9860919773, 9678241194, 9494561059,
  9309842253, 9124110635, 8937306045, 8749463907, 8560509826, 8370465002, 8179300645, 7986995931, 7793534950, 7598893429,
  7403045891, 7205973439, 7007652438, 6808058388, 6607167565, 6404947657, 6201394630, 5996453152, 5790091394, 5582275798,
  5372970630, 5162137695, 4949737213, 4735725630, 4520057518, 4302683541, 4083562252, 3862621787, 3639800348, 3415030906,
  3188239940, 2959346759, 2728262939, 2494889918, 2259122135, 2020828497, 1779868038, 1536078656, 1289270765, 1039221844,
  785660233, 528254154, 266583140, 0]

private def c169_out : List Nat :=
[0, 191714197, 382798737, 573253436, 763078110, 952272579, 1140836663, 1328770186, 1516072974, 1702744853,
  1888785653, 2074195205, 2258973342, 2443119899, 2626634713, 2809517624, 2991768472, 3173387100, 3354373353, 3534727078,
  3714448123, 3893536338, 4071991575, 4249813687, 4427002531, 4603557963, 4779479842, 4954768028, 5129422383, 5303442771,
  5476829057, 5649581107, 5821698789, 5993181972, 6164030527, 6334244325, 6503823240, 6672767146, 6841075919, 7008749436,
  7175787575, 7342190214, 7507957233, 7673088513, 7837583936, 8001443385, 8164666742, 8327253892, 8489204720, 8650519110,
  8811196949, 8971238123, 9130642519, 9289410024, 9447540525, 9605033910, 9761890067, 9918108883, 10073690246, 10228634044,
  10382940165, 10536608496, 10689638924, 10842031335, 10993785616, 11144901652, 11295379328, 11445218528, 11594419135, 11742981031,
  11890904097, 12038188213, 12184833258, 12330839108, 12476205639, 12620932725, 12765020237, 12908468046, 13051276020, 13193444024,
  13334971921, 13475859573, 13616106836, 13755713566, 13894679615, 14033004831, 14170689059, 14307732141, 14444133913, 14579894209,
  14715012857, 14849489680, 14983324497, 15116517121, 15249067359, 15380975012, 15512239874, 15642861732, 15772840364, 15902175541,
  16030867046, 16158914673, 16286318233, 16413077546, 16539192444, 16664662768, 16789488371, 16913669115, 17037204873, 17160095527,
  17282340968, 17403941097, 17524895825, 17645205072, 17764868765, 17883886842, 18002259248, 18119985937, 18237066870, 18353502018,
  18469291358, 18584434876, 18698932564, 18812784422, 18925990460, 19038550692, 19150465141, 19261733836, 19372356812, 19482334110,
  19591665779, 19700351871, 19808392447, 19915787571, 20022537314, 20128641752, 20234100966, 20338915043, 20443084073, 20546608153,
  20649487384, 20751721871, 20853311724, 20954257056, 21054557985, 21154214635, 21253227131, 21351595602, 21449320180, 21546401001,
  21642838204, 21738631930, 21833782324, 21928289533, 22022153707, 22115374997, 22207953558, 22299889547, 22391183122, 22481834442,
  22571843670, 22661210968, 22749936501, 22838020435, 22925462936, 23012264171, 23098424308, 23183943516, 23268821964, 23353059821,
  23436657256, 23519614439, 23601931539, 23683608725, 23764646164, 23845044024, 23924802471, 24003921671, 24082401788, 24160242989,
  24237445443, 24314009319, 24389934783, 24465221998, 24539871124, 24613882320, 24687255742, 24759991540, 24832089867, 24903550871,
  24974374695, 25044561480, 25114111361, 25183024470, 25251300934, 25318940875, 25385944411, 25452311655, 25518042713, 25583137687,
  25647596674, 25711419764, 25774607041, 25837158584, 25899074466, 25960354755, 26020999511, 26081008786, 26140382626, 26199121068,
  26257224142, 26314691869, 26371524262, 26427721325, 26483283052, 26538209429, 26592500433, 26646156030, 26699176175, 26751560814,
  26803309884, 26854423307, 26904900996, 26954742851, 27003948759, 27052518596, 27100452223, 27147749490, 27194410231, 27240434266,
  27285821400, 27330571424, 27374684112, 27418159222, 27460996495, 27503195654, 27544756404, 27585678432, 27625961405, 27665604969,
  27704608751, 27742972355, 27780695364, 27817777336, 27854217804, 27890016277, 27925172236, 27959685135, 27993554399, 28026779421,
  28059359564, 28091294157, 28122582493, 28153223829, 28183217380, 28212562322, 28241257785, 28269302852, 28296696556, 28323437876,
  28349525731, 28374958977, 28399736400, 28423856711, 28447318534, 28470120399, 28492260725, 28513737798, 28534553238, 28554709008,
  28574207223, 28593049425, 28611237137, 28628771836, 28645655006, 28661888110, 28677472592, 28692409875, 28706701338, 28720348365,
  28733352321, 28745714551, 28757436380, 28768519087, 28778963903, 28788772094, 28797944962, 28806483677, 28814389363, 28821663235,
  28828306460, 28834320212, 28839705789, 28844464267, 28848596675, 28852104049, 28854987465, 28857247919, 28858886387, 28859903825,
  28860301168, 28860079331, 28859239239, 28857781795, 28855707853, 28853018244, 28849713811, 28845795376, 28841263802, 28836119868,
  28830364237, 28823997614, 28817020683, 28809434660, 28801239724, 28792436528, 28783025701, 28773007852, 28762383568, 28751153413,
  28739317930, 28726877639, 28713833003, 28700184497, 28685932574, 28671077663, 28655620171, 28639560481, 28622898916, 28605635813,
  28587771484, 28569306218, 28550240280, 28530573872, 28510307209, 28489440482, 28467973858, 28445907477, 28423241453, 28399975877,
  28376110811, 28351646251, 28326582207, 28300918662, 28274655573, 28247792869, 28220330450, 28192268708, 28163608437, 28134349353,
  28104491231, 28074033727, 28042976467, 28011319137, 27979061299, 27946202484, 27912742753, 27878681569, 27844018359, 27808752519,
  27772883408, 27736410351, 27699332638, 27661649624, 27623360524, 27584464515, 27544960738, 27504848398, 27464126556, 27422794230,
  27380850509, 27338294326, 27295124913, 27251341228, 27206942069, 27161926187, 27116292285, 27070039019, 27023165117, 26975669133,
  26927549567, 26878804867, 26829433424, 26779433707, 26728803992, 26677542495, 26625647370, 26573116911, 26519949250, 26466142141,
  26411693594, 26356601471, 26300863429, 26244477291, 26187440537, 26129750872, 26071405572, 26012402057, 25952737590, 25892409328,
  25831414350, 25769749608, 25707411921, 25644398016, 25580704498, 25516327847, 25451264424, 25385510419, 25319062022, 25251915116,
  25184065420, 25115508481, 25046239658, 24976254113, 24905546799, 24834112443, 24761945531, 24689040291, 24615390739, 24540990499,
  24465832868, 24389910784, 24313216790, 24235742994, 24157481028, 24078421987, 23998556391, 23917874039, 23836363951, 23754014251,
  23670812003, 23586743023, 23501791590, 23415940094, 23329168497, 23241452668, 23153347298, 23064912226, 22976174698, 22887040293,
  22797507208, 22707569354, 22617229156, 22526484755, 22435334271, 22343775803, 22251803044, 22159418445, 22066620045, 21973405863,
  21879773897, 21785717601, 21691230346, 21596319174, 21500991212, 21405225849, 21309016226, 21212378890, 21115306950, 21017802945,
  20919888565, 20821528033, 20722714206, 20623449576, 20523741570, 20423577983, 20322956386, 20221874309, 20120329275, 20018318764,
  19915845331, 19812906427, 19709494298, 19605606288, 19501244984, 19396407699, 19291102352, 19185315562, 19079028341, 18972248629,
  18864973541, 18757293771, 18649035015, 18540277556, 18431018380, 18321254430, 18210982608, 18100199773, 17988902741, 17877088281,
  17764747216, 17651882129, 17538489649, 17424566355, 17310108777, 17195113391, 17079570432, 16963482468, 16846845814, 16729656741,
  16611911436, 16493599574, 16374723710, 16255279875, 16135264010, 16014672002, 15893499671, 15771742769, 15649396976, 15526450973,
  15402907228, 15278761198, 15154008259, 15028643706, 14902662752, 14776148299, 14649168718, 14521542666, 14393279749, 14264359683,
  14134776961, 14004541364, 13873631798, 13742042463, 13609862469, 13476990616, 13343420718, 13209146490, 13074161488, 12938459149,
  12802032788, 12664892694, 12527014697, 12388391667, 12249016279, 12108899078, 11968014376, 11826354373, 11683929768, 11540713613,
  11396755090, 11252007330, 11106442066, 10960050282, 10812822688, 10664749775, 10515842641, 10366070362, 10215422643, 10063888929,
  9911458326, 9758142130, 9603906311, 9448738997, 9292627983, 9135594992, 8977610857, 8818610176, 8658633477, 8497654266,
  8335635407, 8172602737, 8008496072, 7843350811, 7677092532, 7509742409, 7341271621, 7171659315, 7000889549, 6828938015,
  6655779199, 6481394167, 6305759243, 6128849884, 5950642319, 5771104189, 5590231404, 5407968576, 5224283815, 5039143497,
  4852511816, 4664350500, 4474619684, 4283275720, 4090273079, 3895562311, 3699101843, 3500819671, 3300653839, 3098537139,
  2894395845, 2688149031, 2479707996, 2268973854, 2055840653, 1840176821, 1621840797, 1400669710, 1176472952, 949026569,
  718056752, 483228142, 244113109, 0]

private def c170_out : List Nat :=
[0, 185920900, 371229498, 555925718, 740009484, 923480724, 1106339364, 1288585335, 1470218566, 1651238989,
  1831646537, 2011441144, 2190622745, 2369191278, 2547146680, 2724488890, 2901217848, 3077333496, 3252835776, 3427724632,
  3602000008, 3775661850, 3948710104, 4121144718, 4292965641, 4464172822, 4634766211, 4804745759, 4974111418, 5142863141,
  5311000881, 5478524592, 5645434229, 5811729747, 5977411101, 6142478248, 6306931145, 6470769749, 6633994017, 6796603907,
  6958599378, 7119980387, 7280746894, 7440898856, 7600436233, 7759358983, 7917667066, 8075360439, 8232439061, 8388902890,
  8544751885, 8699986002, 8854605199, 9008609432, 9161998658, 9314772832, 9466931908, 9618475841, 9769404584, 9919718089,
  10069416306, 10218499186, 10366966678, 10514818730, 10662055287, 10808676295, 10954681696, 11100071432, 11244845443, 11389003666,
  11532546037, 11675472490, 11817782957, 11959477366, 12100555644, 12241017716, 12380863502, 12520092921, 12658705888, 12796702316,
  12934082113, 13070845184, 13206991430, 13342520749, 13477433034, 13611728174, 13745406053, 13878466551, 14010909542, 14142734895,
  14273942472, 14404532131, 14534503723, 14663857091, 14792592072, 14920708494, 15048206178, 15175084934, 15301344584, 15426984961,
  15552005911, 15676407290, 15800188963, 15923350804, 16045892696, 16167814531, 16289116210, 16409797641, 16529858742, 16649299439,
  16768119665, 16886319361, 17003898477, 17120856969, 17237194800, 17352911941, 17468008370, 17582484073, 17696339040, 17809573269,
  17922186764, 18034179536, 18145551603, 18256302988, 18366433721, 18475943837, 18584833376, 18693102384, 18800750912, 18907779016,
  19014186756, 19119974197, 19225141410, 19329688469, 19433615452, 19536922442, 19639609526, 19741676795, 19843124344, 19943952271,
  20044160678, 20143749670, 20242719355, 20341069846, 20438801258, 20535913708, 20632407315, 20728282202, 20823538493, 20918176315,
  21012195797, 21105597069, 21198380265, 21290545518, 21382092964, 21473022741, 21563334987, 21653029842, 21742107446, 21830567940,
  21918411466, 22005638167, 22092248186, 22178241666, 22263618750, 22348379581, 22432524302, 22516053056, 22598965985, 22681263231,
  22762944935, 22844011237, 22924462275, 23004298187, 23083519110, 23162125178, 23240116524, 23317493283, 23394255593, 23470403589,
  23545937404, 23620857168, 23695163007, 23768855046, 23841933404, 23914398199, 23986249546, 24057487557, 24128112340, 24198123999,
  24267522632, 24336308333, 24404481190, 24472041289, 24538988708, 24605323522, 24671045798, 24736155598, 24800652980, 24864537993,
  24927810682, 24990471085, 25052519234, 25113955156, 25174778869, 25234990385, 25294589707, 25353576830, 25411951742, 25469714422,
  25526864840, 25583402956, 25639328723, 25694642083, 25749342969, 25803431303, 25856906998, 25909769955, 25962020067, 26013657212,
  26064681258, 26115092062, 26164889466, 26214073301, 26262643384, 26310599519, 26357941496, 26404669090, 26450782062, 26496280156,
  26541163102, 26585430613, 26629082384, 26672118094, 26714537402, 26756339950, 26797525360, 26838093233, 26878043151, 26917374673,
  26956087337, 26994180656, 27031654119, 27068507189, 27104739303, 27140349871, 27175338273, 27209703859, 27243445948, 27276563825,
  27309056740, 27340923905, 27372164495, 27402777642, 27432762433, 27462117911, 27490843066, 27518936836, 27546398100, 27573225674,
  27599418306, 27624974667, 27649893344, 27674172830, 27697811508, 27720807630, 27743162695, 27764878183, 27785955916, 27806397866,
  27826205439, 27845380021, 27863922955, 27881835590, 27899119255, 27915775262, 27931804903, 27947209425, 27961990083, 27976148113,
  27989684731, 28002601136, 28014898479, 28026577867, 28037640441, 28048087378, 28057919727, 28067138489, 28075744758, 28083739580,
  28091124010, 28097899225, 28104066184, 28109625799, 28114578990, 28118926717, 28122669861, 28125809284, 28128345829, 28130280319,
  28131613558, 28132346359, 28132479516, 28132013772, 28130949852, 28129288490, 28127030400, 28124176340, 28120726982, 28116682886,
  28112044652, 28106812861, 28100988625, 28094572022, 28087563604, 28079963901, 28071773421, 28062992652, 28053622061, 28043662092,
  28033113169, 28021975658, 28010249939, 27997936370, 27985035286, 27971547001, 27957471805, 27942809929, 27927561619, 27911727096,
  27895306560, 27878300185, 27860708085, 27842530388, 27823767198, 27804418593, 27784484629, 27763965334, 27742860714, 27721170747,
  27698895346, 27676034438, 27652587925, 27628555682, 27603937556, 27578733368, 27552943426, 27526568441, 27499608051, 27472061953,
  27443929728, 27415210925, 27385905154, 27356011903, 27325530629, 27294461317, 27262803356, 27230556103, 27197718881, 27164290979,
  27130271652, 27095660121, 27060455670, 27024657447, 26988264562, 26951276087, 26913691162, 26875508781, 26836727897, 26797347534,
  26757366562, 26716784147, 26675599184, 26633810409, 26591416512, 26548416136, 26504807876, 26460590400, 26415762203, 26370321728,
  26324267365, 26277597449, 26230310391, 26182404413, 26133877675, 26084728278, 26034954461, 25984554303, 25933525508, 25881866032,
  25829573689, 25776646085, 25723080994, 25668875848, 25614028303, 25558535590, 25502395082, 25445603997, 25388159448, 25330058469,
  25271297971, 25211874731, 25151785435, 25091026648, 25029594812, 24967486250, 24904697115, 24841223560, 24777061435, 24712206425,
  24646654044, 24580399621, 24513438289, 24445764973, 24377374372, 24308260949, 24238418907, 24167842241, 24096524555, 24024459129,
  23951638885, 23878056354, 23803703634, 23728572349, 23652653590, 23575937877, 23498415012, 23420074023, 23340903047, 23260889168,
  23180018228, 23098274543, 23015640549, 22932096267, 22847617653, 22762751238, 22677495282, 22591909624, 22506021509, 22419736517,
  22333052845, 22245964404, 22158473620, 22070578633, 21982277562, 21893568507, 21804445161, 21714909975, 21624960989, 21534596220,
  21443813667, 21352606785, 21260968943, 21168907185, 21076428637, 20983512687, 20890152477, 20796364555, 20702142028, 20607487436,
  20512422469, 20416911351, 20320946938, 20224531721, 20127673129, 20030358956, 19932586772, 19834354108, 19735658487, 19636497390,
  19536873370, 19436783879, 19336221163, 19235182566, 19133670676, 19031682804, 18929226871, 18826289494, 18722851687, 18618921388,
  18514495714, 18409665357, 18304256014, 18198347968, 18091938205, 17985023668, 17877601260, 17769667839, 17661220220, 17552255173,
  17442763521, 17332747847, 17222204780, 17111130899, 16999522734, 16887376761, 16774683215, 16661444664, 16547657423, 16433317763,
  16318421872, 16202959423, 16086932972, 15970338550, 15853172098, 15735429503, 15617106585, 15498199097, 15378702718, 15258606128,
  15137911796, 15016615179, 14894711653, 14772196513, 14649064973, 14525399933, 14401269766, 14276493127, 14151079623, 14025008970,
  13898275661, 13770889477, 13642829324, 13514089402, 13384758821, 13254736382, 13124015897, 12992591083, 12860455495, 12727602570,
  12594025622, 12459734942, 12324706358, 12188932741, 12052406766, 11915138979, 11777103690, 11638293100, 11498717908, 11358351166,
  11217242057, 11075343710, 10932627860, 10789085489, 10644707308, 10499483809, 10353426089, 10206503223, 10058704917, 9910020617,
  9760439427, 9609972644, 9458586238, 9306268337, 9153006736, 8998823159, 8843688437, 8687537169, 8530409883, 8372280085,
  8213110640, 8052927383, 7891670131, 7729374283, 7565965417, 7401464707, 7235843332, 7069080439, 6901160086, 6732057965,
  6561748563, 6390212944, 6217427433, 6043367487, 5868009336, 5691320619, 5513297247, 5333883832, 5153048484, 4970757579,
  4786975311, 4601663408, 4414782005, 4226287454, 4036134227, 3844272872, 3650661817, 3455229059, 3257912640, 3058645353,
  2857353472, 2653956072, 2448364450, 2240479721, 2030195933, 1817381515, 1601894904, 1383573230, 1162225885, 937628915,
  709508512, 477529315, 241263696, 0]

private def c171_out : List Nat :=
[0, 181437002, 362275922, 542516755, 722159499, 901204152, 1079650713, 1257499180, 1434749554, 1611401835,
  1787456025, 1962912125, 2137770138, 2312030067, 2485691916, 2658755688, 2831221388, 3003089021, 3174358593, 3345030109,
  3515103576, 3684579000, 3853456388, 4021735747, 4189417085, 4356500409, 4522985727, 4688873046, 4854162374, 5018853720,
  5182947091, 5346442495, 5509339940, 5671639434, 5833340984, 5994444598, 6154950282, 6314858044, 6474167889, 6632879824,
  6790993855, 6948509986, 7105428222, 7261748567, 7417471024, 7572595595, 7727122282, 7881051085, 8034382005, 8187115040,
  8339250188, 8490787446, 8641726809, 8792068271, 8941811826, 9090957464, 9239505176, 9387454950, 9534806772, 9681560627,
  9827716499, 9973274368, 10118234214, 10262596013, 10406359741, 10549525369, 10692092868, 10834062205, 10975433345, 11116206250,
  11256380879, 11395957188, 11534935129, 11673314653, 11811095705, 11948278228, 12084862160, 12220847436, 12356233986, 12491021737,
  12625210610, 12758800522, 12891791385, 13024183106, 13155975586, 13287168720, 13417762398, 13547756502, 13677150909, 13805945488,
  13934140101, 14061734601, 14188728832, 14315122630, 14440915839, 14566108313, 14690699914, 14814690516, 14938080004, 15060868272,
  15183055221, 15304640760, 15425624807, 15546007287, 15665788132, 15784967283, 15903544686, 16021520296, 16138894074, 16255665988,
  16371836013, 16487404130, 16602370325, 16716734593, 16830496933, 16943657350, 17056215855, 17168172465, 17279527201, 17390280092,
  17500431171, 17609980477, 17718928053, 17827273948, 17935018214, 18042160909, 18148702094, 18254641835, 18359980201, 18464717266,
  18568853107, 18672387806, 18775321446, 18877654116, 18979385907, 19080516913, 19181047231, 19280976963, 19380306211, 19479035081,
  19577163681, 19674692124, 19771620523, 19867948992, 19963677649, 20058806612, 20153336001, 20247265939, 20340596549, 20433327956,
  20525460286, 20616993666, 20707928225, 20798264091, 20888001393, 20977140262, 21065680828, 21153623222, 21240967574, 21327714016,
  21413862678, 21499413691, 21584367184, 21668723287, 21752482129, 21835643837, 21918208539, 22000176361, 22081547428, 22162321863,
  22242499787, 22322081321, 22401066584, 22479455691, 22557248758, 22634445899, 22711047233, 22787052875, 22862462938, 22937277531,
  23011496759, 23085120724, 23158149526, 23230583258, 23302422014, 23373665883, 23444314950, 23514369294, 23583828990, 23652694108,
  23720964712, 23788640862, 23855722613, 23922210012, 23988103102, 24053401920, 24118106496, 24182216855, 24245733014, 24308654984,
  24370982770, 24432716372, 24493855781, 24554400980, 24614351945, 24673708642, 24732471031, 24790639063, 24848212679, 24905191811,
  24961576382, 25017366305, 25072561484, 25127161812, 25181167171, 25234577434, 25287392463, 25339612106, 25391236202, 25442264576,
  25492697041, 25542533398, 25591773433, 25640416920, 25688463618, 25735913271, 25782765610, 25829020349, 25874677186, 25919735803,
  25964195866, 26008057021, 26051318898, 26093981108, 26136043242, 26177504870, 26218365544, 26258624792, 26298282121, 26337337014,
  26375788930, 26413637302, 26450881537, 26487521015, 26523555085, 26558983069, 26593804255, 26628017899, 26661623222, 26694619409,
  26727005604, 26758780912, 26789944393, 26820495061, 26850431880, 26879753761, 26908459557, 26936548059, 26964017989, 26990867994,
  27017096638, 27042702390, 27067683613, 27092038539, 27115768573, 27138875101, 27161359492, 27183223455, 27204468850, 27225096974,
  27245109105, 27264506478, 27283290335, 27301461900, 27319022380, 27335972962, 27352314789, 27368049014, 27383176769, 27397699170,
  27411617314, 27424932253, 27437644994, 27449756580, 27461268089, 27472180472, 27482494635, 27492211575, 27501332243, 27509857600,
  27517788727, 27525126489, 27531871706, 27538025207, 27543587859, 27548560454, 27552943763, 27556738540, 27559945519, 27562565416,
  27564598956, 27566046847, 27566909746, 27567188291, 27566883131, 27565994897, 27564524261, 27562471813, 27559838029, 27556623429,
  27552828513, 27548454308, 27543500815, 27537968506, 27531857831, 27525169221, 27517903086, 27510059814, 27501639774, 27492643313,
  27483070722, 27472922306, 27462198348, 27450899109, 27439024829, 27426575726, 27413551960, 27399953704, 27385781108, 27371034301,
  27355713388, 27339818413, 27323349435, 27306306490, 27288689588, 27270498717, 27251733840, 27232394895, 27212481795, 27191994388,
  27170932536, 27149296077, 27127084823, 27104298557, 27080937038, 27057000510, 27032489615, 27007403932, 26981743098, 26955506633,
  26928694029, 26901304836, 26873338485, 26844794376, 26815672434, 26785971992, 26755692351, 26724832778, 26693392509, 26661370745,
  26628766652, 26595579462, 26561808270, 26527452133, 26492510073, 26456981178, 26420864392, 26384158618, 26346862830, 26308975849,
  26270496791, 26231424503, 26191757674, 26151494947, 26110634918, 26069176138, 26027117229, 25984456642, 25941192776, 25897323977,
  25852848538, 25807764828, 25762071026, 25715765253, 25668845568, 25621310170, 25573157097, 25524384017, 25474988848, 25424969365,
  25374323140, 25323047908, 25271141068, 25218600239, 25165422620, 25111605550, 25057146215, 25002041695, 24946288995, 24889884994,
  24832826441, 24775109992, 24716732186, 24657689438, 24597978044, 24537594133, 24476533833, 24414792971, 24352367211, 24289252046,
  24225442787, 24160934548, 24095722237, 24029800539, 23963163902, 23895806518, 23827722369, 23758905053, 23689347841, 23619043652,
  23547985014, 23476164026, 23403572315, 23330200978, 23256040545, 23181080831, 23105310883, 23028718861, 22951291878, 22873015813,
  22793875026, 22713852008, 22632926852, 22551075605, 22468838289, 22386213172, 22303198514, 22219854154, 22136207337, 22052163643,
  21967721269, 21882874126, 21797624640, 21711970951, 21625911178, 21539443422, 21452561374, 21365267486, 21277559798, 21189436327,
  21100895072, 21011929488, 20922532944, 20832712484, 20742475234, 20651800582, 20560681670, 20469135046, 20377153817, 20284740523,
  20191916854, 20098647034, 20004923919, 19910750000, 19816132706, 19721059831, 19625528945, 19529537579, 19433083256, 19336163457,
  19238780735, 19140932542, 19042611124, 18943813825, 18844543233, 18744796659, 18644582024, 18543885945, 18442689436, 18341000435,
  18238816059, 18136227000, 18033058955, 17929392207, 17825223742, 17720550503, 17615369393, 17509677270, 17403470949, 17296747201,
  17189496847, 17081722471, 16973420702, 16864588119, 16755221252, 16645316577, 16534864329, 16423867076, 16312321133, 16200222771,
  16087568178, 15974347027, 15860561874, 15746208750, 15631283596, 15515782299, 15399700679, 15283034489, 15165779408, 15047924116,
  14929471082, 14810415763, 14690753535, 14570479693, 14449589451, 14328165709, 14206276840, 14083741499, 13960569293, 13836739938,
  13712247927, 13587103041, 13461284186, 13334785562, 13207696279, 13079915138, 12951435951, 12822252435, 12692358145, 12561746518,
  12430410868, 12298361486, 12165574200, 12032041881, 11897757204, 11762730715, 11626936724, 11490367432, 11353033538, 11214908094,
  11076040283, 10936383234, 10795908682, 10654607609, 10512470726, 10369488525, 10225672103, 10080990535, 9935433527, 9788990525,
  9641650633, 9493425148, 9344280040, 9194203437, 9043183134, 8891240855, 8738347431, 8584437461, 8429551473, 8273662973,
  8116734826, 7958792867, 7799776913, 7639722363, 7478554795, 7316295383, 7152915306, 6988393711, 6822714656, 6655853833,
  6487785729, 6318491408, 6147947195, 5976128547, 5803011694, 5628564275, 5452782201, 5275610084, 5097016034, 4916966427,
  4735425457, 4552354852, 4367714747, 4181461494, 3993549565, 3803929508, 3612559751, 3419368291, 3224293170, 3027267181,
  2828216598, 2627060496, 2423710172, 2218066741, 2010024251, 1799451131, 1586205818, 1370125442, 1151019395, 928663723,
  702784618, 473046719, 239022398, 0]

private def c172_m0 : List Nat :=
[0, 179541150, 358490495, 536848055, 714613851, 891787904, 1068370236, 1244360868, 1419759823, 1594567124,
  1768782794, 1942406857, 2115439336, 2287880256, 2459729641, 2630987516, 2801653905, 2971728834, 3141212328, 3310104412,
  3478405111, 3646114451, 3813232457, 3979759155, 4145694570, 4311038727, 4475791651, 4639953367, 4803523899, 4966503272,
  5128891510, 5290688637, 5451894676, 5612509650, 5772533582, 5931966493, 6090808405, 6249059338, 6406719313, 6563788348,
  6720266462, 6876153673, 7031449997, 7186155451, 7340270048, 7493793803, 7646726727, 7799068832, 7950820128, 8101980624,
  8252550326, 8402529240, 8551917371, 8700714720, 8848921289, 8996537076, 9143562078, 9289996290, 9435839705, 9581092314,
  9725754105, 9869825064, 10013305175, 10156194419, 10298492774, 10440200216, 10581316718, 10721842249, 10861776775, 11001120260,
  11139872663, 11278033941, 11415604046, 11552582926, 11688970526, 11824766786, 11959971641, 12094585023, 12228606858, 12362037067,
  12494875566, 12627122266, 12758777071, 12889839879, 13020310582, 13150189066, 13279475208, 13408168878, 13536269939, 13663778244,
  13790693637, 13917015971, 14042745107, 14167880916, 14292423276, 14416372076, 14539727216, 14662488604, 14784656155, 14906229792,
  15027209445, 15147595051, 15267386555, 15386583909, 15505187070, 15623196003, 15740610680, 15857431078, 15973657180, 16089288977,
  16204326464, 16318769642, 16432618518, 16545873105, 16658533420, 16770599486, 16882071330, 16992948986, 17103232492, 17212921893,
  17322017235, 17430518571, 17538425957, 17645739454, 17752459126, 17858585041, 17964117271, 18069055891, 18173400980, 18277152620,
  18380310897, 18482875899, 18584847717, 18686226446, 18787012182, 18887205026, 18986805080, 19085812449, 19184227238, 19282049559,
  19379279522, 19475917240, 19571962827, 19667416399, 19762278074, 19856547970, 19950226207, 20043312906, 20135808189, 20227712178,
  20319024997, 20409746771, 20499877623, 20589417679, 20678367064, 20766725902, 20854494319, 20941672439, 21028260387, 21114258287,
  21199666262, 21284484435, 21368712928, 21452351861, 21535401354, 21617861526, 21699732494, 21781014374, 21861707279, 21941811321,
  22021326611, 22100253256, 22178591363, 22256341038, 22333502390, 22410075526, 22486060549, 22561457559, 22636266652, 22710487921,
  22784121454, 22857167337, 22929625653, 23001496481, 23072779896, 23143475967, 23213584759, 23283106332, 23352040740, 23420388032,
  23488148251, 23555321436, 23621907618, 23687906824, 23753319073, 23818144378, 23882382747, 23946034179, 24009098669, 24071576205,
  24133466768, 24194770330, 24255486855, 24315616299, 24375158611, 24434113730, 24492481586, 24550262101, 24607455186, 24664060743,
  24720078665, 24775508834, 24830351121, 24884605388, 24938271485, 24991349251, 25043838512, 25095739084, 25147050768, 25197773354,
  25247906618, 25297450323, 25346404217, 25394768035, 25442541496, 25489724304, 25536316147, 25582316697, 25627725609, 25672542520,
  25716767050, 25760398799, 25803437349, 25845882261, 25887733077, 25928989317, 25969650478, 26009716035, 26049185438, 26088058111,
  26126333453, 26164010836, 26201089602, 26237569064, 26273448504, 26308727171, 26343404280, 26377479008, 26410950494, 26443817837,
  26476080092, 26507736268, 26538785326, 26569226172, 26599057656, 26628278566, 26656887622, 26684883471, 26712264676, 26739029707,
  26765176928, 26790704575, 26815614015, 26839906597, 26863583654, 26886646499, 26909096786, 26930936318, 26952166339, 26972788074,
  26992802707, 27012211428, 27031015410, 27049215808, 27066813759, 27083810357, 27100206704, 27116003884, 27131202963, 27145804989,
  27159810966, 27173221855, 27186038650, 27198262383, 27209893958, 27220934235, 27231384166, 27241244656, 27250516619, 27259201092,
  27267298896, 27274810807, 27281737610, 27288080129, 27293839113, 27299015291, 27303609375, 27307622057, 27311054011, 27313905922,
  27316178456, 27317872230, 27318987842, 27319525903, 27319487002, 27318871773, 27317680767, 27315914423, 27313573222, 27310657626,
  27307168622, 27303106178, 27298470728, 27293262686, 27287482447, 27281130385, 27274206853, 27266712185, 27258646692, 27250010632,
  27240804275, 27231027871, 27220681648, 27209765812, 27198280548, 27186225984, 27173602260, 27160409496, 27146647788, 27132317211,
  27117417777, 27101949515, 27085912430, 27069306503, 27052131692, 27034387930, 27016075126, 26997193165, 26977741867, 26957721066,
  26937130572, 26915970168, 26894239612, 26871938635, 26849067452, 26825626674, 26801615853, 26777034601, 26751882414, 26726158759,
  26699863163, 26672995032, 26645553743, 26617539194, 26588950695, 26559787525, 26530048930, 26499734124, 26468842285, 26437372560,
  26405324158, 26372696154, 26339487585, 26305697453, 26271324827, 26236368631, 26200827750, 26164701138, 26127987598, 26090686227,
  26052795853, 26014315148, 25975242739, 25935577207, 25895317086, 25854460982, 25813007330, 25770954515, 25728300869, 25685044671,
  25641184275, 25596717848, 25551643497, 25505959270, 25459663353, 25412753771, 25365228183, 25317084495, 25268320473, 25218933679,
  25168921839, 25118282343, 25067012802, 25015110407, 24962572491, 24909396232, 24855578705, 24801116910, 24746007721, 24690247883,
  24633834049, 24576762755, 24519030414, 24460633322, 24401567608, 24341829399, 24281414524, 24220318649, 24158537272, 24096065707,
  24032899073, 23969032287, 23904460041, 23839176792, 23773176744, 23706453891, 23639001844, 23570813891, 23501882969, 23432201626,
  23361761984, 23290555694, 23218573882, 23145807108, 23072245223, 22997877314, 22922691584, 22846675197, 22769814089, 22692092686,
  22613493555, 22533996878, 22453578815, 22372776387, 22291587890, 22210011592, 22128045753, 22045750212, 21963152214, 21880157339,
  21796763784, 21712965460, 21628764793, 21544159923, 21459148969, 21373730031, 21287896802, 21201651733, 21114992864, 21027918212,
  20940425776, 20852509011, 20764161286, 20675389645, 20586201214, 20496575381, 20406505288, 20316007483, 20225075073, 20133710598,
  20041935748, 19949714747, 19857040451, 19763915351, 19670346876, 19576322820, 19481840753, 19386898206, 19291492702, 19195621722,
  19099287819, 19002488445, 18905215846, 18807467366, 18709245593, 18610547838, 18511382022, 18411734762, 18311587071, 18210946889,
  18109811332, 18008271092, 17906151866, 17803533937, 17700414291, 17596789871, 17492657580, 17388014276, 17282856774, 17177181844,
  17070980309, 16964254752, 16857001802, 16749218038, 16640899990, 16532044134, 16422640705, 16312692271, 16202195147, 16091145604,
  15979539830, 15867367498, 15754631164, 15641326859, 15527450524, 15412998046, 15297965245, 15182347874, 15066141611, 14949335138,
  14831930923, 14713924423, 14595311014, 14476085991, 14356244568, 14235869645, 14115029595, 13993543073, 13871419686, 13748639150,
  13625195958, 13501099891, 13376329855, 13250880050, 13124839586, 12998107264, 12870676896, 12742542198, 12613696727, 12484133918,
  12353847087, 12222846523, 12091108056, 11958624556, 11825388698, 11691411028, 11556665856, 11421145383, 11284860308, 11147783683,
  11009964690, 10871356460, 10731930726, 10591678472, 10450590408, 10308657026, 10165889423, 10022256674, 9877748485, 9732354301,
  9586063228, 9438886562, 9290790273, 9141762489, 8991791005, 8840897545, 8689052940, 8536191789, 8382354620, 8227514939,
  8071635611, 7914742471, 7756775336, 7597769605, 7437650856, 7276440263, 7114109005, 6950636229, 6786005993, 6620193989,
  6453174704, 6284929202, 6115433808, 5944663979, 5772595945, 5599197345, 5424464090, 5248340792, 5070795561, 4891794773,
  4711302622, 4529280836, 4345689550, 4160485116, 3973622006, 3785050768, 3594729830, 3402587189, 3208560887, 3012583717,
  2814581953, 2614474669, 2412173164, 2207578552, 2000584881, 1791060579, 1578864085, 1363832528, 1145775300, 924468447,
  699638161, 470949081, 237973579, 0]

private def c172_out : List Nat :=
[0, 179535196, 358478606, 536830251, 714590151, 891758328, 1068334803, 1244319599, 1419712738, 1594514243,
  1768724137, 1942342444, 2115369188, 2287804393, 2459648084, 2630900285, 2801561022, 2971630319, 3141108202, 3309994696,
  3478289827, 3645993620, 3813106101, 3979627295, 4145557227, 4310895923, 4475643408, 4639799707, 4803364844, 4966338844,
  5128721732, 5290513531, 5451714264, 5612323955, 5772342626, 5931770299, 6090606995, 6248852735, 6406507539, 6563571427,
  6720044417, 6875926526, 7031217772, 7185918170, 7340027735, 7493546481, 7646474420, 7798811563, 7950557921, 8101713502,
  8252278313, 8402252360, 8551635647, 8700428177, 8848629950, 8996240965, 9143261219, 9289690708, 9435529424, 9580777358,
  9725434498, 9869500831, 10012976340, 10155861006, 10298154808, 10439857722, 10580969720, 10721490772, 10861420844, 11000759899,
  11139507897, 11277664795, 11415230545, 11552205095, 11688588390, 11824380370, 11959580971, 12094190124, 12228207755, 12361633785,
  12494468131, 12626710703, 12758361405, 12889420136, 13019886788, 13149761245, 13279043386, 13407733081, 13535830193, 13663334575,
  13790246070, 13916564532, 14042289822, 14167421811, 14291960377, 14415905409, 14539256807, 14662014478, 14784178338, 14905748310,
  15026724324, 15147106318, 15266894236, 15386088030, 15504687657, 15622693083, 15740104278, 15856921220, 15973143893, 16088772287,
  16203806397, 16318246225, 16432091777, 16545343066, 16658000109, 16770062929, 16881531554, 16992406017, 17102686357, 17212372618,
  17321464847, 17429963096, 17537867421, 17645177883, 17751894547, 17858017480, 17963546754, 18068482445, 18172824631, 18276573395,
  18379728822, 18482291000, 18584260021, 18685635978, 18786418970, 18886609096, 18986206458, 19085211161, 19183623310, 19281443017,
  19378670393, 19475305550, 19571348602, 19666799666, 19761658858, 19855926297, 19949602103, 20042686397, 20135179302, 20227080939,
  20318391432, 20409110906, 20499239484, 20588777292, 20677724455, 20766081097, 20853847344, 20941023320, 21027609150, 21113604958,
  21199010867, 21283826999, 21368053477, 21451690421, 21534737951, 21617196185, 21699065241, 21780345234, 21861036278, 21941138485,
  22020651965, 22099576826, 22177913174, 22255661115, 22332820759, 22409392212, 22485375578, 22560770956, 22635578442, 22709798129,
  22783430106, 22856474458, 22928931268, 23000800615, 23072082574, 23142777214, 23212884600, 23282404792, 23351337844, 23419683805,
  23487442718, 23554614621, 23621199546, 23687197520, 23752608561, 23817432683, 23881669893, 23945320191, 24008383572, 24070860024,
  24132749526, 24194052052, 24254767565, 24314896022, 24374437371, 24433391551, 24491758492, 24549538116, 24606730334, 24663335048,
  24719352151, 24774781525, 24829623041, 24883876560, 24937541934, 24990619000, 25043107585, 25095007504, 25146318559, 25197040540,
  25247173222, 25296716369, 25345669728, 25394033034, 25441806006, 25488988348, 25535579749, 25581579880, 25626988396, 25671804934,
  25716029113, 25759660535, 25802698781, 25845143412, 25886993969, 25928249973, 25968910921, 26008976287, 26048445521, 26087318048,
  26125593267, 26163270549, 26200349236, 26236828642, 26272708048, 26307986703, 26342663822, 26376738582, 26410210123, 26443077542,
  26475339895, 26506996191, 26538045390, 26568486399, 26598318068, 26627539184, 26656148469, 26684144568, 26711526044, 26738291368,
  26764438904, 26789966886, 26814876682, 26839169642, 26862847097, 26885910361, 26908361088, 26930201081, 26951431583, 26972053820,
  26992068975, 27011478238, 27030282782, 27048483762, 27066082314, 27083079533, 27099476520, 27115274360, 27130474118, 27145076842,
  27159083537, 27172495162, 27185312713, 27197537220, 27209169588, 27220210677, 27230661437, 27240522775, 27249795605, 27258480962,
  27266579669, 27274092500, 27281020241, 27287363716, 27293123673, 27298300842, 27302895934, 27306909641, 27310342637, 27313195607,
  27315469217, 27317164084, 27318280807, 27318819994, 27318782237, 27318168168, 27316978339, 27315213187, 27312873195, 27309958824,
  27306471061, 27302409874, 27297775696, 27292568943, 27286790008, 27280439265, 27273517068, 27266023750, 27257959623, 27249324944,
  27240119983, 27230344990, 27220000192, 27209085797, 27197601989, 27185548895, 27172926656, 27159735391, 27145975197, 27131646147,
  27116748255, 27101281549, 27085246034, 27068641691, 27051468478, 27033726328, 27015415150, 26996534829, 26977085184, 26957066050,
  26936477236, 26915318526, 26893589677, 26871290420, 26848420970, 26824981938, 26800972877, 26776393398, 26751242996, 26725521139,
  26699227353, 26672361045, 26644921591, 26616908890, 26588322251, 26559160954, 26529424244, 26499111335, 26468221406, 26436753602,
  26404707133, 26372081074, 26338874462, 26305086299, 26270715653, 26235761449, 26200222571, 26164097974, 26127386460, 26090087126,
  26052198801, 26013720157, 25974649820, 25934986371, 25894728343, 25853874344, 25812422808, 25770372119, 25727720610, 25684466560,
  25640608323, 25596144065, 25551071894, 25505389857, 25459096140, 25412188769, 25364665402, 25316523946, 25267762165, 25218377622,
  25168368043, 25117730818, 25066463558, 25014563455, 24962027840, 24908853892, 24855038686, 24800579221, 24745472371, 24689714882,
  24633303407, 24576234481, 24518504518, 24460109813, 24401046495, 24341310691, 24280898230, 24219804779, 24158025834, 24095556710,
  24032392527, 23968528200, 23903958422, 23838677650, 23772680087, 23705959728, 23638510184, 23570324743, 23501396341, 23431717527,
  23361280422, 23290076677, 23218097418, 23145333206, 23071773891, 22997408560, 22922225417, 22846211625, 22769353120, 22691634328,
  22613037816, 22533543766, 22453128337, 22372328543, 22291142680, 22209569016, 22127605811, 22045312904, 21962717541, 21879725300,
  21796334379, 21712538690, 21628340657, 21543738421, 21458730101, 21373313798, 21287483204, 21201240770, 21114584535, 21027512517,
  20940022715, 20852108584, 20763763494, 20674994487, 20585808690, 20496185492, 20406118034, 20315622863, 20224693088, 20133331248,
  20041559032, 19949340665, 19856669003, 19763546538, 19669980697, 19575959275, 19481479842, 19386539930, 19291137061, 19195268715,
  19098937447, 19002140707, 18904870742, 18807124896, 18708905757, 18610210636, 18511047454, 18411402828, 18311257772, 18210620224,
  18109487301, 18007949695, 17905833103, 17803217809, 17700100797, 17596479012, 17492349355, 17387708685, 17282553817, 17176881522,
  17070682621, 16963959699, 16856709384, 16748928255, 16640612841, 16531759620, 16422358825, 16312413025, 16201918536, 16090871627,
  15979268487, 15867098789, 15754365089, 15641063419, 15527189718, 15412739874, 15297709708, 15182094971, 15065891343, 14949087505,
  14831685925, 14713682060, 14595071286, 14475848898, 14356010109, 14235637820, 14114800404, 13993316516, 13871195764, 13748417862,
  13624977304, 13500883871, 13376116469, 13250669298, 13124631468, 12997901780, 12870474046, 12742341983, 12613499146, 12483938972,
  12353654775, 12222656846, 12090921014, 11958440148, 11825206924, 11691231888, 11556489351, 11420971513, 11284689073, 11147615082,
  11009798724, 10871193129, 10731770030, 10591520410, 10450434980, 10308504232, 10165739263, 10022109149, 9877603595, 9732212046,
  9585923607, 9438749575, 9290655921, 9141630772, 8991661922, 8840771096, 8688929125, 8536070608, 8382236073, 8227399027,
  8071522333, 7914631828, 7756667328, 7597664231, 7437548117, 7276340159, 7114011536, 6950541394, 6785913792, 6620104422,
  6453087771, 6284844903, 6115352143, 5944584949, 5772519549, 5599123583, 5424392962, 5248272298, 5070729702, 4891731548,
  4711242032, 4529222880, 4345634228, 4160432428, 3973571952, 3785003349, 3594685046, 3402545039, 3208521372, 3012546837,
  2814547708, 2614443059, 2412144189, 2207552211, 2000561174, 1791039507, 1578845647, 1363816724, 1145762130, 924457911,
  699630259, 470943813, 237970945, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 603 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 473 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 102273651 103066470 1000000 tailC_130_1024 473 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 325247822736 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    325247822736 * 792819 ^ 100 ≤ 27 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 27 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 603, (runPrimalTours 603 130 1024 100 (gsInitList180 603)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 603) (b := 130) (epsP := 1024) (s_sub_b := 473) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 102273651) (bp := 103066470) (p := 792819) (q := 1000000)
    (D := 1000000000) (A := 325247822736) (B := 27) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 603 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 434) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 603 170 44000 2 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 433) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 603 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 432) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 603 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 431) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 603 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 431) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 603 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 603 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 603 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 603 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 603 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 603 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 603 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 603 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 179534579 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 603 W14_D_FIN W14_EPS_172 (runCone 603 w14OuterCone c172_out) = 179534579 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 179534579 D24 (2107244 * 2107244) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 603 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 603 603 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 603 603 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 603, (gsSchedUQ24_180 603 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 603 w14OuterStages = (runPrimalTours 603 172 W14_EPS_172 19 (runPrimalTours 603 171 W14_EPS_172 4 (runPrimalTours 603 170 W14_EPS_172 2 (runPrimalTours 603 169 W14_EPS_172 4 (runPrimalTours 603 130 W14_EPS_PRE 100 (gsInitList180 603)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 603 w14OuterStages = (runPrimalTours 603 172 44000 19 (runPrimalTours 603 171 44000 4 (runPrimalTours 603 170 44000 2 (runPrimalTours 603 169 44000 4 (runPrimalTours 603 130 1024 100 (gsInitList180 603)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 603, (runPrimalTours 603 169 44000 4 (runPrimalTours 603 130 1024 100 (gsInitList180 603))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 603, (runPrimalTours 603 170 44000 2 (runPrimalTours 603 169 44000 4 (runPrimalTours 603 130 1024 100 (gsInitList180 603)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h1 r hr
  have h3 : ∀ r ≤ 603, (runPrimalTours 603 171 44000 4 (runPrimalTours 603 170 44000 2 (runPrimalTours 603 169 44000 4 (runPrimalTours 603 130 1024 100 (gsInitList180 603))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 603 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 603) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 603) (le_refl 603)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 603) (le_refl 603)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 179534579 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 603 W14_D_FIN W14_EPS_172
            (runCone 603 w14OuterCone (gsSchedUQ24_180 603 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 603 W14_D_FIN W14_EPS_172 (runCone 603 w14OuterCone c172_out) := hmono_n
      _ = 179534579 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((179534579 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2107244 * 2107244 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
