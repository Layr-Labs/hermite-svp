import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 593` Hermite Multiplier (`gamma = 1930789 / 10000 = 193.078900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x6 -> 171x3 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `176600259` (`gamma_exact = 193.078695 <= 193.078900`).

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
def W14_GAMMA_NUM : Nat := 1930789
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 20 W14_EPS_172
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
[0, 1495325696, 2985599616, 4470821760, 5950992128, 7426110720, 8896177536, 10361192576, 11821155840, 13276067328,
  14725927040, 16170734976, 17610491136, 19045195520, 20474848128, 21899448960, 23318998016, 24733495296, 26142940800, 27547334528,
  28946676480, 30340966656, 31730205056, 33114391680, 34493526528, 35867609600, 37236640896, 38600620416, 39959548160, 41313424128,
  42662248320, 44006020736, 45344741376, 46678410240, 48007027328, 49330592640, 50649106176, 51962567936, 53270977920, 54574336128,
  55872642560, 57165897216, 58454100096, 59737251200, 61015350528, 62288398080, 63556393856, 64819337856, 66077230080, 67330070528,
  68577859200, 69820596096, 71058281216, 72290914560, 73518496128, 74741025920, 75958503936, 77170930176, 78378304640, 79580627328,
  80777898240, 81970117376, 83157284736, 84339400320, 85516464128, 86688476160, 87855436416, 89017344896, 90174201600, 91326006528,
  92472759680, 93614461056, 94751110656, 95882708480, 97009254528, 98130748800, 99247191296, 100358582016, 101464920960, 102566208128,
  103662443520, 104753627136, 105839758976, 106920839040, 107996867328, 109067843840, 110133768576, 111194641536, 112250462720, 113301232128,
  114346949760, 115387615616, 116423229696, 117453792000, 118479302528, 119499761280, 120515168256, 121525523456, 122530826880, 123531078528,
  124526278400, 125516426496, 126501522816, 127481567360, 128456560128, 129426501120, 130391390336, 131351227776, 132306013440, 133255747328,
  134200429440, 135140059776, 136074638336, 137004165120, 137928640128, 138848063360, 139762434816, 140671754496, 141576022400, 142475238528,
  143369402880, 144258515456, 145142576256, 146021585280, 146895542528, 147764448000, 148628301696, 149487103616, 150340853760, 151189552128,
  152033198720, 152871793536, 153705336576, 154533827840, 155357267328, 156175655040, 156988990976, 157797275136, 158600507520, 159398688128,
  160191816960, 160979894016, 161762919296, 162540892800, 163313814528, 164081684480, 164844502656, 165602269056, 166354983680, 167102646528,
  167845257600, 168582816896, 169315324416, 170042780160, 170765184128, 171482536320, 172194836736, 172902085376, 173604282240, 174301427328,
  174993520640, 175680562176, 176362551936, 177039489920, 177711376128, 178378210560, 179039993216, 179696724096, 180348403200, 180995030528,
  181636606080, 182273129856, 182904601856, 183531022080, 184152390528, 184768707200, 185379972096, 185986185216, 186587346560, 187183456128,
  187774513920, 188360519936, 188941474176, 189517376640, 190088227328, 190654026240, 191214773376, 191770468736, 192321112320, 192866704128,
  193407244160, 193942732416, 194473168896, 194998553600, 195518886528, 196034167680, 196544397056, 197049574656, 197549700480, 198044774528,
  198534796800, 199019767296, 199499686016, 199974552960, 200444368128, 200909131520, 201368843136, 201823502976, 202273111040, 202717667328,
  203157171840, 203591624576, 204021025536, 204445374720, 204864672128, 205278917760, 205688111616, 206092253696, 206491344000, 206885382528,
  207274369280, 207658304256, 208037187456, 208411018880, 208779798528, 209143526400, 209502202496, 209855826816, 210204399360, 210547920128,
  210886389120, 211219806336, 211548171776, 211871485440, 212189747328, 212502957440, 212811115776, 213114222336, 213412277120, 213705280128,
  213993231360, 214276130816, 214553978496, 214826774400, 215094518528, 215357210880, 215614851456, 215867440256, 216114977280, 216357462528,
  216594896000, 216827277696, 217054607616, 217276885760, 217494112128, 217706286720, 217913409536, 218115480576, 218312499840, 218504467328,
  218691383040, 218873246976, 219050059136, 219221819520, 219388528128, 219550184960, 219706790016, 219858343296, 220004844800, 220146294528,
  220282692480, 220414038656, 220540333056, 220661575680, 220777766528, 220888905600, 220994992896, 221096028416, 221192012160, 221282944128,
  221368824320, 221449652736, 221525429376, 221596154240, 221661827328, 221722448640, 221778018176, 221828535936, 221874001920, 221914416128,
  221949778560, 221980089216, 222005348096, 222025555200, 222040710528, 222050814080, 222055865856, 222055865856, 222050814080, 222040710528,
  222025555200, 222005348096, 221980089216, 221949778560, 221914416128, 221874001920, 221828535936, 221778018176, 221722448640, 221661827328,
  221596154240, 221525429376, 221449652736, 221368824320, 221282944128, 221192012160, 221096028416, 220994992896, 220888905600, 220777766528,
  220661575680, 220540333056, 220414038656, 220282692480, 220146294528, 220004844800, 219858343296, 219706790016, 219550184960, 219388528128,
  219221819520, 219050059136, 218873246976, 218691383040, 218504467328, 218312499840, 218115480576, 217913409536, 217706286720, 217494112128,
  217276885760, 217054607616, 216827277696, 216594896000, 216357462528, 216114977280, 215867440256, 215614851456, 215357210880, 215094518528,
  214826774400, 214553978496, 214276130816, 213993231360, 213705280128, 213412277120, 213114222336, 212811115776, 212502957440, 212189747328,
  211871485440, 211548171776, 211219806336, 210886389120, 210547920128, 210204399360, 209855826816, 209502202496, 209143526400, 208779798528,
  208411018880, 208037187456, 207658304256, 207274369280, 206885382528, 206491344000, 206092253696, 205688111616, 205278917760, 204864672128,
  204445374720, 204021025536, 203591624576, 203157171840, 202717667328, 202273111040, 201823502976, 201368843136, 200909131520, 200444368128,
  199974552960, 199499686016, 199019767296, 198534796800, 198044774528, 197549700480, 197049574656, 196544397056, 196034167680, 195518886528,
  194998553600, 194473168896, 193942732416, 193407244160, 192866704128, 192321112320, 191770468736, 191214773376, 190654026240, 190088227328,
  189517376640, 188941474176, 188360519936, 187774513920, 187183456128, 186587346560, 185986185216, 185379972096, 184768707200, 184152390528,
  183531022080, 182904601856, 182273129856, 181636606080, 180995030528, 180348403200, 179696724096, 179039993216, 178378210560, 177711376128,
  177039489920, 176362551936, 175680562176, 174993520640, 174301427328, 173604282240, 172902085376, 172194836736, 171482536320, 170765184128,
  170042780160, 169315324416, 168582816896, 167845257600, 167102646528, 166354983680, 165602269056, 164844502656, 164081684480, 163313814528,
  162540892800, 161762919296, 160979894016, 160191816960, 159398688128, 158600507520, 157797275136, 156988990976, 156175655040, 155357267328,
  154533827840, 153705336576, 152871793536, 152033198720, 151189552128, 150340853760, 149487103616, 148628301696, 147764448000, 146895542528,
  146021585280, 145142576256, 144258515456, 143369402880, 142475238528, 141576022400, 140671754496, 139762434816, 138848063360, 137928640128,
  137004165120, 136074638336, 135140059776, 134200429440, 133255747328, 132306013440, 131351227776, 130391390336, 129426501120, 128456560128,
  127481567360, 126501522816, 125516426496, 124526278400, 123531078528, 122530826880, 121525523456, 120515168256, 119499761280, 118479302528,
  117453792000, 116423229696, 115387615616, 114346949760, 113301232128, 112250462720, 111194641536, 110133768576, 109067843840, 107996867328,
  106920839040, 105839758976, 104753627136, 103662443520, 102566208128, 101464920960, 100358582016, 99247191296, 98130748800, 97009254528,
  95882708480, 94751110656, 93614461056, 92472759680, 91326006528, 90174201600, 89017344896, 87855436416, 86688476160, 85516464128,
  84339400320, 83157284736, 81970117376, 80777898240, 79580627328, 78378304640, 77170930176, 75958503936, 74741025920, 73518496128,
  72290914560, 71058281216, 69820596096, 68577859200, 67330070528, 66077230080, 64819337856, 63556393856, 62288398080, 61015350528,
  59737251200, 58454100096, 57165897216, 55872642560, 54574336128, 53270977920, 51962567936, 50649106176, 49330592640, 48007027328,
  46678410240, 45344741376, 44006020736, 42662248320, 41313424128, 39959548160, 38600620416, 37236640896, 35867609600, 34493526528,
  33114391680, 31730205056, 30340966656, 28946676480, 27547334528, 26142940800, 24733495296, 23318998016, 21899448960, 20474848128,
  19045195520, 17610491136, 16170734976, 14725927040, 13276067328, 11821155840, 10361192576, 8896177536, 7426110720, 5950992128,
  4470821760, 2985599616, 1495325696, 0]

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
[0, 213935571, 427151565, 639647980, 851424816, 1062482071, 1272819745, 1482437837, 1691336346, 1899515273,
  2106974617, 2313714379, 2519734560, 2725035161, 2929616183, 3133477627, 3336619495, 3539041789, 3740744511, 3941727664,
  4141991250, 4341535273, 4540359736, 4738464643, 4935849997, 5132515803, 5328462066, 5523688790, 5718195980, 5911983642,
  6105051781, 6297400403, 6489029514, 6679939120, 6870129228, 7059599844, 7248350975, 7436382629, 7623694812, 7810287533,
  7996160798, 8181314616, 8365748994, 8549463940, 8732459462, 8914735569, 9096292268, 9277129567, 9457247475, 9636645999,
  9815325148, 9993284929, 10170525350, 10347046419, 10522848143, 10697930529, 10872293584, 11045937315, 11218861727, 11391066827,
  11562552620, 11733319111, 11903366304, 12072694203, 12241302812, 12409192132, 12576362166, 12742812914, 12908544376, 13073556551,
  13237849437, 13401423031, 13564277328, 13726412323, 13887828009, 14048524376, 14208501415, 14367759114, 14526297458, 14684116433,
  14841216023, 14997596209, 15153256974, 15308198297, 15462420159, 15615922538, 15768705414, 15920768764, 16072112566, 16222736798,
  16372641437, 16521826461, 16670291847, 16818037573, 16965063618, 17111369959, 17256956576, 17401823448, 17545970555, 17689397878,
  17832105398, 17974093097, 18115360959, 18255908967, 18395737106, 18534845363, 18673233724, 18810902177, 18947850712, 19084079319,
  19219587990, 19354376718, 19488445498, 19621794324, 19754423194, 19886332106, 20017521060, 20147990057, 20277739099, 20406768191,
  20535077338, 20662666547, 20789535827, 20915685188, 21041114642, 21165824202, 21289813882, 21413083699, 21535633670, 21657463815,
  21778574153, 21898964707, 22018635500, 22137586557, 22255817903, 22373329566, 22490121574, 22606193956, 22721546743, 22836179966,
  22950093658, 23063287853, 23175762585, 23287517889, 23398553801, 23508870359, 23618467599, 23727345560, 23835504281, 23942943800,
  24049664157, 24155665391, 24260947543, 24365510652, 24469354758, 24572479901, 24674886121, 24776573456, 24877541946, 24977791629,
  25077322544, 25176134727, 25274228214, 25371603041, 25468259241, 25564196848, 25659415893, 25753916406, 25847698416, 25940761949,
  26033107029, 26124733679, 26215641919, 26305831767, 26395303238, 26484056344, 26572091094, 26659407494, 26746005547, 26831885252,
  26917046604, 27001489593, 27085214207, 27168220428, 27250508233, 27332077594, 27412928479, 27493060848, 27572474657, 27651169854,
  27729146382, 27806404176, 27882943164, 27958763266, 28033864393, 28108246449, 28181909327, 28254852912, 28327077077, 28398581684,
  28469366585, 28539431619, 28608776611, 28677401372, 28745305698, 28812489369, 28878952147, 28944693811, 29009714159, 29074013007,
  29137590186, 29200445544, 29262578944, 29323990271, 29384679418, 29444646296, 29503890827, 29562412950, 29620212616, 29677289790,
  29733644450, 29789276586, 29844186200, 29898373305, 29951837927, 30004580102, 30056599876, 30107897306, 30158472458, 30208325409,
  30257456243, 30305865054, 30353551944, 30400517023, 30446760408, 30492282225, 30537082605, 30581161686, 30624519613, 30667156536,
  30709072612, 30750268001, 30790742869, 30830497386, 30869531726, 30907846067, 30945440591, 30982315488, 31018470959, 31053907208,
  31088624439, 31122622858, 31155902671, 31188464085, 31220307305, 31251432536, 31281839988, 31311529869, 31340502385, 31368757739,
  31396296133, 31423117764, 31449222826, 31474611511, 31499284006, 31523240494, 31546481154, 31569006158, 31590815675, 31611909867,
  31632288891, 31651952896, 31670902028, 31689136426, 31706656221, 31723461536, 31739552484, 31754929170, 31769591688, 31783540124,
  31796774552, 31809295034, 31821101622, 31832194357, 31842573266, 31852238363, 31861189649, 31869427112, 31876950726, 31883760448,
  31889856221, 31895237971, 31899905606, 31903859017, 31907098077, 31909622640, 31911432540, 31912527592, 31912907588, 31912572299,
  31911521473, 31909754835, 31907272085, 31904072897, 31900156919, 31895523772, 31890173047, 31884104307, 31877317083, 31869810875,
  31861585150, 31852639338, 31842972833, 31832584990, 31821475125, 31809642510, 31797086375, 31783805902, 31769800226, 31755068431,
  31739609545, 31723422539, 31706506325, 31688859749, 31670481588, 31651370546, 31631525249, 31610944238, 31589625961, 31567568768,
  31544770897, 31521230466, 31496945459, 31471913707, 31446132865, 31419600378, 31392318369, 31364289006, 31335514338, 31305996250,
  31275736675, 31244737509, 31213001331, 31180529360, 31147323421, 31113385305, 31078716763, 31043319510, 31007195223, 30970345542,
  30932772070, 30894476327, 30855459841, 30815724101, 30775270561, 30734100635, 30692215700, 30649617046, 30606305975, 30562283749,
  30517551593, 30472110692, 30425962143, 30379107054, 30331546494, 30283281493, 30234313041, 30184642089, 30134269548, 30083196287,
  30031423084, 29978950728, 29925779967, 29871911510, 29817346021, 29762084125, 29706127079, 29649476656, 29592133220, 29534097207,
  29475368894, 29415948513, 29355836369, 29295032603, 29233537310, 29171351270, 29108474479, 29044906885, 28980648388, 28915698840,
  28850058043, 28783725749, 28716701792, 28648985821, 28580577433, 28511476171, 28441681663, 28371193343, 28300010590, 28228132868,
  28155559440, 28082289952, 28008323692, 27933659737, 27858297102, 27782234737, 27705471528, 27628006454, 27549838266, 27470965643,
  27391387195, 27311101459, 27230107069, 27148402409, 27065985783, 26982855415, 26899009711, 26814446863, 26729164575, 26643160881,
  26556433626, 26468980386, 26380798955, 26291886680, 26202241202, 26111859608, 26020739170, 25928876959, 25836269909, 25742914856,
  25648808472, 25553947260, 25458327604, 25361945734, 25264797720, 25166879480, 25068186716, 24968715130, 24868460034, 24767416528,
  24665579495, 24562943580, 24459503176, 24355252414, 24250185134, 24144294874, 24037574843, 23930017983, 23821616738, 23712363133,
  23602248741, 23491264633, 23379401328, 23266648738, 23152996095, 23038431901, 22922943738, 22806518199, 22689140734, 22570795447,
  22451464851, 22331129505, 22209767565, 22087354120, 21963859473, 21839889178, 21715451157, 21590532031, 21465112816, 21339201453,
  21212795061, 21085984336, 20958594977, 20830707271, 20702318205, 20573424727, 20444023741, 20314112110, 20183686651, 20052744139,
  19921275398, 19789283016, 19656763625, 19523713807, 19390130095, 19256008970, 19121340669, 18986127765, 18850366577, 18714053379,
  18577184363, 18439749206, 18301750469, 18163184186, 18024046303, 17884332711, 17744039235, 17603161631, 17461695583, 17319629778,
  17176966688, 17033701775, 16889830420, 16745347923, 16600249503, 16454618066, 16308521990, 16161779937, 16014401519, 15866366457,
  15717669251, 15568319687, 15418296678, 15267594431, 15116302062, 14964318379, 14811637201, 14658252252, 14504157094, 14349345172,
  14193809809, 14037561302, 13880575488, 13722845246, 13564363260, 13405140085, 13245150040, 13084385336, 12922856681, 12760537137,
  12597475897, 12433626102, 12268959496, 12103467074, 11937139558, 11769967452, 11601961866, 11433091889, 11263347239, 11092717376,
  10921191419, 10748780680, 10575451145, 10401190957, 10225987928, 10049863800, 9872789423, 9694699414, 9515634321, 9335567672,
  9154462352, 8972344220, 8789153116, 8604924464, 8419583869, 8233152532, 8045601661, 7856910433, 7667062938, 7476034903,
  7283800851, 7090341885, 6895634370, 6699653806, 6502376469, 6303770048, 6103830507, 5902502515, 5699754243, 5495552133,
  5289860451, 5082641002, 4873854006, 4663455908, 4451401283, 4237640792, 4022132989, 3804806010, 3585598057, 3364442101,
  3141264620, 2915984925, 2688514591, 2458755056, 2226600760, 1991920608, 1754573635, 1514397739, 1271203334, 1024767899,
  774819774, 521027181, 262969653, 0]

private def eVec130 : List Nat :=
[0, 7428485, 14838300, 22229271, 29601230, 36954005, 44287430, 51601335, 58895556, 66169925,
  73424279, 80658455, 87872289, 95065620, 102238288, 109390133, 116520997, 123630723, 130719153, 137786133,
  144831508, 151855125, 158856831, 165836476, 172793909, 179728981, 186641544, 193531450, 200398554, 207242710,
  214063775, 220861605, 227636059, 234386995, 241114274, 247817758, 254497307, 261152786, 267784059, 274390991,
  280973449, 287531301, 294064414, 300572658, 307055905, 313514025, 319946892, 326354379, 332736361, 339092714,
  345423315, 351728042, 358006774, 364259391, 370485775, 376685807, 382859371, 389006351, 395126633, 401220102,
  407286647, 413326155, 419338517, 425323623, 431281365, 437211635, 443114327, 448989336, 454836558, 460655890,
  466447229, 472210474, 477945526, 483652285, 489330654, 494980536, 500601834, 506194454, 511758303, 517293286,
  522799314, 528276294, 533724138, 539142757, 544532063, 549891971, 555222394, 560523248, 565794451, 571035921,
  576247575, 581429336, 586581123, 591702859, 596794468, 601855873, 606887002, 611887779, 616858135, 621797996,
  626707294, 631585959, 636433924, 641251123, 646037489, 650792959, 655517468, 660210956, 664873361, 669504623,
  674104684, 678673485, 683210970, 687717083, 692191771, 696634980, 701046657, 705426753, 709775216, 714091998,
  718377051, 722630329, 726851785, 731041376, 735199059, 739324789, 743418528, 747480234, 751509868, 755507392,
  759472770, 763405965, 767306943, 771175669, 775012112, 778816240, 782588021, 786327427, 790034428, 793708998,
  797351110, 800960739, 804537859, 808082449, 811594484, 815073945, 818520811, 821935061, 825316679, 828665646,
  831981947, 835265565, 838516487, 841734699, 844920188, 848072943, 851192954, 854280210, 857334704, 860356427,
  863345373, 866301535, 869224910, 872115492, 874973279, 877798268, 880590459, 883349851, 886076444, 888770240,
  891431242, 894059451, 896654873, 899217512, 901747374, 904244465, 906708793, 909140367, 911539195, 913905287,
  916238654, 918539308, 920807261, 923042527, 925245118, 927415051, 929552341, 931657003, 933729056, 935768517,
  937775405, 939749739, 941691540, 943600828, 945477625, 947321954, 949133837, 950913299, 952660364, 954375057,
  956057405, 957707434, 959325172, 960910646, 962463885, 963984919, 965473778, 966930494, 968355099, 969747628,
  971108116, 972436600, 973733120, 974997714, 976230424, 977431292, 978600361, 979737676, 980843283, 981917229,
  982959563, 983970333, 984949590, 985897385, 986813772, 987698803, 988552535, 989375021, 990166320, 990926488,
  991655584, 992353669, 993020802, 993657044, 994262459, 994837110, 995381059, 995894373, 996377117, 996829357,
  997251161, 997642596, 998003732, 998334638, 998635384, 998906041, 999146681, 999357376, 999538200, 999689225,
  999810527, 999902179, 999964258, 999996839, 1000000000, 999973817, 999918369, 999833733, 999719989, 999577215,
  999405492, 999204901, 998975521, 998717435, 998430723, 998115469, 997771755, 997399664, 996999279, 996570684,
  996113963, 995629202, 995116484, 994575896, 994007523, 993411451, 992787766, 992136555, 991457905, 990751903,
  990018636, 989258193, 988470661, 987656129, 986814685, 985946417, 985051416, 984129770, 983181569, 982206901,
  981205858, 980178529, 979125004, 978045373, 976939728, 975808158, 974650755, 973467609, 972258812, 971024454,
  969764627, 968479423, 967168933, 965833248, 964472461, 963086662, 961675944, 960240399, 958780119, 957295196,
  955785721, 954251788, 952693487, 951110912, 949504154, 947873306, 946218460, 944539708, 942837143, 941110856,
  939360941, 937587488, 935790591, 933970341, 932126831, 930260153, 928370398, 926457660, 924522029, 922563598,
  920582458, 918578702, 916552420, 914503706, 912432650, 910339343, 908223957, 906086663, 903927627, 901747018,
  899545001, 897321742, 895077403, 892812147, 890526134, 888219525, 885892477, 883545149, 881177695, 878790271,
  876383030, 873956125, 871509708, 869043927, 866558932, 864054872, 861531892, 858990138, 856429754, 853850885,
  851253671, 848638254, 846004775, 843353372, 840684182, 837997344, 835292992, 832571261, 829832285, 827076197,
  824303128, 821513209, 818706570, 815883338, 813043642, 810187609, 807315364, 804427031, 801522735, 798602598,
  795666742, 792715289, 789748357, 786766067, 783768535, 780755881, 777728219, 774685665, 771628334, 768556340,
  765469795, 762368811, 759253499, 756123970, 752980333, 749822696, 746651168, 743465854, 740266861, 737054294,
  733828258, 730588856, 727336191, 724070366, 720791480, 717499636, 714194931, 710877466, 707547339, 704204647,
  700849486, 697481952, 694102141, 690710148, 687306065, 683889986, 680462003, 677022208, 673570691, 670107543,
  666632853, 663146710, 659649202, 656140417, 652620440, 649089359, 645547259, 641994224, 638430339, 634855687,
  631270351, 627674413, 624067954, 620451056, 616823799, 613186263, 609538526, 605880667, 602212764, 598534894,
  594847134, 591149560, 587442247, 583725271, 579998706, 576262625, 572517101, 568762208, 564998017, 561224600,
  557442028, 553650371, 549849700, 546040082, 542221588, 538394286, 534558243, 530713527, 526860204, 522998340,
  519128002, 515249254, 511362161, 507466787, 503563197, 499659607, 495756017, 491852427, 487948837, 484045247,
  480141657, 476238067, 472334477, 468430887, 464527297, 460623707, 456720117, 452816527, 448912937, 445009347,
  441105757, 437202167, 433298577, 429394987, 425491397, 421587807, 417684217, 413780627, 409877037, 405973447,
  402069857, 398166267, 394262677, 390359087, 386455497, 382551907, 378648317, 374744727, 370841137, 366937547,
  363033957, 359130367, 355226777, 351323187, 347419597, 343516007, 339612417, 335708826, 331805235, 327901644,
  323998053, 320094462, 316190871, 312287280, 308383689, 304480098, 300576507, 296672916, 292769325, 288865734,
  284962143, 281058552, 277154961, 273251370, 269347779, 265444188, 261540597, 257637006, 253733415, 249829824,
  245926233, 242022642, 238119051, 234215460, 230311869, 226408278, 222504687, 218601096, 214697505, 210793914,
  206890323, 202986732, 199083141, 195179550, 191275959, 187372368, 183468777, 179565186, 175661595, 171758004,
  167854413, 163950822, 160047231, 156143640, 152240049, 148336458, 144432867, 140529276, 136625685, 132722094,
  128818503, 124914912, 121011321, 117107730, 113204139, 109300548, 105396957, 101493366, 97589775, 93686184,
  89782593, 85879002, 81975411, 78071820, 74168229, 70264638, 66361047, 62457456, 58553865, 54650274,
  50746683, 46843092, 42939501, 39035910, 35132319, 31228728, 27325137, 23421546, 19517955, 15614364,
  11710773, 7807182, 3903591, 0]

private def u130 : List Nat :=
[0, 213935572, 427151566, 639647981, 851424817, 1062482072, 1272819746, 1482437838, 1691336347, 1899515274,
  2106974618, 2313714380, 2519734562, 2725035163, 2929616185, 3133477629, 3336619497, 3539041791, 3740744513, 3941727666,
  4141991252, 4341535275, 4540359738, 4738464645, 4935850000, 5132515806, 5328462069, 5523688793, 5718195983, 5911983645,
  6105051784, 6297400406, 6489029517, 6679939123, 6870129231, 7059599847, 7248350979, 7436382633, 7623694816, 7810287537,
  7996160802, 8181314620, 8365748998, 8549463944, 8732459466, 8914735573, 9096292272, 9277129571, 9457247479, 9636646004,
  9815325153, 9993284934, 10170525355, 10347046424, 10522848148, 10697930534, 10872293589, 11045937320, 11218861732, 11391066832,
  11562552625, 11733319116, 11903366310, 12072694209, 12241302818, 12409192138, 12576362172, 12742812920, 12908544382, 13073556557,
  13237849443, 13401423037, 13564277334, 13726412329, 13887828015, 14048524382, 14208501422, 14367759121, 14526297465, 14684116440,
  14841216030, 14997596216, 15153256981, 15308198304, 15462420166, 15615922545, 15768705421, 15920768771, 16072112573, 16222736805,
  16372641444, 16521826468, 16670291855, 16818037581, 16965063626, 17111369967, 17256956584, 17401823456, 17545970563, 17689397886,
  17832105406, 17974093105, 18115360967, 18255908975, 18395737114, 18534845371, 18673233732, 18810902185, 18947850720, 19084079328,
  19219587999, 19354376727, 19488445507, 19621794333, 19754423203, 19886332115, 20017521069, 20147990066, 20277739108, 20406768200,
  20535077347, 20662666556, 20789535836, 20915685197, 21041114651, 21165824211, 21289813891, 21413083708, 21535633680, 21657463825,
  21778574163, 21898964717, 22018635510, 22137586567, 22255817913, 22373329576, 22490121584, 22606193966, 22721546753, 22836179976,
  22950093668, 23063287863, 23175762595, 23287517899, 23398553811, 23508870369, 23618467609, 23727345570, 23835504291, 23942943810,
  24049664167, 24155665402, 24260947554, 24365510663, 24469354769, 24572479912, 24674886132, 24776573467, 24877541957, 24977791640,
  25077322555, 25176134738, 25274228225, 25371603052, 25468259252, 25564196859, 25659415904, 25753916417, 25847698427, 25940761960,
  26033107040, 26124733690, 26215641930, 26305831778, 26395303249, 26484056355, 26572091105, 26659407505, 26746005558, 26831885263,
  26917046615, 27001489605, 27085214219, 27168220440, 27250508245, 27332077606, 27412928491, 27493060860, 27572474669, 27651169866,
  27729146394, 27806404188, 27882943176, 27958763278, 28033864405, 28108246461, 28181909339, 28254852924, 28327077089, 28398581696,
  28469366597, 28539431631, 28608776623, 28677401384, 28745305710, 28812489381, 28878952159, 28944693823, 29009714171, 29074013019,
  29137590198, 29200445556, 29262578956, 29323990283, 29384679430, 29444646308, 29503890839, 29562412962, 29620212628, 29677289802,
  29733644462, 29789276598, 29844186212, 29898373317, 29951837939, 30004580114, 30056599888, 30107897318, 30158472470, 30208325421,
  30257456255, 30305865066, 30353551956, 30400517035, 30446760420, 30492282237, 30537082617, 30581161698, 30624519625, 30667156548,
  30709072624, 30750268013, 30790742881, 30830497398, 30869531738, 30907846079, 30945440603, 30982315500, 31018470971, 31053907220,
  31088624451, 31122622870, 31155902683, 31188464097, 31220307317, 31251432548, 31281840000, 31311529881, 31340502397, 31368757751,
  31396296145, 31423117776, 31449222838, 31474611523, 31499284018, 31523240506, 31546481166, 31569006170, 31590815687, 31611909879,
  31632288903, 31651952908, 31670902040, 31689136438, 31706656233, 31723461548, 31739552496, 31754929182, 31769591700, 31783540136,
  31796774564, 31809295046, 31821101634, 31832194369, 31842573278, 31852238375, 31861189661, 31869427124, 31876950738, 31883760460,
  31889856233, 31895237983, 31899905618, 31903859029, 31907098089, 31909622652, 31911432552, 31912527604, 31912907600, 31912572311,
  31911521485, 31909754847, 31907272097, 31904072909, 31900156931, 31895523784, 31890173059, 31884104319, 31877317095, 31869810887,
  31861585162, 31852639350, 31842972845, 31832585002, 31821475137, 31809642522, 31797086387, 31783805914, 31769800238, 31755068443,
  31739609557, 31723422551, 31706506337, 31688859761, 31670481600, 31651370558, 31631525261, 31610944250, 31589625973, 31567568780,
  31544770909, 31521230478, 31496945470, 31471913718, 31446132876, 31419600389, 31392318380, 31364289017, 31335514349, 31305996261,
  31275736686, 31244737520, 31213001342, 31180529371, 31147323432, 31113385316, 31078716774, 31043319521, 31007195234, 30970345553,
  30932772081, 30894476338, 30855459852, 30815724112, 30775270572, 30734100646, 30692215711, 30649617057, 30606305986, 30562283760,
  30517551604, 30472110703, 30425962154, 30379107065, 30331546505, 30283281504, 30234313052, 30184642099, 30134269558, 30083196297,
  30031423094, 29978950738, 29925779977, 29871911520, 29817346031, 29762084135, 29706127089, 29649476666, 29592133230, 29534097217,
  29475368904, 29415948523, 29355836379, 29295032613, 29233537320, 29171351280, 29108474489, 29044906895, 28980648398, 28915698850,
  28850058053, 28783725759, 28716701802, 28648985831, 28580577443, 28511476180, 28441681672, 28371193352, 28300010599, 28228132877,
  28155559449, 28082289961, 28008323701, 27933659746, 27858297111, 27782234746, 27705471537, 27628006463, 27549838275, 27470965652,
  27391387204, 27311101468, 27230107078, 27148402418, 27065985792, 26982855424, 26899009720, 26814446872, 26729164584, 26643160890,
  26556433634, 26468980394, 26380798963, 26291886688, 26202241210, 26111859616, 26020739178, 25928876967, 25836269917, 25742914864,
  25648808480, 25553947268, 25458327612, 25361945742, 25264797728, 25166879488, 25068186724, 24968715138, 24868460042, 24767416536,
  24665579503, 24562943588, 24459503184, 24355252422, 24250185141, 24144294881, 24037574850, 23930017990, 23821616745, 23712363140,
  23602248748, 23491264640, 23379401335, 23266648745, 23152996102, 23038431908, 22922943745, 22806518206, 22689140741, 22570795454,
  22451464858, 22331129512, 22209767572, 22087354127, 21963859480, 21839889184, 21715451163, 21590532037, 21465112822, 21339201459,
  21212795067, 21085984342, 20958594983, 20830707277, 20702318211, 20573424733, 20444023747, 20314112116, 20183686657, 20052744145,
  19921275404, 19789283022, 19656763631, 19523713813, 19390130101, 19256008976, 19121340675, 18986127770, 18850366582, 18714053384,
  18577184368, 18439749211, 18301750474, 18163184191, 18024046308, 17884332716, 17744039240, 17603161636, 17461695588, 17319629783,
  17176966693, 17033701780, 16889830425, 16745347928, 16600249508, 16454618071, 16308521995, 16161779942, 16014401523, 15866366461,
  15717669255, 15568319691, 15418296682, 15267594435, 15116302066, 14964318383, 14811637205, 14658252256, 14504157098, 14349345176,
  14193809813, 14037561306, 13880575492, 13722845250, 13564363264, 13405140089, 13245150044, 13084385340, 12922856685, 12760537140,
  12597475900, 12433626105, 12268959499, 12103467077, 11937139561, 11769967455, 11601961869, 11433091892, 11263347242, 11092717379,
  10921191422, 10748780683, 10575451148, 10401190960, 10225987931, 10049863803, 9872789426, 9694699417, 9515634324, 9335567675,
  9154462355, 8972344222, 8789153118, 8604924466, 8419583871, 8233152534, 8045601663, 7856910435, 7667062940, 7476034905,
  7283800853, 7090341887, 6895634372, 6699653808, 6502376471, 6303770050, 6103830509, 5902502517, 5699754245, 5495552135,
  5289860453, 5082641004, 4873854007, 4663455909, 4451401284, 4237640793, 4022132990, 3804806011, 3585598058, 3364442102,
  3141264621, 2915984926, 2688514592, 2458755057, 2226600761, 1991920609, 1754573636, 1514397740, 1271203335, 1024767900,
  774819775, 521027182, 262969654, 0]

private def c170_out : List Nat :=
[0, 182179563, 363748705, 544707369, 725055499, 904793040, 1083919938, 1262436141, 1440341596, 1617636253,
  1794320062, 1970392974, 2145854941, 2320705916, 2494945852, 2668574705, 2841592429, 3013998981, 3185794317, 3356978395,
  3527551173, 3697512610, 3866862664, 4035601296, 4203728465, 4371244132, 4538148258, 4704440804, 4870121731, 5035191001,
  5199648577, 5363494420, 5526728492, 5689350756, 5851361173, 6012759706, 6173546316, 6333720965, 6493283614, 6652234224,
  6810572756, 6968299170, 7125413425, 7281915481, 7437805296, 7593082827, 7747748031, 7901800864, 8055241281, 8208069235,
  8360284679, 8511887565, 8662877843, 8813255461, 8963020366, 9112172504, 9260711819, 9408638253, 9555951746, 9702652236,
  9848739659, 9994213948, 10139075035, 10283322849, 10426957315, 10569978357, 10712385896, 10854179848, 10995360128, 11135926646,
  11275879310, 11415218022, 11553942682, 11692053184, 11829549420, 11966431275, 12102698631, 12238351363, 12373389342, 12507812433,
  12641620495, 12774813379, 12907390932, 13039352991, 13170699386, 13301429940, 13431544465, 13561042784, 13689924729, 13818190145,
  13945838889, 14072870828, 14199285838, 14325083803, 14450264616, 14574828179, 14698774402, 14822103204, 14944814512, 15066908260,
  15188384390, 15309242853, 15429483606, 15549106614, 15668111848, 15786499288, 15904268919, 16021420733, 16137954729, 16253870911,
  16369169291, 16483849886, 16597912721, 16711357826, 16824185237, 16936394995, 17047987145, 17158961740, 17269318835, 17379058492,
  17488180777, 17596685760, 17704573516, 17811844124, 17918497667, 18024534232, 18129953910, 18234756796, 18338942990, 18442512593,
  18545465711, 18647802452, 18749522927, 18850627254, 18951115550, 19050987934, 19150244529, 19248885460, 19346910854, 19444320840,
  19541115549, 19637295114, 19732859669, 19827809351, 19922144298, 20015864648, 20108970541, 20201462118, 20293339520, 20384602890,
  20475252371, 20565288107, 20654710241, 20743518916, 20831714277, 20919296467, 21006265629, 21092621906, 21178365441, 21263496375,
  21348014849, 21431921002, 21515214973, 21597896899, 21679966916, 21761425158, 21842271758, 21922506849, 22002130568, 22081143049,
  22159544425, 22237334823, 22314514369, 22391083186, 22467041392, 22542389103, 22617126433, 22691253491, 22764770384, 22837677213,
  22909974075, 22981661062, 23052738260, 23123205752, 23193063615, 23262311919, 23330950730, 23398980109, 23466400109, 23533210777,
  23599412156, 23665004280, 23729987179, 23794360876, 23858125387, 23921280719, 23983826873, 24045763841, 24107091607, 24167810147,
  24227919428, 24287419406, 24346310030, 24404591239, 24462262962, 24519325118, 24575777614, 24631620349, 24686853211, 24741476075,
  24795488805, 24848891253, 24901683257, 24953864644, 25005435226, 25056394804, 25106743163, 25156480073, 25205605291, 25254118557,
  25302019596, 25349308115, 25395983806, 25442046343, 25487495380, 25532330555, 25576551484, 25620157763, 25663148970, 25705524659,
  25747284362, 25788427587, 25828953818, 25868862514, 25908153106, 25946824999, 25984877568, 26022310157, 26059122080, 26095312616,
  26130881010, 26165826469, 26200148162, 26233845216, 26266916713, 26299361689, 26331179129, 26362367966, 26392927072, 26422855259,
  26452151268, 26480813764, 26508841329, 26536232450, 26562985505, 26589098739, 26614573635, 26639411657, 26663614612, 26687184456,
  26710122578, 26732430350, 26754109098, 26775160156, 26795584839, 26815384442, 26834560243, 26853113473, 26871045373, 26888357163,
  26905050045, 26921125202, 26936583772, 26951426847, 26965655553, 26979271053, 26992274381, 27004666525, 27016448564, 27027621530,
  27038186465, 27048144531, 27057496674, 27066243791, 27074386790, 27081926616, 27088864137, 27095200203, 27100935642, 27106071264,
  27110607860, 27114546230, 27117887155, 27120631366, 27122779573, 27124332498, 27125290844, 27125655354, 27125426689, 27124605395,
  27123192061, 27121187256, 27118592079, 27115406596, 27111631346, 27107266847, 27102313596, 27096772069, 27090642721, 27083925984,
  27076622270, 27068731934, 27060255344, 27051192847, 27041544767, 27031311405, 27020493041, 27009089895, 26997102200, 26984530168,
  26971373987, 26957633820, 26943309771, 26928401956, 26912910468, 26896835376, 26880176723, 26862934529, 26845108787, 26826699466,
  26807706468, 26788129711, 26767969085, 26747224455, 26725895659, 26703982507, 26681485298, 26658404731, 26634740436, 26610492100,
  26585659292, 26560241553, 26534238484, 26507649562, 26480474236, 26452712480, 26424363674, 26395427166, 26365902269, 26335788263,
  26305084394, 26273789873, 26241903976, 26209425841, 26176354569, 26142689223, 26108428935, 26073572689, 26038119431, 26002068174,
  25965417781, 25928167408, 25890315942, 25851862111, 25812804595, 25773142030, 25732873002, 25691996171, 25650510023, 25608412993,
  25565703463, 25522379760, 25478440287, 25433883257, 25388706823, 25342909077, 25296488251, 25249442415, 25201769266, 25153466753,
  25104532681, 25054964649, 25004760423, 24953917427, 24902433310, 24850305296, 24797530750, 24744106882, 24690030798, 24635299525,
  24579909966, 24523858892, 24467142980, 24409758790, 24351702755, 24292971191, 24233560245, 24173466063, 24112684487, 24051211196,
  23989041696, 23926171311, 23862595165, 23798308178, 23733305042, 23667580212, 23601127886, 23533942051, 23466016306, 23397343923,
  23327917819, 23257730517, 23186774110, 23115040215, 23042519916, 22969203727, 22895081444, 22820142090, 22744373794, 22667763634,
  22590297447, 22511959543, 22432732350, 22352595885, 22271526096, 22190068506, 22108221375, 22026044542, 21943565253, 21860689087,
  21777414241, 21693734626, 21609652667, 21525166505, 21440274260, 21354974031, 21269259511, 21183133151, 21096592990, 21009637047,
  20922263320, 20834465263, 20746236247, 20657583314, 20568513591, 20479006467, 20389055083, 20298675987, 20207862286, 20116616520,
  20024960379, 19932858087, 19840302499, 19747296108, 19653846341, 19559940994, 19465577636, 19370753798, 19275467003, 19179714731,
  19083499537, 18986818872, 18889664982, 18792035211, 18693932146, 18595353100, 18496305992, 18396777441, 18296748459, 18196226986,
  18095210137, 17993788606, 17891788089, 17789288869, 17686287932, 17582782221, 17478768639, 17374244044, 17269205251, 17163649030,
  17057566204, 16950959356, 16843825115, 16736160060, 16627960721, 16519223574, 16409938854, 16300109129, 16189730714, 16078799880,
  15967312814, 15855259191, 15742641566, 15629455970, 15515698344, 15401364575, 15286450483, 15170951820, 15054864266, 14938176502,
  14820890996, 14703003205, 14584508505, 14465402191, 14345679476, 14225423262, 14104701920, 13983334107, 13861329429, 13738667602,
  13615343119, 13491365761, 13366714434, 13241383338, 13115461583, 12988847969, 12861536310, 12733520321, 12604793558, 12475349458,
  12345181336, 12214299481, 12082679723, 11950314932, 11817197783, 11683338822, 11548712359, 11413310595, 11277144229, 11140186313,
  11002486029, 10863996508, 10724689483, 10584555938, 10443586583, 10301771909, 10159123014, 10015608974, 9871219494, 9725944019,
  9579771655, 9432713698, 9284736118, 9135827043, 8985974268, 8835199517, 8683473621, 8530731179, 8377012719, 8222291747,
  8066531128, 7909756697, 7751908271, 7593021249, 7433021209, 7271929325, 7109716776, 6946362709, 6781851182, 6616157887,
  6449257310, 6281130517, 6111753832, 5941102712, 5769153386, 5595873495, 5421258949, 5245254360, 5067827838, 4888945759,
  4708572317, 4526669240, 4343196663, 4158110938, 3971366537, 3782914008, 3592711779, 3400687846, 3206780253, 3010921792,
  2813038737, 2613050162, 2410867366, 2206391463, 1999516501, 1790110908, 1578033123, 1363120275, 1145181756, 923993612,
  699282034, 470711663, 237854870, 0]

private def c171_out : List Nat :=
[0, 178757973, 356917159, 534477553, 711439150, 887801947, 1063565940, 1238731127, 1413297505, 1587265072,
  1760633827, 1933403768, 2105574895, 2277147208, 2448120706, 2618495389, 2788271257, 2957448311, 3126026551, 3294005978,
  3461386592, 3628168394, 3794351385, 3959935565, 4124920935, 4289307495, 4453095245, 4616284185, 4778874314, 4940865631,
  5102258135, 5263051825, 5423246697, 5582842749, 5741839978, 5900238379, 6058037947, 6215238677, 6371840562, 6527843594,
  6683247764, 6838053063, 6992259480, 7145867003, 7298875618, 7451285311, 7603096065, 7754307863, 7904920685, 8054934510,
  8204349315, 8353165076, 8501381765, 8648999354, 8796017812, 8942437105, 9088257198, 9233478052, 9378099627, 9522121879,
  9665544761, 9808368225, 9950592217, 10092216682, 10233241560, 10373666789, 10513492301, 10652718027, 10791343891, 10929369815,
  11066795716, 11203621505, 11339847089, 11475472370, 11610497244, 11744921602, 11878745329, 12011968302, 12144590394, 12276611468,
  12408031382, 12538849984, 12669067115, 12798682605, 12927696295, 13056108033, 13183917679, 13311125101, 13437730181, 13563732808,
  13689132880, 13813930302, 13938124989, 14061716861, 14184705848, 14307091887, 14428874921, 14550054901, 14670631786, 14790605540,
  14909976135, 15028743549, 15146907766, 15264468777, 15381426579, 15497781175, 15613532573, 15728680786, 15843225835, 15957167745,
  16070506548, 16183242280, 16295374982, 16406904701, 16517831487, 16628155396, 16737876488, 16846994826, 16955510478, 17063423516,
  17170734016, 17277442057, 17383547723, 17489051100, 17593952277, 17698251348, 17801948409, 17905043560, 18007536903, 18109428542,
  18210718584, 18311407141, 18411494325, 18510980250, 18609865032, 18708148790, 18805831643, 18902913712, 18999395121, 19095275994,
  19190556456, 19285236634, 19379316656, 19472796651, 19565676748, 19657957077, 19749637768, 19840718951, 19931200757, 20021083318,
  20110366764, 20199051225, 20287136832, 20374623714, 20461512000, 20547801818, 20633493296, 20718586560, 20803081735, 20886978945,
  20970278313, 21052979959, 21135084002, 21216590559, 21297499745, 21377811676, 21457526471, 21536644246, 21615165115, 21693089187,
  21770416569, 21847147364, 21923281671, 21998819586, 22073761203, 22148106613, 22221855901, 22295009147, 22367566428, 22439527814,
  22510893372, 22581663162, 22651837240, 22721415655, 22790398451, 22858785666, 22926577332, 22993773474, 23060374112, 23126379257,
  23191788917, 23256603093, 23320821777, 23384444954, 23447472602, 23509904689, 23571741176, 23632982015, 23693627149, 23753676512,
  23813130028, 23871987613, 23930249172, 23987914600, 24044983781, 24101456589, 24157332888, 24212612530, 24267295354, 24321381187,
  24374869845, 24427761129, 24480054829, 24531750720, 24582848563, 24633348105, 24683249078, 24732551198, 24781254166, 24829357666,
  24876861366, 24923764914, 24970067943, 25015770065, 25060870873, 25105369941, 25149266821, 25192561045, 25235252122, 25277339537,
  25318822751, 25359701200, 25399974293, 25439641412, 25478701909, 25517155108, 25555000299, 25592236742, 25628863659, 25664880238,
  25700285625, 25735078928, 25769259209, 25802825485, 25835776722, 25868111833, 25899829675, 25930929040, 25961408653, 25991267164,
  26020503140, 26049115052, 26077101266, 26104460016, 26131192714, 26157300753, 26182785508, 26207648695, 26231892181, 26255517269,
  26278525244, 26300917348, 26322694829, 26343858918, 26364410828, 26384351752, 26403682841, 26422405252, 26440520125, 26458028582,
  26474931726, 26491230615, 26506926262, 26522019716, 26536512062, 26550404256, 26563697211, 26576391929, 26588489367, 26599990492,
  26610896391, 26621207936, 26630925951, 26640051271, 26648584770, 26656527244, 26663879471, 26670642210, 26676816201, 26682402164,
  26687400832, 26691812917, 26695639081, 26698879968, 26701536234, 26703608513, 26705097483, 26706003740, 26706327765, 26706070083,
  26705231199, 26703812145, 26701812928, 26699234025, 26696075891, 26692338962, 26688023653, 26683130357, 26677659448, 26671611277,
  26664986141, 26657784349, 26650006190, 26641651930, 26632721813, 26623216062, 26613134841, 26602478328, 26591246679, 26579440027,
  26567058481, 26554102090, 26540570917, 26526465003, 26511784363, 26496528989, 26480698848, 26464293883, 26447314012, 26429759086,
  26411628973, 26392923515, 26373642527, 26353785798, 26333353090, 26312344651, 26290761129, 26268602106, 26245867223, 26222556004,
  26198667945, 26174202601, 26149159407, 26123537767, 26097337609, 26070558271, 26043199057, 26015259240, 25986738058, 25957634717,
  25927948386, 25897678301, 25866823561, 25835383228, 25803356326, 25770741948, 25737539041, 25703746512, 25669363339, 25634388346,
  25598820653, 25562659111, 25525902412, 25488549202, 25450598083, 25412047607, 25372896401, 25333142919, 25292785563, 25251822684,
  25210252578, 25168073616, 25125283982, 25081881799, 25037865131, 24993232179, 24947980985, 24902109220, 24855614806, 24808495520,
  24760748938, 24712372799, 24663364504, 24613721676, 24563441517, 24512521369, 24460958421, 24408749756, 24355892382, 24302383182,
  24248218907, 24193396217, 24137911654, 24081761635, 24024942459, 23967450259, 23909281166, 23850431009, 23790895456, 23730670003,
  23669749963, 23608130453, 23545806384, 23482772444, 23419023083, 23354552497, 23289354671, 23223423204, 23156751372, 23089332095,
  23021157905, 22952220903, 22882512719, 22812024452, 22740746635, 22668669086, 22595780855, 22522070103, 22447523947, 22372128268,
  22295867429, 22218723924, 22140677848, 22061705250, 21982346583, 21902600115, 21822464106, 21741998395, 21661230228, 21580065183,
  21498501458, 21416532965, 21334162128, 21251387088, 21168205964, 21084616857, 21000613458, 20916198219, 20831369180, 20746124358,
  20660461752, 20574374817, 20487856922, 20400915111, 20313556510, 20225760507, 20137520245, 20048852270, 19959749691, 19870215046,
  19780270026, 19689878855, 19599034389, 19507739120, 19416000475, 19323806249, 19231154012, 19138041296, 19044465623, 18950424473,
  18855920400, 18760950856, 18665508087, 18569589437, 18473197494, 18376329569, 18278993583, 18181176153, 18082858293, 17984047941,
  17884742214, 17785031804, 17684742408, 17583954310, 17482664494, 17380869904, 17278567443, 17175753969, 17072426297, 16968581198,
  16864209493, 16759313767, 16653890647, 16547936714, 16441448496, 16334422470, 16226848871, 16118730267, 16010062973, 15900843260,
  15791067316, 15680724814, 15569818310, 15458343836, 15346297331, 15233674683, 15120471712, 15006684171, 14892307739, 14777331096,
  14661756712, 14545580043, 14428796465, 14311401273, 14193389680, 14074844587, 13955834367, 13836177675, 13715884119, 13594933413,
  13473320051, 13351053814, 13228113608, 13104493633, 12980282999, 12855380507, 12729779969, 12603475102, 12476459461, 12348726483,
  12220269482, 12091098749, 11961190112, 11830536442, 11699130414, 11566982574, 11434067233, 11300376591, 11165921346, 11030674551,
  10894685389, 10757906989, 10620311086, 10481888662, 10342630428, 10202526876, 10061589103, 9919786184, 9777107825, 9633543472,
  9489082229, 9343735393, 9197468934, 9050270980, 8902129326, 8753065696, 8603050921, 8452019600, 8300012261, 8147002411,
  7992952913, 7837889604, 7681752299, 7524576398, 7366287480, 7206906717, 7046405290, 6884762344, 6721961938, 6557979764,
  6392790309, 6226374637, 6058709073, 5889769074, 5719530870, 5547962100, 5375058675, 5200765207, 5025049806, 4847878848,
  4669216527, 4489024571, 4307263115, 4123888511, 3938855231, 3752113823, 3563622716, 3373309905, 3181113433, 2986966094,
  2790794160, 2592516707, 2392045033, 2189280251, 1984116410, 1776421939, 1566055275, 1352853548, 1136626150, 917149127,
  694148671, 467289421, 236143749, 0]

private def c172_m0 : List Nat :=
[0, 176606393, 352621205, 528044460, 702876183, 877116398, 1050765129, 1223822402, 1396288242, 1568162675,
  1739445725, 1910137419, 2080237781, 2249746837, 2418664612, 2586991131, 2754726420, 2921870503, 3088423405, 3254385150,
  3419755762, 3584535266, 3748723684, 3912321039, 4075327354, 4237742651, 4399566951, 4560800274, 4721442641, 4881494071,
  5040954582, 5199824192, 5358102918, 5515790775, 5672887778, 5829393940, 5985309274, 6140633792, 6295367503, 6449510415,
  6603062536, 6756023872, 6908394426, 7060174201, 7211363198, 7361961415, 7511968849, 7661385496, 7810211348, 7958446396,
  8106090628, 8253144031, 8399606588, 8545478280, 8690759085, 8835448979, 8979547935, 9123055922, 9265972907, 9408298852,
  9550033718, 9691177460, 9831730031, 9971691380, 10111061451, 10249840184, 10388027515, 10525623374, 10662627689, 10799040380,
  10934861363, 11070090549, 11204727842, 11338773140, 11472226335, 11605087313, 11737355951, 11869032120, 12000115682, 12130606490,
  12260504388, 12389809229, 12518520874, 12646639194, 12774164067, 12901095382, 13027433039, 13153176946, 13278327018, 13402883178,
  13526845356, 13650213490, 13772987524, 13895167409, 14016753104, 14137744573, 14258141787, 14377944724, 14497153368, 14615767708,
  14733787740, 14851213465, 14968044891, 15084282029, 15199924897, 15314973518, 15429427920, 15543288135, 15656554203, 15769226167,
  15881304075, 15992787978, 16103677933, 16213974001, 16323676246, 16432784736, 16541299543, 16649220742, 16756548412, 16863282635,
  16969423497, 17074971085, 17179925492, 17284286811, 17388055140, 17491230579, 17593813230, 17695803197, 17797200586, 17898005509,
  17998218076, 18097838400, 18196866595, 18295302777, 18393147063, 18490399572, 18587060423, 18683129738, 18778607639, 18873494248,
  18967789689, 19061494086, 19154607564, 19247130248, 19339062262, 19430403731, 19521154781, 19611315536, 19700886121, 19789866659,
  19878257274, 19966058089, 20053269225, 20139890803, 20225922943, 20311365764, 20396219383, 20480483915, 20564159474, 20647246172,
  20729744119, 20811653424, 20892974192, 20973706529, 21053850546, 21133406348, 21212374039, 21290753718, 21368545482, 21445749424,
  21522365632, 21598394191, 21673835185, 21748688693, 21822954789, 21896633543, 21969725020, 22042229279, 22114146374, 22185476355,
  22256219265, 22326375143, 22395944020, 22464925922, 22533320868, 22601128872, 22668349941, 22734984075, 22801031269, 22866491511,
  22931364781, 22995651052, 23059350287, 23122462443, 23184987469, 23246925303, 23308275876, 23369039109, 23429214913, 23488803191,
  23547803836, 23606216729, 23664041742, 23721278736, 23777927562, 23833988058, 23889460051, 23944343356, 23998637775, 24052343098,
  24105459100, 24157985545, 24209922180, 24261268740, 24312024945, 24362190498, 24411765088, 24460748386, 24509140047, 24556939709,
  24604146991, 24650761494, 24696782799, 24742210468, 24787044043, 24831283043, 24874926966, 24917975286, 24960427453, 25002282892,
  25043541001, 25084201152, 25124262688, 25163724921, 25202587134, 25240848575, 25278508459, 25315565963, 25352020227, 25387870349,
  25423115385, 25457754343, 25491786184, 25525209814, 25558024084, 25590227781, 25621819626, 25652798265, 25683162261, 25712910084,
  25742040099, 25770550541, 25798442777, 25825718157, 25852378013, 25878423658, 25903856747, 25928679082, 25952891907, 25976496448,
  25999493888, 26021885417, 26043672208, 26064855416, 26085436178, 26105415589, 26124794750, 26143574745, 26161756640, 26179341483,
  26196330279, 26212723988, 26228523604, 26243730159, 26258344557, 26272367659, 26285800415, 26298643731, 26310898522, 26322565824,
  26333646458, 26344141200, 26354050835, 26363376187, 26372118005, 26380277018, 26387853938, 26394849457, 26401264249, 26407098999,
  26412354373, 26417030989, 26421129444, 26424650348, 26427594292, 26429961909, 26431753750, 26432970253, 26433611901, 26433679155,
  26433173002, 26432093409, 26430440811, 26428215623, 26425418238, 26422049031, 26418108356, 26413596545, 26408513910, 26402860709,
  26396637212, 26389843669, 26382480307, 26374547334, 26366044934, 26356973234, 26347332376, 26337122478, 26326343637, 26314995928,
  26303079363, 26290593971, 26277539756, 26263916701, 26249724762, 26234963873, 26219633944, 26203734858, 26187266436, 26170228512,
  26152620895, 26134443370, 26115695693, 26096377596, 26076489294, 26056031397, 26035003459, 26013405090, 25991235787, 25968495017,
  25945182306, 25921297061, 25896838658, 25871806996, 25846201386, 25820021105, 25793265400, 25765933484, 25738024537, 25709537704,
  25680472195, 25650827084, 25620601410, 25589794173, 25558404443, 25526431143, 25493873159, 25460729444, 25426998802, 25392680330,
  25357772856, 25322275052, 25286185545, 25249502915, 25212225696, 25174352495, 25135881747, 25096811837, 25057141097, 25016867805,
  24975990316, 24934506796, 24892415353, 24849714035, 24806401027, 24762474355, 24717931677, 24672770900, 24626989790, 24580585908,
  24533556981, 24485900398, 24437613771, 24388694291, 24339139290, 24288945947, 24238111337, 24186632459, 24134506187, 24081729267,
  24028298352, 23974209978, 23919460557, 23864046386, 23807963593, 23751208306, 23693776353, 23635663401, 23576864947, 23517376306,
  23457192597, 23396308736, 23334719415, 23272419092, 23209401970, 23145662044, 23081192925, 23015987901, 22950039908, 22883341494,
  22815884781, 22747661421, 22678662539, 22608878696, 22538299743, 22466914766, 22394711969, 22321678515, 22247800341, 22173061872,
  22097445676, 22020931934, 21943496806, 21865677314, 21787471752, 21708878389, 21629895485, 21550582879, 21470967817, 21390955878,
  21310545259, 21229729871, 21148512139, 21066890204, 20984862186, 20902426184, 20819575891, 20736313758, 20652637824, 20568546108,
  20484036608, 20399102778, 20313737989, 20227949283, 20141743787, 20055100890, 19968013733, 19880498863, 19792549389, 19704167850,
  19615375936, 19526137870, 19436446509, 19346304345, 19255718805, 19164677684, 19073178553, 18981218942, 18888796374, 18795908329,
  18702557362, 18608740923, 18514451259, 18419685714, 18324446876, 18228732057, 18132549176, 18035884852, 17938720097, 17841062851,
  17742910229, 17644352925, 17545216635, 17445581642, 17345444931, 17244803447, 17143654091, 17041993722, 16939819156, 16837127162,
  16733908563, 16630165942, 16525895928, 16421095100, 16315759988, 16209887068, 16103466575, 15996501077, 15888986889, 15780920282,
  15672297443, 15563108047, 15453354649, 15343033280, 15232139881, 15120670339, 15008620474, 14895986038, 14782762711, 14668939174,
  14554517895, 14439494331, 14323863858, 14207621771, 14090763283, 13973371296, 13855514181, 13737010595, 13617870144, 13498072544,
  13377612288, 13256499157, 13134712057, 13012245188, 12889187660, 12765438273, 12640990840, 12515839078, 12389976542, 12263396669,
  12136092774, 12008075146, 11879319615, 11749819051, 11619566129, 11488571394, 11356809158, 11224271621, 11090969482, 10956875793,
  10822039736, 10686414442, 10549971644, 10412702326, 10274597198, 10135646751, 9995862083, 9855212270, 9713687017, 9571275769,
  9427967632, 9283773902, 9138660549, 8992615701, 8845627152, 8697716627, 8548854958, 8398976742, 8248122509, 8096265764,
  7943369371, 7789459167, 7634474968, 7478452173, 7321316360, 7163088703, 7003740381, 6843250541, 6681603241, 6518774173,
  6354737823, 6189475257, 6022962799, 5855175906, 5686090807, 5515675143, 5343924824, 5170784462, 4996222167, 4820204315,
  4642695100, 4463656250, 4283047900, 4100826402, 3916946227, 3731357925, 3544019923, 3354860217, 3163816851, 2970822617,
  2775803789, 2578679441, 2379360872, 2177749196, 1973738461, 1767197095, 1557983537, 1345934916, 1130860623, 912536706,
  690689355, 464983210, 234990643, 0]

private def c172_out : List Nat :=
[0, 176600609, 352609656, 528027166, 702853163, 877087672, 1050730718, 1223782326, 1396242521, 1568111328,
  1739388773, 1910074882, 2080169680, 2249673192, 2418585444, 2586906462, 2754636270, 2921774893, 3088322356, 3254278684,
  3419643900, 3584418029, 3748601094, 3912193118, 4075194123, 4237604131, 4399423164, 4560651243, 4721288388, 4881334617,
  5040789950, 5199654404, 5357927996, 5515610742, 5672702656, 5829203752, 5985114043, 6140433540, 6295162253, 6449300191,
  6602847360, 6755803767, 6908169416, 7059944309, 7211128446, 7361721827, 7511724449, 7661136307, 7809957394, 7958187700,
  8105827214, 8252875922, 8399333808, 8545200853, 8690477035, 8835162330, 8979256711, 9122760147, 9265672605, 9407994048,
  9549724436, 9690863725, 9831411868, 9971368813, 10110734504, 10249508882, 10387691882, 10525283436, 10662283469, 10798691904,
  10934508656, 11069733635, 11204366746, 11338407887, 11471856951, 11604713822, 11736978379, 11868650492, 11999730023, 12130216825,
  12260110742, 12389411628, 12518119344, 12646233760, 12773754754, 12900682216, 13027016045, 13152756150, 13277902446, 13402454855,
  13526413308, 13649777742, 13772548102, 13894724339, 14016306411, 14137294283, 14257687927, 14377487319, 14496692444, 14615303291,
  14733319856, 14850742140, 14967570150, 15083803899, 15199443404, 15314488688, 15428939778, 15542796708, 15656059517, 15768728248,
  15880802948, 15992283670, 16103170470, 16213463409, 16323162551, 16432267964, 16540779720, 16648697894, 16756022565, 16862753815,
  16968891730, 17074436398, 17179387910, 17283746360, 17387511846, 17490684468, 17593264328, 17695251530, 17796646181, 17897448391,
  17997658272, 18097275935, 18196301495, 18294735068, 18392576771, 18489826723, 18586485044, 18682551855, 18778027277, 18872911434,
  18967204449, 19060906445, 19154017548, 19246537882, 19338467572, 19429806744, 19520555522, 19610714031, 19700282395, 19789260738,
  19877649184, 19965447855, 20052656873, 20139276359, 20225306433, 20310747213, 20395598816, 20479861358, 20563534952, 20646619711,
  20729115744, 20811023160, 20892342064, 20973072563, 21053214767, 21132768782, 21211734711, 21290112653, 21367902705, 21445104960,
  21521719507, 21597746430, 21673185812, 21748037733, 21822302268, 21895979486, 21969069451, 22041572223, 22113487856, 22184816400,
  22255557898, 22325712388, 22395279901, 22464260464, 22532654096, 22600460811, 22667680615, 22734313509, 22800359487, 22865818537,
  22930690640, 22994975767, 23058673883, 23121784945, 23184308900, 23246245688, 23307595239, 23368357474, 23428532304, 23488119632,
  23547119350, 23605531340, 23663355474, 23720591613, 23777239608, 23833299297, 23888770506, 23943653051, 23997946733, 24051651342,
  24104766654, 24157292432, 24209228424, 24260574364, 24311329972, 24361494951, 24411068990, 24460051761, 24508442918, 24556242099,
  24603448923, 24650062990, 24696083883, 24741511162, 24786344369, 24830583024, 24874226625, 24917274645, 24959726535, 25001581719,
  25042839596, 25083499538, 25123560887, 25163022955, 25201885025, 25240146346, 25277806131, 25314863559, 25351317769, 25387167859,
  25422412884, 25457051854, 25491083728, 25524507413, 25557321759, 25589525554, 25621117519, 25652096299, 25682460458, 25712208466,
  25741338687, 25769849356, 25797741841, 25825017491, 25851677637, 25877723593, 25903157014, 25927979702, 25952192900, 25975797834,
  25998795687, 26021187650, 26042974895, 26064158577, 26084739833, 26104719757, 26124099450, 26142879996, 26161062462, 26178647896,
  26195637302, 26212031639, 26227831903, 26243039124, 26257654207, 26271678012, 26285111490, 26297955546, 26310211095, 26321879173,
  26332960602, 26343456156, 26353366621, 26362692821, 26371435504, 26379595400, 26387173220, 26394169657, 26400585384, 26406421086,
  26411677429, 26416355030, 26420454488, 26423976411, 26426921391, 26429290060, 26431082970, 26432300558, 26432943307, 26433011678,
  26432506658, 26431428215, 26429776782, 26427552775, 26424756587, 26421388592, 26417449144, 26412938576, 26407857199, 26402205271,
  26395983063, 26389190823, 26381828780, 26373897140, 26365396088, 26356325751, 26346686270, 26336477764, 26325700330, 26314354041,
  26302438911, 26289954968, 26276902217, 26263280639, 26249090191, 26234330807, 26219002396, 26203104843, 26186637967, 26169601602,
  26151995558, 26133819619, 26115073542, 26095757058, 26075870382, 26055414124, 26034387838, 26012791135, 25990623510, 25967884430,
  25944573422, 25920689893, 25896233219, 25871203298, 25845599441, 25819420926, 25792666999, 25765336873, 25737429728, 25708944709,
  25679881026, 25650237753, 25620013929, 25589208554, 25557820697, 25525849282, 25493293194, 25460151388, 25426422666, 25392106125,
  25357200593, 25321704743, 25285617200, 25248936546, 25211661314, 25173790111, 25135321372, 25096253481, 25056584771, 25016313520,
  24975438083, 24933956625, 24891867255, 24849168020, 24805857105, 24761932537, 24717391974, 24672233322, 24626454346, 24580052609,
  24533025836, 24485371418, 24437086965, 24388169670, 24338616863, 24288425724, 24237593328, 24186116673, 24133992634, 24081217957,
  24027789294, 23973703181, 23918956031, 23863544140, 23807463636, 23750710647, 23693281002, 23635170367, 23576374239, 23516887933,
  23456706568, 23395825060, 23334238101, 23271940149, 23208925407, 23145187869, 23080721146, 23015518527, 22949572947, 22882876955,
  22815422673, 22747201752, 22678205318, 22608423931, 22537847442, 22466464937, 22394264620, 22321233654, 22247357976, 22172622012,
  22097008328, 22020497106, 21943064507, 21865247543, 21787044509, 21708453674, 21629473298, 21550163220, 21470550686, 21390541275,
  21310133184, 21229320324, 21148105120, 21066485713, 20984460223, 20902026749, 20819178984, 20735919379, 20652245973, 20568156785,
  20483649813, 20398718511, 20313356250, 20227570072, 20141367104, 20054726735, 19967642106, 19880129764, 19792182818, 19703803807,
  19615014421, 19525778883, 19436090050, 19345950414, 19255367402, 19164328809, 19072832206, 18980875123, 18888455083, 18795569566,
  18702221127, 18608407217, 18514120082, 18419357066, 18324120756, 18228408465, 18132228112, 18035566316, 17938404089, 17840749371,
  17742599277, 17644044501, 17544910739, 17445278274, 17345144092, 17244505136, 17143358308, 17041700468, 16939528430, 16836838964,
  16733622893, 16629882800, 16525615314, 16420817014, 16315484430, 16209614038, 16103196073, 15996233103, 15888721443, 15780657364,
  15672037053, 15562850185, 15453099315, 15342780474, 15231889603, 15120422589, 15008375252, 14895743344, 14782522545, 14668701536,
  14554282785, 14439261749, 14323633804, 14207394245, 14090538285, 13973148826, 13855294239, 13736793181, 13617655258, 13497860186,
  13377402458, 13256291855, 13134507283, 13012042942, 12888987942, 12765241083, 12640796179, 12515646945, 12389786937, 12263209592,
  12135908225, 12007893125, 11879140122, 11749642086, 11619391692, 11488399485, 11356639777, 11224104768, 11090805157, 10956713996,
  10821880467, 10686257701, 10549817431, 10412550641, 10274448041, 10135500122, 9995717982, 9855070697, 9713547972, 9571139252,
  9427833643, 9283642441, 9138531616, 8992489296, 8845503276, 8697595279, 8548736138, 8398860451, 8248008746, 8096154529,
  7943260664, 7789352988, 7634371317, 7478351050, 7321217765, 7162992636, 7003646842, 6843159530, 6681514758, 6518688218,
  6354654396, 6189394358, 6022884428, 5855100063, 5686017492, 5515604356, 5343856565, 5170718731, 4996158964, 4820143640,
  4642636953, 4463600631, 4282994809, 4100775839, 3916898193, 3731312419, 3543976945, 3354819767, 3163778929, 2970787223,
  2775770923, 2578649103, 2379333062, 2177723914, 1973715707, 1767176869, 1557965839, 1345919746, 1130847982, 912526593,
  690681770, 464978154, 234988115, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 593 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 463 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101454759 102241230 1000000 tailC_130_1024 463 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 315698043930 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    315698043930 * 786471 ^ 100 ≤ 12 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 593, (runPrimalTours 593 130 1024 100 (gsInitList180 593)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 593) (b := 130) (epsP := 1024) (s_sub_b := 463) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101454759) (bp := 102241230) (p := 786471) (q := 1000000)
    (D := 1000000000) (A := 315698043930) (B := 12) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 593 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 423) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 593 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 422) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 593 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 421) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 593 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 421) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 593 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 593 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 593 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 593 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 593 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 593 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 593 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 593 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 176600259 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 593 W14_D_FIN W14_EPS_172 (runCone 593 w14OuterCone c172_out) = 176600259 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 176600259 D24 (1930789 * 1930789) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 593 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 593 593 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 593 593 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 593, (gsSchedUQ24_180 593 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 593 w14OuterStages = (runPrimalTours 593 172 W14_EPS_172 20 (runPrimalTours 593 171 W14_EPS_172 3 (runPrimalTours 593 170 W14_EPS_172 6 (runPrimalTours 593 130 W14_EPS_PRE 100 (gsInitList180 593))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 593 w14OuterStages = (runPrimalTours 593 172 44000 20 (runPrimalTours 593 171 44000 3 (runPrimalTours 593 170 44000 6 (runPrimalTours 593 130 1024 100 (gsInitList180 593))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 593, (runPrimalTours 593 170 44000 6 (runPrimalTours 593 130 1024 100 (gsInitList180 593))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 593, (runPrimalTours 593 171 44000 3 (runPrimalTours 593 170 44000 6 (runPrimalTours 593 130 1024 100 (gsInitList180 593)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 593 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 593) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 593) (le_refl 593)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 593) (le_refl 593)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 176600259 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 593 W14_D_FIN W14_EPS_172
            (runCone 593 w14OuterCone (gsSchedUQ24_180 593 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 593 W14_D_FIN W14_EPS_172 (runCone 593 w14OuterCone c172_out) := hmono_n
      _ = 176600259 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((176600259 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1930789 * 1930789 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
