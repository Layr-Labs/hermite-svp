import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 556` Hermite Multiplier (`gamma = 1398279 / 10000 = 139.827900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x5 -> 171x4 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `165772218` (`gamma_exact = 139.825761 <= 139.827900`).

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
def W14_GAMMA_NUM : Nat := 1398279
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1401867840, 2798683904, 4190448192, 5577160704, 6958821440, 8335430400, 9706987584, 11073492992, 12434946624,
  13791348480, 15142698560, 16488996864, 17830243392, 19166438144, 20497581120, 21823672320, 23144711744, 24460699392, 25771635264,
  27077519360, 28378351680, 29674132224, 30964860992, 32250537984, 33531163200, 34806736640, 36077258304, 37342728192, 38603146304,
  39858512640, 41108827200, 42354089984, 43594300992, 44829460224, 46059567680, 47284623360, 48504627264, 49719579392, 50929479744,
  52134328320, 53334125120, 54528870144, 55718563392, 56903204864, 58082794560, 59257332480, 60426818624, 61591252992, 62750635584,
  63904966400, 65054245440, 66198472704, 67337648192, 68471771904, 69600843840, 70724864000, 71843832384, 72957748992, 74066613824,
  75170426880, 76269188160, 77362897664, 78451555392, 79535161344, 80613715520, 81687217920, 82755668544, 83819067392, 84877414464,
  85930709760, 86978953280, 88022145024, 89060284992, 90093373184, 91121409600, 92144394240, 93162327104, 94175208192, 95183037504,
  96185815040, 97183540800, 98176214784, 99163836992, 100146407424, 101123926080, 102096392960, 103063808064, 104026171392, 104983482944,
  105935742720, 106882950720, 107825106944, 108762211392, 109694264064, 110621264960, 111543214080, 112460111424, 113371956992, 114278750784,
  115180492800, 116077183040, 116968821504, 117855408192, 118736943104, 119613426240, 120484857600, 121351237184, 122212564992, 123068841024,
  123920065280, 124766237760, 125607358464, 126443427392, 127274444544, 128100409920, 128921323520, 129737185344, 130547995392, 131353753664,
  132154460160, 132950114880, 133740717824, 134526268992, 135306768384, 136082216000, 136852611840, 137617955904, 138378248192, 139133488704,
  139883677440, 140628814400, 141368899584, 142103932992, 142833914624, 143558844480, 144278722560, 144993548864, 145703323392, 146408046144,
  147107717120, 147802336320, 148491903744, 149176419392, 149855883264, 150530295360, 151199655680, 151863964224, 152523220992, 153177425984,
  153826579200, 154470680640, 155109730304, 155743728192, 156372674304, 156996568640, 157615411200, 158229201984, 158837940992, 159441628224,
  160040263680, 160633847360, 161222379264, 161805859392, 162384287744, 162957664320, 163525989120, 164089262144, 164647483392, 165200652864,
  165748770560, 166291836480, 166829850624, 167362812992, 167890723584, 168413582400, 168931389440, 169444144704, 169951848192, 170454499904,
  170952099840, 171444648000, 171932144384, 172414588992, 172891981824, 173364322880, 173831612160, 174293849664, 174751035392, 175203169344,
  175650251520, 176092281920, 176529260544, 176961187392, 177388062464, 177809885760, 178226657280, 178638377024, 179045044992, 179446661184,
  179843225600, 180234738240, 180621199104, 181002608192, 181378965504, 181750271040, 182116524800, 182477726784, 182833876992, 183184975424,
  183531022080, 183872016960, 184207960064, 184538851392, 184864690944, 185185478720, 185501214720, 185811898944, 186117531392, 186418112064,
  186713640960, 187004118080, 187289543424, 187569916992, 187845238784, 188115508800, 188380727040, 188640893504, 188896008192, 189146071104,
  189391082240, 189631041600, 189865949184, 190095804992, 190320609024, 190540361280, 190755061760, 190964710464, 191169307392, 191368852544,
  191563345920, 191752787520, 191937177344, 192116515392, 192290801664, 192460036160, 192624218880, 192783349824, 192937428992, 193086456384,
  193230432000, 193369355840, 193503227904, 193632048192, 193755816704, 193874533440, 193988198400, 194096811584, 194200372992, 194298882624,
  194392340480, 194480746560, 194564100864, 194642403392, 194715654144, 194783853120, 194847000320, 194905095744, 194958139392, 195006131264,
  195049071360, 195086959680, 195119796224, 195147580992, 195170313984, 195187995200, 195200624640, 195208202304, 195210728192, 195208202304,
  195200624640, 195187995200, 195170313984, 195147580992, 195119796224, 195086959680, 195049071360, 195006131264, 194958139392, 194905095744,
  194847000320, 194783853120, 194715654144, 194642403392, 194564100864, 194480746560, 194392340480, 194298882624, 194200372992, 194096811584,
  193988198400, 193874533440, 193755816704, 193632048192, 193503227904, 193369355840, 193230432000, 193086456384, 192937428992, 192783349824,
  192624218880, 192460036160, 192290801664, 192116515392, 191937177344, 191752787520, 191563345920, 191368852544, 191169307392, 190964710464,
  190755061760, 190540361280, 190320609024, 190095804992, 189865949184, 189631041600, 189391082240, 189146071104, 188896008192, 188640893504,
  188380727040, 188115508800, 187845238784, 187569916992, 187289543424, 187004118080, 186713640960, 186418112064, 186117531392, 185811898944,
  185501214720, 185185478720, 184864690944, 184538851392, 184207960064, 183872016960, 183531022080, 183184975424, 182833876992, 182477726784,
  182116524800, 181750271040, 181378965504, 181002608192, 180621199104, 180234738240, 179843225600, 179446661184, 179045044992, 178638377024,
  178226657280, 177809885760, 177388062464, 176961187392, 176529260544, 176092281920, 175650251520, 175203169344, 174751035392, 174293849664,
  173831612160, 173364322880, 172891981824, 172414588992, 171932144384, 171444648000, 170952099840, 170454499904, 169951848192, 169444144704,
  168931389440, 168413582400, 167890723584, 167362812992, 166829850624, 166291836480, 165748770560, 165200652864, 164647483392, 164089262144,
  163525989120, 162957664320, 162384287744, 161805859392, 161222379264, 160633847360, 160040263680, 159441628224, 158837940992, 158229201984,
  157615411200, 156996568640, 156372674304, 155743728192, 155109730304, 154470680640, 153826579200, 153177425984, 152523220992, 151863964224,
  151199655680, 150530295360, 149855883264, 149176419392, 148491903744, 147802336320, 147107717120, 146408046144, 145703323392, 144993548864,
  144278722560, 143558844480, 142833914624, 142103932992, 141368899584, 140628814400, 139883677440, 139133488704, 138378248192, 137617955904,
  136852611840, 136082216000, 135306768384, 134526268992, 133740717824, 132950114880, 132154460160, 131353753664, 130547995392, 129737185344,
  128921323520, 128100409920, 127274444544, 126443427392, 125607358464, 124766237760, 123920065280, 123068841024, 122212564992, 121351237184,
  120484857600, 119613426240, 118736943104, 117855408192, 116968821504, 116077183040, 115180492800, 114278750784, 113371956992, 112460111424,
  111543214080, 110621264960, 109694264064, 108762211392, 107825106944, 106882950720, 105935742720, 104983482944, 104026171392, 103063808064,
  102096392960, 101123926080, 100146407424, 99163836992, 98176214784, 97183540800, 96185815040, 95183037504, 94175208192, 93162327104,
  92144394240, 91121409600, 90093373184, 89060284992, 88022145024, 86978953280, 85930709760, 84877414464, 83819067392, 82755668544,
  81687217920, 80613715520, 79535161344, 78451555392, 77362897664, 76269188160, 75170426880, 74066613824, 72957748992, 71843832384,
  70724864000, 69600843840, 68471771904, 67337648192, 66198472704, 65054245440, 63904966400, 62750635584, 61591252992, 60426818624,
  59257332480, 58082794560, 56903204864, 55718563392, 54528870144, 53334125120, 52134328320, 50929479744, 49719579392, 48504627264,
  47284623360, 46059567680, 44829460224, 43594300992, 42354089984, 41108827200, 39858512640, 38603146304, 37342728192, 36077258304,
  34806736640, 33531163200, 32250537984, 30964860992, 29674132224, 28378351680, 27077519360, 25771635264, 24460699392, 23144711744,
  21823672320, 20497581120, 19166438144, 17830243392, 16488996864, 15142698560, 13791348480, 12434946624, 11073492992, 9706987584,
  8335430400, 6958821440, 5577160704, 4190448192, 2798683904, 1401867840, 0]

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
[0, 200686972, 400654482, 599902536, 798431143, 996240310, 1193330045, 1389700356, 1585351251, 1780282739,
  1974494827, 2167987524, 2360760837, 2552814775, 2744149345, 2934764555, 3124660413, 3313836926, 3502294101, 3690031945,
  3877050464, 4063349665, 4248929554, 4433790136, 4617931416, 4801353398, 4984056086, 5166039484, 5347303593, 5527848416,
  5707673953, 5886780204, 6065167168, 6242834843, 6419783226, 6596012312, 6771522096, 6946312570, 7120383726, 7293735554,
  7466368041, 7638281174, 7809474938, 7979949317, 8149704292, 8318739846, 8487055958, 8654652609, 8821529777, 8987687442,
  9153125581, 9317844172, 9481843193, 9645122621, 9807682434, 9969522609, 10130643124, 10291043958, 10450725088, 10609686494,
  10767928155, 10925450051, 11082252163, 11238334472, 11393696960, 11548339611, 11702262408, 11855465336, 12007948382, 12159711532,
  12310754774, 12461078098, 12610681494, 12759564954, 12907728471, 13055172040, 13201895655, 13347899314, 13493183015, 13637746758,
  13781590544, 13924714375, 14067118256, 14208802192, 14349766190, 14490010259, 14629534409, 14768338651, 14906422999, 15043787468,
  15180432074, 15316356834, 15451561767, 15586046894, 15719812237, 15852857819, 15985183665, 16116789800, 16247676252, 16377843049,
  16507290220, 16636017796, 16764025808, 16891314289, 17017883273, 17143732794, 17268862887, 17393273588, 17516964935, 17639936964,
  17762189714, 17883723224, 18004537532, 18124632678, 18244008701, 18362665642, 18480603540, 18597822435, 18714322367, 18830103375,
  18945165499, 19059508778, 19173133250, 19286038953, 19398225925, 19509694201, 19620443817, 19730474806, 19839787202, 19948381036,
  20056256338, 20163413137, 20269851458, 20375571327, 20480572766, 20584855795, 20688420432, 20791266692, 20893394587, 20994804126,
  21095495315, 21195468157, 21294722651, 21393258791, 21491076569, 21588175972, 21684556982, 21780219576, 21875163726, 21969389399,
  22062896557, 22155685155, 22247755141, 22339106458, 22429739041, 22519652818, 22608847709, 22697323625, 22785080470, 22872118137,
  22958436510, 23044035463, 23128914859, 23213074549, 23296514372, 23379234153, 23461233703, 23542512818, 23623071278, 23702908844,
  23782025297, 23860420434, 23938094071, 24015046039, 24091276186, 24166784375, 24241570490, 24315634426, 24388976092, 24461595412,
  24533492324, 24604666779, 24675118742, 24744848191, 24813855116, 24882139519, 24949701413, 25016540824, 25082657788, 25148052351,
  25212724570, 25276674511, 25339902251, 25402407874, 25464191474, 25525253153, 25585593021, 25645211195, 25704107800, 25762282968,
  25819736838, 25876469554, 25932481266, 25987772130, 26042342308, 26096191965, 26149321271, 26201730400, 26253419530, 26304388843,
  26354638528, 26404168788, 26452979826, 26501071846, 26548445054, 26595099656, 26641035858, 26686253867, 26730753887, 26774536128,
  26817600798, 26859948103, 26901578246, 26942491429, 26982687848, 27022167699, 27060931173, 27098978457, 27136309734, 27172925182,
  27208824975, 27244009281, 27278478262, 27312232075, 27345270869, 27377594790, 27409203977, 27440098561, 27470278665, 27499744402,
  27528495876, 27556533183, 27583856408, 27610465625, 27636360896, 27661542273, 27686009797, 27709763495, 27732803381, 27755129455,
  27776741706, 27797640109, 27817824620, 27837295182, 27856051721, 27874094144, 27891422344, 27908036192, 27923935544, 27939120233,
  27953590073, 27967344858, 27980384358, 27992708321, 28004316472, 28015208511, 28025384112, 28034842923, 28043584565, 28051608629,
  28058914677, 28065502242, 28071370823, 28076519887, 28080948864, 28084657148, 28087644094, 28089909017, 28091451191, 28092269845,
  28092364161, 28091733274, 28090376267, 28088292170, 28085479953, 28081938528, 28077666741, 28072663369, 28066927116, 28060456608,
  28053250386, 28045306898, 28036624493, 28027201411, 28017035769, 28006125551, 27994468587, 27982062534, 27968904836, 27954997616,
  27940343042, 27924943162, 27908799863, 27891915077, 27874290700, 27855929311, 27836832129, 27817000979, 27796437651, 27775143898,
  27753121433, 27730371935, 27706897043, 27682698360, 27657777406, 27632135708, 27605774757, 27578696006, 27550900869, 27522390723,
  27493166858, 27463230576, 27432583139, 27401225772, 27369159660, 27336385900, 27302905600, 27268719829, 27233829617, 27198235954,
  27161939791, 27124942038, 27087243566, 27048845152, 27009747585, 26969951613, 26929457944, 26888267244, 26846380137, 26803797880,
  26760522246, 26716553599, 26671892375, 26626538851, 26580493259, 26533755904, 26486326927, 26438206423, 26389395172, 26339893170,
  26289700365, 26238816657, 26187241898, 26134975890, 26082018385, 26028369217, 25974028035, 25918994435, 25863267962, 25806848243,
  25749734712, 25691926748, 25633423815, 25574225176, 25514330477, 25453739006, 25392449840, 25330461994, 25267774418, 25204385998,
  25140295713, 25075502314, 25010004480, 24943800821, 24876889874, 24809270273, 24740940402, 24671898565, 24602142986, 24531672071,
  24460484012, 24388576513, 24315947608, 24242595142, 24168516691, 24093710048, 24018172562, 23941901873, 23864895068, 23787149418,
  23708661996, 23629429735, 23549449471, 23468717876, 23387231453, 23304986586, 23221979504, 23138206279, 23053662828, 22968344853,
  22882248056, 22795367748, 22707699031, 22619236787, 22529975661, 22439910046, 22349034073, 22257341582, 22164826111, 22071480869,
  21977298798, 21882272342, 21786393526, 21689653923, 21592044604, 21493556088, 21394178287, 21293900433, 21192711028, 21090597654,
  20987546904, 20883544228, 20778573730, 20672617923, 20565657366, 20457670215, 20348631559, 20238511701, 20127916195, 20016852963,
  19905308626, 19793264200, 19680727626, 19567696023, 19454260087, 19340245517, 19225732600, 19110718323, 18995199634, 18879173437,
  18762636595, 18645585925, 18528018202, 18409924250, 18291306657, 18172162054, 18052487025, 17932278102, 17811531766, 17690238254,
  17568400139, 17446013740, 17323075331, 17199581103, 17075520735, 16950896786, 16825705292, 16699942198, 16573603395, 16446684707,
  16319181892, 16191090633, 16062399617, 15933111316, 15803221192, 15672724626, 15541616918, 15409893287, 15277636639, 15144915352,
  15011548088, 14877544459, 14742884186, 14607561768, 14471586993, 14334938773, 14197611315, 14059693735, 13921084841, 13781778452,
  13641768292, 13501047923, 13359610790, 13217450216, 13074576498, 12930965473, 12786610020, 12641502823, 12495654437, 12349039181,
  12201649266, 12053495400, 11904550645, 11754864194, 11604389188, 11453097371, 11300979738, 11148027011, 10994229694, 10839598897,
  10684103709, 10527733848, 10370478774, 10212327606, 10053291656, 9893336910, 9732451511, 9570623271, 9407873932, 9244174344,
  9079459124, 8913768820, 8747076960, 8579346429, 8410603086, 8240786771, 8069932908, 7897967102, 7724910553, 7550734471,
  7375418032, 7198945326, 7021292080, 6842432817, 6662348639, 6481015912, 6298410137, 6114507589, 5929275957, 5742711205,
  5554758002, 5365384519, 5174557198, 4982240305, 4788395645, 4592983438, 4395960129, 4197280293, 3996894591, 3794761577,
  3590809387, 3384976223, 3177195056, 2967392364, 2755487458, 2541391913, 2325007167, 2106227660, 1884922297, 1660950113,
  1434149006, 1204329390, 971268744, 734695408, 494277604, 249594865, 0]

private def eVec130 : List Nat :=
[0, 8093531, 16163858, 24210777, 32234082, 40233570, 48209042, 56160296, 64087134, 71989358,
  79866774, 87719186, 95546401, 103348227, 111124475, 118874954, 126599479, 134297861, 141969918, 149615464,
  157234319, 164826301, 172391231, 179928932, 187439226, 194921940, 202376898, 209803930, 217202863, 224573528,
  231915758, 239229386, 246514245, 253770173, 260997006, 268194584, 275362746, 282501335, 289610193, 296689164,
  303738094, 310756831, 317745223, 324703119, 331630372, 338526834, 345392359, 352226802, 359030022, 365801876,
  372542225, 379250930, 385927854, 392572861, 399185817, 405766590, 412315048, 418831063, 425314505, 431765249,
  438183168, 444568140, 450920042, 457238754, 463524156, 469776131, 475994563, 482179337, 488330341, 494447462,
  500530591, 506579619, 512594440, 518574947, 524521037, 530432608, 536309557, 542151787, 547959200, 553731697,
  559469186, 565171572, 570838764, 576470672, 582067206, 587628278, 593153804, 598643699, 604097880, 609516266,
  614898776, 620245332, 625555858, 630830277, 636068516, 641270502, 646436164, 651565433, 656658240, 661714518,
  666734203, 671717230, 676663536, 681573062, 686445747, 691281533, 696080363, 700842182, 705566936, 710254573,
  714905041, 719518290, 724094272, 728632940, 733134249, 737598154, 742024611, 746413580, 750765020, 755078892,
  759355159, 763593784, 767794732, 771957970, 776083465, 780171185, 784221102, 788233187, 792207412, 796143752,
  800042181, 803902676, 807725215, 811509778, 815256343, 818964893, 822635410, 826267879, 829862283, 833418610,
  836936847, 840416982, 843859006, 847262908, 850628682, 853956321, 857245818, 860497170, 863710373, 866885424,
  870022323, 873121070, 876181666, 879204112, 882188412, 885134570, 888042592, 890912484, 893744253, 896537908,
  899293459, 902010915, 904690289, 907331592, 909934839, 912500044, 915027223, 917516391, 919967567, 922380769,
  924756017, 927093333, 929392742, 931654270, 933877944, 936063795, 938211853, 940322153, 942394729, 944429617,
  946426857, 948386488, 950308552, 952193091, 954040151, 955849779, 957622021, 959356927, 961054548, 962714935,
  964338143, 965924227, 967473242, 968985246, 970460299, 971898460, 973299791, 974664354, 975992214, 977283435,
  978538085, 979756229, 980937938, 982083280, 983192326, 984265149, 985301820, 986302414, 987267006, 988195671,
  989088487, 989945531, 990766882, 991552619, 992302823, 993017575, 993696958, 994341055, 994949948, 995523724,
  996062467, 996566264, 997035201, 997469367, 997868849, 998233737, 998564121, 998860091, 999121737, 999349152,
  999542429, 999701659, 999826937, 999918357, 999976013, 1000000000, 999990415, 999947353, 999870912, 999761188,
  999618280, 999442285, 999233302, 998991431, 998716771, 998409421, 998069483, 997697056, 997292243, 996855144,
  996385861, 995884497, 995351154, 994785934, 994188942, 993560280, 992900053, 992208363, 991485316, 990731016,
  989945568, 989129077, 988281648, 987403386, 986494398, 985554788, 984584664, 983584131, 982553296, 981492265,
  980401146, 979280044, 978129068, 976948323, 975737918, 974497960, 973228556, 971929814, 970601841, 969244746,
  967858635, 966443617, 964999800, 963527292, 962026201, 960496635, 958938701, 957352508, 955738165, 954095779,
  952425459, 950727312, 949001446, 947247971, 945466993, 943658621, 941822964, 939960128, 938070222, 936153454,
  934210031, 932240157, 930244037, 928221872, 926173862, 924100207, 922001103, 919876746, 917727331, 915553050,
  913354095, 911130655, 908882919, 906611073, 904315304, 901995795, 899652728, 897286285, 894896646, 892483990,
  890048492, 887590330, 885109676, 882606705, 880081588, 877534495, 874965596, 872375058, 869763047, 867129729,
  864475268, 861799825, 859103564, 856386643, 853649222, 850891459, 848113509, 845315529, 842497672, 839660091,
  836802938, 833926363, 831030516, 828115545, 825181598, 822228819, 819257355, 816267348, 813258942, 810232278,
  807187496, 804124736, 801044136, 797945833, 794829963, 791696662, 788546064, 785378301, 782193507, 778991811,
  775773343, 772538234, 769286610, 766018599, 762734327, 759433919, 756117499, 752785191, 749437115, 746073395,
  742694150, 739299499, 735889561, 732464454, 729024294, 725569197, 722099279, 718614652, 715115430, 711601726,
  708073651, 704531315, 700974828, 697404299, 693819836, 690221547, 686609536, 682983911, 679344775, 675692234,
  672026389, 668347343, 664655197, 660950054, 657232011, 653501170, 649757627, 646001481, 642232830, 638451768,
  634658391, 630852795, 627035072, 623205318, 619363623, 615510080, 611644780, 607767813, 603879270, 599979239,
  596067808, 592145066, 588211098, 584265993, 580309835, 576342709, 572364700, 568375891, 564376366, 560366206,
  556345495, 552314312, 548272739, 544220855, 540158739, 536086472, 532004129, 527911790, 523819451, 519727112,
  515634773, 511542434, 507450095, 503357756, 499265417, 495173078, 491080739, 486988400, 482896061, 478803722,
  474711383, 470619044, 466526705, 462434366, 458342027, 454249688, 450157349, 446065010, 441972671, 437880332,
  433787993, 429695654, 425603315, 421510976, 417418637, 413326298, 409233959, 405141620, 401049281, 396956942,
  392864603, 388772264, 384679925, 380587586, 376495247, 372402908, 368310569, 364218230, 360125891, 356033552,
  351941213, 347848874, 343756535, 339664196, 335571857, 331479518, 327387179, 323294840, 319202501, 315110162,
  311017823, 306925484, 302833145, 298740806, 294648467, 290556128, 286463789, 282371450, 278279111, 274186772,
  270094433, 266002094, 261909755, 257817416, 253725077, 249632738, 245540399, 241448060, 237355720, 233263380,
  229171040, 225078700, 220986360, 216894020, 212801680, 208709340, 204617000, 200524660, 196432320, 192339980,
  188247640, 184155300, 180062960, 175970620, 171878280, 167785940, 163693600, 159601260, 155508920, 151416580,
  147324240, 143231900, 139139560, 135047220, 130954880, 126862540, 122770200, 118677860, 114585520, 110493180,
  106400840, 102308500, 98216160, 94123820, 90031480, 85939140, 81846800, 77754460, 73662120, 69569780,
  65477440, 61385100, 57292760, 53200420, 49108080, 45015740, 40923400, 36831060, 32738720, 28646380,
  24554040, 20461700, 16369360, 12277020, 8184680, 4092340, 0]

private def u130 : List Nat :=
[0, 200686973, 400654483, 599902537, 798431144, 996240311, 1193330046, 1389700357, 1585351252, 1780282740,
  1974494828, 2167987525, 2360760838, 2552814776, 2744149346, 2934764556, 3124660414, 3313836927, 3502294102, 3690031946,
  3877050465, 4063349666, 4248929555, 4433790137, 4617931417, 4801353399, 4984056087, 5166039485, 5347303594, 5527848417,
  5707673954, 5886780205, 6065167169, 6242834844, 6419783227, 6596012313, 6771522097, 6946312571, 7120383727, 7293735555,
  7466368042, 7638281175, 7809474939, 7979949318, 8149704293, 8318739847, 8487055959, 8654652610, 8821529778, 8987687443,
  9153125582, 9317844173, 9481843194, 9645122622, 9807682435, 9969522610, 10130643125, 10291043959, 10450725089, 10609686495,
  10767928156, 10925450052, 11082252164, 11238334473, 11393696961, 11548339612, 11702262409, 11855465337, 12007948383, 12159711533,
  12310754775, 12461078099, 12610681495, 12759564955, 12907728472, 13055172041, 13201895656, 13347899315, 13493183016, 13637746759,
  13781590545, 13924714376, 14067118257, 14208802193, 14349766191, 14490010260, 14629534410, 14768338652, 14906423000, 15043787469,
  15180432075, 15316356835, 15451561768, 15586046895, 15719812238, 15852857820, 15985183666, 16116789801, 16247676253, 16377843050,
  16507290221, 16636017797, 16764025809, 16891314290, 17017883274, 17143732795, 17268862888, 17393273589, 17516964936, 17639936965,
  17762189715, 17883723225, 18004537533, 18124632679, 18244008702, 18362665643, 18480603541, 18597822436, 18714322368, 18830103376,
  18945165500, 19059508779, 19173133251, 19286038954, 19398225926, 19509694202, 19620443818, 19730474807, 19839787203, 19948381037,
  20056256339, 20163413138, 20269851459, 20375571328, 20480572767, 20584855796, 20688420433, 20791266693, 20893394588, 20994804127,
  21095495316, 21195468158, 21294722652, 21393258792, 21491076570, 21588175973, 21684556983, 21780219577, 21875163727, 21969389400,
  22062896558, 22155685156, 22247755142, 22339106459, 22429739042, 22519652819, 22608847710, 22697323626, 22785080471, 22872118138,
  22958436511, 23044035464, 23128914860, 23213074550, 23296514373, 23379234154, 23461233704, 23542512819, 23623071279, 23702908845,
  23782025298, 23860420435, 23938094072, 24015046040, 24091276187, 24166784376, 24241570491, 24315634427, 24388976093, 24461595413,
  24533492325, 24604666780, 24675118743, 24744848192, 24813855117, 24882139520, 24949701414, 25016540825, 25082657789, 25148052352,
  25212724571, 25276674512, 25339902252, 25402407875, 25464191475, 25525253154, 25585593022, 25645211196, 25704107801, 25762282969,
  25819736839, 25876469555, 25932481267, 25987772131, 26042342309, 26096191966, 26149321272, 26201730401, 26253419531, 26304388844,
  26354638529, 26404168789, 26452979827, 26501071847, 26548445055, 26595099657, 26641035859, 26686253868, 26730753888, 26774536129,
  26817600799, 26859948104, 26901578247, 26942491430, 26982687849, 27022167700, 27060931174, 27098978458, 27136309735, 27172925183,
  27208824976, 27244009282, 27278478263, 27312232076, 27345270870, 27377594791, 27409203978, 27440098562, 27470278666, 27499744403,
  27528495877, 27556533184, 27583856409, 27610465626, 27636360897, 27661542274, 27686009798, 27709763496, 27732803382, 27755129456,
  27776741707, 27797640110, 27817824621, 27837295183, 27856051722, 27874094145, 27891422345, 27908036193, 27923935545, 27939120234,
  27953590074, 27967344859, 27980384359, 27992708322, 28004316473, 28015208512, 28025384113, 28034842924, 28043584566, 28051608630,
  28058914678, 28065502243, 28071370824, 28076519888, 28080948865, 28084657149, 28087644095, 28089909018, 28091451192, 28092269846,
  28092364162, 28091733275, 28090376268, 28088292171, 28085479954, 28081938529, 28077666742, 28072663370, 28066927117, 28060456609,
  28053250387, 28045306899, 28036624494, 28027201412, 28017035770, 28006125552, 27994468588, 27982062535, 27968904837, 27954997617,
  27940343043, 27924943163, 27908799864, 27891915078, 27874290701, 27855929312, 27836832130, 27817000980, 27796437652, 27775143899,
  27753121434, 27730371936, 27706897044, 27682698361, 27657777407, 27632135709, 27605774758, 27578696007, 27550900870, 27522390724,
  27493166859, 27463230577, 27432583140, 27401225773, 27369159661, 27336385901, 27302905601, 27268719830, 27233829618, 27198235955,
  27161939792, 27124942039, 27087243567, 27048845153, 27009747586, 26969951614, 26929457945, 26888267245, 26846380138, 26803797881,
  26760522247, 26716553600, 26671892376, 26626538852, 26580493260, 26533755905, 26486326928, 26438206424, 26389395173, 26339893171,
  26289700366, 26238816658, 26187241899, 26134975891, 26082018386, 26028369218, 25974028036, 25918994436, 25863267963, 25806848244,
  25749734713, 25691926749, 25633423816, 25574225177, 25514330478, 25453739007, 25392449841, 25330461995, 25267774419, 25204385999,
  25140295714, 25075502315, 25010004481, 24943800822, 24876889875, 24809270274, 24740940403, 24671898566, 24602142987, 24531672072,
  24460484013, 24388576514, 24315947609, 24242595143, 24168516692, 24093710049, 24018172563, 23941901874, 23864895069, 23787149419,
  23708661997, 23629429736, 23549449472, 23468717877, 23387231454, 23304986587, 23221979505, 23138206280, 23053662829, 22968344854,
  22882248057, 22795367749, 22707699032, 22619236788, 22529975662, 22439910047, 22349034074, 22257341583, 22164826112, 22071480870,
  21977298799, 21882272343, 21786393527, 21689653924, 21592044605, 21493556089, 21394178288, 21293900434, 21192711029, 21090597655,
  20987546905, 20883544229, 20778573731, 20672617924, 20565657367, 20457670216, 20348631560, 20238511702, 20127916196, 20016852964,
  19905308627, 19793264201, 19680727627, 19567696024, 19454260088, 19340245518, 19225732601, 19110718324, 18995199635, 18879173438,
  18762636596, 18645585926, 18528018203, 18409924251, 18291306658, 18172162055, 18052487026, 17932278103, 17811531767, 17690238255,
  17568400140, 17446013741, 17323075332, 17199581104, 17075520736, 16950896787, 16825705293, 16699942199, 16573603396, 16446684708,
  16319181893, 16191090634, 16062399618, 15933111317, 15803221193, 15672724627, 15541616919, 15409893288, 15277636640, 15144915353,
  15011548089, 14877544460, 14742884187, 14607561769, 14471586994, 14334938774, 14197611316, 14059693736, 13921084842, 13781778453,
  13641768293, 13501047924, 13359610791, 13217450217, 13074576499, 12930965474, 12786610021, 12641502824, 12495654438, 12349039182,
  12201649267, 12053495401, 11904550646, 11754864195, 11604389189, 11453097372, 11300979739, 11148027012, 10994229695, 10839598898,
  10684103710, 10527733849, 10370478775, 10212327607, 10053291657, 9893336911, 9732451512, 9570623272, 9407873933, 9244174345,
  9079459125, 8913768821, 8747076961, 8579346430, 8410603087, 8240786772, 8069932909, 7897967103, 7724910554, 7550734472,
  7375418033, 7198945327, 7021292081, 6842432818, 6662348640, 6481015913, 6298410138, 6114507590, 5929275958, 5742711206,
  5554758003, 5365384520, 5174557199, 4982240306, 4788395646, 4592983439, 4395960130, 4197280294, 3996894592, 3794761578,
  3590809388, 3384976224, 3177195057, 2967392365, 2755487459, 2541391914, 2325007168, 2106227661, 1884922298, 1660950114,
  1434149007, 1204329391, 971268745, 734695409, 494277605, 249594866, 0]

private def c170_out : List Nat :=
[0, 171669928, 342726821, 513170601, 683001188, 852218505, 1020822472, 1188813009, 1356190037, 1522953474,
  1689103240, 1854639252, 2019561428, 2183869684, 2347563935, 2510644096, 2673110080, 2834961798, 2996199161, 3156822078,
  3316830456, 3476224202, 3635003219, 3793167409, 3950716672, 4107650907, 4263970009, 4419673871, 4574762384, 4729235436,
  4883092912, 5036334694, 5188960661, 5340970689, 5492364650, 5643142413, 5793303841, 5942848796, 6091777132, 6240088702,
  6387783351, 6534860920, 6681321246, 6827164157, 6972389478, 7116997025, 7260986608, 7404358029, 7547111083, 7689245554,
  7830761238, 7971657941, 8111935481, 8251593690, 8390632409, 8529051488, 8666850786, 8804030173, 8940589527, 9076528734,
  9211847689, 9346546297, 9480624469, 9614082126, 9746919196, 9879135615, 10010731326, 10141706281, 10272060438, 10401793763,
  10530906228, 10659397812, 10787268502, 10914518290, 11041147175, 11167155163, 11292542267, 11417308505, 11541453901, 11664978484,
  11787882290, 11910165358, 12031827734, 12152869468, 12273290616, 12393091237, 12512271395, 12630831159, 12748770603, 12866089803,
  12982788841, 13098867802, 13214326776, 13329165856, 13443385137, 13556984718, 13669964705, 13782325203, 13894066320, 14005188168,
  14115690861, 14225574514, 14334839247, 14443485181, 14551512438, 14658921144, 14765711425, 14871883409, 14977437227, 15082373009,
  15186690888, 15290390997, 15393473471, 15495938444, 15597786052, 15699016432, 15799629720, 15899626052, 15999005566, 16097768398,
  16195914684, 16293444561, 16390358164, 16486655628, 16582337087, 16677402675, 16771852523, 16865686762, 16958905521, 17051508928,
  17143497112, 17234870206, 17325628340, 17415771642, 17505300236, 17594214245, 17682513787, 17770198978, 17857269930, 17943726755,
  18029569559, 18114798446, 18199413515, 18283414861, 18366802573, 18449576736, 18531737430, 18613284731, 18694218708, 18774539425,
  18854246941, 18933341309, 19011822576, 19089690782, 19166945961, 19243588143, 19319617351, 19395033600, 19469836898, 19544027245,
  19617604634, 19690569049, 19762920465, 19834658850, 19905784163, 19976296351, 20046195355, 20115481105, 20184153521, 20252212512,
  20319657978, 20386489808, 20452707879, 20518312057, 20583302195, 20647678133, 20711439701, 20774586713, 20837118971, 20899036263,
  20960338362, 21021025027, 21081096001, 21140551011, 21199389769, 21257611968, 21315217285, 21372205378, 21428575887, 21484328432,
  21539462613, 21593978011, 21647874183, 21701150665, 21753806970, 21805842585, 21857256972, 21908049568, 21958219780, 22007766988,
  22056690541, 22104989756, 22152663917, 22199712274, 22246134038, 22291928383, 22337094439, 22381631295, 22425537990, 22468813516,
  22511456809, 22553466748, 22594842148, 22635581756, 22675684243, 22715148196, 22753972106, 22792154357, 22829693201, 22866590141,
  22902846662, 22938464591, 22973445906, 23007792017, 23041504315, 23074584148, 23107032869, 23138851813, 23170042295, 23200605613,
  23230543019, 23259855772, 23288545113, 23316612262, 23344058423, 23370884752, 23397092360, 23422682393, 23447656032, 23472014330,
  23495758293, 23518889019, 23541407559, 23563314972, 23584612440, 23605300925, 23625381344, 23644854622, 23663721722, 23681983529,
  23699640911, 23716694714, 23733145765, 23748994871, 23764242851, 23778890502, 23792938572, 23806387789, 23819238891, 23831492597,
  23843149667, 23854210780, 23864676497, 23874547423, 23883824143, 23892507772, 23900598393, 23908096561, 23915002809, 23921317650,
  23927041576, 23932175056, 23936718539, 23940672452, 23944037165, 23946813062, 23949000504, 23950599830, 23951611357, 23952035378,
  23951872129, 23951121858, 23949784791, 23947861130, 23945351054, 23942254679, 23938572137, 23934303534, 23929448953, 23924008452,
  23917982064, 23911369797, 23904171633, 23896387487, 23888017291, 23879060949, 23869518339, 23859389312, 23848673691, 23837371789,
  23825484318, 23813010920, 23799951296, 23786305028, 23772071669, 23757250833, 23741842010, 23725844661, 23709258773, 23692083738,
  23674318916, 23655963633, 23637017181, 23617478818, 23597347767, 23576623316, 23555304615, 23533390776, 23510880875, 23487774055,
  23464069312, 23439765603, 23414861954, 23389357237, 23363250622, 23336541006, 23309227127, 23281307678, 23252781305, 23223646606,
  23193902251, 23163546738, 23132578512, 23100995966, 23068797437, 23035981340, 23002545897, 22968489273, 22933809570, 22898505030,
  22862573734, 22826013389, 22788821954, 22750997244, 22712536868, 22673438602, 22633699881, 22593318363, 22552291282, 22510616012,
  22468289775, 22425309685, 22381672779, 22337375969, 22292416036, 22246789667, 22200493430, 22153523769, 22105877009, 22057549306,
  22008536814, 21958835385, 21908440707, 21857348296, 21805553483, 21753051403, 21699836983, 21645904925, 21591249693, 21535865493,
  21479746321, 21422885785, 21365277165, 21306913386, 21247786980, 21187890048, 21127214216, 21065750576, 21003489651, 20940421244,
  20876534387, 20811817217, 20746256820, 20679839040, 20612548196, 20544366724, 20475274649, 20405247926, 20334833403, 20264029338,
  20192895571, 20121459348, 20049626248, 19977394468, 19904757919, 19831719026, 19758275930, 19684426751, 19610169588, 19535498134,
  19460414840, 19384917746, 19309004869, 19232674208, 19155919218, 19078733268, 19001123402, 18923096745, 18844632687, 18765724369,
  18686388339, 18606617704, 18526415004, 18445801929, 18364742703, 18283230182, 18201266857, 18118860157, 18035997876, 17952677584,
  17868896812, 17784653083, 17699943878, 17614771750, 17529134151, 17443023327, 17356436622, 17269376624, 17181840644, 17093836602,
  17005351117, 16916365201, 16826886794, 16736913012, 16646534547, 16555577096, 16464120942, 16372163071, 16279700426, 16186729910,
  16093248381, 15999252654, 15904739499, 15809699739, 15714135957, 15618044782, 15521422793, 15424266520, 15326572439, 15228330785,
  15129544126, 15030208777, 14930321009, 14829877010, 14728866453, 14627291894, 14525149364, 14422434804, 14319144101, 14215273075,
  14110817479, 14005772991, 13900128293, 13793885853, 13687041128, 13579589494, 13471526246, 13362846598, 13253633450, 13143955174,
  13033630427, 12922668815, 12811050054, 12698768637, 12585834345, 12472226084, 12357938054, 12243059365, 12127488817, 12011220224,
  11894247301, 11776563605, 11658162571, 11539037515, 11419198726, 11298622034, 11177300309, 11055226226, 10932410331, 10808826934,
  10684468236, 10559344936, 10433430086, 10306772868, 10179326413, 10051062454, 9921971975, 9792045686, 9661274078, 9529668249,
  9397197275, 9263850861, 9129618452, 8994489154, 8858474263, 8721539749, 8583673740, 8444864031, 8305132346, 8164449516,
  8022750140, 7880074746, 7736396840, 7591679287, 7445947922, 7299142562, 7151298606, 7002341632, 6852292814, 6701123331,
  6548812330, 6395343869, 6240693640, 6084836130, 5927752403, 5769418784, 5609810730, 5448904470, 5286667645, 5123096165,
  4958134642, 4791751186, 4623912173, 4454581797, 4283721786, 4111292275, 3937249616, 3761548281, 3584138818, 3404979655,
  3223998789, 3041134262, 2856318867, 2669478878, 2480533369, 2289393639, 2095960802, 1900128906, 1701766379, 1500731660,
  1296861878, 1089966425, 879821347, 666152836, 448625531, 226811804, 0]

private def c171_out : List Nat :=
[0, 167244631, 333892928, 499944886, 665400498, 830259758, 994522657, 1158189185, 1321259331, 1483733082,
  1645610424, 1806891340, 1967575813, 2127663823, 2287155349, 2446050367, 2604348851, 2762050773, 2919156102, 3075664806,
  3231576850, 3386892195, 3541610801, 3695732623, 3849257615, 4002185727, 4154516906, 4306251095, 4457388234, 4607928258,
  4757871099, 4907216684, 5055964937, 5204115777, 5351669118, 5498624869, 5644982933, 5790743209, 5935905589, 6080469960,
  6224436202, 6367804189, 6510573786, 6652744852, 6794317238, 6935290785, 7075665325, 7215440700, 7354616761, 7493193367,
  7631170389, 7768547709, 7905325217, 8041502812, 8177080400, 8312057896, 8446435221, 8580212305, 8713389085, 8845965505,
  8977941516, 9109317076, 9240092150, 9370266710, 9499840733, 9628814203, 9757187111, 9884959453, 10012131231, 10138702453,
  10264673132, 10390043287, 10514812943, 10638982130, 10762550883, 10885519243, 11007887254, 11129654967, 11250822435, 11371389716,
  11491356873, 11610723972, 11729491083, 11847658280, 11965225641, 12082193248, 12198561184, 12314329537, 12429498399, 12544067864,
  12658038029, 12771408994, 12884180860, 12996353733, 13107927722, 13218902937, 13329279488, 13439057490, 13548237058, 13656818308,
  13764801360, 13872186333, 13978973350, 14085162532, 14190754004, 14295747890, 14400144316, 14503943407, 14607145291, 14709750094,
  14811757943, 14913168966, 15013983291, 15114201045, 15213822354, 15312847345, 15411276145, 15509108878, 15606345669, 15702986642,
  15799031919, 15894481622, 15989335871, 16083594783, 16177258476, 16270327065, 16362800662, 16454679379, 16545963328, 16636652623,
  16726747377, 16816247698, 16905153692, 16993465461, 17081183104, 17168306717, 17254836390, 17340772213, 17426114272, 17510862647,
  17595017416, 17678578649, 17761546413, 17843920769, 17925701774, 18006889478, 18087483926, 18167485157, 18246893205, 18325708096,
  18403929851, 18481558485, 18558594005, 18635036413, 18710885705, 18786141868, 18860804883, 18934874722, 19008351349, 19081234719,
  19153524780, 19225221469, 19296324716, 19366834439, 19436750549, 19506072946, 19574801520, 19642936150, 19710476705, 19777423043,
  19843775011, 19909532443, 19974695161, 20039262974, 20103235680, 20166613062, 20229394891, 20291580922, 20353170897, 20414164542,
  20474561568, 20534361671, 20593564529, 20652169804, 20710177140, 20767586163, 20824396481, 20880607681, 20936219331, 20991230978,
  21045642149, 21099452347, 21152661051, 21205267717, 21257271775, 21308672629, 21359469655, 21409662200, 21459249581, 21508231085,
  21556605964, 21604373436, 21651532682, 21698082844, 21744023022, 21789352274, 21834069611, 21878173994, 21921664330, 21964539470,
  22006798201, 22048439242, 22089461237, 22129862747, 22169642239, 22208798072, 22247328474, 22285234846, 22322518568, 22359181004,
  22395223860, 22430648989, 22465457684, 22499651217, 22533230819, 22566197728, 22598553163, 22630298324, 22661434395, 22691962515,
  22721883831, 22751199471, 22779910546, 22808018148, 22835523325, 22862427080, 22888730450, 22914434510, 22939540206, 22964048439,
  22987960202, 23011276442, 23033998114, 23056126296, 23077661849, 23098605588, 23118958338, 23138720962, 23157894246, 23176478959,
  23194475850, 23211885649, 23228709067, 23244946826, 23260599629, 23275668130, 23290152962, 23304054771, 23317374183, 23330111867,
  23342268409, 23353844281, 23364839998, 23375256057, 23385093481, 23394352267, 23403032883, 23411135777, 23418661374, 23425610081,
  23431982283, 23437778345, 23442998610, 23447643365, 23451712911, 23455207529, 23458127476, 23460472988, 23462244280, 23463441507,
  23464064839, 23464114424, 23463590386, 23462492828, 23460821789, 23458577326, 23455759470, 23452368229, 23448403587, 23443865503,
  23438753913, 23433068726, 23426809787, 23419976956, 23412570066, 23404588926, 23396033317, 23386902993, 23377198196, 23366919565,
  23356066675, 23344639161, 23332636539, 23320058298, 23306903986, 23293173030, 23278864828, 23263979300, 23248515778, 23232473559,
  23215851908, 23198650057, 23180867205, 23162502514, 23143555214, 23124024396, 23103909116, 23083208392, 23061921310, 23040046810,
  23017583794, 22994531232, 22970887942, 22946653038, 22921825364, 22896403606, 22870386405, 22843772354, 22816560001, 22788747967,
  22760334698, 22731318592, 22701697992, 22671471188, 22640636547, 22609192245, 22577136400, 22544467070, 22511182451, 22477280579,
  22442759118, 22407615985, 22371848952, 22335455587, 22298433625, 22260780462, 22222493714, 22183570578, 22144008391, 22103804336,
  22062955491, 22021458858, 21979311315, 21936509608, 21893050391, 21848930200, 21804145448, 21758692429, 21712567271, 21665766098,
  21618284736, 21570118846, 21521263920, 21471715265, 21421467993, 21370517012, 21318857003, 21266482412, 21213387430, 21159566037,
  21105011827, 21049718071, 20993677685, 20936883195, 20879326699, 20820999821, 20761893656, 20701998731, 20641304861, 20579801090,
  20517475576, 20454315430, 20390306529, 20325433232, 20259678028, 20193021008, 20125438216, 20057469355, 19989112693, 19920366490,
  19851290585, 19781912224, 19712136985, 19641963066, 19571384379, 19500403348, 19429018114, 19357226796, 19285027495, 19212413902,
  19139388469, 19065949236, 18992094220, 18917821420, 18843124291, 18767996203, 18692444198, 18616475403, 18540069207, 18463218751,
  18385940582, 18308227809, 18230082970, 18151527756, 18072526391, 17993071731, 17913166268, 17832817429, 17752013009, 17670750578,
  17589027668, 17506841801, 17424190457, 17341076190, 17257496452, 17173443489, 17088914645, 17003912508, 16918434389, 16832488209,
  16746060585, 16659132531, 16571711985, 16483796064, 16395475460, 16306575870, 16217177578, 16127277568, 16036872785, 15945960130,
  15854536462, 15762598596, 15670143303, 15577161404, 15483655484, 15389622171, 15295058044, 15199959632, 15104323413, 15008139620,
  14911410822, 14814133334, 14716303427, 14617917289, 14518964593, 14419447895, 14319363227, 14218706528, 14117473686, 14015660522,
  13913262787, 13810276161, 13706689324, 13602504746, 13497717883, 13392324111, 13286318725, 13179696938, 13072541651, 12964921237,
  12856654351, 12747750601, 12638189701, 12527966145, 12417089714, 12305539314, 12193309145, 12080488317, 11966975631, 11852764899,
  11737849838, 11622224003, 11505880831, 11388813636, 11271032709, 11152513879, 11033250015, 10913233793, 10792475759, 10670950224,
  10548649388, 10425583949, 10301726960, 10177127604, 10051739010, 9925532913, 9798500295, 9670631867, 9541918121, 9412370154,
  9281957042, 9150668490, 9018493943, 8885422506, 8751465476, 8616588823, 8480780675, 8344028827, 8206355003, 8067730034,
  7928088519, 7787470986, 7645850942, 7503191250, 7359517747, 7214770248, 7068984153, 6922085041, 6774094084, 6624982463,
  6474729323, 6323318723, 6170726355, 6016926706, 5861900840, 5705625082, 5548074889, 5389226491, 5229047527, 5067533908,
  4904630246, 4740304652, 4574523500, 4407250986, 4238448836, 4068077186, 3896092388, 3722448914, 3547097313, 3369996012,
  3191073007, 3010266342, 2827508809, 2642726682, 2455839035, 2266757167, 2075382191, 1881608156, 1685303491, 1486326633,
  1284514712, 1079677120, 871589903, 659979253, 444509809, 224753943, 0]

private def c172_m0 : List Nat :=
[0, 165774159, 330957537, 495550141, 659551977, 822963049, 985783360, 1148012910, 1309651698, 1470699721,
  1631156974, 1791023450, 1950299139, 2108984030, 2267078109, 2424581360, 2581493764, 2737815300, 2893545942, 3048685664,
  3203234435, 3357192222, 3510558988, 3663334692, 3815519291, 3967112737, 4118114979, 4268525961, 4418345623, 4567573901,
  4716210727, 4864256026, 5011709720, 5158571724, 5304841949, 5450520300, 5595606675, 5740100965, 5884003056, 6027312826,
  6170030145, 6312154876, 6453686871, 6594625975, 6734972041, 6874724930, 7013884512, 7152450666, 7290423281, 7427802257,
  7564587501, 7700778929, 7836376464, 7971380036, 8105789582, 8239605047, 8372826382, 8505453545, 8637486501, 8768925221,
  8899769683, 9030019871, 9159675774, 9288737388, 9417204714, 9545077759, 9672356536, 9799041062, 9925131359, 10050627456,
  10175529385, 10299837186, 10423550902, 10546670580, 10669196273, 10791128037, 10912465932, 11033210023, 11153360378, 11272917069,
  11391880171, 11510249762, 11628025925, 11745208746, 11861798312, 11977794715, 12093198050, 12208008413, 12322225905, 12435850628,
  12548882686, 12661322185, 12773169236, 12884423950, 12995086440, 13105156819, 13214635204, 13323521712, 13431816461, 13539519572,
  13646631165, 13753151363, 13859080288, 13964418063, 14069164813, 14173320662, 14276885735, 14379860157, 14482244053, 14584037548,
  14685240766, 14785853833, 14885876872, 14985310006, 15084153358, 15182407050, 15280071202, 15377145935, 15473631366, 15569527613,
  15664834792, 15759553016, 15853682397, 15947223046, 16040175070, 16132538575, 16224313668, 16315500459, 16406099053, 16496109554,
  16585532061, 16674366671, 16762613477, 16850272567, 16937344026, 17023827937, 17109724380, 17195033429, 17279755154, 17363889619,
  17447436884, 17530397003, 17612770026, 17694555996, 17775754950, 17856366921, 17936391934, 18015830010, 18094681161, 18172945395,
  18250622711, 18327713104, 18404216562, 18480133066, 18555462587, 18630205091, 18704360533, 18777928861, 18850910015, 18923303925,
  18995110512, 19066329687, 19136961353, 19207005403, 19276461718, 19345330169, 19413610618, 19481302916, 19548406901, 19614922400,
  19680849228, 19746187186, 19810936065, 19875095640, 19938665674, 20001645915, 20064036098, 20125835941, 20187045149, 20247663410,
  20307690396, 20367125761, 20425969143, 20484220162, 20541878418, 20598943492, 20655414946, 20711292322, 20766575139, 20821262895,
  20875355064, 20928851096, 20981750416, 21034052422, 21085756486, 21136861950, 21187368127, 21237274300, 21286579717, 21335283592,
  21383385103, 21430883389, 21477777549, 21524066638, 21569749665, 21614825590, 21659293320, 21703151704, 21746399531, 21789035521,
  21831058320, 21872466491, 21913258505, 21953432726, 21992987389, 22031923861, 22070243492, 22107947613, 22145037538, 22181514921,
  22217381565, 22252638714, 22287287593, 22321329385, 22354765280, 22387596452, 22419824055, 22451449226, 22482473059, 22512896656,
  22542721100, 22571947458, 22600576778, 22628610064, 22656048276, 22682892409, 22709143494, 22734802436, 22759870094, 22784347420,
  22808235319, 22831534705, 22854246615, 22876371870, 22897911245, 22918865526, 22939235537, 22959022026, 22978225723, 22996847338,
  23014887565, 23032347077, 23049226559, 23065526677, 23081248048, 23096391271, 23110956954, 23124945689, 23138358108, 23151194763,
  23163456092, 23175142577, 23186254679, 23196793386, 23206758664, 23216150948, 23224970653, 23233218173, 23240893882, 23247998133,
  23254531259, 23260493572, 23265885329, 23270706801, 23274958238, 23278639867, 23281751895, 23284294506, 23286267828, 23287672002,
  23288507146, 23288773358, 23288470711, 23287599219, 23286158909, 23284149787, 23281571834, 23278425007, 23274709240, 23270424442,
  23265570498, 23260147227, 23254154463, 23247592016, 23240459670, 23232757182, 23224484283, 23215641188, 23206228508, 23196245795,
  23185692661, 23174568602, 23162873084, 23150605635, 23137765661, 23124352538, 23110366164, 23095805850, 23080670875, 23064960485,
  23048673892, 23031810276, 23014368783, 22996348622, 22977748868, 22958568559, 22938806696, 22918462347, 22897534437, 22876021851,
  22853923543, 22831238316, 22807965266, 22784103222, 22759650856, 22734606795, 22708969619, 22682737862, 22655910131, 22628484860,
  22600460434, 22571835186, 22542607394, 22512775412, 22482337407, 22451291486, 22419635697, 22387368226, 22354487098, 22320989972,
  22286874754, 22252139209, 22216780900, 22180797553, 22144186557, 22106945524, 22069071645, 22030562252, 21991414524, 21951625536,
  21911192286, 21870111650, 21828380372, 21785995106, 21742952387, 21699248628, 21654880125, 21609843007, 21564133401, 21517747136,
  21470679878, 21422927125, 21374484191, 21325346195, 21275508054, 21224964459, 21173709868, 21121738485, 21069044303, 21015620934,
  20961461666, 20906559435, 20850906790, 20794495852, 20737318273, 20679365178, 20620627127, 20561093972, 20500754799, 20439597811,
  20377610172, 20314777818, 20251085176, 20186514812, 20121046908, 20054657624, 19987883975, 19920724256, 19853176736, 19785239675,
  19716972912, 19648403693, 19579437597, 19510072821, 19440303276, 19370131387, 19299555295, 19228573120, 19157182961, 19085378511,
  19013162221, 18940532130, 18867486257, 18794022600, 18720134613, 18645815667, 18571072805, 18495913152, 18420316098, 18344274784,
  18267805758, 18190902127, 18113566431, 18035820360, 17957628138, 17878982621, 17799886300, 17720346603, 17640351326, 17559898038,
  17478984270, 17397607545, 17315765343, 17233460219, 17150689624, 17067445804, 16983726103, 16899533109, 16814864133, 16729727095,
  16644108614, 16557989702, 16471378299, 16384271521, 16296760060, 16208669613, 16120080463, 16030989596, 15941393955, 15851290443,
  15760675918, 15669547195, 15577901044, 15485728288, 15393031510, 15299807339, 15206052354, 15111763085, 15016936008, 14921561358,
  14825641703, 14729173358, 14632152594, 14534575599, 14436432046, 14337724491, 14238448965, 14138601409, 14038177710, 13937173688,
  13835585096, 13733407612, 13630629918, 13527254482, 13423276761, 13318692131, 13213495887, 13107683243, 13001337099, 12894525827,
  12787068084, 12678973476, 12570221719, 12460807306, 12350740018, 12239998761, 12128577735, 12016566050, 11903862506, 11790460917,
  11676354998, 11561538306, 11446004276, 11329746224, 11212774439, 11095064751, 10976610030, 10857402951, 10737454060, 10616737667,
  10495245973, 10372989677, 10249941831, 10126151617, 10001572166, 9876175211, 9749951736, 9622892451, 9494987847, 9366249022,
  9236645052, 9106165642, 8974800237, 8842537943, 8709390056, 8575322546, 8440323541, 8304380836, 8167516155, 8029700329,
  7890867957, 7751059567, 7610248665, 7468398116, 7325533755, 7181595399, 7036618447, 6890528477, 6743346663, 6595044184,
  6445600187, 6294998730, 6143215505, 5990224999, 5836008276, 5680541661, 5523800611, 5365761355, 5206391534, 5045687058,
  4883592539, 4720076087, 4555104078, 4388640706, 4220647699, 4051085192, 3879909537, 3707075206, 3532532747, 3356240588,
  3178126726, 2998129203, 2816180812, 2632207827, 2446129322, 2257856596, 2067290763, 1874325871, 1678830348, 1480662633,
  1279659855, 1075631406, 868353332, 657551824, 442891523, 223944800, 0]

private def c172_out : List Nat :=
[0, 165772249, 330953724, 495544433, 659544381, 822953573, 985772010, 1147999694, 1309636624, 1470682796,
  1631138206, 1791002846, 1950276708, 2108959780, 2267052048, 2424553495, 2581464103, 2737783850, 2893512712, 3048650662,
  3203197669, 3357153700, 3510518717, 3663292681, 3815475548, 3967067270, 4118067796, 4268477070, 4418295033, 4567521620,
  4716156763, 4864200387, 5011652414, 5158512760, 5304781336, 5450458046, 5595542788, 5740035454, 5883935930, 6027244093,
  6169959814, 6312082955, 6453613369, 6594550901, 6734895403, 6874646737, 7013804773, 7152369389, 7290340475, 7427717930,
  7564501663, 7700691588, 7836287629, 7971289716, 8105697786, 8239511784, 8372731661, 8505357375, 8637388891, 8768826180,
  8899669220, 9029917994, 9159572493, 9288632712, 9417098652, 9544970320, 9672247728, 9798930894, 9925019841, 10050514597,
  10175415194, 10299721672, 10423434074, 10546552448, 10669076845, 10791007322, 10912343940, 11033086763, 11153235859, 11272791300,
  11391753161, 11510121521, 11627896463, 11745078071, 11861666434, 11977661643, 12093063793, 12207872981, 12322089306, 12435712871,
  12548743780, 12661182140, 12773028062, 12884281656, 12994943035, 13105012313, 13214489605, 13323375029, 13431668704, 13539370750,
  13646481288, 13753000439, 13858928327, 13964265074, 14069010805, 14173165645, 14276729718, 14379703149, 14482086063, 14583878586,
  14685080841, 14785692954, 14885715048, 14985147247, 15083989673, 15182242448, 15279905693, 15376979527, 15473464069, 15569359436,
  15664665744, 15759383106, 15853511635, 15947051440, 16040002630, 16132365310, 16224139587, 16315325571, 16405923367, 16495933079,
  16585354807, 16674188647, 16762434692, 16850093030, 16937163746, 17023646924, 17109542642, 17194850976, 17279571994, 17363705762,
  17447252339, 17530211779, 17612584131, 17694369439, 17775567741, 17856179068, 17936203447, 18015640897, 18094491432, 18172755058,
  18250431775, 18327521578, 18404024455, 18479940387, 18555269345, 18630011294, 18704166190, 18777733981, 18850714607, 18923107998,
  18994914074, 19066132748, 19136763922, 19206807488, 19276263328, 19345131313, 19413411305, 19481103154, 19548206699, 19614721767,
  19680648172, 19745985716, 19810734189, 19874893366, 19938463011, 20001442872, 20063832683, 20125632163, 20186841017, 20247458932,
  20307485580, 20366920617, 20425763679, 20484014386, 20541672338, 20598737117, 20655208285, 20711085382, 20766367929, 20821055423,
  20875147339, 20928643126, 20981542209, 21033843987, 21085547831, 21136653083, 21187159057, 21237065034, 21286370263, 21335073959,
  21383175299, 21430673423, 21477567429, 21523856372, 21569539261, 21614615056, 21659082664, 21702940934, 21746188655, 21788824547,
  21830847256, 21872255345, 21913047285, 21953221440, 21992776044, 22031712465, 22070032053, 22107736139, 22144826037, 22181303401,
  22217170033, 22252427177, 22287076059, 22321117862, 22354553776, 22387384973, 22419612609, 22451237820, 22482261701, 22512685353,
  22542509859, 22571736286, 22600365683, 22628399053, 22655837356, 22682681587, 22708932777, 22734591830, 22759659607, 22784137058,
  22808025089, 22831324614, 22854036669, 22876162076, 22897701610, 22918656057, 22939026240, 22958812907, 22978016788, 22996638595,
  23014679019, 23032138735, 23049018427, 23065318762, 23081040356, 23096183808, 23110749727, 23124738703, 23138151370, 23150988279,
  23163249868, 23174936619, 23186048993, 23196587977, 23206553539, 23215946113, 23224766113, 23233013934, 23240689950, 23247794513,
  23254327957, 23260290594, 23265682681, 23270504489, 23274756266, 23278438241, 23281550621, 23284093590, 23286067275, 23287471817,
  23288307335, 23288573926, 23288271663, 23287400560, 23285960645, 23283951923, 23281374375, 23278227959, 23274512608, 23270228231,
  23265374712, 23259951871, 23253959543, 23247397537, 23240265637, 23232563600, 23224291157, 23215448522, 23206036307, 23196054064,
  23185501405, 23174377826, 23162682793, 23150415833, 23137576352, 23124163727, 23110177857, 23095618051, 23080483588, 23064773714,
  23048487643, 23031624553, 23014183590, 22996163964, 22977564749, 22958384983, 22938623668, 22918279872, 22897352519, 22875840494,
  22853742751, 22831058093, 22807785617, 22783924151, 22759472367, 22734428892, 22708792306, 22682561143, 22655734010, 22628309342,
  22600285523, 22571660885, 22542433707, 22512602344, 22482164961, 22451119666, 22419464507, 22387197670, 22354317180, 22320820696,
  22286706124, 22251971229, 22216613573, 22180630882, 22144020547, 22106780178, 22068906967, 22030398245, 21991251192, 21951462882,
  21911030314, 21869950363, 21828219774, 21785835201, 21742793178, 21699090119, 21654722319, 21609685908, 21563977012, 21517591460,
  21470524919, 21422772886, 21374330675, 21325193406, 21275355995, 21224813134, 21173559280, 21121588637, 21068895199, 21015472577,
  20961314059, 20906412581, 20850760692, 20794350513, 20737173696, 20679221366, 20620484084, 20560951700, 20500613301, 20439457091,
  20377470233, 20314638663, 20250946807, 20186377232, 20120910120, 20054521631, 19987748777, 19920589854, 19853043130, 19785106865,
  19716840898, 19648272475, 19579307174, 19509943193, 19440174443, 19370003350, 19299428054, 19228446674, 19157057311, 19085253656,
  19013038161, 18940408866, 18867363788, 18793900926, 18720013735, 18645695584, 18570953517, 18495794660, 18420198401, 18344157882,
  18267689651, 18190786816, 18113451915, 18035706639, 17957515212, 17878870490, 17799774965, 17720236064, 17640241582, 17559789089,
  17478876117, 17397500188, 17315658782, 17233354453, 17150584653, 17067341628, 16983622722, 16899430523, 16814762342, 16729626100,
  16644008414, 16557890298, 16471279690, 16384173707, 16296663041, 16208573389, 16119985035, 16030894963, 15941300117, 15851197400,
  15760583670, 15669455742, 15577810387, 15485638426, 15392942443, 15299719067, 15205964878, 15111676404, 15016850122, 14921476267,
  14825557407, 14729089857, 14632069888, 14534493688, 14436350930, 14337644170, 14238369440, 14138522679, 14038099775, 13937096548,
  13835508751, 13733332063, 13630555164, 13527180523, 13423203597, 13318619763, 13213424315, 13107612466, 13001267117, 12894456641,
  12786999693, 12678905881, 12570154919, 12460741301, 12350674808, 12239934346, 12128514115, 12016503225, 11903800477, 11790399683,
  11676294560, 11561478663, 11445945429, 11329688172, 11212717183, 11095008290, 10976554364, 10857348080, 10737399984, 10616684387,
  10495193489, 10372937988, 10249890937, 10126101519, 10001522863, 9876126704, 9749904024, 9622845534, 9494941726, 9366203697,
  9236600522, 9106121907, 8974757298, 8842495799, 8709348707, 8575281992, 8440283782, 8304341872, 8167477986, 8029662955,
  7890831378, 7751023783, 7610213677, 7468363923, 7325500358, 7181562797, 7036586640, 6890497465, 6743316446, 6595014763,
  6445571561, 6294970899, 6143188469, 5990198758, 5835982830, 5680517010, 5523776755, 5365738295, 5206369269, 5045665588,
  4883571864, 4720056207, 4555084993, 4388622416, 4220630204, 4051068492, 3879893632, 3707060096, 3532518432, 3356227068,
  3178114001, 2998117273, 2816169678, 2632197488, 2446119779, 2257847849, 2067282811, 1874318714, 1678823987, 1480657067,
  1279655084, 1075627430, 868350151, 657549439, 442889933, 223944005, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 556 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 426 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98092503 98852910 1000000 tailC_130_1024 426 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 281568240909 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    281568240909 * 760407 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 556, (runPrimalTours 556 130 1024 100 (gsInitList180 556)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 556) (b := 130) (epsP := 1024) (s_sub_b := 426) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98092503) (bp := 98852910) (p := 760407) (q := 1000000)
    (D := 1000000000) (A := 281568240909) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 556 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 386) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 556 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 385) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 556 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 384) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 556 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 384) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 556 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 556 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 556 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 556 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 556 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 556 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 556 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 556 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 165772218 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 556 W14_D_FIN W14_EPS_172 (runCone 556 w14OuterCone c172_out) = 165772218 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 165772218 D24 (1398279 * 1398279) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 556 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 556 556 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 556 556 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 556, (gsSchedUQ24_180 556 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 556 w14OuterStages = (runPrimalTours 556 172 W14_EPS_172 22 (runPrimalTours 556 171 W14_EPS_172 4 (runPrimalTours 556 170 W14_EPS_172 5 (runPrimalTours 556 130 W14_EPS_PRE 100 (gsInitList180 556))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 556 w14OuterStages = (runPrimalTours 556 172 44000 22 (runPrimalTours 556 171 44000 4 (runPrimalTours 556 170 44000 5 (runPrimalTours 556 130 1024 100 (gsInitList180 556))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 556, (runPrimalTours 556 170 44000 5 (runPrimalTours 556 130 1024 100 (gsInitList180 556))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 556, (runPrimalTours 556 171 44000 4 (runPrimalTours 556 170 44000 5 (runPrimalTours 556 130 1024 100 (gsInitList180 556)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 556 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 556) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 556) (le_refl 556)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 556) (le_refl 556)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 165772218 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 556 W14_D_FIN W14_EPS_172
            (runCone 556 w14OuterCone (gsSchedUQ24_180 556 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 556 W14_D_FIN W14_EPS_172 (runCone 556 w14OuterCone c172_out) := hmono_n
      _ = 165772218 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((165772218 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1398279 * 1398279 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
