import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 660` Hermite Multiplier (`gamma = 3472613 / 10000 = 347.261300`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x5 -> 171x5 -> 172x15` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `196295903` (`gamma_exact = 347.260002 <= 347.261300`).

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
def W14_GAMMA_NUM : Nat := 3472613
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 5 W14_EPS_172
  , .primal 172 15 W14_EPS_172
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
[0, 1664560192, 3324068608, 4978525248, 6627930112, 8272283200, 9911584512, 11545834048, 13175031808, 14799177792,
  16418272000, 18032314432, 19641305088, 21245243968, 22844131072, 24437966400, 26026749952, 27610481728, 29189161728, 30762789952,
  32331366400, 33894891072, 35453363968, 37006785088, 38555154432, 40098472000, 41636737792, 43169951808, 44698114048, 46221224512,
  47739283200, 49252290112, 50760245248, 52263148608, 53761000192, 55253800000, 56741548032, 58224244288, 59701888768, 61174481472,
  62642022400, 64104511552, 65561948928, 67014334528, 68461668352, 69903950400, 71341180672, 72773359168, 74200485888, 75622560832,
  77039584000, 78451555392, 79858475008, 81260342848, 82657158912, 84048923200, 85435635712, 86817296448, 88193905408, 89565462592,
  90931968000, 92293421632, 93649823488, 95001173568, 96347471872, 97688718400, 99024913152, 100356056128, 101682147328, 103003186752,
  104319174400, 105630110272, 106935994368, 108236826688, 109532607232, 110823336000, 112109012992, 113389638208, 114665211648, 115935733312,
  117201203200, 118461621312, 119716987648, 120967302208, 122212564992, 123452776000, 124687935232, 125918042688, 127143098368, 128363102272,
  129578054400, 130787954752, 131992803328, 133192600128, 134387345152, 135577038400, 136761679872, 137941269568, 139115807488, 140285293632,
  141449728000, 142609110592, 143763441408, 144912720448, 146056947712, 147196123200, 148330246912, 149459318848, 150583339008, 151702307392,
  152816224000, 153925088832, 155028901888, 156127663168, 157221372672, 158310030400, 159393636352, 160472190528, 161545692928, 162614143552,
  163677542400, 164735889472, 165789184768, 166837428288, 167880620032, 168918760000, 169951848192, 170979884608, 172002869248, 173020802112,
  174033683200, 175041512512, 176044290048, 177042015808, 178034689792, 179022312000, 180004882432, 180982401088, 181954867968, 182922283072,
  183884646400, 184841957952, 185794217728, 186741425728, 187683581952, 188620686400, 189552739072, 190479739968, 191401689088, 192318586432,
  193230432000, 194137225792, 195038967808, 195935658048, 196827296512, 197713883200, 198595418112, 199471901248, 200343332608, 201209712192,
  202071040000, 202927316032, 203778540288, 204624712768, 205465833472, 206301902400, 207132919552, 207958884928, 208779798528, 209595660352,
  210406470400, 211212228672, 212012935168, 212808589888, 213599192832, 214384744000, 215165243392, 215940691008, 216711086848, 217476430912,
  218236723200, 218991963712, 219742152448, 220487289408, 221227374592, 221962408000, 222692389632, 223417319488, 224137197568, 224852023872,
  225561798400, 226266521152, 226966192128, 227660811328, 228350378752, 229034894400, 229714358272, 230388770368, 231058130688, 231722439232,
  232381696000, 233035900992, 233685054208, 234329155648, 234968205312, 235602203200, 236231149312, 236855043648, 237473886208, 238087676992,
  238696416000, 239300103232, 239898738688, 240492322368, 241080854272, 241664334400, 242242762752, 242816139328, 243384464128, 243947737152,
  244505958400, 245059127872, 245607245568, 246150311488, 246688325632, 247221288000, 247749198592, 248272057408, 248789864448, 249302619712,
  249810323200, 250312974912, 250810574848, 251303123008, 251790619392, 252273064000, 252750456832, 253222797888, 253690087168, 254152324672,
  254609510400, 255061644352, 255508726528, 255950756928, 256387735552, 256819662400, 257246537472, 257668360768, 258085132288, 258496852032,
  258903520000, 259305136192, 259701700608, 260093213248, 260479674112, 260861083200, 261237440512, 261608746048, 261974999808, 262336201792,
  262692352000, 263043450432, 263389497088, 263730491968, 264066435072, 264397326400, 264723165952, 265043953728, 265359689728, 265670373952,
  265976006400, 266276587072, 266572115968, 266862593088, 267148018432, 267428392000, 267703713792, 267973983808, 268239202048, 268499368512,
  268754483200, 269004546112, 269249557248, 269489516608, 269724424192, 269954280000, 270179084032, 270398836288, 270613536768, 270823185472,
  271027782400, 271227327552, 271421820928, 271611262528, 271795652352, 271974990400, 272149276672, 272318511168, 272482693888, 272641824832,
  272795904000, 272944931392, 273088907008, 273227830848, 273361702912, 273490523200, 273614291712, 273733008448, 273846673408, 273955286592,
  274058848000, 274157357632, 274250815488, 274339221568, 274422575872, 274500878400, 274574129152, 274642328128, 274705475328, 274763570752,
  274816614400, 274864606272, 274907546368, 274945434688, 274978271232, 275006056000, 275028788992, 275046470208, 275059099648, 275066677312,
  275069203200, 275066677312, 275059099648, 275046470208, 275028788992, 275006056000, 274978271232, 274945434688, 274907546368, 274864606272,
  274816614400, 274763570752, 274705475328, 274642328128, 274574129152, 274500878400, 274422575872, 274339221568, 274250815488, 274157357632,
  274058848000, 273955286592, 273846673408, 273733008448, 273614291712, 273490523200, 273361702912, 273227830848, 273088907008, 272944931392,
  272795904000, 272641824832, 272482693888, 272318511168, 272149276672, 271974990400, 271795652352, 271611262528, 271421820928, 271227327552,
  271027782400, 270823185472, 270613536768, 270398836288, 270179084032, 269954280000, 269724424192, 269489516608, 269249557248, 269004546112,
  268754483200, 268499368512, 268239202048, 267973983808, 267703713792, 267428392000, 267148018432, 266862593088, 266572115968, 266276587072,
  265976006400, 265670373952, 265359689728, 265043953728, 264723165952, 264397326400, 264066435072, 263730491968, 263389497088, 263043450432,
  262692352000, 262336201792, 261974999808, 261608746048, 261237440512, 260861083200, 260479674112, 260093213248, 259701700608, 259305136192,
  258903520000, 258496852032, 258085132288, 257668360768, 257246537472, 256819662400, 256387735552, 255950756928, 255508726528, 255061644352,
  254609510400, 254152324672, 253690087168, 253222797888, 252750456832, 252273064000, 251790619392, 251303123008, 250810574848, 250312974912,
  249810323200, 249302619712, 248789864448, 248272057408, 247749198592, 247221288000, 246688325632, 246150311488, 245607245568, 245059127872,
  244505958400, 243947737152, 243384464128, 242816139328, 242242762752, 241664334400, 241080854272, 240492322368, 239898738688, 239300103232,
  238696416000, 238087676992, 237473886208, 236855043648, 236231149312, 235602203200, 234968205312, 234329155648, 233685054208, 233035900992,
  232381696000, 231722439232, 231058130688, 230388770368, 229714358272, 229034894400, 228350378752, 227660811328, 226966192128, 226266521152,
  225561798400, 224852023872, 224137197568, 223417319488, 222692389632, 221962408000, 221227374592, 220487289408, 219742152448, 218991963712,
  218236723200, 217476430912, 216711086848, 215940691008, 215165243392, 214384744000, 213599192832, 212808589888, 212012935168, 211212228672,
  210406470400, 209595660352, 208779798528, 207958884928, 207132919552, 206301902400, 205465833472, 204624712768, 203778540288, 202927316032,
  202071040000, 201209712192, 200343332608, 199471901248, 198595418112, 197713883200, 196827296512, 195935658048, 195038967808, 194137225792,
  193230432000, 192318586432, 191401689088, 190479739968, 189552739072, 188620686400, 187683581952, 186741425728, 185794217728, 184841957952,
  183884646400, 182922283072, 181954867968, 180982401088, 180004882432, 179022312000, 178034689792, 177042015808, 176044290048, 175041512512,
  174033683200, 173020802112, 172002869248, 170979884608, 169951848192, 168918760000, 167880620032, 166837428288, 165789184768, 164735889472,
  163677542400, 162614143552, 161545692928, 160472190528, 159393636352, 158310030400, 157221372672, 156127663168, 155028901888, 153925088832,
  152816224000, 151702307392, 150583339008, 149459318848, 148330246912, 147196123200, 146056947712, 144912720448, 143763441408, 142609110592,
  141449728000, 140285293632, 139115807488, 137941269568, 136761679872, 135577038400, 134387345152, 133192600128, 131992803328, 130787954752,
  129578054400, 128363102272, 127143098368, 125918042688, 124687935232, 123452776000, 122212564992, 120967302208, 119716987648, 118461621312,
  117201203200, 115935733312, 114665211648, 113389638208, 112109012992, 110823336000, 109532607232, 108236826688, 106935994368, 105630110272,
  104319174400, 103003186752, 101682147328, 100356056128, 99024913152, 97688718400, 96347471872, 95001173568, 93649823488, 92293421632,
  90931968000, 89565462592, 88193905408, 86817296448, 85435635712, 84048923200, 82657158912, 81260342848, 79858475008, 78451555392,
  77039584000, 75622560832, 74200485888, 72773359168, 71341180672, 69903950400, 68461668352, 67014334528, 65561948928, 64104511552,
  62642022400, 61174481472, 59701888768, 58224244288, 56741548032, 55253800000, 53761000192, 52263148608, 50760245248, 49252290112,
  47739283200, 46221224512, 44698114048, 43169951808, 41636737792, 40098472000, 38555154432, 37006785088, 35453363968, 33894891072,
  32331366400, 30762789952, 29189161728, 27610481728, 26026749952, 24437966400, 22844131072, 21245243968, 19641305088, 18032314432,
  16418272000, 14799177792, 13175031808, 11545834048, 9911584512, 8272283200, 6627930112, 4978525248, 3324068608, 1664560192,
  0]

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
[0, 237941128, 475162767, 711664917, 947447581, 1182510760, 1416854455, 1650478668, 1883383401, 2115568655,
  2347034431, 2577780731, 2807807556, 3037114907, 3265702785, 3493571192, 3720720128, 3947149594, 4172859591, 4397850119,
  4622121178, 4845672769, 5068504892, 5290617547, 5512010733, 5732684450, 5952638697, 6171873474, 6390388780, 6608184613,
  6825260972, 7041617856, 7257255264, 7472173193, 7686371642, 7899850608, 8112610090, 8324650085, 8535970591, 8746571605,
  8956453124, 9165615146, 9374057668, 9581780687, 9788784200, 9995068203, 10200632694, 10405477669, 10609603126, 10813009061,
  11015695470, 11217662351, 11418909700, 11619437514, 11819245789, 12018334523, 12216703712, 12414353353, 12611283443, 12807493979,
  13002984958, 13197756377, 13391808234, 13585140526, 13777753251, 13969646406, 14160819989, 14351273999, 14541008433, 14730023290,
  14918318569, 15105894268, 15292750386, 15478886923, 15664303878, 15849001251, 16032979041, 16216237249, 16398775875, 16580594920,
  16761694384, 16942074269, 17121734576, 17300675307, 17478896464, 17656398049, 17833180065, 18009242515, 18184585401, 18359208727,
  18533112497, 18706296715, 18878761385, 19050506511, 19221532098, 19391838152, 19561424677, 19730291679, 19898439164, 20065867138,
  20232575607, 20398564578, 20563834057, 20728384052, 20892214569, 21055325616, 21217717200, 21379389329, 21540342010, 21700575251,
  21860089061, 22018883447, 22176958417, 22334313979, 22490950142, 22646866913, 22802064301, 22956542313, 23110300957, 23263340241,
  23415660173, 23567260760, 23718142009, 23868303927, 24017746521, 24166469797, 24314473760, 24461758417, 24608323771, 24754169828,
  24899296591, 25043704063, 25187392247, 25330361144, 25472610755, 25614141081, 25754952120, 25895043870, 26034416327, 26173069488,
  26311003346, 26448217895, 26584713126, 26720489028, 26855545590, 26989882798, 27123500637, 27256399090, 27388578140, 27520037768,
  27650777955, 27780798680, 27910099923, 28038681662, 28166543875, 28293686540, 28420109635, 28545813137, 28670797024, 28795061274,
  28918605864, 29041430772, 29163535977, 29284921458, 29405587194, 29525533165, 29644759351, 29763265734, 29881052297, 29998119022,
  30114465894, 30230092897, 30345000017, 30459187241, 30572654558, 30685401957, 30797429428, 30908736963, 31019324555, 31129192198,
  31238339888, 31346767622, 31454475398, 31561463216, 31667731076, 31773278982, 31878106937, 31982214947, 32085603019, 32188271162,
  32290219386, 32391447703, 32491956126, 32591744669, 32690813349, 32789162184, 32886791192, 32983700394, 33079889812, 33175359469,
  33270109389, 33364139599, 33457450125, 33550040996, 33641912241, 33733063891, 33823495978, 33913208534, 34002201592, 34090475187,
  34178029354, 34264864130, 34350979551, 34436375655, 34521052480, 34605010064, 34688248447, 34770767667, 34852567765, 34933648780,
  35014010752, 35093653721, 35172577727, 35250782810, 35328269009, 35405036363, 35481084910, 35556414688, 35631025734, 35704918084,
  35778091774, 35850546838, 35922283308, 35993301217, 36063600594, 36133181467, 36202043863, 36270187807, 36337613321, 36404320425,
  36470309136, 36535579470, 36600131439, 36663965052, 36727080316, 36789477232, 36851155800, 36912116015, 36972357868, 37031881345,
  37090686429, 37148773097, 37206141322, 37262791070, 37318722302, 37373934974, 37428429035, 37482204427, 37535261085, 37587598936,
  37639217901, 37690117892, 37740298811, 37789760553, 37838503001, 37886526029, 37933829500, 37980413265, 38026277162, 38071421017,
  38115844641, 38159547831, 38202530366, 38244792007, 38286332534, 38327151746, 38367249458, 38406625501, 38445279723, 38483211987,
  38520422177, 38556910188, 38592675929, 38627719324, 38662040311, 38695638841, 38728514879, 38760668403, 38792099403, 38822807880,
  38852793849, 38882057334, 38910598372, 38938417009, 38965513302, 38991887318, 39017539132, 39042468829, 39066676503, 39090162256,
  39112926198, 39134968447, 39156289127, 39176888370, 39196766314, 39215923104, 39234358891, 39252073830, 39269068082, 39285341813,
  39300895193, 39315728396, 39329841601, 39343234989, 39355908749, 39367863084, 39379098196, 39389614291, 39399411574, 39408490251,
  39416850528, 39424492611, 39431416706, 39437623022, 39443111767, 39447883146, 39451937364, 39455274621, 39457895115, 39459799040,
  39460986588, 39461457947, 39461213299, 39460252822, 39458576690, 39456185071, 39453078127, 39449256014, 39444718882, 39439466877,
  39433500138, 39426818797, 39419422975, 39411312787, 39402488336, 39392949718, 39382697017, 39371730308, 39360049654, 39347655106,
  39334546704, 39320724476, 39306188436, 39290938585, 39274974911, 39258297388, 39240905974, 39222800611, 39203981224, 39184447722,
  39164199996, 39143237919, 39121561345, 39099170109, 39076064024, 39052242883, 39027706457, 39002454495, 38976486721, 38949802834,
  38922402510, 38894285396, 38865451112, 38835899251, 38805629374, 38774641014, 38742933670, 38710506808, 38677359859, 38643492217,
  38608903237, 38573592235, 38537558484, 38500801212, 38463319603, 38425112791, 38386179859, 38346519836, 38306131694, 38265014343,
  38223166630, 38180587332, 38137275154, 38093228721, 38048446573, 38002927160, 37956668830, 37909669822, 37861928255, 37813442112,
  37764209223, 37714227244, 37663493620, 37612010475, 37559779976, 37506804171, 37453084946, 37398624235, 37343423933, 37287486619,
  37230813511, 37173406436, 37115267183, 37056397504, 36996799114, 36936473690, 36875422873, 36813648265, 36751151385, 36687933762,
  36623996886, 36559342209, 36493971146, 36427885074, 36361085284, 36293573077, 36225349715, 36156416422, 36086774384, 36016424698,
  35945368472, 35873606775, 35801140637, 35727971049, 35654098961, 35579525283, 35504250886, 35428276546, 35351603053, 35274231156,
  35196161562, 35117394937, 35037931905, 34957773722, 34876922162, 34795377590, 34713140441, 34630210991, 34546589473, 34462276192,
  34377271289, 34291574859, 34205187683, 34118109755, 34030341025, 33941881392, 33852730708, 33762888775, 33672355345, 33581130252,
  33489213144, 33396603619, 33303301220, 33209305576, 33114616120, 33019232230, 32923153372, 32826378807, 32728908182, 32630740786,
  32531875695, 32432311923, 32332048421, 32231084075, 32129417865, 32027048540, 31923974781, 31820195197, 31715708324, 31610512797,
  31504607000, 31397989237, 31290657733, 31182610892, 31073846908, 30964363484, 30854158654, 30743230262, 30631575885, 30519193317,
  30406079905, 30292233290, 30177650559, 30062328984, 29946265636, 29829457450, 29711901260, 29593593740, 29474531391, 29354710598,
  29234127591, 29112778440, 28990659064, 28867765163, 28744092441, 28619636208, 28494391566, 28368353396, 28241516344, 28113874803,
  27985422904, 27856154487, 27726063091, 27595141924, 27463383928, 27330781546, 27197326805, 27063011276, 26927826031, 26791761590,
  26654807864, 26516954084, 26378188753, 26238499453, 26097872778, 25956294177, 25813747753, 25670216020, 25525679537, 25380116460,
  25233501878, 25085806095, 24937634663, 24788995506, 24639875243, 24490254891, 24340142391, 24189534863, 24038523001, 23886932506,
  23734843663, 23582253461, 23429158846, 23275556724, 23121443956, 22966817361, 22811673712, 22656003835, 22499810316, 22343089788,
  22185838833, 22028053985, 21869731723, 21710862286, 21551448245, 21391485920, 21230971585, 21069901432, 20908265139, 20746065265,
  20583297846, 20419958826, 20256044097, 20091549484, 19926470743, 19760803559, 19594536617, 19427672390, 19260206340, 19092133849,
  18923450216, 18754150660, 18584318087, 18414020875, 18243077685, 18071498130, 17899261931, 17726363588, 17552812888, 17378588743,
  17203685359, 17028191853, 16852007033, 16675124718, 16497538632, 16319242338, 16140229280, 15960492780, 15780043136, 15598856186,
  15416924808, 15234241686, 15050817374, 14866626193, 14681660352, 14495930560, 14309409879, 14122147502, 13934096570, 13745228827,
  13555535268, 13365006616, 13173633374, 12981426652, 12788355538, 12594409752, 12399578752, 12203851659, 12007239783, 11809709111,
  11611247787, 11411843622, 11211518358, 11010242844, 10807951698, 10604685469, 10400417683, 10195111226, 9988791958, 9781399718,
  9572969930, 9363428198, 9152795724, 8941043716, 8728151351, 8514102720, 8298873549, 8082438360, 7864778257, 7645869605,
  7425687904, 7204209430, 6981401873, 6757261195, 6531732066, 6304782657, 6076379410, 5846486591, 5615066005, 5382077872,
  5147478638, 4911222877, 4673261250, 4433552310, 4192024195, 3948615105, 3703258012, 3455879395, 3206398564, 2954727093,
  2700766421, 2444410988, 2185529699, 1923981590, 1659604557, 1392209016, 1121572445, 847423184, 569429454, 287170790,
  0]

private def eVec130 : List Nat :=
[0, 6459085, 12905124, 19337992, 25757563, 32163713, 38556318, 44935255, 51300402, 57651634,
  63988832, 70311874, 76620640, 82915009, 89194862, 95460080, 101710546, 107946141, 114166749, 120372253,
  126562537, 132737486, 138896986, 145040921, 151169178, 157281646, 163378210, 169458760, 175523185, 181571373,
  187603215, 193618601, 199617423, 205599573, 211564942, 217513425, 223444914, 229359305, 235256491, 241136368,
  246998834, 252843783, 258671114, 264480725, 270272514, 276046380, 281802223, 287539944, 293259444, 298960625,
  304643388, 310307637, 315953276, 321580208, 327188338, 332777573, 338347818, 343898980, 349430966, 354943684,
  360437044, 365910954, 371365325, 376800067, 382215091, 387610309, 392985635, 398340980, 403676259, 408991387,
  414286278, 419560849, 424815015, 430048695, 435261805, 440454264, 445625992, 450776908, 455906932, 461015985,
  466103990, 471170868, 476216543, 481240938, 486243977, 491225586, 496185690, 501124216, 506041090, 510936240,
  515809595, 520661083, 525490634, 530298178, 535083646, 539846970, 544588083, 549306916, 554003404, 558677480,
  563329081, 567958140, 572564595, 577148383, 581709440, 586247705, 590763118, 595255617, 599725143, 604171636,
  608595038, 612995291, 617372339, 621726124, 626056590, 630363683, 634647348, 638907531, 643144178, 647357237,
  651546657, 655712385, 659854371, 663972565, 668066919, 672137382, 676183907, 680206447, 684204954, 688179384,
  692129689, 696055826, 699957750, 703835417, 707688786, 711517812, 715322456, 719102675, 722858429, 726589679,
  730296386, 733978510, 737636015, 741268862, 744877016, 748460440, 752019099, 755552958, 759061983, 762546141,
  766005399, 769439725, 772849087, 776233455, 779592798, 782927086, 786236292, 789520385, 792779340, 796013130,
  799221727, 802405106, 805563243, 808696112, 811803692, 814885957, 817942888, 820974460, 823980655, 826961451,
  829916829, 832846770, 835751255, 838630268, 841483790, 844311807, 847114301, 849891259, 852642665, 855368507,
  858068771, 860743445, 863392517, 866015977, 868613813, 871186017, 873732578, 876253489, 878748742, 881218330,
  883662246, 886080485, 888473041, 890839909, 893181087, 895496570, 897786355, 900050442, 902288828, 904501512,
  906688495, 908849777, 910985359, 913095242, 915179430, 917237924, 919270729, 921277848, 923259287, 925215050,
  927145143, 929049574, 930928349, 932781475, 934608961, 936410817, 938187050, 939937672, 941662692, 943362123,
  945035975, 946684261, 948306993, 949904186, 951475852, 953022007, 954542665, 956037842, 957507554, 958951818,
  960370650, 961764069, 963132092, 964474738, 965792027, 967083977, 968350610, 969591947, 970808007, 971998814,
  973164389, 974304754, 975419934, 976509952, 977574832, 978614598, 979629276, 980618891, 981583470, 982523038,
  983437623, 984327252, 985191952, 986031753, 986846683, 987636771, 988402047, 989142540, 989858281, 990549301,
  991215632, 991857304, 992474350, 993066803, 993634695, 994178060, 994696931, 995191343, 995661329, 996106926,
  996528167, 996925089, 997297727, 997646119, 997970300, 998270310, 998546187, 998797971, 999025702, 999229422,
  999409173, 999564998, 999696941, 999805046, 999889358, 999949923, 999986788, 1000000000, 999989607, 999955657,
  999898201, 999817287, 999712966, 999585289, 999434309, 999260077, 999062646, 998842070, 998598403, 998331699,
  998042013, 997729401, 997393920, 997035625, 996654573, 996250823, 995824432, 995375458, 994903961, 994410000,
  993893634, 993354924, 992793931, 992210714, 991605336, 990977859, 990328343, 989656853, 988963449, 988248196,
  987511158, 986752397, 985971977, 985169964, 984346421, 983501414, 982635007, 981747267, 980838259, 979908049,
  978956702, 977984287, 976990868, 975976514, 974941291, 973885267, 972808508, 971711084, 970593061, 969454508,
  968295492, 967116084, 965916350, 964696360, 963456182, 962195886, 960915540, 959615215, 958294979, 956954901,
  955595053, 954215502, 952816319, 951397574, 949959337, 948501677, 947024666, 945528373, 944012869, 942478223,
  940924506, 939351790, 937760143, 936149637, 934520343, 932872330, 931205670, 929520432, 927816689, 926094510,
  924353966, 922595128, 920818066, 919022851, 917209554, 915378246, 913528997, 911661877, 909776958, 907874309,
  905954002, 904016107, 902060693, 900087833, 898097596, 896090052, 894065272, 892023325, 889964283, 887888214,
  885795190, 883685279, 881558553, 879415080, 877254931, 875078174, 872884880, 870675119, 868448958, 866206468,
  863947719, 861672778, 859381715, 857074654, 854751717, 852413028, 850058708, 847688876, 845303651, 842903153,
  840487499, 838056805, 835611187, 833150760, 830675638, 828185933, 825681759, 823163225, 820630444, 818083523,
  815522573, 812947701, 810359014, 807756618, 805140619, 802511121, 799868229, 797212045, 794542672, 791860210,
  789164762, 786456426, 783735301, 781001487, 778255081, 775496179, 772724877, 769941272, 767145458, 764337528,
  761517576, 758685694, 755841975, 752986509, 750119386, 747240696, 744350528, 741448971, 738536112, 735612038,
  732676835, 729730589, 726773385, 723805307, 720826439, 717836863, 714836663, 711825919, 708804713, 705773126,
  702731237, 699679126, 696616871, 693544549, 690462240, 687370019, 684267963, 681156147, 678034646, 674903536,
  671762889, 668612779, 665453280, 662284462, 659106399, 655919160, 652722817, 649517440, 646303098, 643079860,
  639847795, 636606970, 633357452, 630099310, 626832608, 623557413, 620273791, 616981805, 613681521, 610373002,
  607056312, 603731513, 600398667, 597057838, 593709085, 590352470, 586988054, 583615897, 580236057, 576848595,
  573453568, 570051035, 566641054, 563223682, 559798976, 556366993, 552927787, 549481415, 546027932, 542567393,
  539099852, 535625362, 532143978, 528655752, 525160737, 521658985, 518150548, 514635477, 511113824, 507585638,
  504050971, 500509872, 496962391, 493408576, 489848477, 486282141, 482709618, 479130953, 475546195, 471955391,
  468358587, 464755829, 461153071, 457550313, 453947555, 450344797, 446742039, 443139281, 439536523, 435933765,
  432331007, 428728249, 425125491, 421522733, 417919975, 414317217, 410714459, 407111701, 403508943, 399906185,
  396303427, 392700669, 389097911, 385495153, 381892395, 378289637, 374686879, 371084121, 367481363, 363878605,
  360275847, 356673089, 353070331, 349467573, 345864815, 342262057, 338659299, 335056541, 331453783, 327851025,
  324248267, 320645509, 317042751, 313439993, 309837235, 306234477, 302631719, 299028961, 295426203, 291823445,
  288220687, 284617929, 281015171, 277412413, 273809655, 270206897, 266604139, 263001381, 259398623, 255795865,
  252193107, 248590349, 244987591, 241384833, 237782075, 234179317, 230576559, 226973801, 223371043, 219768285,
  216165527, 212562769, 208960011, 205357253, 201754495, 198151737, 194548979, 190946221, 187343463, 183740705,
  180137947, 176535189, 172932431, 169329673, 165726914, 162124155, 158521396, 154918637, 151315878, 147713119,
  144110360, 140507601, 136904842, 133302083, 129699324, 126096565, 122493806, 118891047, 115288288, 111685529,
  108082770, 104480011, 100877252, 97274493, 93671734, 90068975, 86466216, 82863457, 79260698, 75657939,
  72055180, 68452421, 64849662, 61246903, 57644144, 54041385, 50438626, 46835867, 43233108, 39630349,
  36027590, 32424831, 28822072, 25219313, 21616554, 18013795, 14411036, 10808277, 7205518, 3602759,
  0]

private def u130 : List Nat :=
[0, 237941129, 475162768, 711664918, 947447582, 1182510762, 1416854457, 1650478670, 1883383403, 2115568657,
  2347034434, 2577780734, 2807807559, 3037114910, 3265702788, 3493571196, 3720720132, 3947149598, 4172859595, 4397850123,
  4622121183, 4845672774, 5068504897, 5290617552, 5512010738, 5732684456, 5952638703, 6171873480, 6390388786, 6608184619,
  6825260979, 7041617863, 7257255271, 7472173200, 7686371649, 7899850616, 8112610098, 8324650093, 8535970599, 8746571613,
  8956453133, 9165615155, 9374057677, 9581780696, 9788784209, 9995068213, 10200632704, 10405477679, 10609603136, 10813009071,
  11015695481, 11217662362, 11418909711, 11619437525, 11819245800, 12018334534, 12216703724, 12414353365, 12611283455, 12807493991,
  13002984970, 13197756390, 13391808247, 13585140539, 13777753264, 13969646419, 14160820002, 14351274013, 14541008447, 14730023304,
  14918318583, 15105894282, 15292750401, 15478886938, 15664303893, 15849001266, 16032979056, 16216237264, 16398775891, 16580594936,
  16761694400, 16942074285, 17121734592, 17300675323, 17478896481, 17656398066, 17833180082, 18009242532, 18184585418, 18359208744,
  18533112515, 18706296733, 18878761403, 19050506529, 19221532116, 19391838170, 19561424695, 19730291698, 19898439183, 20065867157,
  20232575626, 20398564597, 20563834076, 20728384072, 20892214589, 21055325636, 21217717220, 21379389349, 21540342030, 21700575271,
  21860089082, 22018883468, 22176958438, 22334314000, 22490950163, 22646866934, 22802064322, 22956542335, 23110300979, 23263340263,
  23415660195, 23567260782, 23718142031, 23868303949, 24017746544, 24166469820, 24314473783, 24461758440, 24608323794, 24754169851,
  24899296614, 25043704086, 25187392271, 25330361168, 25472610779, 25614141105, 25754952144, 25895043894, 26034416351, 26173069512,
  26311003371, 26448217920, 26584713151, 26720489053, 26855545615, 26989882823, 27123500662, 27256399115, 27388578166, 27520037794,
  27650777981, 27780798706, 27910099949, 28038681688, 28166543901, 28293686566, 28420109661, 28545813164, 28670797051, 28795061301,
  28918605891, 29041430799, 29163536004, 29284921485, 29405587221, 29525533192, 29644759378, 29763265762, 29881052325, 29998119050,
  30114465922, 30230092925, 30345000045, 30459187269, 30572654586, 30685401985, 30797429456, 30908736992, 31019324584, 31129192227,
  31238339917, 31346767651, 31454475427, 31561463245, 31667731105, 31773279011, 31878106966, 31982214976, 32085603048, 32188271192,
  32290219416, 32391447733, 32491956156, 32591744699, 32690813379, 32789162214, 32886791222, 32983700424, 33079889842, 33175359499,
  33270109419, 33364139629, 33457450156, 33550041027, 33641912272, 33733063922, 33823496009, 33913208565, 34002201623, 34090475218,
  34178029385, 34264864161, 34350979582, 34436375686, 34521052511, 34605010095, 34688248478, 34770767699, 34852567797, 34933648812,
  35014010784, 35093653753, 35172577759, 35250782842, 35328269041, 35405036395, 35481084942, 35556414720, 35631025766, 35704918116,
  35778091806, 35850546870, 35922283340, 35993301249, 36063600626, 36133181499, 36202043895, 36270187839, 36337613354, 36404320458,
  36470309169, 36535579503, 36600131472, 36663965085, 36727080349, 36789477265, 36851155833, 36912116048, 36972357901, 37031881378,
  37090686462, 37148773130, 37206141355, 37262791103, 37318722335, 37373935007, 37428429068, 37482204460, 37535261118, 37587598969,
  37639217934, 37690117925, 37740298844, 37789760586, 37838503034, 37886526062, 37933829533, 37980413298, 38026277195, 38071421050,
  38115844674, 38159547864, 38202530399, 38244792040, 38286332567, 38327151779, 38367249491, 38406625534, 38445279756, 38483212020,
  38520422210, 38556910221, 38592675962, 38627719357, 38662040344, 38695638874, 38728514912, 38760668436, 38792099436, 38822807913,
  38852793882, 38882057367, 38910598405, 38938417042, 38965513335, 38991887351, 39017539165, 39042468862, 39066676536, 39090162289,
  39112926231, 39134968480, 39156289160, 39176888403, 39196766347, 39215923137, 39234358924, 39252073863, 39269068115, 39285341846,
  39300895226, 39315728429, 39329841634, 39343235022, 39355908782, 39367863117, 39379098229, 39389614324, 39399411607, 39408490284,
  39416850561, 39424492644, 39431416739, 39437623055, 39443111800, 39447883179, 39451937397, 39455274654, 39457895148, 39459799073,
  39460986621, 39461457980, 39461213332, 39460252855, 39458576723, 39456185104, 39453078160, 39449256047, 39444718915, 39439466909,
  39433500170, 39426818829, 39419423007, 39411312819, 39402488368, 39392949750, 39382697049, 39371730340, 39360049686, 39347655138,
  39334546736, 39320724508, 39306188468, 39290938617, 39274974943, 39258297420, 39240906006, 39222800643, 39203981256, 39184447754,
  39164200028, 39143237950, 39121561376, 39099170140, 39076064055, 39052242914, 39027706488, 39002454526, 38976486752, 38949802865,
  38922402541, 38894285427, 38865451143, 38835899282, 38805629405, 38774641045, 38742933701, 38710506839, 38677359890, 38643492247,
  38608903267, 38573592265, 38537558514, 38500801242, 38463319633, 38425112821, 38386179889, 38346519866, 38306131724, 38265014373,
  38223166660, 38180587362, 38137275184, 38093228751, 38048446602, 38002927189, 37956668859, 37909669851, 37861928284, 37813442141,
  37764209252, 37714227273, 37663493649, 37612010504, 37559780005, 37506804200, 37453084975, 37398624263, 37343423961, 37287486647,
  37230813539, 37173406464, 37115267211, 37056397532, 36996799142, 36936473718, 36875422901, 36813648293, 36751151413, 36687933789,
  36623996913, 36559342236, 36493971173, 36427885101, 36361085311, 36293573104, 36225349742, 36156416449, 36086774411, 36016424725,
  35945368499, 35873606801, 35801140663, 35727971075, 35654098987, 35579525309, 35504250912, 35428276572, 35351603079, 35274231182,
  35196161588, 35117394963, 35037931930, 34957773747, 34876922187, 34795377615, 34713140466, 34630211016, 34546589498, 34462276217,
  34377271314, 34291574884, 34205187707, 34118109779, 34030341049, 33941881416, 33852730732, 33762888799, 33672355369, 33581130276,
  33489213168, 33396603643, 33303301243, 33209305599, 33114616143, 33019232253, 32923153395, 32826378830, 32728908205, 32630740809,
  32531875718, 32432311946, 32332048443, 32231084097, 32129417887, 32027048562, 31923974803, 31820195219, 31715708346, 31610512819,
  31504607022, 31397989259, 31290657754, 31182610913, 31073846929, 30964363505, 30854158675, 30743230283, 30631575906, 30519193338,
  30406079926, 30292233310, 30177650579, 30062329004, 29946265656, 29829457470, 29711901280, 29593593760, 29474531411, 29354710618,
  29234127610, 29112778459, 28990659083, 28867765182, 28744092460, 28619636227, 28494391585, 28368353415, 28241516363, 28113874821,
  27985422922, 27856154505, 27726063109, 27595141942, 27463383946, 27330781564, 27197326823, 27063011293, 26927826048, 26791761607,
  26654807881, 26516954101, 26378188770, 26238499470, 26097872795, 25956294194, 25813747769, 25670216036, 25525679553, 25380116476,
  25233501894, 25085806111, 24937634679, 24788995522, 24639875258, 24490254906, 24340142406, 24189534878, 24038523016, 23886932521,
  23734843678, 23582253476, 23429158861, 23275556738, 23121443970, 22966817375, 22811673726, 22656003849, 22499810330, 22343089802,
  22185838847, 22028053998, 21869731736, 21710862299, 21551448258, 21391485933, 21230971598, 21069901445, 20908265152, 20746065278,
  20583297858, 20419958838, 20256044109, 20091549496, 19926470755, 19760803571, 19594536629, 19427672402, 19260206351, 19092133860,
  18923450227, 18754150671, 18584318098, 18414020886, 18243077696, 18071498141, 17899261941, 17726363598, 17552812898, 17378588753,
  17203685369, 17028191863, 16852007043, 16675124728, 16497538642, 16319242347, 16140229289, 15960492789, 15780043145, 15598856195,
  15416924817, 15234241695, 15050817383, 14866626201, 14681660360, 14495930568, 14309409887, 14122147510, 13934096578, 13745228835,
  13555535276, 13365006624, 13173633381, 12981426659, 12788355545, 12594409759, 12399578759, 12203851666, 12007239790, 11809709118,
  11611247793, 11411843628, 11211518364, 11010242850, 10807951704, 10604685475, 10400417689, 10195111232, 9988791963, 9781399723,
  9572969935, 9363428203, 9152795729, 8941043721, 8728151356, 8514102725, 8298873554, 8082438364, 7864778261, 7645869609,
  7425687908, 7204209434, 6981401877, 6757261199, 6531732070, 6304782660, 6076379413, 5846486594, 5615066008, 5382077875,
  5147478641, 4911222880, 4673261253, 4433552313, 4192024197, 3948615107, 3703258014, 3455879397, 3206398566, 2954727095,
  2700766423, 2444410990, 2185529700, 1923981591, 1659604558, 1392209017, 1121572446, 847423185, 569429455, 287170791,
  0]

private def c169_out : List Nat :=
[0, 216391632, 432147395, 647267010, 861750200, 1075596688, 1288806197, 1501378451, 1713313175, 1924610094,
  2135268933, 2345289419, 2554671278, 2763414237, 2971518024, 3178982367, 3385806993, 3591991632, 3797536011, 4002439860,
  4206702909, 4410324886, 4613305521, 4815644544, 5017341684, 5218396671, 5418809235, 5618579104, 5817706009, 6016189678,
  6214029841, 6411226228, 6607778568, 6803686591, 6998950028, 7193568608, 7387542063, 7580870125, 7773552525, 7965588995,
  8156979269, 8347723080, 8537820163, 8727270252, 8916073084, 9104228395, 9291735922, 9478595404, 9664806580, 9850369190,
  10035282976, 10219547679, 10403163043, 10586128811, 10768444729, 10950110544, 11131126003, 11311490855, 11491204849, 11670267737,
  11848679271, 12026439204, 12203547291, 12380003288, 12555806953, 12730958044, 12905456321, 13079301545, 13252493479, 13425031887,
  13596916534, 13768147186, 13938723612, 14108645581, 14277912864, 14446525233, 14614482462, 14781784326, 14948430601, 15114421064,
  15279755495, 15444433675, 15608455384, 15771820406, 15934528526, 16096579529, 16257973202, 16418709333, 16578787711, 16738208127,
  16896970373, 17055074242, 17212519527, 17369306024, 17525433530, 17680901841, 17835710756, 17989860075, 18143349598, 18296179126,
  18448348461, 18599857407, 18750705767, 18900893346, 19050419949, 19199285382, 19347489452, 19495031967, 19641912734, 19788131561,
  19933688257, 20078582632, 20222814494, 20366383654, 20509289921, 20651533106, 20793113019, 20934029469, 21074282267, 21213871223,
  21352796147, 21491056848, 21628653135, 21765584816, 21901851700, 22037453594, 22172390304, 22306661637, 22440267397, 22573207388,
  22705481413, 22837089273, 22968030768, 23098305697, 23227913857, 23356855043, 23485129048, 23612735663, 23739674677, 23865945876,
  23991549045, 24116483964, 24240750412, 24364348164, 24487276992, 24609536664, 24731126944, 24852047593, 24972298366, 25091879014,
  25210789284, 25329028916, 25446597645, 25563495199, 25679721300, 25795275663, 25910157994, 26024368012, 26137905452, 26250770065,
  26362961615, 26474479878, 26585324642, 26695495706, 26804992883, 26913815996, 27021964880, 27129439381, 27236239355, 27342364670,
  27447815205, 27552590848, 27656691498, 27760117064, 27862867464, 27964942626, 28066342489, 28167066998, 28267116110, 28366489789,
  28465188008, 28563210751, 28660558010, 28757229783, 28853226078, 28948546911, 29043192304, 29137162287, 29230456897, 29323076179,
  29415020184, 29506288969, 29596882600, 29686801147, 29776044687, 29864613304, 29952507086, 30039726129, 30126270534, 30212140407,
  30297335860, 30381857008, 30465703975, 30548876887, 30631375874, 30713201072, 30794352620, 30874830662, 30954635345, 31033766821,
  31112225245, 31190010775, 31267123573, 31343563804, 31419331635, 31494427238, 31568850785, 31642602453, 31715682420, 31788090866,
  31859827973, 31930893926, 32001288910, 32071013113, 32140066724, 32208449932, 32276162928, 32343205905, 32409579054, 32475282569,
  32540316644, 32604681471, 32668377245, 32731404159, 32793762406, 32855452179, 32916473673, 32976827088, 33036512622, 33095530473,
  33153880836, 33211563904, 33268579868, 33324928917, 33380611237, 33435627015, 33489976434, 33543659675, 33596676914, 33649028324,
  33700714075, 33751734332, 33802089256, 33851779005, 33900803731, 33949163582, 33996858701, 34043889226, 34090255289, 34135957017,
  34180994532, 34225367951, 34269077386, 34312122941, 34354504715, 34396222797, 34437277271, 34477668214, 34517395693, 34556459769,
  34594860493, 34632597908, 34669672049, 34706082941, 34741830599, 34776915028, 34811336225, 34845094176, 34878188855, 34910620226,
  34942388241, 34973492839, 35003933947, 35033711480, 35062825341, 35091275416, 35119061580, 35146183692, 35172641597, 35198435123,
  35223564083, 35248028274, 35271827474, 35294961444, 35317429926, 35339232644, 35360369301, 35380839581, 35400643145, 35419779632,
  35438248659, 35456049817, 35473182672, 35489646765, 35505441607, 35520566682, 35535021443, 35548805312, 35561917677, 35574357891,
  35586125270, 35597219091, 35607638588, 35617382953, 35626451329, 35634842810, 35642556435, 35649591185, 35655945978, 35661619661,
  35666611006, 35670918700, 35674541334, 35677477389, 35679725214, 35681286576, 35682163587, 35682358506, 35681873020, 35680708797,
  35678867458, 35676350628, 35673159913, 35669296898, 35664763146, 35659560175, 35653689508, 35647152648, 35639951075, 35632086252,
  35623559591, 35614372459, 35604526256, 35594022415, 35582862240, 35571046985, 35558577996, 35545456569, 35531684009, 35517261740,
  35502190966, 35486472843, 35470108533, 35453099237, 35435446075, 35417150147, 35398212532, 35378634287, 35358416449, 35337560063,
  35316066153, 35293935691, 35271169628, 35247768925, 35223734520, 35199067393, 35173768440, 35147838438, 35121278207, 35094088545,
  35066270781, 35037825207, 35008752586, 34979053660, 34948729148, 34917779746, 34886206129, 34854008947, 34821188828, 34787746343,
  34753682073, 34718996577, 34683690390, 34647764023, 34611217963, 34574052638, 34536268486, 34497865923, 34458845339, 34419207100,
  34378951508, 34338078879, 34296589503, 34254483645, 34211761543, 34168423410, 34124469432, 34079899769, 34034714512, 33988913767,
  33942497612, 33895466097, 33847819245, 33799557049, 33750679993, 33701188964, 33651083769, 33600364274, 33549030225, 33497081338,
  33444517387, 33391338024, 33337542868, 33283132068, 33228105173, 33172461698, 33116201124, 33059322897, 33001826426, 32943711086,
  32884976316, 32825621414, 32765645641, 32705048220, 32643828439, 32581985439, 32519518321, 32456426253, 32392708250, 32328363622,
  32263391408, 32197790483, 32131559678, 32064697773, 31997203501, 31929075668, 31860312903, 31790913783, 31720876831, 31650200514,
  31578883376, 31506923766, 31434319974, 31361070228, 31287172895, 31212626178, 31137427905, 31061576156, 30985068866, 30907903762,
  30830078738, 30751591343, 30672439351, 30592620109, 30512131104, 30430969668, 30349133026, 30266618324, 30183422581, 30099542684,
  30014975425, 29929717476, 29843765382, 29757115570, 29669764294, 29581707808, 29492942059, 29403462831, 29313265733, 29222346187,
  29130699418, 29038320441, 28945204044, 28851344776, 28756736925, 28661374567, 28565251388, 28468360743, 28370695631, 28272248654,
  28173011979, 28072977296, 27972135758, 27870477944, 27767993710, 27664672134, 27560501395, 27455468614, 27349559664, 27242758880,
  27135048707, 27026409162, 26916816170, 26806833637, 26696521402, 26585906710, 26474895141, 26363484892, 26251669874, 26139452513,
  26026830949, 25913803301, 25800367670, 25686517747, 25572255984, 25457580421, 25342489075, 25226979945, 25111046486, 24994682067,
  24877893732, 24760688607, 24643046080, 24524959293, 24406444794, 24287495690, 24168114521, 24048322977, 23928085282, 23807394292,
  23686252498, 23564667329, 23442626579, 23320127818, 23197168577, 23073746379, 22949858705, 22825508108, 22700692040, 22575402747,
  22449637573, 22323399106, 22196684657, 22069502147, 21941838193, 21813673809, 21685016933, 21555864682, 21426307748, 21296171828,
  21165537205, 21034400865, 20902759751, 20770610766, 20637950768, 20504776572, 20371084949, 20236866720, 20102124469, 19966854825,
  19831054367, 19694719625, 19557847075, 19420426952, 19282461824, 19143948006, 19004881769, 18865259301, 18725070275, 18584317247,
  18442996248, 18301103219, 18158634047, 18015584552, 17871950487, 17727727531, 17582904364, 17437483455, 17291460261, 17144830158,
  16997588441, 16849730324, 16701338707, 16552481963, 16402978747, 16252838666, 16102041436, 15950581550, 15798468789, 15645682059,
  15492215560, 15338158402, 15183409386, 15027962324, 14871810933, 14714948768, 14557369266, 14399065741, 14240048484, 14080293323,
  13919793129, 13758540577, 13596546213, 13433784347, 13270247181, 13105945412, 12940852093, 12775016407, 12608391483, 12440949056,
  12272680108, 12103575350, 11933625274, 11762840977, 11591191534, 11418666651, 11245255774, 11070948007, 10895754647, 10719641664,
  10542597186, 10364609008, 10185698854, 10005837555, 9824959710, 9643105847, 9460249472, 9276353450, 9091443616, 8905459787,
  8718437362, 8530301919, 8341074632, 8150726680, 7959237210, 7766590280, 7572761582, 7377725603, 7181463407, 6983951319,
  6785164796, 6585080068, 6383664774, 6180914825, 5976774833, 5771212908, 5564195426, 5355686581, 5145648101, 4934040121,
  4720818993, 4505939189, 4289351257, 4071013625, 3850854290, 3628811294, 3404817431, 3178798973, 2950674996, 2720356797,
  2487745491, 2252735126, 2015194131, 1774980943, 1531932692, 1285858770, 1036535223, 783688243, 526982469, 265990273,
  0]

private def c170_out : List Nat :=
[0, 201706467, 402806030, 603298609, 803184125, 1002462498, 1201133651, 1399197505, 1596653983, 1793503009,
  1989744506, 2185378400, 2380404616, 2574823081, 2768633722, 2961836467, 3154431245, 3346417985, 3537796619, 3728567077,
  3918729293, 4108283199, 4297228731, 4485565823, 4673294413, 4860414437, 5046925834, 5232828544, 5418122507, 5602807665,
  5786883961, 5970351339, 6153209743, 6335459120, 6517099417, 6698130583, 6878552567, 7058365320, 7237568793, 7416162940,
  7594147714, 7771523071, 7948288967, 8124445360, 8299992208, 8474929472, 8649257112, 8822975091, 8996083372, 9168581919,
  9340470698, 9511749676, 9682418820, 9852478100, 10021927485, 10190766947, 10358996458, 10526615991, 10693625520, 10860025021,
  11025814470, 11190993845, 11355563124, 11519522287, 11682871314, 11845610186, 12007738886, 12169257397, 12330165703, 12490463789,
  12650151642, 12809229249, 12967696597, 13125553675, 13282800472, 13439436979, 13595463186, 13750879085, 13905684669, 14059879930,
  14213464862, 14366439459, 14518803716, 14670557628, 14821701191, 14972234401, 15122157255, 15271469749, 15420171881, 15568263648,
  15715745048, 15862616079, 16008876740, 16154527028, 16299566942, 16443996480, 16587815641, 16731024422, 16873622822, 17015610839,
  17156988471, 17297755714, 17437912567, 17577459025, 17716395085, 17854720743, 17992435993, 18129540830, 18266035248, 18401919240,
  18537192798, 18671855913, 18805908575, 18939350773, 19072182495, 19204403728, 19336014458, 19467014668, 19597404341, 19727183458,
  19856351998, 19984909939, 20112857257, 20240193925, 20366919915, 20493035197, 20618539738, 20743433503, 20867716455, 20991388553,
  21114449754, 21236900012, 21358739279, 21479967503, 21600584628, 21720590595, 21839985342, 21958768802, 22076940906, 22194501578,
  22311450740, 22427788308, 22543514194, 22658628304, 22773130539, 22887020795, 23000298961, 23112964921, 23225018550, 23336459719,
  23447288289, 23557504113, 23667107037, 23776096897, 23884473538, 23992236816, 24099386597, 24205922760, 24311845192, 24417153791,
  24521848461, 24625929116, 24729395677, 24832248075, 24934486247, 25036110139, 25137119703, 25237514901, 25337295700, 25436462075,
  25535014009, 25632951490, 25730274513, 25826983080, 25923077200, 26018556887, 26113422161, 26207673048, 26301309581, 26394331799,
  26486739746, 26578533472, 26669713031, 26760278482, 26850229891, 26939567326, 27028290862, 27116400576, 27203896551, 27290778873,
  27377047633, 27462702925, 27547744847, 27632173501, 27715988993, 27799191431, 27881780928, 27963757599, 28045121562, 28125872937,
  28206011850, 28285538428, 28364452798, 28442755092, 28520445442, 28597523983, 28673990852, 28749846188, 28825090131, 28899722822,
  28973744404, 29047155021, 29119954819, 29192143943, 29263722541, 29334690760, 29405048748, 29474796653, 29543934623, 29612462808,
  29680381356, 29747690415, 29814390133, 29880480657, 29945962135, 30010834712, 30075098534, 30138753746, 30201800490, 30264238908,
  30326069140, 30387291324, 30447905598, 30507912096, 30567310954, 30626102312, 30684286305, 30741863068, 30798832730, 30855195419,
  30910951258, 30966100367, 31020642863, 31074578861, 31127908471, 31180631800, 31232748951, 31284260020, 31335165099, 31385464275,
  31435157630, 31484245241, 31532727179, 31580603509, 31627874290, 31674539576, 31720599413, 31766053842, 31810902896, 31855146605,
  31898784990, 31941818065, 31984245837, 32026068304, 32067285457, 32107897278, 32147903740, 32187304808, 32226100437, 32264290573,
  32301875153, 32338854103, 32375227339, 32410994766, 32446156280, 32480711766, 32514661096, 32548004130, 32580740717, 32612870692,
  32644393879, 32675310087, 32705619112, 32735320735, 32764414724, 32792900830, 32820778791, 32848048326, 32874709140, 32900760920,
  32926203335, 32951036036, 32975258654, 32998870803, 33021872074, 33044262039, 33066040248, 33087206228, 33107759483, 33127699491,
  33147025706, 33165737555, 33183834436, 33201315719, 33218180744, 33234428818, 33250059216, 33265071177, 33279463903, 33293236556,
  33306388258, 33318918085, 33330825067, 33342108184, 33352766362, 33362798468, 33372203307, 33380979614, 33389126049, 33396641187,
  33403523508, 33409771384, 33415383054, 33420359980, 33424703604, 33428415712, 33431498240, 33433952556, 33435780011, 33436981911,
  33437559569, 33437514280, 33436847319, 33435559943, 33433653365, 33431128804, 33427987462, 33424230520, 33419859143, 33414874448,
  33409277509, 33403069433, 33396251363, 33388824315, 33380789258, 33372147252, 33362899311, 33353046457, 33342589836, 33331530374,
  33319868951, 33307606456, 33294743816, 33281281882, 33267221486, 33252563438, 33237308531, 33221457538, 33205011243, 33187970409,
  33170335749, 33152107958, 33133287740, 33113875780, 33093872806, 33073279462, 33052096278, 33030323826, 33007962658, 32985013857,
  32961477474, 32937354032, 32912644032, 32887347956, 32861466263, 32834999393, 32807947763, 32780311769, 32752091751, 32723288062,
  32693901033, 32663930973, 32633378168, 32602242883, 32570525324, 32538225709, 32505344235, 32471881075, 32437836379, 32403210235,
  32368002745, 32332213988, 32295844019, 32258892867, 32221360537, 32183247010, 32144552240, 32105276115, 32065418539, 32024979390,
  31983958519, 31942355749, 31900170878, 31857404192, 31814056377, 31770127049, 31725615882, 31680522433, 31634846229, 31588586858,
  31541743786, 31494316447, 31446304804, 31397708225, 31348526044, 31298757562, 31248402048, 31197458734, 31145926820, 31093805570,
  31041094109, 30987791527, 30933896875, 30879409273, 30824327694, 30768651071, 30712378407, 30655508551, 30598040650, 30539973579,
  30481306054, 30422036745, 30362164275, 30301687220, 30240604229, 30178913778, 30116614290, 30053704136, 29990181632, 29926045171,
  29861292954, 29795923125, 29729933765, 29663323096, 29596089177, 29528229694, 29459742586, 29390625648, 29320876469, 29250492805,
  29179472070, 29107811902, 29035509516, 28962562267, 28888967356, 28814721877, 28739822850, 28664267166, 28588051587, 28511172782,
  28433627300, 28355411565, 28276521884, 28196954395, 28116705233, 28035770232, 27954145061, 27871825219, 27788806019, 27705082577,
  27620649803, 27535502381, 27449634757, 27363041121, 27275715450, 27187651335, 27098842039, 27009280470, 26918959144, 26827870144,
  26736005079, 26643355025, 26549910488, 26455661255, 26360596340, 26264703865, 26167970900, 26070383274, 25971925288, 25872579363,
  25772325508, 25671139663, 25569566017, 25467602830, 25365309941, 25262714596, 25159722373, 25056331470, 24952535799, 24848337784,
  24743735566, 24638727264, 24533310979, 24427480402, 24321237985, 24214581768, 24107509768, 24000019984, 23892105871, 23783760798,
  23674991809, 23565806030, 23456182849, 23346115409, 23235620256, 23124690499, 23013328676, 22901556478, 22789338129, 22676666485,
  22563544038, 22449978215, 22335956811, 22221477396, 22106537502, 21991134651, 21875266323, 21758935072, 21642138350, 21524868403,
  21407122575, 21288903454, 21170208351, 21051045187, 20931400579, 20811255541, 20690618011, 20569485106, 20447947518, 20325830944,
  20203215668, 20080098674, 19956476907, 19832347268, 19707706616, 19582551766, 19456879489, 19330680606, 19203957702, 19076707404,
  18948926293, 18820610897, 18691757693, 18562356916, 18432411134, 18301916662, 18170869771, 18039266649, 17907096969, 17774363287,
  17641061635, 17507187952, 17372738126, 17237707977, 17102093258, 16965889648, 16829085827, 16691684265, 16553680418, 16415069662,
  16275847292, 16136008521, 15995636250, 15854798852, 15713314982, 15571194248, 15428416364, 15284975824, 15140882409, 14996115025,
  14850667872, 14704630060, 14557900390, 14410472674, 14262340629, 14113497810, 13963937654, 13813653475, 13662655564, 13510919749,
  13358438901, 13205205695, 13051230677, 12896488158, 12740970338, 12584687915, 12427613942, 12269797602, 12111192024, 11951768943,
  11791519341, 11630433929, 11468503199, 11305738248, 11142108151, 10977602615, 10812211084, 10645922663, 10478748649, 10310655012,
  10141629880, 9971661048, 9800770240, 9628928287, 9456069788, 9282235271, 9107398243, 8931521567, 8754631080, 8576666597,
  8397663518, 8217547422, 8036339481, 7854010876, 7670540752, 7485913168, 7300103816, 7113087183, 6924844333, 6735351591,
  6544584414, 6352519032, 6159123084, 5964392481, 5768271835, 5570729256, 5371731120, 5171241621, 4969222487, 4765633853,
  4560432071, 4353571613, 4145003027, 3934684742, 3722544753, 3508521103, 3292546586, 3074547474, 2854442843, 2632143991,
  2407552031, 2180561012, 1951039363, 1718845521, 1483816616, 1245762040, 1004457839, 759630205, 510943777, 257970927,
  0]

private def c171_out : List Nat :=
[0, 197984102, 395371486, 592162123, 788355984, 983953041, 1178953264, 1373356626, 1567163100, 1760372658,
  1952985273, 2145000920, 2336419572, 2527241204, 2717465792, 2907093312, 3096123740, 3284557054, 3472393231, 3659632250,
  3846274089, 4032318729, 4217766150, 4402616332, 4586869258, 4770524911, 4953583273, 5136044329, 5317908064, 5499174463,
  5679843512, 5859915199, 6039389512, 6218266439, 6396545970, 6574228095, 6751312805, 6927800092, 7103689949, 7278982369,
  7453677346, 7627774876, 7801274955, 7974177579, 8146482746, 8318190454, 8489300702, 8659813490, 8829728819, 8999046690,
  9167767105, 9335890067, 9503415580, 9670343648, 9836674277, 10002407472, 10167543239, 10332081586, 10496022521, 10659366052,
  10822112189, 10984260941, 11145812318, 11306766332, 11467122994, 11626882317, 11786044314, 11944608997, 12102576381, 12259946480,
  12416719309, 12572894884, 12728473220, 12883454334, 13037838242, 13191624961, 13344814508, 13497406901, 13649402157, 13800800295,
  13951601333, 14101805289, 14251412181, 14400422029, 14548834850, 14696650663, 14843869487, 14990491340, 15136516241, 15281944208,
  15426775258, 15571009410, 15714646681, 15857687088, 16000130647, 16141977376, 16283227289, 16423880403, 16563936731, 16703396288,
  16842259087, 16980525141, 17118194462, 17255267060, 17391742945, 17527622126, 17662904611, 17797590407, 17931679520, 18065171953,
  18198067710, 18330366791, 18462069197, 18593174927, 18723683976, 18853596340, 18982912013, 19111630985, 19239753246, 19367278782,
  19494207579, 19620539619, 19746274883, 19871413348, 19995954989, 20119899779, 20243247687, 20365998680, 20488152721, 20609709770,
  20730669784, 20851032716, 20970798516, 21089967129, 21208538497, 21326512557, 21443889242, 21560668480, 21676850196, 21792434307,
  21907420727, 22021809363, 22135600118, 22248792887, 22361387559, 22473384017, 22584782135, 22695581782, 22805782816, 22915385089,
  23024388441, 23132792723, 23240597793, 23347803520, 23454409783, 23560416472, 23665823486, 23770630731, 23874838121, 23978445579,
  24081453035, 24183860425, 24285667695, 24386874795, 24487481684, 24587488328, 24686894699, 24785700775, 24883906541, 24981511988,
  25078517113, 25174921920, 25270726417, 25365930618, 25460534544, 25554538219, 25647941674, 25740744946, 25832948077, 25924551113,
  26015554105, 26105957108, 26195760182, 26284963391, 26373566804, 26461570492, 26548974531, 26635779000, 26721983982, 26807589564,
  26892595836, 26977002890, 27060810823, 27144019734, 27226629725, 27308640901, 27390053368, 27470867236, 27551082620, 27630699633,
  27709718391, 27788139012, 27865961616, 27943186324, 28019813259, 28095842546, 28171274310, 28246108678, 28320345778, 28393985738,
  28467028687, 28539474756, 28611324075, 28682576774, 28753232985, 28823292838, 28892756465, 28961623996, 29029895562, 29097571292,
  29164651316, 29231135762, 29297024758, 29362318431, 29427016906, 29491120308, 29554628760, 29617542383, 29679861297, 29741585619,
  29802715466, 29863250951, 29923192189, 29982539297, 30041292389, 30099451577, 30157016970, 30213988672, 30270366784, 30326151403,
  30381342623, 30435940536, 30489945230, 30543356789, 30596175290, 30648400807, 30700033409, 30751073159, 30801520115, 30851374329,
  30900635849, 30949304715, 30997380962, 31044864619, 31091755709, 31138054247, 31183760243, 31228873700, 31273394616, 31317322979,
  31360658772, 31403401968, 31445552532, 31487110421, 31528075584, 31568447960, 31608227480, 31647414063, 31686007621, 31724008056,
  31761415258, 31798229107, 31834449474, 31870076218, 31905109186, 31939548214, 31973393124, 32006643727, 32039299821, 32071361191,
  32102827607, 32133698826, 32163974590, 32193654626, 32222738646, 32251226346, 32279117406, 32306411488, 32333108236, 32359207277,
  32384708219, 32409610650, 32433914138, 32457618231, 32480722456, 32503226316, 32525129291, 32546430838, 32567130386, 32587227340,
  32606721076, 32625610941, 32643896253, 32661576299, 32678650331, 32695117567, 32710977188, 32726228336, 32740870112, 32754901573,
  32768321731, 32781129546, 32793323926, 32804903721, 32815867718, 32826214637, 32835943121, 32845051731, 32853538934, 32861403088,
  32868642423, 32875258334, 32881252200, 32886625380, 32891379575, 32895516637, 32899037854, 32901944496, 32904237790, 32905918969,
  32906989250, 32907449830, 32907301889, 32906546563, 32905184995, 32903218311, 32900647618, 32897474005, 32893698516, 32889322151,
  32884345945, 32878770968, 32872598164, 32865828431, 32858462758, 32850502089, 32841947377, 32832799696, 32823059904, 32812728814,
  32801807246, 32790296062, 32778196044, 32765507958, 32752232551, 32738370549, 32723922661, 32708889605, 32693272082, 32677070742,
  32660286217, 32642919149, 32624970161, 32606439919, 32587329007, 32567637894, 32547367093, 32526517097, 32505088927, 32483082578,
  32460498514, 32437337180, 32413599000, 32389284377, 32364393694, 32338927313, 32312885575, 32286268764, 32259077179, 32231311098,
  32202970775, 32174056445, 32144568319, 32114506550, 32083871306, 32052662732, 32020880950, 31988526059, 31955598098, 31922097120,
  31888023154, 31853376206, 31818156257, 31782363264, 31745997161, 31709057854, 31671545186, 31633459015, 31594799172, 31555565462,
  31515757665, 31475375534, 31434419307, 31392889621, 31350786050, 31308108225, 31264855661, 31221027845, 31176624322, 31131644518,
  31086087827, 31039954169, 30993242872, 30945953232, 30898084513, 30849635944, 30800606721, 30750996005, 30700803024, 30650026867,
  30598666588, 30546721202, 30494189794, 30441071302, 30387364625, 30333068732, 30278182439, 30222704858, 30166634831, 30109971042,
  30052712130, 29994856688, 29936403260, 29877350465, 29817696749, 29757440506, 29696580079, 29635113756, 29573039901, 29510356689,
  29447062237, 29383154600, 29318631972, 29253492388, 29187733510, 29121353253, 29054349388, 28986719481, 28918461266, 28849572135,
  28780049705, 28709891170, 28639093865, 28567654973, 28495571569, 28422840654, 28349459103, 28275423662, 28200730983, 28125377600,
  28049359925, 27972674250, 27895316701, 27817283402, 27738570175, 27659172682, 27579086411, 27498306670, 27416828569, 27334647013,
  27251756682, 27168152022, 27083827220, 26998776256, 26912992723, 26826469890, 26739200672, 26651177593, 26562392749, 26472837763,
  26382503729, 26291381174, 26199459909, 26106728979, 26013176539, 25918789699, 25823554335, 25727454804, 25630473594, 25532590794,
  25433782448, 25334588033, 25235005817, 25135034060, 25034732601, 24934128685, 24833127892, 24731728419, 24629924177, 24527717592,
  24425106803, 24322089931, 24218665075, 24114825928, 24010574941, 23905910154, 23800829584, 23695331230, 23589408547, 23483054904,
  23376277345, 23269082996, 23161451245, 23053375234, 22944871511, 22835933183, 22726562790, 22616782022, 22506555103, 22395874889,
  22284743871, 22173169478, 22061139504, 21948651519, 21835703054, 21722291632, 21608414734, 21494074913, 21379269621, 21263991104,
  21148236706, 21032009015, 20915305342, 20798133608, 20680480430, 20562326821, 20443680721, 20324539246, 20204993088, 20084867944,
  19964244097, 19843118533, 19721488195, 19599349986, 19476700764, 19353537344, 19229856496, 19105649043, 18980917568, 18855658700,
  18729869018, 18603545052, 18476683278, 18349273931, 18221319579, 18092816537, 17963761076, 17834149384, 17703971134, 17573228882,
  17441918659, 17310036406, 17177578010, 17044539291, 16910916002, 16776703821, 16641891430, 16506481297, 16370468879, 16233849552,
  16096618611, 15958771270, 15820390429, 15681544461, 15542052021, 15401922716, 15261136262, 15119687152, 14977585167, 14834809213,
  14691353490, 14547307108, 14402568868, 14257132582, 14110991966, 13964140577, 13816571850, 13668279101, 13519272619, 13369528234,
  13219038816, 13067797040, 12915813452, 12763062362, 12609535971, 12455244978, 12300162435, 12144337524, 11987723376, 11830291724,
  11672033552, 11512939570, 11353000270, 11192226749, 11030588082, 10868073975, 10704673873, 10540376882, 10375194298, 10209092091,
  10042058389, 9874080987, 9705181609, 9535331086, 9364464017, 9192620930, 9019775331, 8845890085, 8670991027, 8495017974,
  8318006325, 8139881658, 7960665147, 7780327971, 7598849277, 7416213123, 7232395201, 7047369998, 6861118578, 6673617266,
  6484841519, 6294767567, 6103363049, 5910623876, 5716494660, 5520943511, 5323936805, 5125438736, 4925411032, 4723813828,
  4520603476, 4315734448, 4109157292, 3900830436, 3690681877, 3478649657, 3264666569, 3048658887, 2830545685, 2610238262,
  2387637732, 2162638143, 1935107923, 1704905511, 1471868036, 1235804890, 996492119, 753655915, 506960917, 255979497,
  0]

private def c172_m0 : List Nat :=
[0, 196307935, 392023899, 587147878, 781679859, 975619830, 1168967779, 1361723693, 1553887561, 1745459372,
  1936439116, 2126826782, 2316622360, 2505825842, 2694437218, 2882456481, 3069883623, 3256718636, 3442961515, 3628612253,
  3813670845, 3998137287, 4182011574, 4365293703, 4547983671, 4730081476, 4911587117, 5092500592, 5272821902, 5452551047,
  5631688028, 5810232848, 5988185509, 6165546014, 6342314367, 6518490572, 6694074635, 6869066563, 7043466361, 7217274038,
  7390489601, 7563113059, 7735144421, 7906583698, 8077430901, 8247686041, 8417349130, 8586420180, 8754899205, 8922786220,
  9090081238, 9256784275, 9422895347, 9588414470, 9753341661, 9917676938, 10081420319, 10244571822, 10407131467, 10569099272,
  10730475259, 10891259447, 11051451858, 11211052514, 11370061436, 11528478647, 11686304169, 11843538026, 12000180241, 12156230838,
  12311689842, 12466557276, 12620833166, 12774517536, 12927610411, 13080111816, 13232021776, 13383340317, 13534067464, 13684203243,
  13833747679, 13982700797, 14131062622, 14278833180, 14426012495, 14572600592, 14718597495, 14864003228, 15008817815, 15153041279,
  15296673643, 15439714930, 15582165162, 15724024359, 15865292543, 16005969733, 16146055949, 16285551209, 16424455530, 16562768930,
  16700491424, 16837623026, 16974163751, 17110113610, 17245472615, 17380240776, 17514418101, 17648004598, 17781000272, 17913405127,
  18045219166, 18176442389, 18307074795, 18437116381, 18566567142, 18695427071, 18823696158, 18951374392, 19078461759, 19204958243,
  19330863825, 19456178483, 19580902193, 19705034927, 19828576655, 19951527343, 20073886955, 20195655450, 20316832784, 20437418910,
  20557413776, 20676817327, 20795629502, 20913850238, 21031479466, 21148517112, 21264963097, 21380817337, 21496079742, 21610750217,
  21724828660, 21838314963, 21951209012, 22063510684, 22175219850, 22286336371, 22396860101, 22506790884, 22616128573, 22724873030,
  22833024125, 22940581736, 23047545752, 23153916073, 23259692607, 23364875269, 23469463982, 23573458677, 23676859290, 23779665767,
  23881878058, 23983496122, 24084519924, 24184949435, 24284784632, 24384025499, 24482672026, 24580724209, 24678182048, 24775045551,
  24871314731, 24966989604, 25062070194, 25156556528, 25250448640, 25343746568, 25436450356, 25528560052, 25620075707, 25710997378,
  25801325126, 25891059015, 25980199113, 26068745492, 26156698228, 26244057399, 26330823088, 26416995380, 26502574363, 26587560129,
  26671952772, 26755752389, 26838959081, 26921572949, 27003594098, 27085022634, 27165858669, 27246102313, 27325753679, 27404812881,
  27483280035, 27561155258, 27638438670, 27715130390, 27791230539, 27866739239, 27941656613, 28015982785, 28089717878, 28162862018,
  28235415329, 28307377936, 28378749964, 28449531539, 28519722785, 28589323827, 28658334789, 28726755794, 28794586965, 28861828423,
  28928480290, 28994542685, 29060015728, 29124899535, 29189194222, 29252899903, 29316016689, 29378544691, 29440484018, 29501834775,
  29562597069, 29622771009, 29682356702, 29741354251, 29799763756, 29857585313, 29914819015, 29971464951, 30027523206, 30082993863,
  30137877002, 30192172697, 30245881018, 30299002030, 30351535792, 30403482359, 30454841780, 30505614098, 30555799352, 30605397573,
  30654408788, 30702833016, 30750670271, 30797920560, 30844583883, 30890660235, 30936149603, 30981051968, 31025367303, 31069095572,
  31112236731, 31154790729, 31196757505, 31238136989, 31278929103, 31319133758, 31358750857, 31397780292, 31436221946, 31474075689,
  31511341384, 31548018881, 31584108018, 31619608623, 31654520510, 31688843481, 31722577327, 31755721823, 31788276732, 31820241802,
  31851616768, 31882401350, 31912595251, 31942198160, 31971209748, 31999629671, 32027457566, 32054693052, 32081335731, 32107385184,
  32132840972, 32157702637, 32181969699, 32205641656, 32228717982, 32251198127, 32273081516, 32294367548, 32315055594, 32335144997,
  32354635070, 32373525095, 32391814321, 32409501963, 32426587198, 32443069166, 32458946965, 32474219650, 32488886231, 32502945668,
  32516396867, 32529238679, 32541469892, 32553089226, 32564095327, 32574486759, 32584261993, 32593419392, 32601957192, 32609876760,
  32617179446, 32623866582, 32629939482, 32635399800, 32640249340, 32644489345, 32648121040, 32651145610, 32653564244, 32655378116,
  32656588381, 32657196176, 32657202595, 32656608740, 32655415695, 32653624527, 32651236284, 32648251970, 32644672545, 32640499005,
  32635732381, 32630373577, 32624423454, 32617882963, 32610753009, 32603034508, 32594728496, 32585835794, 32576357178, 32566293433,
  32555645384, 32544413779, 32532599348, 32520202802, 32507224834, 32493666118, 32479527339, 32464809164, 32449512209, 32433637073,
  32417184366, 32400154678, 32382548643, 32364366812, 32345609624, 32326277560, 32306371082, 32285891178, 32264837815, 32243211427,
  32221012430, 32198241217, 32174898163, 32150983621, 32126497925, 32101441386, 32075814262, 32049616824, 32022849321, 31995511982,
  31967605013, 31939128599, 31910082867, 31880467959, 31850283994, 31819531068, 31788209256, 31756318571, 31723859041, 31690830672,
  31657233445, 31623067317, 31588332222, 31553028070, 31517154745, 31480712067, 31443699870, 31406117964, 31367966133, 31329244135,
  31289951700, 31250089044, 31209656777, 31168654453, 31127081683, 31084937963, 31042222760, 30998935600, 30955075891, 30910643009,
  30865636853, 30820056733, 30773901927, 30727171682, 30679865211, 30631981694, 30583520276, 30534480168, 30484860444, 30434660142,
  30383878263, 30332513876, 30280565905, 30228033236, 30174914822, 30121209467, 30066916268, 30012034053, 29956561494, 29900497218,
  29843839806, 29786587792, 29728739782, 29670294212, 29611249466, 29551603877, 29491355723, 29430503359, 29369044951, 29306978607,
  29244302375, 29181014440, 29117112829, 29052595200, 28987459459, 28921703372, 28855324501, 28788320572, 28720688976, 28652427323,
  28583532805, 28514002754, 28443834350, 28373024667, 28301570703, 28229469334, 28156717305, 28083311270, 28009247764, 27934523200,
  27859133874, 27783075915, 27706345450, 27628938308, 27550850156, 27472076491, 27392612628, 27312453686, 27231594581, 27150030006,
  27067754418, 26984762020, 26901046808, 26816602392, 26731422060, 26645498749, 26558825007, 26471392956, 26383194247, 26294220006,
  26204460794, 26113906461, 26022546095, 25930367898, 25837359035, 25743505441, 25648791543, 25553199908, 25456710718, 25359300132,
  25261505182, 25163324162, 25064755341, 24965796979, 24866508915, 24766918395, 24666930998, 24566544921, 24465754075, 24364560885,
  24262963492, 24160960016, 24058548556, 23955722805, 23852485214, 23748833822, 23644766648, 23540281690, 23435372402, 23330032155,
  23224267991, 23118087037, 23011468682, 22904406067, 22796915739, 22688990807, 22580633810, 22471866437, 22362652913, 22252986094,
  22142868472, 22032307474, 21921290895, 21809816305, 21697881236, 21585483210, 21472619707, 21359293282, 21245501385, 21131236263,
  21016495260, 20901280964, 20785590687, 20669432348, 20552792566, 20435652353, 20318019649, 20199891569, 20081358807, 19962247059,
  19842636608, 19722524439, 19601907497, 19480782683, 19359146856, 19236996831, 19114329379, 18991135322, 18867417243, 18743171771,
  18618395485, 18493084915, 18367236537, 18240840586, 18113899630, 17986409984, 17858367919, 17729769622, 17600604768, 17470875912,
  17340579085, 17209710228, 17078265228, 16946239905, 16813630011, 16680431226, 16546632231, 16412235494, 16277236472, 16141630541,
  16005412996, 15868579050, 15731211604, 15593379031, 15454899987, 15315784078, 15176011019, 15035575305, 14894486716, 14752724158,
  14610281830, 14467248844, 14323523999, 14179101108, 14033973888, 13888135894, 13741580563, 13594301210, 13446308124, 13297577135,
  13148101113, 12997872733, 12846902540, 12695164846, 12542651851, 12389374254, 12235305107, 12080493592, 11924892840, 11768474584,
  11611229808, 11453149222, 11294223317, 11134463191, 10973837920, 10812337209, 10649950503, 10486666908, 10322497720, 10157408909,
  9991388603, 9824424596, 9656538613, 9487701486, 9317847812, 9147018121, 8975185918, 8802314067, 8628428405, 8453468748,
  8277470495, 8100359224, 7922156109, 7742832329, 7562367031, 7380744273, 7197939747, 7013927939, 6828689915, 6642201999,
  6454439648, 6265379091, 6074987969, 5883262191, 5690146371, 5495608618, 5299615308, 5102130635, 4903116327, 4702532519,
  4500335563, 4296479930, 4090916170, 3883602710, 3674467546, 3463448722, 3250479030, 3035484744, 2818384938, 2599090911,
  2377503777, 2153517584, 1927000760, 1697811743, 1465787664, 1230737913, 992438538, 750615729, 504934126, 254966101,
  0]

private def c172_out : List Nat :=
[0, 196303257, 392014555, 587133881, 781661222, 975596566, 1168939900, 1361691213, 1553850493, 1745417729,
  1936392911, 2126776028, 2316567071, 2505766031, 2694372899, 2882387668, 3069810329, 3256640876, 3442879302, 3628525601,
  3813579768, 3998041799, 4181911689, 4365189436, 4547875036, 4729968487, 4911469788, 5092378939, 5272695939, 5452420788,
  5631553488, 5810094041, 5988042450, 6165398718, 6342162849, 6518334848, 6693914720, 6868902471, 7043298108, 7217101638,
  7390313070, 7562932412, 7734959674, 7906394866, 8077237999, 8247489085, 8417148136, 8586215164, 8754690183, 8922573207,
  9089864250, 9256563328, 9422670457, 9588185653, 9753108934, 9917440316, 10081179818, 10244327459, 10406883257, 10568847233,
  10730219406, 10890999797, 11051188428, 11210785319, 11369790493, 11528203973, 11686025781, 11843255940, 11999894474, 12155941407,
  12311396763, 12466260567, 12620532843, 12774213616, 12927302911, 13079800753, 13231707168, 13383022181, 13533745817, 13683878102,
  13833419061, 13982368719, 14130727102, 14278494234, 14425670141, 14572254847, 14718248377, 14863650754, 15008462003, 15152682147,
  15296311209, 15439349211, 15581796175, 15723652122, 15864917073, 16005591048, 16145674067, 16285166148, 16424067308, 16562377564,
  16700096932, 16837225427, 16973763062, 17109709849, 17245065800, 17379830925, 17514005233, 17647588730, 17780581422, 17912983314,
  18044794407, 18176014703, 18306644200, 18436682895, 18566130783, 18694987857, 18823254108, 18950929524, 19078014092, 19204507795,
  19330410614, 19455722527, 19580443510, 19704573536, 19828112574, 19951060591, 20073417550, 20195183411, 20316358130, 20436941659,
  20556933946, 20676334937, 20795144571, 20913362784, 21030989507, 21148024667, 21264468184, 21380319975, 21495579950, 21610248013,
  21724324063, 21837807992, 21950699685, 22062999020, 22174705867, 22285820089, 22396341538, 22506270059, 22615605505, 22724347737,
  22832496626, 22940052050, 23047013897, 23153382068, 23259156471, 23364337021, 23468923641, 23572916261, 23676314818, 23779119257,
  23881329530, 23982945594, 24083967415, 24184394963, 24284228216, 24383467158, 24482111779, 24580162074, 24677618045, 24774479698,
  24870747046, 24966420106, 25061498902, 25155983461, 25249873816, 25343170006, 25435872075, 25527980070, 25619494043, 25710414051,
  25800740154, 25890472417, 25979610908, 26068155698, 26156106863, 26243464482, 26330228637, 26416399414, 26501976900, 26586961188,
  26671352371, 26755150547, 26838355816, 26920968280, 27002988043, 27084415212, 27165249898, 27245492211, 27325142265, 27404200173,
  27482666051, 27560540017, 27637822189, 27714512687, 27790611633, 27866119148, 27941035355, 28015360378, 28089094341, 28162237368,
  28234789584, 28306751115, 28378122085, 28448902619, 28519092843, 28588692880, 28657702855, 28726122891, 28793953111, 28861193636,
  28927844588, 28993906086, 29059378249, 29124261194, 29188555036, 29252259890, 29315375867, 29377903078, 29439841631, 29501191631,
  29561953186, 29622126405, 29681711394, 29740708256, 29799117091, 29856937996, 29914171063, 29970816382, 30026874037, 30082344111,
  30137226684, 30191521831, 30245229621, 30298350119, 30350883384, 30402829471, 30454188429, 30504960301, 30555145126, 30604742935,
  30653753754, 30702177604, 30750014497, 30797264441, 30843927435, 30890003475, 30935492548, 30980394635, 31024709708, 31068437732,
  31111578663, 31154132449, 31196099029, 31237478334, 31278270285, 31318474793, 31358091761, 31397121082, 31435562637, 31473416298,
  31510681927, 31547359374, 31583448478, 31618949065, 31653860950, 31688183936, 31721917812, 31755062354, 31787617325, 31819582473,
  31850957533, 31881742224, 31911936250, 31941539299, 31970551043, 31998971138, 32026799220, 32054034909, 32080677806, 32106727492,
  32132183529, 32157045459, 32181312801, 32204985053, 32228061689, 32250542160, 32272425890, 32293712278, 32314400695, 32334490484,
  32353980958, 32372871399, 32391161056, 32408849143, 32425934838, 32442417281, 32458295570, 32473568760, 32488235860, 32502295831,
  32515747579, 32528589954, 32540821744, 32552441670, 32563448378, 32573840431, 32583616300, 32592774349, 32601312813, 32609233059,
  32616536437, 32623224279, 32629297899, 32634758951, 32639609238, 32643850004, 32647482474, 32650507832, 32652927268, 32654741955,
  32655953048, 32656561685, 32656568959, 32655975972, 32654783808, 32652993534, 32650606198, 32647622804, 32644044312, 32639871717,
  32635106050, 32629748216, 32623799076, 32617259580, 32610130634, 32602413152, 32594108171, 32585216513, 32575738952, 32565676275,
  32555029305, 32543798791, 32531985463, 32519590031, 32506613189, 32493055611, 32478917981, 32464200966, 32448905183, 32433031230,
  32416579717, 32399551234, 32381946415, 32363765811, 32345009861, 32325679046, 32305773828, 32285295194, 32264243112, 32242618016,
  32220420321, 32197650421, 32174308690, 32150395482, 32125911129, 32100855944, 32075230185, 32049034121, 32022268003, 31994932058,
  31967026493, 31938551493, 31909507185, 31879893711, 31849711189, 31818959716, 31787639367, 31755750154, 31723292106, 31690265228,
  31656669501, 31622504883, 31587771308, 31552468684, 31516596896, 31480155764, 31443145123, 31405564782, 31367414525, 31328694109,
  31289403266, 31249542210, 31209111552, 31168110845, 31126539701, 31084397616, 31041684056, 30998398548, 30954540499, 30910109286,
  30865104807, 30819526372, 30773373260, 30726644717, 30679339956, 30631458157, 30582998465, 30533960091, 30484342109, 30434143557,
  30383363436, 30332000814, 30280054616, 30227523728, 30174407103, 30120703545, 30066412150, 30011531747, 29956061008, 29899998559,
  29843342981, 29786092809, 29728246648, 29669802934, 29610760052, 29551116334, 29490870058, 29430019579, 29368563063, 29306498618,
  29243824292, 29180538271, 29116638580, 29052122878, 28986989071, 28921234925, 28854858001, 28787856027, 28720226392, 28651966707,
  28583074163, 28513546093, 28443379676, 28372571986, 28301120023, 28229020661, 28156270645, 28082866629, 28008805149, 27934082617,
  27858695329, 27782639414, 27705911000, 27628505915, 27550419826, 27471648230, 27392186442, 27312029581, 27231172563, 27149610080,
  27067336591, 26984346298, 26900633196, 26816190896, 26731012686, 26645091502, 26558419893, 26470989980, 26382793416, 26293821325,
  26204064268, 26113512096, 26022153896, 25929977871, 25836971185, 25743119774, 25648408064, 25552818622, 25456331631, 25358923249,
  25261130503, 25162951687, 25064385070, 24965428912, 24866143052, 24766554736, 24666569543, 24566185670, 24465397028, 24364206042,
  24262610853, 24160609581, 24058200325, 23955376778, 23852141391, 23748492203, 23644427233, 23539944479, 23435037395, 23329699352,
  23223937392, 23117758642, 23011142491, 22904082080, 22796593956, 22688671228, 22580316435, 22471551266, 22362339946, 22252675331,
  22142559913, 22032001119, 21920986744, 21809514358, 21697581493, 21585185671, 21472324372, 21359000151, 21245210458, 21130947540,
  21016208741, 20900996649, 20785308576, 20669152441, 20552514863, 20435376854, 20317746354, 20199620478, 20081089920, 19961980376,
  19842372129, 19722262164, 19601647426, 19480524816, 19358891193, 19236743372, 19114078124, 18990886271, 18867170396, 18742927128,
  18618153046, 18492844680, 18366998506, 18240604759, 18113666007, 17986178565, 17858138704, 17729542611, 17600379961, 17470653309,
  17340358686, 17209492033, 17078049237, 16946026118, 16813418428, 16680221847, 16546425056, 16412030523, 16277033705, 16141429978,
  16005214637, 15868382895, 15731017653, 15593187284, 15454710444, 15315596739, 15175825884, 15035392374, 14894305989, 14752545635,
  14610105511, 14467074729, 14323352088, 14178931401, 14033806385, 13887970595, 13741417468, 13594140319, 13446149437, 13297420652,
  13147946834, 12997720658, 12846752669, 12695017179, 12542506388, 12389230995, 12235164052, 12080354741, 11924756193, 11768340141,
  11611097569, 11453019187, 11294095486, 11134337564, 10973714497, 10812215990, 10649831488, 10486550097, 10322383113, 10157296506,
  9991278404, 9824316601, 9656432822, 9487597899, 9317746429, 9146918942, 8975088943, 8802219296, 8628335838, 8453378385,
  8277382336, 8100273269, 7922072358, 7742750782, 7562287688, 7380667134, 7197864812, 7013855208, 6828619388, 6642133676,
  6454373529, 6265315176, 6074926258, 5883202684, 5690089068, 5495553519, 5299562413, 5102079944, 4903067840, 4702486235,
  4500291483, 4296438054, 4090876498, 3883565242, 3674432282, 3463415662, 3250448174, 3035456092, 2818358490, 2599066667,
  2377481737, 2153497748, 1926983128, 1697796315, 1465774440, 1230726893, 992429722, 750609117, 504929718, 254963897,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 660 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 530 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106334958 107159260 1000000 tailC_130_1024 530 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 382315165128 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    382315165128 * 824302 ^ 120 ≤ 33 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 33 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 660, (runPrimalTours 660 130 1024 120 (gsInitList180 660)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 660) (b := 130) (epsP := 1024) (s_sub_b := 530) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106334958) (bp := 107159260) (p := 824302) (q := 1000000)
    (D := 1000000000) (A := 382315165128) (B := 33) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 660 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 491) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 660 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 490) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 660 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 489) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 660 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 488) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 660 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 488) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 660 172 44000 15 c171_out = c172_out := by
  have ha0 : runPrimalTours 660 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 660 172 44000 15 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 660 172 44000 t c171_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 660 172 44000 14 1 c171_out).trans
        ((congrArg (runPrimalTours 660 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 660 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 660 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 196295903 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 660 W14_D_FIN W14_EPS_172 (runCone 660 w14OuterCone c172_out) = 196295903 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 196295903 D24 (3472613 * 3472613) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 660 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 660 660 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 660 660 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 660, (gsSchedUQ24_180 660 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 660 w14OuterStages = (runPrimalTours 660 172 W14_EPS_172 15 (runPrimalTours 660 171 W14_EPS_172 5 (runPrimalTours 660 170 W14_EPS_172 5 (runPrimalTours 660 169 W14_EPS_172 3 (runPrimalTours 660 130 W14_EPS_PRE 120 (gsInitList180 660)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 660 w14OuterStages = (runPrimalTours 660 172 44000 15 (runPrimalTours 660 171 44000 5 (runPrimalTours 660 170 44000 5 (runPrimalTours 660 169 44000 3 (runPrimalTours 660 130 1024 120 (gsInitList180 660)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 660, (runPrimalTours 660 169 44000 3 (runPrimalTours 660 130 1024 120 (gsInitList180 660))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 660, (runPrimalTours 660 170 44000 5 (runPrimalTours 660 169 44000 3 (runPrimalTours 660 130 1024 120 (gsInitList180 660)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 660, (runPrimalTours 660 171 44000 5 (runPrimalTours 660 170 44000 5 (runPrimalTours 660 169 44000 3 (runPrimalTours 660 130 1024 120 (gsInitList180 660))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 660 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 660) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 660) (le_refl 660)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 660) (le_refl 660)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 196295903 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 660 W14_D_FIN W14_EPS_172
            (runCone 660 w14OuterCone (gsSchedUQ24_180 660 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 660 W14_D_FIN W14_EPS_172 (runCone 660 w14OuterCone c172_out) := hmono_n
      _ = 196295903 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((196295903 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3472613 * 3472613 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
