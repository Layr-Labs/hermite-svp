import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 658` Hermite Multiplier (`gamma = 3412243 / 10000 = 341.224300`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x6 -> 170x4 -> 171x2 -> 172x16` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `195707474` (`gamma_exact = 341.223345 <= 341.224300`).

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
def W14_GAMMA_NUM : Nat := 3412243
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 6 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 16 W14_EPS_172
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
[0, 1659508416, 3313965056, 4963369920, 6607723008, 8247024320, 9881273856, 11510471616, 13134617600, 14753711808,
  16367754240, 17976744896, 19580683776, 21179570880, 22773406208, 24362189760, 25945921536, 27524601536, 29098229760, 30666806208,
  32230330880, 33788803776, 35342224896, 36890594240, 38433911808, 39972177600, 41505391616, 43033553856, 44556664320, 46074723008,
  47587729920, 49095685056, 50598588416, 52096440000, 53589239808, 55076987840, 56559684096, 58037328576, 59509921280, 60977462208,
  62439951360, 63897388736, 65349774336, 66797108160, 68239390208, 69676620480, 71108798976, 72535925696, 73958000640, 75375023808,
  76786995200, 78193914816, 79595782656, 80992598720, 82384363008, 83771075520, 85152736256, 86529345216, 87900902400, 89267407808,
  90628861440, 91985263296, 93336613376, 94682911680, 96024158208, 97360352960, 98691495936, 100017587136, 101338626560, 102654614208,
  103965550080, 105271434176, 106572266496, 107868047040, 109158775808, 110444452800, 111725078016, 113000651456, 114271173120, 115536643008,
  116797061120, 118052427456, 119302742016, 120548004800, 121788215808, 123023375040, 124253482496, 125478538176, 126698542080, 127913494208,
  129123394560, 130328243136, 131528039936, 132722784960, 133912478208, 135097119680, 136276709376, 137451247296, 138620733440, 139785167808,
  140944550400, 142098881216, 143248160256, 144392387520, 145531563008, 146665686720, 147794758656, 148918778816, 150037747200, 151151663808,
  152260528640, 153364341696, 154463102976, 155556812480, 156645470208, 157729076160, 158807630336, 159881132736, 160949583360, 162012982208,
  163071329280, 164124624576, 165172868096, 166216059840, 167254199808, 168287288000, 169315324416, 170338309056, 171356241920, 172369123008,
  173376952320, 174379729856, 175377455616, 176370129600, 177357751808, 178340322240, 179317840896, 180290307776, 181257722880, 182220086208,
  183177397760, 184129657536, 185076865536, 186019021760, 186956126208, 187888178880, 188815179776, 189737128896, 190654026240, 191565871808,
  192472665600, 193374407616, 194271097856, 195162736320, 196049323008, 196930857920, 197807341056, 198678772416, 199545152000, 200406479808,
  201262755840, 202113980096, 202960152576, 203801273280, 204637342208, 205468359360, 206294324736, 207115238336, 207931100160, 208741910208,
  209547668480, 210348374976, 211144029696, 211934632640, 212720183808, 213500683200, 214276130816, 215046526656, 215811870720, 216572163008,
  217327403520, 218077592256, 218822729216, 219562814400, 220297847808, 221027829440, 221752759296, 222472637376, 223187463680, 223897238208,
  224601960960, 225301631936, 225996251136, 226685818560, 227370334208, 228049798080, 228724210176, 229393570496, 230057879040, 230717135808,
  231371340800, 232020494016, 232664595456, 233303645120, 233937643008, 234566589120, 235190483456, 235809326016, 236423116800, 237031855808,
  237635543040, 238234178496, 238827762176, 239416294080, 239999774208, 240578202560, 241151579136, 241719903936, 242283176960, 242841398208,
  243394567680, 243942685376, 244485751296, 245023765440, 245556727808, 246084638400, 246607497216, 247125304256, 247638059520, 248145763008,
  248648414720, 249146014656, 249638562816, 250126059200, 250608503808, 251085896640, 251558237696, 252025526976, 252487764480, 252944950208,
  253397084160, 253844166336, 254286196736, 254723175360, 255155102208, 255581977280, 256003800576, 256420572096, 256832291840, 257238959808,
  257640576000, 258037140416, 258428653056, 258815113920, 259196523008, 259572880320, 259944185856, 260310439616, 260671641600, 261027791808,
  261378890240, 261724936896, 262065931776, 262401874880, 262732766208, 263058605760, 263379393536, 263695129536, 264005813760, 264311446208,
  264612026880, 264907555776, 265198032896, 265483458240, 265763831808, 266039153600, 266309423616, 266574641856, 266834808320, 267089923008,
  267339985920, 267584997056, 267824956416, 268059864000, 268289719808, 268514523840, 268734276096, 268948976576, 269158625280, 269363222208,
  269562767360, 269757260736, 269946702336, 270131092160, 270310430208, 270484716480, 270653950976, 270818133696, 270977264640, 271131343808,
  271280371200, 271424346816, 271563270656, 271697142720, 271825963008, 271949731520, 272068448256, 272182113216, 272290726400, 272394287808,
  272492797440, 272586255296, 272674661376, 272758015680, 272836318208, 272909568960, 272977767936, 273040915136, 273099010560, 273152054208,
  273200046080, 273242986176, 273280874496, 273313711040, 273341495808, 273364228800, 273381910016, 273394539456, 273402117120, 273404643008,
  273402117120, 273394539456, 273381910016, 273364228800, 273341495808, 273313711040, 273280874496, 273242986176, 273200046080, 273152054208,
  273099010560, 273040915136, 272977767936, 272909568960, 272836318208, 272758015680, 272674661376, 272586255296, 272492797440, 272394287808,
  272290726400, 272182113216, 272068448256, 271949731520, 271825963008, 271697142720, 271563270656, 271424346816, 271280371200, 271131343808,
  270977264640, 270818133696, 270653950976, 270484716480, 270310430208, 270131092160, 269946702336, 269757260736, 269562767360, 269363222208,
  269158625280, 268948976576, 268734276096, 268514523840, 268289719808, 268059864000, 267824956416, 267584997056, 267339985920, 267089923008,
  266834808320, 266574641856, 266309423616, 266039153600, 265763831808, 265483458240, 265198032896, 264907555776, 264612026880, 264311446208,
  264005813760, 263695129536, 263379393536, 263058605760, 262732766208, 262401874880, 262065931776, 261724936896, 261378890240, 261027791808,
  260671641600, 260310439616, 259944185856, 259572880320, 259196523008, 258815113920, 258428653056, 258037140416, 257640576000, 257238959808,
  256832291840, 256420572096, 256003800576, 255581977280, 255155102208, 254723175360, 254286196736, 253844166336, 253397084160, 252944950208,
  252487764480, 252025526976, 251558237696, 251085896640, 250608503808, 250126059200, 249638562816, 249146014656, 248648414720, 248145763008,
  247638059520, 247125304256, 246607497216, 246084638400, 245556727808, 245023765440, 244485751296, 243942685376, 243394567680, 242841398208,
  242283176960, 241719903936, 241151579136, 240578202560, 239999774208, 239416294080, 238827762176, 238234178496, 237635543040, 237031855808,
  236423116800, 235809326016, 235190483456, 234566589120, 233937643008, 233303645120, 232664595456, 232020494016, 231371340800, 230717135808,
  230057879040, 229393570496, 228724210176, 228049798080, 227370334208, 226685818560, 225996251136, 225301631936, 224601960960, 223897238208,
  223187463680, 222472637376, 221752759296, 221027829440, 220297847808, 219562814400, 218822729216, 218077592256, 217327403520, 216572163008,
  215811870720, 215046526656, 214276130816, 213500683200, 212720183808, 211934632640, 211144029696, 210348374976, 209547668480, 208741910208,
  207931100160, 207115238336, 206294324736, 205468359360, 204637342208, 203801273280, 202960152576, 202113980096, 201262755840, 200406479808,
  199545152000, 198678772416, 197807341056, 196930857920, 196049323008, 195162736320, 194271097856, 193374407616, 192472665600, 191565871808,
  190654026240, 189737128896, 188815179776, 187888178880, 186956126208, 186019021760, 185076865536, 184129657536, 183177397760, 182220086208,
  181257722880, 180290307776, 179317840896, 178340322240, 177357751808, 176370129600, 175377455616, 174379729856, 173376952320, 172369123008,
  171356241920, 170338309056, 169315324416, 168287288000, 167254199808, 166216059840, 165172868096, 164124624576, 163071329280, 162012982208,
  160949583360, 159881132736, 158807630336, 157729076160, 156645470208, 155556812480, 154463102976, 153364341696, 152260528640, 151151663808,
  150037747200, 148918778816, 147794758656, 146665686720, 145531563008, 144392387520, 143248160256, 142098881216, 140944550400, 139785167808,
  138620733440, 137451247296, 136276709376, 135097119680, 133912478208, 132722784960, 131528039936, 130328243136, 129123394560, 127913494208,
  126698542080, 125478538176, 124253482496, 123023375040, 121788215808, 120548004800, 119302742016, 118052427456, 116797061120, 115536643008,
  114271173120, 113000651456, 111725078016, 110444452800, 109158775808, 107868047040, 106572266496, 105271434176, 103965550080, 102654614208,
  101338626560, 100017587136, 98691495936, 97360352960, 96024158208, 94682911680, 93336613376, 91985263296, 90628861440, 89267407808,
  87900902400, 86529345216, 85152736256, 83771075520, 82384363008, 80992598720, 79595782656, 78193914816, 76786995200, 75375023808,
  73958000640, 72535925696, 71108798976, 69676620480, 68239390208, 66797108160, 65349774336, 63897388736, 62439951360, 60977462208,
  59509921280, 58037328576, 56559684096, 55076987840, 53589239808, 52096440000, 50598588416, 49095685056, 47587729920, 46074723008,
  44556664320, 43033553856, 41505391616, 39972177600, 38433911808, 36890594240, 35342224896, 33788803776, 32230330880, 30666806208,
  29098229760, 27524601536, 25945921536, 24362189760, 22773406208, 21179570880, 19580683776, 17976744896, 16367754240, 14753711808,
  13134617600, 11510471616, 9881273856, 8247024320, 6607723008, 4963369920, 3313965056, 1659508416, 0]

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
[0, 237224282, 473729078, 709514389, 944580216, 1178926561, 1412553426, 1645460812, 1877648720, 2109117152,
  2339866109, 2569895592, 2799205602, 3027796141, 3255667209, 3482818807, 3709250936, 3934963596, 4159956787, 4384230510,
  4607784765, 4830619552, 5052734870, 5274130719, 5494807098, 5714764007, 5934001445, 6152519410, 6370317901, 6587396917,
  6803756456, 7019396517, 7234317098, 7448518196, 7661999810, 7874761937, 8086804574, 8298127720, 8508731371, 8718615525,
  8927780179, 9136225329, 9343950973, 9550957108, 9757243731, 9962810838, 10167658427, 10371786494, 10575195035, 10777884048,
  10979853529, 11181103475, 11381633882, 11581444747, 11780536068, 11978907841, 12176560063, 12373492731, 12569705842, 12765199393,
  12959973382, 13154027806, 13347362663, 13539977950, 13731873665, 13923049807, 14113506373, 14303243362, 14492260773, 14680558604,
  14868136854, 15054995523, 15241134610, 15426554114, 15611254036, 15795234376, 15978495134, 16161036310, 16342857906, 16523959923,
  16704342362, 16884005225, 17062948514, 17241172231, 17418676379, 17595460961, 17771525979, 17946871437, 18121497339, 18295403689,
  18468590491, 18641057749, 18812805468, 18983833654, 19154142311, 19323731445, 19492601062, 19660751168, 19828181769, 19994892872,
  20160884483, 20326156610, 20490709259, 20654542438, 20817656154, 20980050415, 21141725228, 21302680601, 21462916542, 21622433060,
  21781230162, 21939307856, 22096666150, 22253305053, 22409224572, 22564424716, 22718905492, 22872666908, 23025708972, 23178031691,
  23329635072, 23480519122, 23630683848, 23780129256, 23928855351, 24076862139, 24224149625, 24370717814, 24516566709, 24661696313,
  24806106629, 24949797658, 25092769401, 25235021858, 25376555028, 25517368909, 25657463498, 25796838791, 25935494781, 26073431462,
  26210648825, 26347146859, 26482925553, 26617984893, 26752324863, 26885945448, 27018846630, 27151028390, 27282490709, 27413233566,
  27543256941, 27672560812, 27801145157, 27929009954, 28056155181, 28182580815, 28308286834, 28433273215, 28557539937, 28681086977,
  28803914314, 28926021926, 29047409793, 29168077895, 29288026213, 29407254728, 29525763423, 29643552280, 29760621283, 29876970418,
  29992599670, 30107509026, 30221698475, 30335168006, 30447917609, 30559947276, 30671257000, 30781846775, 30891716597, 31000866463,
  31109296371, 31217006320, 31323996312, 31430266350, 31535816437, 31640646579, 31744756783, 31848147058, 31950817414, 32052767863,
  32153998418, 32254509093, 32354299905, 32453370871, 32551722011, 32649353345, 32746264895, 32842456684, 32937928736, 33032681078,
  33126713736, 33220026739, 33312620116, 33404493898, 33495648116, 33586082803, 33675797993, 33764793720, 33853070019, 33940626927,
  34027464480, 34113582716, 34198981672, 34283661388, 34367621902, 34450863254, 34533385484, 34615188631, 34696272735, 34776637836,
  34856283974, 34935211189, 35013419520, 35090909006, 35167679685, 35243731595, 35319064773, 35393679255, 35467575077, 35540752273,
  35613210875, 35684950915, 35755972424, 35826275429, 35895859957, 35964726032, 36032873677, 36100302912, 36167013755, 36233006221,
  36298280322, 36362836067, 36426673462, 36489792510, 36552193210, 36613875557, 36674839542, 36735085151, 36794612367, 36853421167,
  36911511524, 36968883404, 37025536768, 37081471572, 37136687765, 37191185288, 37244964077, 37298024060, 37350365157, 37401987280,
  37452890331, 37503074205, 37552538785, 37601283945, 37649309548, 37696615444, 37743201473, 37789067460, 37834213216, 37878638538,
  37922343204, 37965326977, 38007589636, 38049130980, 38089950823, 38130048998, 38169425351, 38208079747, 38246012069, 38283222212,
  38319710085, 38355475612, 38390518730, 38424839392, 38458437562, 38491313217, 38523466348, 38554896957, 38585605058, 38615590675,
  38644853845, 38673394614, 38701213039, 38728309187, 38754683133, 38780334962, 38805264768, 38829472653, 38852958727, 38875723108,
  38897765920, 38919087295, 38939687371, 38959566293, 38978724211, 38997161282, 39014877666, 39031873529, 39048149041, 39063704376,
  39078539713, 39092655232, 39106051124, 39118727590, 39130684834, 39141923061, 39152442476, 39162243285, 39171325694, 39179689909,
  39187336136, 39194264584, 39200475461, 39205968972, 39210745322, 39214804711, 39218147337, 39220773394, 39222683074, 39223876565,
  39224354049, 39224115704, 39223161704, 39221492217, 39219107404, 39216007423, 39212192423, 39207662550, 39202417943, 39196458734,
  39189785044, 39182396987, 39174294668, 39165478181, 39155947612, 39145703035, 39134744513, 39123072097, 39110685827, 39097585731,
  39083771823, 39069244104, 39054002562, 39038047171, 39021377889, 39003994657, 38985897402, 38967086032, 38947560438, 38927320493,
  38906366051, 38884696947, 38862312994, 38839213985, 38815399691, 38790869860, 38765624217, 38739662462, 38712984270, 38685589288,
  38657477136, 38628647406, 38599099661, 38568833432, 38537848220, 38506143490, 38473718673, 38440573163, 38406706315, 38372117445,
  38336805825, 38300770685, 38264011207, 38226526527, 38188315727, 38149377836, 38109711826, 38069316607, 38028191026, 37986333860,
  37943743814, 37900419513, 37856359497, 37811562216, 37766026018, 37719749142, 37672729707, 37624965695, 37576454938, 37527195091,
  37477183599, 37426422586, 37374914219, 37322660546, 37269663453, 37215924873, 37161446703, 37106231521, 37050280545, 36993595602,
  36936178481, 36878030934, 36819154676, 36759551384, 36699222698, 36638170221, 36576395473, 36513899982, 36450685238, 36386752693,
  36322103762, 36256739822, 36190662164, 36123872088, 36056370858, 35988159697, 35919239791, 35849612237, 35779278143, 35708238578,
  35636494572, 35564047116, 35490897159, 35417045613, 35342493348, 35267241140, 35191289779, 35114640014, 35037292552, 34959248059,
  34880507158, 34801071107, 34720941679, 34640119238, 34558604221, 34476396903, 34393497517, 34309906368, 34225623597, 34140649299,
  34054984254, 33968628458, 33881581859, 33793844358, 33705415805, 33616296003, 33526484705, 33435981744, 33344786768, 33252899375,
  33160319108, 33067045595, 32973078271, 32878416513, 32783059786, 32687007353, 32590258860, 32492813595, 32394670635, 32295828995,
  32196287625, 32096045411, 31995101332, 31893454139, 31791102512, 31688045060, 31584280319, 31479806924, 31374623259, 31268727628,
  31162118256, 31054793547, 30946751694, 30837990402, 30728507704, 30618301444, 30507369199, 30395708763, 30283317483, 30170193000,
  30056332401, 29941732958, 29826391742, 29710305688, 29593471630, 29475886242, 29357546025, 29238447364, 29118586489, 28997959470,
  28876562225, 28754390456, 28631439866, 28507705765, 28383183255, 28257867217, 28131752297, 28004832888, 27877103121, 27748556836,
  27619187571, 27488988535, 27357952670, 27226072420, 27093339811, 26959746414, 26825283301, 26689940991, 26553709397, 26416577749,
  26278534550, 26139567382, 25999662839, 25858806370, 25716982078, 25574172477, 25430358126, 25285517181, 25139624731, 24992651080,
  24845201780, 24697284755, 24548886624, 24399988404, 24250598036, 24100712639, 23950422909, 23799554546, 23648187835, 23496319765,
  23343947282, 23191067292, 23037676656, 22883772193, 22729350676, 22574402930, 22418931543, 22262933147, 22106404324, 21949341607,
  21791741477, 21633594171, 21474902262, 21315662069, 21155869866, 20995521845, 20834607684, 20673129942, 20511084655, 20348467767,
  20185275170, 20021502689, 19857146080, 19692201028, 19526656218, 19360514123, 19193770205, 19026419845, 18858458344, 18689880919,
  18520770477, 18351195397, 18180974339, 18010116916, 17838602849, 17666426638, 17493598070, 17320096057, 17145914805, 16971143431,
  16795680743, 16619520560, 16442656606, 16265082444, 16086791518, 15907777150, 15728049638, 15547584820, 15366375574, 15184414583,
  15001712403, 14818243354, 14633999645, 14448991985, 14263193436, 14076653191, 13889324391, 13701178780, 13512207353, 13322400833,
  13131749723, 12940265132, 12747916150, 12554692496, 12360583628, 12165578667, 11969688923, 11772880383, 11575141191, 11376459158,
  11176856026, 10976302644, 10774733630, 10572189533, 10368643879, 10164059554, 9958462417, 9751792308, 9544084652, 9335265052,
  9125354710, 8914324834, 8702154601, 8488828102, 8274321063, 8058608006, 7841670035, 7623483515, 7404023946, 7183267604,
  6961182179, 6737763633, 6512956636, 6286729359, 6059048244, 5829877557, 5599179103, 5366913102, 5133036000, 4897502370,
  4660262875, 4421276067, 4180470084, 3937783126, 3693148165, 3446491680, 3197732981, 2946783642, 2693545102, 2437911801,
  2179752644, 1918926667, 1655271766, 1388598357, 1118683918, 845256789, 567985191, 286448658, 0]

private def eVec130 : List Nat :=
[0, 6484457, 12955735, 19413709, 25858251, 32289237, 38706541, 45110039, 51499606, 57875120,
  64236458, 70583498, 76916118, 83234197, 89537615, 95826252, 102099989, 108358707, 114602288, 120830614,
  127043570, 133241037, 139422902, 145589048, 151739362, 157873729, 163992036, 170094170, 176180020, 182249474,
  188302420, 194338750, 200358353, 206361120, 212346943, 218315714, 224267326, 230201672, 236118647, 242018145,
  247900061, 253764292, 259610733, 265439283, 271249839, 277042300, 282816564, 288572532, 294310103, 300029179,
  305729662, 311411453, 317074456, 322718574, 328343712, 333949774, 339536666, 345104294, 350652565, 356181386,
  361690666, 367180312, 372650236, 378100346, 383530553, 388940769, 394330906, 399700876, 405050594, 410379972,
  415688925, 420977370, 426245221, 431492396, 436718812, 441924387, 447109039, 452272688, 457415253, 462536656,
  467636818, 472715660, 477773106, 482809079, 487823502, 492816300, 497787399, 502736724, 507664203, 512569763,
  517453331, 522314836, 527154207, 531971376, 536766271, 541538825, 546288970, 551016638, 555721762, 560404278,
  565064118, 569701219, 574315517, 578906949, 583475451, 588020962, 592543420, 597042766, 601518938, 605971878,
  610401527, 614807827, 619190721, 623550152, 627886064, 632198401, 636487110, 640752136, 644993426, 649210927,
  653404587, 657574355, 661720180, 665842013, 669939803, 674013501, 678063061, 682088435, 686089575, 690066435,
  694018971, 697947137, 701850890, 705730185, 709584979, 713415232, 717220900, 721001943, 724758321, 728489994,
  732196923, 735879069, 739536396, 743168865, 746776440, 750359086, 753916766, 757449448, 760957096, 764439678,
  767897160, 771329512, 774736701, 778118698, 781475472, 784806994, 788113235, 791394168, 794649765, 797879999,
  801084845, 804264278, 807418273, 810546806, 813649853, 816727393, 819779404, 822805863, 825806751, 828782048,
  831731735, 834655793, 837554205, 840426952, 843274020, 846095391, 848891051, 851660986, 854405181, 857123624,
  859816301, 862483202, 865124315, 867739629, 870329135, 872892824, 875430687, 877942716, 880428904, 882889244,
  885323732, 887732360, 890115126, 892472024, 894803052, 897108207, 899387487, 901640890, 903868415, 906070063,
  908245835, 910395730, 912519751, 914617900, 916690180, 918736595, 920757149, 922751846, 924720693, 926663694,
  928580858, 930472189, 932337698, 934177391, 935991278, 937779369, 939541673, 941278201, 942988965, 944673976,
  946333246, 947966789, 949574618, 951156748, 952713192, 954243966, 955749085, 957228567, 958682427, 960110683,
  961513353, 962890454, 964242007, 965568031, 966868545, 968143569, 969393126, 970617236, 971815920, 972989203,
  974137106, 975259653, 976356868, 977428775, 978475399, 979496766, 980492902, 981463831, 982409583, 983330182,
  984225658, 985096039, 985941352, 986761627, 987556893, 988327181, 989072520, 989792941, 990488475, 991159155,
  991805011, 992426077, 993022385, 993593969, 994140861, 994663096, 995160709, 995633734, 996082206, 996506161,
  996905635, 997280664, 997631285, 997957537, 998259458, 998537089, 998790469, 999019640, 999224645, 999405526,
  999562327, 999695093, 999803868, 999888700, 999949634, 999986718, 1000000000, 999989529, 999955354, 999897525,
  999816094, 999711110, 999582627, 999430697, 999255372, 999056707, 998834755, 998589572, 998321212, 998029732,
  997715188, 997377637, 997017136, 996633742, 996227515, 995798513, 995346795, 994872420, 994375449, 993855943,
  993313961, 992749566, 992162819, 991553782, 990922518, 990269088, 989593557, 988895988, 988176444, 987434990,
  986671691, 985886609, 985079812, 984251364, 983401331, 982529778, 981636772, 980722379, 979786666, 978829699,
  977851546, 976852275, 975831951, 974790644, 973728422, 972645352, 971541503, 970416943, 969271741, 968105966,
  966919687, 965712973, 964485894, 963238518, 961970916, 960683158, 959375312, 958047450, 956699641, 955331956,
  953944464, 952537237, 951110344, 949663857, 948197845, 946712381, 945207533, 943683374, 942139974, 940577404,
  938995735, 937395039, 935775385, 934136847, 932479493, 930803397, 929108628, 927395258, 925663359, 923913002,
  922144257, 920357196, 918551890, 916728410, 914886829, 913027215, 911149642, 909254180, 907340899, 905409872,
  903461169, 901494861, 899511019, 897509713, 895491015, 893454996, 891401726, 889331275, 887243715, 885139115,
  883017547, 880879080, 878723785, 876551732, 874362992, 872157633, 869935726, 867697342, 865442549, 863171417,
  860884017, 858580472, 856260908, 853925447, 851574211, 849207323, 846824902, 844427068, 842013940, 839585634,
  837142269, 834683960, 832210821, 829722966, 827220510, 824703564, 822172240, 819626648, 817066899, 814493100,
  811905360, 809303787, 806688487, 804059564, 801417125, 798761273, 796092111, 793409742, 790714267, 788005787,
  785284402, 782550212, 779803314, 777043807, 774271788, 771487353, 768690596, 765881614, 763060500, 760227348,
  757382250, 754525298, 751656582, 748776195, 745884225, 742980762, 740065893, 737139707, 734202291, 731253731,
  728294113, 725323522, 722342043, 719349758, 716346751, 713333105, 710308902, 707274223, 704229147, 701173756,
  698108129, 695032344, 691946479, 688850613, 685744821, 682629181, 679503768, 676368658, 673223924, 670069641,
  666905882, 663732720, 660550228, 657358478, 654157540, 650947485, 647728384, 644500305, 641263319, 638017493,
  634762895, 631499594, 628227655, 624947146, 621658132, 618360679, 615054852, 611740714, 608418331, 605087765,
  601749079, 598402336, 595047598, 591684927, 588314382, 584936026, 581549917, 578156116, 574754682, 571345674,
  567929149, 564505166, 561073781, 557635053, 554189037, 550735789, 547275366, 543807822, 540333211, 536851590,
  533363010, 529867526, 526365192, 522856059, 519340180, 515817607, 512288391, 508752583, 505210235, 501661396,
  498106117, 494544446, 490976434, 487402128, 483821578, 480234831, 476641935, 473042937, 469437885, 465826825,
  462215765, 458604705, 454993645, 451382585, 447771525, 444160465, 440549405, 436938345, 433327285, 429716225,
  426105165, 422494105, 418883045, 415271985, 411660925, 408049865, 404438805, 400827745, 397216685, 393605625,
  389994565, 386383505, 382772445, 379161385, 375550325, 371939265, 368328205, 364717145, 361106085, 357495025,
  353883965, 350272905, 346661845, 343050785, 339439725, 335828665, 332217605, 328606545, 324995485, 321384425,
  317773365, 314162305, 310551245, 306940185, 303329124, 299718063, 296107002, 292495941, 288884880, 285273819,
  281662758, 278051697, 274440636, 270829575, 267218514, 263607453, 259996392, 256385331, 252774270, 249163209,
  245552148, 241941087, 238330026, 234718965, 231107904, 227496843, 223885782, 220274721, 216663660, 213052599,
  209441538, 205830477, 202219416, 198608355, 194997294, 191386233, 187775172, 184164111, 180553050, 176941989,
  173330928, 169719867, 166108806, 162497745, 158886684, 155275623, 151664562, 148053501, 144442440, 140831379,
  137220318, 133609257, 129998196, 126387135, 122776074, 119165013, 115553952, 111942891, 108331830, 104720769,
  101109708, 97498647, 93887586, 90276525, 86665464, 83054403, 79443342, 75832281, 72221220, 68610159,
  64999098, 61388037, 57776976, 54165915, 50554854, 46943793, 43332732, 39721671, 36110610, 32499549,
  28888488, 25277427, 21666366, 18055305, 14444244, 10833183, 7222122, 3611061, 0]

private def u130 : List Nat :=
[0, 237224283, 473729079, 709514390, 944580217, 1178926562, 1412553428, 1645460814, 1877648722, 2109117154,
  2339866111, 2569895595, 2799205605, 3027796144, 3255667212, 3482818810, 3709250939, 3934963600, 4159956791, 4384230514,
  4607784769, 4830619556, 5052734875, 5274130724, 5494807103, 5714764012, 5934001450, 6152519415, 6370317907, 6587396923,
  6803756462, 7019396523, 7234317104, 7448518202, 7661999817, 7874761944, 8086804581, 8298127727, 8508731378, 8718615533,
  8927780187, 9136225337, 9343950981, 9550957116, 9757243739, 9962810847, 10167658436, 10371786503, 10575195044, 10777884057,
  10979853538, 11181103485, 11381633892, 11581444757, 11780536078, 11978907851, 12176560073, 12373492742, 12569705853, 12765199404,
  12959973393, 13154027817, 13347362674, 13539977961, 13731873677, 13923049819, 14113506385, 14303243374, 14492260785, 14680558616,
  14868136867, 15054995536, 15241134623, 15426554127, 15611254049, 15795234389, 15978495147, 16161036324, 16342857920, 16523959937,
  16704342376, 16884005239, 17062948528, 17241172246, 17418676394, 17595460976, 17771525994, 17946871452, 18121497354, 18295403704,
  18468590507, 18641057765, 18812805484, 18983833670, 19154142327, 19323731461, 19492601078, 19660751184, 19828181786, 19994892889,
  20160884500, 20326156627, 20490709276, 20654542455, 20817656171, 20980050433, 21141725246, 21302680619, 21462916560, 21622433078,
  21781230180, 21939307874, 22096666168, 22253305072, 22409224591, 22564424735, 22718905511, 22872666927, 23025708991, 23178031710,
  23329635091, 23480519142, 23630683868, 23780129276, 23928855371, 24076862159, 24224149645, 24370717834, 24516566729, 24661696334,
  24806106650, 24949797679, 25092769422, 25235021879, 25376555049, 25517368930, 25657463519, 25796838812, 25935494803, 26073431484,
  26210648847, 26347146881, 26482925575, 26617984915, 26752324885, 26885945470, 27018846652, 27151028412, 27282490732, 27413233589,
  27543256964, 27672560835, 27801145180, 27929009977, 28056155204, 28182580838, 28308286857, 28433273238, 28557539961, 28681087001,
  28803914338, 28926021950, 29047409817, 29168077919, 29288026237, 29407254752, 29525763447, 29643552304, 29760621307, 29876970443,
  29992599695, 30107509051, 30221698500, 30335168031, 30447917634, 30559947301, 30671257025, 30781846800, 30891716622, 31000866488,
  31109296396, 31217006346, 31323996338, 31430266376, 31535816463, 31640646605, 31744756809, 31848147084, 31950817440, 32052767889,
  32153998444, 32254509119, 32354299931, 32453370897, 32551722037, 32649353372, 32746264922, 32842456711, 32937928763, 33032681105,
  33126713763, 33220026766, 33312620143, 33404493925, 33495648143, 33586082830, 33675798020, 33764793747, 33853070046, 33940626954,
  34027464507, 34113582743, 34198981700, 34283661416, 34367621930, 34450863282, 34533385512, 34615188659, 34696272763, 34776637864,
  34856284002, 34935211217, 35013419548, 35090909034, 35167679713, 35243731623, 35319064801, 35393679283, 35467575105, 35540752301,
  35613210903, 35684950943, 35755972452, 35826275458, 35895859986, 35964726061, 36032873706, 36100302941, 36167013784, 36233006250,
  36298280351, 36362836096, 36426673491, 36489792539, 36552193239, 36613875586, 36674839571, 36735085180, 36794612396, 36853421196,
  36911511553, 36968883433, 37025536797, 37081471601, 37136687794, 37191185317, 37244964106, 37298024089, 37350365186, 37401987309,
  37452890360, 37503074234, 37552538814, 37601283974, 37649309577, 37696615473, 37743201502, 37789067489, 37834213245, 37878638567,
  37922343233, 37965327006, 38007589665, 38049131009, 38089950852, 38130049027, 38169425380, 38208079776, 38246012098, 38283222241,
  38319710114, 38355475641, 38390518759, 38424839421, 38458437591, 38491313246, 38523466377, 38554896986, 38585605087, 38615590704,
  38644853874, 38673394643, 38701213068, 38728309216, 38754683162, 38780334991, 38805264797, 38829472682, 38852958756, 38875723137,
  38897765949, 38919087324, 38939687400, 38959566322, 38978724240, 38997161311, 39014877695, 39031873558, 39048149070, 39063704405,
  39078539742, 39092655261, 39106051153, 39118727619, 39130684863, 39141923090, 39152442505, 39162243314, 39171325723, 39179689938,
  39187336165, 39194264613, 39200475490, 39205969001, 39210745351, 39214804740, 39218147366, 39220773423, 39222683103, 39223876594,
  39224354078, 39224115733, 39223161733, 39221492246, 39219107433, 39216007452, 39212192452, 39207662579, 39202417972, 39196458763,
  39189785073, 39182397016, 39174294696, 39165478209, 39155947640, 39145703063, 39134744541, 39123072125, 39110685855, 39097585759,
  39083771851, 39069244132, 39054002590, 39038047199, 39021377917, 39003994685, 38985897430, 38967086060, 38947560466, 38927320521,
  38906366079, 38884696975, 38862313022, 38839214013, 38815399719, 38790869887, 38765624244, 38739662489, 38712984297, 38685589315,
  38657477163, 38628647433, 38599099688, 38568833459, 38537848247, 38506143517, 38473718700, 38440573190, 38406706342, 38372117472,
  38336805852, 38300770712, 38264011234, 38226526554, 38188315753, 38149377862, 38109711852, 38069316633, 38028191052, 37986333886,
  37943743840, 37900419539, 37856359523, 37811562242, 37766026044, 37719749168, 37672729733, 37624965721, 37576454964, 37527195117,
  37477183624, 37426422611, 37374914244, 37322660571, 37269663478, 37215924898, 37161446728, 37106231546, 37050280570, 36993595627,
  36936178506, 36878030959, 36819154701, 36759551409, 36699222722, 36638170245, 36576395497, 36513900006, 36450685262, 36386752717,
  36322103786, 36256739846, 36190662188, 36123872112, 36056370882, 35988159721, 35919239815, 35849612261, 35779278166, 35708238601,
  35636494595, 35564047139, 35490897182, 35417045636, 35342493371, 35267241163, 35191289802, 35114640037, 35037292575, 34959248082,
  34880507180, 34801071129, 34720941701, 34640119260, 34558604243, 34476396925, 34393497539, 34309906390, 34225623619, 34140649321,
  34054984276, 33968628480, 33881581880, 33793844379, 33705415826, 33616296024, 33526484726, 33435981765, 33344786789, 33252899396,
  33160319129, 33067045616, 32973078292, 32878416533, 32783059806, 32687007373, 32590258880, 32492813615, 32394670655, 32295829015,
  32196287645, 32096045431, 31995101352, 31893454159, 31791102531, 31688045079, 31584280338, 31479806943, 31374623278, 31268727647,
  31162118275, 31054793566, 30946751713, 30837990421, 30728507723, 30618301462, 30507369217, 30395708781, 30283317501, 30170193018,
  30056332419, 29941732976, 29826391760, 29710305706, 29593471648, 29475886259, 29357546042, 29238447381, 29118586506, 28997959487,
  28876562242, 28754390473, 28631439883, 28507705782, 28383183272, 28257867233, 28131752313, 28004832904, 27877103137, 27748556852,
  27619187587, 27488988551, 27357952686, 27226072436, 27093339827, 26959746429, 26825283316, 26689941006, 26553709412, 26416577764,
  26278534565, 26139567397, 25999662854, 25858806385, 25716982093, 25574172491, 25430358140, 25285517195, 25139624745, 24992651094,
  24845201794, 24697284769, 24548886638, 24399988418, 24250598049, 24100712652, 23950422922, 23799554559, 23648187848, 23496319778,
  23343947295, 23191067305, 23037676669, 22883772206, 22729350688, 22574402942, 22418931555, 22262933159, 22106404336, 21949341619,
  21791741489, 21633594183, 21474902274, 21315662080, 21155869877, 20995521856, 20834607695, 20673129953, 20511084666, 20348467778,
  20185275181, 20021502700, 19857146091, 19692201038, 19526656228, 19360514133, 19193770215, 19026419855, 18858458354, 18689880929,
  18520770487, 18351195407, 18180974349, 18010116925, 17838602858, 17666426647, 17493598079, 17320096066, 17145914814, 16971143440,
  16795680752, 16619520569, 16442656614, 16265082452, 16086791526, 15907777158, 15728049646, 15547584828, 15366375582, 15184414591,
  15001712411, 14818243362, 14633999652, 14448991992, 14263193443, 14076653198, 13889324398, 13701178787, 13512207360, 13322400840,
  13131749730, 12940265138, 12747916156, 12554692502, 12360583634, 12165578673, 11969688929, 11772880389, 11575141197, 11376459164,
  11176856032, 10976302649, 10774733635, 10572189538, 10368643884, 10164059559, 9958462422, 9751792313, 9544084657, 9335265057,
  9125354714, 8914324838, 8702154605, 8488828106, 8274321067, 8058608010, 7841670039, 7623483519, 7404023950, 7183267608,
  6961182182, 6737763636, 6512956639, 6286729362, 6059048247, 5829877560, 5599179106, 5366913105, 5133036003, 4897502372,
  4660262877, 4421276069, 4180470086, 3937783128, 3693148167, 3446491682, 3197732983, 2946783644, 2693545104, 2437911802,
  2179752645, 1918926668, 1655271767, 1388598358, 1118683919, 845256790, 567985192, 286448659, 0]

private def c169_out : List Nat :=
[0, 205117742, 409617745, 613499872, 816763988, 1019409957, 1221437645, 1422846919, 1623637647, 1823809697,
  2023362939, 2222297243, 2420612481, 2618308526, 2815385251, 3011842532, 3207680244, 3402898265, 3597496474, 3791474750,
  3984832975, 4177571031, 4369688801, 4561186171, 4752063027, 4942319257, 5131954750, 5320969396, 5509363087, 5697135717,
  5884287181, 6070817375, 6256726197, 6442013546, 6626679323, 6810723430, 6994145771, 7176946251, 7359124777, 7540681258,
  7721615603, 7901927723, 8081617532, 8260684944, 8439129875, 8616952243, 8794151966, 8970728966, 9146683164, 9322014484,
  9496722852, 9670808194, 9844270438, 10017109514, 10189325353, 10360917888, 10531887053, 10702232784, 10871955018, 11041053693,
  11209528750, 11377380129, 11544607774, 11711211629, 11877191639, 12042547751, 12207279914, 12371388077, 12534872191, 12697732209,
  12859968084, 13021579771, 13182567226, 13342930406, 13502669270, 13661783778, 13820273890, 13978139569, 14135380777, 14291997479,
  14447989640, 14603357226, 14758100204, 14912218542, 15065712209, 15218581175, 15370825410, 15522444886, 15673439575, 15823809449,
  15973554482, 16122674647, 16271169919, 16419040273, 16566285685, 16712906131, 16858901587, 17004272029, 17149017434, 17293137780,
  17436633044, 17579503203, 17721748234, 17863368115, 18004362823, 18144732335, 18284476629, 18423595681, 18562089467, 18699957964,
  18837201147, 18973818991, 19109811471, 19245178560, 19379920231, 19514036457, 19647527209, 19780392457, 19912632170, 20044246316,
  20175234862, 20305597773, 20435335013, 20564446544, 20692932327, 20820792321, 20948026483, 21074634768, 21200617129, 21325973517,
  21450703880, 21574808163, 21698286311, 21821138263, 21943363957, 22064963328, 22185936307, 22306282822, 22426002797, 22545096152,
  22663562804, 22781402666, 22898615645, 23015201644, 23131160562, 23246492292, 23361196722, 23475273734, 23588723204, 23701545001,
  23813738987, 23925305018, 24036242941, 24146552594, 24256233807, 24365286420, 24473710285, 24581505267, 24688671241, 24795208092,
  24901115714, 25006394010, 25111042892, 25215062280, 25318452105, 25421212304, 25523342823, 25624843617, 25725714649, 25825955889,
  25925567315, 26024548912, 26122900672, 26220622596, 26317714690, 26414176968, 26510009450, 26605212163, 26699785140, 26793728422,
  26887042055, 26979726091, 27071780589, 27163205612, 27254001229, 27344167514, 27433704547, 27522612412, 27610891197, 27698540997,
  27785561909, 27871954036, 27957717485, 28042852367, 28127358797, 28211236894, 28294486780, 28377108582, 28459102429, 28540468453,
  28621206793, 28701317588, 28780800979, 28859657110, 28937886128, 29015488183, 29092463426, 29168812010, 29244534092, 29319629829,
  29394099380, 29467942906, 29541160568, 29613752531, 29685718959, 29757060017, 29827775871, 29897866689, 29967332638, 30036173886,
  30104390601, 30171982951, 30238951104, 30305295229, 30371015492, 30436112062, 30500585104, 30564434785, 30627661269, 30690264720,
  30752245301, 30813603172, 30874338494, 30934451424, 30993942121, 31052810748, 31111057465, 31168682430, 31225685797, 31282067718,
  31337828340, 31392967809, 31447486266, 31501383851, 31554660700, 31607316945, 31659352714, 31710768129, 31761563309, 31811738366,
  31861293409, 31910228540, 31958543857, 32006239452, 32053315410, 32099771812, 32145608731, 32190826235, 32235424384, 32279403235,
  32322762836, 32365503229, 32407624449, 32449126521, 32490009462, 32530273283, 32569917985, 32608943560, 32647349991, 32685137252,
  32722305307, 32758854110, 32794783605, 32830093726, 32864784396, 32898855528, 32932307021, 32965138764, 32997350634, 33028942494,
  33059914195, 33090265574, 33119996455, 33149106647, 33177595945, 33205464129, 33232710962, 33259336193, 33285339554, 33310720758,
  33335479502, 33359615464, 33383128303, 33406017658, 33428283148, 33449924371, 33470940904, 33491332301, 33511098091, 33530237779,
  33548750844, 33566636738, 33583894885, 33600524681, 33616525489, 33631896642, 33646637439, 33660747143, 33674224979, 33687070133,
  33699281749, 33710858926, 33721800716, 33732106121, 33741774087, 33750803503, 33759193192, 33766941909, 33774048333, 33780511055,
  33786328573, 33791499273, 33796021409, 33799896514, 33803126465, 33805713290, 33807658446, 33808963371, 33809629458, 33809658107,
  33809050698, 33807808591, 33805933128, 33803425606, 33800287327, 33796519575, 33792123615, 33787100691, 33781452003, 33775178703,
  33768281979, 33760763054, 33752623021, 33743862926, 33734483908, 33724487058, 33713873474, 33702644378, 33690800771, 33678343608,
  33665273852, 33651592504, 33637300487, 33622398704, 33606888039, 33590769355, 33574043496, 33556711315, 33538773646, 33520231271,
  33501084953, 33481335465, 33460983559, 33440030030, 33418475590, 33396320833, 33373566397, 33350212899, 33326261489, 33301712279,
  33276565856, 33250822785, 33224483609, 33197548851, 33170019011, 33141894567, 33113175976, 33083863638, 33053957966, 33023459349,
  32992368155, 32960684730, 32928409395, 32895542412, 32862084058, 32828034585, 32793394222, 32758163174, 32722341584, 32685929609,
  32648927382, 32611335010, 32573152576, 32534380138, 32495017728, 32455065353, 32414522951, 32373390478, 32331667860, 32289354999,
  32246451768, 32202958014, 32158874073, 32114200686, 32068937515, 32023084282, 31976640589, 31929606010, 31881980177, 31833762602,
  31784952763, 31735550670, 31685555733, 31634967330, 31583784805, 31532007468, 31479634594, 31426665422, 31373099258, 31318935267,
  31264172579, 31208810285, 31152847543, 31096283364, 31039116720, 30981346651, 30922972045, 30863992085, 30804405684, 30744211593,
  30683408516, 30621995112, 30559969990, 30497331834, 30434079152, 30370210400, 30305723980, 30240618241, 30174891607, 30108542310,
  30041568523, 29973968358, 29905740065, 29836881732, 29767391073, 29697266054, 29626504497, 29555104016, 29483062393, 29410377067,
  29337045701, 29263065532, 29188433938, 29113148143, 29037205264, 28960602339, 28883336281, 28805403871, 28726801796, 28647526622,
  28567574792, 28486942627, 28405626280, 28323621902, 28240925339, 28157532273, 28073438213, 27988638482, 27903128204, 27816902297,
  27729955450, 27642282114, 27553876481, 27464732531, 27374843853, 27284203708, 27192804998, 27100640233, 27007701486, 26913980354,
  26819467898, 26724154605, 26628030239, 26531083787, 26433303338, 26334675924, 26235187328, 26134821797, 26033561687, 25931386928,
  25828273357, 25724770245, 25620937431, 25516802161, 25412270014, 25307339187, 25202003591, 25096265651, 24990123508, 24883575282,
  24776619072, 24669248571, 24561466230, 24453270088, 24344658164, 24235628456, 24126174418, 24016289421, 23905980507, 23795254803,
  23684091698, 23572484333, 23460449255, 23347979573, 23235077826, 23121765703, 23008007429, 22893795860, 22779133488, 22664027740,
  22548466411, 22432447071, 22315967252, 22199024476, 22081616223, 21963745048, 21845408401, 21726598529, 21607312776, 21487553730,
  21367318703, 21246615614, 21125431082, 21003746119, 20881568665, 20758895835, 20635818323, 20512161825, 20388006624, 20263349705,
  20138188013, 20012518449, 19886337872, 19759643097, 19632430895, 19504692087, 19376429258, 19247639036, 19118318000, 18988462680,
  18858069552, 18727128850, 18595643144, 18463608748, 18331021933, 18197878886, 18064169282, 17929895676, 17795054099, 17659640492,
  17523650742, 17387080669, 17249926025, 17112182490, 16973838745, 16834897258, 16695353486, 16555202805, 16414440510, 16273061814,
  16131149618, 15988772295, 15845748501, 15702087842, 15557770033, 15412789568, 15267156229, 15120848920, 14973861842, 14826284105,
  14678014510, 14529046869, 14379374899, 14228992155, 14077892074, 13926067971, 13773530135, 13620254396, 13466233624, 13311460493,
  13155945550, 12999663106, 12842605361, 12684783014, 12526169117, 12366812852, 12206667350, 12045704344, 11883914817, 11721289481,
  11557818826, 11393513950, 11228343929, 11062298468, 10895367012, 10727538667, 10558824729, 10389191168, 10218626112, 10047117355,
  9874686622, 9701304745, 9526906321, 9351531879, 9175154926, 8997738325, 8819307913, 8639803506, 8459260503, 8277604482,
  8094856617, 7910988087, 7725978039, 7539810530, 7352461253, 7163904695, 6974121920, 6783089253, 6590782152, 6397176845,
  6202240972, 6005970444, 5808309874, 5609227371, 5408689311, 5206659888, 5003100830, 4797972271, 4591230564, 4382830181,
  4172721671, 3960863461, 3747183547, 3531619973, 3314105531, 3094566495, 2872921939, 2649083162, 2422951277, 2194420334,
  1963358760, 1729624993, 1493056164, 1253461663, 1010617538, 764249979, 514023626, 259510851, 0]

private def c170_out : List Nat :=
[0, 199400145, 398197940, 596393334, 793986277, 990976719, 1187364610, 1383149902, 1578332545, 1772912491,
  1966889693, 2160264104, 2353035677, 2545204367, 2736770128, 2927732916, 3118092687, 3307849399, 3497003009, 3685553475,
  3873500757, 4060844814, 4247585608, 4433723100, 4619257252, 4804188028, 4988515393, 5172239311, 5355359748, 5537876671,
  5719790048, 5901099848, 6081806040, 6261908595, 6441407485, 6620302682, 6798594159, 6976281890, 7153365851, 7329846018,
  7505722369, 7680994881, 7855663533, 8029728306, 8203189181, 8376046139, 8548299164, 8719948239, 8890993349, 9061434480,
  9231271618, 9400504751, 9569133868, 9737158958, 9904580011, 10071397018, 10237609971, 10403218863, 10568223687, 10732624438,
  10896421112, 11059613704, 11222202211, 11384186631, 11545566963, 11706343205, 11866515358, 12026083422, 12185047399, 12343407291,
  12501163100, 12658314830, 12814862485, 12970806069, 13126145588, 13280881047, 13435012452, 13588539810, 13741463128, 13893782413,
  14045497674, 14196608918, 14347116154, 14497019390, 14646318636, 14795013900, 14943105192, 15090592521, 15237475897, 15383755329,
  15529430826, 15674502398, 15818970054, 15962833803, 16106093655, 16248749617, 16390801698, 16532249907, 16673094250, 16813334735,
  16952971369, 17092004157, 17230433105, 17368258218, 17505479500, 17642096953, 17778110580, 17913520383, 18048326361, 18182528514,
  18316126840, 18449121336, 18581511997, 18713298818, 18844481791, 18975060907, 19105036155, 19234407524, 19363174999, 19491338564,
  19618898202, 19745853892, 19872205612, 19997953337, 20123097041, 20247636693, 20371572262, 20494903712, 20617631006, 20739754103,
  20861272959, 20982187526, 21102497753, 21222203586, 21341304966, 21459801832, 21577694116, 21694981748, 21811664653, 21927742750,
  22043215955, 22158084177, 22272347320, 22386005282, 22499057956, 22611505227, 22723346974, 22834583070, 22945213378, 23055237754,
  23164656045, 23273468088, 23381673731, 23489272830, 23596265253, 23702650879, 23808429597, 23913601304, 24018165904, 24122123311,
  24225473447, 24328216240, 24430351628, 24531879555, 24632799973, 24733112841, 24832818125, 24931915798, 25030405840, 25128288237,
  25225562981, 25322230073, 25418289517, 25513741324, 25608585511, 25702822101, 25796451123, 25889472611, 25981886606, 26073693153,
  26164892301, 26255484106, 26345468627, 26434845929, 26523616080, 26611779153, 26699335224, 26786284374, 26872626688, 26958362254,
  27043491164, 27128013513, 27211929400, 27295238928, 27377942202, 27460039330, 27541530422, 27622415592, 27702694959, 27782368640,
  27861436757, 27939899432, 28017756790, 28095008958, 28171656064, 28247698239, 28323135614, 28397968322, 28472196498, 28545820276,
  28618839792, 28691255184, 28763066589, 28834274145, 28904877990, 28974878263, 29044275103, 29113068648, 29181259037, 29248846409,
  29315830901, 29382212650, 29447991793, 29513168465, 29577742802, 29641714937, 29705085002, 29767853128, 29830019443, 29891584076,
  29952547152, 30012908795, 30072669129, 30131828282, 30190386379, 30248343542, 30305699890, 30362455537, 30418610596, 30474165175,
  30529119378, 30583473308, 30637227064, 30690380740, 30742934426, 30794888207, 30846242162, 30896996366, 30947150888, 30996705793,
  31045661138, 31094016976, 31141773353, 31188930310, 31235487881, 31281446093, 31326804967, 31371564519, 31415724757, 31459285682,
  31502247288, 31544609560, 31586372474, 31627536000, 31668100097, 31708064717, 31747429801, 31786195281, 31824361081, 31861927113,
  31898893279, 31935259471, 31971025571, 32006191450, 32040756966, 32074721966, 32108086284, 32140849741, 32173012147, 32204573297,
  32235532973, 32265890943, 32295646959, 32324800759, 32353352066, 32381300586, 32408646009, 32435388007, 32461526235, 32487060330,
  32511989909, 32536314570, 32560033891, 32583147429, 32605654720, 32627555276, 32648848587, 32669534117, 32689611304, 32709079561,
  32727938272, 32746186792, 32763824446, 32780850527, 32797264295, 32813064974, 32828251751, 32842823775, 32856780151, 32870119942,
  32882842163, 32894945779, 32906429702, 32917292784, 32927533814, 32937151513, 32946144527, 32954511415, 32962250643, 32969360568,
  32975839415, 32981688614, 32986909579, 32991504065, 32995473978, 32998820658, 33001545425, 33003649557, 33005134338, 33006001034,
  33006250891, 33005885138, 33004904960, 33003311548, 33001106075, 32998289696, 32994863547, 32990828718, 32986186255, 32980937239,
  32975082786, 32968623884, 32961561476, 32953896596, 32945630231, 32936763378, 32927297155, 32917232463, 32906570157, 32895311100,
  32883456194, 32871006264, 32857962117, 32844324538, 32830094296, 32815272138, 32799858824, 32783855093, 32767261634, 32750079116,
  32732308221, 32713949610, 32695003987, 32675471972, 32655354072, 32634650836, 32613362792, 32591491001, 32569035490, 32545996760,
  32522375290, 32498171539, 32473385944, 32448018922, 32422070869, 32395542158, 32368433108, 32340744050, 32312475293, 32283627125,
  32254199811, 32224193595, 32193608660, 32162445206, 32130703407, 32098383416, 32065485363, 32032009315, 31997955354, 31963323539,
  31928113903, 31892326457, 31855961186, 31819018051, 31781496986, 31743397861, 31704720560, 31665464940, 31625630834, 31585218047,
  31544226357, 31502656031, 31460507737, 31417781072, 31374475691, 31330591134, 31286126909, 31241082585, 31195457611, 31149251403,
  31102463906, 31055094470, 31007142411, 30958607014, 30909487529, 30859783172, 30809493125, 30758616634, 30707152809, 30655100722,
  30602459408, 30549227969, 30495405361, 30440990502, 30385982378, 30330379822, 30274181964, 30217387663, 30159995619, 30102004487,
  30043412873, 29984219338, 29924422515, 29864020864, 29803012793, 29741396657, 29679170757, 29616333471, 29552882986, 29488817429,
  29424134867, 29358833507, 29292911393, 29226366197, 29159195843, 29091398112, 29022970578, 28953910982, 28884216725, 28813885430,
  28742914298, 28671300670, 28599041733, 28526134568, 28452576180, 28378363448, 28303493119, 28227961849, 28151766173, 28074902503,
  27997367131, 27919156182, 27840265779, 27760691742, 27680429728, 27599475222, 27517823525, 27435469740, 27352408764, 27268635269,
  27184143688, 27098928198, 27012982765, 26926300967, 26838876055, 26750700924, 26661768079, 26572069591, 26481597056, 26390341539,
  26298293534, 26205442816, 26111778388, 26017288360, 25921959790, 25825778496, 25728728767, 25630793013, 25531951232, 25432179353,
  25332019673, 25231470452, 25130591529, 25029410150, 24927831894, 24825854958, 24723473253, 24620689204, 24517500952, 24413906617,
  24309904298, 24205487688, 24100659238, 23995416987, 23889758954, 23783683137, 23677182990, 23570251884, 23462896861, 23355125048,
  23246915834, 23138262360, 23029181173, 22919665382, 22809717526, 22699359294, 22588554911, 22477297233, 22365588752, 22253436895,
  22140829457, 22027764008, 21914238080, 21800249195, 21685794833, 21570877549, 21455494793, 21339638812, 21223306950, 21106501795,
  20989220659, 20871471461, 20753240820, 20634509748, 20515286185, 20395567246, 20275443625, 20154741018, 20033539708, 19911836680,
  19789628879, 19666913206, 19543686520, 19419945636, 19295687325, 19170902408, 19045593470, 18919757139, 18793389994, 18666488565,
  18539049328, 18411062517, 18282530702, 18153450197, 18023817273, 17893628117, 17762872404, 17631552689, 17499665003, 17367205286,
  17234169426, 17100553244, 16966352491, 16831562847, 16696172993, 16560185397, 16423595516, 16286398726, 16148590322, 16010165517,
  15871207212, 15731783780, 15591713877, 15451007109, 15309643191, 15167616617, 15024937169, 14881583751, 14737550564, 14592926718,
  14447611014, 14301597264, 14154879185, 14007450332, 13859304142, 13710433930, 13560849985, 13410528137, 13259461256, 13107642016,
  12955080964, 12801752411, 12647648557, 12492780101, 12337120095, 12180717721, 12023526110, 11865516995, 11706681359, 11547009914,
  11386493150, 11225142165, 11062926035, 10899834465, 10735856900, 10570982446, 10405222399, 10238542729, 10070931564, 9902376698,
  9732899856, 9562471869, 9391027336, 9218606785, 9045183723, 8870721013, 8695244492, 8518693976, 8341104864, 8162402734,
  7982608760, 7801694121, 7619637964, 7436424346, 7252028960, 7066426293, 6879597409, 6691518633, 6502165423, 6311514007,
  6119532025, 5926215388, 5731508709, 5535380097, 5337795928, 5138720396, 4938115229, 4735940561, 4532152745, 4326706253,
  4119551634, 3910647315, 3699921292, 3487311609, 3272751058, 3056165913, 2837475248, 2616590362, 2393412368, 2167835316,
  1939727633, 1708947757, 1475332819, 1238692209, 998801975, 755388307, 508115845, 256556961, 0]

private def c171_out : List Nat :=
[0, 198023091, 395448063, 592274877, 788503494, 984133877, 1179165988, 1373599790, 1567435246, 1760672320,
  1953310976, 2145351180, 2336792896, 2527636091, 2717880731, 2907526783, 3096574215, 3285022996, 3472873094, 3660124480,
  3846777124, 4032830997, 4218286072, 4403142321, 4587399718, 4771058237, 4954117853, 5136578541, 5318440279, 5499703044,
  5680366814, 5860431569, 6039897288, 6218763952, 6397031543, 6574700043, 6751769436, 6928239706, 7104110838, 7279382817,
  7454055631, 7628129267, 7801603713, 7974478959, 8146754995, 8318431811, 8489509400, 8659987754, 8829866866, 8999146731,
  9167827343, 9335908699, 9503390795, 9670273628, 9836557196, 10002241499, 10167326536, 10331812307, 10495698813, 10658986056,
  10821674038, 10983762763, 11145252234, 11306142455, 11466433432, 11626125170, 11785217676, 11943710956, 12101605018, 12258899870,
  12415595521, 12571691979, 12727189254, 12882087356, 13036386295, 13190086081, 13343186726, 13495688241, 13647590637, 13798893927,
  13949598122, 14099703234, 14249209276, 14398116260, 14546424199, 14694133105, 14841242990, 14987753867, 15133665748, 15278978645,
  15423692570, 15567807535, 15711323551, 15854240630, 15996558782, 16138278017, 16279398345, 16419919775, 16559842316, 16699165976,
  16837890762, 16976016681, 17113543738, 17250471938, 17386801285, 17522531781, 17657663429, 17792196229, 17926130180, 18059465280,
  18192201526, 18324338913, 18455877435, 18586817084, 18717157850, 18846899721, 18976042685, 19104586726, 19232531827, 19359877968,
  19486625127, 19612773281, 19738322403, 19863272463, 19987623430, 20111375269, 20234527942, 20357081409, 20479035626, 20600390545,
  20721146116, 20841302284, 20960858991, 21079816174, 21198173767, 21315931699, 21433089895, 21549648274, 21665606751, 21780965236,
  21895723632, 22009881838, 22123439746, 22236397241, 22348754202, 22460510500, 22571666000, 22682220557, 22792174018, 22901526220,
  23010277011, 23118426246, 23225973791, 23332919526, 23439263337, 23545005119, 23650144776, 23754682218, 23858617365, 23961950143,
  24064680486, 24166808336, 24268333641, 24369256356, 24469576444, 24569293874, 24668408622, 24766920670, 24864830006, 24962136624,
  25058840525, 25154941715, 25250440205, 25345336013, 25439629162, 25533319681, 25626407604, 25718892970, 25810775823, 25902056211,
  25992734188, 26082809811, 26172283142, 26261154246, 26349423193, 26437090056, 26524154913, 26610617844, 26696478934, 26781738270,
  26866395943, 26950452048, 27033906681, 27116759943, 27199011936, 27280662765, 27361712540, 27442161370, 27522009367, 27601256646,
  27679903322, 27757949513, 27835395339, 27912240920, 27988486379, 28064131840, 28139177427, 28213623266, 28287469483, 28360716206,
  28433363562, 28505411680, 28576860688, 28647710716, 28717961892, 28787614345, 28856668204, 28925123596, 28992980650, 29060239492,
  29126900249, 29192963046, 29258428008, 29323295258, 29387564918, 29451237109, 29514311949, 29576789556, 29638670044, 29699953527,
  29760640119, 29820729938, 29880223097, 29939119709, 29997419881, 30055123718, 30112231321, 30168742788, 30224658213, 30279977688,
  30334701302, 30388829138, 30442361276, 30495297790, 30547638749, 30599384217, 30650534254, 30701088913, 30751048242, 30800412284,
  30849181074, 30897354643, 30944933015, 30991916207, 31038304230, 31084097090, 31129294785, 31173897307, 31217904639, 31261316756,
  31304133626, 31346355208, 31387981452, 31429012301, 31469447686, 31509287530, 31548531748, 31587180242, 31625232907, 31662689625,
  31699550269, 31735814701, 31771482770, 31806554315, 31841029163, 31874907126, 31908188005, 31940871588, 31972957649, 32004445947,
  32035336228, 32065628222, 32095321645, 32124416195, 32152911556, 32180807393, 32208103354, 32234799070, 32260894152, 32286388191,
  32311280760, 32335571410, 32359259672, 32382345052, 32404827035, 32426705081, 32447978624, 32468647071, 32488709804, 32508166173,
  32527015501, 32545257077, 32562890159, 32579913968, 32596327690, 32612130472, 32627321418, 32641899591, 32655864005, 32669213626,
  32681947366, 32694064079, 32705562557, 32716441524, 32726699629, 32736335436, 32745347417, 32753733936, 32761493225, 32768626695,
  32775135738, 32781021728, 32786286380, 32790931559, 32794958567, 32798368687, 32801163160, 32803343233, 32804910135, 32805865077,
  32806209252, 32805943810, 32805069906, 32803588679, 32801501250, 32798808720, 32795512146, 32791612540, 32787110950, 32782008459,
  32776306023, 32770004553, 32763105050, 32755608470, 32747515778, 32738828060, 32729546187, 32719670983, 32709203281, 32698143953,
  32686493795, 32674253583, 32661424075, 32648006010, 32634000108, 32619407099, 32604227695, 32588462557, 32572112328, 32555177662,
  32537659193, 32519557597, 32500873470, 32481607291, 32461759584, 32441330853, 32420322130, 32398733420, 32376565198, 32353817920,
  32330492019, 32306587910, 32282105986, 32257046618, 32231410158, 32205196900, 32178407154, 32151041206, 32123099322, 32094581746,
  32065488699, 32035820344, 32005576859, 31974758398, 31943365093, 31911397052, 31878854324, 31845736971, 31812045032, 31777778522,
  31742937432, 31707521728, 31671531352, 31634966221, 31597826186, 31560111113, 31521820843, 31482955191, 31443513945, 31403496866,
  31362904201, 31321736597, 31279993635, 31237674956, 31194780083, 31151308511, 31107259794, 31062633366, 31017428631, 30971645516,
  30925283357, 30878341459, 30830819092, 30782715495, 30734029872, 30684761393, 30634909292, 30584472667, 30533450579, 30481842052,
  30429646178, 30376861903, 30323488134, 30269523848, 30214967868, 30159819313, 30104077034, 30047739721, 29990806021, 29933274534,
  29875143812, 29816412481, 29757078994, 29697141753, 29636599108, 29575449353, 29513690861, 29451321813, 29388340332, 29324744481,
  29260532462, 29195702315, 29130251710, 29064178568, 28997480667, 28930155581, 28862201049, 28793614471, 28724393469, 28654535245,
  28584037140, 28512896343, 28441109937, 28368674928, 28295588198, 28221846498, 28147446488, 28072384708, 27996657576, 27920261390,
  27843192282, 27765446382, 27687019520, 27607907362, 27528105403, 27447608956, 27366413137, 27284512858, 27201902805, 27118577428,
  27034530922, 26949757272, 26864250076, 26778002609, 26691007792, 26603258155, 26514745799, 26425462353, 26335398916, 26244546020,
  26152893483, 26060430354, 25967144794, 25873023919, 25778053610, 25682218230, 25585500271, 25487879828, 25389332950, 25290400002,
  25191079253, 25091368963, 24991328971, 24890986523, 24790247198, 24689109193, 24587566419, 24485621301, 24383271980, 24280516576,
  24177353188, 24073775509, 23969785990, 23865382670, 23760563568, 23655326682, 23549665466, 23443573291, 23337057199, 23230124317,
  23122754034, 23014939491, 22906697235, 22798020375, 22688911450, 22579392149, 22469426697, 22359007950, 22248138400, 22136825474,
  22025056967, 21912830449, 21800143452, 21686993498, 21573378067, 21459299714, 21344755889, 21229738839, 21114245908, 20998279684,
  20881837479, 20764927212, 20647535502, 20529643361, 20411258729, 20292378721, 20173094031, 20053230355, 19932867976, 19812003879,
  19690635009, 19568758267, 19446370512, 19323468559, 19200049179, 19076103193, 18951633186, 18826635786, 18701107572, 18575045074,
  18448444768, 18321296888, 18193604004, 18065362430, 17936568437, 17807218212, 17677301430, 17546820646, 17415771891, 17284151106,
  17151954178, 17019176927, 16885815105, 16751864392, 16617313469, 16482164804, 16346413854, 16210055995, 16073086522, 15935500648,
  15797381274, 15658796773, 15519565801, 15379697964, 15239172977, 15097985335, 14956144818, 14813630332, 14670436076, 14526651162,
  14382174389, 14236999570, 14091120422, 13944530500, 13797223241, 13649191960, 13500446946, 13350964029, 13200736079, 13049755771,
  12898033650, 12745544028, 12592279105, 12438249580, 12283428505, 12127865062, 11971512382, 11814342198, 11656345494, 11497512980,
  11337835147, 11177323093, 11015945894, 10853693255, 10690554621, 10526519098, 10361597982, 10195757243, 10028985009, 9861269074,
  9692631163, 9523042108, 9352436506, 9180854886, 9008270755, 8834646976, 8660009386, 8484297801, 8307547620, 8129684421,
  7950729378, 7770653670, 7589436444, 7407061757, 7223505303, 7038741567, 6852751614, 6665511770, 6476997491, 6287185006,
  6096041956, 5903564250, 5709696502, 5514406821, 5317661583, 5119424982, 4919658746, 4718323009, 4515374124, 4310766563,
  4104450875, 3896385487, 3686498395, 3474727643, 3261006023, 3045259809, 2827408075, 2607362120, 2385023057, 2160284936,
  1933016184, 1703075239, 1470299232, 1234497553, 995446250, 752871513, 506437982, 255718029, 0]

private def c172_m0 : List Nat :=
[0, 195724992, 390857972, 585398928, 779347847, 972704718, 1165469528, 1357642267, 1549222924, 1740211489,
  1930607952, 2120412303, 2309624534, 2498244637, 2686272604, 2873708427, 3060552101, 3246803619, 3432462976, 3617530167,
  3802005188, 3985888035, 4169178706, 4351877198, 4533983510, 4715497641, 4896419590, 5076749358, 5256486947, 5435632358,
  5614185593, 5792146656, 5969515551, 6146292282, 6322476854, 6498069274, 6673069548, 6847477684, 7021293689, 7194517572,
  7367149343, 7539189011, 7710636588, 7881492085, 8051755513, 8221426886, 8390506217, 8558993519, 8726888808, 8894192098,
  9060903405, 9227022746, 9392550137, 9557485596, 9721829141, 9885580790, 10048740563, 10211308478, 10373284556, 10534668818,
  10695461285, 10855661978, 11015270919, 11174288130, 11332713634, 11490547455, 11647789615, 11804440139, 11960499050, 12115966373,
  12270842133, 12425126354, 12578819061, 12731920280, 12884430035, 13036348352, 13187675256, 13338410773, 13488554927, 13638107744,
  13787069249, 13935439467, 14083218423, 14230406142, 14377002647, 14523007963, 14668422114, 14813245122, 14957477011, 15101117803,
  15244167520, 15386626183, 15528493813, 15669770429, 15810456051, 15950550697, 16090054385, 16228967131, 16367288951, 16505019860,
  16642159871, 16778708997, 16914667249, 17050034636, 17184811168, 17318996851, 17452591691, 17585595692, 17718008856, 17849831184,
  17981062675, 18111703325, 18241753130, 18371212082, 18500080173, 18628357390, 18756043720, 18883139146, 19009643649, 19135557208,
  19260879798, 19385611391, 19509751958, 19633301464, 19756259873, 19878627145, 20000403235, 20121588096, 20242181677, 20362183922,
  20481594771, 20600414159, 20718642018, 20836278274, 20953322848, 21069775657, 21185636610, 21300905612, 21415582561, 21529667350,
  21643159863, 21756059978, 21868367566, 21980082489, 22091204600, 22201733743, 22311669771, 22421012545, 22529761936, 22637917822,
  22745480092, 22852448646, 22958823392, 23064604245, 23169791128, 23274383972, 23378382713, 23481787296, 23584597673, 23686813802,
  23788435647, 23889463180, 23989896378, 24089735225, 24188979711, 24287629832, 24385685588, 24483146987, 24580014041, 24676286768,
  24771965190, 24867049336, 24961539238, 25055434936, 25148736473, 25241443896, 25333557258, 25425076615, 25516002028, 25606333561,
  25696071282, 25785215263, 25873765580, 25961722311, 26049085539, 26135855349, 26222031829, 26307615071, 26392605169, 26477002221,
  26560806327, 26644017589, 26726636111, 26808661999, 26890095365, 26970936320, 27051184976, 27130841447, 27209905850, 27288378301,
  27366258920, 27443547826, 27520245141, 27596350987, 27671865486, 27746788762, 27821120940, 27894862144, 27968012498, 28040572128,
  28112541159, 28183919716, 28254707924, 28324905908, 28394513791, 28463531697, 28531959749, 28599798069, 28667046777, 28733705994,
  28799775838, 28865256426, 28930147874, 28994450296, 29058163804, 29121288508, 29183824516, 29245771934, 29307130870, 29367901432,
  29428083727, 29487677858, 29546683926, 29605102026, 29662932252, 29720174692, 29776829432, 29832896555, 29888376140, 29943268262,
  29997572990, 30051290390, 30104420521, 30156963437, 30208919188, 30260287817, 30311069362, 30361263856, 30410871324, 30459891787,
  30508325257, 30556171742, 30603431242, 30650103752, 30696189260, 30741687746, 30786599183, 30830923536, 30874660760, 30917810804,
  30960373607, 31002349100, 31043737204, 31084537831, 31124750883, 31164376253, 31203413823, 31241863464, 31279725039, 31316998398,
  31353683379, 31389779809, 31425287503, 31460206264, 31494535881, 31528276130, 31561426774, 31593987562, 31625958228, 31657338491,
  31688128056, 31718326611, 31747933828, 31776949361, 31805372849, 31833203911, 31860442148, 31887087141, 31913138452, 31938595623,
  31963458174, 31987725602, 32011397382, 32034472964, 32056951773, 32078833207, 32100116639, 32120801411, 32140886836, 32160372196,
  32179256740, 32197539682, 32215220201, 32232297436, 32248770485, 32264638404, 32279900202, 32294554839, 32308601222, 32322038201,
  32334864565, 32347079033, 32358680252, 32369666786, 32380037105, 32389789574, 32398922427, 32407437032, 32415334739, 32422616880,
  32429284769, 32435340061, 32440784559, 32445619506, 32449846128, 32453465609, 32456479139, 32458887892, 32460693023, 32461895669,
  32462496924, 32462497890, 32461899652, 32460703275, 32458909809, 32456520258, 32453535582, 32449956776, 32445784871, 32441020773,
  32435665342, 32429719528, 32423184238, 32416060387, 32408349011, 32400050931, 32391166924, 32381697775, 32371644308, 32361007271,
  32349787395, 32337985391, 32325601952, 32312637752, 32299093476, 32284969791, 32270267313, 32254986642, 32239128387, 32222693138,
  32205681529, 32188094112, 32169931325, 32151193650, 32131881550, 32111996011, 32091537001, 32070504954, 32048900286, 32026723390,
  32003974641, 31980654393, 31956762979, 31932300711, 31907267846, 31881664655, 31855491388, 31828748273, 31801435517, 31773553305,
  31745101764, 31716081036, 31686491240, 31656332472, 31625604807, 31594308258, 31562442854, 31530008599, 31497005476, 31463433442,
  31429292430, 31394582350, 31359303087, 31323454460, 31287036305, 31250048430, 31212490620, 31174362632, 31135664198, 31096395533,
  31056557247, 31016148894, 30975170085, 30933620316, 30891499055, 30848805828, 30805540042, 30761701073, 30717288820, 30672302594,
  30626741673, 30580605304, 30533892700, 30486603040, 30438735470, 30390289201, 30341263306, 30291656825, 30241468758, 30190698174,
  30139343997, 30087405113, 30034880476, 29981768889, 29928069449, 29873780985, 29818902169, 29763431627, 29707367941, 29650709644,
  29593455343, 29535603474, 29477152421, 29418100516, 29358446038, 29298187342, 29237322594, 29175849902, 29113767314, 29051073015,
  28987765032, 28923841023, 28859298895, 28794136413, 28728351139, 28661940800, 28594902786, 28527234707, 28458933756, 28389997265,
  28320422413, 28250206274, 28179345848, 28107838009, 28035679503, 27962866983, 27889396985, 27815265923, 27740470091, 27665005619,
  27588868635, 27512054967, 27434560282, 27356380077, 27277509667, 27197944171, 27117678506, 27036707363, 26955025201, 26872626223,
  26789504423, 26705653413, 26621066480, 26535736562, 26449656206, 26362817535, 26275212200, 26186831327, 26097665476, 26007704498,
  25916937480, 25825352626, 25732937099, 25639676836, 25545556262, 25450557945, 25354662067, 25257844788, 25160643144, 25063055430,
  24965079915, 24866714859, 24768020101, 24669022887, 24569628796, 24469836025, 24369638485, 24269038601, 24168034514, 24066624344,
  23964806190, 23862573745, 23759929460, 23656871374, 23553397506, 23449505854, 23345189872, 23240442931, 23135272073, 23029684425,
  22923659376, 22817190067, 22710293045, 22602961419, 22495197728, 22387023662, 22278403444, 22169329931, 22059805615, 21949837923,
  21839414650, 21728533367, 21617191604, 21505386884, 21393116687, 21280383568, 21167184978, 21053513163, 20939365467, 20824744477,
  20709647506, 20594082473, 20478035997, 20361489090, 20244449692, 20126914918, 20008975462, 19890457020, 19771439875, 19651921013,
  19531897377, 19411365869, 19290323349, 19168766631, 19046692485, 18924091734, 18800966961, 18677314795, 18553131815, 18428414551,
  18303159479, 18177356834, 18051009184, 17924112844, 17796664085, 17668659094, 17540087546, 17410951996, 17281248475, 17150972924,
  17020121230, 16888689213, 16756672625, 16624067146, 16490861457, 16357058026, 16222652310, 16087639685, 15952015446, 15815774806,
  15679000667, 15541761400, 15403875662, 15265353059, 15126173307, 14986330899, 14845835616, 14704666364, 14562817343, 14420377663,
  14277246124, 14133416540, 13988882626, 13843637938, 13697675913, 13550989866, 13403590086, 13255452403, 13106569687, 12956934613,
  12806557726, 12655413338, 12503493649, 12350809358, 12197333517, 12043115308, 11888107862, 11732282912, 11575631442, 11418144162,
  11259811563, 11100644743, 10940612778, 10779705373, 10617911973, 10455221684, 10291645802, 10127150297, 9961723297, 9795352597,
  9628059920, 9459816099, 9290555732, 9120319347, 8949080450, 8776801905, 8603509549, 8429143198, 8253738251, 8077220286,
  7899610477, 7720880003, 7541008011, 7359978559, 7177767339, 6994348837, 6809704119, 6623809509, 6436640464, 6248173213,
  6058375397, 5867242926, 5674720412, 5480775965, 5285375961, 5088484594, 4890063592, 4690073090, 4488469440, 4285207113,
  4080236659, 3873516505, 3664974647, 3454549129, 3242172743, 3027771763, 2811265263, 2592564542, 2371570714, 2148177827,
  1922254309, 1693658599, 1462227826, 1227771382, 990065313, 748835810, 503747514, 254372795, 0]

private def c172_out : List Nat :=
[0, 195714370, 390836758, 585367151, 779305536, 972651902, 1165406238, 1357568532, 1549138774, 1740116954,
  1930503062, 2120297089, 2309499027, 2498108867, 2686126602, 2873552225, 3060385730, 3246627110, 3432276361, 3617333478,
  3801798457, 3985671294, 4168951987, 4351640534, 4533736933, 4715241184, 4896153286, 5076473241, 5256201049, 5435336713,
  5613880235, 5791831618, 5969190867, 6145957986, 6322132980, 6497715856, 6672706621, 6847105281, 7020911846, 7194126324,
  7366748724, 7538779057, 7710217333, 7881063564, 8051317763, 8220979942, 8390050114, 8558528294, 8726414496, 8893708735,
  9060411028, 9226521390, 9392039839, 9556966393, 9721301069, 9885043886, 10048194864, 10210754021, 10372721379, 10534096957,
  10694880777, 10855072861, 11014673230, 11173681908, 11332098916, 11489924279, 11647158019, 11803800161, 11959850729, 12115309747,
  12270177240, 12424453232, 12578137749, 12731230816, 12883732458, 13035642701, 13186961570, 13337689090, 13487825287, 13637370186,
  13786323813, 13934686192, 14082457348, 14229637306, 14376226091, 14522223726, 14667630235, 14812445642, 14956669970, 15100303241,
  15243345476, 15385796698, 15527656927, 15668926182, 15809604484, 15949691850, 16089188299, 16228093846, 16366408508, 16504132300,
  16641265234, 16777807324, 16913758581, 17049119014, 17183888632, 17318067443, 17451655452, 17584652663, 17717059078, 17848874699,
  17980099524, 18110733550, 18240776772, 18370229183, 18499090773, 18627361531, 18755041444, 18882130495, 19008628664, 19134535931,
  19259852271, 19384577656, 19508712056, 19632255438, 19755207765, 19877568996, 19999339088, 20120517993, 20241105660, 20361102033,
  20480507052, 20599320653, 20717542767, 20835173320, 20952212234, 21068659424, 21184514801, 21299778269, 21414449727, 21528529067,
  21642016174, 21754910925, 21867213192, 21978922836, 22090039710, 22200563659, 22310494536, 22419832202, 22528576527, 22636727390,
  22744284680, 22851248296, 22957618147, 23063394148, 23168576221, 23273164297, 23377158314, 23480558216, 23583363954, 23685575486,
  23787192777, 23888215799, 23988644529, 24088478951, 24187719054, 24286364834, 24384416292, 24481873436, 24578736278, 24675004835,
  24770679130, 24865759191, 24960245051, 25054136749, 25147434328, 25240137836, 25332247325, 25423762852, 25514684477, 25605012265,
  25694746283, 25783886604, 25872433302, 25960386457, 26047746151, 26134512469, 26220685500, 26306265335, 26391252068, 26475645797,
  26559446622, 26642654644, 26725269968, 26807292701, 26888722954, 26969560837, 27049806463, 27129459946, 27208521402, 27286990948,
  27364868703, 27442154787, 27518849322, 27594952429, 27670464231, 27745384851, 27819714413, 27893453043, 27966600865, 28039158003,
  28111124584, 28182500732, 28253286571, 28323482227, 28393087823, 28462103483, 28530529329, 28598365484, 28665612068, 28732269201,
  28798337001, 28863815586, 28928705071, 28993005570, 29056717195, 29119840056, 29182374262, 29244319918, 29305677131, 29366446011,
  29426626663, 29486219191, 29545223695, 29603640272, 29661469014, 29718710009, 29775363343, 29831429099, 29886907357, 29941798191,
  29996101670, 30049817860, 30102946820, 30155488604, 30207443261, 30258810835, 30309591364, 30359784880, 30409391409, 30458410971,
  30506843579, 30554689240, 30601947954, 30648619716, 30694704514, 30740202328, 30785113131, 30829436887, 30873173552, 30916323075,
  30958885395, 31000860442, 31042248137, 31083048392, 31123261110, 31162886183, 31201923493, 31240372911, 31278234299, 31315507508,
  31352192375, 31388288728, 31423796382, 31458715139, 31493044788, 31526785105, 31559935854, 31592496783, 31624467626, 31655848102,
  31686637915, 31716836754, 31746444291, 31775460180, 31803884059, 31831715547, 31858954245, 31885599735, 31911651578, 31937109316,
  31961972469, 31986240534, 32009912985, 32032989273, 32055468822, 32077351031, 32098635272, 32119320887, 32139407190, 32158893462,
  32177778952, 32196062874, 32213744407, 32230822689, 32247296819, 32263165853, 32278428799, 32293084618, 32307132216, 32320570444,
  32333398089, 32345613872, 32357216439, 32368204353, 32378576085, 32388329999, 32397464330, 32405980446, 32413879696, 32421163412,
  32427832908, 32433889838, 32439336005, 32444172653, 32448401007, 32452022251, 32455037575, 32457448152, 32459255137, 32460459667,
  32461062837, 32461065748, 32460469484, 32459275111, 32457483678, 32455096189, 32452113604, 32448536918, 32444367162, 32439605241,
  32434252015, 32428308435, 32421775407, 32414653846, 32406944787, 32398649052, 32389767417, 32380300667, 32370249626, 32359615043,
  32348397647, 32336598150, 32324217244, 32311255603, 32297713912, 32283592838, 32268892998, 32253614989, 32237759422, 32221326887,
  32204318017, 32186733364, 32168573366, 32149838505, 32130529243, 32110646566, 32090190443, 32069161307, 32047559574, 32025385637,
  32002639871, 31979322629, 31955434245, 31930975030, 31905945242, 31880345151, 31854175007, 31827435038, 31800125450, 31772246429,
  31743798101, 31714780608, 31685194069, 31655038581, 31624314217, 31593020991, 31561158932, 31528728044, 31495728309, 31462159684,
  31428022103, 31393315475, 31358039684, 31322194550, 31285779908, 31248795568, 31211241313, 31173116901, 31134422062, 31095157012,
  31055322361, 31014917663, 30973942529, 30932396455, 30890278908, 30847589414, 30804327380, 30760492183, 30716083721, 30671101305,
  30625544213, 30579411691, 30532702953, 30485417178, 30437553511, 30389111163, 30340089208, 30290486684, 30240302592, 30189536001,
  30138185835, 30086250980, 30033730389, 29980622866, 29926927507, 29872643142, 29817768441, 29762302032, 29706242495, 29649588364,
  29592338246, 29534490577, 29476043740, 29416996068, 29357345840, 29297091410, 29236230944, 29174762550, 29112684276, 29049994307,
  28986690670, 28922771022, 28858233271, 28793075181, 28727294315, 28660888399, 28593854823, 28526191198, 28457894716, 28388962708,
  28319392354, 28249180729, 28178324831, 28106821535, 28034667586, 27961859638, 27888394227, 27814267765, 27739476548, 27664016705,
  27587884364, 27511075353, 27433585339, 27355409818, 27276544106, 27196983322, 27116722382, 27035755979, 26954078570, 26871684358,
  26788567337, 26704721119, 26620138992, 26534813892, 26448738368, 26361904541, 26274304063, 26185928060, 26096767092, 26006811010,
  25916048900, 25824468966, 25732058372, 25638803054, 25544687438, 25449694090, 25353803193, 25256990907, 25159794256, 25062211536,
  24964241015, 24865880953, 24767191189, 24668198969, 24568809871, 24469022093, 24368829547, 24268234657, 24167235564, 24065830387,
  23964017227, 23861789775, 23759150483, 23656097391, 23552628516, 23448741857, 23344430869, 23239688921, 23134523057, 23028940403,
  22922920347, 22816456032, 22709564004, 22602237372, 22494478674, 22386309601, 22277694377, 22168625858, 22059106536, 21949143838,
  21838725559, 21727849269, 21616512500, 21504712774, 21392447571, 21279719445, 21166525848, 21052859026, 20938716323, 20824100327,
  20709008349, 20593448310, 20477406827, 20360864914, 20243830509, 20126300729, 20008366266, 19889852817, 19770840666, 19651326797,
  19531308155, 19410781641, 19289744114, 19168192389, 19046123237, 18923527479, 18800407700, 18676760527, 18552582541, 18427870270,
  18302620191, 18176822539, 18050479882, 17923588535, 17796144769, 17668144772, 17539578217, 17410447660, 17280749133, 17150478575,
  17019631874, 16888204850, 16756193256, 16623592771, 16490392075, 16356593638, 16222192916, 16087185285, 15951566040, 15815330394,
  15678561248, 15541326975, 15403446230, 15264928621, 15125753862, 14985916447, 14845426157, 14704261898, 14562417870, 14419983183,
  14276856638, 14133032047, 13988503127, 13843263433, 13697306402, 13550625348, 13403230562, 13255097872, 13106220149, 12956590068,
  12806218175, 12655078781, 12503164086, 12350484788, 12197013940, 12042800725, 11887798272, 11731978316, 11575331839, 11417849552,
  11259521947, 11100360121, 10940333149, 10779430738, 10617642332, 10454957036, 10291386147, 10126895635, 9961473628, 9795107921,
  9627820238, 9459581410, 9290326036, 9120094644, 8948860741, 8776587190, 8603299828, 8428938470, 8253538516, 8077025545,
  7899420729, 7720695249, 7540828250, 7359803791, 7177597564, 6994184056, 6809544331, 6623654714, 6436490662, 6248028405,
  6058235582, 5867108104, 5674590583, 5480651130, 5285256119, 5088369746, 4889953737, 4689968228, 4488369571, 4285112238,
  4080146777, 3873431617, 3664894753, 3454474228, 3242102836, 3027706849, 2811205343, 2592509616, 2371520781, 2148132887,
  1922214363, 1693623646, 1462197866, 1227746415, 990045339, 748820830, 503737527, 254367802, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 658 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 528 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 106208022 107031340 1000000 tailC_130_1024 528 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 380237209508 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    380237209508 * 823318 ^ 120 ≤ 29 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 29 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 658, (runPrimalTours 658 130 1024 120 (gsInitList180 658)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 658) (b := 130) (epsP := 1024) (s_sub_b := 528) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 106208022) (bp := 107031340) (p := 823318) (q := 1000000)
    (D := 1000000000) (A := 380237209508) (B := 29) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 658 169 44000 6 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 489) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 658 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 488) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 658 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 487) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 658 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 486) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 658 172 44000 2 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 486) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 658 172 44000 16 c171_out = c172_out := by
  have ha0 : runPrimalTours 658 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 658 172 44000 16 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 658 172 44000 t c171_out) (show (16 : Nat) = 14 + 2 from rfl)).trans
      ((runPrimalTours_add 658 172 44000 14 2 c171_out).trans
        ((congrArg (runPrimalTours 658 172 44000 2) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 658 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 658 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 195707474 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 658 W14_D_FIN W14_EPS_172 (runCone 658 w14OuterCone c172_out) = 195707474 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 195707474 D24 (3412243 * 3412243) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 658 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 658 658 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 658 658 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 658, (gsSchedUQ24_180 658 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 658 w14OuterStages = (runPrimalTours 658 172 W14_EPS_172 16 (runPrimalTours 658 171 W14_EPS_172 2 (runPrimalTours 658 170 W14_EPS_172 4 (runPrimalTours 658 169 W14_EPS_172 6 (runPrimalTours 658 130 W14_EPS_PRE 120 (gsInitList180 658)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 658 w14OuterStages = (runPrimalTours 658 172 44000 16 (runPrimalTours 658 171 44000 2 (runPrimalTours 658 170 44000 4 (runPrimalTours 658 169 44000 6 (runPrimalTours 658 130 1024 120 (gsInitList180 658)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 658, (runPrimalTours 658 169 44000 6 (runPrimalTours 658 130 1024 120 (gsInitList180 658))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 658, (runPrimalTours 658 170 44000 4 (runPrimalTours 658 169 44000 6 (runPrimalTours 658 130 1024 120 (gsInitList180 658)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 658, (runPrimalTours 658 171 44000 2 (runPrimalTours 658 170 44000 4 (runPrimalTours 658 169 44000 6 (runPrimalTours 658 130 1024 120 (gsInitList180 658))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 16 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 658 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 658) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 658) (le_refl 658)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 658) (le_refl 658)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 195707474 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 658 W14_D_FIN W14_EPS_172
            (runCone 658 w14OuterCone (gsSchedUQ24_180 658 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 658 W14_D_FIN W14_EPS_172 (runCone 658 w14OuterCone c172_out) := hmono_n
      _ = 195707474 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((195707474 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((3412243 * 3412243 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
