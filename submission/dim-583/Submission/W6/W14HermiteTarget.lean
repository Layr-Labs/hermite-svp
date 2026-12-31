import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 583` Hermite Multiplier (`gamma = 1769286 / 10000 = 176.928600`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x2 -> 170x4 -> 171x4 -> 172x20` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `173669218` (`gamma_exact = 176.928558 <= 176.928600`).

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
def W14_GAMMA_NUM : Nat := 1769286
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 2 W14_EPS_172
  , .primal 170 4 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 1470066816, 2935081856, 4395045120, 5849956608, 7299816320, 8744624256, 10184380416, 11619084800, 13048737408,
  14473338240, 15892887296, 17307384576, 18716830080, 20121223808, 21520565760, 22914855936, 24304094336, 25688280960, 27067415808,
  28441498880, 29810530176, 31174509696, 32533437440, 33887313408, 35236137600, 36579910016, 37918630656, 39252299520, 40580916608,
  41904481920, 43222995456, 44536457216, 45844867200, 47148225408, 48446531840, 49739786496, 51027989376, 52311140480, 53589239808,
  54862287360, 56130283136, 57393227136, 58651119360, 59903959808, 61151748480, 62394485376, 63632170496, 64864803840, 66092385408,
  67314915200, 68532393216, 69744819456, 70952193920, 72154516608, 73351787520, 74544006656, 75731174016, 76913289600, 78090353408,
  79262365440, 80429325696, 81591234176, 82748090880, 83899895808, 85046648960, 86188350336, 87324999936, 88456597760, 89583143808,
  90704638080, 91821080576, 92932471296, 94038810240, 95140097408, 96236332800, 97327516416, 98413648256, 99494728320, 100570756608,
  101641733120, 102707657856, 103768530816, 104824352000, 105875121408, 106920839040, 107961504896, 108997118976, 110027681280, 111053191808,
  112073650560, 113089057536, 114099412736, 115104716160, 116104967808, 117100167680, 118090315776, 119075412096, 120055456640, 121030449408,
  122000390400, 122965279616, 123925117056, 124879902720, 125829636608, 126774318720, 127713949056, 128648527616, 129578054400, 130502529408,
  131421952640, 132336324096, 133245643776, 134149911680, 135049127808, 135943292160, 136832404736, 137716465536, 138595474560, 139469431808,
  140338337280, 141202190976, 142060992896, 142914743040, 143763441408, 144607088000, 145445682816, 146279225856, 147107717120, 147931156608,
  148749544320, 149562880256, 150371164416, 151174396800, 151972577408, 152765706240, 153553783296, 154336808576, 155114782080, 155887703808,
  156655573760, 157418391936, 158176158336, 158928872960, 159676535808, 160419146880, 161156706176, 161889213696, 162616669440, 163339073408,
  164056425600, 164768726016, 165475974656, 166178171520, 166875316608, 167567409920, 168254451456, 168936441216, 169613379200, 170285265408,
  170952099840, 171613882496, 172270613376, 172922292480, 173568919808, 174210495360, 174847019136, 175478491136, 176104911360, 176726279808,
  177342596480, 177953861376, 178560074496, 179161235840, 179757345408, 180348403200, 180934409216, 181515363456, 182091265920, 182662116608,
  183227915520, 183788662656, 184344358016, 184895001600, 185440593408, 185981133440, 186516621696, 187047058176, 187572442880, 188092775808,
  188608056960, 189118286336, 189623463936, 190123589760, 190618663808, 191108686080, 191593656576, 192073575296, 192548442240, 193018257408,
  193483020800, 193942732416, 194397392256, 194847000320, 195291556608, 195731061120, 196165513856, 196594914816, 197019264000, 197438561408,
  197852807040, 198262000896, 198666142976, 199065233280, 199459271808, 199848258560, 200232193536, 200611076736, 200984908160, 201353687808,
  201717415680, 202076091776, 202429716096, 202778288640, 203121809408, 203460278400, 203793695616, 204122061056, 204445374720, 204763636608,
  205076846720, 205385005056, 205688111616, 205986166400, 206279169408, 206567120640, 206850020096, 207127867776, 207400663680, 207668407808,
  207931100160, 208188740736, 208441329536, 208688866560, 208931351808, 209168785280, 209401166976, 209628496896, 209850775040, 210068001408,
  210280176000, 210487298816, 210689369856, 210886389120, 211078356608, 211265272320, 211447136256, 211623948416, 211795708800, 211962417408,
  212124074240, 212280679296, 212432232576, 212578734080, 212720183808, 212856581760, 212987927936, 213114222336, 213235464960, 213351655808,
  213462794880, 213568882176, 213669917696, 213765901440, 213856833408, 213942713600, 214023542016, 214099318656, 214170043520, 214235716608,
  214296337920, 214351907456, 214402425216, 214447891200, 214488305408, 214523667840, 214553978496, 214579237376, 214599444480, 214614599808,
  214624703360, 214629755136, 214629755136, 214624703360, 214614599808, 214599444480, 214579237376, 214553978496, 214523667840, 214488305408,
  214447891200, 214402425216, 214351907456, 214296337920, 214235716608, 214170043520, 214099318656, 214023542016, 213942713600, 213856833408,
  213765901440, 213669917696, 213568882176, 213462794880, 213351655808, 213235464960, 213114222336, 212987927936, 212856581760, 212720183808,
  212578734080, 212432232576, 212280679296, 212124074240, 211962417408, 211795708800, 211623948416, 211447136256, 211265272320, 211078356608,
  210886389120, 210689369856, 210487298816, 210280176000, 210068001408, 209850775040, 209628496896, 209401166976, 209168785280, 208931351808,
  208688866560, 208441329536, 208188740736, 207931100160, 207668407808, 207400663680, 207127867776, 206850020096, 206567120640, 206279169408,
  205986166400, 205688111616, 205385005056, 205076846720, 204763636608, 204445374720, 204122061056, 203793695616, 203460278400, 203121809408,
  202778288640, 202429716096, 202076091776, 201717415680, 201353687808, 200984908160, 200611076736, 200232193536, 199848258560, 199459271808,
  199065233280, 198666142976, 198262000896, 197852807040, 197438561408, 197019264000, 196594914816, 196165513856, 195731061120, 195291556608,
  194847000320, 194397392256, 193942732416, 193483020800, 193018257408, 192548442240, 192073575296, 191593656576, 191108686080, 190618663808,
  190123589760, 189623463936, 189118286336, 188608056960, 188092775808, 187572442880, 187047058176, 186516621696, 185981133440, 185440593408,
  184895001600, 184344358016, 183788662656, 183227915520, 182662116608, 182091265920, 181515363456, 180934409216, 180348403200, 179757345408,
  179161235840, 178560074496, 177953861376, 177342596480, 176726279808, 176104911360, 175478491136, 174847019136, 174210495360, 173568919808,
  172922292480, 172270613376, 171613882496, 170952099840, 170285265408, 169613379200, 168936441216, 168254451456, 167567409920, 166875316608,
  166178171520, 165475974656, 164768726016, 164056425600, 163339073408, 162616669440, 161889213696, 161156706176, 160419146880, 159676535808,
  158928872960, 158176158336, 157418391936, 156655573760, 155887703808, 155114782080, 154336808576, 153553783296, 152765706240, 151972577408,
  151174396800, 150371164416, 149562880256, 148749544320, 147931156608, 147107717120, 146279225856, 145445682816, 144607088000, 143763441408,
  142914743040, 142060992896, 141202190976, 140338337280, 139469431808, 138595474560, 137716465536, 136832404736, 135943292160, 135049127808,
  134149911680, 133245643776, 132336324096, 131421952640, 130502529408, 129578054400, 128648527616, 127713949056, 126774318720, 125829636608,
  124879902720, 123925117056, 122965279616, 122000390400, 121030449408, 120055456640, 119075412096, 118090315776, 117100167680, 116104967808,
  115104716160, 114099412736, 113089057536, 112073650560, 111053191808, 110027681280, 108997118976, 107961504896, 106920839040, 105875121408,
  104824352000, 103768530816, 102707657856, 101641733120, 100570756608, 99494728320, 98413648256, 97327516416, 96236332800, 95140097408,
  94038810240, 92932471296, 91821080576, 90704638080, 89583143808, 88456597760, 87324999936, 86188350336, 85046648960, 83899895808,
  82748090880, 81591234176, 80429325696, 79262365440, 78090353408, 76913289600, 75731174016, 74544006656, 73351787520, 72154516608,
  70952193920, 69744819456, 68532393216, 67314915200, 66092385408, 64864803840, 63632170496, 62394485376, 61151748480, 59903959808,
  58651119360, 57393227136, 56130283136, 54862287360, 53589239808, 52311140480, 51027989376, 49739786496, 48446531840, 47148225408,
  45844867200, 44536457216, 43222995456, 41904481920, 40580916608, 39252299520, 37918630656, 36579910016, 35236137600, 33887313408,
  32533437440, 31174509696, 29810530176, 28441498880, 27067415808, 25688280960, 24304094336, 22914855936, 21520565760, 20121223808,
  18716830080, 17307384576, 15892887296, 14473338240, 13048737408, 11619084800, 10184380416, 8744624256, 7299816320, 5849956608,
  4395045120, 2935081856, 1470066816, 0]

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
[0, 210353784, 419987987, 628902609, 837097652, 1044573117, 1251329006, 1457365321, 1662682065, 1867279239,
  2071156847, 2274314892, 2476753377, 2678472305, 2879471681, 3079751509, 3279311794, 3478152540, 3676273752, 3873675436,
  4070357597, 4266320241, 4461563373, 4656087001, 4849891130, 5042975768, 5235340921, 5426986596, 5617912801, 5808119543,
  5997606830, 6186374669, 6374423069, 6561752037, 6748361581, 6934251709, 7119422430, 7303873751, 7487605680, 7670618226,
  7852911396, 8034485199, 8215339642, 8395474732, 8574890477, 8753586885, 8931563962, 9108821714, 9285360148, 9461179270,
  9636279085, 9810659598, 9984320813, 10157262734, 10329485364, 10500988706, 10671772761, 10841837531, 11011183015, 11179809212,
  11347716120, 11514903736, 11681372055, 11847121072, 12012150779, 12176461168, 12340052229, 12502923949, 12665076315, 12826509312,
  12987222923, 13147217131, 13306491917, 13465047262, 13622883146, 13779999547, 13936396444, 14092073816, 14247031640, 14401269893,
  14554788554, 14707587599, 14859667007, 15011026755, 15161666821, 15311587184, 15460787823, 15609268717, 15757029846, 15904071191,
  16050392733, 16195994454, 16340876337, 16485038367, 16628480528, 16771202806, 16913205189, 17054487664, 17195050221, 17334892850,
  17474015543, 17612418293, 17750101094, 17887063942, 18023306834, 18158829768, 18293632744, 18427715763, 18561078827, 18693721940,
  18825645108, 18956848339, 19087331641, 19217095024, 19346138499, 19474462080, 19602065782, 19728949620, 19855113613, 19980557779,
  20105282139, 20229286715, 20352571530, 20475136609, 20596981977, 20718107662, 20838513691, 20958200095, 21077166903, 21195414148,
  21312941862, 21429750078, 21545838831, 21661208157, 21775858091, 21889788670, 22002999932, 22115491915, 22227264657, 22338318198,
  22448652577, 22558267833, 22667164006, 22775341137, 22882799265, 22989538430, 23095558671, 23200860028, 23305442540, 23409306245,
  23512451181, 23614877385, 23716584894, 23817573742, 23917843964, 24017395593, 24116228660, 24214343195, 24311739226, 24408416780,
  24504375882, 24599616554, 24694138816, 24787942686, 24881028178, 24973395305, 25065044077, 25155974499, 25246186574, 25335680300,
  25424455673, 25512512684, 25599851320, 25686471562, 25772373388, 25857556771, 25942021677, 26025768068, 26108795898, 26191105117,
  26272695667, 26353567483, 26433720493, 26513154616, 26591869765, 26669865843, 26747142743, 26823700349, 26899538535, 26974657164,
  27049056087, 27122735142, 27195694155, 27267932938, 27339451286, 27410248979, 27480325778, 27549681463, 27618315833, 27686228703,
  27753419904, 27819889284, 27885636706, 27950662054, 28014965223, 28078546122, 28141404675, 28203540820, 28264954508, 28325645704,
  28385614386, 28444860544, 28503384180, 28561185307, 28618263951, 28674620147, 28730253942, 28785165394, 28839354568, 28892821540,
  28945566396, 28997589229, 29048890141, 29099469242, 29149326649, 29198462487, 29246876888, 29294569990, 29341541938, 29387792883,
  29433322980, 29478132390, 29522221279, 29565589817, 29608238179, 29650166542, 29691375088, 29731864006, 29771633499, 29810683769,
  29849015022, 29886627463, 29923521298, 29959696733, 29995153975, 30029893228, 30063914702, 30097218605, 30129805143, 30161674519,
  30192826934, 30223262586, 30252981670, 30281984377, 30310270894, 30337841404, 30364696085, 30390835111, 30416258650, 30440966864,
  30464959909, 30488237935, 30510801088, 30532649508, 30553783325, 30574202662, 30593907632, 30612898339, 30631174879, 30648737336,
  30665585785, 30681720289, 30697140899, 30711847655, 30725840585, 30739119703, 30751685010, 30763536494, 30774674130, 30785097874,
  30794807669, 30803803440, 30812085096, 30819652529, 30826505610, 30832644195, 30838068117, 30842777190, 30846771207, 30850049939,
  30852613135, 30854460519, 30855591791, 30856006625, 30855704669, 30854685543, 30852948840, 30850494121, 30847320919, 30843428733,
  30838817029, 30833485238, 30827432754, 30820658933, 30813163089, 30804944496, 30796002383, 30786335932, 30775944278, 30764826504,
  30752981639, 30740408655, 30727106463, 30713073908, 30698309769, 30682812749, 30666581474, 30649614485, 30631910230, 30613467058,
  30594283208, 30574356799, 30553685814, 30532268083, 30510101262, 30487182797, 30463514810, 30439099469, 30413938822, 30388034756,
  30361389203, 30334004059, 30305881903, 30277023953, 30247432036, 30217107941, 30186053420, 30154270188, 30121759923, 30088524264,
  30054564814, 30019883093, 29984480628, 29948358910, 29911519391, 29873963487, 29835692573, 29796707941, 29757010892, 29716602688,
  29675484553, 29633657673, 29591123145, 29547882077, 29503935539, 29459284560, 29413930130, 29367873200, 29321114680, 29273655441,
  29225496259, 29176637924, 29127081185, 29076826749, 29025875282, 28974227408, 28921884384, 28868847982, 28815118568, 28760696577,
  28705582286, 28649775926, 28593277803, 28536088058, 28478206787, 28419634769, 28360372000, 28300418428, 28239773953, 28178438427,
  28116411652, 28053693380, 27990283445, 27926181496, 27861387129, 27795899888, 27729719402, 27662845104, 27595276372, 27527012672,
  27458053265, 27388397798, 27318045560, 27246995627, 27175247013, 27102798669, 27029649481, 26955798429, 26881244262, 26805985661,
  26730021235, 26653349520, 26575969152, 26497878513, 26419075909, 26339559563, 26259327880, 26178379054, 26096710788, 26014321116,
  25931207883, 25847368665, 25762801255, 25677503002, 25591471546, 25504703973, 25417197556, 25328949367, 25239956339, 25150215308,
  25059722946, 24968475756, 24876470121, 24783702272, 24690168279, 24595864061, 24500785318, 24404927754, 24308286679, 24210857195,
  24112634183, 24013612289, 23913785907, 23813149166, 23711695907, 23609419669, 23506313660, 23402370822, 23297583598, 23191944015,
  23085443645, 22978073559, 22869824276, 22760685708, 22650647087, 22539696914, 22427822772, 22315011255, 22201247812, 22086516547,
  21970799973, 21854078648, 21736330729, 21617531306, 21497650681, 21377294408, 21256470409, 21135165305, 21013360111, 20891062770,
  20768270400, 20645073697, 20521298360, 20397024675, 20272249631, 20146970175, 20021183211, 19894885601, 19768074164, 19640745673,
  19512890954, 19384512594, 19255607224, 19126171428, 18996201738, 18865694634, 18734640355, 18603041473, 18470894306, 18338195129,
  18204940134, 18071118999, 17936734283, 17801782022, 17666258160, 17530158589, 17393479134, 17256215552, 17118363526, 16979911742,
  16840862674, 16701211783, 16560954450, 16420085975, 16278601577, 16136584162, 15994102108, 15850974076, 15707209679, 15562788638,
  15417705453, 15271969911, 15125560924, 14978472698, 14830794351, 14682424689, 14533357533, 14383586605, 14233105469, 14081907569,
  13929986227, 13777351741, 13623979949, 13469863729, 13314995765, 13159386611, 13003010588, 12845859906, 12687945272, 12529239749,
  12369792530, 12209556756, 12048504172, 11886625772, 11723912278, 11560354194, 11395962630, 11230706675, 11064576047, 10897560206,
  10729648271, 10560851554, 10391136040, 10220489874, 10048900867, 9876390761, 9702930406, 9528454419, 9353003348, 9176550721,
  8999059423, 8820555313, 8640978231, 8460363601, 8278637027, 8095819711, 7911882861, 7726805655, 7540572182, 7353158169,
  7164538139, 6974693194, 6783599700, 6591233158, 6397569843, 6202577444, 6006251924, 5808537953, 5609403703, 5408815614,
  5206737953, 5003132525, 4797959551, 4591175475, 4382734872, 4172588403, 3960694622, 3746981665, 3531387733, 3313845799,
  3094282340, 2872616667, 2648760354, 2422614841, 2194074566, 1963008435, 1729275484, 1492713609, 1253133226, 1010311813,
  763977710, 513799138, 259355632, 0]

private def eVec130 : List Nat :=
[0, 7597630, 15175488, 22733394, 30271169, 37788636, 45285617, 52761938, 60217424, 67651900,
  75065196, 82457140, 89827561, 97176291, 104503162, 111808006, 119090659, 126350956, 133588732, 140803827,
  147996078, 155165326, 162311411, 169434175, 176533463, 183609117, 190660984, 197688911, 204692744, 211672333,
  218627527, 225558179, 232464139, 239345262, 246201402, 253032414, 259838156, 266618484, 273373259, 280102340,
  286805589, 293482867, 300134039, 306758969, 313357523, 319929567, 326474971, 332993603, 339485333, 345950033,
  352387576, 358797834, 365180684, 371536001, 377863662, 384163545, 390435530, 396679497, 402895328, 409082906,
  415242114, 421372837, 427474962, 433548376, 439592967, 445608624, 451595239, 457552702, 463480908, 469379748,
  475249120, 481088918, 486899041, 492679386, 498429855, 504150346, 509840763, 515501008, 521130987, 526730604,
  532299766, 537838381, 543346358, 548823608, 554270042, 559685572, 565070113, 570423580, 575745889, 581036956,
  586296702, 591525046, 596721909, 601887213, 607020882, 612122841, 617193015, 622231331, 627237719, 632212107,
  637154426, 642064609, 646942588, 651788298, 656601674, 661382653, 666131173, 670847174, 675530595, 680181378,
  684799466, 689384803, 693937334, 698457006, 702943765, 707397560, 711818342, 716206061, 720560670, 724882121,
  729170370, 733425372, 737647083, 741835463, 745990469, 750112063, 754200205, 758254859, 762275988, 766263556,
  770217530, 774137876, 778024564, 781877561, 785696839, 789482370, 793234124, 796952077, 800636203, 804286478,
  807902879, 811485384, 815033971, 818548621, 822029316, 825476037, 828888767, 832267491, 835612195, 838922864,
  842199486, 845442049, 848650543, 851824959, 854965287, 858071520, 861143651, 864181675, 867185587, 870155384,
  873091063, 875992621, 878860059, 881693376, 884492573, 887257653, 889988618, 892685472, 895348220, 897976868,
  900571422, 903131890, 905658280, 908150601, 910608864, 913033079, 915423258, 917779414, 920101561, 922389713,
  924643885, 926864093, 929050355, 931202687, 933321109, 935405640, 937456299, 939473109, 941456090, 943405265,
  945320658, 947202292, 949050192, 950864385, 952644895, 954391750, 956104978, 957784609, 959430673, 961043202,
  962622230, 964167794, 965679929, 967158674, 968604068, 970016153, 971394970, 972740563, 974052978, 975332260,
  976578456, 977791616, 978971790, 980119028, 981233383, 982314907, 983363657, 984379686, 985363053, 986313814,
  987232028, 988117756, 988971058, 989791996, 990580632, 991337031, 992061257, 992753376, 993413454, 994041559,
  994637758, 995202121, 995734718, 996235619, 996704896, 997142621, 997548867, 997923708, 998267219, 998579474,
  998860550, 999110522, 999329469, 999517468, 999674598, 999800938, 999896567, 999961567, 999996017, 1000000000,
  999973597, 999916892, 999829967, 999712906, 999565792, 999388712, 999181749, 998944990, 998678520, 998382426,
  998056795, 997701714, 997317270, 996903553, 996460650, 995988650, 995487643, 994957718, 994398964, 993811473,
  993195335, 992550640, 991877480, 991175946, 990446131, 989688125, 988902021, 988087912, 987245890, 986376049,
  985478481, 984553280, 983600540, 982620354, 981612817, 980578022, 979516064, 978427037, 977311036, 976168156,
  974998492, 973802139, 972579191, 971329745, 970053896, 968751738, 967423369, 966068883, 964688376, 963281944,
  961849684, 960391690, 958908059, 957398887, 955864270, 954304305, 952719087, 951108713, 949473278, 947812879,
  946127613, 944417575, 942682861, 940923568, 939139792, 937331629, 935499176, 933642527, 931761780, 929857030,
  927928373, 925975905, 923999722, 921999920, 919976594, 917929840, 915859837, 913766766, 911650803, 909512125,
  907350906, 905167320, 902961538, 900733731, 898484070, 896212721, 893919852, 891605628, 889270214, 886913773,
  884536465, 882138453, 879719895, 877280948, 874821771, 872342518, 869843345, 867324403, 864785846, 862227824,
  859650488, 857053984, 854438462, 851804066, 849150943, 846479237, 843789090, 841080645, 838354041, 835609419,
  832846917, 830066674, 827268824, 824453505, 821620849, 818770991, 815904063, 813020196, 810119520, 807202165,
  804268259, 801317930, 798351303, 795368504, 792369658, 789354887, 786324315, 783278063, 780216252, 777139000,
  774046428, 770938652, 767815791, 764677959, 761525272, 758357844, 755175789, 751979220, 748768247, 745542982,
  742303534, 739050013, 735782527, 732501183, 729206088, 725897348, 722575068, 719239351, 715890302, 712528022,
  709152614, 705764179, 702362816, 698948625, 695521705, 692082154, 688630069, 685165546, 681688682, 678199570,
  674698305, 671184981, 667659690, 664122525, 660573577, 657012936, 653440692, 649856936, 646261754, 642655235,
  639037467, 635408535, 631768527, 628117526, 624455617, 620782885, 617099413, 613405283, 609700577, 605985376,
  602259762, 598523814, 594777613, 591021236, 587254762, 583478268, 579691833, 575895532, 572089441, 568273635,
  564448190, 560613179, 556768675, 552914753, 549051484, 545178941, 541297194, 537406315, 533506373, 529597439,
  525679581, 521752868, 517817369, 513873150, 509920280, 505967410, 502014540, 498061670, 494108800, 490155930,
  486203060, 482250190, 478297320, 474344450, 470391580, 466438710, 462485840, 458532970, 454580100, 450627230,
  446674360, 442721490, 438768620, 434815750, 430862880, 426910010, 422957140, 419004270, 415051400, 411098530,
  407145660, 403192790, 399239920, 395287050, 391334180, 387381310, 383428440, 379475570, 375522700, 371569830,
  367616960, 363664090, 359711220, 355758350, 351805480, 347852610, 343899740, 339946870, 335994000, 332041130,
  328088260, 324135390, 320182520, 316229650, 312276780, 308323910, 304371040, 300418170, 296465300, 292512430,
  288559560, 284606690, 280653820, 276700950, 272748080, 268795210, 264842340, 260889470, 256936600, 252983730,
  249030860, 245077990, 241125120, 237172250, 233219380, 229266510, 225313640, 221360770, 217407900, 213455030,
  209502160, 205549290, 201596420, 197643550, 193690679, 189737808, 185784937, 181832066, 177879195, 173926324,
  169973453, 166020582, 162067711, 158114840, 154161969, 150209098, 146256227, 142303356, 138350485, 134397614,
  130444743, 126491872, 122539001, 118586130, 114633259, 110680388, 106727517, 102774646, 98821775, 94868904,
  90916033, 86963162, 83010291, 79057420, 75104549, 71151678, 67198807, 63245936, 59293065, 55340194,
  51387323, 47434452, 43481581, 39528710, 35575839, 31622968, 27670097, 23717226, 19764355, 15811484,
  11858613, 7905742, 3952871, 0]

private def u130 : List Nat :=
[0, 210353785, 419987988, 628902610, 837097653, 1044573118, 1251329007, 1457365322, 1662682066, 1867279240,
  2071156848, 2274314893, 2476753378, 2678472306, 2879471682, 3079751510, 3279311795, 3478152541, 3676273753, 3873675437,
  4070357598, 4266320242, 4461563374, 4656087002, 4849891131, 5042975769, 5235340922, 5426986597, 5617912803, 5808119545,
  5997606832, 6186374671, 6374423071, 6561752039, 6748361583, 6934251711, 7119422432, 7303873753, 7487605682, 7670618228,
  7852911398, 8034485201, 8215339644, 8395474734, 8574890479, 8753586887, 8931563964, 9108821716, 9285360150, 9461179272,
  9636279087, 9810659600, 9984320815, 10157262736, 10329485366, 10500988708, 10671772763, 10841837533, 11011183018, 11179809215,
  11347716123, 11514903739, 11681372058, 11847121075, 12012150782, 12176461171, 12340052232, 12502923952, 12665076318, 12826509315,
  12987222926, 13147217134, 13306491920, 13465047265, 13622883149, 13779999550, 13936396447, 14092073819, 14247031643, 14401269896,
  14554788557, 14707587602, 14859667010, 15011026758, 15161666824, 15311587187, 15460787826, 15609268720, 15757029849, 15904071194,
  16050392736, 16195994457, 16340876340, 16485038371, 16628480532, 16771202810, 16913205193, 17054487668, 17195050225, 17334892854,
  17474015547, 17612418297, 17750101098, 17887063946, 18023306838, 18158829772, 18293632748, 18427715767, 18561078831, 18693721944,
  18825645112, 18956848343, 19087331645, 19217095028, 19346138503, 19474462084, 19602065786, 19728949624, 19855113617, 19980557783,
  20105282143, 20229286719, 20352571534, 20475136613, 20596981981, 20718107666, 20838513695, 20958200099, 21077166907, 21195414152,
  21312941866, 21429750082, 21545838835, 21661208161, 21775858095, 21889788674, 22002999936, 22115491919, 22227264662, 22338318203,
  22448652582, 22558267838, 22667164011, 22775341142, 22882799270, 22989538435, 23095558676, 23200860033, 23305442545, 23409306250,
  23512451186, 23614877390, 23716584899, 23817573747, 23917843969, 24017395598, 24116228665, 24214343200, 24311739231, 24408416785,
  24504375887, 24599616559, 24694138821, 24787942691, 24881028183, 24973395310, 25065044082, 25155974504, 25246186579, 25335680305,
  25424455678, 25512512689, 25599851325, 25686471567, 25772373393, 25857556776, 25942021682, 26025768073, 26108795903, 26191105122,
  26272695672, 26353567488, 26433720498, 26513154621, 26591869770, 26669865848, 26747142748, 26823700354, 26899538540, 26974657169,
  27049056092, 27122735147, 27195694160, 27267932943, 27339451291, 27410248984, 27480325783, 27549681468, 27618315838, 27686228708,
  27753419909, 27819889289, 27885636711, 27950662059, 28014965228, 28078546127, 28141404680, 28203540825, 28264954513, 28325645709,
  28385614391, 28444860549, 28503384185, 28561185312, 28618263956, 28674620152, 28730253947, 28785165399, 28839354573, 28892821545,
  28945566401, 28997589234, 29048890146, 29099469247, 29149326654, 29198462492, 29246876893, 29294569995, 29341541943, 29387792888,
  29433322985, 29478132395, 29522221284, 29565589822, 29608238184, 29650166547, 29691375093, 29731864011, 29771633504, 29810683774,
  29849015027, 29886627468, 29923521303, 29959696738, 29995153980, 30029893233, 30063914707, 30097218610, 30129805148, 30161674524,
  30192826939, 30223262591, 30252981675, 30281984382, 30310270899, 30337841409, 30364696090, 30390835116, 30416258655, 30440966869,
  30464959914, 30488237940, 30510801093, 30532649513, 30553783330, 30574202667, 30593907637, 30612898344, 30631174884, 30648737341,
  30665585790, 30681720294, 30697140904, 30711847660, 30725840590, 30739119708, 30751685015, 30763536499, 30774674135, 30785097879,
  30794807674, 30803803445, 30812085101, 30819652534, 30826505615, 30832644200, 30838068122, 30842777195, 30846771212, 30850049944,
  30852613140, 30854460524, 30855591796, 30856006630, 30855704674, 30854685548, 30852948845, 30850494126, 30847320924, 30843428738,
  30838817034, 30833485243, 30827432759, 30820658938, 30813163094, 30804944501, 30796002388, 30786335937, 30775944283, 30764826509,
  30752981644, 30740408660, 30727106468, 30713073913, 30698309774, 30682812754, 30666581479, 30649614490, 30631910235, 30613467063,
  30594283213, 30574356804, 30553685819, 30532268088, 30510101267, 30487182802, 30463514815, 30439099474, 30413938827, 30388034761,
  30361389208, 30334004064, 30305881908, 30277023958, 30247432041, 30217107946, 30186053425, 30154270193, 30121759928, 30088524269,
  30054564819, 30019883098, 29984480633, 29948358915, 29911519396, 29873963492, 29835692578, 29796707946, 29757010897, 29716602693,
  29675484558, 29633657678, 29591123150, 29547882082, 29503935544, 29459284565, 29413930135, 29367873205, 29321114685, 29273655446,
  29225496264, 29176637929, 29127081190, 29076826754, 29025875287, 28974227413, 28921884389, 28868847987, 28815118573, 28760696582,
  28705582291, 28649775931, 28593277807, 28536088062, 28478206791, 28419634773, 28360372004, 28300418432, 28239773957, 28178438431,
  28116411656, 28053693384, 27990283449, 27926181500, 27861387133, 27795899892, 27729719406, 27662845108, 27595276376, 27527012676,
  27458053269, 27388397802, 27318045564, 27246995631, 27175247017, 27102798673, 27029649485, 26955798433, 26881244266, 26805985665,
  26730021239, 26653349524, 26575969156, 26497878517, 26419075913, 26339559567, 26259327884, 26178379058, 26096710792, 26014321120,
  25931207887, 25847368669, 25762801259, 25677503006, 25591471550, 25504703977, 25417197560, 25328949371, 25239956343, 25150215312,
  25059722950, 24968475760, 24876470125, 24783702276, 24690168283, 24595864065, 24500785322, 24404927758, 24308286683, 24210857199,
  24112634187, 24013612292, 23913785910, 23813149169, 23711695910, 23609419672, 23506313663, 23402370825, 23297583601, 23191944018,
  23085443648, 22978073562, 22869824279, 22760685711, 22650647090, 22539696917, 22427822775, 22315011258, 22201247815, 22086516550,
  21970799976, 21854078651, 21736330732, 21617531309, 21497650684, 21377294411, 21256470412, 21135165308, 21013360114, 20891062773,
  20768270403, 20645073700, 20521298363, 20397024678, 20272249634, 20146970178, 20021183214, 19894885604, 19768074167, 19640745676,
  19512890957, 19384512597, 19255607227, 19126171431, 18996201741, 18865694637, 18734640358, 18603041476, 18470894309, 18338195132,
  18204940137, 18071119002, 17936734285, 17801782024, 17666258162, 17530158591, 17393479136, 17256215554, 17118363528, 16979911744,
  16840862676, 16701211785, 16560954452, 16420085977, 16278601579, 16136584164, 15994102110, 15850974078, 15707209681, 15562788640,
  15417705455, 15271969913, 15125560926, 14978472700, 14830794353, 14682424691, 14533357535, 14383586607, 14233105471, 14081907571,
  13929986229, 13777351743, 13623979951, 13469863731, 13314995767, 13159386613, 13003010590, 12845859908, 12687945274, 12529239751,
  12369792532, 12209556758, 12048504174, 11886625774, 11723912280, 11560354196, 11395962632, 11230706677, 11064576049, 10897560208,
  10729648273, 10560851556, 10391136042, 10220489875, 10048900868, 9876390762, 9702930407, 9528454420, 9353003349, 9176550722,
  8999059424, 8820555314, 8640978232, 8460363602, 8278637028, 8095819712, 7911882862, 7726805656, 7540572183, 7353158170,
  7164538140, 6974693195, 6783599701, 6591233159, 6397569844, 6202577445, 6006251925, 5808537954, 5609403704, 5408815615,
  5206737954, 5003132526, 4797959552, 4591175476, 4382734873, 4172588404, 3960694623, 3746981666, 3531387734, 3313845800,
  3094282341, 2872616668, 2648760355, 2422614842, 2194074567, 1963008436, 1729275485, 1492713610, 1253133227, 1010311814,
  763977711, 513799139, 259355633, 0]

private def c169_out : List Nat :=
[0, 193843178, 387042582, 579597879, 771508738, 962774830, 1153395826, 1343371399, 1532701224, 1721384975,
  1909422330, 2096812967, 2283556565, 2469652806, 2655101374, 2839901952, 3024054227, 3207557887, 3390412621, 3572618120,
  3754174078, 3935080189, 4115336150, 4294941659, 4473896417, 4652200125, 4829852488, 5006853211, 5183202002, 5358898570,
  5533942627, 5708333886, 5882072063, 6055156875, 6227588042, 6399365284, 6570488326, 6740956892, 6910770710, 7079929508,
  7248433018, 7416280973, 7583473108, 7750009159, 7915888866, 8081111969, 8245678210, 8409587333, 8572839085, 8735433213,
  8897369467, 9058647598, 9219267358, 9379228502, 9538530787, 9697173970, 9855157810, 10012482067, 10169146504, 10325150885,
  10480494974, 10635178537, 10789201343, 10942563159, 11095263756, 11247302904, 11398680376, 11549395945, 11699449384, 11848840468,
  11997568973, 12145634676, 12293037353, 12439776782, 12585852741, 12731265008, 12876013362, 13020097583, 13163517450, 13306272742,
  13448363238, 13589788718, 13730548961, 13870643746, 14010072852, 14148836056, 14286933135, 14424363867, 14561128027, 14697225389,
  14832655727, 14967418814, 15101514421, 15234942317, 15367702270, 15499794046, 15631217409, 15761972120, 15892057939, 16021474623,
  16150221926, 16278299598, 16405707388, 16532445041, 16658512297, 16783908893, 16908634562, 17032689032, 17156072026, 17278783263,
  17400822456, 17522189311, 17642883529, 17762904804, 17882252822, 18000927262, 18118927794, 18236254078, 18352905765, 18468882516,
  18584184004, 18698809912, 18812759933, 18926033771, 19038631139, 19150551763, 19261795376, 19372361720, 19482250546, 19591461615,
  19699994696, 19807849566, 19915026012, 20021523828, 20127342815, 20232482784, 20336943552, 20440724944, 20543826792, 20646248934,
  20747991216, 20849053490, 20949435614, 21049137453, 21148158877, 21246499762, 21344159990, 21441139447, 21537438026, 21633055623,
  21727992140, 21822247484, 21915821565, 22008714298, 22100925601, 22192455396, 22283303610, 22373470171, 22462955012, 22551758071,
  22639879294, 22727318631, 22814076031, 22900151447, 22985544833, 23070256143, 23154285334, 23237632362, 23320297187, 23402279769,
  23483580069, 23564198046, 23644133660, 23723386870, 23801957634, 23879845909, 23957051651, 24033574814, 24109415351, 24184573212,
  24259048346, 24332840698, 24405950212, 24478376829, 24550120488, 24621181125, 24691558672, 24761253058, 24830264206, 24898592034,
  24966236458, 25033197386, 25099474722, 25165068364, 25229978203, 25294204125, 25357746009, 25420603726, 25482777141, 25544266111,
  25605070485, 25665190104, 25724624799, 25783374392, 25841438696, 25898817514, 25955510638, 26011517850, 26066838919, 26121473603,
  26175421648, 26228682787, 26281256740, 26333143212, 26384341895, 26434852464, 26484674579, 26533807884, 26582252005, 26630006551,
  26677071113, 26723445261, 26769128546, 26814120497, 26858420620, 26902028399, 26944943293, 26987164734, 27028692128, 27069524853,
  27109662257, 27149103656, 27187848333, 27225895535, 27263244472, 27299894315, 27335844192, 27371093185, 27405640327, 27439484601,
  27472624931, 27505060180, 27536789143, 27567810542, 27598123014, 27627725103, 27656615247, 27684791753, 27712256539, 27739011865,
  27765060140, 27790403199, 27815042856, 27838980878, 27862219036, 27884759080, 27906602737, 27927751714, 27948207670, 27967972269,
  27987047153, 28005433943, 28023134239, 28040149592, 28056481504, 28072131512, 28087101184, 28101391957, 28115005220, 28127942451,
  28140205079, 28151794539, 28162712386, 28172959953, 28182538525, 28191449393, 28199693884, 28207273246, 28214188704, 28220441462,
  28226032701, 28230963582, 28235235273, 28238848920, 28241805617, 28244106435, 28245752455, 28246744735, 28247084373, 28246772383,
  28245809659, 28244197137, 28241935731, 28239026886, 28235471008, 28231268973, 28226421637, 28220929831, 28214794363, 28208016019,
  28200595559, 28192533722, 28183831186, 28174488642, 28164506757, 28153886172, 28142627506, 28130731351, 28118198240, 28105028717,
  28091223301, 28076782486, 28061706740, 28045996468, 28029652087, 28012673989, 27995062538, 27976818073, 27957940906, 27938431322,
  27918289578, 27897515863, 27876110380, 27854073303, 27831404778, 27808104923, 27784173826, 27759612065, 27734420620, 27708599392,
  27682148338, 27655067297, 27627356076, 27599014540, 27570042431, 27540439458, 27510205859, 27479341272, 27447845299, 27415717509,
  27382957435, 27349564574, 27315538386, 27280878395, 27245583985, 27209654501, 27173089250, 27135887604, 27098048787, 27059571982,
  27020456440, 26980701256, 26940305823, 26899269259, 26857590520, 26815268516, 26772302107, 26728690105, 26684431393, 26639524679,
  26593968617, 26547761807, 26500902792, 26453390191, 26405222430, 26356397874, 26306914826, 26256771726, 26205966852, 26154498104,
  26102363636, 26049561455, 25996089360, 25941945316, 25887126944, 25831632088, 25775458166, 25718602735, 25661063196, 25602836843,
  25543920892, 25484312429, 25424008409, 25363005692, 25301301017, 25238890995, 25175772119, 25111940710, 25047393087, 24982125263,
  24916133086, 24849412229, 24781958179, 24713766223, 24644831440, 24575148681, 24504712557, 24433517419, 24361557404, 24288826259,
  24215317401, 24141023889, 24065938385, 23990053117, 23913359834, 23835849748, 23757513497, 23678340995, 23598321379, 23517442885,
  23435692693, 23353056732, 23269519394, 23185063180, 23099668163, 23013310324, 22926562944, 22839485862, 22752106324, 22664329909,
  22576154814, 22487574950, 22398592742, 22309206331, 22219413837, 22129213359, 22038598590, 21947571981, 21856131572, 21764275380,
  21672001404, 21579303098, 21486173833, 21392620652, 21298650680, 21204243307, 21109391674, 21014112329, 20918398379, 20822252364,
  20725695974, 20628693433, 20531237597, 20433330957, 20334980942, 20236175346, 20136911739, 20037187652, 19937000608, 19836348088,
  19735232645, 19633651731, 19531597592, 19429067572, 19326064259, 19222584964, 19118637607, 19014208807, 18909279576, 18803857854,
  18697940757, 18591618977, 18484718211, 18377318742, 18269417556, 18161011596, 18052097765, 17942672921, 17832733879, 17722277409,
  17611294334, 17499787237, 17387752747, 17275187443, 17162087855, 17048450459, 16934265490, 16819535516, 16704256852, 16588425769,
  16472038455, 16355084583, 16237566709, 16119480864, 16000822989, 15881588971, 15761774630, 15641375719, 15520387916, 15398799903,
  15276614148, 15153826108, 15030431159, 14906424596, 14781801633, 14656645170, 14531023579, 14404755517, 14277850590, 14150288514,
  14022063782, 13893186175, 13763634599, 13633403254, 13502581250, 13371067387, 13238855479, 13105939241, 12972312230, 12837967881,
  12702899510, 12567117406, 12430597399, 12293332359, 12155314961, 12016555751, 11877029039, 11736727026, 11595660411, 11453802246,
  11311201713, 11167811943, 11023604669, 10878570875, 10732701271, 10585986348, 10438437204, 10290022915, 10140733186, 9990557462,
  9839484849, 9687526643, 9534648814, 9380839490, 9226086466, 9070411466, 8913785321, 8756142630, 8597523921, 8437902700,
  8277241832, 8115567152, 7952818477, 7789031206, 7624130917, 7458138784, 7291025986, 7122771670, 6953359894, 6782766350,
  6610965525, 6437938483, 6263661549, 6088110180, 5911260605, 5733080465, 5553565670, 5372660832, 5190334061, 5006551733,
  4821278042, 4634474716, 4446101890, 4256115916, 4064471266, 3871118488, 3676016010, 3479091829, 3280283987, 3079525277,
  2876741973, 2671853149, 2464770104, 2255393952, 2043618741, 1829312899, 1612334865, 1392521768, 1169683000, 943594607,
  713982781, 480512161, 242755119, 0]

private def c170_out : List Nat :=
[0, 178980888, 357351951, 535113140, 712264404, 888805694, 1064736962, 1240058161, 1414769244, 1588870165,
  1762360878, 1935241338, 2107511501, 2279171322, 2450220759, 2620659768, 2790488307, 2959706333, 3128313805, 3296310680,
  3463696917, 3630472475, 3796637312, 3962191386, 4127134656, 4291467081, 4455188619, 4618299227, 4780798864, 4942687487,
  5103965054, 5264631520, 5424686842, 5584130976, 5742963876, 5901185496, 6058795790, 6215794710, 6372182207, 6527958231,
  6683122732, 6837675658, 6991616955, 7144946568, 7297664442, 7449770518, 7601264736, 7752147036, 7902417353, 8052075623,
  8201121778, 8349555748, 8497377461, 8644586843, 8791183816, 8937168300, 9082540212, 9227299466, 9371445972, 9514979638,
  9657900367, 9800208059, 9941902610, 10082983912, 10223451852, 10363306313, 10502547173, 10641174304, 10779187573, 10916586842,
  11053371967, 11189542796, 11325099171, 11460040927, 11594367891, 11728079882, 11861176709, 11993658192, 12125524160, 12256774454,
  12387408928, 12517427446, 12646829880, 12775616111, 12903786030, 13031339535, 13158276533, 13284596940, 13410300679, 13535387681,
  13659857886, 13783711240, 13906947698, 14029567222, 14151569780, 14272955348, 14393723908, 14513875450, 14633409969, 14752327467,
  14870627952, 14988311438, 15105377947, 15221827506, 15337660148, 15452875910, 15567474836, 15681456974, 15794822378, 15907571106,
  16019703220, 16131218788, 16242117882, 16352400578, 16462066956, 16571117101, 16679551101, 16787369047, 16894571036, 17001157167,
  17107127542, 17212482267, 17317221450, 17421345206, 17524853649, 17627746896, 17730025066, 17831688282, 17932736667, 18033170348,
  18132989454, 18232194114, 18330784461, 18428760627, 18526122748, 18622870959, 18719005398, 18814526203, 18909433512, 19003727466,
  19097408204, 19190475868, 19282930598, 19374772535, 19466001821, 19556618596, 19646623001, 19736015176, 19824795260, 19912963393,
  20000519713, 20087464357, 20173797461, 20259519159, 20344629584, 20429128868, 20513017141, 20596294534, 20678961181, 20761017214,
  20842462762, 20923297952, 21003522906, 21083137744, 21162142582, 21240537533, 21318322709, 21395498217, 21472064161, 21548020640,
  21623367748, 21698105574, 21772234203, 21845753714, 21918664182, 21990965675, 22062658257, 22133741985, 22204216911, 22274083080,
  22343340531, 22411989297, 22480029405, 22547460875, 22614283722, 22680497951, 22746103559, 22811100537, 22875488866, 22939268520,
  23002439462, 23065001648, 23126955024, 23188299527, 23249035083, 23309161609, 23368679010, 23427587183, 23485886013, 23543575373,
  23600655125, 23657125118, 23712985189, 23768235162, 23822874848, 23876904045, 23930322535, 23983130087, 24035326455, 24086911377,
  24137884576, 24188245758, 24237994612, 24287130809, 24335654002, 24383563826, 24430859896, 24477541806, 24523609130, 24569061421,
  24613898209, 24658119001, 24701723278, 24744710497, 24787080087, 24828831451, 24869963961, 24910476960, 24950369760, 24989641638,
  25028291837, 25066319562, 25103723980, 25140504215, 25176659348, 25212188413, 25247090394, 25281364220, 25315008763, 25348022832,
  25380405166, 25412154429, 25443269201, 25473747966, 25503589100, 25532790848, 25561354689, 25589282084, 25616574838, 25643234905,
  25669263672, 25694662507, 25719432735, 25743575687, 25767092675, 25789984992, 25812253913, 25833900668, 25854926494, 25875332610,
  25895120215, 25914290490, 25932844570, 25950783545, 25968108539, 25984820713, 26000921098, 26016410680, 26031290535, 26045561694,
  26059225196, 26072282202, 26084733654, 26096580448, 26107823490, 26118463722, 26128502011, 26137939203, 26146776126, 26155013587,
  26162652374, 26169693286, 26176137102, 26181984551, 26187236341, 26191893192, 26195955803, 26199424917, 26202301193, 26204585175,
  26206277450, 26207378584, 26207889674, 26207810785, 26207142455, 26205885199, 26204039512, 26201605868, 26198584720, 26194976499,
  26190781614, 26186000419, 26180633280, 26174680542, 26168142527, 26161019535, 26153311843, 26145019670, 26136143248, 26126682786,
  26116638470, 26106010463, 26094798865, 26083003792, 26070625335, 26057663560, 26044118510, 26029990202, 26015278629, 25999983757,
  25984105487, 25967643735, 25950598390, 25932969315, 25914756345, 25895959290, 25876578447, 25856614514, 25836067118, 25814935945,
  25793220564, 25770920513, 25748035391, 25724564675, 25700507811, 25675864772, 25650634937, 25624817652, 25598412228, 25571417945,
  25543834047, 25515659743, 25486894307, 25457536876, 25427586551, 25397042393, 25365903531, 25334168949, 25301837591, 25268908469,
  25235380444, 25201252672, 25166524038, 25131193267, 25095259040, 25058719990, 25021574703, 24983821837, 24945459877, 24906487256,
  24866902355, 24826703500, 24785889092, 24744457344, 24702406407, 24659734372, 24616439469, 24572519768, 24527972964, 24482797004,
  24436989692, 24390548627, 24343471573, 24295755953, 24247399414, 24198399180, 24148752614, 24098456925, 24047509218, 23995906519,
  23943645730, 23890723620, 23837136866, 23782882025, 23727955531, 23672353698, 23616072672, 23559108597, 23501457314, 23443114502,
  23384075666, 23324336128, 23263891011, 23202735234, 23140863488, 23078270228, 23014949650, 22950895740, 22886102096, 22820561988,
  22754268333, 22687213653, 22619390040, 22550789109, 22481401944, 22411219058, 22340230246, 22268424529, 22195790036, 22122313845,
  22047981790, 21972778181, 21896685445, 21819683598, 21741748588, 21663425777, 21584713425, 21505671371, 21426326860, 21346585472,
  21266445404, 21185900567, 21104953387, 21023602003, 20941844536, 20859679085, 20777099343, 20694107761, 20610702379, 20526881214,
  20442642265, 20357978987, 20272884749, 20187366595, 20101431651, 20015059305, 19928242699, 19840998381, 19753319458, 19665208470,
  19576687107, 19487719593, 19398298784, 19308427171, 19218112183, 19127341614, 19036113034, 18944423974, 18852271957, 18759654464,
  18666574048, 18573028161, 18479009049, 18384514056, 18289545770, 18194101502, 18098189173, 18001795400, 17904901196, 17807514501,
  17709632431, 17611345678, 17512479939, 17413115497, 17313249338, 17212878405, 17111999601, 17010609784, 16908705769, 16806284326,
  16703336278, 16599864208, 16495864745, 16391334468, 16286269907, 16180667538, 16074517596, 15967822649, 15860579012, 15752782956,
  15644430669, 15535511824, 15426028977, 15315978159, 15205355311, 15094156320, 14982377006, 14870013122, 14757060346, 14643507360,
  14529356632, 14414603619, 14299243697, 14183272161, 14066684225, 13949562789, 13831976226, 13713743191, 13594873291, 13475346242,
  13355156537, 13234313957, 13112797408, 12990601090, 12867814113, 12744335278, 12620158397, 12495277186, 12369685202, 12243375880,
  12116342536, 11988595459, 11860110479, 11730880466, 11600898095, 11470173912, 11338682227, 11206415241, 11073383653, 10939560515,
  10804995009, 10669640266, 10533468019, 10396469252, 10258634675, 10119954780, 9980440664, 9840061402, 9698806700, 9556666003,
  9413628417, 9269705238, 9124862436, 8979088139, 8832370142, 8684730169, 8536139051, 8386531387, 8235947705, 8084361511,
  7931735670, 7778096017, 7623382369, 7467630125, 7310764863, 7152807757, 6993729986, 6833510697, 6672133948, 6509575431,
  6345809633, 6180817618, 6014575711, 5847059369, 5678244822, 5508099709, 5336619941, 5163750130, 4989458386, 4813711085,
  4636472421, 4457704122, 4277366323, 4095415376, 3911805753, 3726488002, 3539420551, 3350531397, 3159758582, 2967034899,
  2772286622, 2575432825, 2376384807, 2175043682, 1971303498, 1765032683, 1556089676, 1344311606, 1129507865, 911454499,
  689877700, 464442107, 234720092, 0]

private def c171_out : List Nat :=
[0, 175223265, 349849740, 523879434, 697312356, 870148515, 1042387921, 1214030583, 1385076511, 1555525715,
  1725378204, 1894633988, 2063293076, 2231355478, 2398821202, 2565690258, 2731962654, 2897638398, 3062717499, 3227199963,
  3391085798, 3554375010, 3717067604, 3879163586, 4040662960, 4201565730, 4361871899, 4521581468, 4680694439, 4839210811,
  4997130584, 5154453755, 5311180320, 5467310275, 5622843613, 5777780327, 5932120408, 6085863845, 6239010625, 6391560734,
  6543514156, 6694870873, 6845630865, 6995794110, 7145360582, 7294330255, 7442703100, 7590479085, 7737658175, 7884240332,
  8030225516, 8175613684, 8320404789, 8464598781, 8608195606, 8751195208, 8893597525, 9035402492, 9176610040, 9317220096,
  9457232581, 9596647413, 9735464504, 9873683760, 10011305083, 10148328369, 10284753507, 10420580381, 10555808867, 10690438833,
  10824470142, 10957902647, 11090736192, 11222970613, 11354605754, 11485641469, 11616077620, 11745914080, 11875150734, 12003787476,
  12131824206, 12259260834, 12386097277, 12512333459, 12637969313, 12763004778, 12887439800, 13011274333, 13134508338, 13257141782,
  13379174639, 13500606890, 13621438520, 13741669523, 13861299897, 13980329646, 14098758781, 14216587317, 14333815275, 14450442682,
  14566469571, 14681895979, 14796721949, 14910947527, 15024572765, 15137597720, 15250022451, 15361847024, 15473071506, 15583695969,
  15693720490, 15803145148, 15911970026, 16020195211, 16127820792, 16234846862, 16341273518, 16447100858, 16552328984, 16656958000,
  16760988012, 16864419132, 16967251471, 17069485142, 17171120259, 17272156940, 17372595304, 17472435471, 17571677563, 17670321703,
  17768368015, 17865816624, 17962667656, 18058921238, 18154577498, 18249636564, 18344098565, 18437963629, 18531231885, 18623903462,
  18715978489, 18807457094, 18898339404, 18988625547, 19078315650, 19167409838, 19255908237, 19343810970, 19431118160, 19517829929,
  19603946395, 19689467677, 19774393891, 19858725151, 19942461569, 20025603258, 20108150334, 20190102911, 20271461098, 20352225002,
  20432394727, 20511970372, 20590952033, 20669339803, 20747133772, 20824334027, 20900940651, 20976953720, 21052373307, 21127199479,
  21201432298, 21275071822, 21348118102, 21420571184, 21492431108, 21563697908, 21634371612, 21704452242, 21773939812, 21842834331,
  21911135802, 21978844222, 22045959579, 22112481854, 22178411020, 22243747041, 22308489874, 22372639467, 22436195758, 22499158678,
  22561528146, 22623304073, 22684486359, 22745074896, 22805069562, 22864470228, 22923276753, 22981488983, 23039106754, 23096129888,
  23152558196, 23208391475, 23263629509, 23318272069, 23372318912, 23425769779, 23478624398, 23530882480, 23582543720, 23633607799,
  23684074378, 23733943102, 23783213597, 23831885472, 23879958314, 23927431692, 23974305154, 24020578226, 24066250411, 24111321190,
  24155790019, 24199656329, 24242919523, 24285578979, 24327634043, 24369084034, 24409928237, 24450165906, 24489796259, 24528818478,
  24567231704, 24605035039, 24642227541, 24678808220, 24714776038, 24750129903, 24784868665, 24818991112, 24852495964, 24885381864,
  24917647374, 24949290961, 24980310984, 25010705673, 25040476426, 25069624625, 25098151632, 25126059151, 25153349037, 25180022581,
  25206081055, 25231525690, 25256357722, 25280578370, 25304188834, 25327190297, 25349583898, 25371370783, 25392552080, 25413128899,
  25433102331, 25452473424, 25471243181, 25489412638, 25506982869, 25523954820, 25540329392, 25556107577, 25571290322, 25585878581,
  25599873432, 25613275735, 25626086305, 25638305966, 25649935580, 25660975934, 25671427796, 25681291914, 25690569018, 25699259819,
  25707365038, 25714885378, 25721821491, 25728174011, 25733943584, 25739130834, 25743736430, 25747760958, 25751204890, 25754068741,
  25756353006, 25758058708, 25759185844, 25759734881, 25759706267, 25759100427, 25757917767, 25756158672, 25753823505, 25750912610,
  25747426274, 25743364798, 25738728461, 25733517520, 25727732211, 25721372748, 25714439287, 25706931997, 25698851025, 25690196495,
  25680968509, 25671167107, 25660792344, 25649844252, 25638322838, 25626228086, 25613559955, 25600318379, 25586503268, 25572114466,
  25557151833, 25541615202, 25525504380, 25508819149, 25491559263, 25473724963, 25455316888, 25436334613, 25416777771, 25396645880,
  25375938427, 25354654960, 25332794906, 25310357662, 25287343149, 25263750697, 25239579603, 25214829133, 25189498518, 25163586955,
  25137093609, 25110017707, 25082358341, 25054114566, 25025285400, 24995869928, 24965867091, 24935275790, 24904094994, 24872323522,
  24839960487, 24807004733, 24773454945, 24739309764, 24704567784, 24669227551, 24633287686, 24596746635, 24559602795, 24521854510,
  24483500070, 24444537840, 24404965997, 24364782659, 24323985883, 24282573864, 24240544638, 24197895870, 24154625475, 24110731226,
  24066210691, 24021061604, 23975281361, 23928867578, 23881817451, 23834128317, 23785797359, 23736821655, 23687198206, 23636923890,
  23585995453, 23534409549, 23482162713, 23429251358, 23375671778, 23321420100, 23266492449, 23210884649, 23154592363, 23097611081,
  23039936111, 22981562564, 22922485348, 22862699143, 22802198396, 22740977297, 22679029826, 22616349577, 22552929821, 22488763473,
  22423843059, 22358160677, 22291707950, 22224475974, 22156455276, 22087635669, 22018006198, 21947555021, 21876269248, 21804134757,
  21731135905, 21657255182, 21582472678, 21506764438, 21430670128, 21354188018, 21277316366, 21200115012, 21122611202, 21044710515,
  20966411148, 20887707012, 20808600532, 20729089849, 20649173083, 20568848333, 20488109292, 20406958411, 20325393730, 20243413266,
  20161015018, 20078192441, 19994938904, 19911261451, 19827167207, 19742635562, 19657659657, 19572256040, 19486417818, 19400147531,
  19313466869, 19226340056, 19138759948, 19050729036, 18962254749, 18873324881, 18783937002, 18694088643, 18603777327, 18513000535,
  18421760820, 18330055634, 18237877223, 18145222931, 18052095346, 17958491779, 17864420150, 17769867078, 17674813575, 17579267581,
  17483226212, 17386780160, 17289755122, 17192231381, 17094205923, 16995675691, 16896637588, 16797088472, 16697025158, 16596444416,
  16495337069, 16393705700, 16291546938, 16188857362, 16085633502, 15981871834, 15877562593, 15772708347, 15667305411, 15561350056,
  15454838470, 15347760326, 15240118180, 15131908063, 15023125916, 14913767626, 14803829013, 14693305830, 14582193755, 14470481470,
  14358171443, 14245259131, 14131739910, 14017609075, 13902861840, 13787581105, 13671835242, 13555442908, 13438413709, 13320727361,
  13202378357, 13083376478, 12963700630, 12843345013, 12722398737, 12600760603, 12478424423, 12355383913, 12231632630, 12107164009,
  11981971366, 11856064990, 11729420711, 11602031399, 11473889729, 11345006247, 11215355263, 11084928978, 10953738091, 10821755654,
  10689030849, 10555516807, 10421185261, 10286027195, 10150033319, 10013194124, 9875520708, 9736982147, 9597568146, 9457268150,
  9316071265, 9173988787, 9030986686, 8887053090, 8742175794, 8596376522, 8449626105, 8301859142, 8153116161, 8003370668,
  7852585528, 7700786576, 7547913629, 7394002086, 7238977525, 7082861120, 6925624050, 6767245462, 6607709414, 6446991598,
  6285066501, 6121915187, 5957513981, 5791838340, 5624864493, 5456560081, 5286921014, 5115891904, 4943440861, 4769534261,
  4594136298, 4417208700, 4238711602, 4058601356, 3876832434, 3693355384, 3508128634, 3321080181, 3132148067, 2941265085,
  2748357509, 2553344413, 2356137096, 2156636672, 1954737189, 1750307075, 1543204769, 1333267400, 1120304360, 904091695,
  684355597, 460760705, 232879391, 0]

private def c172_m0 : List Nat :=
[0, 173672959, 346754595, 519244934, 691144001, 862451822, 1033168421, 1203293823, 1372828053, 1541771136,
  1710123096, 1877883956, 2045053740, 2211632470, 2377620169, 2543016860, 2707822563, 2872037299, 3035661088, 3198693949,
  3361135901, 3522986962, 3684247148, 3844916475, 4004994957, 4164482609, 4323379442, 4481685468, 4639400697, 4796525138,
  4953058797, 5109001681, 5264353793, 5419115136, 5573285710, 5726865514, 5879854546, 6032252800, 6184060269, 6335276944,
  6485902814, 6635937864, 6785382078, 6934235437, 7082497920, 7230169502, 7377250156, 7523739851, 7669638554, 7814946228,
  7959662833, 8103788325, 8247322656, 8390265775, 8532617626, 8674378149, 8815547281, 8956124952, 9096111088, 9235505611,
  9374308437, 9512519476, 9650138632, 9787165804, 9923600884, 10059443757, 10194694301, 10329352386, 10463417874, 10596890619,
  10729770464, 10862057263, 10993750877, 11124851176, 11255358039, 11385271355, 11514591024, 11643316953, 11771449058, 11898987261,
  12025931493, 12152281691, 12278037800, 12403199771, 12527767562, 12651741138, 12775120470, 12897905536, 13020096320, 13141692811,
  13262695005, 13383102902, 13502916510, 13622135842, 13740760915, 13858791751, 13976228378, 14093070830, 14209319145, 14324973367,
  14440033543, 14554499726, 14668371972, 14781650341, 14894334898, 15006425710, 15117922850, 15228826393, 15339136418, 15448853007,
  15557976245, 15666506220, 15774443024, 15881786751, 15988537499, 16094695368, 16200260459, 16305232877, 16409612728, 16513400123,
  16616595173, 16719197991, 16821208691, 16922627388, 17023454200, 17123689245, 17223332644, 17322384517, 17420844987, 17518714176,
  17615992207, 17712679205, 17808775294, 17904280599, 17999195245, 18093519357, 18187253060, 18280396479, 18372949738, 18464912962,
  18556286273, 18647069794, 18737263647, 18826867953, 18915882831, 19004308400, 19092144777, 19179392078, 19266050416, 19352119904,
  19437600651, 19522492766, 19606796355, 19690511524, 19773638382, 19856177036, 19938127589, 20019490141, 20100264788, 20180451623,
  20260050734, 20339062207, 20417486125, 20495322567, 20572571607, 20649233315, 20725307756, 20800794989, 20875695069, 20950008045,
  21023733960, 21096872852, 21169424753, 21241389689, 21312767680, 21383558739, 21453762873, 21523380082, 21592410361, 21660853698,
  21728710073, 21795979458, 21862661818, 21928757109, 21994265279, 22059186267, 22123520004, 22187266410, 22250425398, 22312996869,
  22374980716, 22436376821, 22497185056, 22557405282, 22617037349, 22676081096, 22734536350, 22792402925, 22849680624, 22906369236,
  22962468537, 23017978290, 23072898243, 23127228130, 23180967671, 23234116570, 23286674515, 23338641178, 23390016213, 23440799258,
  23490989933, 23540587838, 23589592555, 23638003645, 23685820649, 23733043088, 23779670459, 23825702236, 23871137869, 23915976783,
  23960218377, 24003862022, 24046907060, 24089352805, 24131198538, 24172443509, 24213086931, 24253127983, 24292565804, 24331399492,
  24369628102, 24407250643, 24444266076, 24480673307, 24516471186, 24551658501, 24586233973, 24620196247, 24653543887, 24686275363,
  24718389040, 24749883152, 24780759067, 24811018134, 24840661686, 24869691035, 24898107836, 24925913892, 24953110446, 24979698724,
  25005679909, 25031055192, 25055825745, 25079992723, 25103557263, 25126520459, 25148883413, 25170647209, 25191812913, 25212381573,
  25232354194, 25251731735, 25270515191, 25288705594, 25306303848, 25323310813, 25339727440, 25355554634, 25370793310, 25385444504,
  25399509038, 25412987687, 25425881236, 25438190510, 25449916256, 25461059205, 25471620067, 25481599535, 25490998284, 25499816998,
  25508056343, 25515716936, 25522799375, 25529304270, 25535232211, 25540583832, 25545359684, 25549560205, 25553185876, 25556237160,
  25558715044, 25560619494, 25561950946, 25562709814, 25562896492, 25562511354, 25561554753, 25560027023, 25557928476, 25555259368,
  25552019971, 25548210533, 25543831283, 25538882427, 25533364151, 25527276581, 25520619858, 25513394102, 25505599409, 25497235853,
  25488303447, 25478802219, 25468732175, 25458093295, 25446885538, 25435108836, 25422763099, 25409848212, 25396363993, 25382310278,
  25367686876, 25352493571, 25336730120, 25320396254, 25303492188, 25286018532, 25267974840, 25249360723, 25230175677, 25210419169,
  25190090725, 25169189752, 25147715627, 25125668248, 25103046925, 25079850937, 25056079530, 25031731917, 25006807277, 24981304756,
  24955223564, 24928562775, 24901321427, 24873498522, 24845093128, 24816104169, 24786530530, 24756371165, 24725624878, 24694290765,
  24662367655, 24629854219, 24596749085, 24563050833, 24528757996, 24493869182, 24458382825, 24422297310, 24385610969, 24348322081,
  24310429000, 24271929893, 24232822867, 24193105969, 24152777386, 24111835144, 24070276900, 24028100561, 23985303892, 23941884456,
  23897839978, 23853167849, 23807865680, 23761930662, 23715360127, 23668151254, 23620301118, 23571806717, 23522664927, 23472872492,
  23422426066, 23371322185, 23319557261, 23267127590, 23214029301, 23160258522, 23105811081, 23050682644, 22994868709, 22938364590,
  22881165407, 22823266076, 22764661289, 22705345503, 22645312922, 22584557540, 22523072968, 22460852495, 22397889056, 22334175200,
  22269703049, 22204464254, 22138449940, 22071650669, 22004056291, 21935655892, 21866437676, 21796388807, 21725495221, 21653741344,
  21581109742, 21507580598, 21433130071, 21358295180, 21283074219, 21207465457, 21131467154, 21055139149, 20978508688, 20901481350,
  20824055331, 20746224544, 20667991413, 20589354079, 20510310662, 20430859261, 20350993569, 20270716037, 20190024704, 20108917589,
  20027392690, 19945443461, 19863063273, 19780259168, 19697038273, 19613379977, 19529277421, 19444747152, 19359782279, 19274385341,
  19188578027, 19102324562, 19015617802, 18928460239, 18840859300, 18752802780, 18664288249, 18575313239, 18485875272, 18395971828,
  18305605462, 18214773624, 18123468561, 18031687617, 17939433380, 17846703161, 17753504881, 17659825157, 17565645003, 17470972357,
  17375804336, 17280231633, 17184079944, 17087429552, 16990277442, 16892620559, 16794455804, 16695780036, 16596590070, 16496882677,
  16396648678, 16295890658, 16194605245, 16092789018, 15990438507, 15887550188, 15784114295, 15680133398, 15575603811, 15470521805,
  15364883567, 15258678772, 15151909975, 15044573207, 14936664408, 14828179466, 14719114202, 14609464367, 14499225641, 14388386705,
  14276950027, 14164911064, 14052265192, 13939007706, 13825133819, 13710726432, 13595853918, 13480334933, 13364179083, 13247366083,
  13129890427, 13011761897, 12892959397, 12773477128, 12653404200, 12532639414, 12411176582, 12289009421, 12166131486, 12042536214,
  11918216920, 11793183893, 11667412963, 11540896999, 11413628677, 11285618543, 11156840908, 11027287972, 10896970434, 10765861346,
  10634009890, 10501369197, 10367911000, 10233626282, 10098505754, 9962539908, 9825739841, 9688074629, 9549533977, 9410107330,
  9269783794, 9128574664, 8986445912, 8843385665, 8699381717, 8554455793, 8408578724, 8261685109, 8113815476, 7964943332,
  7815031540, 7664105937, 7512106339, 7359068145, 7204916933, 7049673877, 6893310156, 6735804917, 6577142217, 6417297749,
  6256246000, 6093968034, 5930440176, 5765637884, 5599537386, 5432106322, 5263340603, 5093184842, 4921607148, 4748573897,
  4574049283, 4397995034, 4220371284, 4041134386, 3860238812, 3677635111, 3493281710, 3307106605, 3119047840, 2929038207,
  2737003980, 2542864233, 2346530265, 2147903189, 1946877055, 1743320290, 1537091332, 1328027311, 1115937619, 900598303,
  681735553, 459014009, 232006043, 0]

private def c172_out : List Nat :=
[0, 173669416, 346747522, 519234343, 691129905, 862434233, 1033147352, 1203269287, 1372800063, 1541739704,
  1710088234, 1877845678, 2045012059, 2211587399, 2377571722, 2542965049, 2707767401, 2871978800, 3035599265, 3198628816,
  3361067472, 3522915250, 3684172166, 3844838237, 4004913477, 4164397900, 4323291519, 4481594344, 4639306386, 4796427654,
  4952958154, 5108897893, 5264246874, 5419005100, 5573172572, 5726749289, 5879735247, 6032130442, 6183934867, 6335148512,
  6485771366, 6635803415, 6785244643, 6934095030, 7082354556, 7230023196, 7377100922, 7523587704, 7669483509, 7814788300,
  7959502037, 8103624676, 8247156169, 8390096465, 8532445508, 8674203239, 8815369593, 8955944502, 9095927891, 9235319682,
  9374119791, 9512328129, 9649944600, 9786969102, 9923401527, 10059241761, 10194489681, 10329145158, 10463208054, 10596678222,
  10729555506, 10861839760, 10993530845, 11124628631, 11255132996, 11385043830, 11514361032, 11643084510, 11771214180, 11898749965,
  12025691794, 12152039605, 12277793343, 12402952959, 12527518411, 12651489664, 12774866690, 12897649465, 13019837974, 13141432206,
  13262432157, 13382837828, 13502649226, 13621866364, 13740489259, 13858517933, 13975952415, 14092792737, 14209038939, 14324691064,
  14439749160, 14554213278, 14668083475, 14781359812, 14894042353, 15006131166, 15117626323, 15228527899, 15338835973, 15448550627,
  15557671947, 15666200020, 15774134939, 15881476797, 15988225692, 16094381724, 16199944995, 16304915609, 16409293672, 16513079296,
  16616272591, 16718873670, 16820882647, 16922299637, 17023124758, 17123358129, 17222999870, 17322050101, 17420508945, 17518376524,
  17615652962, 17712338383, 17808432911, 17903936672, 17998849790, 18093172390, 18186904597, 18280046536, 18372598331, 18464560106,
  18555931985, 18646714090, 18736906543, 18826509465, 18915522975, 19003947192, 19091782234, 19179028215, 19265685250, 19351753450,
  19437232925, 19522123784, 19606426132, 19690140076, 19773265726, 19855803187, 19937752563, 20019113954, 20099887456, 20180073161,
  20259671159, 20338681534, 20417104370, 20494939745, 20572187735, 20648848408, 20724921830, 20800408060, 20875307152, 20949619155,
  21023344113, 21096482064, 21169033039, 21240997065, 21312374161, 21383164341, 21453367611, 21522983971, 21592013416, 21660455934,
  21728311506, 21795580103, 21862261690, 21928356223, 21993863651, 22058783912, 22123116937, 22186862647, 22250020953, 22312591758,
  22374574954, 22435970423, 22496778036, 22556997655, 22616629131, 22675672302, 22734126994, 22791993023, 22849270190, 22905958285,
  22962057083, 23017566348, 23072485828, 23126815257, 23180554355, 23233702825, 23286260355, 23338226618, 23389601268, 23440383942,
  23490574260, 23540171823, 23589176212, 23637586988, 23685403693, 23732625847, 23779252947, 23825284468, 23870719859, 23915558545,
  23959799925, 24003443370, 24046488223, 24088933797, 24130779373, 24172024200, 24212667493, 24252708430, 24292146149, 24330979749,
  24369208285, 24406830766, 24443846152, 24480253350, 24516051210, 24551238520, 24585814000, 24619776296, 24653123972, 24685855498,
  24717969238, 24749463426, 24780339431, 24810598601, 24840242269, 24869271748, 24897688692, 24925494903, 24952691626, 24979280085,
  25005261464, 25030636953, 25055407725, 25079574935, 25103139720, 25126103173, 25148466396, 25170230473, 25191396471, 25211965437,
  25231938375, 25251316246, 25270100044, 25288290800, 25305889419, 25322896760, 25339313775, 25355141369, 25370380457, 25385032074,
  25399097042, 25412576137, 25425470143, 25437779885, 25449506111, 25460649550, 25471210913, 25481190894, 25490590165, 25499409412,
  25507649301, 25515310449, 25522393454, 25528898925, 25534827453, 25540179671, 25544956130, 25549157268, 25552783567, 25555835489,
  25558314021, 25560219130, 25561551250, 25562310796, 25562498162, 25562113722, 25561157829, 25559630816, 25557532996, 25554864625,
  25551625974, 25547817292, 25543438807, 25538490726, 25532973234, 25526886457, 25520230537, 25513005592, 25505211719, 25496848992,
  25487917425, 25478417045, 25468347857, 25457709843, 25446502960, 25434727141, 25422382296, 25409468309, 25395984999, 25381932201,
  25367309725, 25352117354, 25336354846, 25320021931, 25303118824, 25285646136, 25267603420, 25248990287, 25229806233, 25210050725,
  25189723289, 25168823333, 25147350232, 25125303885, 25102683602, 25079488661, 25055718309, 25031371759, 25006448190, 24980946747,
  24954866641, 24928206945, 24900966698, 24873144901, 24844740622, 24815752786, 24786180277, 24756022050, 24725276908, 24693943947,
  24662021996, 24629509727, 24596405766, 24562708694, 24528417044, 24493529424, 24458044268, 24421959961, 24385274835, 24347987168,
  24310095315, 24271597442, 24232491657, 24192776008, 24152448679, 24111507698, 24069950722, 24027775657, 23984980269, 23941562120,
  23897518936, 23852848107, 23807547243, 23761613537, 23715044320, 23667836771, 23619987965, 23571494901, 23522354454, 23472563368,
  23422118297, 23371015777, 23319252220, 23266823922, 23213727011, 23159957616, 23105511565, 23050384524, 22994571990, 22938069278,
  22880871508, 22822973595, 22764370232, 22705055876, 22645024730, 22584270789, 22522787663, 22460568641, 22397606659, 22333894265,
  22269423581, 22204186259, 22138173423, 22071375635, 22003782745, 21935383840, 21866167123, 21796119758, 21725227681, 21653475317,
  21580845234, 21507317614, 21432868616, 21358035254, 21282815822, 21207208589, 21131211815, 21054885339, 20978256407, 20901230598,
  20823806108, 20745976850, 20667745248, 20589109443, 20510067554, 20430617682, 20350753519, 20270477516, 20189787712, 20108682126,
  20027158756, 19945211056, 19862832397, 19780029821, 19696810455, 19613153688, 19529052661, 19444523921, 19359560577, 19274165168,
  19188359383, 19102107447, 19015402216, 18928246182, 18840646772, 18752591781, 18664078779, 18575105298, 18485668860, 18395766945,
  18305402108, 18214571799, 18123268265, 18031488850, 17939236142, 17846507452, 17753310701, 17659632506, 17565453881, 17470782764,
  17375616272, 17280045098, 17183894938, 17087246075, 16990095494, 16892440140, 16794276914, 16695602675, 16596414238, 16496708374,
  16396475904, 16295719413, 16194435529, 16092620831, 15990271848, 15887385058, 15783950694, 15679971326, 15575443268, 15470362791,
  15364726082, 15258522816, 15151755548, 15044420309, 14936513039, 14828029626, 14718965891, 14609317585, 14499080388, 14388242981,
  14276807832, 14164770398, 14052126055, 13938870098, 13824997740, 13710591882, 13595720897, 13480203441, 13364049120, 13247237649,
  13129763522, 13011636521, 12892835550, 12773354810, 12653283411, 12532520154, 12411058851, 12288893219, 12166016813, 12042423070,
  11918105305, 11793073807, 11667304406, 11540789971, 11413523178, 11285514573, 11156738467, 11027187060, 10896871051, 10765763491,
  10633913564, 10501274400, 10367817732, 10233534543, 10098415544, 9962451227, 9825652689, 9687989006, 9549449883, 9410024765,
  9269702758, 9128495157, 8986367934, 8843309216, 8699306797, 8554382402, 8408506862, 8261614776, 8113746672, 7964876057,
  7814965794, 7664041720, 7512043651, 7359006986, 7204857303, 7049615776, 6893253584, 6735749874, 6577088703, 6417245764,
  6256195544, 6093919107, 5930392778, 5765592015, 5599493046, 5432063511, 5263299321, 5093145089, 4921568924, 4748537202,
  4574014117, 4397961396, 4220339175, 4041103806, 3860209761, 3677607589, 3493255717, 3307082141, 3119024905, 2929016801,
  2736984103, 2542845885, 2346513446, 2147887899, 1946863294, 1743308058, 1537080629, 1328018137, 1115929974, 900592187,
  681730966, 459010951, 232004514, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 583 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 453 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100599489 101379330 1000000 tailC_130_1024 453 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 306286540593 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    306286540593 * 779841 ^ 100 ≤ 5 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 583, (runPrimalTours 583 130 1024 100 (gsInitList180 583)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 583) (b := 130) (epsP := 1024) (s_sub_b := 453) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100599489) (bp := 101379330) (p := 779841) (q := 1000000)
    (D := 1000000000) (A := 306286540593) (B := 5) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 583 169 44000 2 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 414) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 583 170 44000 4 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 413) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 583 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 412) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 583 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 411) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 583 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 411) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 583 172 44000 20 c171_out = c172_out := by
  have ha0 : runPrimalTours 583 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 583 172 44000 20 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 583 172 44000 t c171_out) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 583 172 44000 14 6 c171_out).trans
        ((congrArg (runPrimalTours 583 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 583 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 583 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 173669218 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 583 W14_D_FIN W14_EPS_172 (runCone 583 w14OuterCone c172_out) = 173669218 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 173669218 D24 (1769286 * 1769286) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 583 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 583 583 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 583 583 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 583, (gsSchedUQ24_180 583 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 583 w14OuterStages = (runPrimalTours 583 172 W14_EPS_172 20 (runPrimalTours 583 171 W14_EPS_172 4 (runPrimalTours 583 170 W14_EPS_172 4 (runPrimalTours 583 169 W14_EPS_172 2 (runPrimalTours 583 130 W14_EPS_PRE 100 (gsInitList180 583)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 583 w14OuterStages = (runPrimalTours 583 172 44000 20 (runPrimalTours 583 171 44000 4 (runPrimalTours 583 170 44000 4 (runPrimalTours 583 169 44000 2 (runPrimalTours 583 130 1024 100 (gsInitList180 583)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 583, (runPrimalTours 583 169 44000 2 (runPrimalTours 583 130 1024 100 (gsInitList180 583))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h_stage0_le r hr
  have h2 : ∀ r ≤ 583, (runPrimalTours 583 170 44000 4 (runPrimalTours 583 169 44000 2 (runPrimalTours 583 130 1024 100 (gsInitList180 583)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr
  have h3 : ∀ r ≤ 583, (runPrimalTours 583 171 44000 4 (runPrimalTours 583 170 44000 4 (runPrimalTours 583 169 44000 2 (runPrimalTours 583 130 1024 100 (gsInitList180 583))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 583 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 583) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 583) (le_refl 583)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 583) (le_refl 583)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 173669218 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 583 W14_D_FIN W14_EPS_172
            (runCone 583 w14OuterCone (gsSchedUQ24_180 583 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 583 W14_D_FIN W14_EPS_172 (runCone 583 w14OuterCone c172_out) := hmono_n
      _ = 173669218 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((173669218 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1769286 * 1769286 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
