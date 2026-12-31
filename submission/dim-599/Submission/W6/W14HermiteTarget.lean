import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 599` Hermite Multiplier (`gamma = 2034782 / 10000 = 203.478200`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x3 -> 170x5 -> 171x3 -> 172x19` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `178360478` (`gamma_exact = 203.477710 <= 203.478200`).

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
def W14_GAMMA_NUM : Nat := 2034782
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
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
[0, 1510481024, 3015910272, 4516287744, 6011613440, 7501887360, 8987109504, 10467279872, 11942398464, 13412465280,
  14877480320, 16337443584, 17792355072, 19242214784, 20687022720, 22126778880, 23561483264, 24991135872, 26415736704, 27835285760,
  29249783040, 30659228544, 32063622272, 33462964224, 34857254400, 36246492800, 37630679424, 39009814272, 40383897344, 41752928640,
  43116908160, 44475835904, 45829711872, 47178536064, 48522308480, 49861029120, 51194697984, 52523315072, 53846880384, 55165393920,
  56478855680, 57787265664, 59090623872, 60388930304, 61682184960, 62970387840, 64253538944, 65531638272, 66804685824, 68072681600,
  69335625600, 70593517824, 71846358272, 73094146944, 74336883840, 75574568960, 76807202304, 78034783872, 79257313664, 80474791680,
  81687217920, 82894592384, 84096915072, 85294185984, 86486405120, 87673572480, 88855688064, 90032751872, 91204763904, 92371724160,
  93533632640, 94690489344, 95842294272, 96989047424, 98130748800, 99267398400, 100398996224, 101525542272, 102647036544, 103763479040,
  104874869760, 105981208704, 107082495872, 108178731264, 109269914880, 110356046720, 111437126784, 112513155072, 113584131584, 114650056320,
  115710929280, 116766750464, 117817519872, 118863237504, 119903903360, 120939517440, 121970079744, 122995590272, 124016049024, 125031456000,
  126041811200, 127047114624, 128047366272, 129042566144, 130032714240, 131017810560, 131997855104, 132972847872, 133942788864, 134907678080,
  135867515520, 136822301184, 137772035072, 138716717184, 139656347520, 140590926080, 141520452864, 142444927872, 143364351104, 144278722560,
  145188042240, 146092310144, 146991526272, 147885690624, 148774803200, 149658864000, 150537873024, 151411830272, 152280735744, 153144589440,
  154003391360, 154857141504, 155705839872, 156549486464, 157388081280, 158221624320, 159050115584, 159873555072, 160691942784, 161505278720,
  162313562880, 163116795264, 163914975872, 164708104704, 165496181760, 166279207040, 167057180544, 167830102272, 168597972224, 169360790400,
  170118556800, 170871271424, 171618934272, 172361545344, 173099104640, 173831612160, 174559067904, 175281471872, 175998824064, 176711124480,
  177418373120, 178120569984, 178817715072, 179509808384, 180196849920, 180878839680, 181555777664, 182227663872, 182894498304, 183556280960,
  184213011840, 184864690944, 185511318272, 186152893824, 186789417600, 187420889600, 188047309824, 188668678272, 189284994944, 189896259840,
  190502472960, 191103634304, 191699743872, 192290801664, 192876807680, 193457761920, 194033664384, 194604515072, 195170313984, 195731061120,
  196286756480, 196837400064, 197382991872, 197923531904, 198459020160, 198989456640, 199514841344, 200035174272, 200550455424, 201060684800,
  201565862400, 202065988224, 202561062272, 203051084544, 203536055040, 204015973760, 204490840704, 204960655872, 205425419264, 205885130880,
  206339790720, 206789398784, 207233955072, 207673459584, 208107912320, 208537313280, 208961662464, 209380959872, 209795205504, 210204399360,
  210608541440, 211007631744, 211401670272, 211790657024, 212174592000, 212553475200, 212927306624, 213296086272, 213659814144, 214018490240,
  214372114560, 214720687104, 215064207872, 215402676864, 215736094080, 216064459520, 216387773184, 216706035072, 217019245184, 217327403520,
  217630510080, 217928564864, 218221567872, 218509519104, 218792418560, 219070266240, 219343062144, 219610806272, 219873498624, 220131139200,
  220383728000, 220631265024, 220873750272, 221111183744, 221343565440, 221570895360, 221793173504, 222010399872, 222222574464, 222429697280,
  222631768320, 222828787584, 223020755072, 223207670784, 223389534720, 223566346880, 223738107264, 223904815872, 224066472704, 224223077760,
  224374631040, 224521132544, 224662582272, 224798980224, 224930326400, 225056620800, 225177863424, 225294054272, 225405193344, 225511280640,
  225612316160, 225708299904, 225799231872, 225885112064, 225965940480, 226041717120, 226112441984, 226178115072, 226238736384, 226294305920,
  226344823680, 226390289664, 226430703872, 226466066304, 226496376960, 226521635840, 226541842944, 226556998272, 226567101824, 226572153600,
  226572153600, 226567101824, 226556998272, 226541842944, 226521635840, 226496376960, 226466066304, 226430703872, 226390289664, 226344823680,
  226294305920, 226238736384, 226178115072, 226112441984, 226041717120, 225965940480, 225885112064, 225799231872, 225708299904, 225612316160,
  225511280640, 225405193344, 225294054272, 225177863424, 225056620800, 224930326400, 224798980224, 224662582272, 224521132544, 224374631040,
  224223077760, 224066472704, 223904815872, 223738107264, 223566346880, 223389534720, 223207670784, 223020755072, 222828787584, 222631768320,
  222429697280, 222222574464, 222010399872, 221793173504, 221570895360, 221343565440, 221111183744, 220873750272, 220631265024, 220383728000,
  220131139200, 219873498624, 219610806272, 219343062144, 219070266240, 218792418560, 218509519104, 218221567872, 217928564864, 217630510080,
  217327403520, 217019245184, 216706035072, 216387773184, 216064459520, 215736094080, 215402676864, 215064207872, 214720687104, 214372114560,
  214018490240, 213659814144, 213296086272, 212927306624, 212553475200, 212174592000, 211790657024, 211401670272, 211007631744, 210608541440,
  210204399360, 209795205504, 209380959872, 208961662464, 208537313280, 208107912320, 207673459584, 207233955072, 206789398784, 206339790720,
  205885130880, 205425419264, 204960655872, 204490840704, 204015973760, 203536055040, 203051084544, 202561062272, 202065988224, 201565862400,
  201060684800, 200550455424, 200035174272, 199514841344, 198989456640, 198459020160, 197923531904, 197382991872, 196837400064, 196286756480,
  195731061120, 195170313984, 194604515072, 194033664384, 193457761920, 192876807680, 192290801664, 191699743872, 191103634304, 190502472960,
  189896259840, 189284994944, 188668678272, 188047309824, 187420889600, 186789417600, 186152893824, 185511318272, 184864690944, 184213011840,
  183556280960, 182894498304, 182227663872, 181555777664, 180878839680, 180196849920, 179509808384, 178817715072, 178120569984, 177418373120,
  176711124480, 175998824064, 175281471872, 174559067904, 173831612160, 173099104640, 172361545344, 171618934272, 170871271424, 170118556800,
  169360790400, 168597972224, 167830102272, 167057180544, 166279207040, 165496181760, 164708104704, 163914975872, 163116795264, 162313562880,
  161505278720, 160691942784, 159873555072, 159050115584, 158221624320, 157388081280, 156549486464, 155705839872, 154857141504, 154003391360,
  153144589440, 152280735744, 151411830272, 150537873024, 149658864000, 148774803200, 147885690624, 146991526272, 146092310144, 145188042240,
  144278722560, 143364351104, 142444927872, 141520452864, 140590926080, 139656347520, 138716717184, 137772035072, 136822301184, 135867515520,
  134907678080, 133942788864, 132972847872, 131997855104, 131017810560, 130032714240, 129042566144, 128047366272, 127047114624, 126041811200,
  125031456000, 124016049024, 122995590272, 121970079744, 120939517440, 119903903360, 118863237504, 117817519872, 116766750464, 115710929280,
  114650056320, 113584131584, 112513155072, 111437126784, 110356046720, 109269914880, 108178731264, 107082495872, 105981208704, 104874869760,
  103763479040, 102647036544, 101525542272, 100398996224, 99267398400, 98130748800, 96989047424, 95842294272, 94690489344, 93533632640,
  92371724160, 91204763904, 90032751872, 88855688064, 87673572480, 86486405120, 85294185984, 84096915072, 82894592384, 81687217920,
  80474791680, 79257313664, 78034783872, 76807202304, 75574568960, 74336883840, 73094146944, 71846358272, 70593517824, 69335625600,
  68072681600, 66804685824, 65531638272, 64253538944, 62970387840, 61682184960, 60388930304, 59090623872, 57787265664, 56478855680,
  55165393920, 53846880384, 52523315072, 51194697984, 49861029120, 48522308480, 47178536064, 45829711872, 44475835904, 43116908160,
  41752928640, 40383897344, 39009814272, 37630679424, 36246492800, 34857254400, 33462964224, 32063622272, 30659228544, 29249783040,
  27835285760, 26415736704, 24991135872, 23561483264, 22126778880, 20687022720, 19242214784, 17792355072, 16337443584, 14877480320,
  13412465280, 11942398464, 10467279872, 8987109504, 7501887360, 6011613440, 4516287744, 3015910272, 1510481024, 0]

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
[0, 216084839, 431450113, 646095820, 860021957, 1073228523, 1285715515, 1497482932, 1708530772, 1918859033,
  2128467714, 2337356815, 2545526334, 2752976271, 2959706626, 3165717398, 3371008588, 3575580196, 3779432223, 3982564669,
  4184977536, 4386670825, 4587644538, 4787898677, 4987433245, 5186248243, 5384343675, 5581719544, 5778375853, 5974312605,
  6169529805, 6364027457, 6557805566, 6750864136, 6943203172, 7134822680, 7325722665, 7515903133, 7705364089, 7894105541,
  8082127494, 8269429956, 8456012933, 8641876432, 8827020461, 9011445027, 9195150138, 9378135801, 9560402025, 9741948817,
  9922776185, 10102884137, 10282272682, 10460941827, 10638891580, 10816121950, 10992632944, 11168424571, 11343496838, 11517849752,
  11691483321, 11864397553, 12036592454, 12208068030, 12378824288, 12548861234, 12718178873, 12886777210, 13054656249, 13221815994,
  13388256448, 13553977614, 13718979493, 13883262087, 14046825395, 14209669416, 14371794148, 14533199588, 14693885731, 14853852572,
  15013100103, 15171628316, 15329437201, 15486526745, 15642896935, 15798547756, 15953479191, 16107691223, 16261183833, 16413957002,
  16566010710, 16717344935, 16867959656, 17017854852, 17167030500, 17315486577, 17463223062, 17610239931, 17756537163, 17902114735,
  18046972625, 18191110812, 18334529275, 18477227993, 18619206946, 18760466115, 18901005481, 19040825026, 19179924733, 19318304587,
  19455964572, 19592904674, 19729124881, 19864625180, 19999405561, 20133466014, 20266806531, 20399427105, 20531327730, 20662508402,
  20792969118, 20922709876, 21051730676, 21180031519, 21307612407, 21434473344, 21560614336, 21686035391, 21810736517, 21934717724,
  22057979023, 22180520428, 22302341954, 22423443616, 22543825433, 22663487423, 22782429607, 22900652007, 23018154646, 23134937549,
  23251000741, 23366344250, 23480968103, 23594872331, 23708056963, 23820522032, 23932267570, 24043293610, 24153600187, 24263187337,
  24372055095, 24480203498, 24587632584, 24694342391, 24800332957, 24905604322, 25010156525, 25113989605, 25217103602, 25319498557,
  25421174509, 25522131498, 25622369563, 25721888744, 25820689080, 25918770609, 26016133369, 26112777397, 26208702730, 26303909402,
  26398397448, 26492166901, 26585217792, 26677550151, 26769164006, 26860059384, 26950236310, 27039694806, 27128434892, 27216456586,
  27303759902, 27390344853, 27476211449, 27561359695, 27645789594, 27729501144, 27812494341, 27894769176, 27976325636, 28057163702,
  28137283353, 28216684560, 28295367290, 28373331505, 28450577159, 28527104202, 28602912576, 28678002216, 28752373050, 28826024997,
  28898957970, 28971171872, 29042666596, 29113442026, 29183498036, 29252834489, 29321451236, 29389348115, 29456524952, 29522981559,
  29588717731, 29653733248, 29718027871, 29781601380, 29844453574, 29906584268, 29967993293, 30028680497, 30088645743, 30147888915,
  30206409908, 30264208631, 30321285008, 30377638977, 30433270489, 30488179509, 30542366015, 30595829997, 30648571457, 30700590408,
  30751886876, 30802460896, 30852312516, 30901441792, 30949848790, 30997533586, 31044496266, 31090736923, 31136255659, 31181052584,
  31225127815, 31268481477, 31311113702, 31353024628, 31394214400, 31434683169, 31474431090, 31513458324, 31551765037, 31589351399,
  31626217585, 31662363772, 31697790142, 31732496884, 31766484201, 31799752295, 31832301372, 31864131637, 31895243296, 31925636555,
  31955311621, 31984268698, 32012507996, 32040029723, 32066834085, 32092921285, 32118291524, 32142945000, 32166881908, 32190102439,
  32212606780, 32234395114, 32255467619, 32275824469, 32295465832, 32314391870, 32332602739, 32350098589, 32366879566, 32382945810,
  32398297451, 32412934612, 32426857406, 32440065937, 32452560301, 32464340582, 32475406855, 32485759183, 32495397617, 32504322197,
  32512532951, 32520029894, 32526813025, 32532882333, 32538237793, 32542879361, 32546806980, 32550020576, 32552520056, 32554305313,
  32555376218, 32555732627, 32555374373, 32554301270, 32552513111, 32550009667, 32546790687, 32542855895, 32538204991, 32532837649,
  32526753517, 32519952216, 32512433337, 32504196442, 32495241064, 32485566702, 32475172822, 32464058856, 32452224196, 32439668199,
  32426390179, 32412389410, 32397665121, 32382216494, 32366042664, 32349142714, 32331515673, 32313160513, 32294076145, 32274261414,
  32253715099, 32232435903, 32210422452, 32187673287, 32164186856, 32139961508, 32114995483, 32089286898, 32062833737, 32035633830,
  32007684833, 31978984192, 31949534029, 31919336512, 31888393689, 31856707447, 31824279718, 31791112398, 31757208066, 31722567940,
  31687193847, 31651087576, 31614250879, 31576685471, 31538393030, 31499375195, 31459633569, 31419169672, 31377985031, 31336081137,
  31293459443, 31250121363, 31206068273, 31161301465, 31115822240, 31069631860, 31022731550, 30975122494, 30926805790, 30877782546,
  30828053832, 30777620677, 30726484071, 30674644965, 30622104269, 30568862854, 30514921496, 30460280985, 30404942070, 30348905458,
  30292171815, 30234741765, 30176616565, 30117797987, 30058286397, 29998082230, 29937185763, 29875597227, 29813316928, 29750345007,
  29686681560, 29622327366, 29557282421, 29491546673, 29425120022, 29358002320, 29290193369, 29221692921, 29152500810, 29082616685,
  29012040142, 28940770725, 28868808063, 28796151589, 28722800681, 28648754805, 28574013223, 28498575580, 28422441166, 28345609057,
  28268078267, 28189847748, 28110916384, 28031283156, 27950946813, 27869906036, 27788159434, 27705705544, 27622543000, 27538670185,
  27454085405, 27368786883, 27282773025, 27196042023, 27108591581, 27020419733, 26931524324, 26841902930, 26751553344, 26660472915,
  26568659283, 26476109534, 26382820941, 26288790576, 26194015372, 26098492165, 26002217627, 25905188261, 25807400451, 25708850426,
  25609534257, 25509447863, 25408586944, 25306947204, 25204523953, 25101312293, 24997307105, 24892503036, 24786894478, 24680475561,
  24573240126, 24465181712, 24356293527, 24246568513, 24135999113, 24024577354, 23912294808, 23799142546, 23685111087, 23570190343,
  23454369546, 23337637197, 23219980879, 23101387186, 22981841567, 22861328126, 22739829376, 22617325876, 22493795781, 22369214182,
  22243551381, 22117412932, 21990806757, 21863719477, 21736132107, 21608052590, 21479478044, 21350499165, 21220941652, 21090885791,
  20960328571, 20829266939, 20697697799, 20565618013, 20433024400, 20299913733, 20166276838, 20032116302, 19897428756, 19762210784,
  19626458918, 19490169638, 19353333183, 19215952125, 19078022782, 18939541429, 18800504258, 18660900947, 18520734055, 18379999618,
  18238693580, 18096811833, 17954350202, 17811304444, 17667670242, 17523436282, 17378605038, 17233171971, 17087132462, 16940481811,
  16793215237, 16645415646, 16497151416, 16348241208, 16198694635, 16048491418, 15897626057, 15746108339, 15593917176, 15441046774,
  15287586251, 15133434413, 14978585081, 14823031978, 14666768666, 14509788590, 14352085072, 14193668410, 14034514442, 13874616046,
  13713965906, 13552574576, 13390416377, 13227483519, 13063786710, 12899299011, 12734069616, 12568051666, 12401216906, 12233556330,
  12065060660, 11895720400, 11725546660, 11554508529, 11382595725, 11209797708, 11036103597, 10861524704, 10686027014, 10509598672,
  10332227489, 10153935207, 9974692676, 9794434513, 9613201266, 9430966463, 9247692989, 9063406703, 8878047445, 8691650639,
  8504141889, 8315542397, 8125823371, 7934963989, 7742948340, 7549752151, 7355349945, 7159722824, 6962847154, 6764698436,
  6565252945, 6364478370, 6162370675, 5958874529, 5753958103, 5547587838, 5339728001, 5130340397, 4919385247, 4706818995,
  4492596216, 4276667571, 4058991614, 3839496481, 3618120373, 3394796263, 3169450628, 2942002779, 2712364290, 2480436601,
  2246114150, 2009265843, 1769750716, 1527406665, 1282044106, 1033440517, 781324238, 525363490, 265137808, 0]

private def eVec130 : List Nat :=
[0, 7330431, 14642812, 21936977, 29212761, 36469999, 43708526, 50928180, 58128800, 65310223,
  72472290, 79614842, 86737720, 93840769, 100923830, 107986749, 115029373, 122051546, 129053118, 136033937,
  142993852, 149932714, 156850375, 163746686, 170621502, 177474678, 184306068, 191115529, 197902918, 204668095,
  211410918, 218131248, 224828947, 231503876, 238155899, 244784882, 251390688, 257973185, 264532239, 271067720,
  277579497, 284067440, 290531421, 296971312, 303386986, 309778319, 316145185, 322487461, 328805024, 335097753,
  341365527, 347608227, 353825735, 360017932, 366184703, 372325931, 378441503, 384531304, 390595223, 396633148,
  402644968, 408630575, 414589859, 420522713, 426429031, 432308707, 438161637, 443987718, 449786846, 455558922,
  461303843, 467021511, 472711827, 478374695, 484010016, 489617697, 495197643, 500749759, 506273954, 511770137,
  517238216, 522678102, 528089707, 533472944, 538827725, 544153965, 549451580, 554720486, 559960601, 565171842,
  570354131, 575507386, 580631531, 585726487, 590792177, 595828528, 600835464, 605812912, 610760800, 615679057,
  620567613, 625426398, 630255345, 635054388, 639823459, 644562494, 649271429, 653950203, 658598752, 663217017,
  667804938, 672362456, 676889515, 681386057, 685852028, 690287373, 694692040, 699065975, 703409128, 707721450,
  712002890, 716253402, 720472938, 724661453, 728818901, 732945240, 737040426, 741104418, 745137176, 749138659,
  753108830, 757047650, 760955084, 764831096, 768675652, 772488717, 776270261, 780020252, 783738658, 787425452,
  791080604, 794704087, 798295876, 801855944, 805384267, 808880822, 812345587, 815778540, 819179661, 822548930,
  825886329, 829191840, 832465447, 835707134, 838916886, 842094690, 845240533, 848354403, 851436289, 854486180,
  857504069, 860489947, 863443805, 866365639, 869255443, 872113212, 874938942, 877732630, 880494275, 883223876,
  885921431, 888586943, 891220413, 893821842, 896391235, 898928594, 901433926, 903907236, 906348530, 908757816,
  911135102, 913480397, 915793711, 918075054, 920324438, 922541876, 924727379, 926880961, 929002638, 931092425,
  933150337, 935176391, 937170605, 939132997, 941063586, 942962392, 944829436, 946664737, 948468319, 950240205,
  951980416, 953688977, 955365914, 957011250, 958625013, 960207230, 961757926, 963277131, 964764873, 966221181,
  967646086, 969039618, 970401809, 971732690, 973032297, 974300663, 975537827, 976743825, 977918698, 979062484,
  980175227, 981256969, 982307753, 983327626, 984316633, 985274822, 986202241, 987098939, 987964969, 988800380,
  989605227, 990379562, 991123440, 991836918, 992520051, 993172897, 993795514, 994387963, 994950303, 995482594,
  995984900, 996457283, 996899806, 997312534, 997695532, 998048865, 998372600, 998666806, 998931549, 999166898,
  999372924, 999549695, 999697284, 999815760, 999905197, 999965667, 999997244, 1000000000, 999974011, 999919351,
  999836097, 999724324, 999584108, 999415527, 999218659, 998993581, 998740372, 998459111, 998149878, 997812752,
  997447814, 997055144, 996634824, 996186935, 995711560, 995208779, 994678677, 994121335, 993536838, 992925269,
  992286712, 991621252, 990928972, 990209958, 989464295, 988692069, 987893364, 987068268, 986216866, 985339244,
  984435490, 983505691, 982549932, 981568303, 980560889, 979527779, 978469061, 977384822, 976275152, 975140137,
  973979867, 972794431, 971583916, 970348413, 969088009, 967802794, 966492857, 965158288, 963799176, 962415609,
  961007679, 959575474, 958119085, 956638600, 955134110, 953605704, 952053473, 950477506, 948877893, 947254724,
  945608090, 943938079, 942244782, 940528290, 938788691, 937026076, 935240535, 933432158, 931601035, 929747255,
  927870908, 925972085, 924050874, 922107366, 920141650, 918153816, 916143953, 914112151, 912058499, 909983086,
  907886002, 905767336, 903627253, 901465919, 899283496, 897080148, 894856034, 892611316, 890346151, 888060697,
  885755109, 883429543, 881084152, 878719088, 876334504, 873930549, 871507372, 869065122, 866603944, 864123984,
  861625388, 859108297, 856572856, 854019203, 851447481, 848857827, 846250380, 843625277, 840982653, 838322643,
  835645380, 832950999, 830239630, 827511403, 824766450, 822004897, 819226874, 816432506, 813621920, 810795240,
  807952590, 805094092, 802219870, 799330043, 796424731, 793504055, 790568131, 787617078, 784651011, 781670047,
  778674299, 775663882, 772638908, 769599490, 766545738, 763477762, 760395673, 757299578, 754189586, 751065803,
  747928335, 744777288, 741612766, 738434873, 735243711, 732039383, 728821990, 725591632, 722348410, 719092422,
  715823766, 712542539, 709248840, 705942762, 702624403, 699293855, 695951213, 692596570, 689230019, 685851650,
  682461555, 679059824, 675646546, 672221810, 668785705, 665338318, 661879735, 658410043, 654929328, 651437673,
  647935163, 644421882, 640897913, 637363337, 633818237, 630262693, 626696785, 623120594, 619534198, 615937676,
  612331106, 608714565, 605088130, 601451877, 597805881, 594150218, 590484961, 586810185, 583125963, 579432367,
  575729470, 572017342, 568296056, 564565682, 560826289, 557077946, 553320724, 549554689, 545779910, 541996454,
  538204388, 534403778, 530594689, 526777188, 522951338, 519117204, 515274850, 511424338, 507565732, 503699094,
  499824486, 495949878, 492075270, 488200662, 484326054, 480451446, 476576838, 472702230, 468827622, 464953014,
  461078406, 457203798, 453329190, 449454582, 445579974, 441705366, 437830758, 433956150, 430081542, 426206934,
  422332326, 418457718, 414583110, 410708502, 406833894, 402959286, 399084678, 395210070, 391335462, 387460854,
  383586246, 379711638, 375837030, 371962422, 368087814, 364213206, 360338598, 356463990, 352589382, 348714774,
  344840166, 340965558, 337090950, 333216342, 329341734, 325467126, 321592518, 317717910, 313843302, 309968694,
  306094086, 302219478, 298344870, 294470262, 290595654, 286721046, 282846438, 278971830, 275097222, 271222614,
  267348006, 263473398, 259598790, 255724182, 251849574, 247974966, 244100358, 240225750, 236351142, 232476534,
  228601926, 224727318, 220852710, 216978102, 213103494, 209228886, 205354277, 201479668, 197605059, 193730450,
  189855841, 185981232, 182106623, 178232014, 174357405, 170482796, 166608187, 162733578, 158858969, 154984360,
  151109751, 147235142, 143360533, 139485924, 135611315, 131736706, 127862097, 123987488, 120112879, 116238270,
  112363661, 108489052, 104614443, 100739834, 96865225, 92990616, 89116007, 85241398, 81366789, 77492180,
  73617571, 69742962, 65868353, 61993744, 58119135, 54244526, 50369917, 46495308, 42620699, 38746090,
  34871481, 30996872, 27122263, 23247654, 19373045, 15498436, 11623827, 7749218, 3874609, 0]

private def u130 : List Nat :=
[0, 216084840, 431450114, 646095821, 860021958, 1073228524, 1285715516, 1497482934, 1708530774, 1918859035,
  2128467716, 2337356817, 2545526336, 2752976273, 2959706629, 3165717401, 3371008591, 3575580199, 3779432226, 3982564672,
  4184977539, 4386670828, 4587644542, 4787898681, 4987433249, 5186248247, 5384343679, 5581719548, 5778375857, 5974312610,
  6169529810, 6364027462, 6557805571, 6750864141, 6943203177, 7134822685, 7325722671, 7515903139, 7705364095, 7894105547,
  8082127500, 8269429962, 8456012939, 8641876438, 8827020468, 9011445034, 9195150145, 9378135808, 9560402032, 9741948824,
  9922776192, 10102884144, 10282272690, 10460941835, 10638891588, 10816121958, 10992632952, 11168424579, 11343496846, 11517849760,
  11691483330, 11864397562, 12036592463, 12208068039, 12378824297, 12548861243, 12718178882, 12886777219, 13054656258, 13221816004,
  13388256458, 13553977624, 13718979503, 13883262097, 14046825405, 14209669426, 14371794158, 14533199599, 14693885742, 14853852583,
  15013100114, 15171628327, 15329437212, 15486526756, 15642896946, 15798547767, 15953479202, 16107691235, 16261183845, 16413957014,
  16566010722, 16717344947, 16867959668, 17017854864, 17167030512, 17315486589, 17463223075, 17610239944, 17756537176, 17902114748,
  18046972638, 18191110825, 18334529288, 18477228006, 18619206959, 18760466128, 18901005494, 19040825040, 19179924747, 19318304601,
  19455964586, 19592904688, 19729124895, 19864625194, 19999405575, 20133466028, 20266806545, 20399427119, 20531327745, 20662508417,
  20792969133, 20922709891, 21051730691, 21180031534, 21307612422, 21434473359, 21560614351, 21686035406, 21810736532, 21934717739,
  22057979039, 22180520444, 22302341970, 22423443632, 22543825449, 22663487439, 22782429623, 22900652023, 23018154662, 23134937565,
  23251000757, 23366344266, 23480968119, 23594872348, 23708056980, 23820522049, 23932267587, 24043293627, 24153600204, 24263187354,
  24372055112, 24480203515, 24587632601, 24694342408, 24800332974, 24905604339, 25010156542, 25113989622, 25217103620, 25319498575,
  25421174527, 25522131516, 25622369581, 25721888762, 25820689098, 25918770627, 26016133387, 26112777415, 26208702748, 26303909420,
  26398397466, 26492166919, 26585217810, 26677550169, 26769164024, 26860059402, 26950236329, 27039694825, 27128434911, 27216456605,
  27303759921, 27390344872, 27476211468, 27561359714, 27645789613, 27729501163, 27812494360, 27894769195, 27976325655, 28057163721,
  28137283372, 28216684579, 28295367309, 28373331524, 28450577178, 28527104221, 28602912595, 28678002235, 28752373069, 28826025017,
  28898957990, 28971171892, 29042666616, 29113442046, 29183498056, 29252834509, 29321451256, 29389348135, 29456524972, 29522981579,
  29588717751, 29653733268, 29718027891, 29781601400, 29844453594, 29906584288, 29967993313, 30028680517, 30088645763, 30147888935,
  30206409928, 30264208651, 30321285028, 30377638997, 30433270509, 30488179529, 30542366035, 30595830017, 30648571477, 30700590428,
  30751886896, 30802460916, 30852312536, 30901441812, 30949848810, 30997533606, 31044496286, 31090736943, 31136255679, 31181052604,
  31225127835, 31268481497, 31311113722, 31353024648, 31394214420, 31434683189, 31474431110, 31513458344, 31551765057, 31589351419,
  31626217605, 31662363792, 31697790162, 31732496904, 31766484221, 31799752315, 31832301392, 31864131657, 31895243316, 31925636575,
  31955311641, 31984268718, 32012508016, 32040029743, 32066834105, 32092921305, 32118291544, 32142945020, 32166881928, 32190102459,
  32212606800, 32234395134, 32255467639, 32275824489, 32295465852, 32314391890, 32332602759, 32350098609, 32366879586, 32382945830,
  32398297471, 32412934632, 32426857426, 32440065957, 32452560321, 32464340602, 32475406875, 32485759203, 32495397637, 32504322217,
  32512532971, 32520029914, 32526813045, 32532882353, 32538237813, 32542879381, 32546807000, 32550020596, 32552520076, 32554305333,
  32555376238, 32555732647, 32555374393, 32554301290, 32552513131, 32550009687, 32546790707, 32542855915, 32538205011, 32532837669,
  32526753537, 32519952236, 32512433357, 32504196462, 32495241084, 32485566722, 32475172842, 32464058876, 32452224215, 32439668218,
  32426390198, 32412389429, 32397665140, 32382216513, 32366042683, 32349142733, 32331515692, 32313160532, 32294076164, 32274261433,
  32253715118, 32232435922, 32210422471, 32187673306, 32164186875, 32139961527, 32114995502, 32089286917, 32062833756, 32035633849,
  32007684852, 31978984211, 31949534048, 31919336531, 31888393707, 31856707465, 31824279736, 31791112416, 31757208084, 31722567958,
  31687193865, 31651087594, 31614250897, 31576685489, 31538393048, 31499375213, 31459633587, 31419169690, 31377985049, 31336081155,
  31293459461, 31250121381, 31206068291, 31161301483, 31115822258, 31069631877, 31022731567, 30975122511, 30926805807, 30877782563,
  30828053849, 30777620694, 30726484088, 30674644982, 30622104286, 30568862871, 30514921513, 30460281002, 30404942087, 30348905475,
  30292171832, 30234741782, 30176616582, 30117798003, 30058286413, 29998082246, 29937185779, 29875597243, 29813316944, 29750345023,
  29686681576, 29622327382, 29557282437, 29491546689, 29425120038, 29358002336, 29290193385, 29221692937, 29152500826, 29082616701,
  29012040157, 28940770740, 28868808078, 28796151604, 28722800696, 28648754820, 28574013238, 28498575595, 28422441181, 28345609072,
  28268078282, 28189847763, 28110916399, 28031283171, 27950946828, 27869906050, 27788159448, 27705705558, 27622543014, 27538670199,
  27454085419, 27368786897, 27282773039, 27196042037, 27108591595, 27020419747, 26931524338, 26841902944, 26751553358, 26660472929,
  26568659296, 26476109547, 26382820954, 26288790589, 26194015385, 26098492178, 26002217640, 25905188274, 25807400464, 25708850439,
  25609534270, 25509447876, 25408586957, 25306947217, 25204523965, 25101312305, 24997307117, 24892503048, 24786894490, 24680475573,
  24573240138, 24465181724, 24356293539, 24246568525, 24135999125, 24024577366, 23912294820, 23799142557, 23685111098, 23570190354,
  23454369557, 23337637208, 23219980890, 23101387197, 22981841578, 22861328137, 22739829387, 22617325887, 22493795792, 22369214193,
  22243551391, 22117412942, 21990806767, 21863719487, 21736132117, 21608052600, 21479478054, 21350499175, 21220941662, 21090885801,
  20960328581, 20829266949, 20697697809, 20565618022, 20433024409, 20299913742, 20166276847, 20032116311, 19897428765, 19762210793,
  19626458927, 19490169647, 19353333192, 19215952134, 19078022791, 18939541438, 18800504266, 18660900955, 18520734063, 18379999626,
  18238693588, 18096811841, 17954350210, 17811304452, 17667670250, 17523436290, 17378605046, 17233171979, 17087132470, 16940481818,
  16793215244, 16645415653, 16497151423, 16348241215, 16198694642, 16048491425, 15897626064, 15746108346, 15593917183, 15441046781,
  15287586258, 15133434420, 14978585087, 14823031984, 14666768672, 14509788596, 14352085078, 14193668416, 14034514448, 13874616052,
  13713965912, 13552574582, 13390416383, 13227483525, 13063786716, 12899299016, 12734069621, 12568051671, 12401216911, 12233556335,
  12065060665, 11895720405, 11725546665, 11554508534, 11382595730, 11209797713, 11036103602, 10861524709, 10686027018, 10509598676,
  10332227493, 10153935211, 9974692680, 9794434517, 9613201270, 9430966467, 9247692993, 9063406707, 8878047449, 8691650643,
  8504141893, 8315542400, 8125823374, 7934963992, 7742948343, 7549752154, 7355349948, 7159722827, 6962847157, 6764698439,
  6565252948, 6364478373, 6162370678, 5958874532, 5753958105, 5547587840, 5339728003, 5130340399, 4919385249, 4706818997,
  4492596218, 4276667573, 4058991616, 3839496483, 3618120375, 3394796265, 3169450630, 2942002780, 2712364291, 2480436602,
  2246114151, 2009265844, 1769750717, 1527406666, 1282044107, 1033440518, 781324239, 525363491, 265137809, 0]

private def c169_out : List Nat :=
[0, 194535071, 388433995, 581696488, 774322266, 966311047, 1157662551, 1348376498, 1538452611, 1727890613,
  1916690230, 2104851187, 2292373213, 2479256036, 2665499388, 2851103000, 3036066606, 3220389940, 3404072739, 3587114740,
  3769515683, 3951275308, 4132393356, 4312869571, 4492703697, 4671895480, 4850444666, 5028351004, 5205614243, 5382234134,
  5558210429, 5733542882, 5908231246, 6082275277, 6255674731, 6428429366, 6600538940, 6772003213, 6942821946, 7112994900,
  7282521838, 7451402522, 7619636717, 7787224188, 7954164701, 8120458022, 8286103918, 8451102156, 8615452504, 8779154731,
  8942208606, 9104613899, 9266370379, 9427477816, 9587935980, 9747744641, 9906903570, 10065412537, 10223271312, 10380479665,
  10537037366, 10692944185, 10848199890, 11002804250, 11156757033, 11310058007, 11462706938, 11614703591, 11766047731, 11916739122,
  12066777526, 12216162704, 12364894415, 12512972418, 12660396469, 12807166322, 12953281729, 13098742441, 13243548206, 13387698769,
  13531193873, 13674033258, 13816216660, 13957743813, 14098614447, 14238828287, 14378385056, 14517284472, 14655526248, 14793110092,
  14930035707, 15066302789, 15201911030, 15336860113, 15471149716, 15604779507, 15737749168, 15870058396, 16001706905, 16132694421,
  16263020683, 16392685441, 16521688457, 16650029506, 16777708374, 16904724859, 17031078769, 17156769924, 17281798154, 17406163300,
  17529865214, 17652903757, 17775278801, 17896990227, 18018037926, 18138421799, 18258141756, 18377197715, 18495589604, 18613317360,
  18730380929, 18846780265, 18962515332, 19077586100, 19191992547, 19305734659, 19418812430, 19531225861, 19642974959, 19754059739,
  19864480223, 19974236439, 20083328421, 20191756210, 20299519854, 20406619405, 20513054922, 20618826470, 20723934120, 20828377946,
  20932158028, 21035274455, 21137727316, 21239516707, 21340642727, 21441105479, 21540905072, 21640041618, 21738515232, 21836326035,
  21933474149, 22029959701, 22125782820, 22220943639, 22315442294, 22409278923, 22502453667, 22594966669, 22686818074, 22778008030,
  22868536687, 22958404196, 23047610709, 23136156381, 23224041367, 23311265823, 23397829908, 23483733779, 23568977595, 23653561516,
  23737485701, 23820750310, 23903355502, 23985301436, 24066588272, 24147216171, 24227185299, 24306495822, 24385147902, 24463141702,
  24540477381, 24617155098, 24693175008, 24768537264, 24843242019, 24917289424, 24990679627, 25063412771, 25135488996, 25206908439,
  25277671233, 25347777507, 25417227385, 25486020988, 25554158430, 25621639823, 25688465273, 25754634880, 25820148739, 25885006939,
  25949209566, 26012756700, 26075648413, 26137884772, 26199465836, 26260391657, 26320662279, 26380277740, 26439238068, 26497543284,
  26555193400, 26612188419, 26668528335, 26724213133, 26779242787, 26833617263, 26887336517, 26940400492, 26992809122, 27044562328,
  27095660019, 27146102092, 27195888432, 27245018911, 27293493387, 27341311703, 27388473689, 27434979160, 27480827915, 27526019738,
  27570554395, 27614431635, 27657651191, 27700212775, 27742116081, 27783360784, 27823946538, 27863872976, 27903139708, 27941746322,
  27979692381, 28016977422, 28053600957, 28089562470, 28124861415, 28159497218, 28193469272, 28226776937, 28259419539, 28291396365,
  28322706664, 28353349644, 28383324468, 28412630251, 28441266060, 28469230907, 28496523746, 28523143466, 28549088888, 28574358757,
  28598951733, 28622866379, 28646101151, 28668654370, 28690527764, 28711723405, 28732243513, 28752089737, 28771263706, 28789767002,
  28807601214, 28824767908, 28841268632, 28857104912, 28872278228, 28886790066, 28900641892, 28913835151, 28926371267, 28938251618,
  28949477535, 28960050381, 28969971555, 28979242324, 28987863908, 28995837618, 29003164716, 29009846471, 29015884273, 29021279293,
  29026032652, 29030145480, 29033618943, 29036454128, 29038652103, 29040213913, 29041140582, 29041433115, 29041092525, 29040119804,
  29038515892, 29036281708, 29033418181, 29029926219, 29025806770, 29021060699, 29015688752, 29009691719, 29003070367, 28995825996,
  28987958866, 28979469711, 28970359244, 28960628153, 28950277106, 28939306748, 28927717701, 28915510563, 28902685876, 28889244194,
  28875186047, 28860511941, 28845222360, 28829317763, 28812798550, 28795665132, 28777917897, 28759557208, 28740583404, 28720996760,
  28700797566, 28679986085, 28658562555, 28636527189, 28613880173, 28590621668, 28566751807, 28542270656, 28517178296, 28491474779,
  28465160130, 28438234346, 28410697397, 28382549742, 28353792242, 28324424680, 28294446898, 28263858618, 28232659532, 28200849391,
  28168427822, 28135394421, 28101749313, 28067492024, 28032622046, 27997138837, 27961041820, 27924330382, 27887003874, 27849061713,
  27810503175, 27771327499, 27731533885, 27691121599, 27650089762, 27608437451, 27566163814, 27523267843, 27479748829, 27435605788,
  27390837575, 27345442998, 27299420819, 27252769749, 27205488573, 27157575900, 27109030287, 27059850236, 27010034195, 26959580686,
  26908488040, 26856754527, 26804378356, 26751357873, 26697691263, 26643376334, 26588411147, 26532793617, 26476521453, 26419592530,
  26362004379, 26303754755, 26244840986, 26185260541, 26125010734, 26064088771, 26002491781, 25940216765, 25877260591, 25813620034,
  25749291748, 25684272261, 25618557982, 25552145149, 25485029997, 25417208458, 25348676297, 25279429106, 25209462292, 25138771062,
  25067350415, 24995195122, 24922299716, 24848658468, 24774265439, 24699114298, 24623198384, 24546510680, 24469043772, 24390789812,
  24311740474, 24231886895, 24151219639, 24069728546, 23987402680, 23904230204, 23820198224, 23735292598, 23649497646, 23562795798,
  23475167056, 23386587331, 23297618065, 23208319096, 23118717671, 23028719369, 22938322387, 22847520636, 22756316541, 22664708243,
  22572693862, 22480271497, 22387434841, 22294186345, 22200524049, 22106445970, 22011950107, 21917029915, 21821678763, 21725903695,
  21629711837, 21533082577, 21436009057, 21338507825, 21240571988, 21142204086, 21043425809, 20944201381, 20844523658, 20744395131,
  20643823229, 20542795746, 20441310252, 20339364278, 20236955347, 20134080940, 20030743610, 19926940809, 19822664783, 19717912876,
  19612687676, 19506986494, 19400817251, 19294166564, 19187015446, 19079371837, 18971232853, 18862689186, 18753566533, 18643945177,
  18533822104, 18423194257, 18312058539, 18200411808, 18088250879, 17975572522, 17862367560, 17748638576, 17634382199, 17519595008,
  17404273533, 17288414250, 17172007394, 17055055533, 16937554982, 16819502012, 16700892811, 16581717052, 16461977291, 16341669559,
  16220789797, 16099333892, 15977297664, 15854676866, 15731467176, 15607657276, 15483249634, 15358239707, 15232622871, 15106394421,
  14979549571, 14852171221, 14724327744, 14595837795, 14466710981, 14336927018, 14206480399, 14075380905, 13943607442, 13811154210,
  13678110319, 13544374570, 13409940775, 13274802650, 13138953752, 13002387516, 12865097258, 12727093267, 12588351373, 12448864446,
  12308625161, 12167644064, 12025895465, 11883371565, 11740083063, 11596003011, 11451180591, 11305568934, 11159139773, 11011884092,
  10863792601, 10714855792, 10565084762, 10414448586, 10262936970, 10110539359, 9957244859, 9803064766, 9647965050, 9491933839,
  9334958928, 9177062041, 9018214009, 8858349431, 8697508835, 8535665727, 8372782972, 8208886405, 8043915843, 7877906685,
  7710784509, 7542570489, 7373235804, 7202759601, 7031125938, 6858310507, 6684287795, 6509038866, 6332540045, 6154766789,
  5975695328, 5795293301, 5613556619, 5430429894, 5245881236, 5059877021, 4872381443, 4683356230, 4492761517, 4300553656,
  4106687119, 3911112454, 3713788089, 3514642021, 3313612292, 3110631695, 2905626504, 2698515793, 2489210861, 2277612822,
  2063615724, 1847087995, 1627888074, 1405853090, 1180792435, 952482155, 720648442, 484955935, 244977006, 0]

private def c170_out : List Nat :=
[0, 181864888, 363126309, 543784243, 723838671, 903289575, 1082136938, 1260380743, 1438020975, 1615057619,
  1791490660, 1967320086, 2142545884, 2317168042, 2491186549, 2664601394, 2837412568, 3009620061, 3181223865, 3352223971,
  3522620371, 3692413058, 3861602026, 4030187267, 4198168776, 4365546547, 4532320574, 4698490852, 4864057376, 5029020141,
  5193379142, 5357134374, 5520285833, 5682833513, 5844777410, 6006117519, 6166853835, 6326986353, 6486515067, 6645439971,
  6803761059, 6961478324, 7118591759, 7275101357, 7431007109, 7586309006, 7741007038, 7895101195, 8048591465, 8201477836,
  8353760295, 8505438827, 8656513417, 8806984048, 8956850702, 9106113360, 9254772000, 9402826600, 9550277136, 9697123583,
  9843365912, 9989004094, 10134038098, 10278467889, 10422293432, 10565514689, 10708131619, 10850144178, 10991552321, 11132355998,
  11272555158, 11412149746, 11551139704, 11689524971, 11827305481, 11964481166, 12101051953, 12237017765, 12372378521, 12507134136,
  12641284520, 12774829577, 12907769208, 13040103306, 13171831761, 13302954454, 13433471262, 13563382055, 13692686695, 13821385036,
  13949476925, 14076962200, 14203840690, 14330112232, 14455776674, 14580833875, 14705283706, 14829126047, 14952360787, 15074987822,
  15197007058, 15318418407, 15439221792, 15559417141, 15679004391, 15797983486, 15916354378, 16034117026, 16151271395, 16267817458,
  16383755195, 16499084591, 16613805639, 16727918337, 16841422689, 16954318706, 17066606405, 17178285807, 17289356942, 17399819843,
  17509674550, 17618921106, 17727559561, 17835589969, 17943012388, 18049826881, 18156033516, 18261632363, 18366623498, 18471007001,
  18574782955, 18677951447, 18780512567, 18882466410, 18983813073, 19084552657, 19184685265, 19284211003, 19383129980, 19481442311,
  19579148109, 19676247491, 19772740576, 19868627485, 19963908340, 20058583266, 20152652390, 20246115839, 20338973743, 20431226232,
  20522873438, 20613915493, 20704352531, 20794184687, 20883412095, 20972034890, 21060053209, 21147467186, 21234276958, 21320482661,
  21406084429, 21491082398, 21575476702, 21659267476, 21742454852, 21825038963, 21907019940, 21988397912, 22069173008, 22149345355,
  22228915079, 22307882302, 22386247147, 22464009736, 22541170195, 22617728646, 22693685210, 22769040004, 22843793141, 22917944731,
  22991494881, 23064443694, 23136791271, 23208537709, 23279683102, 23350227537, 23420171098, 23489513864, 23558255907, 23626397296,
  23693938094, 23760878358, 23827218139, 23892957483, 23958096430, 24022635012, 24086573256, 24149911182, 24212648804, 24274786131,
  24336323163, 24397259893, 24457596305, 24517332375, 24576468072, 24635003356, 24692938177, 24750272476, 24807006185, 24863139227,
  24918671514, 24973602948, 25027933421, 25081662814, 25134790998, 25187317831, 25239243160, 25290566819, 25341288630, 25391408402,
  25440925930, 25489840997, 25538153370, 25585862802, 25632969031, 25679471779, 25725370754, 25770665645, 25815356125, 25859441850,
  25902922456, 25945797561, 25988066764, 26029729643, 26070785755, 26111234637, 26151075802, 26190308740, 26228932915, 26266947767,
  26304352709, 26341147126, 26377330373, 26412901777, 26447860631, 26482206195, 26515937695, 26549054319, 26581555216, 26613439493,
  26644706213, 26675354392, 26705382996, 26734790937, 26763577069, 26791740183, 26819279000, 26846192166, 26872478243, 26898135697,
  26923162887, 26947558038, 26971322587, 26994457952, 27016965895, 27038848327, 27060106593, 27080742020, 27100755890, 27120149493,
  27138924100, 27157080963, 27174621316, 27191546349, 27207857259, 27223555223, 27238641402, 27253116937, 27266982924, 27280240413,
  27292890491, 27304934278, 27316372768, 27327206908, 27337437737, 27347066248, 27356093442, 27364520443, 27372348156, 27379577440,
  27386209164, 27392244234, 27397683481, 27402527715, 27406777727, 27410434290, 27413498156, 27415970089, 27417850833, 27419141081,
  27419841508, 27419952799, 27419475620, 27418410679, 27416758602, 27414519898, 27411695122, 27408284807, 27404290016, 27399710782,
  27394547610, 27388800982, 27382471362, 27375559192, 27368064892, 27359988863, 27351331482, 27342093071, 27332273966, 27321874480,
  27310894905, 27299335510, 27287196543, 27274478191, 27261180657, 27247304121, 27232848738, 27217814642, 27202201904, 27186010610,
  27169240823, 27151892580, 27133965895, 27115460757, 27096377131, 27076714954, 27056474100, 27035654456, 27014255884, 26992278220,
  26969721272, 26946584822, 26922869141, 26898574899, 26873701697, 26848249195, 26822216935, 26795604429, 26768411250, 26740636849,
  26712280646, 26683342589, 26653822031, 26623718293, 26593030662, 26561758391, 26529900700, 26497456774, 26464425862, 26430807077,
  26396599494, 26361802152, 26326414155, 26290434464, 26253861999, 26216695748, 26178934549, 26140577534, 26101623566, 26062071347,
  26021919534, 25981166738, 25939811522, 25897852522, 25855288200, 25812116968, 25768337184, 25723947152, 25678945252, 25633329674,
  25587098549, 25540249946, 25492782074, 25444692980, 25395980340, 25346642080, 25296675983, 25246079626, 25194850753, 25142986768,
  25090485297, 25037343542, 24983558848, 24929128404, 24874049294, 24818318525, 24761932979, 24704889406, 24647184464, 24588814690,
  24529776499, 24470066186, 24409679878, 24348613700, 24286863475, 24224424863, 24161293350, 24097464240, 24032932639, 23967693446,
  23901741335, 23835070742, 23767675846, 23699550615, 23630688630, 23561083143, 23490727053, 23419612866, 23347732655, 23275078020,
  23201640027, 23127409172, 23052375232, 22976527213, 22899853227, 22822340335, 22743974355, 22664739580, 22584618422, 22503590880,
  22421632885, 22339287090, 22256551754, 22173486716, 22090119221, 22006354849, 21922191797, 21837623976, 21752653811, 21667279443,
  21581498992, 21495310557, 21408707831, 21321693265, 21234264899, 21146420750, 21058158817, 20969472555, 20880355333, 20790814195,
  20700856267, 20610460937, 20519621347, 20428354045, 20336652138, 20244518166, 20151973819, 20058983321, 19965539528, 19871644931,
  19777306959, 19682513406, 19587261842, 19491549798, 19395374797, 19298734320, 19201630920, 19104062049, 19006019953, 18907501976,
  18808510706, 18709043454, 18609108141, 18508691384, 18407774196, 18306364517, 18204459463, 18102149726, 17999261003, 17895873577,
  17791984434, 17687590517, 17582688729, 17477275928, 17371348929, 17264904502, 17157933470, 17050438416, 16942415969, 16833862708,
  16724775163, 16615149810, 16504976884, 16394258953, 16282992332, 16171173292, 16058798021, 15945856192, 15832350361, 15718276559,
  15603630727, 15488408752, 15372606454, 15256219586, 15139243826, 15021667856, 14903494144, 14784718147, 14665335241, 14545340721,
  14424729801, 14303585381, 14181975834, 14059719815, 13936826931, 13813276898, 13689064209, 13564198645, 13438659112, 13312439810,
  13185629849, 13058128030, 12929928165, 12801023970, 12671409002, 12541076696, 12410020368, 12278250307, 12145742343, 12012489346,
  11878483991, 11743736824, 11608222155, 11471932185, 11334877613, 11197031491, 11058443001, 10919065274, 10778870043, 10637848292,
  10495990731, 10353287852, 10209750752, 10065348506, 9920070820, 9773907139, 9626846569, 9478900406, 9330034620, 9180237339,
  9029496358, 8877833401, 8725219299, 8571588651, 8416981985, 8261372807, 8104723982, 7947061345, 7788324713, 7628549485,
  7467661239, 7305681149, 7142580394, 6978338121, 6812938388, 6646356887, 6478568105, 6309553106, 6139288215, 5967748889,
  5794911358, 5620743261, 5445240509, 5268347714, 5090032986, 4910262701, 4729001053, 4546209770, 4361848987, 4175875056,
  3988242449, 3798901714, 3607811279, 3414899141, 3220103342, 3023356675, 2824585414, 2623708633, 2420637631, 2215273522,
  2007510354, 1797216555, 1584250564, 1368449510, 1149622785, 927546435, 701946652, 472488075, 238743076, 0]

private def c171_out : List Nat :=
[0, 179956128, 359315314, 538077561, 716242873, 893811255, 1070782712, 1247157250, 1422934875, 1598115594,
  1772699414, 1946686342, 2120076387, 2292869557, 2465065861, 2636665308, 2807667908, 2978073670, 3147882605, 3317094723,
  3485710034, 3653728549, 3821150278, 3987975233, 4154203424, 4319834861, 4484869556, 4649307519, 4813148760, 4976393290,
  5139041119, 5301092257, 5462546713, 5623404496, 5783665616, 5943330080, 6102397897, 6260869073, 6418743615, 6576021529,
  6732702821, 6888787495, 7044275554, 7199167001, 7353461838, 7507160065, 7660261682, 7812766687, 7964675078, 8115986850,
  8266701998, 8416820515, 8566342392, 8715267619, 8863596184, 9011328073, 9158463271, 9305001760, 9450943520, 9596288530,
  9741036766, 9885188201, 10028742806, 10171700550, 10314061398, 10455825314, 10596992257, 10737562184, 10877535049, 11016910803,
  11155689392, 11293870759, 11431454844, 11568441582, 11704830904, 11840622737, 11975817003, 12110413620, 12244412500, 12377813550,
  12510616672, 12642821762, 12774428709, 12905437397, 13035847702, 13165659494, 13294872634, 13423486976, 13551502365, 13678918636,
  13805735634, 13931953212, 14057571233, 14182589570, 14307008109, 14430826742, 14554045371, 14676663906, 14798682263, 14920100367,
  15040918151, 15161135554, 15280752523, 15399769011, 15518184979, 15636000395, 15753215233, 15869829473, 15985843102, 16101256112,
  16216068503, 16330280279, 16443891449, 16556902030, 16669312043, 16781121514, 16892330477, 17002938969, 17112947033, 17222354716,
  17331162069, 17439369149, 17546976016, 17653982735, 17760389374, 17866196005, 17971402704, 18076009551, 18180016629, 18283424025,
  18386231829, 18488440133, 18590049034, 18691058631, 18791469025, 18891280321, 18990492624, 19089106047, 19187120700, 19284536697,
  19381354153, 19477573185, 19573193911, 19668216452, 19762640930, 19856467468, 19949696191, 20042327223, 20134360691, 20225796722,
  20316635444, 20406876984, 20496521472, 20585569036, 20674019804, 20761873906, 20849131471, 20935792626, 21021857500, 21107326220,
  21192198913, 21276475705, 21360156720, 21443242083, 21525731916, 21607626341, 21688925477, 21769629442, 21849738352, 21929252322,
  22008171464, 22086495890, 22164225717, 22241361058, 22317902023, 22393848719, 22469201249, 22543959713, 22618124208, 22691694825,
  22764671655, 22837054785, 22908844297, 22980040269, 23050642773, 23120651876, 23190067640, 23258890123, 23327119376, 23394755445,
  23461798370, 23528248186, 23594104920, 23659368593, 23724039221, 23788116813, 23851601371, 23914492892, 23976791364, 24038496769,
  24099609079, 24160128258, 24220054264, 24279387044, 24338126537, 24396272672, 24453825370, 24510784541, 24567150086, 24622921896,
  24678099850, 24732683819, 24786673661, 24840069223, 24892870340, 24945076835, 24996688518, 25047705186, 25098126624, 25147952603,
  25197182878, 25245817192, 25293855272, 25341296830, 25388141561, 25434389145, 25480039244, 25525091502, 25569545546, 25613400984,
  25656657404, 25699314374, 25741371442, 25782828135, 25823683956, 25863938386, 25903590880, 25942640869, 25981087757, 26018930921,
  26056169708, 26092803436, 26128831391, 26164252826, 26199066960, 26233272973, 26266870009, 26299857168, 26332233508, 26363998040,
  26395149725, 26425687471, 26455610129, 26484916486, 26513605262, 26541675101, 26569124564, 26595952118, 26622156123, 26647734807,
  26672689570, 26697021793, 26720732838, 26743824409, 26766298361, 26788155984, 26809398551, 26830027292, 26850043444, 26869448226,
  26888242837, 26906428461, 26924006235, 26940977306, 26957342803, 26973103835, 26988261493, 27002816825, 27016770833, 27030124555,
  27042879063, 27055035304, 27066594178, 27077556678, 27087923749, 27097696347, 27106875548, 27115462214, 27123457159, 27130861207,
  27137675220, 27143899985, 27149536270, 27154584822, 27159046372, 27162921630, 27166211318, 27168916138, 27171036743, 27172573766,
  27173527853, 27173899629, 27173689762, 27172898838, 27171527328, 27169575748, 27167044593, 27163934885, 27160246623, 27155980273,
  27151136281, 27145715074, 27139717058, 27133142617, 27125992115, 27118265895, 27109964244, 27101087463, 27091635831, 27081609605,
  27071009021, 27059834293, 27048085577, 27035763042, 27022866834, 27009397078, 26995353876, 26980737267, 26965547307, 26949784027,
  26933447435, 26916537514, 26899054223, 26880997497, 26862367245, 26843163311, 26823385555, 26803033810, 26782107883, 26760607556,
  26738532583, 26715883205, 26692660061, 26668862725, 26644490831, 26619543896, 26594021408, 26567922914, 26541247842, 26513995588,
  26486166074, 26457758629, 26428772551, 26399207104, 26369061521, 26338334998, 26307026700, 26275135854, 26242661552, 26209602849,
  26175958763, 26141728379, 26106910637, 26071504439, 26035508754, 25998922401, 25961744492, 25923973872, 25885609225, 25846649193,
  25807092369, 25766937300, 25726182606, 25684826734, 25642868080, 25600304988, 25557135748, 25513358725, 25468972096, 25423973979,
  25378362431, 25332135647, 25285291664, 25237828145, 25189743006, 25141034020, 25091698755, 25041734945, 24991139985, 24939911492,
  24888046662, 24835542831, 24782397183, 24728606795, 24674168669, 24619079682, 24563336580, 24506936017, 24449874529, 24392148528,
  24333754309, 24274687998, 24214945720, 24154523299, 24093416398, 24031620507, 23969130934, 23905942790, 23842050983, 23777450193,
  23712134867, 23646099195, 23579337156, 23511842346, 23443608034, 23374627135, 23304892177, 23234395256, 23163127996, 23091081492,
  23018246271, 22944612147, 22870168165, 22794902482, 22718802209, 22641853223, 22564039882, 22485344675, 22405747692, 22325224978,
  22244316195, 22163019611, 22081333486, 21999317659, 21916999376, 21834284215, 21751170374, 21667651764, 21583730811, 21499405655,
  21414674415, 21329535192, 21243981677, 21158016322, 21071637167, 20984842229, 20897629507, 20809992456, 20721924445, 20633432518,
  20544523801, 20455177682, 20365387303, 20275169212, 20184516516, 20093431755, 20001936619, 19909995332, 19817600750, 19724755365,
  19631466604, 19537722262, 19443519909, 19348857077, 19253731288, 19158140022, 19062085833, 18965566173, 18868573288, 18771104522,
  18673162463, 18574744422, 18475858320, 18376490774, 18276622798, 18176262330, 18075406487, 17974145961, 17872306449, 17769968235,
  17667128303, 17563783597, 17459931020, 17355567430, 17250689642, 17145294427, 17039372606, 16932926763, 16825953527, 16718449478,
  16610411144, 16501835002, 16392711287, 16283042567, 16172825157, 16062055328, 15950729268, 15838836650, 15726380030, 15613355440,
  15499758819, 15385586055, 15270832968, 15155495311, 15039568763, 14923042004, 14805917503, 14688190717, 14569857023, 14450911715,
  14331350006, 14211254797, 14090694461, 13969487653, 13847643981, 13725143159, 13601979681, 13478163328, 13353673006, 13228502915,
  13102742165, 12976289557, 12849138903, 12721283920, 12592718163, 12463435069, 12333427952, 12202707103, 12071248350, 11939044564,
  11806088420, 11672390464, 11537925007, 11402684249, 11266678888, 11129881977, 10992342699, 10854014183, 10714868164, 10574895624,
  10434087274, 10292433606, 10149945717, 10006592682, 9862364207, 9717249738, 9571238379, 9424341427, 9276524852, 9127776782,
  8978085012, 8827471266, 8675906375, 8523324938, 8369767483, 8215207517, 8059607903, 7902994478, 7745307057, 7586581040,
  7426742005, 7265811126, 7103759583, 6940566521, 6776215999, 6610683709, 6443944138, 6275978350, 6106762670, 5936272555,
  5764484235, 5591365349, 5416911808, 5241068224, 5063802707, 4885081633, 4704869196, 4523127124, 4339815552, 4154890832,
  3968307436, 3780015912, 3589974688, 3398111761, 3204365173, 3008667718, 2810945668, 2611118099, 2409096309, 2204781411,
  1998067454, 1788822867, 1576906087, 1362154244, 1144376730, 923349591, 698799019, 470389653, 237693865, 0]

private def c172_m0 : List Nat :=
[0, 178365741, 356139765, 533322094, 709912751, 885911759, 1061319140, 1236134919, 1410359119, 1583991765,
  1757032880, 1929482490, 2101340620, 2272607294, 2443282538, 2613366377, 2782858836, 2951759941, 3120069717, 3287788190,
  3454915385, 3621451327, 3787396041, 3952749552, 4117511885, 4281683064, 4445263113, 4608252056, 4770649917, 4932456718,
  5093672482, 5254297230, 5414330984, 5573773765, 5732625592, 5890886485, 6048556463, 6205635543, 6362123741, 6518021074,
  6673327556, 6828043201, 6982168021, 7135702027, 7288645229, 7440997636, 7592759255, 7743930092, 7894510151, 8044499434,
  8193897942, 8342705673, 8490922625, 8638548793, 8785584169, 8932028745, 9077882508, 9223145445, 9367817540, 9511898773,
  9655389123, 9798288565, 9940597072, 10082314614, 10223441157, 10363976664, 10503921095, 10643274407, 10782036551, 10920207476,
  11057787127, 11194775443, 11331172360, 11466977810, 11602191719, 11736814008, 11870844592, 12004283383, 12137130284, 12269385194,
  12401048005, 12532118602, 12662596864, 12792482660, 12921775852, 13050476294, 13178583830, 13306098313, 13433019604, 13559347573,
  13685082099, 13810223071, 13934770389, 14058723960, 14182083700, 14304849532, 14427021386, 14548599199, 14669582916, 14789972489,
  14909767875, 15028969039, 15147575952, 15265588592, 15383006943, 15499830994, 15616060741, 15731696185, 15846737333, 15961184197,
  16075036795, 16188295150, 16300959289, 16413029246, 16524505059, 16635386772, 16745674433, 16855368094, 16964467811, 17072973644,
  17180885658, 17288203921, 17394928505, 17501059485, 17606596940, 17711540952, 17815891606, 17919648991, 18022813198, 18125384322,
  18227362459, 18328747710, 18429540177, 18529739964, 18629347177, 18728361928, 18826784327, 18924614487, 19021852522, 19118498548,
  19214552682, 19310015043, 19404885750, 19499164925, 19592852690, 19685949167, 19778454480, 19870368753, 19961692111, 20052424678,
  20142566580, 20232117941, 20321078886, 20409449541, 20497230029, 20584420475, 20671021002, 20757031732, 20842452788, 20927284290,
  21011526358, 21095179110, 21178242664, 21260717135, 21342602637, 21423899282, 21504607180, 21584726439, 21664257165, 21743199465,
  21821553448, 21899319220, 21976496885, 22053086542, 22129088288, 22204502216, 22279328414, 22353566967, 22427217958, 22500281467,
  22572757568, 22644646331, 22715947821, 22786662097, 22856789213, 22926329219, 22995282158, 23063648068, 23131426980, 23198618921,
  23265223911, 23331241963, 23396673084, 23461517273, 23525774526, 23589444831, 23652528167, 23715024508, 23776933817, 23838256051,
  23898991158, 23959139077, 24018699739, 24077673065, 24136058966, 24193857345, 24251068094, 24307691095, 24363726219, 24419173328,
  24474032273, 24528302892, 24581985012, 24635078447, 24687583000, 24739498460, 24790824603, 24841561192, 24891707976, 24941264688,
  24990231048, 25038606760, 25086391512, 25133584976, 25180186807, 25226196643, 25271614102, 25316438786, 25360670276, 25404308133,
  25447351899, 25489801094, 25531655215, 25572913737, 25613576109, 25653641757, 25693110079, 25731980446, 25770252201, 25807924657,
  25844997096, 25881468767, 25917338884, 25952606625, 25987271130, 26021331496, 26054786779, 26087635988, 26119878083, 26151511971,
  26182536502, 26212950463, 26242752576, 26271941486, 26300515757, 26328473859, 26355814156, 26382534883, 26408637407, 26434123079,
  26458993229, 26483249172, 26506892562, 26529925202, 26552348335, 26574163187, 26595370941, 26615972787, 26635969899, 26655363431,
  26674154520, 26692344260, 26709933753, 26726924084, 26743316318, 26759111503, 26774310644, 26788914701, 26802924668, 26816341577,
  26829166332, 26841399794, 26853042913, 26864096595, 26874561755, 26884439428, 26893730436, 26902435555, 26910555570, 26918091305,
  26925043508, 26931412909, 26937200220, 26942406133, 26947031321, 26951076470, 26954542246, 26957429266, 26959738128, 26961469442,
  26962623798, 26963201829, 26963204087, 26962631010, 26961483080, 26959760759, 26957465033, 26954595870, 26951153705, 26947138952,
  26942552005, 26937393238, 26931663005, 26925361639, 26918489452, 26911046701, 26903033656, 26894450567, 26885297662, 26875575148,
  26865283209, 26854421973, 26842991581, 26830992152, 26818423782, 26805286545, 26791580455, 26777305540, 26762461805, 26747049231,
  26731067776, 26714517373, 26697397932, 26679709337, 26661451407, 26642623978, 26623226858, 26603259832, 26582722656, 26561615062,
  26539937265, 26517689875, 26494872446, 26471484589, 26447525800, 26422995545, 26397893351, 26372218625, 26345970744, 26319149606,
  26291754521, 26263784768, 26235239592, 26206118207, 26176419793, 26146143495, 26115288523, 26083853951, 26051838817, 26019242123,
  25986062937, 25952300183, 25917952747, 25883019582, 25847499492, 25811391573, 25774694654, 25737407407, 25699528458, 25661056389,
  25621989733, 25582327096, 25542066914, 25501207571, 25459747400, 25417684679, 25375017762, 25331744816, 25287863949, 25243373208,
  25198270779, 25152554688, 25106222593, 25059272400, 25011701875, 24963508580, 24914690241, 24865244248, 24815168212, 24764459325,
  24713114919, 24661132173, 24608508161, 24555239882, 24501324211, 24446757893, 24391537582, 24335659813, 24279120999, 24221917436,
  24164045253, 24105500577, 24046279237, 23986376899, 23925789061, 23864511037, 23802537946, 23739864705, 23676486005, 23612396305,
  23547589807, 23482060506, 23415802013, 23348807617, 23281070253, 23212582470, 23143336389, 23073323663, 23002535416, 22930962209,
  22858593893, 22785419555, 22711427398, 22636604585, 22560937053, 22484409228, 22407003677, 22328700581, 22249476101, 22169867256,
  22089872342, 22009489627, 21928717371, 21847615413, 21766210998, 21684409706, 21602209734, 21519604993, 21436597909, 21353186622,
  21269369251, 21185143897, 21100504251, 21015452765, 20929987479, 20844106410, 20757807557, 20671084375, 20583930233, 20496352175,
  20408357327, 20319925077, 20231048567, 20141744345, 20052005518, 19961834626, 19871253359, 19780225941, 19688745228, 19596813712,
  19504438820, 19411608347, 19318319863, 19224570899, 19130358979, 19035681582, 18940541262, 18844935471, 18748856455, 18652301558,
  18555273368, 18457769196, 18359796963, 18261343286, 18162389179, 18062942580, 17963000606, 17862653949, 17761728306, 17660303960,
  17558377897, 17455947060, 17353008352, 17249558631, 17145594712, 17041113366, 16936105414, 16830573440, 16724514073, 16617923893,
  16510799428, 16403137155, 16294927309, 16186172458, 16076868917, 15967012957, 15856600766, 15745622017, 15634079266, 15521968544,
  15409285792, 15296026897, 15182187679, 15067763891, 14952751212, 14837138322, 14720927690, 14604114773, 14486694948, 14368663509,
  14250015669, 14130834329, 14011187862, 13890894923, 13769965120, 13648378167, 13526128558, 13403226074, 13279649621, 13155393399,
  13030546518, 12905007779, 12778770994, 12651829880, 12524177992, 12395808767, 12266715519, 12136908539, 12006363655, 11875073738,
  11743031463, 11610247376, 11476695787, 11342368898, 11207277406, 11071394364, 10934768955, 10797354308, 10659122158, 10520063487,
  10380169006, 10239429207, 10097855187, 9955416021, 9812101415, 9667900815, 9522803325, 9376820242, 9229917536, 9082083335,
  8933305434, 8783605557, 8632954535, 8481286967, 8328643381, 8174997283, 8020311538, 7864611982, 7707838430, 7550026282,
  7391101116, 7231084106, 7069946431, 6907667238, 6744230585, 6579612164, 6413786462, 6246734543, 6078432732, 5908856486,
  5737982035, 5565777018, 5392237346, 5217307631, 5040955983, 4863148778, 4683850210, 4503022007, 4320624304, 4136613453,
  3950943926, 3763566271, 3574438916, 3383489858, 3190657139, 2995873553, 2799065372, 2600151672, 2399043750, 2195642721,
  1989842633, 1781511915, 1570509004, 1356671030, 1139807385, 919694115, 696057412, 468561915, 236779996, 0]

private def c172_out : List Nat :=
[0, 178360961, 356130221, 533307802, 709893727, 885888018, 1061290699, 1236101794, 1410321327, 1583949321,
  1756985802, 1929430794, 2101284322, 2272546411, 2443217087, 2613296375, 2782784300, 2951680888, 3119986164, 3287700154,
  3454822883, 3621354377, 3787294660, 3952643758, 4117401695, 4281568496, 4445144185, 4608128786, 4770522322, 4932324816,
  5093536291, 5254156769, 5414186271, 5573624818, 5732472429, 5890729125, 6048394923, 6205469842, 6361953898, 6517847107,
  6673149484, 6827861042, 6981981794, 7135511751, 7288450923, 7440799319, 7592556946, 7743723810, 7894299915, 8044285263,
  8193679855, 8342483690, 8490696765, 8638319075, 8785350613, 8931791370, 9077641334, 9222900492, 9367568827, 9511646320,
  9655132950, 9798028692, 9940333519, 10082047400, 10223170302, 10363702189, 10503643020, 10642992751, 10781751334, 10919918719,
  11057494849, 11194479665, 11330873103, 11466675093, 11601885562, 11736504432, 11870531618, 12003967031, 12136810575, 12269062148,
  12400721643, 12531788945, 12662263931, 12792146472, 12921436431, 13050133660, 13178238004, 13305749315, 13432667455, 13558992295,
  13684723713, 13809861597, 13934405848, 14058356373, 14181713088, 14304475916, 14426644787, 14548219639, 14669200415, 14789587068,
  14909379555, 15028577841, 15147181898, 15265191703, 15382607240, 15499428498, 15615655473, 15731288166, 15846326585, 15960770742,
  16074620654, 16187876344, 16300537839, 16412605173, 16524078385, 16634957518, 16745242620, 16854933743, 16964030943, 17072534281,
  17180443821, 17287759632, 17394481785, 17500610355, 17606145421, 17711087066, 17815435374, 17919190434, 18022352338, 18124921180,
  18226897057, 18328280069, 18429070318, 18529267908, 18628872946, 18727885542, 18826305808, 18924133856, 19021369800, 19118013756,
  19214065841, 19309526174, 19404394875, 19498672065, 19592357866, 19685452401, 19777955793, 19869868166, 19961189644, 20051920353,
  20142060417, 20231609962, 20320569112, 20408937992, 20496716727, 20583905440, 20670504255, 20756513295, 20841932681, 20926762534,
  21011002974, 21094654119, 21177716086, 21260188991, 21342072948, 21423368069, 21504074463, 21584192239, 21663721503, 21742662361,
  21821014923, 21898779295, 21975955580, 22052543878, 22128544285, 22203956894, 22278781794, 22353019069, 22426668803, 22499731075,
  22572205960, 22644093527, 22715393841, 22786106961, 22856232941, 22925771831, 22994723674, 23063088508, 23130866365, 23198057271,
  23264661246, 23330678302, 23396108447, 23460951681, 23525207998, 23588877387, 23651959827, 23714455291, 23776363744, 23837685141,
  23898419431, 23958566553, 24018126437, 24077099004, 24135484166, 24193281825, 24250491874, 24307114194, 24363148657, 24418595124,
  24473453446, 24527723461, 24581404996, 24634497866, 24687001873, 24738916806, 24790242441, 24840978541, 24891124855, 24940681116,
  24989647044, 25038022343, 25085806701, 25132999790, 25179601264, 25225610761, 25271027901, 25315852284, 25360083491, 25403721084,
  25446764604, 25489213572, 25531067484, 25572325815, 25612988015, 25653053509, 25692521695, 25731391945, 25769663601, 25807335976,
  25844408352, 25880879978, 25916750068, 25952017800, 25986682313, 26020742706, 26054198034, 26087047305, 26119289480, 26150923465,
  26181948111, 26212362205, 26242164468, 26271353545, 26299928001, 26327886305, 26355226821, 26381947785, 26408050564, 26433536507,
  26458406946, 26482663194, 26506306906, 26529339884, 26551763372, 26573578596, 26594786738, 26615388989, 26635386521, 26654780490,
  26673572032, 26691762241, 26709352219, 26726343050, 26742735800, 26758531517, 26773731205, 26788335824, 26802346369, 26815763871,
  26828589235, 26840823320, 26852467077, 26863521412, 26873987240, 26883865596, 26893157302, 26901863133, 26909983875, 26917520351,
  26924473309, 26930843480, 26936631574, 26941838284, 26946464284, 26950510258, 26953976873, 26956864746, 26959174474, 26960906668,
  26962061917, 26962640855, 26962644033, 26962071890, 26960924907, 26959203545, 26956908792, 26954040615, 26950599448, 26946585706,
  26941999783, 26936842053, 26931112869, 26924812564, 26917941450, 26910499785, 26902487839, 26893905861, 26884754079, 26875032700,
  26864741908, 26853881831, 26842452609, 26830454362, 26817887186, 26804751155, 26791046283, 26776772597, 26761930102, 26746518780,
  26730538588, 26713989460, 26696871304, 26679184005, 26660927383, 26642101272, 26622705482, 26602739796, 26582203972, 26561097740,
  26539421315, 26517175308, 26494359272, 26470972819, 26447015444, 26422486614, 26397385855, 26371712575, 26345466149, 26318646476,
  26291252867, 26263284599, 26234740919, 26205621040, 26175924141, 26145649368, 26114795930, 26083362902, 26051349322, 26018754192,
  25985576579, 25951815408, 25917469564, 25882538000, 25847019521, 25810913222, 25774217932, 25736932323, 25699055022, 25660584609,
  25621519618, 25581858655, 25541600156, 25500742505, 25459284034, 25417223022, 25374557823, 25331286604, 25287407472, 25242918474,
  25197817796, 25152103465, 25105773138, 25058824722, 25011255982, 24963064480, 24914247943, 24864803760, 24814729542, 24764022481,
  24712679908, 24660699003, 24608076840, 24554810418, 24500896612, 24446332167, 24391113737, 24335237856, 24278700938, 24221499278,
  24163629006, 24105086248, 24045866833, 23985966428, 23925380530, 23864104453, 23802133317, 23739462038, 23676085308, 23611997585,
  23547193071, 23481665761, 23415409266, 23348416874, 23280681522, 23212195757, 23142951702, 23072941008, 23002154800, 22930583639,
  22858217375, 22785045096, 22711055004, 22636234263, 22560568810, 22484043070, 22406639610, 22328338613, 22249116237, 22169509497,
  22089516687, 22009136076, 21928365924, 21847266070, 21765863760, 21684064573, 21601866706, 21519264070, 21436259090, 21352849907,
  21269034641, 21184811391, 21100173850, 21015124469, 20929661287, 20843782323, 20757485575, 20670764497, 20583612460, 20496036506,
  20408043762, 20319613617, 20230739212, 20141437094, 20051700372, 19961531585, 19870952422, 19779927108, 19688448499, 19596519087,
  19504146299, 19411317930, 19318031550, 19224284691, 19130074875, 19035399582, 18940261367, 18844657680, 18748580768, 18652027975,
  18555001889, 18457499822, 18359529693, 18261078121, 18162126118, 18062681624, 17962741754, 17862397202, 17761473664, 17660051423,
  17558127464, 17455698732, 17352762128, 17249314511, 17145352696, 17040873454, 16935867606, 16830337737, 16724280475, 16617692399,
  16510570039, 16402909871, 16294702129, 16185949383, 16076647947, 15966794092, 15856384005, 15745407361, 15633866715, 15521758098,
  15409077451, 15295820661, 15181983548, 15067561864, 14952551289, 14836940504, 14720731977, 14603921165, 14486503444, 14368474109,
  14249828373, 14130649137, 14011004774, 13890713940, 13769786241, 13648201392, 13525953887, 13403053508, 13279479159, 13155225041,
  13030380264, 12904843629, 12778608948, 12651669938, 12524020154, 12395653033, 12266561890, 12136757014, 12006214235, 11874926423,
  11742886252, 11610104269, 11476554785, 11342230000, 11207140613, 11071259676, 10934636371, 10797223829, 10658993783, 10519937216,
  10380044840, 10239307145, 10097735229, 9955298168, 9811985667, 9667787171, 9522691786, 9376710808, 9229810207, 9081978111,
  8933202314, 8783504541, 8632855624, 8481190160, 8328548678, 8174904685, 8020221044, 7864523592, 7707752145, 7549942102,
  7391019041, 7231004136, 7069868566, 6907591478, 6744156929, 6579540613, 6413717015, 6246667200, 6078367493, 5908793352,
  5737921005, 5565718092, 5392180524, 5217252914, 5040903371, 4863098271, 4683801808, 4502975710, 4320580111, 4136571364,
  3950903941, 3763528391, 3574403141, 3383456187, 3190625573, 2995844091, 2799038015, 2600126419, 2399020602, 2195621677,
  1989823694, 1781495080, 1570494273, 1356658404, 1139796863, 919685698, 696051099, 468557706, 236777891, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 599 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 469 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 101950377 102740690 1000000 tailC_130_1024 469 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 321411325892 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    321411325892 * 790313 ^ 100 ≤ 20 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 20 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 599, (runPrimalTours 599 130 1024 100 (gsInitList180 599)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 599) (b := 130) (epsP := 1024) (s_sub_b := 469) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 101950377) (bp := 102740690) (p := 790313) (q := 1000000)
    (D := 1000000000) (A := 321411325892) (B := 20) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 599 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 430) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 599 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 429) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 599 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 428) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 599 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 427) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 599 172 44000 5 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 427) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 599 172 44000 19 c171_out = c172_out := by
  have ha0 : runPrimalTours 599 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 599 172 44000 19 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 599 172 44000 t c171_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 599 172 44000 14 5 c171_out).trans
        ((congrArg (runPrimalTours 599 172 44000 5) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 599 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 599 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 178360478 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 599 W14_D_FIN W14_EPS_172 (runCone 599 w14OuterCone c172_out) = 178360478 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 178360478 D24 (2034782 * 2034782) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 599 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 599 599 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 599 599 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 599, (gsSchedUQ24_180 599 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 599 w14OuterStages = (runPrimalTours 599 172 W14_EPS_172 19 (runPrimalTours 599 171 W14_EPS_172 3 (runPrimalTours 599 170 W14_EPS_172 5 (runPrimalTours 599 169 W14_EPS_172 3 (runPrimalTours 599 130 W14_EPS_PRE 100 (gsInitList180 599)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 599 w14OuterStages = (runPrimalTours 599 172 44000 19 (runPrimalTours 599 171 44000 3 (runPrimalTours 599 170 44000 5 (runPrimalTours 599 169 44000 3 (runPrimalTours 599 130 1024 100 (gsInitList180 599)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 599, (runPrimalTours 599 169 44000 3 (runPrimalTours 599 130 1024 100 (gsInitList180 599))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 599, (runPrimalTours 599 170 44000 5 (runPrimalTours 599 169 44000 3 (runPrimalTours 599 130 1024 100 (gsInitList180 599)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 599, (runPrimalTours 599 171 44000 3 (runPrimalTours 599 170 44000 5 (runPrimalTours 599 169 44000 3 (runPrimalTours 599 130 1024 100 (gsInitList180 599))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 599 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 599) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 599) (le_refl 599)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 599) (le_refl 599)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 178360478 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 599 W14_D_FIN W14_EPS_172
            (runCone 599 w14OuterCone (gsSchedUQ24_180 599 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 599 W14_D_FIN W14_EPS_172 (runCone 599 w14OuterCone c172_out) := hmono_n
      _ = 178360478 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((178360478 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2034782 * 2034782 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
