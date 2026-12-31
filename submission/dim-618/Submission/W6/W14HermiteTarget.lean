import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 618` Hermite Multiplier (`gamma = 2403026 / 10000 = 240.302600`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 169x3 -> 170x5 -> 171x3 -> 172x18` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `183941148` (`gamma_exact = 240.296456 <= 240.302600`).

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
def W14_GAMMA_NUM : Nat := 2403026
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 5 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 18 W14_EPS_172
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
[0, 1558472896, 3111894016, 4660263360, 6203580928, 7741846720, 9275060736, 10803222976, 12326333440, 13844392128,
  15357399040, 16865354176, 18368257536, 19866109120, 21358908928, 22846656960, 24329353216, 25806997696, 27279590400, 28747131328,
  30209620480, 31667057856, 33119443456, 34566777280, 36009059328, 37446289600, 38878468096, 40305594816, 41727669760, 43144692928,
  44556664320, 45963583936, 47365451776, 48762267840, 50154032128, 51540744640, 52922405376, 54299014336, 55670571520, 57037076928,
  58398530560, 59754932416, 61106282496, 62452580800, 63793827328, 65130022080, 66461165056, 67787256256, 69108295680, 70424283328,
  71735219200, 73041103296, 74341935616, 75637716160, 76928444928, 78214121920, 79494747136, 80770320576, 82040842240, 83306312128,
  84566730240, 85822096576, 87072411136, 88317673920, 89557884928, 90793044160, 92023151616, 93248207296, 94468211200, 95683163328,
  96893063680, 98097912256, 99297709056, 100492454080, 101682147328, 102866788800, 104046378496, 105220916416, 106390402560, 107554836928,
  108714219520, 109868550336, 111017829376, 112162056640, 113301232128, 114435355840, 115564427776, 116688447936, 117807416320, 118921332928,
  120030197760, 121134010816, 122232772096, 123326481600, 124415139328, 125498745280, 126577299456, 127650801856, 128719252480, 129782651328,
  130840998400, 131894293696, 132942537216, 133985728960, 135023868928, 136056957120, 137084993536, 138107978176, 139125911040, 140138792128,
  141146621440, 142149398976, 143147124736, 144139798720, 145127420928, 146109991360, 147087510016, 148059976896, 149027392000, 149989755328,
  150947066880, 151899326656, 152846534656, 153788690880, 154725795328, 155657848000, 156584848896, 157506798016, 158423695360, 159335540928,
  160242334720, 161144076736, 162040766976, 162932405440, 163818992128, 164700527040, 165577010176, 166448441536, 167314821120, 168176148928,
  169032424960, 169883649216, 170729821696, 171570942400, 172407011328, 173238028480, 174063993856, 174884907456, 175700769280, 176511579328,
  177317337600, 178118044096, 178913698816, 179704301760, 180489852928, 181270352320, 182045799936, 182816195776, 183581539840, 184341832128,
  185097072640, 185847261376, 186592398336, 187332483520, 188067516928, 188797498560, 189522428416, 190242306496, 190957132800, 191666907328,
  192371630080, 193071301056, 193765920256, 194455487680, 195140003328, 195819467200, 196493879296, 197163239616, 197827548160, 198486804928,
  199141009920, 199790163136, 200434264576, 201073314240, 201707312128, 202336258240, 202960152576, 203578995136, 204192785920, 204801524928,
  205405212160, 206003847616, 206597431296, 207185963200, 207769443328, 208347871680, 208921248256, 209489573056, 210052846080, 210611067328,
  211164236800, 211712354496, 212255420416, 212793434560, 213326396928, 213854307520, 214377166336, 214894973376, 215407728640, 215915432128,
  216418083840, 216915683776, 217408231936, 217895728320, 218378172928, 218855565760, 219327906816, 219795196096, 220257433600, 220714619328,
  221166753280, 221613835456, 222055865856, 222492844480, 222924771328, 223351646400, 223773469696, 224190241216, 224601960960, 225008628928,
  225410245120, 225806809536, 226198322176, 226584783040, 226966192128, 227342549440, 227713854976, 228080108736, 228441310720, 228797460928,
  229148559360, 229494606016, 229835600896, 230171544000, 230502435328, 230828274880, 231149062656, 231464798656, 231775482880, 232081115328,
  232381696000, 232677224896, 232967702016, 233253127360, 233533500928, 233808822720, 234079092736, 234344310976, 234604477440, 234859592128,
  235109655040, 235354666176, 235594625536, 235829533120, 236059388928, 236284192960, 236503945216, 236718645696, 236928294400, 237132891328,
  237332436480, 237526929856, 237716371456, 237900761280, 238080099328, 238254385600, 238423620096, 238587802816, 238746933760, 238901012928,
  239050040320, 239194015936, 239332939776, 239466811840, 239595632128, 239719400640, 239838117376, 239951782336, 240060395520, 240163956928,
  240262466560, 240355924416, 240444330496, 240527684800, 240605987328, 240679238080, 240747437056, 240810584256, 240868679680, 240921723328,
  240969715200, 241012655296, 241050543616, 241083380160, 241111164928, 241133897920, 241151579136, 241164208576, 241171786240, 241174312128,
  241171786240, 241164208576, 241151579136, 241133897920, 241111164928, 241083380160, 241050543616, 241012655296, 240969715200, 240921723328,
  240868679680, 240810584256, 240747437056, 240679238080, 240605987328, 240527684800, 240444330496, 240355924416, 240262466560, 240163956928,
  240060395520, 239951782336, 239838117376, 239719400640, 239595632128, 239466811840, 239332939776, 239194015936, 239050040320, 238901012928,
  238746933760, 238587802816, 238423620096, 238254385600, 238080099328, 237900761280, 237716371456, 237526929856, 237332436480, 237132891328,
  236928294400, 236718645696, 236503945216, 236284192960, 236059388928, 235829533120, 235594625536, 235354666176, 235109655040, 234859592128,
  234604477440, 234344310976, 234079092736, 233808822720, 233533500928, 233253127360, 232967702016, 232677224896, 232381696000, 232081115328,
  231775482880, 231464798656, 231149062656, 230828274880, 230502435328, 230171544000, 229835600896, 229494606016, 229148559360, 228797460928,
  228441310720, 228080108736, 227713854976, 227342549440, 226966192128, 226584783040, 226198322176, 225806809536, 225410245120, 225008628928,
  224601960960, 224190241216, 223773469696, 223351646400, 222924771328, 222492844480, 222055865856, 221613835456, 221166753280, 220714619328,
  220257433600, 219795196096, 219327906816, 218855565760, 218378172928, 217895728320, 217408231936, 216915683776, 216418083840, 215915432128,
  215407728640, 214894973376, 214377166336, 213854307520, 213326396928, 212793434560, 212255420416, 211712354496, 211164236800, 210611067328,
  210052846080, 209489573056, 208921248256, 208347871680, 207769443328, 207185963200, 206597431296, 206003847616, 205405212160, 204801524928,
  204192785920, 203578995136, 202960152576, 202336258240, 201707312128, 201073314240, 200434264576, 199790163136, 199141009920, 198486804928,
  197827548160, 197163239616, 196493879296, 195819467200, 195140003328, 194455487680, 193765920256, 193071301056, 192371630080, 191666907328,
  190957132800, 190242306496, 189522428416, 188797498560, 188067516928, 187332483520, 186592398336, 185847261376, 185097072640, 184341832128,
  183581539840, 182816195776, 182045799936, 181270352320, 180489852928, 179704301760, 178913698816, 178118044096, 177317337600, 176511579328,
  175700769280, 174884907456, 174063993856, 173238028480, 172407011328, 171570942400, 170729821696, 169883649216, 169032424960, 168176148928,
  167314821120, 166448441536, 165577010176, 164700527040, 163818992128, 162932405440, 162040766976, 161144076736, 160242334720, 159335540928,
  158423695360, 157506798016, 156584848896, 155657848000, 154725795328, 153788690880, 152846534656, 151899326656, 150947066880, 149989755328,
  149027392000, 148059976896, 147087510016, 146109991360, 145127420928, 144139798720, 143147124736, 142149398976, 141146621440, 140138792128,
  139125911040, 138107978176, 137084993536, 136056957120, 135023868928, 133985728960, 132942537216, 131894293696, 130840998400, 129782651328,
  128719252480, 127650801856, 126577299456, 125498745280, 124415139328, 123326481600, 122232772096, 121134010816, 120030197760, 118921332928,
  117807416320, 116688447936, 115564427776, 114435355840, 113301232128, 112162056640, 111017829376, 109868550336, 108714219520, 107554836928,
  106390402560, 105220916416, 104046378496, 102866788800, 101682147328, 100492454080, 99297709056, 98097912256, 96893063680, 95683163328,
  94468211200, 93248207296, 92023151616, 90793044160, 89557884928, 88317673920, 87072411136, 85822096576, 84566730240, 83306312128,
  82040842240, 80770320576, 79494747136, 78214121920, 76928444928, 75637716160, 74341935616, 73041103296, 71735219200, 70424283328,
  69108295680, 67787256256, 66461165056, 65130022080, 63793827328, 62452580800, 61106282496, 59754932416, 58398530560, 57037076928,
  55670571520, 54299014336, 52922405376, 51540744640, 50154032128, 48762267840, 47365451776, 45963583936, 44556664320, 43144692928,
  41727669760, 40305594816, 38878468096, 37446289600, 36009059328, 34566777280, 33119443456, 31667057856, 30209620480, 28747131328,
  27279590400, 25806997696, 24329353216, 22846656960, 21358908928, 19866109120, 18368257536, 16865354176, 15357399040, 13844392128,
  12326333440, 10803222976, 9275060736, 7741846720, 6203580928, 4660263360, 3111894016, 1558472896, 0]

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
[0, 222891397, 445063288, 666515669, 887248538, 1107261892, 1326555727, 1545130040, 1762984827, 1980120086,
  2196535813, 2412232005, 2627208658, 2841465770, 3055003337, 3267821356, 3479919824, 3691298738, 3901958095, 4111897892,
  4321118127, 4529618797, 4737399900, 4944461433, 5150803395, 5356425783, 5561328595, 5765511830, 5968975487, 6171719564,
  6373744061, 6575048976, 6775634309, 6975500060, 7174646228, 7373072814, 7570779818, 7767767241, 7964035083, 8159583346,
  8354412031, 8548521140, 8741910675, 8934580638, 9126531032, 9317761860, 9508273124, 9698064829, 9887136977, 10075489573,
  10263122621, 10450036125, 10636230091, 10821704523, 11006459426, 11190494806, 11373810669, 11556407021, 11738283868, 11919441217,
  12099879075, 12279597448, 12458596343, 12636875768, 12814435730, 12991276237, 13167397296, 13342798915, 13517481103, 13691443867,
  13864687215, 14037211155, 14209015696, 14380100845, 14550466611, 14720113001, 14889040023, 15057247686, 15224735996, 15391504961,
  15557554588, 15722884884, 15887495856, 16051387510, 16214559852, 16377012887, 16538746620, 16699761055, 16860056196, 17019632046,
  17178488608, 17336625883, 17494043872, 17650742576, 17806721993, 17961982121, 18116522956, 18270344495, 18423446732, 18575829659,
  18727493268, 18878437548, 19028662488, 19178168074, 19326954291, 19475021122, 19622368550, 19768996556, 19914905121, 20060094224,
  20204563845, 20348313962, 20491344553, 20633655596, 20775247069, 20916118949, 21056271214, 21195703842, 21334416810, 21472410096,
  21609683679, 21746237538, 21882071652, 22017186001, 22151580565, 22285255327, 22418210268, 22550445371, 22681960621, 22812756002,
  22942831500, 23072187103, 23200822798, 23328738575, 23455934424, 23582410337, 23708166307, 23833202328, 23957518396, 24081114508,
  24203990662, 24326146858, 24447583096, 24568299380, 24688295713, 24807572101, 24926128551, 25043965072, 25161081674, 25277478369,
  25393155170, 25508112092, 25622349150, 25735866363, 25848663749, 25960741329, 26072099125, 26182737160, 26292655458, 26401854046,
  26510332950, 26618092199, 26725131822, 26831451850, 26937052315, 27041933249, 27146094685, 27249536658, 27352259203, 27454262357,
  27555546156, 27656110638, 27755955841, 27855081803, 27953488564, 28051176162, 28148144638, 28244394031, 28339924381, 28434735728,
  28528828112, 28622201573, 28714856150, 28806791882, 28898008807, 28988506963, 29078286387, 29167347116, 29255689184, 29343312626,
  29430217474, 29516403761, 29601871516, 29686620767, 29770651541, 29853963863, 29936557755, 30018433237, 30099590326, 30180029038,
  30259749385, 30338751376, 30417035018, 30494600312, 30571447258, 30647575851, 30722986082, 30797677937, 30871651399, 30944906445,
  31017443048, 31089261174, 31160360784, 31230741834, 31300404273, 31369348043, 31437573079, 31505079308, 31571866651, 31637935020,
  31703284317, 31767914437, 31831825263, 31895016669, 31957488518, 32019240661, 32080272936, 32140585169, 32200177171, 32259048739,
  32317199652, 32374629671, 32431338576, 32487326166, 32542592256, 32597136677, 32650959277, 32704059919, 32756438487, 32808094876,
  32859028995, 32909240768, 32958730133, 33007497041, 33055541457, 33102863359, 33149462737, 33195339592, 33240493939, 33284925803,
  33328635219, 33371622234, 33413886905, 33455429299, 33496249491, 33536347566, 33575723618, 33614377750, 33652310070, 33689520697,
  33726009755, 33761777376, 33796823698, 33831148866, 33864753031, 33897636348, 33929798978, 33961241087, 33991962845, 34021964426,
  34051246009, 34079807775, 34107649913, 34134772626, 34161176116, 34186860589, 34211826250, 34236073305, 34259601960, 34282412421,
  34304504894, 34325879588, 34346536711, 34366476469, 34385699065, 34404204700, 34421993572, 34439065876, 34455421802, 34471061539,
  34485985269, 34500193170, 34513685416, 34526462175, 34538523609, 34549869874, 34560501120, 34570417493, 34579619132, 34588106169,
  34595878726, 34602936916, 34609280843, 34614910603, 34619826280, 34624027949, 34627515673, 34630289503, 34632349479, 34633695629,
  34634327967, 34634246494, 34633451198, 34631942054, 34629719018, 34626782033, 34623131024, 34618765900, 34613686552, 34607892853,
  34601384658, 34594161800, 34586224093, 34577571330, 34568203282, 34558119698, 34547320302, 34535804794, 34523572848, 34510624112,
  34496958206, 34482574723, 34467473224, 34451653242, 34435114276, 34417855792, 34399877221, 34381177957, 34361757356, 34341614732,
  34320749359, 34299160465, 34276847234, 34253808800, 34230044246, 34205552601, 34180332837, 34154383864, 34127704529, 34100293609,
  34072149809, 34043271754, 34013657984, 33983306949, 33952216997, 33920386367, 33887813178, 33854495413, 33820430902, 33785617301,
  33750052055, 33713737288, 33676675167, 33638867740, 33600316893, 33561024560, 33520992636, 33480223700, 33438718970, 33396480273,
  33353509398, 33309808097, 33265378085, 33220221039, 33174338600, 33127732370, 33080403869, 33032354624, 32983586126, 32934099827,
  32883897142, 32832979448, 32781348036, 32729004207, 32675949223, 32622184308, 32567710648, 32512529340, 32456641492, 32400048174,
  32342750415, 32284749205, 32226045495, 32166640195, 32106534176, 32045728214, 31984223099, 31922019580, 31859118364, 31795520117,
  31731225463, 31666235659, 31600552477, 31534176283, 31467107512, 31399346441, 31330893301, 31261748398, 31191911873, 31121383821,
  31050165023, 30978255474, 30905655122, 30832363867, 30758381561, 30683708006, 30608342954, 30532286239, 30455537510, 30378096363,
  30299962342, 30221135076, 30141613998, 30061398486, 29980488006, 29898881819, 29816579572, 29733580554, 29649883841, 29565488447,
  29480393323, 29394597355, 29308099523, 29220898576, 29132993195, 29044381989, 28955063494, 28865036346, 28774298927, 28682849543,
  28590686417, 28497807954, 28404212348, 28309897302, 28214860850, 28119100837, 28022614839, 27925400649, 27827455615, 27728777379,
  27629363026, 27529209829, 27428314860, 27326675052, 27224287240, 27121148098, 27017254128, 26912601713, 26807187084, 26701006311,
  26594055313, 26486329790, 26377825446, 26268537591, 26158461327, 26047591535, 25935922861, 25823449699, 25710166178, 25596066139,
  25481143121, 25365390332, 25248800714, 25131366710, 25013080347, 24893933197, 24773916331, 24653020268, 24531234920, 24408549518,
  24284952565, 24160431643, 24034973346, 23908563123, 23781185077, 23652821723, 23523453618, 23393058919, 23261612716, 23129085311,
  22996082258, 22862611479, 22728659595, 22594207621, 22459263500, 22323824350, 22187980867, 22051558750, 21914638285, 21777216461,
  21639290224, 21500856480, 21361912090, 21222453873, 21082478602, 20941977103, 20800951962, 20659399812, 20517317235, 20374700765,
  20231546881, 20087845822, 19943600160, 19798806213, 19653460256, 19507558481, 19361090566, 19214059070, 19066460029, 18918289387,
  18769543036, 18620216801, 18470306439, 18319807633, 18168709069, 18017013220, 17864715549, 17711811436, 17558296181, 17404165003,
  17249500808, 17094371974, 16938597162, 16782185985, 16625118164, 16467388199, 16309005877, 16149950110, 15990215104, 15829889977,
  15668873535, 15507159598, 15344741890, 15181613974, 15017769294, 14853201172, 14687919906, 14521901334, 14355138334, 14187623590,
  14019367656, 13850344853, 13680547391, 13509985977, 13338633674, 13166539675, 12993657121, 12819957757, 12645432577, 12470072303,
  12293867439, 12116829095, 11938926359, 11760148951, 11580486329, 11399927614, 11218484117, 11036121823, 10852828877, 10668593090,
  10483436204, 10297329069, 10110206302, 9922108451, 9733009044, 9542870965, 9351720075, 9159496213, 8966234803, 8771861449,
  8576397353, 8379813723, 8182089736, 7983209483, 7783148690, 7581881880, 7379390155, 7175649881, 6970636559, 6764326463,
  6556687284, 6347714984, 6137354233, 5925573203, 5712338334, 5497613893, 5281361685, 5063541931, 4844111075, 4623023692,
  4400230443, 4175689882, 3949330145, 3721089433, 3490900719, 3258690480, 3024378027, 2787874934, 2549082641, 2307895586,
  2064182675, 1817802944, 1568594289, 1316367126, 1060898933, 801918050, 539092698, 272002412, 0]

private def eVec130 : List Nat :=
[0, 7035705, 14055158, 21058208, 28044703, 35014492, 41967425, 48903353, 55822128, 62723602,
  69607628, 76474060, 83322753, 90153563, 96966346, 103760960, 110537262, 117295112, 124034369, 130754894,
  137456548, 144139194, 150802695, 157446914, 164071717, 170676968, 177262535, 183828284, 190374084, 196899804,
  203405314, 209890483, 216355185, 222799290, 229222673, 235625207, 242006768, 248367231, 254706472, 261024370,
  267320803, 273595649, 279848790, 286080106, 292289479, 298476791, 304641927, 310784770, 316905207, 323003122,
  329078404, 335130941, 341160620, 347167332, 353150968, 359111418, 365048576, 370962334, 376852586, 382719228,
  388562155, 394381264, 400176453, 405947620, 411694664, 417417486, 423115987, 428790069, 434439634, 440064587,
  445664832, 451240275, 456790821, 462316379, 467816856, 473292162, 478742206, 484166899, 489566153, 494939881,
  500287995, 505610410, 510907042, 516177806, 521422619, 526641399, 531834064, 537000535, 542140731, 547254575,
  552341987, 557402890, 562437210, 567444870, 572425797, 577379916, 582307154, 587207441, 592080705, 596926875,
  601745884, 606537661, 611302140, 616039254, 620748938, 625431125, 630085753, 634712757, 639312076, 643883648,
  648427412, 652943309, 657431280, 661891267, 666323213, 670727062, 675102758, 679450248, 683769478, 688060395,
  692322948, 696557086, 700762759, 704939919, 709088517, 713208507, 717299842, 721362477, 725396367, 729401471,
  733377744, 737325145, 741243634, 745133170, 748993716, 752825233, 756627684, 760401033, 764145244, 767860284,
  771546119, 775202717, 778830045, 782428074, 785996773, 789536114, 793046068, 796526609, 799977709, 803399345,
  806791490, 810154123, 813487220, 816790758, 820064719, 823309080, 826523823, 829708930, 832864383, 835990166,
  839086262, 842152657, 845189337, 848196289, 851173499, 854120958, 857038653, 859926575, 862784715, 865613065,
  868411617, 871180365, 873919302, 876628425, 879307729, 881957210, 884576865, 887166694, 889726695, 892256868,
  894757213, 897227732, 899668427, 902079301, 904460357, 906811599, 909133034, 911424666, 913686503, 915918552,
  918120820, 920293318, 922436053, 924549037, 926632281, 928685796, 930709595, 932703690, 934668096, 936602827,
  938507899, 940383326, 942229126, 944045316, 945831914, 947588938, 949316407, 951014342, 952682762, 954321689,
  955931145, 957511152, 959061734, 960582912, 962074713, 963537161, 964970281, 966374099, 967748643, 969093939,
  970410015, 971696899, 972954622, 974183211, 975382698, 976553113, 977694487, 978806853, 979890242, 980944687,
  981970222, 982966881, 983934699, 984873712, 985783958, 986665475, 987518303, 988342483, 989138057, 989905068,
  990643559, 991353575, 992035163, 992688370, 993313242, 993909830, 994478183, 995018352, 995530387, 996014342,
  996470270, 996898225, 997298262, 997670437, 998014806, 998331427, 998620358, 998881657, 999115384, 999321600,
  999500366, 999651742, 999775793, 999872579, 999942167, 999984619, 1000000000, 999988377, 999949814, 999884380,
  999792141, 999673165, 999527521, 999355277, 999156503, 998931268, 998679644, 998401701, 998097510, 997767144,
  997410674, 997028174, 996619716, 996185374, 995725222, 995239335, 994727786, 994190652, 993628008, 993039929,
  992426492, 991787773, 991123850, 990434798, 989720696, 988981622, 988217653, 987428868, 986615345, 985777164,
  984914403, 984027141, 983115459, 982179435, 981219151, 980234686, 979226120, 978193535, 977137011, 976056628,
  974952469, 973824615, 972673146, 971498145, 970299693, 969077873, 967832766, 966564454, 965273020, 963958545,
  962621114, 961260807, 959877708, 958471899, 957043464, 955592485, 954119044, 952623226, 951105113, 949564788,
  948002334, 946417835, 944811373, 943183032, 941532896, 939861047, 938167568, 936452544, 934716056, 932958189,
  931179026, 929378650, 927557144, 925714591, 923851075, 921966679, 920061485, 918135578, 916189039, 914221951,
  912234399, 910226463, 908198229, 906149777, 904081190, 901992552, 899883944, 897755450, 895607151, 893439129,
  891251467, 889044316, 886817825, 884572144, 882307420, 880023799, 877721427, 875400449, 873061007, 870703243,
  868327298, 865933312, 863521424, 861091772, 858644492, 856179720, 853697590, 851198236, 848681790, 846148385,
  843598149, 841031214, 838447706, 835847755, 833231485, 830599024, 827950494, 825286021, 822605726, 819909731,
  817198157, 814471124, 811728751, 808971156, 806198455, 803410766, 800608202, 797790880, 794958912, 792112411,
  789251488, 786376256, 783486823, 780583299, 777665792, 774734411, 771789261, 768830448, 765858079, 762872256,
  759873084, 756860665, 753835101, 750796493, 747744941, 744680546, 741603405, 738513618, 735411280, 732296489,
  729169341, 726029931, 722878352, 719714699, 716539064, 713351539, 710152217, 706941187, 703718541, 700484366,
  697238752, 693981787, 690713559, 687434153, 684143656, 680842153, 677529728, 674206467, 670872451, 667527765,
  664172489, 660806706, 657430496, 654043940, 650647116, 647240105, 643822983, 640395830, 636958723, 633511737,
  630054949, 626588434, 623112267, 619626523, 616131275, 612626596, 609112558, 605589234, 602056695, 598515012,
  594964256, 591404495, 587835800, 584258239, 580671880, 577076792, 573473040, 569860692, 566239814, 562610471,
  558972730, 555326653, 551672305, 548009751, 544339053, 540660273, 536973474, 533278718, 529576065, 525865578,
  522147315, 518421336, 514687702, 510946470, 507197699, 503441448, 499677774, 495906734, 492128384, 488342782,
  484557180, 480771578, 476985976, 473200374, 469414772, 465629169, 461843566, 458057963, 454272360, 450486757,
  446701154, 442915551, 439129948, 435344345, 431558742, 427773139, 423987536, 420201933, 416416330, 412630727,
  408845124, 405059521, 401273918, 397488315, 393702712, 389917109, 386131506, 382345903, 378560300, 374774697,
  370989094, 367203491, 363417888, 359632285, 355846682, 352061079, 348275476, 344489873, 340704270, 336918667,
  333133064, 329347461, 325561858, 321776255, 317990652, 314205049, 310419446, 306633843, 302848240, 299062637,
  295277034, 291491431, 287705828, 283920225, 280134622, 276349019, 272563416, 268777813, 264992210, 261206607,
  257421004, 253635401, 249849798, 246064195, 242278592, 238492989, 234707386, 230921783, 227136180, 223350577,
  219564974, 215779371, 211993768, 208208165, 204422562, 200636959, 196851356, 193065753, 189280150, 185494547,
  181708944, 177923341, 174137738, 170352135, 166566532, 162780929, 158995326, 155209723, 151424120, 147638517,
  143852914, 140067311, 136281708, 132496105, 128710502, 124924899, 121139296, 117353693, 113568090, 109782487,
  105996884, 102211281, 98425678, 94640075, 90854472, 87068869, 83283266, 79497663, 75712060, 71926457,
  68140854, 64355251, 60569648, 56784045, 52998442, 49212839, 45427236, 41641633, 37856030, 34070427,
  30284824, 26499221, 22713618, 18928015, 15142412, 11356809, 7571206, 3785603, 0]

private def u130 : List Nat :=
[0, 222891398, 445063289, 666515670, 887248539, 1107261893, 1326555728, 1545130041, 1762984828, 1980120087,
  2196535814, 2412232006, 2627208659, 2841465771, 3055003338, 3267821357, 3479919825, 3691298739, 3901958096, 4111897893,
  4321118128, 4529618798, 4737399901, 4944461434, 5150803396, 5356425784, 5561328596, 5765511831, 5968975488, 6171719565,
  6373744062, 6575048977, 6775634310, 6975500061, 7174646229, 7373072815, 7570779819, 7767767242, 7964035084, 8159583347,
  8354412032, 8548521141, 8741910676, 8934580639, 9126531033, 9317761861, 9508273125, 9698064830, 9887136978, 10075489574,
  10263122622, 10450036126, 10636230092, 10821704524, 11006459427, 11190494807, 11373810670, 11556407022, 11738283869, 11919441218,
  12099879076, 12279597449, 12458596344, 12636875769, 12814435731, 12991276238, 13167397297, 13342798916, 13517481104, 13691443868,
  13864687216, 14037211156, 14209015697, 14380100846, 14550466612, 14720113002, 14889040024, 15057247687, 15224735997, 15391504962,
  15557554590, 15722884886, 15887495858, 16051387512, 16214559854, 16377012889, 16538746622, 16699761057, 16860056198, 17019632048,
  17178488610, 17336625885, 17494043874, 17650742578, 17806721995, 17961982123, 18116522958, 18270344497, 18423446734, 18575829661,
  18727493270, 18878437550, 19028662490, 19178168076, 19326954293, 19475021124, 19622368552, 19768996558, 19914905123, 20060094226,
  20204563847, 20348313964, 20491344555, 20633655598, 20775247071, 20916118951, 21056271216, 21195703844, 21334416812, 21472410098,
  21609683681, 21746237540, 21882071654, 22017186003, 22151580567, 22285255329, 22418210270, 22550445373, 22681960623, 22812756004,
  22942831502, 23072187105, 23200822800, 23328738577, 23455934426, 23582410339, 23708166309, 23833202330, 23957518398, 24081114510,
  24203990664, 24326146860, 24447583098, 24568299382, 24688295715, 24807572103, 24926128553, 25043965074, 25161081676, 25277478371,
  25393155172, 25508112094, 25622349152, 25735866365, 25848663751, 25960741331, 26072099127, 26182737162, 26292655460, 26401854048,
  26510332952, 26618092201, 26725131824, 26831451852, 26937052317, 27041933251, 27146094687, 27249536660, 27352259205, 27454262359,
  27555546158, 27656110640, 27755955843, 27855081805, 27953488566, 28051176164, 28148144640, 28244394033, 28339924383, 28434735730,
  28528828114, 28622201575, 28714856152, 28806791884, 28898008809, 28988506965, 29078286389, 29167347118, 29255689186, 29343312628,
  29430217476, 29516403763, 29601871518, 29686620769, 29770651543, 29853963865, 29936557757, 30018433239, 30099590328, 30180029040,
  30259749387, 30338751378, 30417035020, 30494600314, 30571447260, 30647575853, 30722986084, 30797677939, 30871651401, 30944906447,
  31017443050, 31089261176, 31160360786, 31230741836, 31300404275, 31369348045, 31437573081, 31505079310, 31571866653, 31637935022,
  31703284319, 31767914439, 31831825265, 31895016671, 31957488520, 32019240663, 32080272938, 32140585171, 32200177173, 32259048741,
  32317199654, 32374629673, 32431338578, 32487326168, 32542592258, 32597136679, 32650959279, 32704059921, 32756438489, 32808094878,
  32859028997, 32909240770, 32958730135, 33007497043, 33055541459, 33102863361, 33149462739, 33195339594, 33240493941, 33284925805,
  33328635221, 33371622236, 33413886907, 33455429301, 33496249493, 33536347568, 33575723620, 33614377752, 33652310072, 33689520699,
  33726009757, 33761777378, 33796823700, 33831148868, 33864753033, 33897636350, 33929798980, 33961241089, 33991962847, 34021964428,
  34051246011, 34079807777, 34107649915, 34134772628, 34161176118, 34186860591, 34211826252, 34236073307, 34259601962, 34282412423,
  34304504896, 34325879590, 34346536713, 34366476471, 34385699067, 34404204702, 34421993574, 34439065878, 34455421804, 34471061541,
  34485985271, 34500193172, 34513685418, 34526462177, 34538523611, 34549869876, 34560501122, 34570417495, 34579619134, 34588106171,
  34595878728, 34602936918, 34609280845, 34614910605, 34619826282, 34624027951, 34627515675, 34630289505, 34632349481, 34633695631,
  34634327969, 34634246496, 34633451200, 34631942056, 34629719020, 34626782035, 34623131026, 34618765902, 34613686554, 34607892855,
  34601384660, 34594161802, 34586224095, 34577571332, 34568203284, 34558119700, 34547320304, 34535804796, 34523572850, 34510624114,
  34496958208, 34482574725, 34467473226, 34451653244, 34435114278, 34417855794, 34399877223, 34381177959, 34361757358, 34341614734,
  34320749361, 34299160467, 34276847236, 34253808802, 34230044248, 34205552603, 34180332839, 34154383866, 34127704531, 34100293611,
  34072149811, 34043271756, 34013657986, 33983306951, 33952216999, 33920386369, 33887813180, 33854495415, 33820430904, 33785617303,
  33750052057, 33713737290, 33676675169, 33638867742, 33600316895, 33561024562, 33520992638, 33480223702, 33438718972, 33396480275,
  33353509400, 33309808099, 33265378087, 33220221041, 33174338602, 33127732372, 33080403871, 33032354626, 32983586128, 32934099829,
  32883897144, 32832979450, 32781348038, 32729004209, 32675949225, 32622184310, 32567710650, 32512529342, 32456641494, 32400048176,
  32342750417, 32284749207, 32226045497, 32166640197, 32106534178, 32045728216, 31984223101, 31922019582, 31859118366, 31795520119,
  31731225465, 31666235661, 31600552479, 31534176285, 31467107514, 31399346443, 31330893303, 31261748400, 31191911875, 31121383823,
  31050165025, 30978255476, 30905655124, 30832363869, 30758381563, 30683708008, 30608342956, 30532286241, 30455537512, 30378096365,
  30299962344, 30221135078, 30141614000, 30061398488, 29980488008, 29898881821, 29816579574, 29733580556, 29649883843, 29565488449,
  29480393325, 29394597357, 29308099525, 29220898578, 29132993197, 29044381991, 28955063496, 28865036348, 28774298929, 28682849545,
  28590686419, 28497807956, 28404212350, 28309897304, 28214860852, 28119100839, 28022614841, 27925400651, 27827455617, 27728777381,
  27629363028, 27529209831, 27428314862, 27326675054, 27224287242, 27121148100, 27017254130, 26912601715, 26807187086, 26701006313,
  26594055315, 26486329792, 26377825448, 26268537593, 26158461329, 26047591537, 25935922863, 25823449701, 25710166180, 25596066141,
  25481143123, 25365390334, 25248800716, 25131366712, 25013080349, 24893933199, 24773916333, 24653020270, 24531234922, 24408549520,
  24284952567, 24160431645, 24034973348, 23908563125, 23781185079, 23652821725, 23523453619, 23393058920, 23261612717, 23129085312,
  22996082259, 22862611480, 22728659596, 22594207622, 22459263501, 22323824351, 22187980868, 22051558751, 21914638286, 21777216462,
  21639290225, 21500856481, 21361912091, 21222453874, 21082478603, 20941977104, 20800951963, 20659399813, 20517317236, 20374700766,
  20231546882, 20087845823, 19943600161, 19798806214, 19653460257, 19507558482, 19361090567, 19214059071, 19066460030, 18918289388,
  18769543037, 18620216802, 18470306440, 18319807634, 18168709070, 18017013221, 17864715550, 17711811437, 17558296182, 17404165004,
  17249500809, 17094371975, 16938597163, 16782185986, 16625118165, 16467388200, 16309005878, 16149950111, 15990215105, 15829889978,
  15668873536, 15507159599, 15344741891, 15181613975, 15017769295, 14853201173, 14687919907, 14521901335, 14355138335, 14187623591,
  14019367657, 13850344854, 13680547392, 13509985978, 13338633675, 13166539676, 12993657122, 12819957758, 12645432578, 12470072304,
  12293867440, 12116829096, 11938926360, 11760148952, 11580486330, 11399927615, 11218484118, 11036121824, 10852828878, 10668593091,
  10483436205, 10297329070, 10110206303, 9922108452, 9733009045, 9542870966, 9351720076, 9159496214, 8966234804, 8771861450,
  8576397354, 8379813724, 8182089737, 7983209484, 7783148691, 7581881881, 7379390156, 7175649882, 6970636560, 6764326464,
  6556687285, 6347714985, 6137354234, 5925573204, 5712338335, 5497613894, 5281361686, 5063541932, 4844111076, 4623023693,
  4400230444, 4175689883, 3949330146, 3721089434, 3490900720, 3258690481, 3024378028, 2787874935, 2549082642, 2307895587,
  2064182676, 1817802945, 1568594290, 1316367127, 1060898934, 801918051, 539092699, 272002413, 0]

private def c169_out : List Nat :=
[0, 201343809, 402051611, 602123113, 801558024, 1000356053, 1198516910, 1396040307, 1592925956, 1789173570,
  1984782863, 2179753551, 2374085350, 2567777977, 2760831151, 2953244592, 3145018022, 3336151162, 3526643736, 3716495469,
  3905706086, 4094275315, 4282202885, 4469488526, 4656131968, 4842132945, 5027491190, 5212206439, 5396278428, 5579706896,
  5762491582, 5944632227, 6126128573, 6306980365, 6487187347, 6666749266, 6845665870, 7023936908, 7201562131, 7378541291,
  7554874141, 7730560437, 7905599934, 8079992390, 8253737564, 8426835215, 8599285105, 8771086997, 8942240654, 9112745842,
  9282602326, 9451809873, 9620368252, 9788277233, 9955536586, 10122146083, 10288105496, 10453414599, 10618073166, 10782080972,
  10945437794, 11108143409, 11270197595, 11431600130, 11592350793, 11752449365, 11911895625, 12070689355, 12228830336, 12386318349,
  12543153177, 12699334603, 12854862409, 13009736378, 13163956293, 13317521937, 13470433093, 13622689544, 13774291072, 13925237461,
  14075528492, 14225163947, 14374143607, 14522467253, 14670134665, 14817145621, 14963499900, 15109197280, 15254237536, 15398620443,
  15542345775, 15685413304, 15827822800, 15969574032, 16110666767, 16251100770, 16390875803, 16529991627, 16668448000, 16806244676,
  16943381408, 17079857945, 17215674033, 17350829414, 17485323826, 17619157004, 17752328677, 17884838571, 18016686407, 18147871899,
  18278394756, 18408254682, 18537451373, 18665984517, 18793853796, 18921058903, 19047599548, 19173475457, 19298686368, 19423232031,
  19547112209, 19670326677, 19792875221, 19914757640, 20035973743, 20156523351, 20276406295, 20395622418, 20514171572, 20632053622,
  20749268441, 20865815913, 20981695931, 21096908398, 21211453227, 21325330340, 21438539667, 21551081148, 21662954732, 21774160377,
  21884698049, 21994567723, 22103769382, 22212303016, 22320168623, 22427366209, 22533895786, 22639757374, 22744950999, 22849476695,
  22953334502, 23056524466, 23159046640, 23260901083, 23362087859, 23462607039, 23562458700, 23661642924, 23760159798, 23858009413,
  23955191870, 24051707270, 24147555719, 24242737329, 24337252215, 24431100497, 24524282298, 24616797746, 24708646972, 24799830111,
  24890347301, 24980198682, 25069384399, 25157904600, 25245759434, 25332949053, 25419473612, 25505333268, 25590528180, 25675058508,
  25758924415, 25842126066, 25924663625, 26006537260, 26087747138, 26168293428, 26248176300, 26327395923, 26405952469, 26483846107,
  26561077009, 26637645345, 26713551286, 26788795002, 26863376665, 26937296453, 27010554541, 27083151105, 27155086317, 27226360348,
  27296973366, 27366925539, 27436217030, 27504848003, 27572818620, 27640129039, 27706779415, 27772769899, 27838100638, 27902771775,
  27966783450, 28030135799, 28092828952, 28154863036, 28216238172, 28276954476, 28337012059, 28396411027, 28455151480, 28513233514,
  28570657218, 28627422677, 28683529967, 28738979157, 28793770310, 28847903481, 28901378717, 28954196058, 29006355534, 29057857167,
  29108700970, 29158886949, 29208415098, 29257285401, 29305497835, 29353052365, 29399948945, 29446187518, 29491768016, 29536690357,
  29580954450, 29624560188, 29667507453, 29709796113, 29751426022, 29792397020, 29832708930, 29872361562, 29911354709, 29949688148,
  29987361637, 30024374918, 30060727714, 30096419728, 30131450644, 30165820126, 30199527817, 30232573337, 30264956282, 30296676225,
  30327732714, 30358125269, 30387853383, 30416916520, 30445314115, 30473045571, 30500110257, 30526507508, 30552236621, 30577296853,
  30601687422, 30625407500, 30648456212, 30670832633, 30692535784, 30713564628, 30733918064, 30753594922, 30772593955, 30790913832,
  30808553126, 30825510300, 30841783686, 30857375024, 30872286399, 30886520045, 30900077624, 30912960777, 30925171100, 30936710193,
  30947579637, 30957780991, 30967315794, 30976185538, 30984391722, 30991935824, 30998819301, 31005043590, 31010610081, 31015520116,
  31019775071, 31023376357, 31026325252, 31028622989, 31030270889, 31031270226, 31031622281, 31031328456, 31030389933, 31028807844,
  31026583330, 31023717569, 31020211659, 31016066678, 31011283683, 31005863710, 30999807773, 30993116897, 30985792084, 30977834285,
  30969244430, 30960023458, 30950172287, 30939691876, 30928583100, 30916846716, 30904483524, 30891494301, 30877880357, 30863641963,
  30848779863, 30833294778, 30817187408, 30800458430, 30783108498, 30765138245, 30746548279, 30727339150, 30707511422, 30687065635,
  30666002305, 30644321924, 30622024961, 30599111825, 30575582937, 30551438693, 30526679466, 30501305604, 30475317391, 30448715125,
  30421499079, 30393669499, 30365226607, 30336170599, 30306501643, 30276219881, 30245325388, 30213818253, 30181698537, 30148966273,
  30115621467, 30081664097, 30047094630, 30011913935, 29976121805, 29939718088, 29902702515, 29865074786, 29826834659, 29787981771,
  29748515724, 29708436652, 29667744089, 29626437534, 29584516452, 29541980274, 29498828395, 29455060174, 29410675035, 29365672262,
  29320051101, 29273810760, 29226950512, 29179469485, 29131366764, 29082641503, 29033292703, 28983319660, 28932721398, 28881496779,
  28829644619, 28777163685, 28724052696, 28670310444, 28615935546, 28560926564, 28505282008, 28449000331, 28392080064, 28334519543,
  28276317045, 28217470785, 28157979117, 28097840231, 28037051942, 27975612318, 27913519280, 27850770543, 27787363988, 27723297153,
  27658567799, 27593173260, 27527111011, 27460378373, 27392972558, 27324890700, 27256129806, 27186686751, 27116558316, 27045741160,
  26974231818, 26902026704, 26829122061, 26755514131, 26681198851, 26606171992, 26530429153, 26453965745, 26376776981, 26298857865,
  26220203174, 26140807447, 26060664960, 25979769779, 25898115579, 25815695705, 25732503143, 25648530487, 25563769893, 25478213040,
  25391851071, 25304674555, 25216673337, 25127836485, 25038152168, 24947607498, 24856188337, 24763879010, 24670661952, 24576517170,
  24481420580, 24385934449, 24290118616, 24194000327, 24097485160, 24000571313, 23903252698, 23805531739, 23707406577, 23608875331,
  23509936102, 23410582582, 23310817222, 23210638061, 23110043117, 23009030389, 22907593332, 22805725316, 22703433383, 22600724660,
  22497578536, 22393988152, 22289970055, 22185517354, 22080632588, 21975337446, 21869596153, 21763401565, 21656756174, 21549667407,
  21442123059, 21334120700, 21225657862, 21116732067, 21007340795, 20897486601, 20787166935, 20676374044, 20565105272, 20453363207,
  20341145160, 20228459052, 20115291500, 20001623518, 19887463044, 19772807195, 19657746663, 19542107145, 19425968925, 19309328987,
  19192184276, 19074531693, 18956368097, 18837690303, 18718495082, 18598773255, 18478527407, 18357754166, 18236450111, 18114611771,
  17992235624, 17869311903, 17745843178, 17621825763, 17497255928, 17372129862, 17246437239, 17120180613, 16993356017, 16865959390,
  16737986620, 16609433528, 16480295865, 16350569311, 16220242547, 16089318041, 15957791250, 15825657550, 15692912236, 15559550521,
  15425655306, 15291294964, 15156288150, 15020644472, 14884343644, 14747380160, 14609763801, 14471473473, 14332503376, 14192942620,
  14052690006, 13911739346, 13770084357, 13627718594, 13484635494, 13340828372, 13196307517, 13051048759, 12905044967, 12758288817,
  12610790855, 12462525392, 12313484628, 12163679262, 12013082345, 11861743061, 11709614540, 11556668515, 11402895969, 11248287613,
  11092833939, 10936546044, 10779393004, 10621364524, 10462450049, 10302638685, 10141941727, 9980325147, 9817777072, 9654285296,
  9489871544, 9324506647, 9158125204, 8990767743, 8822407771, 8653008151, 8482594720, 8311107294, 8138581271, 7964942231,
  7790211347, 7614359798, 7437366730, 7259216202, 7079883906, 6899344329, 6717578535, 6534562849, 6350272729, 6164684403,
  5977765511, 5789511964, 5599868374, 5408802852, 5216281772, 5022269330, 4826727252, 4629615674, 4430890948, 4230507546,
  4028416017, 3824574788, 3618911855, 3411365262, 3201867801, 2990345746, 2776718171, 2560896375, 2342781471, 2122267508,
  1899222915, 1673506129, 1444954280, 1213376760, 978549615, 740199037, 497989665, 251493871, 0]

private def c170_out : List Nat :=
[0, 187977599, 375350425, 562118439, 748281602, 933839876, 1118793225, 1303141613, 1486885005, 1670023369,
  1852556671, 2034484881, 2215807968, 2396525903, 2576638658, 2756146205, 2935048518, 3113345572, 3291037342, 3468123805,
  3644604939, 3820480722, 3995751134, 4170416154, 4344475764, 4517929947, 4690778685, 4863021962, 5034659762, 5205692071,
  5376118876, 5545940163, 5715155920, 5883766135, 6051770798, 6219169898, 6385963426, 6552151373, 6717733731, 6882710491,
  7047081646, 7210847189, 7374007114, 7536561414, 7698510084, 7859853118, 8020590510, 8180722256, 8340248351, 8499168790,
  8657483568, 8815192681, 8972296124, 9128793893, 9284685983, 9439972390, 9594653108, 9748728132, 9902197457, 10055061077,
  10207318986, 10358971176, 10510017641, 10660458373, 10810293364, 10959522604, 11108146083, 11256163791, 11403575716, 11550381846,
  11696582166, 11842176662, 11987165318, 12131548117, 12275325040, 12418496068, 12561061178, 12703020347, 12844373551, 12985120763,
  13125261954, 13264797094, 13403726149, 13542049086, 13679765866, 13816876451, 13953380798, 14089278862, 14224570596, 14359255949,
  14493334867, 14626807294, 14759673169, 14891932429, 15023585006, 15154630829, 15285069822, 15414901906, 15544126997, 15672745006,
  15800755840, 15928159399, 16054955580, 16181144272, 16306725360, 16431698722, 16556064228, 16679821743, 16802971122, 16925512214,
  17047444859, 17168768887, 17289484137, 17409590459, 17529087714, 17647975774, 17766254522, 17883923847, 18000983649, 18117433835,
  18233274320, 18348505028, 18463125889, 18577136843, 18690537836, 18803328822, 18915509763, 19027080626, 19138041386, 19248392025,
  19358132531, 19467262899, 19575783131, 19683693233, 19790993217, 19897683103, 20003762916, 20109232687, 20214092453, 20318342256,
  20421982142, 20525012164, 20627432378, 20729242846, 20830443633, 20931034810, 21031016450, 21130388632, 21229151439, 21327304957,
  21424849275, 21521784488, 21618110692, 21713827988, 21808936480, 21903436274, 21997327480, 22090610209, 22183284579, 22275350708,
  22366808715, 22457658722, 22547900854, 22637535236, 22726561997, 22814981266, 22902793174, 22989997854, 23076595440, 23162586067,
  23247969872, 23332746991, 23416917562, 23500481723, 23583439613, 23665791371, 23747537137, 23828677050, 23909211249, 23989139873,
  24068463060, 24147180949, 24225293678, 24302801383, 24379704200, 24456002264, 24531695708, 24606784665, 24681269265, 24755149637,
  24828425909, 24901098205, 24973166652, 25044631380, 25115492515, 25185750181, 25255404499, 25324455586, 25392903557, 25460748521,
  25527990585, 25594629854, 25660666430, 25726100410, 25790931885, 25855160943, 25918787666, 25981812131, 26044234410, 26106054570,
  26167272672, 26227888772, 26287902919, 26347315156, 26406125520, 26464334042, 26521940746, 26578945650, 26635348767, 26691150100,
  26746349647, 26800947396, 26854943327, 26908337412, 26961129615, 27013319891, 27064908185, 27115894432, 27166278560, 27216060484,
  27265240111, 27313817337, 27361792047, 27409164115, 27455933404, 27502099765, 27547663036, 27592623042, 27636979597, 27680732500,
  27723881537, 27766426480, 27808367086, 27849703097, 27890434240, 27930560225, 27970080746, 28008995481, 28047304088, 28085006209,
  28122101465, 28158589459, 28194469773, 28229741970, 28264405589, 28298460147, 28331905138, 28364740031, 28396964270, 28428577271,
  28459578423, 28489967086, 28519742590, 28548904233, 28577451279, 28605382958, 28632698462, 28659396943, 28685477513, 28710939238,
  28735781139, 28760002186, 28783601295, 28806577324, 28828929067, 28850655250, 28871754523, 28892225452, 28912066507, 28931276050,
  28949852311, 28967796734, 28985110745, 29001796112, 29017854754, 29033288023, 29048097252, 29062283732, 29075848759, 29088793610,
  29101119546, 29112827807, 29123919589, 29134396096, 29144258513, 29153508007, 29162145726, 29170172772, 29177590202, 29184399109,
  29190600620, 29196195736, 29201185410, 29205570688, 29209352568, 29212532059, 29215110290, 29217088173, 29218466573, 29219246365,
  29219428462, 29219013700, 29218002896, 29216396847, 29214196331, 29211402107, 29208014944, 29204035593, 29199464753, 29194303104,
  29188551337, 29182210124, 29175280178, 29167762131, 29159656499, 29150963841, 29141684696, 29131820133, 29121370190, 29110335378,
  29098716185, 29086513079, 29073726508, 29060356898, 29046404654, 29031870160, 29016753743, 29001055743, 28984776480, 28967916250,
  28950475327, 28932453964, 28913852354, 28894670705, 28874909201, 28854568003, 28833647249, 28812147016, 28790067395, 28767408453,
  28744170233, 28720352753, 28695956007, 28670979964, 28645424568, 28619289695, 28592575239, 28565281066, 28537407015, 28508952901,
  28479918509, 28450304114, 28420110393, 28389336950, 28357983449, 28326049437, 28293534430, 28260438006, 28226759620, 28192498697,
  28157655189, 28122228454, 28086217816, 28049622566, 28012441963, 27974675230, 27936321556, 27897380195, 27857850263, 27817730840,
  27777020968, 27735719757, 27693826170, 27651339132, 27608257635, 27564580521, 27520306926, 27475435716, 27429965598, 27383895232,
  27337223234, 27289948169, 27242068678, 27193583228, 27144490233, 27094788055, 27044475002, 26993549458, 26942009616, 26889853610,
  26837079514, 26783685540, 26729669739, 26675029790, 26619763622, 26563869023, 26507343573, 26450185020, 26392390770, 26333958453,
  26274885275, 26215168584, 26154805572, 26093793327, 26032128859, 25969809054, 25906830664, 25843190351, 25778884655, 25713909995,
  25648262668, 25581938805, 25514934535, 25447245683, 25378867911, 25309796711, 25240027388, 25169555051, 25098374603, 25026480721,
  24953867844, 24880530154, 24806461622, 24731655831, 24656106038, 24579805143, 24502745656, 24424919653, 24346318736, 24266933974,
  24186755866, 24105774193, 24023977963, 23941355291, 23857893240, 23773577632, 23688392761, 23602321043, 23515342480, 23427433005,
  23339135730, 23250448914, 23161432396, 23072113421, 22982397569, 22892283037, 22801763736, 22710842091, 22619516243, 22527784312,
  22435644397, 22343090191, 22250124145, 22156744299, 22062948670, 21968735257, 21874097515, 21779028813, 21683536195, 21587626787,
  21491279977, 21394488907, 21297270125, 21199616738, 21101531286, 21003035459, 20904093481, 20804698208, 20704852131, 20604562679,
  20503817646, 20402614602, 20300951078, 20198824597, 20096232640, 19993177760, 19889657409, 19785663833, 19681194376, 19576251626,
  19470832894, 19364946101, 19258577864, 19151709196, 19044348037, 18936491503, 18828230286, 18719390083, 18610051177, 18500210554,
  18389865157, 18279011889, 18167647608, 18055769129, 17943373222, 17830450710, 17717004176, 17603030249, 17488525508, 17373486483,
  17257909650, 17141785244, 17025115833, 16907897732, 16790127212, 16671800461, 16552907152, 16433449841, 16313424559, 16192827247,
  16071653792, 15949900014, 15827561666, 15704634426, 15581106976, 15456981784, 15332254307, 15206919921, 15080973921, 14954411521,
  14827315621, 14699754594, 14571547095, 14442702731, 14313201218, 14183037049, 14052220005, 13920728992, 13788558210, 13655796769,
  13522343470, 13388192125, 13253336450, 13117770002, 12981486216, 12844478408, 12706756867, 12568297423, 12429092946, 12289136111,
  12148437464, 12006971315, 11864729865, 11721723813, 11577926211, 11433386241, 11288057034, 11141910323, 10994937092, 10847128051,
  10698473692, 10548985112, 10398631386, 10247402220, 10095287059, 9942275009, 9788377366, 9633560100, 9477811339, 9321118878,
  9163504441, 9004938859, 8845356731, 8684798585, 8523237927, 8360637622, 8197023505, 8032335393, 7866608685, 7699768959,
  7531837389, 7362785154, 7192591401, 7021240188, 6848707207, 6674966945, 6500000466, 6323784095, 6146293289, 5967504278,
  5787384701, 5605930469, 5423086194, 5238819986, 5053098221, 4865885093, 4677142330, 4486830067, 4294904656, 4101320569,
  3906028354, 3708986439, 3510122821, 3309375542, 3106677395, 2901954654, 2695126393, 2486103911, 2274788322, 2061073674,
  1844828395, 1625910924, 1404158390, 1179380185, 951352355, 719801092, 484391035, 244694556, 0]

private def c171_out : List Nat :=
[0, 185784438, 370971165, 555560169, 739551440, 922944968, 1105740743, 1287938758, 1469539005, 1650541477,
  1830946168, 2010753074, 2189962189, 2368573511, 2546587036, 2724002762, 2900820688, 3077040812, 3252663135, 3427687657,
  3602114380, 3775943305, 3949174435, 4121807773, 4293843323, 4465281089, 4636121076, 4806363289, 4976007735, 5145054420,
  5313503351, 5481354535, 5648607981, 5815263696, 5981321689, 6146781969, 6311644545, 6475909427, 6639576624, 6802646147,
  6965118005, 7126992208, 7288268767, 7448947692, 7609028993, 7768512680, 7927398764, 8085687255, 8243378162, 8400471496,
  8556967265, 8712865479, 8868166147, 9022869278, 9176974879, 9330482958, 9483393522, 9635706577, 9787422129, 9938540183,
  10089060743, 10238983812, 10388309393, 10537037488, 10685168097, 10832701220, 10979636854, 11125974997, 11271715645, 11416858792,
  11561404431, 11705352553, 11848703148, 11991456204, 12133611708, 12275169644, 12416129994, 12556492739, 12696257857, 12835425324,
  12973995113, 13111967196, 13249341542, 13386118116, 13522296881, 13657877798, 13792860824, 13927245912, 14061033013, 14194222075,
  14326813040, 14458805848, 14590200435, 14720996732, 14851194666, 14980794160, 15109795132, 15238197494, 15366001153, 15493206012,
  15619811967, 15745818908, 15871226719, 15996035276, 16120244450, 16243854102, 16366864087, 16489274250, 16611084426, 16732294461,
  16852904209, 16972913533, 17092322307, 17211130417, 17329337756, 17446944226, 17563949738, 17680354209, 17796157565, 17911359738,
  18025960669, 18139960305, 18253358601, 18366155519, 18478351026, 18589945098, 18700937716, 18811328867, 18921118544, 19030306748,
  19138893484, 19246878763, 19354262602, 19461045023, 19567226054, 19672805728, 19777784085, 19882161168, 19985937024, 20089111707,
  20191685275, 20293657788, 20395029313, 20495799918, 20595969678, 20695538669, 20794506973, 20892874673, 20990641858, 21087808618,
  21184375048, 21280341245, 21375707310, 21470473346, 21564639458, 21658205753, 21751172345, 21843539345, 21935306869, 22026475033,
  22117043955, 22207013756, 22296384557, 22385156482, 22473329655, 22560904202, 22647880250, 22734257926, 22820037359, 22905218678,
  22989802013, 23073787493, 23157175249, 23239965411, 23322158110, 23403753476, 23484751639, 23565152728, 23644956873, 23724164201,
  23802774840, 23880788917, 23958206557, 24035027885, 24111253023, 24186882092, 24261915212, 24336352501, 24410194075, 24483440048,
  24556090534, 24628145651, 24699605514, 24770470235, 24840739922, 24910414680, 24979494611, 25047979813, 25115870379, 25183166403,
  25249867972, 25315975171, 25381488078, 25446406768, 25510731310, 25574461767, 25637598199, 25700140659, 25762089195, 25823443848,
  25884204654, 25944371644, 26003944840, 26062924259, 26121309912, 26179101803, 26236299931, 26292904286, 26348914851, 26404331600,
  26459154500, 26513383509, 26567018577, 26620059645, 26672506644, 26724359496, 26775618113, 26826282398, 26876352244, 26925827532,
  26974708133, 27022993909, 27070684708, 27117780367, 27164280711, 27210185551, 27255494688, 27300207907, 27344324981, 27387845668,
  27430769712, 27473096841, 27514826770, 27555959196, 27596493800, 27636430246, 27675768181, 27714507233, 27752647012, 27790187108,
  27827127091, 27863466511, 27899204896, 27934341751, 27968876559, 28002808778, 28036137840, 28068863151, 28100984089, 28132500004,
  28163410216, 28193714012, 28223410648, 28252499344, 28280979282, 28308849607, 28336109423, 28362757788, 28388793716, 28414216170,
  28439024059, 28463216236, 28486791491, 28509748545, 28532086044, 28553802551, 28574896534, 28595366355, 28615210245, 28634429607,
  28653025825, 28671000265, 28688354636, 28705090794, 28721210034, 28736713632, 28751602822, 28765878843, 28779542918, 28792596250,
  28805040025, 28816875386, 28828103481, 28838725442, 28848742382, 28858155396, 28866965535, 28875173804, 28882781243, 28889788929,
  28896197811, 28902008793, 28907222870, 28911840991, 28915864115, 28919293321, 28922129473, 28924373389, 28926025896, 28927087859,
  28927560068, 28927443293, 28926738286, 28925445779, 28923566486, 28921101132, 28918050421, 28914415009, 28910195533, 28905392640,
  28900006959, 28894039160, 28887489833, 28880359451, 28872648533, 28864357576, 28855487606, 28846038623, 28836011097, 28825405477,
  28814222192, 28802461650, 28790124238, 28777210323, 28763720250, 28749654309, 28735012803, 28719796014, 28704004202, 28687637606,
  28670696441, 28653180866, 28635091052, 28616427149, 28597189283, 28577377558, 28556992017, 28536032718, 28514499694, 28492392955,
  28469712486, 28446458250, 28422630183, 28398228197, 28373252138, 28347701868, 28321577223, 28294878012, 28267604019, 28239755000,
  28211331198, 28182333255, 28152760747, 28122613311, 28091890465, 28060591699, 28028716563, 27996264487, 27963234869, 27929627632,
  27895442108, 27860677597, 27825333366, 27789408648, 27752902644, 27715814518, 27678143501, 27639888686, 27601049131, 27561623855,
  27521611945, 27481012344, 27439823955, 27398045749, 27355676547, 27312715463, 27269161344, 27225012876, 27180268702, 27134927418,
  27088987572, 27042447786, 26995306510, 26947562141, 26899213025, 26850257453, 26800693793, 26750520223, 26699734863, 26648335772,
  26596321146, 26543689024, 26490437072, 26436563206, 26382065201, 26326940627, 26271187220, 26214802376, 26157783715, 26100128433,
  26041833869, 25982897208, 25923315529, 25863085835, 25802205005, 25740669787, 25678476837, 25615622691, 25552103764, 25487916351,
  25423056581, 25357520580, 25291304174, 25224403027, 25156812630, 25088528294, 25019545131, 24949858049, 24879461732, 24808350627,
  24736518925, 24663960607, 24590669270, 24516638185, 24441860270, 24366328052, 24290033629, 24212968627, 24135124142, 24056490703,
  23977058125, 23896815454, 23815750848, 23733851420, 23651103048, 23567490092, 23482995042, 23397597990, 23311274982, 23224565905,
  23137469027, 23049982608, 22962166487, 22874047909, 22785532454, 22696618319, 22607299415, 22517578168, 22427452718, 22336921184,
  22245981666, 22154627857, 22062862208, 21970682759, 21878087527, 21785074511, 21691637166, 21597768861, 21503476640, 21408767629,
  21313621216, 21218030543, 21122012158, 21025559168, 20928674113, 20831378683, 20733637102, 20635442226, 20536796546, 20437707491,
  20338162855, 20238160208, 20137697081, 20036770997, 19935379437, 19833524954, 19731205000, 19628411821, 19525142761, 19421400408,
  19317182073, 19212495677, 19107327837, 19001659566, 18895498804, 18788842667, 18681781847, 18574142041, 18466003532, 18357363306,
  18248218306, 18138565435, 18028401551, 17917723469, 17806527959, 17694805844, 17582559707, 17469786177, 17356481833, 17242643205,
  17128266769, 17013342760, 16897873746, 16781856042, 16665285919, 16548159565, 16430466653, 16312209739, 16193384854, 16073987939,
  15954014881, 15833461500, 15712323549, 15590596707, 15468269654, 15345344859, 15221817779, 15097683790, 14972938187, 14847576184,
  14721680681, 14595320051, 14468312949, 14340668982, 14212367866, 14083404094, 13953787447, 13823496831, 13692526446, 13560965402,
  13428712500, 13295761552, 13162106275, 13027740224, 12892656836, 12756849425, 12620328282, 12483069235, 12345065155, 12206308717,
  12066810467, 11926544715, 11785503662, 11643698007, 11501100802, 11357761229, 11213632419, 11068686105, 10922913271, 10776304627,
  10628850665, 10480562482, 10331409153, 10181380384, 10030465621, 9878653968, 9725956722, 9572339853, 9417791489, 9262299425,
  9105885385, 8948520200, 8790138469, 8630780720, 8470420459, 8309020551, 8146606831, 7983119116, 7818592805, 7652953476,
  7486222303, 7318370465, 7149377109, 6979226293, 6807893709, 6635353844, 6461587762, 6286571788, 6110281379, 5932692765,
  5753773585, 5573519750, 5391875872, 5208810061, 5024288693, 4838275962, 4650733596, 4461621730, 4270896716, 4078513026,
  3884421208, 3688579690, 3490916469, 3291369587, 3089871837, 2886349493, 2680721629, 2472899544, 2262784352, 2050270101,
  1835225219, 1617508145, 1396956008, 1173378200, 946550767, 716199901, 481990241, 243494159, 0]

private def c172_m0 : List Nat :=
[0, 183949428, 367306807, 550072149, 732245467, 913826772, 1094816079, 1275213401, 1455018753, 1634232151,
  1812853610, 1990883146, 2168320777, 2345166520, 2521420393, 2697082415, 2872152605, 3046630982, 3220517567, 3393812380,
  3566515443, 3738626777, 3910146404, 4081074346, 4251410627, 4421155269, 4590308296, 4758869732, 4926839601, 5094217927,
  5261004735, 5427200050, 5592803897, 5757816301, 5922237288, 6086066883, 6249305111, 6411951997, 6574007567, 6735471846,
  6896344859, 7056626632, 7216317189, 7375416555, 7533924754, 7691841810, 7849167747, 8005902589, 8162046358, 8317599077,
  8472560767, 8626931450, 8780711147, 8933899877, 9086497660, 9238504514, 9389920457, 9540745505, 9690979674, 9840622979,
  9989675434, 10138137051, 10286007841, 10433287814, 10579976978, 10726075341, 10871582908, 11016499683, 11160825669, 11304560867,
  11447705275, 11590258890, 11732221707, 11873593719, 12014374917, 12154565289, 12294164821, 12433173497, 12571591298, 12709418202,
  12846654185, 12983299220, 13119353276, 13254816319, 13389688313, 13523969217, 13657658988, 13790757577, 13923264934, 14055181002,
  14186505722, 14317239030, 14447380857, 14576931129, 14705889767, 14834256687, 14962031799, 15089215008, 15215806212, 15341805304,
  15467212168, 15592026682, 15716248717, 15839878134, 15962914787, 16085358520, 16207209186, 16328466647, 16449130772, 16569201440,
  16688678540, 16807561972, 16925851644, 17043547471, 17160649376, 17277157289, 17393071147, 17508390895, 17623116485, 17737247874,
  17850785027, 17963727916, 18076076517, 18187830815, 18298990800, 18409556467, 18519527817, 18628904857, 18737687600, 18845876063,
  18953470269, 19060470245, 19166876025, 19272687648, 19377905157, 19482528600, 19586558028, 19689993499, 19792835072, 19895082813,
  19996736789, 20097797072, 20198263737, 20298136863, 20397416533, 20496102832, 20594195848, 20691695672, 20788602399, 20884916126,
  20980636953, 21075764982, 21170300318, 21264243066, 21357593339, 21450351246, 21542516900, 21634090416, 21725071909, 21815461497,
  21905259298, 21994465432, 22083080021, 22171103186, 22258535050, 22345375736, 22431625369, 22517284073, 22602351973, 22686829194,
  22770715861, 22854012099, 22936718033, 23018833788, 23100359487, 23181295254, 23261641211, 23341397480, 23420564182, 23499141437,
  23577129363, 23654528078, 23731337697, 23807558334, 23883190101, 23958233108, 24032687463, 24106553272, 24179830642, 24252519682,
  24324620498, 24396133194, 24467057870, 24537394622, 24607143542, 24676304720, 24744878240, 24812864186, 24880262637, 24947073667,
  25013297347, 25078933741, 25143982908, 25208444903, 25272319775, 25335607567, 25398308318, 25460422059, 25521948816, 25582888609,
  25643241452, 25703007351, 25762186307, 25820778314, 25878783360, 25936201426, 25993032484, 26049276498, 26104933425, 26160003212,
  26214485800, 26268381118, 26321689088, 26374409621, 26426542619, 26478087976, 26529045573, 26579415281, 26629196962, 26678390467,
  26726995634, 26775012290, 26822440250, 26869279315, 26915529276, 26961189908, 27006260975, 27050742224, 27094633390, 27137934193,
  27180644336, 27222763508, 27264291380, 27305227607, 27345571827, 27385323660, 27424482706, 27463048546, 27501020742, 27538398836,
  27575182347, 27611370773, 27646963588, 27681960243, 27716360162, 27750162744, 27783367360, 27815973353, 27847980036, 27879386691,
  27910192567, 27940396878, 27969998802, 27998997479, 28027392006, 28055181439, 28082364787, 28108941011, 28134909017, 28160267655,
  28185015713, 28209151911, 28232674896, 28255583231, 28277875386, 28299549726, 28320604485, 28341041031, 28360860714, 28380064865,
  28398654799, 28416632169, 28433998779, 28450755872, 28466904674, 28482446368, 28497382144, 28511713176, 28525440618, 28538565608,
  28551089239, 28563012614, 28574336816, 28585062912, 28595191950, 28604724934, 28613662824, 28622006616, 28629757340, 28636915901,
  28643483159, 28649460065, 28654847525, 28659646454, 28663857888, 28667482648, 28670521510, 28672975259, 28674844719, 28676130639,
  28676833748, 28676954758, 28676494361, 28675453231, 28673832054, 28671631495, 28668852172, 28665494683, 28661559637, 28657047625,
  28651959280, 28646295154, 28640055685, 28633241355, 28625852626, 28617890484, 28609354897, 28600246300, 28590565107, 28580311713,
  28569486491, 28558089795, 28546121958, 28533583293, 28520474056, 28506794518, 28492544929, 28477725516, 28462336487, 28446378026,
  28429850260, 28412753331, 28395087357, 28376852436, 28358048641, 28338675986, 28318734499, 28298224185, 28277145025, 28255496977,
  28233279974, 28210493926, 28187138717, 28163214167, 28138720110, 28113656356, 28088022689, 28061818866, 28035044619, 28007700162,
  27979786106, 27951302004, 27922247467, 27892621992, 27862425045, 27831656153, 27800314723, 27768400131, 27735912276, 27702850468,
  27669213985, 27635002074, 27600213948, 27564848786, 27528905734, 27492384002, 27455282665, 27417600760, 27379337289, 27340491320,
  27301061778, 27261047547, 27220447582, 27179260686, 27137485956, 27095122221, 27052168152, 27008622376, 26964483473, 26919749978,
  26874420497, 26828493465, 26781967267, 26734840235, 26687110648, 26638776861, 26589837039, 26540289290, 26490131662, 26439362341,
  26387979353, 26335980356, 26283363256, 26230125819, 26176265607, 26121780346, 26066667427, 26010924460, 25954548637, 25897537289,
  25839887596, 25781596633, 25722661398, 25663078767, 25602845484, 25541958203, 25480413459, 25418207666, 25355337119, 25291797947,
  25227586278, 25162697940, 25097128600, 25030873755, 24963928719, 24896288613, 24827948352, 24758902628, 24689145899, 24618672368,
  24547476030, 24475550496, 24402889054, 24329484640, 24255329803, 24180416664, 24104736875, 24028281561, 23951041283, 23873005892,
  23794164475, 23714505235, 23634015335, 23552680712, 23470485792, 23387413142, 23303442944, 23218551357, 23133275405, 23047613384,
  22961563562, 22875124199, 22788355134, 22701283613, 22613815214, 22525948135, 22437676288, 22349002097, 22259923703, 22170439225,
  22080546764, 21990240012, 21899521419, 21808389026, 21716840850, 21624874890, 21532484601, 21439663353, 21346418188, 21252756233,
  21158656877, 21064113261, 20969141932, 20873735999, 20777898001, 20681649627, 20584955102, 20487807282, 20390208659, 20292166660,
  20193669080, 20094713489, 19995297419, 19895418392, 19795073888, 19694266461, 19592993563, 19491247440, 19389025436, 19286330139,
  19183158860, 19079519520, 18975398736, 18870777522, 18765663816, 18660054735, 18554040971, 18447448221, 18340356769, 18232763599,
  18124665656, 18016059841, 17906943013, 17797311987, 17687163534, 17576488475, 17465289395, 17353562922, 17241305635, 17128514063,
  17015184684, 16901307731, 16786885773, 16671915126, 16556392059, 16440312761, 16323666905, 16206457047, 16088679219, 15970329360,
  15851403358, 15731897034, 15611806139, 15491126353, 15369846357, 15247968619, 15125488596, 15002401664, 14878703118, 14754388171,
  14629539724, 14504226150, 14378266104, 14251669194, 14124415134, 13996498418, 13867928827, 13738685267, 13608761938, 13478247950,
  13347042104, 13215138212, 13082529991, 12949210996, 12815174664, 12680414309, 12544940222, 12408728232, 12271771208, 12134061826,
  11995610632, 11856391937, 11716397941, 11575639343, 11434089194, 11291796678, 11148714925, 11004815668, 10860089890, 10714528302,
  10568121396, 10420880269, 10272773997, 10123792285, 9973924578, 9823159981, 9671509791, 9518939979, 9365438672, 9210993664,
  9055626680, 8899308551, 8741973876, 8583663183, 8424349979, 8263997127, 8102630464, 7940189806, 7776710551, 7612118279,
  7446434163, 7279629382, 7111683082, 6942579322, 6772293794, 6600800985, 6428081959, 6254113041, 6078869689, 5902328131,
  5724456007, 5545249228, 5364652406, 5182633652, 4999159340, 4814193666, 4627698356, 4439633546, 4249955588, 4058618954,
  3865574193, 3670779732, 3474163567, 3275663742, 3075213049, 2872737762, 2668156955, 2461381927, 2252313791, 2040846596,
  1826848771, 1610178753, 1390673672, 1168142920, 942362543, 713058733, 479896129, 242447103, 0]

private def c172_out : List Nat :=
[0, 183942424, 367292821, 550051203, 732217582, 913791971, 1094774384, 1275164835, 1454963338, 1634169909,
  1812784564, 1990807319, 2168238192, 2345077200, 2521324361, 2696979694, 2872043218, 3046514953, 3220394920, 3393683139,
  3566379631, 3738484418, 3909997522, 4080918966, 4251248772, 4420986964, 4590133566, 4758688601, 4926652094, 5094024069,
  5260804551, 5426993565, 5592591136, 5757597289, 5922012050, 6085835444, 6249067496, 6411708232, 6573757678, 6735215859,
  6896082800, 7056358526, 7216043062, 7375136433, 7533638663, 7691549777, 7848869798, 8005598750, 8161736656, 8317283538,
  8472239418, 8626604318, 8780378258, 8933561259, 9086153340, 9238154519, 9389564814, 9540384241, 9690612817, 9840250556,
  9989297472, 10137753577, 10285618883, 10432893399, 10579577134, 10725670096, 10871172290, 11016083720, 11160404389, 11304134297,
  11447273444, 11589821826, 11731779438, 11873146274, 12013922324, 12154107576, 12293702017, 12432705630, 12571118397, 12708940295,
  12846171301, 12982811387, 13118860523, 13254318675, 13389185807, 13523461878, 13657146844, 13790240658, 13922743268, 14054654619,
  14185974651, 14316703300, 14446840497, 14576386168, 14705340235, 14833702613, 14961473213, 15088651939, 15215238690, 15341233358,
  15466635827, 15591445976, 15715663675, 15839288787, 15962321164, 16084760651, 16206607101, 16327860375, 16448520343, 16568586884,
  16688059887, 16806939252, 16925224886, 17042916705, 17160014632, 17276518597, 17392428538, 17507744399, 17622466131, 17736593693,
  17850127049, 17963066170, 18075411034, 18187161625, 18298317933, 18408879953, 18518847686, 18628221140, 18737000327, 18845185264,
  18952775974, 19059772485, 19166174829, 19271983046, 19377197179, 19481817276, 19585843389, 19689275575, 19792113894, 19894358410,
  19996009191, 20097066309, 20197529840, 20297399862, 20396676458, 20495359712, 20593449714, 20690946554, 20787850327, 20884161130,
  20979879063, 21075004228, 21169536730, 21263476674, 21356824173, 21449579336, 21541742276, 21633313107, 21724291946, 21814678909,
  21904474115, 21993677684, 22082289737, 22170310396, 22257739784, 22344578024, 22430825240, 22516481557, 22601547100, 22686021994,
  22769906363, 22853200333, 22935904028, 23018017573, 23099541092, 23180474708, 23260818543, 23340572720, 23419737359, 23498312580,
  23576298502, 23653695241, 23730502913, 23806721632, 23882351510, 23957392657, 24031845182, 24105709190, 24178984787, 24251672083,
  24323771184, 24395282194, 24466205212, 24536540335, 24606287655, 24675447261, 24744019238, 24812003669, 24879400634, 24946210207,
  25012432457, 25078067449, 25143115243, 25207575893, 25271449448, 25334735952, 25397435442, 25459547950, 25521073503, 25582012120,
  25642363814, 25702128592, 25761306455, 25819897397, 25877901405, 25935318461, 25992148536, 26048391595, 26104047594, 26159116481,
  26213598196, 26267492668, 26320799819, 26373519561, 26425651795, 26477196414, 26528153301, 26578522326, 26628303351, 26677496227,
  26726100791, 26774116871, 26821544282, 26868382825, 26914632290, 26960292453, 27005363077, 27049843910, 27093734686, 27137035125,
  27179744930, 27221863790, 27263391376, 27304327344, 27344671331, 27384422956, 27423581820, 27462147504, 27500119570, 27537497559,
  27574280991, 27610469364, 27646062151, 27681058803, 27715458745, 27749261375, 27782466065, 27815072157, 27847078964, 27878485768,
  27909291818, 27939496328, 27969098476, 27998097401, 28026492201, 28054281932, 28081465603, 28108042173, 28134010550, 28159369583,
  28184118061, 28208254703, 28231778156, 28254686983, 28276979655, 28298654536, 28319709860, 28340146995, 28359967290, 28379172078,
  28397762671, 28415740724, 28433108040, 28449865862, 28466015416, 28481557885, 28496494459, 28510826311, 28524554595, 28537680449,
  28550204967, 28562129250, 28573454382, 28584181430, 28594311441, 28603845420, 28612784327, 28621129156, 28628880939, 28636040580,
  28642608939, 28648586967, 28653975569, 28658775660, 28662988276, 28666614239, 28669654324, 28672109316, 28673980039, 28675267242,
  28675971654, 28676093986, 28675634931, 28674595162, 28672975365, 28670776205, 28667998300, 28664642248, 28660708658, 28656198121,
  28651111269, 28645448655, 28639210716, 28632397934, 28625010771, 28617050214, 28608516230, 28599409253, 28589729698, 28579477959,
  28568654410, 28557259404, 28545293275, 28532756334, 28519648839, 28505971060, 28491723246, 28476905626, 28461518406, 28445561771,
  28429035848, 28411940778, 28394276680, 28376043650, 28357241763, 28337871031, 28317931483, 28297423124, 28276345935, 28254699874,
  28232484874, 28209700844, 28186347668, 28162425166, 28137933173, 28112871498, 28087239925, 28061038211, 28034266088, 28006923769,
  27979011866, 27950529932, 27921477578, 27891854300, 27861659564, 27830892898, 27799553707, 27767641369, 27735155782, 27702096256,
  27668462069, 27634252468, 27599466665, 27564103840, 27528163139, 27491643771, 27454544811, 27416865297, 27378604230, 27339760678,
  27300333566, 27260321779, 27219724270, 27178539843, 27136767595, 27094406354, 27051454792, 27007911535, 26963775164, 26919044213,
  26873717289, 26827792826, 26781269209, 26734144771, 26686417790, 26638086620, 26589149427, 26539604319, 26489449344, 26438682688,
  26387302376, 26335306067, 26282691667, 26229456941, 26175599451, 26121116924, 26066006749, 26010266537, 25953893481, 25896884911,
  25839238007, 25780949844, 25722017420, 25662437610, 25602207159, 25541322721, 25479780831, 25417577902, 25354710230, 25291173943,
  25226965169, 25162079737, 25096513313, 25030261394, 24963319295, 24895682135, 24827344830, 24758302072, 24688548319, 24618077774,
  24546884432, 24474961903, 24402303476, 24328902086, 24254750283, 24179840188, 24104163452, 24027711201, 23950473995, 23872441685,
  23793603358, 23713947217, 23633460426, 23552128921, 23469937128, 23386867613, 23302900559, 23218012126, 23132739328, 23047080460,
  22961033791, 22874597581, 22787831669, 22700763301, 22613298056, 22525434131, 22437165437, 22348494399, 22259419158, 22169937834,
  22080048526, 21989744927, 21899029488, 21807900248, 21716355226, 21624392420, 21532005284, 21439187189, 21345945177, 21252286375,
  21158190172, 21063649709, 20968681533, 20873278753, 20777443908, 20681198688, 20584507316, 20487362649, 20389767179, 20291728333,
  20193233906, 20094281469, 19994868552, 19894992678, 19794651327, 19693847054, 19592577309, 19490834340, 19388615490, 19285923346,
  19182755221, 19079119034, 18975001404, 18870383343, 18765272791, 18659666863, 18553656253, 18447066657, 18339978358, 18232388342,
  18124293552, 18015690890, 17906577215, 17796949343, 17686804043, 17576132138, 17464936211, 17353212891, 17240958757, 17128170339,
  17014844113, 16900970314, 16786551510, 16671584016, 16556064103, 16439987958, 16323345256, 16206138552, 16088363877, 15970017172,
  15851094324, 15731591153, 15611503411, 15490826778, 15369549935, 15247675350, 15125198480, 15002114701, 14878419308, 14754107514,
  14629262221, 14503951800, 14377994908, 14251401151, 14124150245, 13996236683, 13867670246, 13738429840, 13608509665, 13477998831,
  13346796138, 13214895399, 13082290331, 12948974489, 12814941310, 12680184109, 12544713175, 12408504338, 12271550468, 12133844240,
  11995396199, 11856180657, 11716189814, 11575434369, 11433887374, 11291598011, 11148519411, 11004623307, 10859900683, 10714342249,
  10567938496, 10420700522, 10272597403, 10123618844, 9973754290, 9822992847, 9671345811, 9518779152, 9365280998, 9210839144,
  9055475313, 8899160338, 8741828817, 8583521278, 8424211227, 8263861528, 8102498018, 7940060513, 7776584412, 7611995293,
  7446314330, 7279512702, 7111569556, 6942468950, 6772186576, 6600696920, 6427981048, 6254015284, 6078775085, 5902236680,
  5724367710, 5545164085, 5364570417, 5182554816, 4999083658, 4814121137, 4627628981, 4439567325, 4249892521, 4058559040,
  3865517432, 3670726124, 3474113112, 3275616440, 3075168900, 2872696766, 2668119112, 2461347237, 2252282255, 2040818214,
  1826823542, 1610156678, 1390654751, 1168127153, 942349930, 713049273, 479889822, 242443949, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 618 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 488 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 103438005 104239850 1000000 tailC_130_1024 488 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 339832381790 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    339832381790 * 801845 ^ 120 ≤ 2 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 618, (runPrimalTours 618 130 1024 120 (gsInitList180 618)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 618) (b := 130) (epsP := 1024) (s_sub_b := 488) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 103438005) (bp := 104239850) (p := 801845) (q := 1000000)
    (D := 1000000000) (A := 339832381790) (B := 2) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 618 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 449) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 618 170 44000 5 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 448) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 618 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 447) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 618 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 446) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 618 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 446) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 618 172 44000 18 c171_out = c172_out := by
  have ha0 : runPrimalTours 618 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 618 172 44000 18 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 618 172 44000 t c171_out) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 618 172 44000 14 4 c171_out).trans
        ((congrArg (runPrimalTours 618 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 618 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 618 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 183941148 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 618 W14_D_FIN W14_EPS_172 (runCone 618 w14OuterCone c172_out) = 183941148 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 183941148 D24 (2403026 * 2403026) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 618 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 618 618 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 618 618 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 618, (gsSchedUQ24_180 618 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 618 w14OuterStages = (runPrimalTours 618 172 W14_EPS_172 18 (runPrimalTours 618 171 W14_EPS_172 3 (runPrimalTours 618 170 W14_EPS_172 5 (runPrimalTours 618 169 W14_EPS_172 3 (runPrimalTours 618 130 W14_EPS_PRE 120 (gsInitList180 618)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 618 w14OuterStages = (runPrimalTours 618 172 44000 18 (runPrimalTours 618 171 44000 3 (runPrimalTours 618 170 44000 5 (runPrimalTours 618 169 44000 3 (runPrimalTours 618 130 1024 120 (gsInitList180 618)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 618, (runPrimalTours 618 169 44000 3 (runPrimalTours 618 130 1024 120 (gsInitList180 618))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 618, (runPrimalTours 618 170 44000 5 (runPrimalTours 618 169 44000 3 (runPrimalTours 618 130 1024 120 (gsInitList180 618)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr
  have h3 : ∀ r ≤ 618, (runPrimalTours 618 171 44000 3 (runPrimalTours 618 170 44000 5 (runPrimalTours 618 169 44000 3 (runPrimalTours 618 130 1024 120 (gsInitList180 618))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 618 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 618) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 618) (le_refl 618)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 618) (le_refl 618)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 183941148 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 618 W14_D_FIN W14_EPS_172
            (runCone 618 w14OuterCone (gsSchedUQ24_180 618 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 618 W14_D_FIN W14_EPS_172 (runCone 618 w14OuterCone c172_out) := hmono_n
      _ = 183941148 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((183941148 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2403026 * 2403026 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
