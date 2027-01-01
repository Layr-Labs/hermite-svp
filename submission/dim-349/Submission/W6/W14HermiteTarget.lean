import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 349` Hermite Multiplier (`gamma = 23154094 / 1000000 = 23.154094`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `105433783` (`gamma_exact = 23.154094 <= 23.154094`).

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
def W14_GAMMA_NUM : Nat := 23154094
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨172, 172, W14_EPS_172⟩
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
[0, 879009024, 1752966272, 2621871744, 3485725440, 4344527360, 5198277504, 6046975872, 6890622464, 7729217280,
  8562760320, 9391251584, 10214691072, 11033078784, 11846414720, 12654698880, 13457931264, 14256111872, 15049240704, 15837317760,
  16620343040, 17398316544, 18171238272, 18939108224, 19701926400, 20459692800, 21212407424, 21960070272, 22702681344, 23440240640,
  24172748160, 24900203904, 25622607872, 26339960064, 27052260480, 27759509120, 28461705984, 29158851072, 29850944384, 30537985920,
  31219975680, 31896913664, 32568799872, 33235634304, 33897416960, 34554147840, 35205826944, 35852454272, 36494029824, 37130553600,
  37762025600, 38388445824, 39009814272, 39626130944, 40237395840, 40843608960, 41444770304, 42040879872, 42631937664, 43217943680,
  43798897920, 44374800384, 44945651072, 45511449984, 46072197120, 46627892480, 47178536064, 47724127872, 48264667904, 48800156160,
  49330592640, 49855977344, 50376310272, 50891591424, 51401820800, 51906998400, 52407124224, 52902198272, 53392220544, 53877191040,
  54357109760, 54831976704, 55301791872, 55766555264, 56226266880, 56680926720, 57130534784, 57575091072, 58014595584, 58449048320,
  58878449280, 59302798464, 59722095872, 60136341504, 60545535360, 60949677440, 61348767744, 61742806272, 62131793024, 62515728000,
  62894611200, 63268442624, 63637222272, 64000950144, 64359626240, 64713250560, 65061823104, 65405343872, 65743812864, 66077230080,
  66405595520, 66728909184, 67047171072, 67360381184, 67668539520, 67971646080, 68269700864, 68562703872, 68850655104, 69133554560,
  69411402240, 69684198144, 69951942272, 70214634624, 70472275200, 70724864000, 70972401024, 71214886272, 71452319744, 71684701440,
  71912031360, 72134309504, 72351535872, 72563710464, 72770833280, 72972904320, 73169923584, 73361891072, 73548806784, 73730670720,
  73907482880, 74079243264, 74245951872, 74407608704, 74564213760, 74715767040, 74862268544, 75003718272, 75140116224, 75271462400,
  75397756800, 75518999424, 75635190272, 75746329344, 75852416640, 75953452160, 76049435904, 76140367872, 76226248064, 76307076480,
  76382853120, 76453577984, 76519251072, 76579872384, 76635441920, 76685959680, 76731425664, 76771839872, 76807202304, 76837512960,
  76862771840, 76882978944, 76898134272, 76908237824, 76913289600, 76913289600, 76908237824, 76898134272, 76882978944, 76862771840,
  76837512960, 76807202304, 76771839872, 76731425664, 76685959680, 76635441920, 76579872384, 76519251072, 76453577984, 76382853120,
  76307076480, 76226248064, 76140367872, 76049435904, 75953452160, 75852416640, 75746329344, 75635190272, 75518999424, 75397756800,
  75271462400, 75140116224, 75003718272, 74862268544, 74715767040, 74564213760, 74407608704, 74245951872, 74079243264, 73907482880,
  73730670720, 73548806784, 73361891072, 73169923584, 72972904320, 72770833280, 72563710464, 72351535872, 72134309504, 71912031360,
  71684701440, 71452319744, 71214886272, 70972401024, 70724864000, 70472275200, 70214634624, 69951942272, 69684198144, 69411402240,
  69133554560, 68850655104, 68562703872, 68269700864, 67971646080, 67668539520, 67360381184, 67047171072, 66728909184, 66405595520,
  66077230080, 65743812864, 65405343872, 65061823104, 64713250560, 64359626240, 64000950144, 63637222272, 63268442624, 62894611200,
  62515728000, 62131793024, 61742806272, 61348767744, 60949677440, 60545535360, 60136341504, 59722095872, 59302798464, 58878449280,
  58449048320, 58014595584, 57575091072, 57130534784, 56680926720, 56226266880, 55766555264, 55301791872, 54831976704, 54357109760,
  53877191040, 53392220544, 52902198272, 52407124224, 51906998400, 51401820800, 50891591424, 50376310272, 49855977344, 49330592640,
  48800156160, 48264667904, 47724127872, 47178536064, 46627892480, 46072197120, 45511449984, 44945651072, 44374800384, 43798897920,
  43217943680, 42631937664, 42040879872, 41444770304, 40843608960, 40237395840, 39626130944, 39009814272, 38388445824, 37762025600,
  37130553600, 36494029824, 35852454272, 35205826944, 34554147840, 33897416960, 33235634304, 32568799872, 31896913664, 31219975680,
  30537985920, 29850944384, 29158851072, 28461705984, 27759509120, 27052260480, 26339960064, 25622607872, 24900203904, 24172748160,
  23440240640, 22702681344, 21960070272, 21212407424, 20459692800, 19701926400, 18939108224, 18171238272, 17398316544, 16620343040,
  15837317760, 15049240704, 14256111872, 13457931264, 12654698880, 11846414720, 11033078784, 10214691072, 9391251584, 8562760320,
  7729217280, 6890622464, 6046975872, 5198277504, 4344527360, 3485725440, 2621871744, 1752966272, 879009024, 0]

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
[0, 126765722, 252811626, 378137903, 502744754, 626632383, 749800995, 872250795, 993981989, 1114994783,
  1235289383, 1354865995, 1473724828, 1591866090, 1709289986, 1825996721, 1941986495, 2057259506, 2171815948, 2285656013,
  2398779889, 2511187758, 2622879798, 2733856183, 2844117081, 2953662654, 3062493058, 3170608443, 3278008955, 3384694733,
  3490665909, 3595922604, 3700464933, 3804292999, 3907406897, 4009806713, 4111492521, 4212464384, 4312722353, 4412266468,
  4511096757, 4609213234, 4706615900, 4803304743, 4899279737, 4994540840, 5089087993, 5182921123, 5276040138, 5368444929,
  5460135369, 5551111312, 5641372593, 5730919025, 5819750401, 5907866492, 5995267046, 6081951788, 6167920418, 6253172611,
  6337708014, 6421526247, 6504626903, 6587009543, 6668673699, 6749618872, 6829844527, 6909350095, 6988134970, 7066198507,
  7143540022, 7220158788, 7296054033, 7371224941, 7445670646, 7519390231, 7592382725, 7664647100, 7736182266, 7806987070,
  7877060289, 7946400628, 8015006712, 8082877081, 8150010185, 8216404372, 8282057881, 8346968831, 8411135204, 8474554832,
  8537225370, 8599144263, 8660313635, 8720735653, 8780412365, 8839345657, 8897537462, 8954989677, 9011704880, 9067684289,
  9122929731, 9177442995, 9231225833, 9284279960, 9336607053, 9388208753, 9439086662, 9489242299, 9538677193, 9587392834,
  9635390674, 9682672128, 9729238573, 9775091300, 9820231609, 9864660764, 9908379988, 9951390467, 9993693298, 10035289589,
  10076180409, 10116366788, 10155849717, 10194630145, 10232708984, 10270087104, 10306765281, 10342744305, 10378024925, 10412607848,
  10446493740, 10479683225, 10512177559, 10543978516, 10575086461, 10605501829, 10635224896, 10664255895, 10692595131, 10720242745,
  10747198832, 10773464172, 10799038761, 10823922547, 10848115431, 10871617263, 10894427846, 10916546933, 10937974357, 10958709766,
  10978752758, 10998102876, 11016759748, 11034722809, 11051991436, 11068565094, 11084443046, 11099624938, 11114110058, 11127897483,
  11140986228, 11153375243, 11165063414, 11176049721, 11186332913, 11195911671, 11204784604, 11212950248, 11220407238, 11227153958,
  11233188712, 11238509725, 11243115401, 11247003933, 11250173026, 11252620713, 11254344838, 11255342978, 11255612927, 11255152032,
  11253957934, 11252027720, 11249358662, 11245947831, 11241792162, 11236888489, 11231233486, 11224823654, 11217655378, 11209724888,
  11201028254, 11191561394, 11181320010, 11170299805, 11158496089, 11145903964, 11132518311, 11118333776, 11103344752, 11087545370,
  11070929470, 11053490590, 11035221939, 11016116459, 10996166594, 10975364370, 10953701358, 10931168630, 10907756705, 10883455496,
  10858254233, 10832141419, 10805104636, 10777130478, 10748204394, 10718310487, 10687431271, 10655547305, 10622636745, 10588674680,
  10553631414, 10518112499, 10482125859, 10445658113, 10408690278, 10371230295, 10333275283, 10294915938, 10255977960, 10216541634,
  10176603949, 10136161851, 10095212246, 10053751995, 10011777917, 9969286785, 9926269424, 9882728422, 9838660411, 9794061973,
  9748929641, 9703259896, 9657042975, 9610281451, 9562971643, 9515109825, 9466692189, 9417708413, 9368161056, 9318046154,
  9267359651, 9216097439, 9164255343, 9111829119, 9058814452, 9005200027, 8950988317, 8896174784, 8840754809, 8784723693,
  8728076653, 8670896596, 8613251901, 8554961228, 8496034190, 8436450508, 8376204682, 8315306499, 8253734871, 8191484004,
  8128643015, 8065110712, 8000880914, 7935947345, 7870303568, 7803943027, 7736859044, 7669061917, 7600527484, 7531248623,
  7461218017, 7390446222, 7318907558, 7246594234, 7173516959, 7099648795, 7025038935, 6949640520, 6873425294, 6796384252,
  6718508117, 6639787392, 6560233187, 6479814590, 6398521321, 6316342838, 6233268262, 6149308903, 6064430748, 5978621941,
  5891870293, 5804197546, 5715574549, 5625935920, 5535322208, 5443706939, 5351052999, 5257386247, 5162646523, 5066869252,
  4969980037, 4872000080, 4772900589, 4672660741, 4571264627, 4468687973, 4364905301, 4259897715, 4153641580, 4046112396,
  3937286439, 3827131399, 3715643238, 3602766626, 3488469734, 3372719004, 3255478702, 3136710633, 3016375017, 2894428300,
  2770825055, 2645515945, 2518459522, 2389583924, 2258827351, 2126122775, 1991396675, 1854568361, 1715549407, 1574241252,
  1430538336, 1284309564, 1135413972, 983689456, 828946432, 670962378, 509465634, 344124421, 174518273, 0]

private def eVec130 : List Nat :=
[0, 15698966, 31279741, 46741830, 62084749, 77308033, 92411228, 107393895, 122255608, 136995957,
  151614543, 166110982, 180484902, 194735944, 208863763, 222868026, 236748410, 250504609, 264136325, 277643274,
  291025182, 304281790, 317412846, 330418112, 343297360, 356050375, 368676950, 381176890, 393550011, 405796137,
  417915106, 429906763, 441770963, 453507572, 465116466, 476597529, 487950655, 499175747, 510272718, 521241487,
  532081987, 542794154, 553377937, 563833290, 574160178, 584358572, 594428453, 604369809, 614182634, 623866933,
  633422717, 642850003, 652148818, 661319195, 670361173, 679274799, 688060127, 696717219, 705246141, 713646967,
  721919777, 730064658, 738081703, 745971010, 753732686, 761366841, 768873591, 776253059, 783505375, 790630670,
  797629085, 804500764, 811245858, 817864521, 824356913, 830723200, 836963552, 843078144, 849067155, 854930771,
  860669180, 866282575, 871771155, 877135123, 882374683, 887490049, 892481433, 897349056, 902093140, 906713912,
  911211602, 915586446, 919839388, 923971365, 927983309, 931876142, 935650781, 939308135, 942849107, 946274590,
  949585475, 952782641, 955866965, 958839314, 961700550, 964451526, 967093092, 969626089, 972051352, 974369709,
  976581984, 978688992, 980691543, 982590440, 984386481, 986080458, 987673154, 989165349, 990557817, 991851323,
  993046631, 994144495, 995145664, 996050882, 996860888, 997576414, 998198186, 998726927, 999163350, 999508167,
  999762083, 999925796, 1000000000, 999985384, 999882631, 999692420, 999415422, 999052305, 998603733, 998070361,
  997452844, 996751827, 995967953, 995101859, 994154179, 993125539, 992016562, 990827867, 989560066, 988213768,
  986789576, 985288091, 983709907, 982055612, 980325794, 978521033, 976641906, 974688983, 972662834, 970564022,
  968393105, 966150637, 963837171, 961453250, 958999419, 956476213, 953884168, 951223812, 948495671, 945700266,
  942838115, 939909732, 936915625, 933856300, 930732259, 927544000, 924292017, 920976800, 917598835, 914158605,
  910656589, 907093262, 903469096, 899784559, 896040115, 892236225, 888373347, 884451934, 880472436, 876435300,
  872340970, 868189886, 863982483, 859719196, 855400454, 851026684, 846598309, 842115749, 837579421, 832989738,
  828347111, 823651948, 818904651, 814105624, 809255262, 804353961, 799402114, 794400108, 789348330, 784247162,
  779096985, 773898176, 768651107, 763356152, 758013677, 752624050, 747187631, 741704782, 736175859, 730601217,
  724981208, 719361199, 713741190, 708121181, 702501172, 696881163, 691261154, 685641145, 680021136, 674401127,
  668781118, 663161109, 657541100, 651921091, 646301082, 640681073, 635061064, 629441055, 623821046, 618201037,
  612581028, 606961019, 601341010, 595721001, 590100992, 584480983, 578860974, 573240965, 567620956, 562000947,
  556380938, 550760929, 545140920, 539520911, 533900902, 528280893, 522660884, 517040875, 511420866, 505800857,
  500180848, 494560839, 488940830, 483320821, 477700812, 472080803, 466460794, 460840785, 455220776, 449600767,
  443980758, 438360749, 432740740, 427120731, 421500722, 415880713, 410260704, 404640695, 399020686, 393400677,
  387780668, 382160659, 376540650, 370920641, 365300632, 359680623, 354060614, 348440605, 342820596, 337200587,
  331580578, 325960569, 320340560, 314720551, 309100542, 303480533, 297860524, 292240515, 286620506, 281000497,
  275380488, 269760479, 264140470, 258520460, 252900450, 247280440, 241660430, 236040420, 230420410, 224800400,
  219180390, 213560380, 207940370, 202320360, 196700350, 191080340, 185460330, 179840320, 174220310, 168600300,
  162980290, 157360280, 151740270, 146120260, 140500250, 134880240, 129260230, 123640220, 118020210, 112400200,
  106780190, 101160180, 95540170, 89920160, 84300150, 78680140, 73060130, 67440120, 61820110, 56200100,
  50580090, 44960080, 39340070, 33720060, 28100050, 22480040, 16860030, 11240020, 5620010, 0]

private def u130 : List Nat :=
[0, 126765723, 252811627, 378137904, 502744755, 626632384, 749800996, 872250796, 993981990, 1114994784,
  1235289384, 1354865996, 1473724829, 1591866091, 1709289987, 1825996722, 1941986496, 2057259507, 2171815949, 2285656014,
  2398779890, 2511187759, 2622879799, 2733856184, 2844117082, 2953662655, 3062493059, 3170608444, 3278008956, 3384694734,
  3490665910, 3595922605, 3700464934, 3804293000, 3907406898, 4009806714, 4111492522, 4212464385, 4312722354, 4412266469,
  4511096758, 4609213235, 4706615901, 4803304744, 4899279738, 4994540841, 5089087994, 5182921124, 5276040139, 5368444930,
  5460135370, 5551111313, 5641372594, 5730919026, 5819750402, 5907866493, 5995267047, 6081951789, 6167920419, 6253172612,
  6337708015, 6421526248, 6504626904, 6587009544, 6668673700, 6749618873, 6829844528, 6909350096, 6988134971, 7066198508,
  7143540023, 7220158789, 7296054034, 7371224942, 7445670647, 7519390232, 7592382726, 7664647101, 7736182267, 7806987071,
  7877060290, 7946400629, 8015006713, 8082877082, 8150010186, 8216404373, 8282057882, 8346968832, 8411135205, 8474554833,
  8537225371, 8599144264, 8660313636, 8720735654, 8780412366, 8839345658, 8897537463, 8954989678, 9011704881, 9067684290,
  9122929732, 9177442996, 9231225834, 9284279961, 9336607054, 9388208754, 9439086663, 9489242300, 9538677194, 9587392835,
  9635390675, 9682672129, 9729238574, 9775091301, 9820231610, 9864660765, 9908379989, 9951390468, 9993693299, 10035289590,
  10076180410, 10116366789, 10155849718, 10194630146, 10232708985, 10270087105, 10306765282, 10342744306, 10378024926, 10412607849,
  10446493741, 10479683226, 10512177560, 10543978517, 10575086462, 10605501830, 10635224897, 10664255896, 10692595132, 10720242746,
  10747198833, 10773464173, 10799038762, 10823922548, 10848115432, 10871617264, 10894427847, 10916546934, 10937974358, 10958709767,
  10978752759, 10998102877, 11016759749, 11034722810, 11051991437, 11068565095, 11084443047, 11099624939, 11114110059, 11127897484,
  11140986229, 11153375244, 11165063415, 11176049722, 11186332914, 11195911672, 11204784605, 11212950249, 11220407239, 11227153959,
  11233188713, 11238509726, 11243115402, 11247003934, 11250173027, 11252620714, 11254344839, 11255342979, 11255612928, 11255152033,
  11253957935, 11252027721, 11249358663, 11245947832, 11241792163, 11236888490, 11231233487, 11224823655, 11217655379, 11209724889,
  11201028255, 11191561395, 11181320011, 11170299806, 11158496090, 11145903965, 11132518312, 11118333777, 11103344753, 11087545371,
  11070929471, 11053490591, 11035221940, 11016116460, 10996166595, 10975364371, 10953701359, 10931168631, 10907756706, 10883455497,
  10858254234, 10832141420, 10805104637, 10777130479, 10748204395, 10718310488, 10687431272, 10655547306, 10622636746, 10588674681,
  10553631415, 10518112500, 10482125860, 10445658114, 10408690279, 10371230296, 10333275284, 10294915939, 10255977961, 10216541635,
  10176603950, 10136161852, 10095212247, 10053751996, 10011777918, 9969286786, 9926269425, 9882728423, 9838660412, 9794061974,
  9748929642, 9703259897, 9657042976, 9610281452, 9562971644, 9515109826, 9466692190, 9417708414, 9368161057, 9318046155,
  9267359652, 9216097440, 9164255344, 9111829120, 9058814453, 9005200028, 8950988318, 8896174785, 8840754810, 8784723694,
  8728076654, 8670896597, 8613251902, 8554961229, 8496034191, 8436450509, 8376204683, 8315306500, 8253734872, 8191484005,
  8128643016, 8065110713, 8000880915, 7935947346, 7870303569, 7803943028, 7736859045, 7669061918, 7600527485, 7531248624,
  7461218018, 7390446223, 7318907559, 7246594235, 7173516960, 7099648796, 7025038936, 6949640521, 6873425295, 6796384253,
  6718508118, 6639787393, 6560233188, 6479814591, 6398521322, 6316342839, 6233268263, 6149308904, 6064430749, 5978621942,
  5891870294, 5804197547, 5715574550, 5625935921, 5535322209, 5443706940, 5351053000, 5257386248, 5162646524, 5066869253,
  4969980038, 4872000081, 4772900590, 4672660742, 4571264628, 4468687974, 4364905302, 4259897716, 4153641581, 4046112397,
  3937286440, 3827131400, 3715643239, 3602766627, 3488469735, 3372719005, 3255478703, 3136710634, 3016375018, 2894428301,
  2770825056, 2645515946, 2518459523, 2389583925, 2258827352, 2126122776, 1991396676, 1854568362, 1715549408, 1574241253,
  1430538337, 1284309565, 1135413973, 983689457, 828946433, 670962379, 509465635, 344124422, 174518274, 0]

private def c172_out : List Nat :=
[0, 105433784, 210255739, 314464511, 418058664, 521036668, 623396887, 725137556, 826260042, 926765694,
  1026655845, 1125931808, 1224595237, 1322647934, 1420091144, 1516926091, 1613153959, 1708775938, 1803793201, 1898206903,
  1992018180, 2085228127, 2177837845, 2269848418, 2361260912, 2452076375, 2542295812, 2631920182, 2720950480, 2809387737,
  2897232858, 2984486702, 3071150221, 3157224319, 3242709912, 3327608035, 3411919510, 3495645113, 3578785628, 3661341879,
  3743314615, 3824704565, 3905512441, 3985738935, 4065384720, 4144450482, 4222936886, 4300844550, 4378174072, 4454926061,
  4531101107, 4606699844, 4681722823, 4756170482, 4830043303, 4903341748, 4976066803, 5048218436, 5119797081, 5190803153,
  5261237045, 5331099132, 5400389767, 5469109283, 5537257992, 5604836151, 5671844031, 5738281880, 5804149927, 5869448379,
  5934177420, 5998337177, 6061927792, 6124949383, 6187402047, 6249285857, 6310600827, 6371346985, 6431524336, 6491132861,
  6550172518, 6608643240, 6666544936, 6723877491, 6780640724, 6836834470, 6892458538, 6947512712, 7001996749, 7055910380,
  7109253820, 7162027679, 7214231511, 7265864927, 7316927423, 7367418465, 7417337580, 7466684174, 7515457625, 7563657830,
  7611284100, 7658335713, 7704811915, 7750711919, 7796034905, 7840780018, 7884946468, 7928533329, 7971539639, 8013964400,
  8055806680, 8097065403, 8137739454, 8177827787, 8217329206, 8256242806, 8294567417, 8332301710, 8369444312, 8405993803,
  8441948717, 8477307661, 8512069070, 8546231328, 8579792768, 8612751668, 8645106382, 8676855077, 8707995860, 8738526779,
  8768446019, 8797751607, 8826441200, 8854512706, 8881963889, 8908792311, 8934995699, 8960571442, 8985517151, 9009830018,
  9033507375, 9056546401, 9078944170, 9100697681, 9121803809, 9142259299, 9162060805, 9181204861, 9199687881, 9217506161,
  9234655829, 9251133013, 9266933541, 9282053080, 9296487126, 9310230995, 9323279806, 9335628475, 9347271693, 9358203919,
  9368419355, 9377911997, 9386675455, 9394703017, 9401987619, 9408521810, 9414297711, 9419306974, 9423540724, 9426989522,
  9429643219, 9431490901, 9432520771, 9432719993, 9432074504, 9430568729, 9428185235, 9424904204, 9420701796, 9416115023,
  9411142181, 9405781538, 9400031354, 9393951468, 9387569125, 9380789905, 9373612005, 9366029336, 9358044324, 9349655109,
  9340859810, 9331656528, 9322038954, 9312009540, 9301566326, 9290707329, 9279430548, 9267729438, 9255597368, 9243041382,
  9230068606, 9216658428, 9202803990, 9188521840, 9173805085, 9158656265, 9143097070, 9127091724, 9110633083, 9093723638,
  9076370818, 9058562417, 9040296005, 9021569113, 9002379264, 8982723939, 8962605691, 8942021972, 8920965028, 8899432203,
  8877426085, 8854943985, 8831993824, 8808562219, 8784630184, 8760205657, 8735285755, 8709961170, 8684057599, 8657655325,
  8630751334, 8603342569, 8575425933, 8546998284, 8518056437, 8488597163, 8458611283, 8428101381, 8397064086, 8365495977,
  8333393584, 8300753383, 8267565609, 8233832830, 8199551361, 8164717473, 8129327354, 8093370677, 8056849998, 8019761348,
  7982100668, 7943863845, 7905046699, 7865644983, 7825654376, 7785063558, 7743874998, 7702084153, 7659686399, 7616677031,
  7573051263, 7528891995, 7484267600, 7438996733, 7393089001, 7346524120, 7299296583, 7251416171, 7202861790, 7153627640,
  7103802831, 7053286164, 7002071451, 6950152409, 6897522593, 6844175440, 6790104264, 6735319356, 6679796544, 6623528699,
  6566508496, 6508746481, 6450216964, 6390912147, 6330842727, 6269981757, 6208378420, 6145985845, 6082775767, 6018739168,
  5953866759, 5888149032, 5821597084, 5754179990, 5685887456, 5616708928, 5546633510, 5475672499, 5403791865, 5330979736,
  5257223907, 5182546102, 5106917152, 5030271656, 4952650142, 4874026116, 4794362443, 4713684958, 4631933478, 4549143402,
  4465240308, 4380245370, 4294129767, 4206872646, 4118458065, 4028861716, 3938058086, 3846028239, 3752748500, 3658194326,
  3562341947, 3465159002, 3366641402, 3266733759, 3165404183, 3062619050, 2958342554, 2852536423, 2745160792, 2636172013,
  2525524558, 2413168975, 2299063692, 2183136706, 2065326059, 1945564545, 1823778436, 1699886808, 1573800958, 1445422001,
  1314643985, 1181335339, 1045354500, 906538598, 764697025, 619605827, 470991196, 318517771, 161757924, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 349 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 219 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 63196713 63686610 1000000 tailC_130_1024 219 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 125354003107 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    125354003107 * 489897 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 349, (runPrimalTours 349 130 1024 40 (gsInitList180 349)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 349) (b := 130) (epsP := 1024) (s_sub_b := 219) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 63196713) (bp := 63686610) (p := 489897) (q := 1000000)
    (D := 1000000000) (A := 125354003107) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 349 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 177) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 349 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 349 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 105433783 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 349 W14_D_FIN W14_EPS_172 (runCone 349 w14OuterCone c172_out) = 105433783 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 105433783 D24 (23154094 * 23154094) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 349 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 349 349 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 349 349 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 349, (gsSchedUQ24_180 349 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 349 w14OuterStages = (runPrimalTours 349 172 W14_EPS_172 14 (runPrimalTours 349 130 W14_EPS_PRE 40 (gsInitList180 349))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 349 w14OuterStages = (runPrimalTours 349 172 44000 14 (runPrimalTours 349 130 1024 40 (gsInitList180 349))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 349 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 349) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 349) (le_refl 349)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 349) (le_refl 349)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 105433783 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 349 W14_D_FIN W14_EPS_172
            (runCone 349 w14OuterCone (gsSchedUQ24_180 349 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 349 W14_D_FIN W14_EPS_172 (runCone 349 w14OuterCone c172_out) := hmono_n
      _ = 105433783 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((105433783 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((23154094 * 23154094 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
