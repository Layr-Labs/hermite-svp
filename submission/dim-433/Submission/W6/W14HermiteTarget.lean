import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 433` Hermite Multiplier (`gamma = 478353 / 10000 = 47.835300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `129780383` (`gamma_exact = 47.834963 <= 47.835300`).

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
def W14_GAMMA_NUM : Nat := 478353
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 20 W14_EPS_172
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
[0, 1091183616, 2177315456, 3258395520, 4334423808, 5405400320, 6471325056, 7532198016, 8588019200, 9638788608,
  10684506240, 11725172096, 12760786176, 13791348480, 14816859008, 15837317760, 16852724736, 17863079936, 18868383360, 19868635008,
  20863834880, 21853982976, 22839079296, 23819123840, 24794116608, 25764057600, 26728946816, 27688784256, 28643569920, 29593303808,
  30537985920, 31477616256, 32412194816, 33341721600, 34266196608, 35185619840, 36099991296, 37009310976, 37913578880, 38812795008,
  39706959360, 40596071936, 41480132736, 42359141760, 43233099008, 44102004480, 44965858176, 45824660096, 46678410240, 47527108608,
  48370755200, 49209350016, 50042893056, 50871384320, 51694823808, 52513211520, 53326547456, 54134831616, 54938064000, 55736244608,
  56529373440, 57317450496, 58100475776, 58878449280, 59651371008, 60419240960, 61182059136, 61939825536, 62692540160, 63440203008,
  64182814080, 64920373376, 65652880896, 66380336640, 67102740608, 67820092800, 68532393216, 69239641856, 69941838720, 70638983808,
  71331077120, 72018118656, 72700108416, 73377046400, 74048932608, 74715767040, 75377549696, 76034280576, 76685959680, 77332587008,
  77974162560, 78610686336, 79242158336, 79868578560, 80489947008, 81106263680, 81717528576, 82323741696, 82924903040, 83521012608,
  84112070400, 84698076416, 85279030656, 85854933120, 86425783808, 86991582720, 87552329856, 88108025216, 88658668800, 89204260608,
  89744800640, 90280288896, 90810725376, 91336110080, 91856443008, 92371724160, 92881953536, 93387131136, 93887256960, 94382331008,
  94872353280, 95357323776, 95837242496, 96312109440, 96781924608, 97246688000, 97706399616, 98161059456, 98610667520, 99055223808,
  99494728320, 99929181056, 100358582016, 100782931200, 101202228608, 101616474240, 102025668096, 102429810176, 102828900480, 103222939008,
  103611925760, 103995860736, 104374743936, 104748575360, 105117355008, 105481082880, 105839758976, 106193383296, 106541955840, 106885476608,
  107223945600, 107557362816, 107885728256, 108209041920, 108527303808, 108840513920, 109148672256, 109451778816, 109749833600, 110042836608,
  110330787840, 110613687296, 110891534976, 111164330880, 111432075008, 111694767360, 111952407936, 112204996736, 112452533760, 112695019008,
  112932452480, 113164834176, 113392164096, 113614442240, 113831668608, 114043843200, 114250966016, 114453037056, 114650056320, 114842023808,
  115028939520, 115210803456, 115387615616, 115559376000, 115726084608, 115887741440, 116044346496, 116195899776, 116342401280, 116483851008,
  116620248960, 116751595136, 116877889536, 116999132160, 117115323008, 117226462080, 117332549376, 117433584896, 117529568640, 117620500608,
  117706380800, 117787209216, 117862985856, 117933710720, 117999383808, 118060005120, 118115574656, 118166092416, 118211558400, 118251972608,
  118287335040, 118317645696, 118342904576, 118363111680, 118378267008, 118388370560, 118393422336, 118393422336, 118388370560, 118378267008,
  118363111680, 118342904576, 118317645696, 118287335040, 118251972608, 118211558400, 118166092416, 118115574656, 118060005120, 117999383808,
  117933710720, 117862985856, 117787209216, 117706380800, 117620500608, 117529568640, 117433584896, 117332549376, 117226462080, 117115323008,
  116999132160, 116877889536, 116751595136, 116620248960, 116483851008, 116342401280, 116195899776, 116044346496, 115887741440, 115726084608,
  115559376000, 115387615616, 115210803456, 115028939520, 114842023808, 114650056320, 114453037056, 114250966016, 114043843200, 113831668608,
  113614442240, 113392164096, 113164834176, 112932452480, 112695019008, 112452533760, 112204996736, 111952407936, 111694767360, 111432075008,
  111164330880, 110891534976, 110613687296, 110330787840, 110042836608, 109749833600, 109451778816, 109148672256, 108840513920, 108527303808,
  108209041920, 107885728256, 107557362816, 107223945600, 106885476608, 106541955840, 106193383296, 105839758976, 105481082880, 105117355008,
  104748575360, 104374743936, 103995860736, 103611925760, 103222939008, 102828900480, 102429810176, 102025668096, 101616474240, 101202228608,
  100782931200, 100358582016, 99929181056, 99494728320, 99055223808, 98610667520, 98161059456, 97706399616, 97246688000, 96781924608,
  96312109440, 95837242496, 95357323776, 94872353280, 94382331008, 93887256960, 93387131136, 92881953536, 92371724160, 91856443008,
  91336110080, 90810725376, 90280288896, 89744800640, 89204260608, 88658668800, 88108025216, 87552329856, 86991582720, 86425783808,
  85854933120, 85279030656, 84698076416, 84112070400, 83521012608, 82924903040, 82323741696, 81717528576, 81106263680, 80489947008,
  79868578560, 79242158336, 78610686336, 77974162560, 77332587008, 76685959680, 76034280576, 75377549696, 74715767040, 74048932608,
  73377046400, 72700108416, 72018118656, 71331077120, 70638983808, 69941838720, 69239641856, 68532393216, 67820092800, 67102740608,
  66380336640, 65652880896, 64920373376, 64182814080, 63440203008, 62692540160, 61939825536, 61182059136, 60419240960, 59651371008,
  58878449280, 58100475776, 57317450496, 56529373440, 55736244608, 54938064000, 54134831616, 53326547456, 52513211520, 51694823808,
  50871384320, 50042893056, 49209350016, 48370755200, 47527108608, 46678410240, 45824660096, 44965858176, 44102004480, 43233099008,
  42359141760, 41480132736, 40596071936, 39706959360, 38812795008, 37913578880, 37009310976, 36099991296, 35185619840, 34266196608,
  33341721600, 32412194816, 31477616256, 30537985920, 29593303808, 28643569920, 27688784256, 26728946816, 25764057600, 24794116608,
  23819123840, 22839079296, 21853982976, 20863834880, 19868635008, 18868383360, 17863079936, 16852724736, 15837317760, 14816859008,
  13791348480, 12760786176, 11725172096, 10684506240, 9638788608, 8588019200, 7532198016, 6471325056, 5405400320, 4334423808,
  3258395520, 2177315456, 1091183616, 0]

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
[0, 156727477, 312736259, 468026380, 622597875, 776450777, 929585117, 1082000925, 1233698229, 1384677056,
  1534937431, 1684479376, 1833302911, 1981408054, 2128794819, 2275463219, 2421413264, 2566644959, 2711158307, 2854953306,
  2998029952, 3140388236, 3282028145, 3422949660, 3563152759, 3702637415, 3841403594, 3979451258, 4116780361, 4253390853,
  4389282676, 4524455765, 4658910048, 4792645444, 4925661866, 5057959216, 5189537389, 5320396268, 5450535727, 5579955629,
  5708655825, 5836636153, 5963896439, 6090436494, 6216256115, 6341355081, 6465733153, 6589390111, 6712325754, 6834539897,
  6956032371, 7076803024, 7196851719, 7316178340, 7434782782, 7552664954, 7669824780, 7786262198, 7901977159, 8016969628,
  8131239583, 8244787014, 8357611922, 8469714322, 8581094239, 8691751708, 8801686776, 8910899500, 9019389947, 9127158192,
  9234204320, 9340528425, 9446130610, 9551010984, 9655169664, 9758606775, 9861322449, 9963316824, 10064590045, 10165142263,
  10264973633, 10364084316, 10462474478, 10560144289, 10657093924, 10753323560, 10848833379, 10943623570, 11037694336, 11131045879,
  11223678405, 11315592119, 11406787227, 11497263935, 11587022449, 11676062975, 11764385722, 11851990898, 11938878709, 12025049358,
  12110503046, 12195239971, 12279260328, 12362564307, 12445152097, 12527023880, 12608179834, 12688620133, 12768344945, 12847354432,
  12925648750, 13003228049, 13080092475, 13156242168, 13231677258, 13306397868, 13380404111, 13453696091, 13526273904, 13598137634,
  13669287356, 13739723133, 13809445016, 13878453045, 13946747248, 14014327639, 14081194219, 14147346976, 14212785885, 14277510902,
  14341521970, 14404819014, 14467401943, 14529270649, 14590425003, 14650864861, 14710590056, 14769600402, 14827895692, 14885475697,
  14942340166, 14998488823, 15053921368, 15108637475, 15162636792, 15215918939, 15268483509, 15320330063, 15371458134, 15421867221,
  15471556790, 15520526272, 15568775061, 15616302513, 15663107942, 15709190622, 15754549781, 15799184603, 15843094222, 15886277721,
  15928734129, 15970462418, 16011461498, 16051730216, 16091267350, 16130071603, 16168141601, 16205475884, 16242072902, 16277931003,
  16313048426, 16347423290, 16381053578, 16413937120, 16446071572, 16477454380, 16508087666, 16537973598, 16567114224, 16595511431,
  16623167151, 16650083280, 16676262397, 16701705720, 16726415076, 16750392254, 16773639006, 16796157047, 16817948054, 16839013668,
  16859355491, 16878975043, 16897873851, 16916053406, 16933515160, 16950260528, 16966290887, 16981607528, 16996211752, 17010104821,
  17023287959, 17035762352, 17047529097, 17058589302, 17068944037, 17078594331, 17087541174, 17095785517, 17103328270, 17110170304,
  17116312395, 17121755333, 17126499867, 17130546704, 17133896510, 17136549909, 17138508158, 17139773029, 17140344888, 17140224170,
  17139411152, 17137906065, 17135709215, 17132820743, 17129240744, 17124969999, 17120008503, 17114356204, 17108013002, 17100978749,
  17093253247, 17084836248, 17075727586, 17065926910, 17055433816, 17044247848, 17032368635, 17019795610, 17006528151, 16992565724,
  16977907590, 16962553396, 16946502431, 16929753771, 16912306430, 16894159359, 16875311444, 16855761665, 16835508771, 16814551443,
  16792888290, 16770517848, 16747438753, 16723649387, 16699148056, 16673932983, 16648002573, 16621355020, 16593988027, 16565899628,
  16537087668, 16507549723, 16477283586, 16446286605, 16414556422, 16382090122, 16348884978, 16314938062, 16280246307, 16244806548,
  16208615459, 16171669542, 16133965180, 16095498604, 16056265884, 16016262939, 15975485469, 15933929178, 15891589376, 15848461165,
  15804539426, 15759818805, 15714293696, 15667958228, 15620806242, 15572831277, 15524026541, 15474384976, 15423899025, 15372560715,
  15320361618, 15267292805, 15213344795, 15158507500, 15102770151, 15046121251, 14988548382, 14930038138, 14870575968, 14810145975,
  14748730674, 14686310622, 14622863976, 14558365826, 14492786474, 14426731474, 14360208748, 14293204917, 14225700996, 14157704928,
  14089213831, 14020318401, 13950844337, 13880871925, 13810398154, 13739419970, 13667934279, 13595937942, 13523427778, 13450400560,
  13376847114, 13302770026, 13228165929, 13153031405, 13077362988, 13001157157, 12924404151, 12847106542, 12769260648, 12690862744,
  12611909022, 12532389160, 12452305717, 12371654729, 12290432140, 12208633842, 12126255660, 12043293351, 11959742598, 11875592087,
  11790844291, 11705494673, 11619538613, 11532971411, 11445788286, 11358072144, 11269891363, 11181064604, 11091601480, 11001481712,
  10910699800, 10819265531, 10727157817, 10634370864, 10540993790, 10446925401, 10352159517, 10256689862, 10160509999, 10063613372,
  9965993303, 9867660090, 9768589571, 9668774624, 9568207933, 9466900052, 9364825302, 9261975893, 9158362532, 9053958282,
  8948812336, 8842877835, 8736126524, 8628549397, 8520137176, 8410880365, 8300790074, 8189835391, 8078006036, 7965291467,
  7851680805, 7737185361, 7621771120, 7505426227, 7388138493, 7269929660, 7150770578, 7030595864, 6909446066, 6787294712,
  6664104686, 6539901849, 6414626040, 6288312683, 6160887382, 6032371339, 5902735762, 5771959828, 5640027628, 5506914888,
  5372596131, 5237052459, 5100260238, 4962194969, 4822832926, 4682141800, 4540117553, 4396704855, 4251871878, 4105585062,
  3957808674, 3808504519, 3657632818, 3505150015, 3351010685, 3195165489, 3037572981, 2878161297, 2716868638, 2553627977,
  2388365791, 2221001391, 2051446351, 1879602111, 1705363109, 1528598251, 1349166573, 1166905971, 981626861, 793106721,
  601073891, 405196592, 205054359, 0]

private def eVec130 : List Nat :=
[0, 11431895, 22809021, 34130986, 45397407, 56607905, 67762103, 78859631, 89900124, 100883221,
  111808565, 122675805, 133484593, 144234588, 154925450, 165556847, 176128449, 186639934, 197090980, 207481273,
  217810502, 228078361, 238284547, 248428763, 258510716, 268530118, 278486684, 288380133, 298210191, 307976586,
  317679050, 327317321, 336891140, 346400253, 355844409, 365223362, 374536870, 383784696, 392966604, 402082367,
  411131757, 420114554, 429030540, 437879500, 446661226, 455375511, 464022154, 472600960, 481111741, 489554316,
  497928511, 506234158, 514471098, 522639176, 530738244, 538768160, 546728790, 554620005, 562441681, 570193701,
  577875956, 585488338, 593030750, 600503098, 607905292, 615237251, 622498898, 629690159, 636810970, 643861267,
  650840996, 657750104, 664588546, 671356279, 678053268, 684679480, 691234889, 697719471, 704133208, 710476088,
  716748100, 722949241, 729079509, 735138907, 741127445, 747045133, 752891988, 758668029, 764373280, 770007768,
  775571525, 781064586, 786486989, 791838777, 797119995, 802330692, 807470922, 812540739, 817540205, 822469380,
  827328331, 832117127, 836835839, 841484543, 846063317, 850572242, 855011402, 859380883, 863680775, 867911170,
  872072163, 876163852, 880186336, 884139720, 888024108, 891839607, 895586328, 899264384, 902873889, 906414961,
  909887719, 913292285, 916628782, 919897336, 923098077, 926231132, 929296636, 932294722, 935225525, 938089184,
  940885839, 943615631, 946278703, 948875202, 951405272, 953869064, 956266727, 958598413, 960864276, 963064469,
  965199151, 967268478, 969272610, 971211708, 973085934, 974895451, 976640424, 978321019, 979937405, 981489748,
  982978220, 984402991, 985764233, 987062120, 988296825, 989468525, 990577396, 991623615, 992607361, 993528813,
  994388151, 995185557, 995921214, 996595303, 997208009, 997759517, 998250011, 998679679, 999048707, 999357283,
  999605596, 999793834, 999922187, 999990845, 1000000000, 999949843, 999840831, 999673415, 999448046, 999165169,
  998825226, 998428657, 997975897, 997467378, 996903530, 996284777, 995611543, 994884245, 994103301, 993269123,
  992382120, 991442698, 990451262, 989408210, 988313940, 987168846, 985973320, 984727748, 983432516, 982088005,
  980694596, 979252664, 977762582, 976224721, 974639448, 973007127, 971328122, 969602791, 967831490, 966014573,
  964152390, 962245291, 960293620, 958297721, 956257933, 954174594, 952048040, 949878602, 947666611, 945412393,
  943116275, 940778577, 938399620, 935979721, 933519195, 931018355, 928477511, 925896970, 923277038, 920618018,
  917920210, 915183914, 912409424, 909597035, 906747038, 903859723, 900935376, 897974283, 894976726, 891942986,
  888873341, 885768067, 882627438, 879451726, 876241202, 872996132, 869716783, 866403418, 863056299, 859675686,
  856261836, 852815005, 849335446, 845823412, 842279152, 838702914, 835094944, 831455487, 827784783, 824083075,
  820350599, 816587593, 812794293, 808970929, 805117735, 801234940, 797322770, 793381453, 789411212, 785412270,
  781384847, 777329163, 773245435, 769133879, 764994709, 760828137, 756634375, 752413630, 748166112, 743892025,
  739591574, 735264962, 730912390, 726534058, 722130164, 717700905, 713246475, 708767069, 704262878, 699734094,
  695180904, 690603498, 686002061, 681376779, 676727834, 672055408, 667359683, 662640837, 657899049, 653134495,
  648347349, 643537786, 638705978, 633852097, 628976312, 624100527, 619224742, 614348957, 609473172, 604597387,
  599721602, 594845817, 589970032, 585094247, 580218462, 575342677, 570466892, 565591107, 560715322, 555839537,
  550963752, 546087967, 541212182, 536336397, 531460612, 526584827, 521709042, 516833257, 511957472, 507081687,
  502205902, 497330117, 492454332, 487578547, 482702762, 477826977, 472951192, 468075407, 463199622, 458323837,
  453448052, 448572267, 443696482, 438820697, 433944912, 429069127, 424193342, 419317557, 414441772, 409565987,
  404690202, 399814417, 394938632, 390062847, 385187062, 380311277, 375435492, 370559707, 365683922, 360808137,
  355932352, 351056567, 346180782, 341304997, 336429212, 331553427, 326677642, 321801857, 316926072, 312050287,
  307174502, 302298717, 297422932, 292547147, 287671362, 282795577, 277919792, 273044007, 268168222, 263292437,
  258416652, 253540867, 248665082, 243789297, 238913512, 234037727, 229161942, 224286156, 219410370, 214534584,
  209658798, 204783012, 199907226, 195031440, 190155654, 185279868, 180404082, 175528296, 170652510, 165776724,
  160900938, 156025152, 151149366, 146273580, 141397794, 136522008, 131646222, 126770436, 121894650, 117018864,
  112143078, 107267292, 102391506, 97515720, 92639934, 87764148, 82888362, 78012576, 73136790, 68261004,
  63385218, 58509432, 53633646, 48757860, 43882074, 39006288, 34130502, 29254716, 24378930, 19503144,
  14627358, 9751572, 4875786, 0]

private def u130 : List Nat :=
[0, 156727478, 312736260, 468026381, 622597876, 776450778, 929585118, 1082000926, 1233698230, 1384677057,
  1534937432, 1684479377, 1833302912, 1981408055, 2128794820, 2275463220, 2421413265, 2566644960, 2711158308, 2854953307,
  2998029953, 3140388237, 3282028146, 3422949661, 3563152760, 3702637416, 3841403595, 3979451259, 4116780362, 4253390854,
  4389282677, 4524455766, 4658910049, 4792645445, 4925661867, 5057959217, 5189537390, 5320396269, 5450535728, 5579955630,
  5708655826, 5836636154, 5963896440, 6090436495, 6216256116, 6341355082, 6465733154, 6589390112, 6712325755, 6834539898,
  6956032372, 7076803025, 7196851720, 7316178341, 7434782783, 7552664955, 7669824781, 7786262199, 7901977160, 8016969629,
  8131239584, 8244787015, 8357611923, 8469714323, 8581094240, 8691751709, 8801686777, 8910899501, 9019389948, 9127158193,
  9234204321, 9340528426, 9446130611, 9551010985, 9655169665, 9758606776, 9861322450, 9963316825, 10064590046, 10165142264,
  10264973634, 10364084317, 10462474479, 10560144290, 10657093925, 10753323561, 10848833380, 10943623571, 11037694337, 11131045880,
  11223678406, 11315592120, 11406787228, 11497263936, 11587022450, 11676062976, 11764385723, 11851990899, 11938878710, 12025049359,
  12110503047, 12195239972, 12279260329, 12362564308, 12445152098, 12527023881, 12608179835, 12688620134, 12768344946, 12847354433,
  12925648751, 13003228050, 13080092476, 13156242169, 13231677259, 13306397869, 13380404112, 13453696092, 13526273905, 13598137635,
  13669287357, 13739723134, 13809445017, 13878453046, 13946747249, 14014327640, 14081194220, 14147346977, 14212785886, 14277510903,
  14341521971, 14404819015, 14467401944, 14529270650, 14590425004, 14650864862, 14710590057, 14769600403, 14827895693, 14885475698,
  14942340167, 14998488824, 15053921369, 15108637476, 15162636793, 15215918940, 15268483510, 15320330064, 15371458135, 15421867222,
  15471556791, 15520526273, 15568775062, 15616302514, 15663107943, 15709190623, 15754549782, 15799184604, 15843094223, 15886277722,
  15928734130, 15970462419, 16011461499, 16051730217, 16091267351, 16130071604, 16168141602, 16205475885, 16242072903, 16277931004,
  16313048427, 16347423291, 16381053579, 16413937121, 16446071573, 16477454381, 16508087667, 16537973599, 16567114225, 16595511432,
  16623167152, 16650083281, 16676262398, 16701705721, 16726415077, 16750392255, 16773639007, 16796157048, 16817948055, 16839013669,
  16859355492, 16878975044, 16897873852, 16916053407, 16933515161, 16950260529, 16966290888, 16981607529, 16996211753, 17010104822,
  17023287960, 17035762353, 17047529098, 17058589303, 17068944038, 17078594332, 17087541175, 17095785518, 17103328271, 17110170305,
  17116312396, 17121755334, 17126499868, 17130546705, 17133896511, 17136549910, 17138508159, 17139773030, 17140344889, 17140224171,
  17139411153, 17137906066, 17135709216, 17132820744, 17129240745, 17124970000, 17120008504, 17114356205, 17108013003, 17100978750,
  17093253248, 17084836249, 17075727587, 17065926911, 17055433817, 17044247849, 17032368636, 17019795611, 17006528152, 16992565725,
  16977907591, 16962553397, 16946502432, 16929753772, 16912306431, 16894159360, 16875311445, 16855761666, 16835508772, 16814551444,
  16792888291, 16770517849, 16747438754, 16723649388, 16699148057, 16673932984, 16648002574, 16621355021, 16593988028, 16565899629,
  16537087669, 16507549724, 16477283587, 16446286606, 16414556423, 16382090123, 16348884979, 16314938063, 16280246308, 16244806549,
  16208615460, 16171669543, 16133965181, 16095498605, 16056265885, 16016262940, 15975485470, 15933929179, 15891589377, 15848461166,
  15804539427, 15759818806, 15714293697, 15667958229, 15620806243, 15572831278, 15524026542, 15474384977, 15423899026, 15372560716,
  15320361619, 15267292806, 15213344796, 15158507501, 15102770152, 15046121252, 14988548383, 14930038139, 14870575969, 14810145976,
  14748730675, 14686310623, 14622863977, 14558365827, 14492786475, 14426731475, 14360208749, 14293204918, 14225700997, 14157704929,
  14089213832, 14020318402, 13950844338, 13880871926, 13810398155, 13739419971, 13667934280, 13595937943, 13523427779, 13450400561,
  13376847115, 13302770027, 13228165930, 13153031406, 13077362989, 13001157158, 12924404152, 12847106543, 12769260649, 12690862745,
  12611909023, 12532389161, 12452305718, 12371654730, 12290432141, 12208633843, 12126255661, 12043293352, 11959742599, 11875592088,
  11790844292, 11705494674, 11619538614, 11532971412, 11445788287, 11358072145, 11269891364, 11181064605, 11091601481, 11001481713,
  10910699801, 10819265532, 10727157818, 10634370865, 10540993791, 10446925402, 10352159518, 10256689863, 10160510000, 10063613373,
  9965993304, 9867660091, 9768589572, 9668774625, 9568207934, 9466900053, 9364825303, 9261975894, 9158362533, 9053958283,
  8948812337, 8842877836, 8736126525, 8628549398, 8520137177, 8410880366, 8300790075, 8189835392, 8078006037, 7965291468,
  7851680806, 7737185362, 7621771121, 7505426228, 7388138494, 7269929661, 7150770579, 7030595865, 6909446067, 6787294713,
  6664104687, 6539901850, 6414626041, 6288312684, 6160887383, 6032371340, 5902735763, 5771959829, 5640027629, 5506914889,
  5372596132, 5237052460, 5100260239, 4962194970, 4822832927, 4682141801, 4540117554, 4396704856, 4251871879, 4105585063,
  3957808675, 3808504520, 3657632819, 3505150016, 3351010686, 3195165490, 3037572982, 2878161298, 2716868639, 2553627978,
  2388365792, 2221001392, 2051446352, 1879602112, 1705363110, 1528598252, 1349166574, 1166905972, 981626862, 793106722,
  601073892, 405196593, 205054360, 0]

private def c172_m0 : List Nat :=
[0, 129780899, 258973285, 387577265, 515592948, 643020441, 769859847, 896111265, 1021774792, 1146850520,
  1271338538, 1395238931, 1518551783, 1641277172, 1763415173, 1884965856, 2005929285, 2126305520, 2246094614, 2365296618,
  2483911574, 2601939521, 2719380490, 2836234507, 2952501592, 3068181758, 3183275012, 3297781354, 3411700779, 3525033275,
  3637778822, 3749937392, 3861508950, 3972493451, 4082890844, 4192701068, 4301924054, 4410559722, 4518607984, 4626068743,
  4732941890, 4839227308, 4944924868, 5050034431, 5154555849, 5258488959, 5361833588, 5464589551, 5566756650, 5668334674,
  5769323400, 5869722590, 5969531992, 6068751341, 6167380356, 6265418741, 6362866184, 6459722357, 6555986915, 6651659495,
  6746739716, 6841227179, 6935121466, 7028422138, 7121128736, 7213240781, 7304757770, 7395679176, 7486004450, 7575733017,
  7664864276, 7753397597, 7841332324, 7928667769, 8015403214, 8101537908, 8187071065, 8272001863, 8356329441, 8440052897,
  8523171287, 8605683620, 8687588855, 8768885900, 8849573604, 8929650755, 9009116074, 9087968207, 9166205717, 9243827074,
  9320830643, 9397214658, 9472980487, 9548129479, 9622662966, 9696582262, 9769889020, 9842585044, 9914671576, 9986149843,
  10057021027, 10127286319, 10196946892, 10266003900, 10334458480, 10402311727, 10469564742, 10536218609, 10602274393, 10667733144,
  10732595865, 10796863516, 10860537092, 10923617624, 10986106017, 11048003130, 11109309915, 11170027276, 11230156129, 11289697509,
  11348652238, 11407021092, 11464804855, 11522004352, 11578620331, 11634653521, 11690104633, 11744974360, 11799263376, 11852972366,
  11906101996, 11958652883, 12010625625, 12062020831, 12112839092, 12163081041, 12212747230, 12261838096, 12310354121, 12358295767,
  12405664021, 12452458850, 12498680689, 12544329952, 12589407033, 12633912306, 12677846124, 12721208821, 12764000708, 12806222043,
  12847873096, 12888954117, 12929465333, 12969406951, 13008779156, 13047582075, 13085815849, 13123480596, 13160576414, 13197103376,
  13233061496, 13268450802, 13303271298, 13337522966, 13371205764, 13404319624, 13436864456, 13468840145, 13500246510, 13531083385,
  13561350580, 13591047879, 13620175039, 13648731791, 13676718349, 13704135325, 13730982271, 13757258799, 13782964405, 13808098555,
  13832660776, 13856650474, 13880067026, 13902910331, 13925179698, 13946874406, 13967993702, 13988536798, 14008502874, 14027891075,
  14046700611, 14064930556, 14082579949, 14099647790, 14116133148, 14132034947, 14147352072, 14162083478, 14176227967, 14189784636,
  14202752314, 14215129672, 14226915337, 14238107890, 14248705864, 14258707866, 14268112331, 14276917644, 14285122136, 14292724087,
  14299721850, 14306113592, 14311897421, 14317071384, 14321633667, 14325582296, 14328914928, 14331629471, 14333723689, 14335195145,
  14336041565, 14336260339, 14335849077, 14334804972, 14333125355, 14330807405, 14327848197, 14324244729, 14319993877, 14315092385,
  14309536907, 14303323978, 14296450012, 14288911303, 14280703981, 14271824174, 14262267709, 14252030254, 14241107305, 14229494177,
  14217185989, 14204177658, 14190463875, 14176039098, 14160897530, 14145033166, 14128439617, 14111110170, 14093037762, 14074214942,
  14054633831, 14034286080, 14013162815, 13991254596, 13968551275, 13945041938, 13920714788, 13895556988, 13869554475, 13842691675,
  13814951155, 13786313097, 13756753660, 13726809859, 13696479988, 13665762316, 13634655103, 13603218188, 13571478817, 13539342569,
  13506807641, 13473867944, 13440525903, 13406779659, 13372627332, 13338067021, 13303092419, 13267705977, 13231905734, 13195689709,
  13159055900, 13121997761, 13084508663, 13046595648, 13008265843, 12969498637, 12930287171, 12890647992, 12850574209, 12810068361,
  12769152137, 12727789762, 12685974092, 12643707619, 12600997770, 12557832340, 12514208899, 12470124979, 12425578102, 12380565748,
  12335090472, 12289149724, 12242735751, 12195845897, 12148482750, 12100643622, 12052336432, 12003547799, 11954258735, 11904477180,
  11854200249, 11803518636, 11752258037, 11700498735, 11648237715, 11595471922, 11542198257, 11488413579, 11434114703, 11379298400,
  11323955491, 11268088561, 11211694238, 11154769101, 11097309680, 11039312451, 10980767648, 10921677841, 10862039344, 10801848428,
  10741101280, 10679787575, 10617909868, 10555464190, 10492446482, 10428852631, 10364678457, 10299919712, 10234572076, 10168624230,
  10102078642, 10034930769, 9967175987, 9898809591, 9829826794, 9760310497, 9690329073, 9619701178, 9548436418, 9476514508,
  9403929943, 9330692503, 9256781094, 9182189915, 9107008078, 9031134382, 8954562640, 8877286569, 8799299724, 8720595542,
  8641167338, 8561025401, 8480145561, 8398520688, 8316143457, 8233024413, 8149137868, 8064476022, 7979049574, 7892831576,
  7805871210, 7718121607, 7629554500, 7540160873, 7449931436, 7358856680, 7266947703, 7174173581, 7080524019, 6985988462,
  6890556016, 6794237977, 6697000315, 6598831158, 6499718300, 6399683466, 6298697488, 6196694963, 6093716420, 5989735366,
  5884714664, 5778680151, 5671571643, 5563424539, 5454164417, 5343812451, 5232339820, 5119725671, 5005954062, 4891000685,
  4774840026, 4657453150, 4538816383, 4418905181, 4297695773, 4175155800, 4051281171, 3926016500, 3799329896, 3671187735,
  3541554211, 3410391052, 3277658392, 3143312584, 3007308100, 2869595489, 2730133178, 2588849163, 2445681488, 2300562945,
  2153419808, 2004171151, 1852728273, 1698992287, 1542857243, 1384191568, 1222853700, 1058680770, 891482168, 721033942,
  547062282, 369231828, 187114952, 0]

private def c172_out : List Nat :=
[0, 129780386, 258972263, 387575737, 515590918, 643017912, 769856822, 896107748, 1021770785, 1146846027,
  1271333563, 1395233477, 1518545853, 1641270770, 1763408302, 1884958519, 2005921486, 2126297262, 2246085901, 2365287453,
  2483901961, 2601929463, 2719369990, 2836223569, 2952490219, 3068169954, 3183262780, 3297768698, 3411687702, 3525019780,
  3637764913, 3749923073, 3861494224, 3972478322, 4082875315, 4192685143, 4301907736, 4410543015, 4518590891, 4626051267,
  4732924035, 4839209077, 4944906265, 5050015460, 5154536513, 5258469262, 5361813533, 5464569142, 5566735890, 5668313567,
  5769301949, 5869700799, 5969509865, 6068728881, 6167357566, 6265395625, 6362842745, 6459698599, 6555962841, 6651635109,
  6746715022, 6841202180, 6935096165, 7028396539, 7121102843, 7213214597, 7304731298, 7395652420, 7485977414, 7575705704,
  7664836689, 7753369740, 7841304200, 7928639381, 8015374566, 8101509003, 8187041907, 8271972456, 8356299788, 8440023002,
  8523141153, 8605653251, 8687558255, 8768855072, 8849542551, 8929619481, 9009084582, 9087936500, 9166173799, 9243794949,
  9320798314, 9397182129, 9472947761, 9548096559, 9622629856, 9696548965, 9769855540, 9842551383, 9914637739, 9986115832,
  10056986846, 10127251971, 10196912380, 10265969227, 10334423650, 10402276743, 10469529607, 10536183326, 10602238966, 10667697575,
  10732560158, 10796827674, 10860501118, 10923581521, 10986069787, 11047966777, 11109273441, 11169990685, 11230119424, 11289660693,
  11348615314, 11406984062, 11464767723, 11521967120, 11578583002, 11634616098, 11690067119, 11744936758, 11799225689, 11852934596,
  11906064146, 11958614955, 12010587622, 12061982756, 12112800948, 12163042830, 12212708955, 12261799760, 12310315726, 12358257316,
  12405625516, 12452420294, 12498642084, 12544291301, 12589368338, 12633873570, 12677807350, 12721170011, 12763961865, 12806183169,
  12847834194, 12888915189, 12929426381, 12969367978, 13008740164, 13047543066, 13085776826, 13123441562, 13160537371, 13197064326,
  13233022441, 13268411744, 13303232240, 13337483910, 13371166712, 13404280579, 13436825420, 13468801120, 13500207498, 13531044389,
  13561311602, 13591008921, 13620136103, 13648692879, 13676679464, 13704096468, 13730943445, 13757220006, 13782925646, 13808059833,
  13832622093, 13856611832, 13880028427, 13902871777, 13925141191, 13946835948, 13967955295, 13988498444, 14008464575, 14027852832,
  14046662427, 14064892433, 14082541888, 14099609794, 14116095218, 14131997085, 14147314281, 14162045759, 14176190322, 14189747067,
  14202714822, 14215092259, 14226878005, 14238070641, 14248668700, 14258670789, 14268075343, 14276880746, 14285085330, 14292687374,
  14299685233, 14306077072, 14311861000, 14317035064, 14321597449, 14325546182, 14328878920, 14331593570, 14333687897, 14335159463,
  14336005995, 14336224882, 14335813736, 14334769748, 14333090249, 14330772419, 14327813332, 14324209987, 14319959260, 14315057894,
  14309502544, 14303289745, 14296415910, 14288877334, 14280670146, 14271790474, 14262234146, 14251996829, 14241074020, 14229461033,
  14217152988, 14204144801, 14190431164, 14176006534, 14160865115, 14145000901, 14128407503, 14111078209, 14093005955, 14074183290,
  14054602335, 14034254742, 14013131636, 13991223578, 13968520419, 13945011245, 13920684260, 13895526627, 13869524282, 13842661651,
  13814921301, 13786283414, 13756724150, 13726780521, 13696450823, 13665733324, 13634626284, 13603189542, 13571450344, 13539314268,
  13506779512, 13473839988, 13440498120, 13406752049, 13372599894, 13338039756, 13303065326, 13267679056, 13231878986, 13195663133,
  13159029496, 13121971530, 13084482604, 13046569762, 13008240130, 12969473096, 12930261803, 12890622797, 12850549187, 12810043511,
  12769127460, 12727765258, 12685949761, 12643683461, 12600973785, 12557808528, 12514185260, 12470101513, 12425554809, 12380542628,
  12335067524, 12289126949, 12242713149, 12195823468, 12148460494, 12100621538, 12052314521, 12003526060, 11954237169, 11904455786,
  11854179028, 11803497587, 11752237160, 11700478031, 11648217184, 11595451563, 11542178071, 11488393566, 11434094863, 11379278733,
  11323935997, 11268069240, 11211675089, 11154750125, 11097290876, 11039293819, 10980749189, 10921659554, 10862021229, 10801830485,
  10741083510, 10679769977, 10617892442, 10555446937, 10492429401, 10428835722, 10364661720, 10299903148, 10234555685, 10168608011,
  10102062596, 10034914896, 9967160287, 9898794064, 9829811440, 9760295316, 9690314065, 9619686342, 9548421755, 9476500018,
  9403915625, 9330678357, 9256767120, 9182176114, 9106994449, 9031120926, 8954549357, 8877273459, 8799286787, 8720582778,
  8641154746, 8561012982, 8480133314, 8398508613, 8316131554, 8233012683, 8149126311, 8064464638, 7979038362, 7892820536,
  7805860343, 7718110912, 7629543978, 7540150523, 7449921258, 7358846675, 7266937871, 7174163921, 7080514531, 6985979147,
  6890546873, 6794229006, 6696991516, 6598822531, 6499709846, 6399675185, 6298689379, 6196687027, 6093708657, 5989727776,
  5884707247, 5778672907, 5671564571, 5563417639, 5454157690, 5343805896, 5232333438, 5119719461, 5005948024, 4890994819,
  4774834333, 4657447630, 4538811035, 4418900005, 4297690770, 4175150969, 4051276513, 3926012014, 3799325582, 3671183593,
  3541550241, 3410387254, 3277654767, 3143309132, 3007304821, 2869592382, 2730130243, 2588846401, 2445678898, 2300560528,
  2153417563, 2004169079, 1852726374, 1698990561, 1542855689, 1384190187, 1222852492, 1058679734, 891481305, 721033251,
  547061764, 369231483, 187114780, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 433 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 303 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 81673770 82306900 1000000 tailC_130_1024 303 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 181740801791 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    181740801791 * 633130 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 433, (runPrimalTours 433 130 1024 60 (gsInitList180 433)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 433) (b := 130) (epsP := 1024) (s_sub_b := 303) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 81673770) (bp := 82306900) (p := 633130) (q := 1000000)
    (D := 1000000000) (A := 181740801791) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 433 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 261) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 433 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 261) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 433 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 433 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 433 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 433 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 433 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 433 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 433 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 433 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 129780383 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 433 W14_D_FIN W14_EPS_172 (runCone 433 w14OuterCone c172_out) = 129780383 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 129780383 D24 (478353 * 478353) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 433 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 433 433 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 433 433 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 433, (gsSchedUQ24_180 433 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 433 w14OuterStages = (runPrimalTours 433 172 W14_EPS_172 20 (runPrimalTours 433 130 W14_EPS_PRE 60 (gsInitList180 433))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 433 w14OuterStages = (runPrimalTours 433 172 44000 20 (runPrimalTours 433 130 1024 60 (gsInitList180 433))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 433 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 433) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 433) (le_refl 433)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 433) (le_refl 433)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 129780383 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 433 W14_D_FIN W14_EPS_172
            (runCone 433 w14OuterCone (gsSchedUQ24_180 433 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 433 W14_D_FIN W14_EPS_172 (runCone 433 w14OuterCone c172_out) := hmono_n
      _ = 129780383 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((129780383 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((478353 * 478353 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
