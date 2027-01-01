import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 381` Hermite Multiplier (`gamma = 30689230 / 1000000 = 30.689230`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x15` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `114887018` (`gamma_exact = 30.688867 <= 30.689230`).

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
def W14_GAMMA_NUM : Nat := 30689230
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 15 W14_EPS_172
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
[0, 959837440, 1914623104, 2864356992, 3809039104, 4748669440, 5683248000, 6612774784, 7537249792, 8456673024,
  9371044480, 10280364160, 11184632064, 12083848192, 12978012544, 13867125120, 14751185920, 15630194944, 16504152192, 17373057664,
  18236911360, 19095713280, 19949463424, 20798161792, 21641808384, 22480403200, 23313946240, 24142437504, 24965876992, 25784264704,
  26597600640, 27405884800, 28209117184, 29007297792, 29800426624, 30588503680, 31371528960, 32149502464, 32922424192, 33690294144,
  34453112320, 35210878720, 35963593344, 36711256192, 37453867264, 38191426560, 38923934080, 39651389824, 40373793792, 41091145984,
  41803446400, 42510695040, 43212891904, 43910036992, 44602130304, 45289171840, 45971161600, 46648099584, 47319985792, 47986820224,
  48648602880, 49305333760, 49957012864, 50603640192, 51245215744, 51881739520, 52513211520, 53139631744, 53761000192, 54377316864,
  54988581760, 55594794880, 56195956224, 56792065792, 57383123584, 57969129600, 58550083840, 59125986304, 59696836992, 60262635904,
  60823383040, 61379078400, 61929721984, 62475313792, 63015853824, 63551342080, 64081778560, 64607163264, 65127496192, 65642777344,
  66153006720, 66658184320, 67158310144, 67653384192, 68143406464, 68628376960, 69108295680, 69583162624, 70052977792, 70517741184,
  70977452800, 71432112640, 71881720704, 72326276992, 72765781504, 73200234240, 73629635200, 74053984384, 74473281792, 74887527424,
  75296721280, 75700863360, 76099953664, 76493992192, 76882978944, 77266913920, 77645797120, 78019628544, 78388408192, 78752136064,
  79110812160, 79464436480, 79813009024, 80156529792, 80494998784, 80828416000, 81156781440, 81480095104, 81798356992, 82111567104,
  82419725440, 82722832000, 83020886784, 83313889792, 83601841024, 83884740480, 84162588160, 84435384064, 84703128192, 84965820544,
  85223461120, 85476049920, 85723586944, 85966072192, 86203505664, 86435887360, 86663217280, 86885495424, 87102721792, 87314896384,
  87522019200, 87724090240, 87921109504, 88113076992, 88299992704, 88481856640, 88658668800, 88830429184, 88997137792, 89158794624,
  89315399680, 89466952960, 89613454464, 89754904192, 89891302144, 90022648320, 90148942720, 90270185344, 90386376192, 90497515264,
  90603602560, 90704638080, 90800621824, 90891553792, 90977433984, 91058262400, 91134039040, 91204763904, 91270436992, 91331058304,
  91386627840, 91437145600, 91482611584, 91523025792, 91558388224, 91588698880, 91613957760, 91634164864, 91649320192, 91659423744,
  91664475520, 91664475520, 91659423744, 91649320192, 91634164864, 91613957760, 91588698880, 91558388224, 91523025792, 91482611584,
  91437145600, 91386627840, 91331058304, 91270436992, 91204763904, 91134039040, 91058262400, 90977433984, 90891553792, 90800621824,
  90704638080, 90603602560, 90497515264, 90386376192, 90270185344, 90148942720, 90022648320, 89891302144, 89754904192, 89613454464,
  89466952960, 89315399680, 89158794624, 88997137792, 88830429184, 88658668800, 88481856640, 88299992704, 88113076992, 87921109504,
  87724090240, 87522019200, 87314896384, 87102721792, 86885495424, 86663217280, 86435887360, 86203505664, 85966072192, 85723586944,
  85476049920, 85223461120, 84965820544, 84703128192, 84435384064, 84162588160, 83884740480, 83601841024, 83313889792, 83020886784,
  82722832000, 82419725440, 82111567104, 81798356992, 81480095104, 81156781440, 80828416000, 80494998784, 80156529792, 79813009024,
  79464436480, 79110812160, 78752136064, 78388408192, 78019628544, 77645797120, 77266913920, 76882978944, 76493992192, 76099953664,
  75700863360, 75296721280, 74887527424, 74473281792, 74053984384, 73629635200, 73200234240, 72765781504, 72326276992, 71881720704,
  71432112640, 70977452800, 70517741184, 70052977792, 69583162624, 69108295680, 68628376960, 68143406464, 67653384192, 67158310144,
  66658184320, 66153006720, 65642777344, 65127496192, 64607163264, 64081778560, 63551342080, 63015853824, 62475313792, 61929721984,
  61379078400, 60823383040, 60262635904, 59696836992, 59125986304, 58550083840, 57969129600, 57383123584, 56792065792, 56195956224,
  55594794880, 54988581760, 54377316864, 53761000192, 53139631744, 52513211520, 51881739520, 51245215744, 50603640192, 49957012864,
  49305333760, 48648602880, 47986820224, 47319985792, 46648099584, 45971161600, 45289171840, 44602130304, 43910036992, 43212891904,
  42510695040, 41803446400, 41091145984, 40373793792, 39651389824, 38923934080, 38191426560, 37453867264, 36711256192, 35963593344,
  35210878720, 34453112320, 33690294144, 32922424192, 32149502464, 31371528960, 30588503680, 29800426624, 29007297792, 28209117184,
  27405884800, 26597600640, 25784264704, 24965876992, 24142437504, 23313946240, 22480403200, 21641808384, 20798161792, 19949463424,
  19095713280, 18236911360, 17373057664, 16504152192, 15630194944, 14751185920, 13867125120, 12978012544, 12083848192, 11184632064,
  10280364160, 9371044480, 8456673024, 7537249792, 6612774784, 5683248000, 4748669440, 3809039104, 2864356992, 1914623104,
  959837440, 0]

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
[0, 138215996, 275709813, 412481360, 548530561, 683857353, 818461689, 952343533, 1085502862, 1217939667,
  1349653950, 1480645725, 1610915016, 1740461860, 1869286303, 1997388402, 2124768224, 2251425844, 2377361347, 2502574827,
  2627066386, 2750836134, 2873884189, 2996210675, 3117815724, 3238699474, 3358862070, 3478303662, 3597024407, 3715024465,
  3832304002, 3948863188, 4064702197, 4179821207, 4294220400, 4407899966, 4520860106, 4633101024, 4744622924, 4855426013,
  4965510495, 5074876578, 5183524467, 5291454367, 5398666488, 5505161038, 5610938223, 5715998247, 5820341310, 5923967610,
  6026877341, 6129070695, 6230547859, 6331309017, 6431354346, 6530684020, 6629298206, 6727197067, 6824380760, 6920849434,
  7016603235, 7111642302, 7205966766, 7299576750, 7392472367, 7484653722, 7576120909, 7666874014, 7756913111, 7846238263,
  7934849521, 8022746925, 8109930503, 8196400269, 8282156224, 8367198356, 8451526639, 8535141031, 8618041473, 8700227892,
  8781700196, 8862458276, 8942502005, 9021831237, 9100445806, 9178345527, 9255530192, 9331999572, 9407753415, 9482791446,
  9557113365, 9630718846, 9703607538, 9775779060, 9847233004, 9917968933, 9987986378, 10057284840, 10125863784, 10193722641,
  10260860805, 10327277631, 10392972435, 10457944489, 10522193023, 10585717219, 10648516212, 10710589086, 10771934869, 10832552532,
  10892440987, 10951599080, 11010025588, 11067719215, 11124678587, 11180902245, 11236388637, 11291136113, 11345142911, 11398407150,
  11450926812, 11502699729, 11553723556, 11603995738, 11653518398, 11702293705, 11750323706, 11797610287, 11844155381, 11889960884,
  11935029375, 11979362073, 12022960804, 12065827357, 12107963484, 12149370900, 12190051282, 12230006270, 12269237467, 12307746393,
  12345534576, 12382603506, 12418954635, 12454589378, 12489509112, 12523715128, 12557208726, 12589991170, 12622063683, 12653427451,
  12684083571, 12714033151, 12743277260, 12771816928, 12799653145, 12826786862, 12853218990, 12878950398, 12903981864, 12928314177,
  12951948085, 12974884297, 12997123478, 13018666251, 13039513874, 13059668120, 13079129353, 13097898010, 13115974366, 13133358654,
  13150051179, 13166052082, 13181361458, 13195980087, 13209907965, 13223145040, 13235691213, 13247546334, 13258710206, 13269182582,
  13278963294, 13288051992, 13296448273, 13304151680, 13311161841, 13317478191, 13323100107, 13328027054, 13332258295, 13335793476,
  13338631885, 13340772599, 13342214633, 13342956937, 13342998397, 13342337992, 13340974473, 13338906519, 13336132740, 13332651673,
  13328461952, 13323561961, 13317950004, 13311624306, 13304583271, 13296825092, 13288347474, 13279148449, 13269225863, 13258577292,
  13247200530, 13235092924, 13222252115, 13208675190, 13194359421, 13179301879, 13163499498, 13146949114, 13129647399, 13111590856,
  13092775869, 13073198668, 13052855323, 13031741752, 13009853657, 12987186740, 12963736313, 12939497477, 12914465113, 12888633867,
  12861998132, 12834552039, 12806289428, 12777203837, 12747288475, 12716536284, 12684939708, 12652490772, 12619181049, 12585001610,
  12549942974, 12513995053, 12477147079, 12439387554, 12400704060, 12361083190, 12320510395, 12278969777, 12236443850, 12192913173,
  12148355902, 12102747126, 12056057149, 12008891523, 11961258171, 11913143714, 11864529168, 11815422474, 11765820751, 11715814695,
  11665230005, 11614146968, 11562562571, 11510473762, 11457877446, 11404770484, 11351149695, 11297011852, 11242347780, 11187160067,
  11131445345, 11075200196, 11018421153, 10961104697, 10903241065, 10844832830, 10785876311, 10726367782, 10666303435, 10605672947,
  10544478879, 10482717266, 10420384052, 10357475129, 10293986322, 10229913387, 10165252009, 10099990873, 10034132452, 9967672208,
  9900605522, 9832927695, 9764633944, 9695807176, 9626515769, 9556578385, 9486004636, 9414774243, 9342881706, 9270336812,
  9197118473, 9123220895, 9048733195, 8973554181, 8897677672, 8821097392, 8743806904, 8665799651, 8587068957, 8507625119,
  8427443974, 8346518401, 8264841084, 8182422578, 8099237203, 8015277168, 7930553182, 7845038307, 7758781736, 7671736610,
  7583874673, 7495186920, 7405664073, 7315296636, 7224095719, 7132030411, 7039090431, 6945265237, 6850543950, 6754937880,
  6658413014, 6560957496, 6462559137, 6363239678, 6262969970, 6161684630, 6059424207, 5956162227, 5851861576, 5746548113,
  5640161678, 5532737695, 5424201769, 5314575101, 5203828899, 5091942340, 4978899515, 4864676150, 4749246767, 4632592470,
  4514689624, 4395513729, 4275041061, 4153239309, 4030104437, 3905581114, 3779637511, 3652240070, 3523353057, 3392938277,
  3260955950, 3127362522, 2992112566, 2855156745, 2716453611, 2575931302, 2433528018, 2289176731, 2142803920, 1994328895,
  1843663230, 1690708364, 1535358737, 1377483254, 1216940951, 1053569724, 887179988, 717549223, 544405767, 367417843,
  186164984, 0]

private def eVec130 : List Nat :=
[0, 13779037, 27471123, 41075749, 54592416, 68020639, 81359945, 94609875, 107769981, 120839827,
  133818991, 146707059, 159503633, 172208324, 184820756, 197340562, 209767387, 222100889, 234340734, 246486600,
  258538175, 270495158, 282357257, 294124192, 305795691, 317371494, 328851347, 340235009, 351522248, 362712839,
  373806568, 384803231, 395702630, 406504579, 417208897, 427815414, 438323969, 448734407, 459046583, 469260360,
  479375606, 489392201, 499310031, 509128988, 518848974, 528469897, 537991673, 547414224, 556737480, 565961378,
  575085861, 584110880, 593036391, 601862358, 610588752, 619215548, 627742728, 636170283, 644498206, 652726498,
  660855166, 668884223, 676813685, 684643579, 692373931, 700004778, 707536160, 714968121, 722300713, 729533990,
  736668014, 743702850, 750638569, 757475246, 764212961, 770851799, 777391848, 783833203, 790175961, 796420225,
  802566102, 808613701, 814563139, 820414534, 826168009, 831823692, 837381712, 842842204, 848205306, 853471161,
  858639914, 863711713, 868686712, 873565065, 878346932, 883032475, 887621861, 892115257, 896512836, 900814772,
  905021243, 909132431, 913148518, 917069691, 920896140, 924628056, 928265635, 931809072, 935258568, 938614325,
  941876548, 945045444, 948121222, 951104094, 953994275, 956791979, 959497425, 962110835, 964632430, 967062435,
  969401077, 971648583, 973805185, 975871114, 977847069, 979733740, 981531815, 983241976, 984864899, 986401254,
  987851707, 989216921, 990497549, 991694243, 992807649, 993838406, 994787152, 995654516, 996441125, 997147600,
  997774557, 998322608, 998792360, 999184416, 999499372, 999737822, 999900355, 999987555, 1000000000, 999938266,
  999802924, 999594540, 999313676, 998960889, 998536732, 998041755, 997476502, 996841514, 996137327, 995364474,
  994523483, 993614878, 992639178, 991596901, 990488558, 989314657, 988075703, 986772197, 985404634, 983973508,
  982479307, 980922516, 979303618, 977623089, 975881405, 974079035, 972216445, 970294101, 968312460, 966271979,
  964173112, 962016306, 959802007, 957530659, 955202699, 952818563, 950378684, 947883489, 945333405, 942728854,
  940070255, 937358023, 934592572, 931774309, 928903643, 925980975, 923006706, 919981233, 916904949, 913778246,
  910601512, 907375130, 904099483, 900774951, 897401909, 893980729, 890511784, 886995439, 883432060, 879822008,
  876165643, 872463320, 868715394, 864922214, 861084130, 857201485, 853274625, 849303887, 845289611, 841232130,
  837131777, 832988883, 828803773, 824576774, 820308206, 815998391, 811647644, 807256282, 802824616, 798352957,
  793841612, 789290886, 784701082, 780072502, 775405442, 770700200, 765957069, 761176340, 756358303, 751503245,
  746611449, 741683200, 736718777, 731718459, 726682521, 721611238, 716504882, 711363722, 706188027, 700978061,
  695734088, 690456371, 685145169, 679833967, 674522765, 669211563, 663900361, 658589159, 653277957, 647966755,
  642655553, 637344351, 632033149, 626721947, 621410745, 616099543, 610788341, 605477139, 600165937, 594854735,
  589543533, 584232330, 578921127, 573609924, 568298721, 562987518, 557676315, 552365112, 547053909, 541742706,
  536431503, 531120300, 525809097, 520497894, 515186691, 509875488, 504564285, 499253082, 493941879, 488630676,
  483319473, 478008270, 472697067, 467385864, 462074661, 456763458, 451452255, 446141052, 440829849, 435518646,
  430207443, 424896240, 419585037, 414273834, 408962631, 403651428, 398340225, 393029022, 387717819, 382406616,
  377095413, 371784210, 366473007, 361161804, 355850601, 350539398, 345228195, 339916992, 334605789, 329294586,
  323983383, 318672180, 313360977, 308049774, 302738571, 297427368, 292116165, 286804962, 281493759, 276182556,
  270871353, 265560150, 260248947, 254937744, 249626541, 244315338, 239004135, 233692932, 228381729, 223070526,
  217759323, 212448120, 207136917, 201825714, 196514511, 191203308, 185892105, 180580902, 175269699, 169958496,
  164647293, 159336090, 154024887, 148713684, 143402481, 138091278, 132780075, 127468872, 122157669, 116846466,
  111535263, 106224060, 100912857, 95601654, 90290451, 84979248, 79668045, 74356842, 69045639, 63734436,
  58423233, 53112030, 47800827, 42489624, 37178421, 31867218, 26556015, 21244812, 15933609, 10622406,
  5311203, 0]

private def u130 : List Nat :=
[0, 138215997, 275709814, 412481361, 548530562, 683857354, 818461690, 952343534, 1085502863, 1217939668,
  1349653951, 1480645727, 1610915018, 1740461862, 1869286305, 1997388404, 2124768226, 2251425846, 2377361349, 2502574829,
  2627066388, 2750836136, 2873884191, 2996210678, 3117815727, 3238699477, 3358862073, 3478303665, 3597024410, 3715024468,
  3832304005, 3948863191, 4064702200, 4179821210, 4294220403, 4407899969, 4520860110, 4633101028, 4744622928, 4855426017,
  4965510499, 5074876582, 5183524471, 5291454371, 5398666492, 5505161042, 5610938227, 5715998251, 5820341314, 5923967614,
  6026877346, 6129070700, 6230547864, 6331309022, 6431354351, 6530684025, 6629298211, 6727197072, 6824380765, 6920849439,
  7016603240, 7111642307, 7205966771, 7299576755, 7392472372, 7484653727, 7576120914, 7666874020, 7756913117, 7846238269,
  7934849527, 8022746931, 8109930509, 8196400275, 8282156230, 8367198362, 8451526645, 8535141037, 8618041479, 8700227898,
  8781700202, 8862458282, 8942502011, 9021831243, 9100445812, 9178345533, 9255530198, 9331999578, 9407753421, 9482791452,
  9557113372, 9630718853, 9703607545, 9775779067, 9847233011, 9917968940, 9987986385, 10057284847, 10125863791, 10193722648,
  10260860812, 10327277638, 10392972442, 10457944496, 10522193030, 10585717226, 10648516219, 10710589093, 10771934876, 10832552539,
  10892440994, 10951599087, 11010025595, 11067719222, 11124678594, 11180902252, 11236388644, 11291136120, 11345142918, 11398407157,
  11450926819, 11502699736, 11553723563, 11603995745, 11653518405, 11702293712, 11750323713, 11797610294, 11844155388, 11889960891,
  11935029382, 11979362080, 12022960811, 12065827364, 12107963491, 12149370907, 12190051289, 12230006277, 12269237474, 12307746400,
  12345534583, 12382603513, 12418954642, 12454589385, 12489509119, 12523715135, 12557208733, 12589991177, 12622063690, 12653427458,
  12684083578, 12714033158, 12743277267, 12771816935, 12799653152, 12826786869, 12853218997, 12878950405, 12903981871, 12928314184,
  12951948092, 12974884304, 12997123485, 13018666258, 13039513881, 13059668127, 13079129360, 13097898017, 13115974373, 13133358661,
  13150051186, 13166052089, 13181361465, 13195980094, 13209907972, 13223145047, 13235691220, 13247546341, 13258710213, 13269182589,
  13278963301, 13288051999, 13296448280, 13304151687, 13311161848, 13317478198, 13323100114, 13328027061, 13332258302, 13335793483,
  13338631892, 13340772606, 13342214640, 13342956944, 13342998404, 13342337999, 13340974480, 13338906526, 13336132747, 13332651680,
  13328461959, 13323561968, 13317950011, 13311624313, 13304583278, 13296825099, 13288347481, 13279148456, 13269225870, 13258577299,
  13247200537, 13235092931, 13222252122, 13208675197, 13194359428, 13179301886, 13163499504, 13146949120, 13129647405, 13111590862,
  13092775875, 13073198674, 13052855329, 13031741758, 13009853663, 12987186746, 12963736319, 12939497483, 12914465119, 12888633873,
  12861998138, 12834552045, 12806289434, 12777203843, 12747288481, 12716536290, 12684939714, 12652490778, 12619181055, 12585001616,
  12549942980, 12513995059, 12477147085, 12439387560, 12400704066, 12361083196, 12320510401, 12278969782, 12236443855, 12192913178,
  12148355907, 12102747131, 12056057154, 12008891528, 11961258176, 11913143719, 11864529173, 11815422479, 11765820756, 11715814700,
  11665230010, 11614146973, 11562562576, 11510473767, 11457877451, 11404770489, 11351149700, 11297011857, 11242347785, 11187160072,
  11131445350, 11075200201, 11018421158, 10961104702, 10903241069, 10844832834, 10785876315, 10726367786, 10666303439, 10605672951,
  10544478883, 10482717270, 10420384056, 10357475133, 10293986326, 10229913391, 10165252013, 10099990877, 10034132456, 9967672212,
  9900605526, 9832927699, 9764633948, 9695807180, 9626515773, 9556578389, 9486004640, 9414774247, 9342881710, 9270336816,
  9197118477, 9123220898, 9048733198, 8973554184, 8897677675, 8821097395, 8743806907, 8665799654, 8587068960, 8507625122,
  8427443977, 8346518404, 8264841087, 8182422581, 8099237206, 8015277171, 7930553185, 7845038310, 7758781739, 7671736613,
  7583874676, 7495186923, 7405664076, 7315296639, 7224095722, 7132030414, 7039090434, 6945265240, 6850543952, 6754937882,
  6658413016, 6560957498, 6462559139, 6363239680, 6262969972, 6161684632, 6059424209, 5956162229, 5851861578, 5746548115,
  5640161680, 5532737697, 5424201771, 5314575103, 5203828901, 5091942342, 4978899517, 4864676152, 4749246769, 4632592472,
  4514689626, 4395513731, 4275041063, 4153239311, 4030104439, 3905581115, 3779637512, 3652240071, 3523353058, 3392938278,
  3260955951, 3127362523, 2992112567, 2855156746, 2716453612, 2575931303, 2433528019, 2289176732, 2142803921, 1994328896,
  1843663231, 1690708365, 1535358738, 1377483255, 1216940952, 1053569725, 887179989, 717549224, 544405768, 367417844,
  186164985, 0]

private def c172_m0 : List Nat :=
[0, 114887033, 229183735, 342889811, 456004948, 568528819, 680461078, 791801362, 902549291, 1012704466,
  1122266468, 1231234858, 1339609178, 1447388948, 1554573665, 1661162803, 1767155812, 1872552118, 1977351118, 2081552184,
  2185154659, 2288157856, 2390561056, 2492363508, 2593564427, 2694162990, 2794158337, 2893549566, 2992335732, 3090515844,
  3188088862, 3285053693, 3381409186, 3477154130, 3572287245, 3666807177, 3760712490, 3854001653, 3946673031, 4038724859,
  4130158504, 4220975315, 4311176625, 4400763746, 4489738333, 4578102189, 4665856557, 4753002663, 4839541689, 4925474826,
  5010803247, 5095528106, 5179650541, 5263171645, 5346092520, 5428414250, 5510137901, 5591264521, 5671795115, 5751730642,
  5831072097, 5909820511, 5987976788, 6065541789, 6142516464, 6218901719, 6294698468, 6369907747, 6444530378, 6518567136,
  6592018807, 6664886214, 6737170105, 6808871211, 6879990242, 6950527891, 7020484831, 7089861748, 7158659307, 7226878126,
  7294518802, 7361581945, 7428068146, 7493978037, 7559312170, 7624070983, 7688254958, 7751864557, 7814900766, 7877363553,
  7939253352, 8000570577, 8061315623, 8121488863, 8181090651, 8240121320, 8298581182, 8356470494, 8413789526, 8470538528,
  8526717728, 8582327332, 8637367525, 8691838435, 8745740202, 8799072945, 8851836761, 8904031723, 8955657845, 9006715155,
  9057203658, 9107123335, 9156474144, 9205256018, 9253468866, 9301112572, 9348186956, 9394691853, 9440627072, 9485992397,
  9530787585, 9575012367, 9618666958, 9661751968, 9704266951, 9746211517, 9787585163, 9828387355, 9868617620, 9908275365,
  9947359966, 9985871321, 10023808741, 10061171504, 10097958856, 10134170010, 10169804145, 10204860407, 10239338006, 10273236017,
  10306553477, 10339289387, 10371442816, 10403012688, 10433997888, 10464397370, 10494209938, 10523434687, 10552070447, 10580115889,
  10607569639, 10634430279, 10660696342, 10686366435, 10711438992, 10735912399, 10759784987, 10783055035, 10805720897, 10827780740,
  10849232671, 10870074738, 10890305126, 10909921862, 10928922603, 10947305256, 10965067586, 10982207156, 10998721691, 11014608582,
  11029865439, 11044489454, 11058477958, 11071828131, 11084537047, 11096601705, 11108018980, 11118785617, 11128898270, 11138353473,
  11147147640, 11155277066, 11162737881, 11169526211, 11175637885, 11181068570, 11185813763, 11189868778, 11193228735, 11195888550,
  11197842915, 11199086287, 11199612870, 11199416658, 11198491262, 11196829970, 11194425718, 11191271055, 11187358102, 11182678511,
  11177223407, 11170983351, 11163948193, 11156107021, 11147448037, 11137958405, 11127624061, 11116429431, 11104357083, 11091387198,
  11077495935, 11063220308, 11048558611, 11033509113, 11018070074, 11002301333, 10986230136, 10969762062, 10952895307, 10935623784,
  10917949917, 10899871847, 10881387693, 10862495556, 10843189128, 10823470860, 10803338791, 10782790940, 10761825305, 10740435340,
  10718614416, 10696369575, 10673707944, 10650608912, 10627065620, 10603094615, 10578689006, 10553851332, 10528603282, 10502909081,
  10476761585, 10450163286, 10423121611, 10395624355, 10367669088, 10339253342, 10310374639, 10281030459, 10251223357, 10220950783,
  10190204984, 10158983304, 10127288331, 10095117376, 10062478360, 10029357900, 9995737010, 9961623628, 9927014871, 9892001432,
  9856409007, 9820317879, 9783725033, 9746627414, 9709021923, 9670905419, 9632274717, 9593126588, 9553451853, 9513253097,
  9472526948, 9431269985, 9389478737, 9347149682, 9304273053, 9260851420, 9216881097, 9172358355, 9127279381, 9081633850,
  9035424317, 8988646813, 8941297278, 8893371600, 8844865600, 8795775029, 8746095567, 8695815895, 8644938481, 8593458782,
  8541372174, 8488673952, 8435359329, 8381511206, 8327197956, 8272238234, 8216641648, 8160387912, 8103471520, 8045902254,
  7987659018, 7928736013, 7869222349, 7809016827, 7748113259, 7686505362, 7624186691, 7561150683, 7497390653, 7432916890,
  7367705224, 7301748524, 7235039466, 7167588596, 7099370225, 7030376553, 6960618279, 6890068454, 6818776262, 6746694833,
  6673795900, 6600070446, 6525509182, 6450102600, 6373861797, 6296755849, 6218774461, 6139907078, 6060142806, 5979492940,
  5897923452, 5815422469, 5731977785, 5647611125, 5562293320, 5475958969, 5388648600, 5300335720, 5210983192, 5120616853,
  5029176519, 4936697589, 4843105641, 4748421849, 4652617392, 4555671416, 4457567980, 4358282776, 4257790291, 4156071589,
  4053102995, 3948859967, 3843318733, 3736446933, 3628240478, 3518643981, 3407625551, 3295151563, 3181186213, 3065691227,
  2948626741, 2829949107, 2709612797, 2587568360, 2463774223, 2338158382, 2210658881, 2081208512, 1949733549, 1816153066,
  1680378362, 1542310550, 1401843679, 1258846178, 1113176484, 964671727, 813141299, 658361247, 500057761, 337895481,
  171446779, 0]

private def c172_out : List Nat :=
[0, 114887023, 229183715, 342889781, 456004908, 568528769, 680461018, 791801293, 902549213, 1012704378,
  1122266370, 1231234751, 1339609062, 1447388823, 1554573531, 1661162660, 1767155661, 1872551958, 1977350950, 2081552008,
  2185154475, 2288157663, 2390560855, 2492363299, 2593564210, 2694162765, 2794158104, 2893549325, 2992335483, 3090515587,
  3188088597, 3285053420, 3381408906, 3477153843, 3572286951, 3666806876, 3760712182, 3854001338, 3946672709, 4038724530,
  4130158168, 4220974973, 4311176276, 4400763391, 4489737972, 4578101822, 4665856184, 4753002284, 4839541304, 4925474435,
  5010802850, 5095527704, 5179650133, 5263171232, 5346092102, 5428413827, 5510137473, 5591264088, 5671794677, 5751730199,
  5831071649, 5909820058, 5987976330, 6065541326, 6142515996, 6218901246, 6294697991, 6369907266, 6444529893, 6518566647,
  6592018313, 6664885716, 6737169603, 6808870705, 6879989732, 6950527377, 7020484314, 7089861227, 7158658783, 7226877598,
  7294518271, 7361581411, 7428067608, 7493977496, 7559311626, 7624070436, 7688254408, 7751864004, 7814900210, 7877362994,
  7939252790, 8000570012, 8061315055, 8121488293, 8181090079, 8240120745, 8298580605, 8356469915, 8413788945, 8470537945,
  8526717143, 8582326745, 8637366936, 8691837844, 8745739609, 8799072350, 8851836164, 8904031125, 8955657245, 9006714554,
  9057203055, 9107122731, 9156473538, 9205255410, 9253468257, 9301111962, 9348186345, 9394691241, 9440626459, 9485991783,
  9530786970, 9575011751, 9618666341, 9661751350, 9704266332, 9746210898, 9787584543, 9828386735, 9868617000, 9908274744,
  9947359344, 9985870699, 10023808118, 10061170880, 10097958232, 10134169386, 10169803521, 10204859783, 10239337382, 10273235393,
  10306552853, 10339288764, 10371442193, 10403012065, 10433997265, 10464396748, 10494209316, 10523434066, 10552069826, 10580115268,
  10607569019, 10634429659, 10660695723, 10686365816, 10711438374, 10735911781, 10759784370, 10783054419, 10805720282, 10827780126,
  10849232058, 10870074126, 10890304516, 10909921253, 10928921996, 10947304651, 10965066983, 10982206554, 10998721091, 11014607983,
  11029864841, 11044488857, 11058477363, 11071827538, 11084536456, 11096601116, 11108018393, 11118785032, 11128897686, 11138352891,
  11147147060, 11155276488, 11162737305, 11169525637, 11175637313, 11181068000, 11185813195, 11189868213, 11193228172, 11195887989,
  11197842356, 11199085731, 11199612316, 11199416106, 11198490712, 11196829422, 11194425173, 11191270512, 11187357562, 11182677974,
  11177222873, 11170982820, 11163947665, 11156106495, 11147447514, 11137957885, 11127623544, 11116428917, 11104356571, 11091386688,
  11077495428, 11063219803, 11048558109, 11033508614, 11018069578, 11002300840, 10986229646, 10969761575, 10952894823, 10935623303,
  10917949439, 10899871372, 10881387221, 10862495087, 10843188662, 10823470397, 10803338331, 10782790483, 10761824850, 10740434888,
  10718613967, 10696369129, 10673707501, 10650608472, 10627065183, 10603094181, 10578688575, 10553850904, 10528602857, 10502908659,
  10476761166, 10450162870, 10423121198, 10395623945, 10367668681, 10339252938, 10310374238, 10281030061, 10251222962, 10220950391,
  10190204595, 10158982918, 10127287948, 10095116996, 10062477983, 10029357526, 9995736639, 9961623260, 9927014506, 9892001069,
  9856408647, 9820317522, 9783724679, 9746627063, 9709021575, 9670905074, 9632274375, 9593126249, 9553451517, 9513252764,
  9472526618, 9431269658, 9389478413, 9347149361, 9304272735, 9260851105, 9216880785, 9172358045, 9127279074, 9081633546,
  9035424015, 8988646514, 8941296982, 8893371307, 8844865310, 8795774742, 8746095283, 8695815614, 8644938203, 8593458507,
  8541371902, 8488673683, 8435359063, 8381510943, 8327197696, 8272237977, 8216641394, 8160387661, 8103471272, 8045902008,
  7987658775, 7928735773, 7869222112, 7809016593, 7748113028, 7686505134, 7624186466, 7561150461, 7497390434, 7432916674,
  7367705011, 7301748314, 7235039259, 7167588392, 7099370024, 7030376355, 6960618084, 6890068262, 6818776073, 6746694647,
  6673795717, 6600070266, 6525509005, 6450102426, 6373861626, 6296755681, 6218774296, 6139906916, 6060142647, 5979492784,
  5897923299, 5815422319, 5731977638, 5647610981, 5562293179, 5475958831, 5388648465, 5300335588, 5210983063, 5120616727,
  5029176396, 4936697469, 4843105524, 4748421735, 4652617281, 4555671308, 4457567875, 4358282674, 4257790192, 4156071493,
  4053102902, 3948859877, 3843318646, 3736446849, 3628240397, 3518643903, 3407625476, 3295151491, 3181186144, 3065691161,
  2948626678, 2829949047, 2709612740, 2587568306, 2463774172, 2338158334, 2210658836, 2081208470, 1949733510, 1816153030,
  1680378329, 1542310520, 1401843652, 1258846154, 1113176463, 964671709, 813141284, 658361235, 500057752, 337895475,
  171446776, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 381 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 251 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 71144145 71695650 1000000 tailC_130_1024 251 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 145668025870 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    145668025870 * 551505 ^ 40 ≤ 7 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 381, (runPrimalTours 381 130 1024 40 (gsInitList180 381)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 381) (b := 130) (epsP := 1024) (s_sub_b := 251) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 71144145) (bp := 71695650) (p := 551505) (q := 1000000)
    (D := 1000000000) (A := 145668025870) (B := 7) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 381 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 209) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 381 172 44000 1 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 209) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 381 172 44000 15 u130 = c172_out := by
  have ha0 : runPrimalTours 381 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 381 172 44000 15 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 381 172 44000 t u130) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 381 172 44000 14 1 u130).trans
        ((congrArg (runPrimalTours 381 172 44000 1) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 381 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 381 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 114887018 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 381 W14_D_FIN W14_EPS_172 (runCone 381 w14OuterCone c172_out) = 114887018 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 114887018 D24 (30689230 * 30689230) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 381 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 381 381 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 381 381 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 381, (gsSchedUQ24_180 381 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 381 w14OuterStages = (runPrimalTours 381 172 W14_EPS_172 15 (runPrimalTours 381 130 W14_EPS_PRE 40 (gsInitList180 381))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 381 w14OuterStages = (runPrimalTours 381 172 44000 15 (runPrimalTours 381 130 1024 40 (gsInitList180 381))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 381 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 381) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 381) (le_refl 381)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 381) (le_refl 381)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 114887018 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 381 W14_D_FIN W14_EPS_172
            (runCone 381 w14OuterCone (gsSchedUQ24_180 381 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 381 W14_D_FIN W14_EPS_172 (runCone 381 w14OuterCone c172_out) := hmono_n
      _ = 114887018 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((114887018 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((30689230 * 30689230 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
