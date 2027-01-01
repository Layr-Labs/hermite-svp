import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 467` Hermite Multiplier (`gamma = 642118 / 10000 = 64.211800`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `139659815` (`gamma_exact = 64.211790 <= 64.211800`).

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
def W14_GAMMA_NUM : Nat := 642118
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 25 W14_EPS_172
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
[0, 1177063808, 2349075840, 3516036096, 4677944576, 5834801280, 6986606208, 8133359360, 9275060736, 10411710336,
  11543308160, 12669854208, 13791348480, 14907790976, 16019181696, 17125520640, 18226807808, 19323043200, 20414226816, 21500358656,
  22581438720, 23657467008, 24728443520, 25794368256, 26855241216, 27911062400, 28961831808, 30007549440, 31048215296, 32083829376,
  33114391680, 34139902208, 35160360960, 36175767936, 37186123136, 38191426560, 39191678208, 40186878080, 41177026176, 42162122496,
  43142167040, 44117159808, 45087100800, 46051990016, 47011827456, 47966613120, 48916347008, 49861029120, 50800659456, 51735238016,
  52664764800, 53589239808, 54508663040, 55423034496, 56332354176, 57236622080, 58135838208, 59030002560, 59919115136, 60803175936,
  61682184960, 62556142208, 63425047680, 64288901376, 65147703296, 66001453440, 66850151808, 67693798400, 68532393216, 69365936256,
  70194427520, 71017867008, 71836254720, 72649590656, 73457874816, 74261107200, 75059287808, 75852416640, 76640493696, 77423518976,
  78201492480, 78974414208, 79742284160, 80505102336, 81262868736, 82015583360, 82763246208, 83505857280, 84243416576, 84975924096,
  85703379840, 86425783808, 87143136000, 87855436416, 88562685056, 89264881920, 89962027008, 90654120320, 91341161856, 92023151616,
  92700089600, 93371975808, 94038810240, 94700592896, 95357323776, 96009002880, 96655630208, 97297205760, 97933729536, 98565201536,
  99191621760, 99812990208, 100429306880, 101040571776, 101646784896, 102247946240, 102844055808, 103435113600, 104021119616, 104602073856,
  105177976320, 105748827008, 106314625920, 106875373056, 107431068416, 107981712000, 108527303808, 109067843840, 109603332096, 110133768576,
  110659153280, 111179486208, 111694767360, 112204996736, 112710174336, 113210300160, 113705374208, 114195396480, 114680366976, 115160285696,
  115635152640, 116104967808, 116569731200, 117029442816, 117484102656, 117933710720, 118378267008, 118817771520, 119252224256, 119681625216,
  120105974400, 120525271808, 120939517440, 121348711296, 121752853376, 122151943680, 122545982208, 122934968960, 123318903936, 123697787136,
  124071618560, 124440398208, 124804126080, 125162802176, 125516426496, 125864999040, 126208519808, 126546988800, 126880406016, 127208771456,
  127532085120, 127850347008, 128163557120, 128471715456, 128774822016, 129072876800, 129365879808, 129653831040, 129936730496, 130214578176,
  130487374080, 130755118208, 131017810560, 131275451136, 131528039936, 131775576960, 132018062208, 132255495680, 132487877376, 132715207296,
  132937485440, 133154711808, 133366886400, 133574009216, 133776080256, 133973099520, 134165067008, 134351982720, 134533846656, 134710658816,
  134882419200, 135049127808, 135210784640, 135367389696, 135518942976, 135665444480, 135806894208, 135943292160, 136074638336, 136200932736,
  136322175360, 136438366208, 136549505280, 136655592576, 136756628096, 136852611840, 136943543808, 137029424000, 137110252416, 137186029056,
  137256753920, 137322427008, 137383048320, 137438617856, 137489135616, 137534601600, 137575015808, 137610378240, 137640688896, 137665947776,
  137686154880, 137701310208, 137711413760, 137716465536, 137716465536, 137711413760, 137701310208, 137686154880, 137665947776, 137640688896,
  137610378240, 137575015808, 137534601600, 137489135616, 137438617856, 137383048320, 137322427008, 137256753920, 137186029056, 137110252416,
  137029424000, 136943543808, 136852611840, 136756628096, 136655592576, 136549505280, 136438366208, 136322175360, 136200932736, 136074638336,
  135943292160, 135806894208, 135665444480, 135518942976, 135367389696, 135210784640, 135049127808, 134882419200, 134710658816, 134533846656,
  134351982720, 134165067008, 133973099520, 133776080256, 133574009216, 133366886400, 133154711808, 132937485440, 132715207296, 132487877376,
  132255495680, 132018062208, 131775576960, 131528039936, 131275451136, 131017810560, 130755118208, 130487374080, 130214578176, 129936730496,
  129653831040, 129365879808, 129072876800, 128774822016, 128471715456, 128163557120, 127850347008, 127532085120, 127208771456, 126880406016,
  126546988800, 126208519808, 125864999040, 125516426496, 125162802176, 124804126080, 124440398208, 124071618560, 123697787136, 123318903936,
  122934968960, 122545982208, 122151943680, 121752853376, 121348711296, 120939517440, 120525271808, 120105974400, 119681625216, 119252224256,
  118817771520, 118378267008, 117933710720, 117484102656, 117029442816, 116569731200, 116104967808, 115635152640, 115160285696, 114680366976,
  114195396480, 113705374208, 113210300160, 112710174336, 112204996736, 111694767360, 111179486208, 110659153280, 110133768576, 109603332096,
  109067843840, 108527303808, 107981712000, 107431068416, 106875373056, 106314625920, 105748827008, 105177976320, 104602073856, 104021119616,
  103435113600, 102844055808, 102247946240, 101646784896, 101040571776, 100429306880, 99812990208, 99191621760, 98565201536, 97933729536,
  97297205760, 96655630208, 96009002880, 95357323776, 94700592896, 94038810240, 93371975808, 92700089600, 92023151616, 91341161856,
  90654120320, 89962027008, 89264881920, 88562685056, 87855436416, 87143136000, 86425783808, 85703379840, 84975924096, 84243416576,
  83505857280, 82763246208, 82015583360, 81262868736, 80505102336, 79742284160, 78974414208, 78201492480, 77423518976, 76640493696,
  75852416640, 75059287808, 74261107200, 73457874816, 72649590656, 71836254720, 71017867008, 70194427520, 69365936256, 68532393216,
  67693798400, 66850151808, 66001453440, 65147703296, 64288901376, 63425047680, 62556142208, 61682184960, 60803175936, 59919115136,
  59030002560, 58135838208, 57236622080, 56332354176, 55423034496, 54508663040, 53589239808, 52664764800, 51735238016, 50800659456,
  49861029120, 48916347008, 47966613120, 47011827456, 46051990016, 45087100800, 44117159808, 43142167040, 42162122496, 41177026176,
  40186878080, 39191678208, 38191426560, 37186123136, 36175767936, 35160360960, 34139902208, 33114391680, 32083829376, 31048215296,
  30007549440, 28961831808, 27911062400, 26855241216, 25794368256, 24728443520, 23657467008, 22581438720, 21500358656, 20414226816,
  19323043200, 18226807808, 17125520640, 16019181696, 14907790976, 13791348480, 12669854208, 11543308160, 10411710336, 9275060736,
  8133359360, 6986606208, 5834801280, 4677944576, 3516036096, 2349075840, 1177063808, 0]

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
[0, 168858283, 336996721, 504415332, 671114137, 837093158, 1002352418, 1166891941, 1330711754, 1493811883,
  1656192357, 1817853206, 1978794459, 2139016149, 2298518308, 2457300969, 2615364167, 2772707938, 2929332317, 3085237341,
  3240423048, 3394889476, 3548636663, 3701664649, 3853973472, 4005563173, 4156433791, 4306585366, 4456017939, 4604731548,
  4752726234, 4900002036, 5046558993, 5192397143, 5337516524, 5481917173, 5625599127, 5768562420, 5910807087, 6052333161,
  6193140673, 6333229653, 6472600129, 6611252128, 6749185675, 6886400792, 7022897499, 7158675814, 7293735751, 7428077323,
  7561700540, 7694605407, 7826791927, 7958260098, 8089009916, 8219041372, 8348354453, 8476949140, 8604825411, 8731983239,
  8858422590, 8984143426, 9109145701, 9233429365, 9356994360, 9479840621, 9601968076, 9723376644, 9844066238, 9964036760,
  10083288105, 10201820156, 10319632787, 10436725861, 10553099229, 10668752729, 10783686187, 10897899414, 11011392207, 11124164345,
  11236215589, 11347545719, 11458154534, 11568041849, 11677207495, 11785651320, 11893373187, 12000372980, 12106650594, 12212205938,
  12317038936, 12421149526, 12524537659, 12627203300, 12729146427, 12830367030, 12930865110, 13030640682, 13129693771, 13228024412,
  13325632652, 13422518548, 13518682167, 13614123584, 13708842884, 13802840161, 13896115518, 13988669064, 14080500916, 14171611199,
  14262000045, 14351667592, 14440613985, 14528839375, 14616343917, 14703127772, 14789191106, 14874534089, 14959156896, 15043059704,
  15126242695, 15208706058, 15290449996, 15371474711, 15451780409, 15531367295, 15610235575, 15688385455, 15765817141, 15842530839,
  15918526758, 15993805106, 16068366089, 16142209910, 16215336770, 16287746867, 16359440396, 16430417547, 16500678509, 16570223464,
  16639052590, 16707166061, 16774564045, 16841246704, 16907214194, 16972466665, 17037004263, 17100827128, 17163935390, 17226329172,
  17288008587, 17348973739, 17409224724, 17468761626, 17527584520, 17585693469, 17643088524, 17699769725, 17755737100, 17810990663,
  17865530415, 17919356344, 17972468425, 18024866614, 18076550854, 18127521070, 18177777171, 18227319049, 18276146575, 18324259605,
  18371657972, 18418341490, 18464309952, 18509563129, 18554100770, 18597922599, 18641028316, 18683417595, 18725090084, 18766045403,
  18806283145, 18845802871, 18884604114, 18922686373, 18960049114, 18996691768, 19032613729, 19067814353, 19102292954, 19136048806,
  19169081137, 19201389131, 19232971922, 19263828593, 19293958173, 19323359634, 19352031886, 19379973776, 19407184082, 19433661507,
  19459404677, 19484412132, 19508682322, 19532213595, 19555004190, 19577052226, 19598355686, 19618912400, 19638720024, 19657776004,
  19676082462, 19693641566, 19710455364, 19726525743, 19741854635, 19756443936, 19770296225, 19783412720, 19795795248, 19807445598,
  19818365522, 19828556735, 19838020914, 19846759700, 19854774695, 19862067419, 19868639399, 19874492126, 19879627052, 19884045592,
  19887749123, 19890738936, 19893016332, 19894582573, 19895438883, 19895586448, 19895026365, 19893759742, 19891787649, 19889111115,
  19885731130, 19881648645, 19876864570, 19871379776, 19865195039, 19858311149, 19850728855, 19842448864, 19833471842, 19823798413,
  19813429834, 19802367877, 19790612908, 19778165362, 19765025516, 19751193601, 19736669923, 19721454623, 19705547796, 19688950223,
  19671661899, 19653682772, 19635012742, 19615651661, 19595599331, 19574855504, 19553420014, 19531292510, 19508472588, 19484959792,
  19460753751, 19435853898, 19410259611, 19383970356, 19356985394, 19329304372, 19300926579, 19271851091, 19242076922, 19211603023,
  19180428280, 19148551673, 19115971951, 19082687795, 19048697814, 19014000544, 18978594621, 18942478427, 18905650268, 18868108367,
  18829851129, 18790876748, 18751182927, 18710767700, 18669628912, 18627764139, 18585171174, 18541847365, 18497790354, 18452997226,
  18407465254, 18361191510, 18314172927, 18266406340, 18217888423, 18168615678, 18118584488, 18067791084, 18016231536, 17963901763,
  17910797465, 17856914346, 17802247716, 17746792677, 17690544110, 17633496661, 17575644724, 17516982428, 17457503614, 17397201821,
  17336070257, 17274101864, 17211289085, 17147623947, 17083098022, 17017702381, 16951427543, 16884263420, 16816199243, 16747223515,
  16677323818, 16606486746, 16534697748, 16461940927, 16388198798, 16313451918, 16237678444, 16160853466, 16082947286, 16004565458,
  15925715904, 15846385245, 15766554496, 15686231600, 15605413675, 15524191417, 15442390525, 15360091285, 15277290686, 15193985674,
  15110173155, 15025849990, 14941012998, 14855658952, 14769778678, 14683374762, 14596443837, 14508982485, 14420987240, 14332454581,
  14243374747, 14153750310, 14063577588, 13972852856, 13881572306, 13789725616, 13697315345, 13604337529, 13510788112, 13416662986,
  13321957976, 13226668839, 13130791258, 13034313919, 12937239295, 12839562849, 12741279961, 12642385931, 12542875978, 12442833008,
  12342325399, 12241171812, 12139381860, 12036935264, 11933826524, 11830065427, 11725630885, 11620517104, 11514813202, 11408417985,
  11301325273, 11193528790, 11085022099, 10975798644, 10865851747, 10755191706, 10643794359, 10531652584, 10418759065, 10305124356,
  10190722778, 10075546541, 9959606352, 9842875274, 9725402500, 9607141171, 9488063032, 9368159077, 9247420028, 9125836389,
  9003419270, 8880137759, 8755981576, 8630940179, 8505002689, 8378180417, 8250439348, 8121767627, 7992153065, 7861617404,
  7730131494, 7597629952, 7464153326, 7329675144, 7194158290, 7057628625, 6920025988, 6781385803, 6641633674, 6500790803,
  6358828398, 6215725636, 6071466608, 5926027040, 5779381455, 5631510955, 5482391906, 5331999809, 5180310938, 5027292984,
  4872941909, 4717202383, 4560042578, 4401428934, 4241325718, 4079694735, 3916496206, 3751686575, 3585220417, 3417048393,
  3247129057, 3075390545, 2901771058, 2726203569, 2548614555, 2368923327, 2187041459, 2002870391, 1816304561, 1627212875,
  1435454369, 1240866939, 1043261001, 842414033, 638054375, 429850248, 217381187, 0]

private def eVec130 : List Nat :=
[0, 10273557, 20504911, 30693739, 40839719, 50942533, 61001867, 71017410, 80988855, 90915898,
  100798238, 110635578, 120427626, 130174090, 139874684, 149529126, 159137134, 168698434, 178212751, 187679817,
  197099365, 206471132, 215794859, 225070291, 234297173, 243475257, 252604297, 261684051, 270714278, 279694742,
  288625212, 297505456, 306335250, 315114370, 323842596, 332519711, 341145503, 349719762, 358242279, 366712852,
  375131281, 383497366, 391810915, 400071736, 408279642, 416434446, 424535967, 432584027, 440578449, 448519061,
  456405694, 464238180, 472016356, 479740061, 487409137, 495023430, 502582788, 510087062, 517536105, 524929775,
  532267932, 539550437, 546777157, 553947960, 561062716, 568121300, 575123588, 582069459, 588958797, 595791485,
  602567411, 609286466, 615948542, 622553536, 629101344, 635591869, 642025014, 648400684, 654718789, 660979240,
  667181951, 673326839, 679413829, 685442848, 691413829, 697326707, 703181426, 708977929, 714716167, 720396094,
  726017669, 731580852, 737085612, 742531918, 747919744, 753249068, 758519873, 763732144, 768885870, 773981044,
  779017663, 783995726, 788915238, 793776205, 798578637, 803322547, 808007954, 812634876, 817203337, 821713364,
  826164984, 830558232, 834893142, 839169752, 843388104, 847548240, 851650209, 855694059, 859679843, 863607615,
  867477432, 871289354, 875043445, 878739767, 882378390, 885959382, 889482815, 892948764, 896357305, 899708517,
  903002481, 906239280, 909418999, 912541726, 915607549, 918616561, 921568854, 924464524, 927303667, 930086384,
  932812773, 935482939, 938096985, 940655017, 943157144, 945603474, 947994119, 950329190, 952608803, 954833073,
  957002117, 959116054, 961175004, 963179089, 965128431, 967023154, 968863385, 970649250, 972380877, 974058397,
  975681938, 977251634, 978767617, 980230021, 981638982, 982994636, 984297120, 985546572, 986743133, 987886943,
  988978143, 990016875, 991003282, 991937510, 992819703, 993650006, 994428567, 995155533, 995831053, 996455276,
  997028351, 997550429, 998021662, 998442201, 998812199, 999131810, 999401187, 999620485, 999789860, 999909466,
  999979460, 1000000000, 999971242, 999893344, 999766465, 999590764, 999366399, 999093530, 998772319, 998402924,
  997985508, 997520230, 997007255, 996446742, 995838854, 995183755, 994481607, 993732573, 992936817, 992094503,
  991205988, 990271629, 989291778, 988266784, 987196995, 986082756, 984924409, 983722292, 982476743, 981188095,
  979856681, 978482828, 977066864, 975609113, 974109896, 972569531, 970988336, 969366625, 967704708, 966002896,
  964261495, 962480810, 960661144, 958802795, 956906061, 954971238, 952998619, 950988495, 948941153, 946856881,
  944735962, 942578678, 940385309, 938156132, 935891424, 933591457, 931256502, 928886829, 926482705, 924044394,
  921572160, 919066264, 916526964, 913954518, 911349181, 908711205, 906040841, 903338339, 900603946, 897837908,
  895040467, 892211865, 889352342, 886462136, 883541483, 880590617, 877609770, 874599173, 871559055, 868489644,
  865391163, 862263837, 859107889, 855923537, 852711000, 849470496, 846202240, 842906444, 839583321, 836233081,
  832855932, 829452082, 826021736, 822565097, 819082369, 815573751, 812039443, 808479643, 804894546, 801284347,
  797649240, 793989415, 790305063, 786596373, 782863531, 779106725, 775326137, 771521951, 767694348, 763843510,
  759969613, 756072836, 752153355, 748211344, 744246976, 740260425, 736251859, 732221449, 728169363, 724095767,
  720000827, 715884706, 711747569, 707589576, 703410889, 699211665, 694992064, 690752242, 686492354, 682212555,
  677912998, 673593834, 669255216, 664897292, 660520211, 656124121, 651709167, 647275494, 642823247, 638352569,
  633863601, 629356484, 624831357, 620288360, 615727629, 611149302, 606553512, 601940396, 597310086, 592679776,
  588049466, 583419156, 578788846, 574158536, 569528226, 564897916, 560267606, 555637296, 551006986, 546376676,
  541746366, 537116056, 532485746, 527855436, 523225126, 518594816, 513964506, 509334196, 504703886, 500073576,
  495443266, 490812956, 486182646, 481552336, 476922026, 472291716, 467661406, 463031096, 458400786, 453770476,
  449140166, 444509856, 439879545, 435249234, 430618923, 425988612, 421358301, 416727990, 412097679, 407467368,
  402837057, 398206746, 393576435, 388946124, 384315813, 379685502, 375055191, 370424880, 365794569, 361164258,
  356533947, 351903636, 347273325, 342643014, 338012703, 333382392, 328752081, 324121770, 319491459, 314861148,
  310230837, 305600526, 300970215, 296339904, 291709593, 287079282, 282448971, 277818660, 273188349, 268558038,
  263927727, 259297416, 254667105, 250036794, 245406483, 240776172, 236145861, 231515550, 226885239, 222254928,
  217624617, 212994306, 208363995, 203733684, 199103373, 194473062, 189842751, 185212440, 180582129, 175951818,
  171321507, 166691196, 162060885, 157430574, 152800263, 148169952, 143539641, 138909330, 134279019, 129648708,
  125018397, 120388086, 115757775, 111127464, 106497153, 101866842, 97236531, 92606220, 87975909, 83345598,
  78715287, 74084976, 69454665, 64824354, 60194043, 55563732, 50933421, 46303110, 41672799, 37042488,
  32412177, 27781866, 23151555, 18521244, 13890933, 9260622, 4630311, 0]

private def u130 : List Nat :=
[0, 168858284, 336996722, 504415333, 671114138, 837093159, 1002352419, 1166891942, 1330711756, 1493811885,
  1656192359, 1817853208, 1978794461, 2139016151, 2298518310, 2457300972, 2615364170, 2772707941, 2929332320, 3085237344,
  3240423051, 3394889479, 3548636667, 3701664653, 3853973476, 4005563177, 4156433795, 4306585370, 4456017943, 4604731552,
  4752726239, 4900002041, 5046558998, 5192397148, 5337516529, 5481917178, 5625599132, 5768562425, 5910807093, 6052333167,
  6193140679, 6333229659, 6472600135, 6611252134, 6749185681, 6886400798, 7022897505, 7158675821, 7293735758, 7428077330,
  7561700547, 7694605414, 7826791934, 7958260105, 8089009923, 8219041379, 8348354461, 8476949148, 8604825419, 8731983247,
  8858422598, 8984143434, 9109145709, 9233429373, 9356994368, 9479840629, 9601968085, 9723376653, 9844066247, 9964036769,
  10083288114, 10201820165, 10319632796, 10436725870, 10553099238, 10668752738, 10783686196, 10897899424, 11011392217, 11124164355,
  11236215599, 11347545729, 11458154544, 11568041859, 11677207505, 11785651330, 11893373197, 12000372990, 12106650605, 12212205949,
  12317038947, 12421149537, 12524537670, 12627203311, 12729146438, 12830367041, 12930865121, 13030640693, 13129693782, 13228024423,
  13325632663, 13422518559, 13518682179, 13614123596, 13708842896, 13802840173, 13896115530, 13988669076, 14080500928, 14171611211,
  14262000057, 14351667604, 14440613997, 14528839387, 14616343929, 14703127784, 14789191118, 14874534101, 14959156909, 15043059717,
  15126242708, 15208706071, 15290450009, 15371474724, 15451780422, 15531367308, 15610235588, 15688385468, 15765817154, 15842530852,
  15918526771, 15993805119, 16068366102, 16142209923, 16215336783, 16287746880, 16359440409, 16430417560, 16500678522, 16570223478,
  16639052604, 16707166075, 16774564059, 16841246718, 16907214208, 16972466679, 17037004277, 17100827142, 17163935404, 17226329186,
  17288008601, 17348973753, 17409224738, 17468761640, 17527584534, 17585693483, 17643088538, 17699769739, 17755737114, 17810990677,
  17865530429, 17919356358, 17972468439, 18024866628, 18076550868, 18127521084, 18177777185, 18227319063, 18276146589, 18324259619,
  18371657986, 18418341504, 18464309966, 18509563143, 18554100784, 18597922613, 18641028330, 18683417609, 18725090098, 18766045417,
  18806283159, 18845802885, 18884604128, 18922686387, 18960049128, 18996691782, 19032613743, 19067814367, 19102292968, 19136048820,
  19169081151, 19201389145, 19232971936, 19263828607, 19293958187, 19323359648, 19352031900, 19379973790, 19407184096, 19433661521,
  19459404691, 19484412146, 19508682336, 19532213609, 19555004204, 19577052240, 19598355700, 19618912414, 19638720038, 19657776018,
  19676082476, 19693641580, 19710455378, 19726525757, 19741854649, 19756443950, 19770296239, 19783412734, 19795795262, 19807445612,
  19818365536, 19828556749, 19838020928, 19846759714, 19854774709, 19862067433, 19868639413, 19874492140, 19879627066, 19884045606,
  19887749137, 19890738950, 19893016346, 19894582587, 19895438897, 19895586462, 19895026379, 19893759756, 19891787663, 19889111129,
  19885731144, 19881648659, 19876864584, 19871379790, 19865195053, 19858311163, 19850728869, 19842448878, 19833471855, 19823798426,
  19813429847, 19802367890, 19790612921, 19778165375, 19765025529, 19751193614, 19736669936, 19721454636, 19705547809, 19688950236,
  19671661912, 19653682785, 19635012755, 19615651674, 19595599344, 19574855517, 19553420027, 19531292523, 19508472601, 19484959805,
  19460753764, 19435853911, 19410259624, 19383970368, 19356985406, 19329304384, 19300926591, 19271851103, 19242076934, 19211603035,
  19180428292, 19148551685, 19115971963, 19082687807, 19048697826, 19014000556, 18978594633, 18942478439, 18905650280, 18868108379,
  18829851141, 18790876760, 18751182939, 18710767712, 18669628923, 18627764150, 18585171185, 18541847376, 18497790365, 18452997237,
  18407465265, 18361191521, 18314172938, 18266406351, 18217888434, 18168615689, 18118584499, 18067791095, 18016231547, 17963901774,
  17910797476, 17856914357, 17802247726, 17746792687, 17690544120, 17633496671, 17575644734, 17516982438, 17457503624, 17397201831,
  17336070267, 17274101874, 17211289095, 17147623957, 17083098032, 17017702391, 16951427553, 16884263430, 16816199252, 16747223524,
  16677323827, 16606486755, 16534697757, 16461940936, 16388198807, 16313451927, 16237678453, 16160853475, 16082947295, 16004565467,
  15925715913, 15846385254, 15766554505, 15686231609, 15605413683, 15524191425, 15442390533, 15360091293, 15277290694, 15193985682,
  15110173163, 15025849998, 14941013006, 14855658960, 14769778686, 14683374770, 14596443845, 14508982493, 14420987248, 14332454589,
  14243374754, 14153750317, 14063577595, 13972852863, 13881572313, 13789725623, 13697315352, 13604337536, 13510788119, 13416662993,
  13321957983, 13226668846, 13130791265, 13034313926, 12937239302, 12839562855, 12741279967, 12642385937, 12542875984, 12442833014,
  12342325405, 12241171818, 12139381866, 12036935270, 11933826530, 11830065433, 11725630891, 11620517110, 11514813208, 11408417991,
  11301325278, 11193528795, 11085022104, 10975798649, 10865851752, 10755191711, 10643794364, 10531652589, 10418759070, 10305124361,
  10190722783, 10075546546, 9959606357, 9842875279, 9725402505, 9607141176, 9488063036, 9368159081, 9247420032, 9125836393,
  9003419274, 8880137763, 8755981580, 8630940183, 8505002693, 8378180421, 8250439352, 8121767631, 7992153069, 7861617408,
  7730131498, 7597629955, 7464153329, 7329675147, 7194158293, 7057628628, 6920025991, 6781385806, 6641633677, 6500790806,
  6358828401, 6215725639, 6071466611, 5926027043, 5779381458, 5631510958, 5482391909, 5331999811, 5180310940, 5027292986,
  4872941911, 4717202385, 4560042580, 4401428936, 4241325720, 4079694737, 3916496208, 3751686577, 3585220419, 3417048395,
  3247129059, 3075390547, 2901771059, 2726203570, 2548614556, 2368923328, 2187041460, 2002870392, 1816304562, 1627212876,
  1435454370, 1240866940, 1043261002, 842414034, 638054376, 429850249, 217381188, 0]

private def c172_m0 : List Nat :=
[0, 139662582, 278732599, 417210163, 555095384, 692388374, 829089248, 965198121, 1100715111, 1235640336,
  1369973916, 1503715972, 1636866626, 1769426001, 1901394220, 2032771407, 2163557687, 2293753184, 2423358023, 2552372330,
  2680796229, 2808629845, 2935873302, 3062526724, 3188590235, 3314063957, 3438948012, 3563242520, 3686947602, 3810063376,
  3932589958, 4054527465, 4175876010, 4296635705, 4416806660, 4536388984, 4655382782, 4773788160, 4891605228, 5008834092,
  5125474856, 5241527619, 5356992477, 5471869524, 5586158847, 5699860532, 5812974662, 5925501316, 6037440569, 6148792490,
  6259557144, 6369734591, 6479324884, 6588328073, 6696744201, 6804573306, 6911815420, 7018470569, 7124538773, 7230020044,
  7334914390, 7439221811, 7542942301, 7646075849, 7748622434, 7850582029, 7951954599, 8052740099, 8152938477, 8252549673,
  8351573617, 8450010231, 8547859425, 8645121102, 8741795155, 8837881465, 8933379904, 9028290333, 9122612603, 9216346552,
  9309492007, 9402048783, 9494016682, 9585395493, 9676184992, 9766384942, 9855995091, 9945015174, 10033444910, 10121284003,
  10208532140, 10295188994, 10381254220, 10466727455, 10551608318, 10635896410, 10719591313, 10802692588, 10885199776, 10967112398,
  11048429950, 11129151907, 11209277719, 11288806811, 11367738582, 11446072403, 11523807616, 11600943534, 11677479439, 11753414580,
  11828748172, 11903479392, 11977607379, 12051131232, 12124050006, 12196362710, 12268068304, 12339165695, 12409653732, 12479531204,
  12548796831, 12617449259, 12685487052, 12752908680, 12819712506, 12885896766, 12951462828, 13016412041, 13080745736, 13144465227,
  13207572169, 13270068364, 13331955056, 13393233470, 13453904790, 13513970206, 13573430891, 13632288000, 13690542669, 13748195993,
  13805249074, 13861702995, 13917558823, 13972817606, 14027480348, 14081548009, 14135021584, 14187902104, 14240190473, 14291887552,
  14342994291, 14393511597, 14443440384, 14492781687, 14541536329, 14589705084, 14637288739, 14684288117, 14730703966, 14776537016,
  14821787979, 14866457547, 14910546393, 14954055203, 14996984643, 15039335330, 15081107862, 15122302849, 15162920881, 15202962591,
  15242428531, 15281319139, 15319634896, 15357376265, 15394544232, 15431138765, 15467160298, 15502609246, 15537486003, 15571790943,
  15605524419, 15638686765, 15671278292, 15703299258, 15734749933, 15765630567, 15795941388, 15825682602, 15854854394, 15883456891,
  15911490235, 15938954544, 15965849915, 15992176422, 16017934078, 16043122912, 16067742928, 16091794108, 16115276409, 16138189765,
  16160534085, 16182309253, 16203515089, 16224151428, 16244218079, 16263714825, 16282641424, 16300997608, 16318783590, 16335999982,
  16352646337, 16368722266, 16384227265, 16399160801, 16413522400, 16427311470, 16440527386, 16453170047, 16465238764, 16476732815,
  16487651446, 16497993870, 16507759266, 16516946780, 16525555622, 16533584867, 16541033552, 16547900679, 16554185316, 16559886387,
  16565002778, 16569533442, 16573477183, 16576833097, 16579600013, 16581776603, 16583361493, 16584353265, 16584750451, 16584551659,
  16583755324, 16582359830, 16580363509, 16577764640, 16574561578, 16570752488, 16566335479, 16561308598, 16555670030, 16549417802,
  16542549572, 16535063246, 16526956590, 16518227166, 16508872700, 16498890582, 16488278422, 16477033413, 16465152886, 16452634021,
  16439473892, 16425669498, 16411217714, 16396115284, 16380358863, 16363944986, 16346870065, 16329130397, 16310722110, 16291641332,
  16271883891, 16251445454, 16230321518, 16208507398, 16185998213, 16162788879, 16138874088, 16114248298, 16088905712, 16062840325,
  16036045748, 16008515268, 15980241822, 15951217958, 15921435798, 15890886994, 15859562671, 15827453390, 15794549001, 15760838591,
  15726310363, 15690951481, 15654747882, 15617683991, 15579742375, 15540903216, 15501142674, 15460997767, 15420466791, 15379548014,
  15338239696, 15296601676, 15254661200, 15212323846, 15169587812, 15126447010, 15082903864, 15038956515, 14994603082, 14949841666,
  14904665958, 14859078410, 14813077062, 14766659931, 14719825016, 14672565772, 14624875569, 14576761449, 14528230539, 14479262228,
  14429849657, 14380009373, 14329734485, 14279027531, 14227910202, 14176346722, 14124329947, 14071862369, 14018951415, 13965584880,
  13911760334, 13857475309, 13802727327, 13747513868, 13691837486, 13635695633, 13579080555, 13521989596, 13464425344, 13406385110,
  13347876815, 13288887076, 13229396907, 13169414246, 13108936210, 13048053491, 12986591786, 12924631379, 12862169254, 12799202356,
  12735727586, 12671741803, 12607241822, 12542224414, 12476680400, 12410612365, 12344016937, 12276890695, 12209230168, 12141031834,
  12072285926, 12002995013, 11933155410, 11862763388, 11791815135, 11720300324, 11648221511, 11575574728, 11502355914, 11428560957,
  11354185678, 11279225828, 11203677087, 11127528135, 11050781442, 10973432464, 10895476577, 10816909076, 10737725174, 10658007772,
  10577825243, 10496996242, 10415530377, 10333407362, 10250621691, 10167183145, 10083070630, 9998278346, 9912895403, 9826820602,
  9740047755, 9652570579, 9564382629, 9475477342, 9385848032, 9295504990, 9204424045, 9112598066, 9020019729, 8926699580,
  8832611930, 8737748979, 8642121425, 8545702321, 8448540850, 8350590141, 8251821929, 8152227196, 8051796653, 7950520792,
  7848410710, 7745435483, 7641584816, 7536848154, 7431214602, 7324695457, 7217256689, 7108886426, 6999572463, 6889336524,
  6778149440, 6665945810, 6552766162, 6438584003, 6323362196, 6207126578, 6089816964, 5971468754, 5852007527, 5731454455,
  5609780719, 5486965464, 5362992749, 5237838266, 5111476502, 4983888521, 4855050648, 4724938340, 4593527827, 4460786748,
  4326711014, 4191245237, 4054357528, 3916014261, 3776179632, 3634815367, 3491881602, 3347334689, 3201129100, 3053215384,
  2903551968, 2752066848, 2598698067, 2443378419, 2286034177, 2126584415, 1964940432, 1801003341, 1634667191, 1465800411,
  1294261438, 1119887402, 942487695, 761838363, 577665598, 389634039, 197316058, 0]

private def c172_out : List Nat :=
[0, 139659816, 278727083, 417201912, 555084413, 692374699, 829072884, 965179084, 1100693417, 1235616001,
  1369946955, 1503686401, 1636834461, 1769391258, 1901356915, 2032731556, 2163515305, 2293708288, 2423310629, 2552322454,
  2680743887, 2808575053, 2935816077, 3062467082, 3188528192, 3313999529, 3438881215, 3563173371, 3686876117, 3809989571,
  3932513851, 4054449071, 4175795346, 4296552788, 4416721506, 4536301609, 4655293203, 4773696394, 4891511291, 5008738001,
  5125376627, 5241427269, 5356890023, 5471764982, 5586052235, 5699751866, 5812863959, 5925388593, 6037325842, 6148675776,
  6259438460, 6369613953, 6479202309, 6588203578, 6696617803, 6804445022, 6911685266, 7018338562, 7124404929, 7229884381,
  7334776925, 7439082560, 7542801281, 7645933076, 7748477926, 7850435803, 7951806671, 8052590486, 8152787196, 8252396741,
  8351419051, 8449854047, 8547701641, 8644961734, 8741634220, 8837718980, 8933215885, 9028124797, 9122445567, 9216178033,
  9309322022, 9401877348, 9493843814, 9585221208, 9676009307, 9766207874, 9855816657, 9944835390, 10033263793, 10121101569,
  10208348407, 10295003978, 10381067938, 10466539923, 10551419553, 10635706429, 10719400132, 10802500224, 10885006246, 10966917717,
  11048234136, 11128954976, 11209079688, 11288607696, 11367538399, 11445871168, 11523605346, 11600740245, 11677275148, 11753209303,
  11828541925, 11903272192, 11977399242, 12050922174, 12123840043, 12196151859, 12267856581, 12338953116, 12409440314, 12479316962,
  12548581782, 12617233419, 12685270436, 12752691304, 12819494387, 12885677920, 12951243270, 13016191787, 13080524802, 13144243629,
  13207349922, 13269845484, 13331731558, 13393009370, 13453680103, 13513744947, 13573205074, 13632061640, 13690315782, 13747968593,
  13805021175, 13861474612, 13917329970, 13972588298, 14027250599, 14081317833, 14134790995, 14187671116, 14239959101, 14291655810,
  14342762193, 14393279156, 14443207614, 14492548602, 14541302942, 14589471409, 14637054788, 14684053904, 14730469504, 14776302319,
  14821553059, 14866222417, 14910311067, 14953819693, 14996748962, 15039099490, 15080871876, 15122066729, 15162684640, 15202726241,
  15242192085, 15281082609, 15319398295, 15357139604, 15394307524, 15430902021, 15466923530, 15502372466, 15537249223, 15571554174,
  15605287673, 15638450053, 15671041626, 15703062649, 15734513393, 15765394107, 15795705019, 15825446335, 15854618240, 15883220862,
  15911254341, 15938718796, 15965614324, 15991940999, 16017698834, 16042887857, 16067508073, 16091559463, 16115041985, 16137955572,
  16160300133, 16182075553, 16203281651, 16223918261, 16243985194, 16263482232, 16282409133, 16300765629, 16318551933, 16335768657,
  16352415353, 16368491633, 16383996993, 16398930899, 16413292878, 16427082337, 16440298652, 16452941721, 16465010855, 16476505332,
  16487424398, 16497767267, 16507533117, 16516721094, 16525330408, 16533360134, 16540809309, 16547676934, 16553962078, 16559663665,
  16564780580, 16569311778, 16573256061, 16576612526, 16579380001, 16581557158, 16583142624, 16584134980, 16584532759, 16584334568,
  16583538841, 16582143964, 16580148268, 16577550032, 16574347611, 16570539170, 16566122817, 16561096600, 16555458705, 16549207158,
  16542339616, 16534853986, 16526748033, 16518019319, 16508665571, 16498684178, 16488072752, 16476828484, 16464948705, 16452430595,
  16439271228, 16425467604, 16411016597, 16395914952, 16380159322, 16363746243, 16346672128, 16328933272, 16310525804, 16291445852,
  16271689244, 16251251647, 16230128558, 16208315291, 16185806966, 16162598499, 16138684582, 16114059672, 16088717973, 16062653479,
  16035859801, 16008330227, 15980057693, 15951034748, 15921253514, 15890705642, 15859382257, 15827273919, 15794370480, 15760661026,
  15726133761, 15690775848, 15654573223, 15617510312, 15579569683, 15540731517, 15500971973, 15460828065, 15420298087, 15379380308,
  15338072988, 15296435966, 15254496488, 15212160133, 15169425098, 15126285294, 15082743146, 15038796795, 14994444361, 14949683943,
  14904509234, 14858922685, 14812922335, 14766506203, 14719672287, 14672414041, 14624724836, 14576611714, 14528081802, 14479114489,
  14429702916, 14379863630, 14329589740, 14278883785, 14227767454, 14176204972, 14124189195, 14071722615, 14018812659, 13965447122,
  13911623574, 13857339547, 13802592563, 13747380102, 13691704719, 13635563864, 13578949784, 13521859823, 13464296569, 13406257333,
  13347750036, 13288761296, 13229272125, 13169290462, 13108813424, 13047931704, 12986470998, 12924511589, 12862050462, 12799084562,
  12735610790, 12671626005, 12607127022, 12542110612, 12476567596, 12410500559, 12343906129, 12276780885, 12209121357, 12140924021,
  12072179111, 12002889197, 11933050593, 11862659570, 11791712315, 11720198503, 11648120689, 11575474904, 11502257088, 11428463129,
  11354088848, 11279129996, 11203582253, 11127434300, 11050688605, 10973340625, 10895385736, 10816819233, 10737636329, 10657919925,
  10577738394, 10496910392, 10415445525, 10333323508, 10250538835, 10167101288, 10082989771, 9998198485, 9912816540, 9826742737,
  9739970888, 9652494710, 9564307758, 9475403469, 9385775158, 9295433114, 9204353167, 9112528186, 9019950847, 8926631696,
  8832545044, 8737683091, 8642056536, 8545638431, 8448477958, 8350528248, 8251761034, 8152167299, 8051737755, 7950462892,
  7848353808, 7745379579, 7641529910, 7536794246, 7431161693, 7324643547, 7217205778, 7108836514, 6999523549, 6889288608,
  6778102522, 6665899890, 6552721240, 6438540079, 6323319270, 6207084650, 6089776035, 5971428824, 5851968595, 5731416522,
  5609743784, 5486929528, 5362957811, 5237804326, 5111443560, 4983856577, 4855019702, 4724908393, 4593498878, 4460758797,
  4326684061, 4191219283, 4054332572, 3915990304, 3776156673, 3634793407, 3491860640, 3347314725, 3201110134, 3053197416,
  2903534998, 2752050876, 2598683094, 2443364444, 2286021200, 2126572436, 1964929451, 1800993358, 1634658207, 1465792425,
  1294254450, 1119881413, 942482704, 761834371, 577662604, 389632043, 197315060, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 467 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 337 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87222963 87899110 1000000 tailC_130_1024 337 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 207260942300 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    207260942300 * 676147 ^ 60 ≤ 14 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 14 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 467, (runPrimalTours 467 130 1024 60 (gsInitList180 467)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 467) (b := 130) (epsP := 1024) (s_sub_b := 337) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87222963) (bp := 87899110) (p := 676147) (q := 1000000)
    (D := 1000000000) (A := 207260942300) (B := 14) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 467 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 295) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 467 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 295) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 467 172 44000 25 u130 = c172_out := by
  have ha0 : runPrimalTours 467 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 467 172 44000 25 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 467 172 44000 t u130) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 467 172 44000 14 11 u130).trans
        ((congrArg (runPrimalTours 467 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 467 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 467 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 139659815 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 467 W14_D_FIN W14_EPS_172 (runCone 467 w14OuterCone c172_out) = 139659815 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 139659815 D24 (642118 * 642118) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 467 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 467 467 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 467 467 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 467, (gsSchedUQ24_180 467 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 467 w14OuterStages = (runPrimalTours 467 172 W14_EPS_172 25 (runPrimalTours 467 130 W14_EPS_PRE 60 (gsInitList180 467))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 467 w14OuterStages = (runPrimalTours 467 172 44000 25 (runPrimalTours 467 130 1024 60 (gsInitList180 467))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 467 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 467) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 467) (le_refl 467)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 467) (le_refl 467)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 139659815 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 467 W14_D_FIN W14_EPS_172
            (runCone 467 w14OuterCone (gsSchedUQ24_180 467 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 467 W14_D_FIN W14_EPS_172 (runCone 467 w14OuterCone c172_out) := hmono_n
      _ = 139659815 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((139659815 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((642118 * 642118 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
