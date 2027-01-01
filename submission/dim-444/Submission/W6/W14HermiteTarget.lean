import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 444` Hermite Multiplier (`gamma = 525883 / 10000 = 52.588300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x22` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `132958557` (`gamma_exact = 52.587254 <= 52.588300`).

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
def W14_GAMMA_NUM : Nat := 525883
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 22 W14_EPS_172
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
[0, 1118968384, 2232884992, 3341749824, 4445562880, 5544324160, 6638033664, 7726691392, 8810297344, 9888851520,
  10962353920, 12030804544, 13094203392, 14152550464, 15205845760, 16254089280, 17297281024, 18335420992, 19368509184, 20396545600,
  21419530240, 22437463104, 23450344192, 24458173504, 25460951040, 26458676800, 27451350784, 28438972992, 29421543424, 30399062080,
  31371528960, 32338944064, 33301307392, 34258618944, 35210878720, 36158086720, 37100242944, 38037347392, 38969400064, 39896400960,
  40818350080, 41735247424, 42647092992, 43553886784, 44455628800, 45352319040, 46243957504, 47130544192, 48012079104, 48888562240,
  49759993600, 50626373184, 51487700992, 52343977024, 53195201280, 54041373760, 54882494464, 55718563392, 56549580544, 57375545920,
  58196459520, 59012321344, 59823131392, 60628889664, 61429596160, 62225250880, 63015853824, 63801404992, 64581904384, 65357352000,
  66127747840, 66893091904, 67653384192, 68408624704, 69158813440, 69903950400, 70644035584, 71379068992, 72109050624, 72833980480,
  73553858560, 74268684864, 74978459392, 75683182144, 76382853120, 77077472320, 77767039744, 78451555392, 79131019264, 79805431360,
  80474791680, 81139100224, 81798356992, 82452561984, 83101715200, 83745816640, 84384866304, 85018864192, 85647810304, 86271704640,
  86890547200, 87504337984, 88113076992, 88716764224, 89315399680, 89908983360, 90497515264, 91080995392, 91659423744, 92232800320,
  92801125120, 93364398144, 93922619392, 94475788864, 95023906560, 95566972480, 96104986624, 96637948992, 97165859584, 97688718400,
  98206525440, 98719280704, 99226984192, 99729635904, 100227235840, 100719784000, 101207280384, 101689724992, 102167117824, 102639458880,
  103106748160, 103568985664, 104026171392, 104478305344, 104925387520, 105367417920, 105804396544, 106236323392, 106663198464, 107085021760,
  107501793280, 107913513024, 108320180992, 108721797184, 109118361600, 109509874240, 109896335104, 110277744192, 110654101504, 111025407040,
  111391660800, 111752862784, 112109012992, 112460111424, 112806158080, 113147152960, 113483096064, 113813987392, 114139826944, 114460614720,
  114776350720, 115087034944, 115392667392, 115693248064, 115988776960, 116279254080, 116564679424, 116845052992, 117120374784, 117390644800,
  117655863040, 117916029504, 118171144192, 118421207104, 118666218240, 118906177600, 119141085184, 119370940992, 119595745024, 119815497280,
  120030197760, 120239846464, 120444443392, 120643988544, 120838481920, 121027923520, 121212313344, 121391651392, 121565937664, 121735172160,
  121899354880, 122058485824, 122212564992, 122361592384, 122505568000, 122644491840, 122778363904, 122907184192, 123030952704, 123149669440,
  123263334400, 123371947584, 123475508992, 123574018624, 123667476480, 123755882560, 123839236864, 123917539392, 123990790144, 124058989120,
  124122136320, 124180231744, 124233275392, 124281267264, 124324207360, 124362095680, 124394932224, 124422716992, 124445449984, 124463131200,
  124475760640, 124483338304, 124485864192, 124483338304, 124475760640, 124463131200, 124445449984, 124422716992, 124394932224, 124362095680,
  124324207360, 124281267264, 124233275392, 124180231744, 124122136320, 124058989120, 123990790144, 123917539392, 123839236864, 123755882560,
  123667476480, 123574018624, 123475508992, 123371947584, 123263334400, 123149669440, 123030952704, 122907184192, 122778363904, 122644491840,
  122505568000, 122361592384, 122212564992, 122058485824, 121899354880, 121735172160, 121565937664, 121391651392, 121212313344, 121027923520,
  120838481920, 120643988544, 120444443392, 120239846464, 120030197760, 119815497280, 119595745024, 119370940992, 119141085184, 118906177600,
  118666218240, 118421207104, 118171144192, 117916029504, 117655863040, 117390644800, 117120374784, 116845052992, 116564679424, 116279254080,
  115988776960, 115693248064, 115392667392, 115087034944, 114776350720, 114460614720, 114139826944, 113813987392, 113483096064, 113147152960,
  112806158080, 112460111424, 112109012992, 111752862784, 111391660800, 111025407040, 110654101504, 110277744192, 109896335104, 109509874240,
  109118361600, 108721797184, 108320180992, 107913513024, 107501793280, 107085021760, 106663198464, 106236323392, 105804396544, 105367417920,
  104925387520, 104478305344, 104026171392, 103568985664, 103106748160, 102639458880, 102167117824, 101689724992, 101207280384, 100719784000,
  100227235840, 99729635904, 99226984192, 98719280704, 98206525440, 97688718400, 97165859584, 96637948992, 96104986624, 95566972480,
  95023906560, 94475788864, 93922619392, 93364398144, 92801125120, 92232800320, 91659423744, 91080995392, 90497515264, 89908983360,
  89315399680, 88716764224, 88113076992, 87504337984, 86890547200, 86271704640, 85647810304, 85018864192, 84384866304, 83745816640,
  83101715200, 82452561984, 81798356992, 81139100224, 80474791680, 79805431360, 79131019264, 78451555392, 77767039744, 77077472320,
  76382853120, 75683182144, 74978459392, 74268684864, 73553858560, 72833980480, 72109050624, 71379068992, 70644035584, 69903950400,
  69158813440, 68408624704, 67653384192, 66893091904, 66127747840, 65357352000, 64581904384, 63801404992, 63015853824, 62225250880,
  61429596160, 60628889664, 59823131392, 59012321344, 58196459520, 57375545920, 56549580544, 55718563392, 54882494464, 54041373760,
  53195201280, 52343977024, 51487700992, 50626373184, 49759993600, 48888562240, 48012079104, 47130544192, 46243957504, 45352319040,
  44455628800, 43553886784, 42647092992, 41735247424, 40818350080, 39896400960, 38969400064, 38037347392, 37100242944, 36158086720,
  35210878720, 34258618944, 33301307392, 32338944064, 31371528960, 30399062080, 29421543424, 28438972992, 27451350784, 26458676800,
  25460951040, 24458173504, 23450344192, 22437463104, 21419530240, 20396545600, 19368509184, 18335420992, 17297281024, 16254089280,
  15205845760, 14152550464, 13094203392, 12030804544, 10962353920, 9888851520, 8810297344, 7726691392, 6638033664, 5544324160,
  4445562880, 3341749824, 2232884992, 1118968384, 0]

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
[0, 160645906, 320572689, 479780390, 638269048, 796038703, 953089395, 1109421164, 1265034049, 1419928088,
  1574103321, 1727559785, 1880297517, 2032316553, 2183616929, 2334198678, 2484061834, 2633206428, 2781632490, 2929340049,
  3076329131, 3222599760, 3368151959, 3512985748, 3657101145, 3800498165, 3943176820, 4085137119, 4226379068, 4366902670,
  4506707924, 4645794825, 4784163363, 4921813526, 5058745296, 5194958650, 5330453560, 5465229994, 5599287912, 5732627270,
  5865248016, 5997150093, 6128333436, 6258797973, 6388543624, 6517570300, 6645877905, 6773466332, 6900335466, 7026485180,
  7151915336, 7276625786, 7400616369, 7523886910, 7646437220, 7768267095, 7889376315, 8009764642, 8129431855, 8248377752,
  8366602149, 8484104877, 8600885784, 8716944733, 8832281609, 8946896306, 9060788733, 9173958814, 9286406486, 9398131702,
  9509134426, 9619414635, 9728972320, 9837807483, 9945920138, 10053310309, 10159978033, 10265923356, 10371146335, 10475647037,
  10579425537, 10682481920, 10784816280, 10886428719, 10987319347, 11087488282, 11186935648, 11285661577, 11383666207, 11480949683,
  11577512155, 11673353780, 11768474718, 11862875135, 11956555201, 12049515090, 12141754980, 12233275053, 12324075499, 12414156519,
  12503518317, 12592161097, 12680085066, 12767290428, 12853777391, 12939546160, 13024596940, 13108929941, 13192545371, 13275443436,
  13357624340, 13439088283, 13519835463, 13599866074, 13679180308, 13757778352, 13835660390, 13912826599, 13989277153, 14065012219,
  14140031960, 14214336533, 14287926087, 14360800768, 14432960715, 14504406059, 14575136923, 14645153420, 14714455655, 14783043722,
  14850917707, 14918077684, 14984523716, 15050255854, 15115274138, 15179578596, 15243169242, 15306046077, 15368209089, 15429658252,
  15490393524, 15550414846, 15609722145, 15668315329, 15726194289, 15783358898, 15839809010, 15895544459, 15950565060, 16004870605,
  16058460865, 16111335588, 16163494499, 16214937298, 16265663659, 16315673230, 16364965632, 16413540456, 16461397265, 16508535590,
  16554954932, 16600654756, 16645634493, 16689893537, 16733431243, 16776246927, 16818339861, 16859709275, 16900354351, 16940274224,
  16979467978, 17017934641, 17055673184, 17092682519, 17128961492, 17164508880, 17199323387, 17233403639, 17266748177, 17299355449,
  17331223805, 17362351483, 17392736602, 17422377144, 17451270941, 17479415648, 17506808710, 17533452250, 17559348436, 17584499317,
  17608906778, 17632572752, 17655499135, 17677688506, 17699142084, 17719861694, 17739849127, 17759106134, 17777634430, 17795435692,
  17812511560, 17828863637, 17844493443, 17859402506, 17873592316, 17887064325, 17899819948, 17911860562, 17923187458, 17933801936,
  17943705259, 17952898652, 17961383300, 17969160300, 17976230760, 17982595749, 17988256297, 17993213394, 17997467991, 18001020999,
  18003873287, 18006025633, 18007478826, 18008233614, 18008290706, 18007650767, 18006314420, 18004282923, 18001558049, 17998140162,
  17994029699, 17989226935, 17983732103, 17977545508, 17970667291, 17963097547, 17954837056, 17945885814, 17936243769, 17925910821,
  17914886822, 17903171574, 17890764830, 17877666422, 17863876000, 17849393161, 17834217448, 17818348489, 17801785718, 17784528514,
  17766576341, 17747928462, 17728584523, 17708543812, 17687805406, 17666368320, 17644231504, 17621393844, 17597854319, 17573611680,
  17548664606, 17523011707, 17496651520, 17469582679, 17441803568, 17413312491, 17384107673, 17354187518, 17323550219, 17292193481,
  17260115336, 17227313630, 17193785939, 17159530057, 17124543331, 17088823402, 17052367357, 17015172468, 16977235806, 16938554305,
  16899124801, 16858943966, 16818008303, 16776314196, 16733857875, 16690635410, 16646642719, 16601875504, 16556329467, 16509999920,
  16462881964, 16414970480, 16366260114, 16316745259, 16266420046, 16215278315, 16163313604, 16110519122, 16056887811, 16002412115,
  15947084059, 15890895216, 15833836657, 15775898901, 15717071860, 15657344766, 15596706121, 15535143507, 15472643517, 15409191602,
  15344771864, 15279366817, 15212957020, 15145520629, 15077032733, 15007463636, 14937418890, 14866906418, 14795912841, 14724419175,
  14652433361, 14579952518, 14507067342, 14433603532, 14359641375, 14285177858, 14210209929, 14134734493, 14058748411, 13982248501,
  13905231538, 13827688346, 13749621513, 13671027671, 13591903402, 13512245239, 13432049663, 13351306911, 13270019556, 13188183917,
  13105796268, 13022852801, 12939343193, 12855270005, 12770629271, 12685416937, 12599628894, 12513260967, 12426308912, 12338768414,
  12250628158, 12161890617, 12072551253, 11982605447, 11892048500, 11800875629, 11709169741, 11616999214, 11524182710, 11430729841,
  11336620328, 11241848671, 11146424657, 11050327197, 10953550499, 10856183679, 10758125545, 10659369916, 10559910516, 10459740907,
  10358854534, 10257244720, 10154921762, 10051861497, 9948056804, 9843500367, 9738202741, 9632138246, 9525299091, 9417695985,
  9309301990, 9200166299, 9090242053, 8979500996, 8867934123, 8755532156, 8642285599, 8528205562, 8413261134, 8297442034,
  8180737720, 8063137313, 7944652123, 7825248137, 7704913498, 7583636019, 7461437440, 7338288612, 7214124152, 7088984609,
  6962843509, 6835663738, 6707471155, 6578205600, 6447902497, 6316487451, 6183981663, 6050356341, 5915590662, 5779668717,
  5642566232, 5504257729, 5364724312, 5223942346, 5081887331, 4938535543, 4793854671, 4647840679, 4500438236, 4351615513,
  4201338952, 4049572819, 3896278919, 3741417472, 3584944924, 3426815848, 3266980907, 3105398653, 2941997223, 2776714819,
  2609484412, 2440232481, 2268878336, 2095333551, 1919499565, 1741270818, 1560516215, 1377094791, 1190844444, 1001575588,
  809065703, 613043127, 413176083, 209044104, 0]

private def eVec130 : List Nat :=
[0, 11030131, 22010051, 32939394, 43817798, 54644905, 65420363, 76143824, 86814941, 97433376,
  107998792, 118510858, 128969245, 139373631, 149723697, 160019126, 170259609, 180444839, 190574513, 200648332,
  210666002, 220627233, 230531739, 240379237, 250169448, 259902100, 269576921, 279193645, 288752010, 298251758,
  307692634, 317074388, 326396773, 335659545, 344862467, 354005303, 363087822, 372109796, 381071002, 389971219,
  398810232, 407587827, 416303796, 424957933, 433550038, 442079912, 450547361, 458952194, 467294224, 475573268,
  483789145, 491941680, 500030698, 508056031, 516017512, 523914979, 531748273, 539517237, 547221722, 554861584,
  562436687, 569946897, 577392090, 584772146, 592086949, 599336393, 606520373, 613638792, 620691557, 627678582,
  634599784, 641455088, 648244421, 654967717, 661624915, 668215957, 674740792, 681199372, 687591655, 693917603,
  700177181, 706370362, 712497120, 718557435, 724551291, 730478676, 736339581, 742134004, 747861943, 753523404,
  759118395, 764646926, 770109014, 775504678, 780833941, 786096829, 791293372, 796423603, 801487560, 806485283,
  811416814, 816282202, 821081495, 825814748, 830482015, 835083357, 839618835, 844088516, 848492466, 852830756,
  857103461, 861310658, 865452424, 869528842, 873539996, 877485974, 881366865, 885182760, 888933755, 892619946,
  896241432, 899798316, 903290700, 906718690, 910082395, 913381925, 916617393, 919788913, 922896601, 925940577,
  928920960, 931837873, 934691440, 937481787, 940209043, 942873336, 945474799, 948013564, 950489767, 952903543,
  955255031, 957544370, 959771702, 961937169, 964040915, 966083087, 968063830, 969983293, 971841626, 973638980,
  975375507, 977051362, 978666698, 980221672, 981716441, 983151163, 984525998, 985841107, 987096651, 988292792,
  989429696, 990507525, 991526447, 992486628, 993388235, 994231437, 995016402, 995743303, 996412308, 997023591,
  997577324, 998073680, 998512833, 998894958, 999220231, 999488828, 999700925, 999856701, 999956333, 1000000000,
  999987881, 999920156, 999797006, 999618611, 999385153, 999096813, 998753774, 998356456, 997905278, 997400652,
  996842992, 996232704, 995570193, 994855861, 994090107, 993273326, 992405911, 991488251, 990520732, 989503739,
  988437652, 987322848, 986159702, 984948587, 983689870, 982383919, 981031096, 979631763, 978186276, 976694991,
  975158260, 973576434, 971949857, 970278876, 968563831, 966805062, 965002904, 963157692, 961269757, 959339427,
  957367029, 955352885, 953297318, 951200646, 949063184, 946885248, 944667148, 942409192, 940111689, 937774941,
  935399251, 932984918, 930532240, 928041512, 925513025, 922947072, 920343939, 917703913, 915027278, 912314315,
  909565304, 906780522, 903960244, 901104743, 898214291, 895289155, 892329603, 889335900, 886308308, 883247088,
  880152499, 877024797, 873864237, 870671072, 867445553, 864187927, 860898444, 857577347, 854224879, 850841283,
  847426797, 843981659, 840506105, 837000368, 833464682, 829899276, 826304379, 822680218, 819027018, 815345002,
  811634392, 807895408, 804128268, 800333189, 796510386, 792660072, 788782458, 784877755, 780946171, 776987912,
  773003185, 768992192, 764955135, 760892216, 756803633, 752689583, 748550262, 744385865, 740196585, 735982613,
  731744139, 727481351, 723194436, 718883581, 714548969, 710190783, 705809204, 701404412, 696976586, 692525903,
  688052539, 683556668, 679038464, 674498098, 669935740, 665351561, 660745727, 656118405, 651469761, 646799958,
  642109160, 637397528, 632665221, 627912400, 623139222, 618345844, 613552466, 608759088, 603965710, 599172332,
  594378954, 589585576, 584792198, 579998820, 575205442, 570412064, 565618686, 560825308, 556031930, 551238552,
  546445174, 541651796, 536858418, 532065040, 527271662, 522478284, 517684906, 512891528, 508098150, 503304772,
  498511394, 493718016, 488924638, 484131260, 479337882, 474544504, 469751126, 464957748, 460164370, 455370992,
  450577614, 445784236, 440990858, 436197480, 431404102, 426610724, 421817346, 417023968, 412230590, 407437212,
  402643834, 397850456, 393057078, 388263699, 383470320, 378676941, 373883562, 369090183, 364296804, 359503425,
  354710046, 349916667, 345123288, 340329909, 335536530, 330743151, 325949772, 321156393, 316363014, 311569635,
  306776256, 301982877, 297189498, 292396119, 287602740, 282809361, 278015982, 273222603, 268429224, 263635845,
  258842466, 254049087, 249255708, 244462329, 239668950, 234875571, 230082192, 225288813, 220495434, 215702055,
  210908676, 206115297, 201321918, 196528539, 191735160, 186941781, 182148402, 177355023, 172561644, 167768265,
  162974886, 158181507, 153388128, 148594749, 143801370, 139007991, 134214612, 129421233, 124627854, 119834475,
  115041096, 110247717, 105454338, 100660959, 95867580, 91074201, 86280822, 81487443, 76694064, 71900685,
  67107306, 62313927, 57520548, 52727169, 47933790, 43140411, 38347032, 33553653, 28760274, 23966895,
  19173516, 14380137, 9586758, 4793379, 0]

private def u130 : List Nat :=
[0, 160645907, 320572690, 479780391, 638269049, 796038704, 953089396, 1109421165, 1265034050, 1419928089,
  1574103322, 1727559786, 1880297518, 2032316554, 2183616930, 2334198679, 2484061835, 2633206429, 2781632491, 2929340050,
  3076329132, 3222599761, 3368151960, 3512985749, 3657101146, 3800498166, 3943176821, 4085137120, 4226379069, 4366902671,
  4506707925, 4645794826, 4784163364, 4921813527, 5058745297, 5194958651, 5330453561, 5465229995, 5599287913, 5732627271,
  5865248017, 5997150094, 6128333437, 6258797974, 6388543625, 6517570301, 6645877906, 6773466333, 6900335467, 7026485181,
  7151915337, 7276625787, 7400616370, 7523886911, 7646437221, 7768267096, 7889376316, 8009764643, 8129431856, 8248377753,
  8366602150, 8484104878, 8600885785, 8716944734, 8832281610, 8946896307, 9060788734, 9173958815, 9286406487, 9398131703,
  9509134427, 9619414636, 9728972321, 9837807484, 9945920139, 10053310310, 10159978034, 10265923357, 10371146336, 10475647038,
  10579425538, 10682481921, 10784816281, 10886428720, 10987319348, 11087488283, 11186935649, 11285661578, 11383666208, 11480949684,
  11577512156, 11673353781, 11768474719, 11862875136, 11956555202, 12049515091, 12141754981, 12233275054, 12324075500, 12414156520,
  12503518318, 12592161098, 12680085067, 12767290429, 12853777392, 12939546161, 13024596941, 13108929942, 13192545372, 13275443437,
  13357624341, 13439088284, 13519835464, 13599866075, 13679180309, 13757778353, 13835660391, 13912826600, 13989277154, 14065012220,
  14140031961, 14214336534, 14287926088, 14360800769, 14432960716, 14504406060, 14575136924, 14645153421, 14714455656, 14783043723,
  14850917708, 14918077685, 14984523717, 15050255855, 15115274139, 15179578597, 15243169243, 15306046078, 15368209090, 15429658253,
  15490393525, 15550414847, 15609722146, 15668315330, 15726194290, 15783358899, 15839809011, 15895544460, 15950565061, 16004870606,
  16058460866, 16111335589, 16163494500, 16214937299, 16265663660, 16315673231, 16364965633, 16413540457, 16461397266, 16508535591,
  16554954933, 16600654757, 16645634494, 16689893538, 16733431244, 16776246928, 16818339862, 16859709276, 16900354352, 16940274225,
  16979467979, 17017934642, 17055673185, 17092682520, 17128961493, 17164508881, 17199323388, 17233403640, 17266748178, 17299355450,
  17331223806, 17362351484, 17392736603, 17422377145, 17451270942, 17479415649, 17506808711, 17533452251, 17559348437, 17584499318,
  17608906779, 17632572753, 17655499136, 17677688507, 17699142085, 17719861695, 17739849128, 17759106135, 17777634431, 17795435693,
  17812511561, 17828863638, 17844493444, 17859402507, 17873592317, 17887064326, 17899819949, 17911860563, 17923187459, 17933801937,
  17943705260, 17952898653, 17961383301, 17969160301, 17976230761, 17982595750, 17988256298, 17993213395, 17997467992, 18001021000,
  18003873288, 18006025634, 18007478827, 18008233615, 18008290707, 18007650768, 18006314421, 18004282924, 18001558050, 17998140163,
  17994029700, 17989226936, 17983732104, 17977545509, 17970667292, 17963097548, 17954837057, 17945885815, 17936243770, 17925910822,
  17914886823, 17903171575, 17890764831, 17877666423, 17863876001, 17849393162, 17834217449, 17818348490, 17801785719, 17784528515,
  17766576342, 17747928463, 17728584524, 17708543813, 17687805407, 17666368321, 17644231505, 17621393845, 17597854320, 17573611681,
  17548664607, 17523011708, 17496651521, 17469582680, 17441803569, 17413312492, 17384107674, 17354187519, 17323550220, 17292193482,
  17260115337, 17227313631, 17193785940, 17159530058, 17124543332, 17088823403, 17052367358, 17015172469, 16977235807, 16938554306,
  16899124802, 16858943967, 16818008304, 16776314197, 16733857876, 16690635411, 16646642720, 16601875505, 16556329468, 16509999921,
  16462881965, 16414970481, 16366260115, 16316745260, 16266420047, 16215278316, 16163313605, 16110519123, 16056887812, 16002412116,
  15947084060, 15890895217, 15833836658, 15775898902, 15717071861, 15657344767, 15596706122, 15535143508, 15472643518, 15409191603,
  15344771865, 15279366818, 15212957021, 15145520630, 15077032734, 15007463637, 14937418891, 14866906419, 14795912842, 14724419176,
  14652433362, 14579952519, 14507067343, 14433603533, 14359641376, 14285177859, 14210209930, 14134734494, 14058748412, 13982248502,
  13905231539, 13827688347, 13749621514, 13671027672, 13591903403, 13512245240, 13432049664, 13351306912, 13270019557, 13188183918,
  13105796269, 13022852802, 12939343194, 12855270006, 12770629272, 12685416938, 12599628895, 12513260968, 12426308913, 12338768415,
  12250628159, 12161890618, 12072551254, 11982605448, 11892048501, 11800875630, 11709169742, 11616999215, 11524182711, 11430729842,
  11336620329, 11241848672, 11146424658, 11050327198, 10953550500, 10856183680, 10758125546, 10659369917, 10559910517, 10459740908,
  10358854535, 10257244721, 10154921763, 10051861498, 9948056805, 9843500368, 9738202742, 9632138247, 9525299092, 9417695986,
  9309301991, 9200166300, 9090242054, 8979500997, 8867934124, 8755532157, 8642285600, 8528205563, 8413261135, 8297442035,
  8180737721, 8063137314, 7944652124, 7825248138, 7704913499, 7583636020, 7461437441, 7338288613, 7214124153, 7088984610,
  6962843510, 6835663739, 6707471156, 6578205601, 6447902498, 6316487452, 6183981664, 6050356342, 5915590663, 5779668718,
  5642566233, 5504257730, 5364724313, 5223942347, 5081887332, 4938535544, 4793854672, 4647840680, 4500438237, 4351615514,
  4201338953, 4049572820, 3896278920, 3741417473, 3584944925, 3426815849, 3266980908, 3105398654, 2941997224, 2776714820,
  2609484413, 2440232482, 2268878337, 2095333552, 1919499566, 1741270819, 1560516216, 1377094792, 1190844445, 1001575589,
  809065704, 613043128, 413176084, 209044105, 0]

private def c172_m0 : List Nat :=
[0, 132959485, 265329192, 397109242, 528299756, 658900854, 788912655, 918335275, 1047168830, 1175413434,
  1303069199, 1430136235, 1556614650, 1682504550, 1807806041, 1932519233, 2056644232, 2180181141, 2303130060, 2425491085,
  2547264309, 2668449820, 2789047704, 2909058044, 3028480919, 3147316403, 3265564566, 3383225473, 3500299183, 3616785750,
  3732685224, 3847997648, 3962723060, 4076861491, 4190412968, 4303377510, 4415755131, 4527545837, 4638749629, 4749366501,
  4859396441, 4968839430, 5077695439, 5185964433, 5293646368, 5400741193, 5507248846, 5613169258, 5718502350, 5823248034,
  5927406211, 6030976775, 6133959607, 6236354578, 6338161550, 6439380374, 6540010887, 6640052917, 6739506278, 6838370773,
  6936646190, 7034332306, 7131428884, 7227935672, 7323852404, 7419178799, 7513914562, 7608059380, 7701612926, 7794574854,
  7886944801, 7978722387, 8069907213, 8160498860, 8250496889, 8339900842, 8428710239, 8516924577, 8604543331, 8691565950,
  8777991859, 8863820457, 8949051115, 9033683176, 9117715953, 9201148727, 9283980748, 9366211229, 9447839349, 9528864246,
  9609285019, 9689100723, 9768310368, 9846912913, 9924907265, 10002292274, 10079066727, 10155229346, 10230778776, 10305713580,
  10380032229, 10453733087, 10526814389, 10599277503, 10671123777, 10742354544, 10812971117, 10882975150, 10952368446, 11021152249,
  11089327784, 11156896234, 11223858790, 11290216624, 11355970891, 11421122728, 11485673229, 11549623496, 11612974612, 11675727644,
  11737883640, 11799443604, 11860408496, 11920779311, 11980557079, 12039742706, 12098337051, 12156341066, 12213755655, 12270581734,
  12326820338, 12382472289, 12437538362, 12492019343, 12545916055, 12599229247, 12651959648, 12704107970, 12755674905, 12806661127,
  12857067321, 12906894153, 12956142240, 13004812179, 13052904581, 13100420036, 13147359177, 13193722556, 13239510610, 13284723822,
  13329362653, 13373428090, 13416920100, 13459839118, 13502185558, 13543959814, 13585162260, 13625793250, 13665853117, 13705342173,
  13744260674, 13782608892, 13820387076, 13857595453, 13894234231, 13930303594, 13965803669, 14000734597, 14035096497, 14068889466,
  14102113578, 14134768846, 14166855298, 14198372939, 14229321750, 14259701689, 14289512689, 14318754660, 14347427485, 14375530985,
  14403064994, 14430029321, 14456423750, 14482248039, 14507501918, 14532185602, 14556299702, 14579843771, 14602817420, 14625220145,
  14647051413, 14668310751, 14688997565, 14709111231, 14728651648, 14747618126, 14766009944, 14783826348, 14801066551, 14817729732,
  14833815037, 14849321675, 14864248721, 14878595213, 14892360153, 14905542608, 14918141503, 14930155723, 14941584222, 14952425803,
  14962679563, 14972344330, 14981418776, 14989901528, 14997791166, 15005086224, 15011785309, 15017886856, 15023389249, 15028290820,
  15032589849, 15036284689, 15039373507, 15041854410, 15043725446, 15044984801, 15045630500, 15045660202, 15045071813, 15043863098,
  15042031620, 15039575105, 15036490942, 15032776743, 15028429699, 15023447142, 15017826251, 15011564101, 15004657690, 14997103894,
  14988899457, 14980041033, 14970525157, 14960348242, 14949506584, 14937996311, 14925813552, 14912954134, 14899413725, 14885187821,
  14870271737, 14854660592, 14838349303, 14821332561, 14803604824, 14785160295, 14765992969, 14746096456, 14725464045, 14704088672,
  14681962886, 14659078808, 14635428089, 14611001855, 14585790666, 14559784374, 14532972065, 14505341942, 14476881169, 14447575682,
  14417409907, 14386366411, 14354425375, 14321562960, 14288316180, 14254683331, 14220662681, 14186252490, 14151512597, 14116470248,
  14081031021, 14045193114, 14008950439, 13972305420, 13935256198, 13897800892, 13859937603, 13821660022, 13782970601, 13743867380,
  13704348376, 13664411588, 13624050471, 13583258395, 13542042402, 13500409619, 13458339435, 13415824991, 13372882834, 13329506073,
  13285697246, 13241478044, 13196812691, 13151694043, 13106124592, 13060111765, 13013643357, 12966716938, 12919330040, 12871480185,
  12823164853, 12774386598, 12725142872, 12675425921, 12625233089, 12574566964, 12523424857, 12471814689, 12419723077, 12367131035,
  12314046501, 12260466592, 12206482000, 12151918422, 12096856142, 12041292144, 11985223373, 11928646730, 11871559074, 11813957220,
  11755837939, 11697192052, 11638022144, 11578324842, 11518096727, 11457334327, 11396034120, 11334186339, 11271793553, 11208852077,
  11145358182, 11081308056, 11016691372, 10951510686, 10885762030, 10819441343, 10752544513, 10685067361, 10617005638, 10548355024,
  10479104199, 10409255633, 10338804782, 10267747022, 10196077648, 10123791873, 10050972598, 9977688196, 9903757322, 9829189584,
  9753964696, 9678077152, 9601536733, 9524322345, 9446428188, 9367943372, 9288766698, 9208891978, 9128312929, 9047023106,
  8965015946, 8882284763, 8798839848, 8714657029, 8629729177, 8544048967, 8457626945, 8370437422, 8282472598, 8193743171,
  8104222194, 8013958850, 7922906268, 7831036183, 7738339577, 7644807161, 7550429427, 7455217472, 7359140372, 7262187832,
  7164349297, 7065613872, 6965992854, 6865452213, 6763980077, 6661564241, 6558226429, 6453937472, 6348631969, 6242350448,
  6135066416, 6026742736, 5917405245, 5806993758, 5695543675, 5582980575, 5469325630, 5354550021, 5238632893, 5121558305,
  5003301949, 4883838312, 4763148458, 4641208712, 4517994531, 4393482145, 4267639193, 4140461586, 4011893936, 3881904354,
  3750459214, 3617522712, 3483056574, 3347020936, 3209372150, 3070064688, 2929049098, 2786283809, 2641696816, 2495226162,
  2346804641, 2196358526, 2043806891, 1889061035, 1732022071, 1572584048, 1410615395, 1245974549, 1078498640, 907997060,
  734245855, 556971217, 375837785, 190417931, 0]

private def c172_out : List Nat :=
[0, 132958559, 265327345, 397106480, 528296085, 658896280, 788907183, 918328912, 1047161581, 1175405305,
  1303060196, 1430126363, 1556603915, 1682492958, 1807793598, 1932505945, 2056630104, 2180166179, 2303114270, 2425474473,
  2547246881, 2668431583, 2789028663, 2909038205, 3028460288, 3147294986, 3265542369, 3383202502, 3500275444, 3616761249,
  3732659967, 3847971641, 3962696309, 4076834002, 4190384747, 4303348563, 4415725464, 4527515457, 4638718541, 4749334711,
  4859363955, 4968806254, 5077661580, 5185929897, 5293611161, 5400705320, 5507212314, 5613132073, 5718464518, 5823209560,
  5927367102, 6030937037, 6133919246, 6236313600, 6338119961, 6439338180, 6539968095, 6640009532, 6739462307, 6838326221,
  6936601064, 7034286612, 7131382628, 7227888860, 7323805042, 7419130894, 7513866119, 7608010406, 7701563426, 7794524834,
  7886894268, 7978671347, 8069855672, 8160446824, 8250444364, 8339847834, 8428656754, 8516870621, 8604488910, 8691511070,
  8777936527, 8863764679, 8948994897, 9033626524, 9117658872, 9201091224, 9283922828, 9366152899, 9447780614, 9528805113,
  9609225494, 9689040812, 9768250076, 9846852246, 9924846229, 10002230875, 10079004972, 10155167240, 10230716325, 10305650791,
  10379969108, 10453669640, 10526750622, 10599213421, 10671059386, 10742289850, 10812906126, 10882909868, 10952302878, 11021086401,
  11089261661, 11156829842, 11223792134, 11290149710, 11355903725, 11421055315, 11485605575, 11549555606, 11612906492, 11675659299,
  11737815075, 11799374825, 11860339508, 11920710119, 11980487689, 12039673123, 12098267280, 12156271112, 12213685523, 12270511429,
  12326749865, 12382401653, 12437467568, 12491948396, 12545844960, 12599158009, 12651888272, 12704036461, 12755603267, 12806589365,
  12856995440, 12906822157, 12956070134, 13004739968, 13052832270, 13100347629, 13147286679, 13193649971, 13239437943, 13284651077,
  13329289835, 13373355203, 13416847149, 13459766107, 13502112491, 13543886696, 13585089096, 13625720044, 13665779873, 13705268895,
  13744187367, 13782535559, 13820313721, 13857522081, 13894160846, 13930230200, 13965730270, 14000661197, 14035023101, 14068816077,
  14102040200, 14134695483, 14166781954, 14198299618, 14229248456, 14259628426, 14289439461, 14318681470, 14347354338, 14375457884,
  14402991943, 14429956324, 14456350811, 14482175161, 14507429105, 14532112858, 14556227030, 14579771175, 14602744904, 14625147712,
  14646979067, 14668238495, 14688925402, 14709039165, 14728579683, 14747546265, 14765938190, 14783754705, 14800995022, 14817658320,
  14833743745, 14849250508, 14864177682, 14878524305, 14892289379, 14905471971, 14918071006, 14930085370, 14941514016, 14952355747,
  14962609660, 14972274584, 14981349190, 14989832104, 14997721908, 15005017135, 15011716392, 15017818114, 15023320685, 15028222437,
  15032521649, 15036216676, 15039305683, 15041786779, 15043658011, 15044917564, 15045563465, 15045593371, 15045005189, 15043796684,
  15041965419, 15039509119, 15036425175, 15032711197, 15028364377, 15023382046, 15017761384, 15011499466, 15004593290, 14997039731,
  14988835534, 14979977352, 14970461721, 14960285054, 14949443646, 14937933626, 14925751122, 14912891962, 14899351813, 14885126172,
  14870210353, 14854599476, 14838288457, 14821271988, 14803544527, 14785100276, 14765933230, 14746037000, 14725404874, 14704029789,
  14681904292, 14659020506, 14635370082, 14610944145, 14585733256, 14559727265, 14532915259, 14505285442, 14476824977, 14447519800,
  14417354338, 14386311157, 14354370439, 14321508343, 14288261883, 14254629353, 14220609022, 14186199150, 14151459576, 14116417546,
  14080978639, 14045141052, 14008898696, 13972253996, 13935205093, 13897750107, 13859887137, 13821609876, 13782920775, 13743817873,
  13704299189, 13664362721, 13624001923, 13583210166, 13541994492, 13500362028, 13458292163, 13415778038, 13372836200, 13329459758,
  13285651251, 13241432368, 13196767334, 13151649005, 13106079873, 13060067365, 13013599276, 12966673176, 12919286597, 12871437061,
  12823122048, 12774344113, 12725100706, 12675384074, 12625191561, 12574525755, 12523383968, 12471774119, 12419682827, 12367091104,
  12314006890, 12260427300, 12206443028, 12151879770, 12096817809, 12041254130, 11985185678, 11928609354, 11871522017, 11813920482,
  11755801520, 11697155953, 11637986364, 11578289382, 11518061586, 11457299506, 11395999618, 11334152157, 11271759691, 11208818535,
  11145324960, 11081275153, 11016658789, 10951478423, 10885730086, 10819409719, 10752513209, 10685036376, 10616974972, 10548324677,
  10479074172, 10409225925, 10338775393, 10267717952, 10196048897, 10123763441, 10050944485, 9977660402, 9903729848, 9829162429,
  9753937860, 9678050636, 9601510537, 9524296469, 9446402631, 9367918135, 9288741780, 9208867379, 9128288649, 9046999145,
  8964992304, 8882261441, 8798816845, 8714634346, 8629706814, 8544026924, 8457605221, 8370416017, 8282451512, 8193722405,
  8104201748, 8013938723, 7922886461, 7831016695, 7738320409, 7644788313, 7550410898, 7455199262, 7359122481, 7262170260,
  7164332044, 7065596939, 6965976241, 6865435920, 6763964104, 6661548587, 6558211094, 6453922457, 6348617273, 6242336072,
  6135052359, 6026728998, 5917391826, 5806980659, 5695530896, 5582968115, 5469313490, 5354538200, 5238621392, 5121547124,
  5003291088, 4883827770, 4763138236, 4641198810, 4517984949, 4393472882, 4267630250, 4140452962, 4011885632, 3881896369,
  3750451549, 3617515366, 3483049548, 3347014229, 3209365763, 3070058620, 2929043350, 2786278380, 2641691706, 2495221372,
  2346800170, 2196354374, 2043803058, 1889057521, 1732018877, 1572581174, 1410612840, 1245972313, 1078496724, 907995463,
  734244578, 556970259, 375837146, 190417611, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 444 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 314 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 83572134 84219980 1000000 tailC_130_1024 314 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 189829404268 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    189829404268 * 647846 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 444, (runPrimalTours 444 130 1024 60 (gsInitList180 444)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 444) (b := 130) (epsP := 1024) (s_sub_b := 314) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 83572134) (bp := 84219980) (p := 647846) (q := 1000000)
    (D := 1000000000) (A := 189829404268) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 444 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 272) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 444 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 272) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 444 172 44000 22 u130 = c172_out := by
  have ha0 : runPrimalTours 444 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 444 172 44000 22 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 444 172 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 444 172 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 444 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 444 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 444 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 132958557 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 444 W14_D_FIN W14_EPS_172 (runCone 444 w14OuterCone c172_out) = 132958557 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 132958557 D24 (525883 * 525883) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 444 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 444 444 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 444 444 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 444, (gsSchedUQ24_180 444 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 444 w14OuterStages = (runPrimalTours 444 172 W14_EPS_172 22 (runPrimalTours 444 130 W14_EPS_PRE 60 (gsInitList180 444))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 444 w14OuterStages = (runPrimalTours 444 172 44000 22 (runPrimalTours 444 130 1024 60 (gsInitList180 444))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 444 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 444) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 444) (le_refl 444)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 444) (le_refl 444)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 132958557 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 444 W14_D_FIN W14_EPS_172
            (runCone 444 w14OuterCone (gsSchedUQ24_180 444 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 444 W14_D_FIN W14_EPS_172 (runCone 444 w14OuterCone c172_out) := hmono_n
      _ = 132958557 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((132958557 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((525883 * 525883 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
