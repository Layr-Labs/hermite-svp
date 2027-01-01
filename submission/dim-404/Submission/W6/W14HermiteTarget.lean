import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 404` Hermite Multiplier (`gamma = 373414 / 10000 = 37.341400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `121470426` (`gamma_exact = 37.341331 <= 37.341400`).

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
def W14_GAMMA_NUM : Nat := 373414
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 18 W14_EPS_172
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
[0, 1017932864, 2030813952, 3038643264, 4041420800, 5039146560, 6031820544, 7019442752, 8002013184, 8979531840,
  9951998720, 10919413824, 11881777152, 12839088704, 13791348480, 14738556480, 15680712704, 16617817152, 17549869824, 18476870720,
  19398819840, 20315717184, 21227562752, 22134356544, 23036098560, 23932788800, 24824427264, 25711013952, 26592548864, 27469032000,
  28340463360, 29206842944, 30068170752, 30924446784, 31775671040, 32621843520, 33462964224, 34299033152, 35130050304, 35956015680,
  36776929280, 37592791104, 38403601152, 39209359424, 40010065920, 40805720640, 41596323584, 42381874752, 43162374144, 43937821760,
  44708217600, 45473561664, 46233853952, 46989094464, 47739283200, 48484420160, 49224505344, 49959538752, 50689520384, 51414450240,
  52134328320, 52849154624, 53558929152, 54263651904, 54963322880, 55657942080, 56347509504, 57032025152, 57711489024, 58385901120,
  59055261440, 59719569984, 60378826752, 61033031744, 61682184960, 62326286400, 62965336064, 63599333952, 64228280064, 64852174400,
  65471016960, 66084807744, 66693546752, 67297233984, 67895869440, 68489453120, 69077985024, 69661465152, 70239893504, 70813270080,
  71381594880, 71944867904, 72503089152, 73056258624, 73604376320, 74147442240, 74685456384, 75218418752, 75746329344, 76269188160,
  76786995200, 77299750464, 77807453952, 78310105664, 78807705600, 79300253760, 79787750144, 80270194752, 80747587584, 81219928640,
  81687217920, 82149455424, 82606641152, 83058775104, 83505857280, 83947887680, 84384866304, 84816793152, 85243668224, 85665491520,
  86082263040, 86493982784, 86900650752, 87302266944, 87698831360, 88090344000, 88476804864, 88858213952, 89234571264, 89605876800,
  89972130560, 90333332544, 90689482752, 91040581184, 91386627840, 91727622720, 92063565824, 92394457152, 92720296704, 93041084480,
  93356820480, 93667504704, 93973137152, 94273717824, 94569246720, 94859723840, 95145149184, 95425522752, 95700844544, 95971114560,
  96236332800, 96496499264, 96751613952, 97001676864, 97246688000, 97486647360, 97721554944, 97951410752, 98176214784, 98395967040,
  98610667520, 98820316224, 99024913152, 99224458304, 99418951680, 99608393280, 99792783104, 99972121152, 100146407424, 100315641920,
  100479824640, 100638955584, 100793034752, 100942062144, 101086037760, 101224961600, 101358833664, 101487653952, 101611422464, 101730139200,
  101843804160, 101952417344, 102055978752, 102154488384, 102247946240, 102336352320, 102419706624, 102498009152, 102571259904, 102639458880,
  102702606080, 102760701504, 102813745152, 102861737024, 102904677120, 102942565440, 102975401984, 103003186752, 103025919744, 103043600960,
  103056230400, 103063808064, 103066333952, 103063808064, 103056230400, 103043600960, 103025919744, 103003186752, 102975401984, 102942565440,
  102904677120, 102861737024, 102813745152, 102760701504, 102702606080, 102639458880, 102571259904, 102498009152, 102419706624, 102336352320,
  102247946240, 102154488384, 102055978752, 101952417344, 101843804160, 101730139200, 101611422464, 101487653952, 101358833664, 101224961600,
  101086037760, 100942062144, 100793034752, 100638955584, 100479824640, 100315641920, 100146407424, 99972121152, 99792783104, 99608393280,
  99418951680, 99224458304, 99024913152, 98820316224, 98610667520, 98395967040, 98176214784, 97951410752, 97721554944, 97486647360,
  97246688000, 97001676864, 96751613952, 96496499264, 96236332800, 95971114560, 95700844544, 95425522752, 95145149184, 94859723840,
  94569246720, 94273717824, 93973137152, 93667504704, 93356820480, 93041084480, 92720296704, 92394457152, 92063565824, 91727622720,
  91386627840, 91040581184, 90689482752, 90333332544, 89972130560, 89605876800, 89234571264, 88858213952, 88476804864, 88090344000,
  87698831360, 87302266944, 86900650752, 86493982784, 86082263040, 85665491520, 85243668224, 84816793152, 84384866304, 83947887680,
  83505857280, 83058775104, 82606641152, 82149455424, 81687217920, 81219928640, 80747587584, 80270194752, 79787750144, 79300253760,
  78807705600, 78310105664, 77807453952, 77299750464, 76786995200, 76269188160, 75746329344, 75218418752, 74685456384, 74147442240,
  73604376320, 73056258624, 72503089152, 71944867904, 71381594880, 70813270080, 70239893504, 69661465152, 69077985024, 68489453120,
  67895869440, 67297233984, 66693546752, 66084807744, 65471016960, 64852174400, 64228280064, 63599333952, 62965336064, 62326286400,
  61682184960, 61033031744, 60378826752, 59719569984, 59055261440, 58385901120, 57711489024, 57032025152, 56347509504, 55657942080,
  54963322880, 54263651904, 53558929152, 52849154624, 52134328320, 51414450240, 50689520384, 49959538752, 49224505344, 48484420160,
  47739283200, 46989094464, 46233853952, 45473561664, 44708217600, 43937821760, 43162374144, 42381874752, 41596323584, 40805720640,
  40010065920, 39209359424, 38403601152, 37592791104, 36776929280, 35956015680, 35130050304, 34299033152, 33462964224, 32621843520,
  31775671040, 30924446784, 30068170752, 29206842944, 28340463360, 27469032000, 26592548864, 25711013952, 24824427264, 23932788800,
  23036098560, 22134356544, 21227562752, 20315717184, 19398819840, 18476870720, 17549869824, 16617817152, 15680712704, 14738556480,
  13791348480, 12839088704, 11881777152, 10919413824, 9951998720, 8979531840, 8002013184, 7019442752, 6031820544, 5039146560,
  4041420800, 3038643264, 2030813952, 1017932864, 0]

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
[0, 146420018, 292121302, 437103780, 581367371, 724911988, 867737534, 1009843902, 1151230976, 1291898630,
  1431846727, 1571075118, 1709583641, 1847372122, 1984440373, 2120788189, 2256415350, 2391321617, 2525506770, 2658970608,
  2791712946, 2923733615, 3055032463, 3185609353, 3315464169, 3444596806, 3573007173, 3700695194, 3827660807, 3953903963,
  4079424627, 4204222777, 4328298403, 4451651507, 4574282102, 4696190214, 4817375878, 4937839142, 5057580062, 5176598704,
  5294895144, 5412469468, 5529321769, 5645452149, 5760860718, 5875547593, 5989512899, 6102756768, 6215279339, 6327080755,
  6438161168, 6548520733, 6658159611, 6767077968, 6875275974, 6982753804, 7089511635, 7195549649, 7300868035, 7405466996,
  7509346734, 7612507455, 7714949364, 7816672667, 7917677570, 8017964280, 8117533001, 8216383943, 8314517314, 8411933320,
  8508632164, 8604614047, 8699879167, 8794427719, 8888259894, 8981375879, 9073775857, 9165460006, 9256428500, 9346681507,
  9436219189, 9525041702, 9613149196, 9700541817, 9787219705, 9873182990, 9958431795, 10042966233, 10126786408, 10209892416,
  10292284341, 10373962258, 10454926230, 10535176308, 10614712532, 10693534930, 10771643517, 10849038292, 10925719244, 11001686348,
  11076939560, 11151478823, 11225304063, 11298415187, 11370812088, 11442494637, 11513462690, 11583716080, 11653254621, 11722078106,
  11790186306, 11857578970, 11924255822, 11990216562, 12055460864, 12119988376, 12183798719, 12246891484, 12309266233, 12370922499,
  12431859781, 12492077546, 12551575224, 12610352208, 12668407855, 12725741479, 12782352354, 12838239709, 12893402726, 12947840540,
  13001552234, 13054536837, 13106793321, 13158320597, 13209117510, 13259182839, 13308515287, 13357113480, 13404975959, 13452101172,
  13498487468, 13544133087, 13589036146, 13633194629, 13676606366, 13719269013, 13761180016, 13802341497, 13842755624, 13882424445,
  13921349847, 13959533762, 13996978086, 14033685398, 14069656916, 14104894467, 14139399840, 14173174787, 14206221023, 14238540226,
  14270134035, 14301004053, 14331151800, 14360578803, 14389286553, 14417276503, 14444550067, 14471108621, 14496953457, 14522085876,
  14546507140, 14570218474, 14593221063, 14615516003, 14637104404, 14657987334, 14678165823, 14697640861, 14716413399, 14734484347,
  14751854576, 14768524862, 14784495995, 14799768724, 14814343756, 14828221757, 14841403351, 14853889795, 14865682862, 14876782916,
  14887190393, 14896905570, 14905928678, 14914260024, 14921899748, 14928847945, 14935105395, 14940672094, 14945547990, 14949732983,
  14953226925, 14956029618, 14958140814, 14959560347, 14960287866, 14960322967, 14959665194, 14958314176, 14956269346, 14953530082,
  14950095850, 14945965912, 14941139914, 14935617144, 14929396679, 14922477533, 14914858658, 14906538938, 14897517354, 14887792655,
  14877363522, 14866228564, 14854386318, 14841835418, 14828574247, 14814601111, 14799914233, 14784512019, 14768392661, 14751553863,
  14733993659, 14715709894, 14696700144, 14676962202, 14656493417, 14635291429, 14613353325, 14590676376, 14567257655, 14543094095,
  14518182532, 14492519638, 14466101916, 14438925750, 14410987369, 14382282845, 14352808095, 14322558820, 14291530724, 14259719117,
  14227119101, 14193725558, 14159533133, 14124536219, 14088728947, 14052105157, 14014658387, 13976381846, 13937268476, 13897310720,
  13856500605, 13814829703, 13772289085, 13728869270, 13684560170, 13639351017, 13593230312, 13546185639, 13498203590, 13449269615,
  13399367818, 13348480712, 13296588856, 13243670405, 13189700450, 13134649293, 13079122488, 13023127957, 12966652321, 12909676595,
  12852208722, 12794245820, 12735878585, 12676932716, 12617488500, 12557542924, 12497092936, 12436135440, 12374667299, 12312685330,
  12250186308, 12187161057, 12123612165, 12059536263, 11994929935, 11929789713, 11864112077, 11797887266, 11731117852, 11663800153,
  11595930445, 11527504918, 11458513251, 11388958003, 11318835210, 11248140816, 11176870713, 11105020726, 11032586612, 10959564054,
  10885941738, 10811722138, 10736900715, 10661472850, 10585433843, 10508778913, 10431590966, 10353938380, 10275639817, 10196704889,
  10117113316, 10036859599, 9955953525, 9874374006, 9792115249, 9709266370, 9625726177, 9541488489, 9456547030, 9370895362,
  9284526930, 9197435056, 9109630038, 9021087714, 8931800962, 8841762466, 8750982780, 8659436225, 8567115011, 8474029846,
  8380153792, 8285536041, 8190129735, 8093906619, 7996857687, 7898973661, 7800245045, 7700682949, 7600256462, 7498955302,
  7396768929, 7293686462, 7189719213, 7084833167, 6979016469, 6872256930, 6764576292, 6655945405, 6546298886, 6435677283,
  6324054124, 6211392294, 6097717652, 5982970038, 5867184876, 5750287771, 5632299923, 5513192541, 5392944803, 5271540798,
  5148956253, 5025165691, 4900150214, 4773886188, 4646349114, 4517515267, 4387352336, 4255856285, 4122971783, 3988667001,
  3852908380, 3715660187, 3576884228, 3436540722, 3294586114, 3150974979, 3005657978, 2858593665, 2709710176, 2558945712,
  2406233246, 2251499255, 2094663050, 1935636205, 1774320160, 1610609353, 1444372691, 1275469208, 1103736801, 928985886,
  750993941, 569489306, 384140202, 194526164, 0]

private def eVec130 : List Nat :=
[0, 12641550, 25213073, 37714100, 50144167, 62502817, 74789599, 87004067, 99145783, 111214314,
  123209232, 135130118, 146976556, 158748137, 170444458, 182065122, 193609738, 205077921, 216469294, 227783494,
  239020166, 250178965, 261259557, 272261617, 283184829, 294028888, 304793498, 315478370, 326083227, 336607801,
  347051830, 357415063, 367697258, 377898181, 388017604, 398055312, 408011094, 417884749, 427676083, 437384911,
  447011056, 456554346, 466014620, 475391721, 484685502, 493895822, 503022547, 512065550, 521024713, 529899920,
  538691067, 547398054, 556020787, 564559179, 573013150, 581382626, 589667539, 597867826, 605983431, 614014304,
  621960401, 629821683, 637598117, 645289675, 652896335, 660418080, 667854898, 675206784, 682473735, 689655757,
  696752857, 703765049, 710692353, 717534790, 724292390, 730965184, 737553209, 744056508, 750475125, 756809111,
  763058521, 769223412, 775303849, 781299896, 787211626, 793039112, 798782434, 804441672, 810016914, 815508248,
  820915768, 826239571, 831479757, 836636428, 841709694, 846699662, 851606448, 856430167, 861170940, 865828889,
  870404140, 874896822, 879307066, 883635008, 887880785, 892044537, 896126406, 900126539, 904045083, 907882189,
  911638011, 915312704, 918906425, 922419337, 925851600, 929203381, 932474847, 935666166, 938777512, 941809057,
  944760977, 947633450, 950426655, 953140776, 955775994, 958332496, 960810469, 963210102, 965531585, 967775111,
  969940875, 972029072, 974039899, 975973555, 977830242, 979610160, 981313513, 982940506, 984491345, 985966237,
  987365392, 988689020, 989937331, 991110538, 992208856, 993232498, 994181682, 995056980, 995858959, 996588185,
  997245217, 997830610, 998344915, 998788679, 999162445, 999466751, 999702131, 999869116, 999968231, 1000000000,
  999964939, 999863564, 999696383, 999463904, 999166628, 998805054, 998379677, 997890987, 997339471, 996725614,
  996049893, 995312785, 994514763, 993656295, 992737845, 991759876, 990722845, 989627206, 988473411, 987261906,
  985993135, 984667540, 983285557, 981847619, 980354158, 978805600, 977202370, 975544887, 973833570, 972068831,
  970251083, 968380733, 966458185, 964483842, 962458100, 960381357, 958254004, 956076430, 953849023, 951572164,
  949246235, 946871613, 944448672, 941977785, 939459320, 936893643, 934281117, 931622102, 928916957, 926166036,
  923369691, 920528272, 917642125, 914711594, 911737022, 908718745, 905657102, 902552425, 899405045, 896215291,
  892983489, 889709962, 886395031, 883039015, 879642230, 876204989, 872727604, 869210383, 865653633, 862057658,
  858422759, 854749236, 851037387, 847287505, 843499884, 839674814, 835812582, 831913475, 827977777, 824005768,
  819997729, 815953936, 811874664, 807760187, 803610774, 799426695, 795208217, 790955604, 786669119, 782349022,
  777995571, 773609024, 769189635, 764737656, 760253339, 755736931, 751188681, 746608832, 741997628, 737355310,
  732682117, 727978287, 723244056, 718479658, 713685323, 708861284, 704007768, 699125001, 694213210, 689272617,
  684303444, 679305910, 674280234, 669226633, 664145320, 659036510, 653927700, 648818890, 643710080, 638601270,
  633492460, 628383650, 623274840, 618166030, 613057220, 607948410, 602839600, 597730790, 592621980, 587513170,
  582404360, 577295550, 572186740, 567077930, 561969120, 556860310, 551751500, 546642690, 541533880, 536425070,
  531316260, 526207450, 521098640, 515989830, 510881020, 505772210, 500663400, 495554590, 490445780, 485336970,
  480228160, 475119350, 470010540, 464901730, 459792920, 454684110, 449575300, 444466490, 439357680, 434248870,
  429140060, 424031250, 418922440, 413813630, 408704820, 403596010, 398487200, 393378390, 388269580, 383160770,
  378051960, 372943150, 367834340, 362725530, 357616720, 352507910, 347399100, 342290290, 337181480, 332072670,
  326963860, 321855050, 316746240, 311637430, 306528620, 301419810, 296311000, 291202190, 286093380, 280984570,
  275875760, 270766950, 265658140, 260549330, 255440520, 250331710, 245222900, 240114090, 235005280, 229896470,
  224787660, 219678850, 214570040, 209461230, 204352420, 199243610, 194134800, 189025990, 183917180, 178808370,
  173699560, 168590750, 163481940, 158373130, 153264320, 148155510, 143046700, 137937890, 132829080, 127720270,
  122611460, 117502650, 112393840, 107285030, 102176220, 97067409, 91958598, 86849787, 81740976, 76632165,
  71523354, 66414543, 61305732, 56196921, 51088110, 45979299, 40870488, 35761677, 30652866, 25544055,
  20435244, 15326433, 10217622, 5108811, 0]

private def u130 : List Nat :=
[0, 146420019, 292121303, 437103781, 581367372, 724911989, 867737535, 1009843903, 1151230977, 1291898631,
  1431846728, 1571075119, 1709583642, 1847372123, 1984440374, 2120788190, 2256415351, 2391321618, 2525506771, 2658970609,
  2791712947, 2923733616, 3055032464, 3185609354, 3315464170, 3444596807, 3573007174, 3700695195, 3827660808, 3953903964,
  4079424628, 4204222778, 4328298404, 4451651508, 4574282103, 4696190215, 4817375879, 4937839143, 5057580063, 5176598705,
  5294895145, 5412469469, 5529321770, 5645452150, 5760860719, 5875547594, 5989512900, 6102756769, 6215279340, 6327080756,
  6438161169, 6548520734, 6658159612, 6767077969, 6875275975, 6982753805, 7089511636, 7195549650, 7300868036, 7405466997,
  7509346735, 7612507456, 7714949365, 7816672668, 7917677571, 8017964281, 8117533002, 8216383944, 8314517315, 8411933321,
  8508632165, 8604614048, 8699879168, 8794427720, 8888259895, 8981375880, 9073775858, 9165460007, 9256428501, 9346681508,
  9436219190, 9525041703, 9613149197, 9700541818, 9787219706, 9873182991, 9958431796, 10042966234, 10126786409, 10209892417,
  10292284342, 10373962259, 10454926231, 10535176309, 10614712533, 10693534931, 10771643518, 10849038293, 10925719245, 11001686349,
  11076939561, 11151478824, 11225304064, 11298415188, 11370812089, 11442494638, 11513462691, 11583716081, 11653254622, 11722078107,
  11790186307, 11857578971, 11924255823, 11990216563, 12055460865, 12119988377, 12183798720, 12246891485, 12309266234, 12370922500,
  12431859782, 12492077547, 12551575225, 12610352209, 12668407856, 12725741480, 12782352355, 12838239710, 12893402727, 12947840541,
  13001552235, 13054536838, 13106793322, 13158320598, 13209117511, 13259182840, 13308515288, 13357113481, 13404975960, 13452101173,
  13498487469, 13544133088, 13589036147, 13633194630, 13676606367, 13719269014, 13761180017, 13802341498, 13842755625, 13882424446,
  13921349848, 13959533763, 13996978087, 14033685399, 14069656917, 14104894468, 14139399841, 14173174788, 14206221024, 14238540227,
  14270134036, 14301004054, 14331151801, 14360578804, 14389286554, 14417276504, 14444550068, 14471108622, 14496953458, 14522085877,
  14546507141, 14570218475, 14593221064, 14615516004, 14637104405, 14657987335, 14678165824, 14697640862, 14716413400, 14734484348,
  14751854577, 14768524863, 14784495996, 14799768725, 14814343757, 14828221758, 14841403352, 14853889796, 14865682863, 14876782917,
  14887190394, 14896905571, 14905928679, 14914260025, 14921899749, 14928847946, 14935105396, 14940672095, 14945547991, 14949732984,
  14953226926, 14956029619, 14958140815, 14959560348, 14960287867, 14960322968, 14959665195, 14958314177, 14956269347, 14953530083,
  14950095851, 14945965913, 14941139915, 14935617145, 14929396680, 14922477534, 14914858659, 14906538939, 14897517355, 14887792656,
  14877363523, 14866228565, 14854386319, 14841835419, 14828574248, 14814601112, 14799914234, 14784512020, 14768392662, 14751553864,
  14733993660, 14715709895, 14696700145, 14676962203, 14656493418, 14635291430, 14613353326, 14590676377, 14567257656, 14543094096,
  14518182533, 14492519639, 14466101917, 14438925751, 14410987370, 14382282846, 14352808096, 14322558821, 14291530725, 14259719118,
  14227119102, 14193725559, 14159533134, 14124536220, 14088728948, 14052105158, 14014658388, 13976381847, 13937268477, 13897310721,
  13856500606, 13814829704, 13772289086, 13728869271, 13684560171, 13639351018, 13593230313, 13546185640, 13498203591, 13449269616,
  13399367819, 13348480713, 13296588857, 13243670406, 13189700451, 13134649294, 13079122489, 13023127958, 12966652322, 12909676596,
  12852208723, 12794245821, 12735878586, 12676932717, 12617488501, 12557542925, 12497092937, 12436135441, 12374667300, 12312685331,
  12250186309, 12187161058, 12123612166, 12059536264, 11994929936, 11929789714, 11864112078, 11797887267, 11731117853, 11663800154,
  11595930446, 11527504919, 11458513252, 11388958004, 11318835211, 11248140817, 11176870714, 11105020727, 11032586613, 10959564055,
  10885941739, 10811722139, 10736900716, 10661472851, 10585433844, 10508778914, 10431590967, 10353938381, 10275639818, 10196704890,
  10117113317, 10036859600, 9955953526, 9874374007, 9792115250, 9709266371, 9625726178, 9541488490, 9456547031, 9370895363,
  9284526931, 9197435057, 9109630039, 9021087715, 8931800963, 8841762467, 8750982781, 8659436226, 8567115012, 8474029847,
  8380153793, 8285536042, 8190129736, 8093906620, 7996857688, 7898973662, 7800245046, 7700682950, 7600256463, 7498955303,
  7396768930, 7293686463, 7189719214, 7084833168, 6979016470, 6872256931, 6764576293, 6655945406, 6546298887, 6435677284,
  6324054125, 6211392295, 6097717653, 5982970039, 5867184877, 5750287772, 5632299924, 5513192542, 5392944804, 5271540799,
  5148956254, 5025165692, 4900150215, 4773886189, 4646349115, 4517515268, 4387352337, 4255856286, 4122971784, 3988667002,
  3852908381, 3715660188, 3576884229, 3436540723, 3294586115, 3150974980, 3005657979, 2858593666, 2709710177, 2558945713,
  2406233247, 2251499256, 2094663051, 1935636206, 1774320161, 1610609354, 1444372692, 1275469209, 1103736802, 928985887,
  750993942, 569489307, 384140203, 194526165, 0]

private def c172_m0 : List Nat :=
[0, 121470512, 242354050, 362650579, 482360055, 601482425, 720017629, 837965598, 955326252, 1072099503,
  1188285253, 1303883395, 1418893810, 1533316370, 1647150936, 1760397359, 1873055478, 1985125119, 2096606097, 2207498213,
  2317801258, 2427515007, 2536639223, 2645173654, 2753118035, 2860472085, 2967235507, 3073407990, 3178989206, 3283978810,
  3388376439, 3492181712, 3595394230, 3698013575, 3800039307, 3901470969, 4002308080, 4102550138, 4202196616, 4301246965,
  4399700610, 4497556949, 4594815354, 4691475167, 4787535701, 4882996238, 4977856026, 5072114280, 5165770178, 5258822859,
  5351271421, 5443114920, 5534352365, 5624982715, 5715004877, 5804417701, 5893219976, 5981410421, 6068987683, 6155950324,
  6242296816, 6328025522, 6413134677, 6497625649, 6581499787, 6664758422, 6747402869, 6829434781, 6910855961, 6991667653,
  7071871082, 7151467431, 7230457890, 7308843633, 7386625813, 7463805569, 7540383993, 7616362188, 7691741237, 7766522207,
  7840706146, 7914294057, 7987286901, 8059685672, 8131491402, 8202704995, 8273327311, 8343359301, 8412801870, 8481655933,
  8549922526, 8617602470, 8684696541, 8751205524, 8817130243, 8882471446, 8947229862, 9011406203, 9075001161, 9138015411,
  9200449637, 9262304505, 9323580632, 9384278616, 9444399067, 9503942575, 9562909773, 9621301212, 9679117331, 9736358611,
  9793025514, 9849119027, 9904639118, 9959586220, 10013960748, 10067763096, 10120993639, 10173652729, 10225740700, 10277257863,
  10328204476, 10378580809, 10428387111, 10477623611, 10526290515, 10574388007, 10621916215, 10668875280, 10715265321, 10761086434,
  10806338693, 10851022112, 10895136719, 10938682518, 10981659491, 11024067595, 11065906764, 11107176907, 11147877908, 11188009586,
  11227571777, 11266564290, 11304986908, 11342839389, 11380121463, 11416833346, 11452975648, 11488547922, 11523549779, 11557980716,
  11591840199, 11625127754, 11657842788, 11689984678, 11721553322, 11752548030, 11782968081, 11812812721, 11842081163, 11870772586,
  11898886136, 11926421022, 11953376319, 11979751065, 12005544261, 12030754976, 12055382133, 12079424618, 12102881385, 12125751237,
  12148033270, 12169726314, 12190829039, 12211340073, 12231257996, 12250581342, 12269308717, 12287438557, 12304969246, 12321899116,
  12338226446, 12353949590, 12369066714, 12383575926, 12397475273, 12410762941, 12423436957, 12435494978, 12446934911, 12457754521,
  12467951369, 12477523183, 12486467352, 12494781487, 12502462780, 12509508562, 12515916012, 12521682205, 12526804140, 12531278692,
  12535102605, 12538272534, 12540785013, 12542636456, 12543823158, 12544341248, 12544186853, 12543355802, 12541843762, 12539646229,
  12536758518, 12533175749, 12528892838, 12523904476, 12518205121, 12511788977, 12504650037, 12496781913, 12488177893, 12478830913,
  12468733522, 12457877841, 12446255521, 12433857688, 12420674903, 12406697016, 12391913114, 12376311400, 12359879038, 12342601964,
  12324464604, 12305449525, 12285536909, 12264702915, 12243484557, 12221880129, 12199887900, 12177506130, 12154794658, 12131780730,
  12108369925, 12084560440, 12060346186, 12035729588, 12010708787, 11985281903, 11959447035, 11933197876, 11906536877, 11879462077,
  11851971495, 11824063129, 11795730433, 11766966778, 11737779206, 11708174844, 11678133081, 11647647058, 11616733322, 11585384982,
  11553604577, 11521413796, 11488776864, 11455686637, 11422145607, 11388161201, 11353721214, 11318823216, 11283464739, 11247643305,
  11211356394, 11174606561, 11137391256, 11099702726, 11061538315, 11022900611, 10983786926, 10944205179, 10904141989, 10863578368,
  10822522256, 10780970768, 10739014598, 10696479442, 10653445583, 10609910006, 10565869656, 10521321434, 10476262199, 10430688766,
  10384597906, 10337980440, 10290838953, 10243170073, 10194970379, 10146236401, 10096964615, 10047145255, 9996780891, 9945867837,
  9894402364, 9842380659, 9789792397, 9736640133, 9682919898, 9628627633, 9573759225, 9518310494, 9462277192, 9405654999,
  9348432596, 9290612451, 9232190021, 9173160682, 9113519729, 9053262375, 8992471521, 8931215540, 8869313088, 8806773771,
  8743577304, 8679718181, 8615206184, 8550020217, 8484154481, 8417698086, 8350549833, 8282703534, 8214152906, 8144891504,
  8074912765, 8004210004, 7932793510, 7860639113, 7787739683, 7714087894, 7639694293, 7564533191, 7488596788, 7411895783,
  7334403228, 7256168305, 7177144145, 7097302481, 7016634296, 6935130302, 6852780989, 6769597455, 6685548776, 6600624657,
  6514814543, 6428107540, 6340514944, 6252002725, 6162559011, 6072171596, 5980862205, 5888601670, 5795324588, 5701071488,
  5605815877, 5509520618, 5412211548, 5313828483, 5214406822, 5113872143, 5012245620, 4909498432, 4805609726, 4700563559,
  4594335625, 4486900409, 4378238976, 4268327651, 4157141892, 4044657927, 3930843396, 3815694210, 3699154982, 3581193821,
  3461777103, 3340869022, 3218431306, 3094424089, 2968803724, 2841524683, 2712537515, 2581800647, 2449242075, 2314799843,
  2178406743, 2039989049, 1899465835, 1756748400, 1611737857, 1464328256, 1314388024, 1161775599, 1006328112, 847854953,
  686132170, 520885953, 351780942, 178389509, 0]

private def c172_out : List Nat :=
[0, 121470428, 242353883, 362650329, 482359722, 601482010, 720017133, 837965021, 955325595, 1072098766,
  1188284437, 1303882501, 1418892839, 1533315322, 1647149812, 1760396160, 1873054204, 1985123771, 2096604675, 2207496718,
  2317799690, 2427513367, 2536637512, 2645171873, 2753116184, 2860470165, 2967233519, 3073405935, 3178987084, 3283976621,
  3388374184, 3492179392, 3595391846, 3698011127, 3800036796, 3901468395, 4002305444, 4102547440, 4202193858, 4301244147,
  4399697733, 4497554014, 4594812361, 4691472117, 4787532594, 4882993075, 4977852808, 5072111008, 5165766852, 5258819480,
  5351267990, 5443111437, 5534348830, 5624979129, 5715001241, 5804414016, 5893216242, 5981406639, 6068983853, 6155946448,
  6242292894, 6328021555, 6413130665, 6497621593, 6581495687, 6664754280, 6747398685, 6829430556, 6910851695, 6991663346,
  7071866735, 7151463045, 7230453466, 7308839171, 7386621314, 7463801033, 7540379422, 7616357582, 7691736597, 7766517533,
  7840701438, 7914289317, 7987282129, 8059680869, 8131486568, 8202700130, 8273322416, 8343354376, 8412796916, 8481650951,
  8549917516, 8617597433, 8684691477, 8751200434, 8817125127, 8882466305, 8947224697, 9011401014, 9074995949, 9138010176,
  9200444379, 9262299225, 9323575331, 9384273294, 9444393724, 9503937212, 9562904391, 9621295812, 9679111913, 9736353176,
  9793020062, 9849113559, 9904633633, 9959580720, 10013955233, 10067757567, 10120988095, 10173647171, 10225735128, 10277252278,
  10328198878, 10378575199, 10428381490, 10477617979, 10526284872, 10574382354, 10621910553, 10668869609, 10715259641, 10761080746,
  10806332998, 10851016410, 10895131010, 10938676803, 10981653770, 11024061869, 11065901033, 11107171171, 11147872168, 11188003843,
  11227566030, 11266558540, 11304981155, 11342833633, 11380115705, 11416827586, 11452969887, 11488542160, 11523544017, 11557974954,
  11591834437, 11625121993, 11657837029, 11689978921, 11721547567, 11752542278, 11782962332, 11812806975, 11842075420, 11870766847,
  11898880401, 11926415292, 11953370594, 11979745346, 12005538548, 12030749269, 12055376433, 12079418925, 12102875699, 12125745559,
  12148027600, 12169720652, 12190823386, 12211334429, 12231252361, 12250575717, 12269303102, 12287432952, 12304963651, 12321893532,
  12338220873, 12353944028, 12369061164, 12383570388, 12397469748, 12410757430, 12423431459, 12435489494, 12446929441, 12457749065,
  12467945928, 12477517757, 12486461941, 12494776091, 12502457399, 12509503197, 12515910664, 12521676874, 12526798826, 12531273395,
  12535097326, 12538267273, 12540779771, 12542631232, 12543817953, 12544336062, 12544181687, 12543350656, 12541838636, 12539641124,
  12536753434, 12533170686, 12528887796, 12523899455, 12518200122, 12511784000, 12504645083, 12496776982, 12488172985, 12478826028,
  12468728660, 12457873002, 12446250706, 12433852897, 12420670136, 12406692274, 12391908397, 12376306708, 12359874371, 12342597323,
  12324459989, 12305444936, 12285532346, 12264698379, 12243480047, 12221875646, 12199883444, 12177501701, 12154790256, 12131776354,
  12108365575, 12084556116, 12060341888, 12035725317, 12010704543, 11985277685, 11959442844, 11933193711, 11906532738, 11879457965,
  11851967409, 11824059069, 11795726400, 11766962771, 11737775226, 11708170891, 11678129154, 11647643157, 11616729448, 11585381134,
  11553600755, 11521410001, 11488773096, 11455682896, 11422141893, 11388157514, 11353717554, 11318819583, 11283461132, 11247639725,
  11211352841, 11174603034, 11137387756, 11099699253, 11061534869, 11022897192, 10983783533, 10944201813, 10904138649, 10863575055,
  10822518969, 10780967508, 10739011364, 10696476234, 10653442401, 10609906851, 10565866527, 10521318332, 10476259124, 10430685718,
  10384594885, 10337977446, 10290835985, 10243167131, 10194967464, 10146233512, 10096961752, 10047142419, 9996778081, 9945865053,
  9894399606, 9842377928, 9789789692, 9736637454, 9682917245, 9628625006, 9573756624, 9518307919, 9462274644, 9405652478,
  9348430101, 9290609982, 9232187578, 9173158266, 9113517340, 9053260013, 8992469186, 8931213232, 8869310806, 8806771515,
  8743575075, 8679715979, 8615204008, 8550018068, 8484152359, 8417695991, 8350547765, 8282701493, 8214150892, 8144889517,
  8074910805, 8004208070, 7932791603, 7860637232, 7787737828, 7714086066, 7639692492, 7564531416, 7488595040, 7411894061,
  7334401532, 7256166636, 7177142502, 7097300865, 7016632707, 6935128739, 6852779453, 6769595946, 6685547293, 6600623200,
  6514813113, 6428106136, 6340513566, 6252001373, 6162557685, 6072170297, 5980860933, 5888600424, 5795323369, 5701070296,
  5605814711, 5509519479, 5412210436, 5313827397, 5214405762, 5113871109, 5012244612, 4909497450, 4805608770, 4700562630,
  4594334722, 4486899533, 4378238127, 4268326829, 4157141096, 4044657158, 3930842654, 3815693495, 3699154293, 3581193158,
  3461776466, 3340868411, 3218430721, 3094423531, 2968803193, 2841524179, 2712537037, 2581800195, 2449241650, 2314799444,
  2178406371, 2039988703, 1899465516, 1756748107, 1611737591, 1464328016, 1314387811, 1161775413, 1006327952, 847854820,
  686132063, 520885873, 351780889, 178389483, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 404 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 274 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 76139541 76729770 1000000 tailC_130_1024 274 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 161173842603 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    161173842603 * 590229 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 404, (runPrimalTours 404 130 1024 60 (gsInitList180 404)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 404) (b := 130) (epsP := 1024) (s_sub_b := 274) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 76139541) (bp := 76729770) (p := 590229) (q := 1000000)
    (D := 1000000000) (A := 161173842603) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 404 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 232) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 404 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 232) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 404 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 404 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 404 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 404 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 404 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 404 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 404 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 404 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 121470426 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 404 W14_D_FIN W14_EPS_172 (runCone 404 w14OuterCone c172_out) = 121470426 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 121470426 D24 (373414 * 373414) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 404 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 404 404 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 404 404 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 404, (gsSchedUQ24_180 404 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 404 w14OuterStages = (runPrimalTours 404 172 W14_EPS_172 18 (runPrimalTours 404 130 W14_EPS_PRE 60 (gsInitList180 404))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 404 w14OuterStages = (runPrimalTours 404 172 44000 18 (runPrimalTours 404 130 1024 60 (gsInitList180 404))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 404 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 404) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 404) (le_refl 404)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 404) (le_refl 404)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 121470426 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 404 W14_D_FIN W14_EPS_172
            (runCone 404 w14OuterCone (gsSchedUQ24_180 404 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 404 W14_D_FIN W14_EPS_172 (runCone 404 w14OuterCone c172_out) := hmono_n
      _ = 121470426 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((121470426 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((373414 * 373414 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
