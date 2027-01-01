import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 462` Hermite Multiplier (`gamma = 614723 / 10000 = 61.472300`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `138196831` (`gamma_exact = 61.472290 <= 61.472300`).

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
def W14_GAMMA_NUM : Nat := 614723
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 23 W14_EPS_172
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
[0, 1164434368, 2323816960, 3478147776, 4627426816, 5771654080, 6910829568, 8044953280, 9174025216, 10298045376,
  11417013760, 12530930368, 13639795200, 14743608256, 15842369536, 16936079040, 18024736768, 19108342720, 20186896896, 21260399296,
  22328849920, 23392248768, 24450595840, 25503891136, 26552134656, 27595326400, 28633466368, 29666554560, 30694590976, 31717575616,
  32735508480, 33748389568, 34756218880, 35758996416, 36756722176, 37749396160, 38737018368, 39719588800, 40697107456, 41669574336,
  42636989440, 43599352768, 44556664320, 45508924096, 46456132096, 47398288320, 48335392768, 49267445440, 50194446336, 51116395456,
  52033292800, 52945138368, 53851932160, 54753674176, 55650364416, 56542002880, 57428589568, 58310124480, 59186607616, 60058038976,
  60924418560, 61785746368, 62642022400, 63493246656, 64339419136, 65180539840, 66016608768, 66847625920, 67673591296, 68494504896,
  69310366720, 70121176768, 70926935040, 71727641536, 72523296256, 73313899200, 74099450368, 74879949760, 75655397376, 76425793216,
  77191137280, 77951429568, 78706670080, 79456858816, 80201995776, 80942080960, 81677114368, 82407096000, 83132025856, 83851903936,
  84566730240, 85276504768, 85981227520, 86680898496, 87375517696, 88065085120, 88749600768, 89429064640, 90103476736, 90772837056,
  91437145600, 92096402368, 92750607360, 93399760576, 94043862016, 94682911680, 95316909568, 95945855680, 96569750016, 97188592576,
  97802383360, 98411122368, 99014809600, 99613445056, 100207028736, 100795560640, 101379040768, 101957469120, 102530845696, 103099170496,
  103662443520, 104220664768, 104773834240, 105321951936, 105865017856, 106403032000, 106935994368, 107463904960, 107986763776, 108504570816,
  109017326080, 109525029568, 110027681280, 110525281216, 111017829376, 111505325760, 111987770368, 112465163200, 112937504256, 113404793536,
  113867031040, 114324216768, 114776350720, 115223432896, 115665463296, 116102441920, 116534368768, 116961243840, 117383067136, 117799838656,
  118211558400, 118618226368, 119019842560, 119416406976, 119807919616, 120194380480, 120575789568, 120952146880, 121323452416, 121689706176,
  122050908160, 122407058368, 122758156800, 123104203456, 123445198336, 123781141440, 124112032768, 124437872320, 124758660096, 125074396096,
  125385080320, 125690712768, 125991293440, 126286822336, 126577299456, 126862724800, 127143098368, 127418420160, 127688690176, 127953908416,
  128214074880, 128469189568, 128719252480, 128964263616, 129204222976, 129439130560, 129668986368, 129893790400, 130113542656, 130328243136,
  130537891840, 130742488768, 130942033920, 131136527296, 131325968896, 131510358720, 131689696768, 131863983040, 132033217536, 132197400256,
  132356531200, 132510610368, 132659637760, 132803613376, 132942537216, 133076409280, 133205229568, 133328998080, 133447714816, 133561379776,
  133669992960, 133773554368, 133872064000, 133965521856, 134053927936, 134137282240, 134215584768, 134288835520, 134357034496, 134420181696,
  134478277120, 134531320768, 134579312640, 134622252736, 134660141056, 134692977600, 134720762368, 134743495360, 134761176576, 134773806016,
  134781383680, 134783909568, 134781383680, 134773806016, 134761176576, 134743495360, 134720762368, 134692977600, 134660141056, 134622252736,
  134579312640, 134531320768, 134478277120, 134420181696, 134357034496, 134288835520, 134215584768, 134137282240, 134053927936, 133965521856,
  133872064000, 133773554368, 133669992960, 133561379776, 133447714816, 133328998080, 133205229568, 133076409280, 132942537216, 132803613376,
  132659637760, 132510610368, 132356531200, 132197400256, 132033217536, 131863983040, 131689696768, 131510358720, 131325968896, 131136527296,
  130942033920, 130742488768, 130537891840, 130328243136, 130113542656, 129893790400, 129668986368, 129439130560, 129204222976, 128964263616,
  128719252480, 128469189568, 128214074880, 127953908416, 127688690176, 127418420160, 127143098368, 126862724800, 126577299456, 126286822336,
  125991293440, 125690712768, 125385080320, 125074396096, 124758660096, 124437872320, 124112032768, 123781141440, 123445198336, 123104203456,
  122758156800, 122407058368, 122050908160, 121689706176, 121323452416, 120952146880, 120575789568, 120194380480, 119807919616, 119416406976,
  119019842560, 118618226368, 118211558400, 117799838656, 117383067136, 116961243840, 116534368768, 116102441920, 115665463296, 115223432896,
  114776350720, 114324216768, 113867031040, 113404793536, 112937504256, 112465163200, 111987770368, 111505325760, 111017829376, 110525281216,
  110027681280, 109525029568, 109017326080, 108504570816, 107986763776, 107463904960, 106935994368, 106403032000, 105865017856, 105321951936,
  104773834240, 104220664768, 103662443520, 103099170496, 102530845696, 101957469120, 101379040768, 100795560640, 100207028736, 99613445056,
  99014809600, 98411122368, 97802383360, 97188592576, 96569750016, 95945855680, 95316909568, 94682911680, 94043862016, 93399760576,
  92750607360, 92096402368, 91437145600, 90772837056, 90103476736, 89429064640, 88749600768, 88065085120, 87375517696, 86680898496,
  85981227520, 85276504768, 84566730240, 83851903936, 83132025856, 82407096000, 81677114368, 80942080960, 80201995776, 79456858816,
  78706670080, 77951429568, 77191137280, 76425793216, 75655397376, 74879949760, 74099450368, 73313899200, 72523296256, 71727641536,
  70926935040, 70121176768, 69310366720, 68494504896, 67673591296, 66847625920, 66016608768, 65180539840, 64339419136, 63493246656,
  62642022400, 61785746368, 60924418560, 60058038976, 59186607616, 58310124480, 57428589568, 56542002880, 55650364416, 54753674176,
  53851932160, 52945138368, 52033292800, 51116395456, 50194446336, 49267445440, 48335392768, 47398288320, 46456132096, 45508924096,
  44556664320, 43599352768, 42636989440, 41669574336, 40697107456, 39719588800, 38737018368, 37749396160, 36756722176, 35758996416,
  34756218880, 33748389568, 32735508480, 31717575616, 30694590976, 29666554560, 28633466368, 27595326400, 26552134656, 25503891136,
  24450595840, 23392248768, 22328849920, 21260399296, 20186896896, 19108342720, 18024736768, 16936079040, 15842369536, 14743608256,
  13639795200, 12530930368, 11417013760, 10298045376, 9174025216, 8044953280, 6910829568, 5771654080, 4627426816, 3478147776,
  2323816960, 1164434368, 0]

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
[0, 167071150, 333422563, 499054266, 663966285, 828158649, 991631387, 1154384530, 1316418110, 1477732159,
  1638326710, 1798201798, 1957357458, 2115793727, 2273510641, 2430508238, 2586786556, 2742345633, 2897185509, 3051306222,
  3204707813, 3357390321, 3509353786, 3660598248, 3811123747, 3960930323, 4110018015, 4258386862, 4406036902, 4552968173,
  4699180712, 4844674556, 4989449739, 5133506296, 5276844259, 5419463661, 5561364531, 5702546897, 5843010786, 5982756223,
  6121783230, 6260091827, 6397682031, 6534553858, 6670707320, 6806142426, 6940859183, 7074857592, 7208137653, 7340699361,
  7472542707, 7603667677, 7734074254, 7863762415, 7992732133, 8120983374, 8248516099, 8375330264, 8501425818, 8626802703,
  8751460854, 8875400198, 8998620656, 9121122140, 9242904552, 9363967787, 9484311728, 9603936249, 9722841213, 9841026471,
  9958491861, 10075237209, 10191262326, 10306567009, 10421151037, 10535014171, 10648156191, 10760576896, 10872276101, 10983253637,
  11093509352, 11203043109, 11311854792, 11419944296, 11527311530, 11633956418, 11739878898, 11845078921, 11949556452, 12053311469,
  12156343962, 12258653932, 12360241394, 12461106373, 12561248904, 12660669034, 12759366820, 12857342329, 12954595636, 13051126826,
  13146935993, 13242023240, 13336388675, 13430032417, 13522954590, 13615155326, 13706634763, 13797393046, 13887430326, 13976746758,
  14065342503, 14153217727, 14240372600, 14326807296, 14412521994, 14497516875, 14581792128, 14665347956, 14748184561, 14830302149,
  14911700925, 14992381095, 15072342865, 15151586441, 15230112029, 15307919838, 15385010076, 15461382949, 15537038660, 15611977410,
  15686199397, 15759704815, 15832493856, 15904566708, 15975923553, 16046564569, 16116489930, 16185699804, 16254194353, 16321973733,
  16389038094, 16455387582, 16521022336, 16585942488, 16650148160, 16713639465, 16776416507, 16838479382, 16899828174, 16960462958,
  17020383797, 17079590742, 17138083833, 17195863098, 17252928551, 17309280193, 17364918012, 17419841983, 17474052062, 17527548192,
  17580330298, 17632398289, 17683752056, 17734391472, 17784316392, 17833526649, 17882022057, 17929802409, 17976867476, 18023217007,
  18068850726, 18113768333, 18157969502, 18201453881, 18244221090, 18286270722, 18327602338, 18368215471, 18408109620, 18447284251,
  18485738795, 18523472646, 18560485160, 18596775651, 18632343393, 18667187614, 18701307498, 18734702179, 18767370740, 18799312210,
  18830525561, 18861009703, 18890763483, 18919785678, 18948074993, 18975630053, 19002449398, 19028531478, 19053874641, 19078477126,
  19102337052, 19125452402, 19147821006, 19169440520, 19190308389, 19210426737, 19229797731, 19248423419, 19266305687, 19283446469,
  19299847660, 19315511839, 19330440224, 19344634642, 19358096882, 19370828696, 19382831799, 19394107868, 19404658544, 19414485429,
  19423590042, 19431973912, 19439638529, 19446585345, 19452815775, 19458331196, 19463132899, 19467222185, 19470600316, 19473268516,
  19475227971, 19476479778, 19477025045, 19476864842, 19476000198, 19474432103, 19472161508, 19469189323, 19465516419, 19461143572,
  19456071572, 19450301168, 19443833067, 19436667935, 19428806396, 19420249707, 19410999640, 19401056561, 19390420905, 19379092949,
  19367072924, 19354361136, 19340957726, 19326862789, 19312077106, 19296600672, 19280433435, 19263575295, 19246026104, 19227785664,
  19208853727, 19189230127, 19168914513, 19147906481, 19126205575, 19103811424, 19080723461, 19056941064, 19032463699, 19007290627,
  18981421495, 18954855592, 18927591994, 18899629715, 18870967706, 18841604853, 18811540136, 18780772304, 18749300038, 18717121947,
  18684236567, 18650642533, 18616338229, 18581321960, 18545591949, 18509146601, 18471984110, 18434102179, 18395498842, 18356171944,
  18316119061, 18275337986, 18233826067, 18191580946, 18148599708, 18104879626, 18060417772, 18015211079, 17969256382, 17922550355,
  17875089500, 17826870200, 17777888686, 17728141028, 17677623145, 17626330737, 17574259508, 17521404768, 17467761619, 17413324942,
  17358089383, 17302049336, 17245198930, 17187532006, 17129042103, 17069722429, 17009565926, 16948565037, 16886711789, 16823997754,
  16760414002, 16695951054, 16630598821, 16564346534, 16497182696, 16429094889, 16360069707, 16290092599, 16219147668, 16147217429,
  16074282439, 16000320855, 15925307767, 15849213477, 15772643539, 15695605875, 15618087106, 15540068247, 15461557241, 15382551206,
  15303140838, 15223151836, 15142664486, 15061675777, 14980182655, 14898182026, 14815670751, 14732645649, 14649103493, 14565035109,
  14480443083, 14395324048, 14309674586, 14223491231, 14136770462, 14049502518, 13961689971, 13873329139, 13784416297, 13694947637,
  13604912837, 13514314456, 13423148530, 13331411003, 13239097767, 13146204647, 13052727400, 12958661709, 12863996260, 12768733526,
  12672868970, 12576397972, 12479315832, 12381617769, 12283386689, 12184690970, 12085349273, 11985371211, 11884736505, 11783439655,
  11681490448, 11578867796, 11475565905, 11371673893, 11267090566, 11161809744, 11055825151, 10949130350, 10841718785, 10733583778,
  10624735627, 10515150170, 10404820285, 10293738656, 10181915837, 10069326149, 9955961801, 9841833502, 9726914314, 9611253430,
  9494803991, 9377537742, 9259445677, 9140518518, 9020746769, 8900141540, 8778671919, 8656327626, 8533098119, 8408972519,
  8283962137, 8158032958, 8031173127, 7903370455, 7774646684, 7644972664, 7514283012, 7382618276, 7249951984, 7116247020,
  6981529245, 6845738498, 6708910203, 6570969964, 6431938983, 6291788468, 6150497596, 6008050458, 5864422780, 5719589085,
  5573530475, 5426223316, 5277643109, 5127766128, 4976560064, 4824020879, 4670093243, 4514745328, 4357943574, 4199652248,
  4039833155, 3878446516, 3715448775, 3550794507, 3384434373, 3216326927, 3046400305, 2874592708, 2700837109, 2525059985,
  2347180647, 2167110669, 1984751491, 1799997551, 1612717755, 1422771139, 1229995599, 1034201551, 835166473, 632618705,
  426226468, 215569297, 0]

private def eVec130 : List Nat :=
[0, 10429345, 20814897, 31156323, 41453295, 51705486, 61912575, 72074243, 82190175, 92260059,
  102283590, 112260462, 122190375, 132073033, 141908142, 151695413, 161434561, 171125301, 180767357, 190360451,
  199904314, 209398676, 218843272, 228237842, 237582127, 246875874, 256118831, 265310751, 274451391, 283540509,
  292577869, 301563238, 310496384, 319377080, 328205105, 336980236, 345702258, 354370956, 362986121, 371547546,
  380055027, 388508364, 396907359, 405251819, 413541553, 421776373, 429956096, 438080540, 446149527, 454162883,
  462120435, 470022016, 477867460, 485656604, 493389289, 501065359, 508684661, 516247044, 523752362, 531200469,
  538591226, 545924492, 553200134, 560418018, 567578015, 574679998, 581723844, 588709431, 595636642, 602505360,
  609315474, 616066873, 622759450, 629393102, 635967726, 642483225, 648939503, 655336472, 661674048, 667952152,
  674170709, 680329650, 686428909, 692468425, 698448142, 704368009, 710227978, 716028006, 721768053, 727448085,
  733068071, 738627985, 744127803, 749567506, 754947080, 760266513, 765525798, 770724930, 775863911, 780942742,
  785961431, 790919989, 795818428, 800656766, 805435023, 810153223, 814811392, 819409561, 823947762, 828426032,
  832844409, 837202936, 841501657, 845740621, 849919877, 854039479, 858099483, 862099947, 866040934, 869922506,
  873744731, 877507677, 881211415, 884856020, 888441567, 891968135, 895435805, 898844660, 902194784, 905486266,
  908719195, 911893662, 915009761, 918067587, 921067240, 924008817, 926892421, 929718154, 932486123, 935196434,
  937849196, 940444520, 942982517, 945463303, 947886991, 950253700, 952563548, 954816656, 957013145, 959153138,
  961236761, 963264139, 965235400, 967150674, 969010089, 970813779, 972561875, 974254511, 975891824, 977473950,
  979001025, 980473190, 981890585, 983253349, 984561626, 985815558, 987015290, 988160967, 989252735, 990290741,
  991275134, 992206062, 993083675, 993908123, 994679559, 995398135, 996064004, 996677319, 997238236, 997746909,
  998203495, 998608151, 998961034, 999262303, 999512115, 999710631, 999858010, 999954412, 1000000000, 999994934,
  999939377, 999833491, 999677439, 999471386, 999215494, 998909929, 998554856, 998150439, 997696844, 997194238,
  996642787, 996042658, 995394017, 994697033, 993951872, 993158905, 992318501, 991431023, 990496835, 989516295,
  988489761, 987417585, 986300118, 985137710, 983930707, 982679450, 981384280, 980045536, 978663552, 977238661,
  975771193, 974261476, 972709834, 971116591, 969482065, 967806575, 966090436, 964333960, 962537458, 960701238,
  958825605, 956910862, 954957310, 952965248, 950934972, 948866776, 946760951, 944617787, 942437572, 940220590,
  937967124, 935677454, 933351860, 930990617, 928594001, 926162282, 923695731, 921194615, 918659202, 916089754,
  913486533, 910849800, 908179811, 905476823, 902741090, 899972863, 897172393, 894339927, 891475712, 888579991,
  885653008, 882695002, 879706212, 876686876, 873637227, 870557500, 867447925, 864308733, 861140150, 857942404,
  854715718, 851460315, 848176416, 844864240, 841524005, 838155926, 834760218, 831337093, 827886762, 824409435,
  820905318, 817374619, 813817541, 810234288, 806625060, 802990059, 799329481, 795643524, 791932382, 788196251,
  784435321, 780649784, 776839828, 773005643, 769147413, 765265325, 761359561, 757430304, 753477734, 749502031,
  745503373, 741481936, 737437895, 733371425, 729282698, 725171884, 721039155, 716884679, 712708622, 708511151,
  704292431, 700052625, 695791895, 691510402, 687208307, 682885766, 678542939, 674179980, 669797044, 665394286,
  660971858, 656529911, 652068595, 647588059, 643088451, 638569918, 634032605, 629476657, 624902217, 620309427,
  615698429, 611069363, 606422367, 601757580, 597092793, 592428006, 587763219, 583098432, 578433645, 573768858,
  569104071, 564439284, 559774497, 555109710, 550444923, 545780136, 541115349, 536450562, 531785775, 527120988,
  522456201, 517791414, 513126627, 508461840, 503797053, 499132266, 494467479, 489802692, 485137905, 480473118,
  475808331, 471143544, 466478757, 461813970, 457149183, 452484396, 447819609, 443154822, 438490035, 433825248,
  429160461, 424495674, 419830887, 415166100, 410501313, 405836526, 401171739, 396506952, 391842165, 387177378,
  382512591, 377847804, 373183017, 368518230, 363853443, 359188656, 354523869, 349859082, 345194295, 340529508,
  335864721, 331199934, 326535147, 321870360, 317205573, 312540786, 307875999, 303211212, 298546425, 293881638,
  289216851, 284552064, 279887277, 275222490, 270557703, 265892916, 261228128, 256563340, 251898552, 247233764,
  242568976, 237904188, 233239400, 228574612, 223909824, 219245036, 214580248, 209915460, 205250672, 200585884,
  195921096, 191256308, 186591520, 181926732, 177261944, 172597156, 167932368, 163267580, 158602792, 153938004,
  149273216, 144608428, 139943640, 135278852, 130614064, 125949276, 121284488, 116619700, 111954912, 107290124,
  102625336, 97960548, 93295760, 88630972, 83966184, 79301396, 74636608, 69971820, 65307032, 60642244,
  55977456, 51312668, 46647880, 41983092, 37318304, 32653516, 27988728, 23323940, 18659152, 13994364,
  9329576, 4664788, 0]

private def u130 : List Nat :=
[0, 167071151, 333422564, 499054267, 663966286, 828158650, 991631388, 1154384531, 1316418111, 1477732160,
  1638326711, 1798201799, 1957357459, 2115793729, 2273510643, 2430508240, 2586786558, 2742345635, 2897185511, 3051306224,
  3204707815, 3357390323, 3509353788, 3660598250, 3811123749, 3960930325, 4110018018, 4258386865, 4406036905, 4552968176,
  4699180715, 4844674559, 4989449742, 5133506299, 5276844262, 5419463664, 5561364534, 5702546900, 5843010789, 5982756226,
  6121783234, 6260091831, 6397682035, 6534553862, 6670707324, 6806142430, 6940859187, 7074857596, 7208137657, 7340699365,
  7472542711, 7603667681, 7734074258, 7863762419, 7992732137, 8120983379, 8248516104, 8375330269, 8501425823, 8626802708,
  8751460859, 8875400203, 8998620661, 9121122145, 9242904557, 9363967792, 9484311733, 9603936254, 9722841218, 9841026476,
  9958491866, 10075237214, 10191262331, 10306567015, 10421151043, 10535014177, 10648156197, 10760576902, 10872276107, 10983253643,
  11093509358, 11203043115, 11311854798, 11419944302, 11527311536, 11633956424, 11739878904, 11845078927, 11949556458, 12053311475,
  12156343968, 12258653938, 12360241400, 12461106379, 12561248911, 12660669041, 12759366827, 12857342336, 12954595643, 13051126833,
  13146936000, 13242023247, 13336388682, 13430032424, 13522954597, 13615155333, 13706634770, 13797393053, 13887430333, 13976746765,
  14065342510, 14153217734, 14240372607, 14326807303, 14412522001, 14497516882, 14581792135, 14665347963, 14748184568, 14830302156,
  14911700932, 14992381103, 15072342873, 15151586449, 15230112037, 15307919846, 15385010084, 15461382957, 15537038668, 15611977418,
  15686199405, 15759704823, 15832493864, 15904566716, 15975923561, 16046564577, 16116489938, 16185699812, 16254194361, 16321973741,
  16389038102, 16455387590, 16521022344, 16585942496, 16650148168, 16713639473, 16776416515, 16838479390, 16899828182, 16960462966,
  17020383805, 17079590750, 17138083841, 17195863106, 17252928559, 17309280201, 17364918020, 17419841991, 17474052070, 17527548200,
  17580330306, 17632398297, 17683752064, 17734391480, 17784316400, 17833526657, 17882022065, 17929802417, 17976867484, 18023217015,
  18068850734, 18113768341, 18157969510, 18201453889, 18244221098, 18286270730, 18327602346, 18368215479, 18408109628, 18447284259,
  18485738803, 18523472654, 18560485168, 18596775659, 18632343401, 18667187622, 18701307506, 18734702187, 18767370748, 18799312218,
  18830525569, 18861009711, 18890763491, 18919785686, 18948075001, 18975630061, 19002449406, 19028531486, 19053874649, 19078477134,
  19102337060, 19125452410, 19147821014, 19169440528, 19190308397, 19210426745, 19229797739, 19248423427, 19266305695, 19283446477,
  19299847668, 19315511847, 19330440232, 19344634650, 19358096890, 19370828704, 19382831807, 19394107876, 19404658552, 19414485437,
  19423590050, 19431973920, 19439638537, 19446585353, 19452815783, 19458331204, 19463132907, 19467222193, 19470600324, 19473268524,
  19475227979, 19476479786, 19477025053, 19476864850, 19476000206, 19474432111, 19472161516, 19469189331, 19465516427, 19461143580,
  19456071580, 19450301176, 19443833075, 19436667943, 19428806404, 19420249715, 19410999648, 19401056569, 19390420913, 19379092957,
  19367072932, 19354361144, 19340957734, 19326862797, 19312077114, 19296600680, 19280433443, 19263575303, 19246026112, 19227785672,
  19208853735, 19189230135, 19168914521, 19147906489, 19126205582, 19103811431, 19080723468, 19056941071, 19032463706, 19007290634,
  18981421502, 18954855599, 18927592001, 18899629722, 18870967713, 18841604860, 18811540143, 18780772311, 18749300045, 18717121954,
  18684236574, 18650642540, 18616338236, 18581321967, 18545591956, 18509146608, 18471984117, 18434102186, 18395498849, 18356171951,
  18316119068, 18275337993, 18233826074, 18191580953, 18148599715, 18104879633, 18060417779, 18015211086, 17969256389, 17922550361,
  17875089506, 17826870206, 17777888692, 17728141034, 17677623151, 17626330743, 17574259514, 17521404774, 17467761625, 17413324948,
  17358089389, 17302049342, 17245198936, 17187532012, 17129042109, 17069722435, 17009565932, 16948565043, 16886711795, 16823997760,
  16760414008, 16695951060, 16630598827, 16564346540, 16497182702, 16429094895, 16360069713, 16290092605, 16219147673, 16147217434,
  16074282444, 16000320860, 15925307772, 15849213482, 15772643544, 15695605880, 15618087111, 15540068252, 15461557246, 15382551211,
  15303140843, 15223151841, 15142664491, 15061675782, 14980182660, 14898182031, 14815670756, 14732645654, 14649103498, 14565035114,
  14480443088, 14395324053, 14309674591, 14223491236, 14136770467, 14049502522, 13961689975, 13873329143, 13784416301, 13694947641,
  13604912841, 13514314460, 13423148534, 13331411007, 13239097771, 13146204651, 13052727404, 12958661713, 12863996264, 12768733530,
  12672868974, 12576397976, 12479315836, 12381617773, 12283386693, 12184690974, 12085349277, 11985371215, 11884736509, 11783439659,
  11681490452, 11578867800, 11475565908, 11371673896, 11267090569, 11161809747, 11055825154, 10949130353, 10841718788, 10733583781,
  10624735630, 10515150173, 10404820288, 10293738659, 10181915840, 10069326152, 9955961804, 9841833505, 9726914317, 9611253433,
  9494803994, 9377537745, 9259445680, 9140518521, 9020746772, 8900141543, 8778671922, 8656327629, 8533098122, 8408972521,
  8283962139, 8158032960, 8031173129, 7903370457, 7774646686, 7644972666, 7514283014, 7382618278, 7249951986, 7116247022,
  6981529247, 6845738500, 6708910205, 6570969966, 6431938985, 6291788470, 6150497598, 6008050460, 5864422782, 5719589087,
  5573530477, 5426223318, 5277643111, 5127766130, 4976560066, 4824020881, 4670093244, 4514745329, 4357943575, 4199652249,
  4039833156, 3878446517, 3715448776, 3550794508, 3384434374, 3216326928, 3046400306, 2874592709, 2700837110, 2525059986,
  2347180648, 2167110670, 1984751492, 1799997552, 1612717756, 1422771140, 1229995600, 1034201552, 835166474, 632618706,
  426226469, 215569298, 0]

private def c172_m0 : List Nat :=
[0, 138199043, 275806089, 412821255, 549244659, 685076421, 820316662, 954965504, 1089023070, 1222489483,
  1355364867, 1487649347, 1619343048, 1750446094, 1880958611, 2010880723, 2140212555, 2268954231, 2397105876, 2524667612,
  2651639563, 2778021850, 2903814593, 3029017913, 3153631928, 3277656755, 3401092509, 3523939305, 3646197254, 3767866466,
  3888947050, 4009439111, 4129342756, 4248658094, 4367385231, 4485524271, 4603075313, 4720038454, 4836413786, 4952201398,
  5067401375, 5182013800, 5296038753, 5409476307, 5522326533, 5634589495, 5746265252, 5857353859, 5967855365, 6077769814,
  6187097243, 6295837684, 6403991163, 6511557700, 6618537308, 6724929994, 6830735757, 6935954593, 7040586489, 7144631426,
  7248089376, 7350960304, 7453244165, 7554940908, 7656050472, 7756572787, 7856507775, 7955855346, 8054615404, 8152787840,
  8250372537, 8347369366, 8443778188, 8539598854, 8634831202, 8729475059, 8823530240, 8916996547, 9009873769, 9102161682,
  9193860050, 9284968620, 9375487127, 9465415290, 9554752813, 9643499384, 9731654675, 9819218340, 9906190017, 9992569326,
  10078355867, 10163549222, 10248148952, 10332154598, 10415565680, 10498381696, 10580602120, 10662226402, 10743253967, 10823684214,
  10903516513, 10982750208, 11061384611, 11139419004, 11216852636, 11293684722, 11369914439, 11445540926, 11520563282, 11594980562,
  11668791775, 11741995881, 11814591787, 11886578342, 11957954335, 12028718486, 12098869441, 12168405763, 12237325923, 12305628285,
  12373311084, 12440375687, 12506823444, 12572655686, 12637873727, 12702479222, 12766473973, 12829859223, 12892636199, 12954806083,
  13016370066, 13077329320, 13137685001, 13197438245, 13256590147, 13315141808, 13373094312, 13430448725, 13487206096, 13543367429,
  13598933683, 13653905854, 13708284972, 13762071943, 13815267626, 13867872972, 13919888886, 13971316284, 14022156201, 14072409459,
  14122076833, 14171159109, 14219657110, 14267571585, 14314903264, 14361652857, 14407821058, 14453408540, 14498415988, 14542844068,
  14586693397, 14629964574, 14672658208, 14714774889, 14756315251, 14797279845, 14837669109, 14877483525, 14916723555, 14955390185,
  14993483383, 15031003584, 15067951201, 15104326630, 15140130244, 15175362396, 15210023420, 15244113627, 15277633275, 15310582634,
  15342961954, 15374771463, 15406011367, 15436681851, 15466783043, 15496315083, 15525278090, 15553672161, 15581497370, 15608753730,
  15635441270, 15661559994, 15687109884, 15712090897, 15736502966, 15760346001, 15783619887, 15806324442, 15828459502, 15850024876,
  15871020347, 15891445673, 15911300585, 15930585298, 15949300422, 15967445511, 15985020176, 16002023913, 16018456188, 16034316528,
  16049604340, 16064319001, 16078460409, 16092027874, 16105020674, 16117438056, 16129279233, 16140543384, 16151229654, 16161337254,
  16170865258, 16179812704, 16188178594, 16195961995, 16203161832, 16209776990, 16215806423, 16221248935, 16226103621, 16230369311,
  16234044676, 16237128343, 16239618893, 16241514859, 16242814848, 16243517296, 16243620586, 16243123051, 16242022970, 16240318697,
  16238008398, 16235090180, 16231562092, 16227422319, 16222668887, 16217299454, 16211311927, 16204704071, 16197473448, 16189617785,
  16181134471, 16172021117, 16162274915, 16151893197, 16140873141, 16129211823, 16116906241, 16103953270, 16090349655, 16076092050,
  16061176990, 16045600888, 16029360040, 16012450574, 15994868618, 15976610001, 15957670389, 15938045280, 15917729987, 15896719631,
  15875009127, 15852593168, 15829466211, 15805622459, 15781055907, 15755760166, 15729728523, 15702953915, 15675428891, 15647145572,
  15618095610, 15588270130, 15557659693, 15526254149, 15494042586, 15461013206, 15427153173, 15392448423, 15356883383, 15320440619,
  15283100313, 15244838625, 15206192572, 15167160450, 15127740527, 15087931063, 15047791897, 15007350275, 14966511775, 14925274595,
  14883632647, 14841588355, 14799139860, 14756285281, 14713022719, 14669345866, 14625257173, 14580754679, 14535836402, 14490500341,
  14444739951, 14398548602, 14351933336, 14304901280, 14257431823, 14209518106, 14161176676, 14112400642, 14063192543, 14013574068,
  13963509442, 13912991521, 13862022797, 13810610697, 13758743016, 13706417324, 13653631153, 13600382025, 13546667420, 13492489893,
  13437846894, 13382730670, 13327138565, 13271073167, 13214531787, 13157522346, 13100031461, 13042040146, 12983556339, 12924577157,
  12865193292, 12805230441, 12744768888, 12683805617, 12622337573, 12560361657, 12497874728, 12434873601, 12371355047, 12307309887,
  12242740706, 12177644132, 12112016744, 12045855071, 11979155591, 11911908537, 11844116478, 11775775730, 11706882562, 11637433163,
  11567417207, 11496837248, 11425689319, 11353969359, 11281673256, 11208796831, 11135335835, 11061285948, 10986635851, 10911388012,
  10835537888, 10759080855, 10682012208, 10604327160, 10526108612, 10447424937, 10368094790, 10288127779, 10207503618, 10126216801,
  10044277109, 9961663448, 9878370018, 9794485929, 9709909982, 9624635989, 9538657667, 9451968571, 9364562138, 9276431682,
  9187587494, 9098005403, 9007678278, 8916598795, 8824777500, 8732188704, 8638824607, 8544695908, 8449775658, 8354113041,
  8257661187, 8160391829, 8062295950, 7963364261, 7863587254, 7762976026, 7661499653, 7559147840, 7455910032, 7351775334,
  7246755043, 7140815130, 7033943722, 6926128613, 6817391528, 6707703298, 6596998522, 6485317728, 6372634423, 6258911470,
  6144174706, 6028363947, 5911514591, 5793552218, 5674498001, 5554323119, 5433006718, 5310532857, 5186877228, 5062014318,
  4935925191, 4808586172, 4679972719, 4550061060, 4418818835, 4286241955, 4152275032, 4016886177, 3880041764, 3741705989,
  3601840578, 3460405667, 3317357608, 3172650873, 3026236011, 2878071449, 2728085183, 2576215257, 2422394463, 2266549075,
  2108598167, 1948453038, 1786014801, 1621177505, 1453809579, 1283769460, 1110894278, 934993425, 755842947, 573169036,
  386636331, 195817204, 0]

private def c172_out : List Nat :=
[0, 138196834, 275801683, 412814664, 549235896, 685065499, 820303594, 954950303, 1089005749, 1222470055,
  1355343345, 1487625743, 1619317375, 1750418365, 1880928838, 2010848920, 2140178735, 2268918407, 2397068061, 2524627819,
  2651597805, 2777978140, 2903768945, 3028970340, 3153582443, 3277605371, 3401039240, 3523884163, 3646140253, 3767807620,
  3888886372, 4009376614, 4129278453, 4248591999, 4367317358, 4485454633, 4603003924, 4719965327, 4836338934, 4952124835,
  5067323114, 5181933855, 5295957137, 5409393034, 5522241616, 5634502948, 5746177089, 5857264093, 5967764010, 6077676883,
  6187002750, 6295741642, 6403893586, 6511458602, 6618436702, 6724827894, 6830632177, 6935849546, 7040479990, 7144523488,
  7247980013, 7350849529, 7453131992, 7554827350, 7655935543, 7756456501, 7856390145, 7955736386, 8054495127, 8152666261,
  8250249669, 8347245222, 8443652782, 8539472200, 8634703314, 8729345951, 8823399925, 8916865038, 9009741080, 9102027827,
  9193725042, 9284832473, 9375349854, 9465276905, 9554613329, 9643358815, 9731513034, 9819075641, 9906046274, 9992424552,
  10078210076, 10163402427, 10248001166, 10332005835, 10415415954, 10498231020, 10580450508, 10662073867, 10743100522, 10823529872,
  10903361288, 10982594113, 11061227660, 11139261210, 11216694013, 11293525283, 11369754197, 11445379895, 11520401475, 11594817992,
  11668628455, 11741831824, 11814427006, 11886412851, 11957788147, 12028551614, 12098701898, 12168237563, 12237157078, 12305458808,
  12373140988, 12440204985, 12506652149, 12572483811, 12637701285, 12702306225, 12766300434, 12829685155, 12892461614, 12954630994,
  13016194485, 13077153259, 13137508472, 13197261261, 13256412719, 13314963948, 13372916032, 13430270037, 13487027012, 13543187960,
  13598753841, 13653725650, 13708104418, 13761891050, 13815086405, 13867691435, 13919707045, 13971134149, 14021973784, 14072226771,
  14121893885, 14170975911, 14219473674, 14267387921, 14314719382, 14361468769, 14407636774, 14453224070, 14498231343, 14542659258,
  14586508433, 14629779466, 14672472966, 14714589523, 14756129771, 14797094261, 14837483431, 14877297763, 14916537719, 14955204285,
  14993297429, 15030817585, 15067765168, 15104140571, 15139944169, 15175176315, 15209837342, 15243927562, 15277447232, 15310396622,
  15342775982, 15374585540, 15405825503, 15436496055, 15466597323, 15496129448, 15525092550, 15553486724, 15581312045, 15608568526,
  15635256195, 15661375057, 15686925093, 15711906261, 15736318494, 15760161701, 15783435767, 15806140511, 15828275768, 15849841347,
  15870837032, 15891262580, 15911117722, 15930402673, 15949118043, 15967263386, 15984838313, 16001842319, 16018274872, 16034135497,
  16049423602, 16064138563, 16078280279, 16091848059, 16104841182, 16117258895, 16129100410, 16140364906, 16151051529, 16161159489,
  16170687861, 16179635682, 16188001954, 16195785744, 16202985977, 16209601539, 16215631383, 16221074312, 16225929423, 16230195544,
  16233871347, 16236955459, 16239446461, 16241342886, 16242643341, 16243346260, 16243450029, 16242952979, 16241853389, 16240149614,
  16237839819, 16234922112, 16231394541, 16227255292, 16222502390, 16217133494, 16211146510, 16204539203, 16197309135, 16189454033,
  16180971286, 16171858506, 16162112884, 16151731751, 16140712287, 16129051566, 16116746587, 16103794226, 16090191226, 16075934242,
  16061019809, 16045444340, 16029204130, 16012295308, 15994714002, 15976456040, 15957517089, 15937892646, 15917578025, 15896568346,
  15874858525, 15852443254, 15829316990, 15805473937, 15780908089, 15755613057, 15729582129, 15702808241, 15675283942, 15647001353,
  15617952126, 15588127386, 15557517694, 15526112901, 15493902093, 15460873474, 15427014207, 15392310228, 15356745963, 15320303979,
  15282964458, 15244703560, 15206058297, 15167026965, 15127607832, 15087799158, 15047660782, 15007219950, 14966382240, 14925145850,
  14883504692, 14841461190, 14799013485, 14756159696, 14712897924, 14669221860, 14625133956, 14580632252, 14535714765, 14490379494,
  14444619894, 14398429334, 14351814858, 14304783592, 14257314924, 14209401997, 14161061357, 14112286113, 14063078803, 14013461118,
  13963397282, 13912880151, 13861912217, 13810500907, 13758634016, 13706309114, 13653523733, 13600275395, 13546561580, 13492384842,
  13437742633, 13382627199, 13327035884, 13270971276, 13214430686, 13157422035, 13099931940, 13041941415, 12983458398, 12924480006,
  12865096931, 12805134870, 12744674107, 12683711626, 12622244372, 12560269246, 12497783107, 12434782770, 12371265006, 12307220636,
  12242652245, 12177556460, 12111929862, 12045768979, 11979070288, 11911824024, 11844032755, 11775692796, 11706800418, 11637351809,
  11567336642, 11496757473, 11425610334, 11353891164, 11281595851, 11208720215, 11135260009, 11061210912, 10986561604, 10911314555,
  10835465221, 10759008978, 10681941121, 10604256863, 10526039105, 10447356220, 10368026863, 10288060642, 10207437271, 10126151244,
  10044212342, 9961599471, 9878306831, 9794423532, 9709848375, 9624575172, 9538597640, 9451909334, 9364503691, 9276374025,
  9187530627, 9097949325, 9007622990, 8916544297, 8824723792, 8732135786, 8638772479, 8544644569, 8449725109, 8354063282,
  8257612217, 8160343649, 8062248560, 7963317661, 7863541444, 7762931006, 7661455422, 7559104399, 7455867381, 7351733473,
  7246713972, 7140774848, 7033904229, 6926089910, 6817353615, 6707666175, 6596962189, 6485282185, 6372599670, 6258877507,
  6144141533, 6028331563, 5911482997, 5793521414, 5674467986, 5554293894, 5432978283, 5310505212, 5186850373, 5061988253,
  4935899916, 4808561687, 4679949023, 4550038154, 4418796719, 4286220629, 4152254496, 4016866430, 3880022807, 3741687822,
  3601823201, 3460389080, 3317341811, 3172635866, 3026221793, 2878058021, 2728072545, 2576203408, 2422383404, 2266538805,
  2108588687, 1948444348, 1786006901, 1621170395, 1453803259, 1283763930, 1110889538, 934989475, 755839787, 573166666,
  386634751, 195816414, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 462 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 332 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 86464056 87134320 1000000 tailC_130_1024 332 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 203410116602 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    203410116602 * 670264 ^ 60 ≤ 8 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 8 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 462, (runPrimalTours 462 130 1024 60 (gsInitList180 462)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 462) (b := 130) (epsP := 1024) (s_sub_b := 332) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 86464056) (bp := 87134320) (p := 670264) (q := 1000000)
    (D := 1000000000) (A := 203410116602) (B := 8) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 462 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 290) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 462 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 290) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 462 172 44000 23 u130 = c172_out := by
  have ha0 : runPrimalTours 462 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 462 172 44000 23 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 462 172 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 462 172 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 462 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 462 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 462 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 138196831 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 462 W14_D_FIN W14_EPS_172 (runCone 462 w14OuterCone c172_out) = 138196831 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 138196831 D24 (614723 * 614723) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 462 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 462 462 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 462 462 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 462, (gsSchedUQ24_180 462 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 462 w14OuterStages = (runPrimalTours 462 172 W14_EPS_172 23 (runPrimalTours 462 130 W14_EPS_PRE 60 (gsInitList180 462))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 462 w14OuterStages = (runPrimalTours 462 172 44000 23 (runPrimalTours 462 130 1024 60 (gsInitList180 462))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 462 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 462) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 462) (le_refl 462)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 462) (le_refl 462)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 138196831 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 462 W14_D_FIN W14_EPS_172
            (runCone 462 w14OuterCone (gsSchedUQ24_180 462 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 462 W14_D_FIN W14_EPS_172 (runCone 462 w14OuterCone c172_out) := hmono_n
      _ = 138196831 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((138196831 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((614723 * 614723 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
