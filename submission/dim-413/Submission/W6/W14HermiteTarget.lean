import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 413` Hermite Multiplier (`gamma = 403154 / 10000 = 40.315400`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x18` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `124041789` (`gamma_exact = 40.315394 <= 40.315400`).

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
def W14_GAMMA_NUM : Nat := 403154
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
[0, 1040665856, 2076279936, 3106842240, 4132352768, 5152811520, 6168218496, 7178573696, 8183877120, 9184128768,
  10179328640, 11169476736, 12154573056, 13134617600, 14109610368, 15079551360, 16044440576, 17004278016, 17959063680, 18908797568,
  19853479680, 20793110016, 21727688576, 22657215360, 23581690368, 24501113600, 25415485056, 26324804736, 27229072640, 28128288768,
  29022453120, 29911565696, 30795626496, 31674635520, 32548592768, 33417498240, 34281351936, 35140153856, 35993904000, 36842602368,
  37686248960, 38524843776, 39358386816, 40186878080, 41010317568, 41828705280, 42642041216, 43450325376, 44253557760, 45051738368,
  45844867200, 46632944256, 47415969536, 48193943040, 48966864768, 49734734720, 50497552896, 51255319296, 52008033920, 52755696768,
  53498307840, 54235867136, 54968374656, 55695830400, 56418234368, 57135586560, 57847886976, 58555135616, 59257332480, 59954477568,
  60646570880, 61333612416, 62015602176, 62692540160, 63364426368, 64031260800, 64693043456, 65349774336, 66001453440, 66648080768,
  67289656320, 67926180096, 68557652096, 69184072320, 69805440768, 70421757440, 71033022336, 71639235456, 72240396800, 72836506368,
  73427564160, 74013570176, 74594524416, 75170426880, 75741277568, 76307076480, 76867823616, 77423518976, 77974162560, 78519754368,
  79060294400, 79595782656, 80126219136, 80651603840, 81171936768, 81687217920, 82197447296, 82702624896, 83202750720, 83697824768,
  84187847040, 84672817536, 85152736256, 85627603200, 86097418368, 86562181760, 87021893376, 87476553216, 87926161280, 88370717568,
  88810222080, 89244674816, 89674075776, 90098424960, 90517722368, 90931968000, 91341161856, 91745303936, 92144394240, 92538432768,
  92927419520, 93311354496, 93690237696, 94064069120, 94432848768, 94796576640, 95155252736, 95508877056, 95857449600, 96200970368,
  96539439360, 96872856576, 97201222016, 97524535680, 97842797568, 98156007680, 98464166016, 98767272576, 99065327360, 99358330368,
  99646281600, 99929181056, 100207028736, 100479824640, 100747568768, 101010261120, 101267901696, 101520490496, 101768027520, 102010512768,
  102247946240, 102480327936, 102707657856, 102929936000, 103147162368, 103359336960, 103566459776, 103768530816, 103965550080, 104157517568,
  104344433280, 104526297216, 104703109376, 104874869760, 105041578368, 105203235200, 105359840256, 105511393536, 105657895040, 105799344768,
  105935742720, 106067088896, 106193383296, 106314625920, 106430816768, 106541955840, 106648043136, 106749078656, 106845062400, 106935994368,
  107021874560, 107102702976, 107178479616, 107249204480, 107314877568, 107375498880, 107431068416, 107481586176, 107527052160, 107567466368,
  107602828800, 107633139456, 107658398336, 107678605440, 107693760768, 107703864320, 107708916096, 107708916096, 107703864320, 107693760768,
  107678605440, 107658398336, 107633139456, 107602828800, 107567466368, 107527052160, 107481586176, 107431068416, 107375498880, 107314877568,
  107249204480, 107178479616, 107102702976, 107021874560, 106935994368, 106845062400, 106749078656, 106648043136, 106541955840, 106430816768,
  106314625920, 106193383296, 106067088896, 105935742720, 105799344768, 105657895040, 105511393536, 105359840256, 105203235200, 105041578368,
  104874869760, 104703109376, 104526297216, 104344433280, 104157517568, 103965550080, 103768530816, 103566459776, 103359336960, 103147162368,
  102929936000, 102707657856, 102480327936, 102247946240, 102010512768, 101768027520, 101520490496, 101267901696, 101010261120, 100747568768,
  100479824640, 100207028736, 99929181056, 99646281600, 99358330368, 99065327360, 98767272576, 98464166016, 98156007680, 97842797568,
  97524535680, 97201222016, 96872856576, 96539439360, 96200970368, 95857449600, 95508877056, 95155252736, 94796576640, 94432848768,
  94064069120, 93690237696, 93311354496, 92927419520, 92538432768, 92144394240, 91745303936, 91341161856, 90931968000, 90517722368,
  90098424960, 89674075776, 89244674816, 88810222080, 88370717568, 87926161280, 87476553216, 87021893376, 86562181760, 86097418368,
  85627603200, 85152736256, 84672817536, 84187847040, 83697824768, 83202750720, 82702624896, 82197447296, 81687217920, 81171936768,
  80651603840, 80126219136, 79595782656, 79060294400, 78519754368, 77974162560, 77423518976, 76867823616, 76307076480, 75741277568,
  75170426880, 74594524416, 74013570176, 73427564160, 72836506368, 72240396800, 71639235456, 71033022336, 70421757440, 69805440768,
  69184072320, 68557652096, 67926180096, 67289656320, 66648080768, 66001453440, 65349774336, 64693043456, 64031260800, 63364426368,
  62692540160, 62015602176, 61333612416, 60646570880, 59954477568, 59257332480, 58555135616, 57847886976, 57135586560, 56418234368,
  55695830400, 54968374656, 54235867136, 53498307840, 52755696768, 52008033920, 51255319296, 50497552896, 49734734720, 48966864768,
  48193943040, 47415969536, 46632944256, 45844867200, 45051738368, 44253557760, 43450325376, 42642041216, 41828705280, 41010317568,
  40186878080, 39358386816, 38524843776, 37686248960, 36842602368, 35993904000, 35140153856, 34281351936, 33417498240, 32548592768,
  31674635520, 30795626496, 29911565696, 29022453120, 28128288768, 27229072640, 26324804736, 25415485056, 24501113600, 23581690368,
  22657215360, 21727688576, 20793110016, 19853479680, 18908797568, 17959063680, 17004278016, 16044440576, 15079551360, 14109610368,
  13134617600, 12154573056, 11169476736, 10179328640, 9184128768, 8183877120, 7178573696, 6168218496, 5152811520, 4132352768,
  3106842240, 2076279936, 1040665856, 0]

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
[0, 149617436, 298516497, 446697165, 594159417, 740903225, 886928557, 1032235373, 1176823629, 1320693273,
  1463844248, 1606276489, 1747989924, 1888984473, 2029260047, 2168816550, 2307653875, 2445771907, 2583170519, 2719849573,
  2855808921, 2991048402, 3125567841, 3259367049, 3392445822, 3524803940, 3656441165, 3787357276, 3917552071, 4047025366,
  4175776992, 4303806797, 4431114644, 4557700418, 4683564012, 4808705336, 4933124314, 5056820884, 5179794997, 5302046618,
  5423575725, 5544382308, 5664466369, 5783827921, 5902466990, 6020383612, 6137577833, 6254049710, 6369799309, 6484826707,
  6599131988, 6712715246, 6825576583, 6937716109, 7049133941, 7159830205, 7269805032, 7379058560, 7487590934, 7595402304,
  7702492827, 7808862663, 7914511978, 8019440942, 8123649729, 8227138517, 8329907488, 8431956832, 8533286750, 8633897446,
  8733789124, 8832961990, 8931416250, 9029152111, 9126169778, 9222469456, 9318051355, 9412915683, 9507062646, 9600492447,
  9693205288, 9785201366, 9876480875, 9967044007, 10056890949, 10146021884, 10234436991, 10322136442, 10409120406, 10495389045,
  10580942516, 10665780968, 10749904547, 10833313392, 10916007634, 10997987396, 11079252791, 11159803923, 11239640888, 11318763771,
  11397172646, 11474867575, 11551848610, 11628115792, 11703669148, 11778508692, 11852634425, 11926046335, 11998744396, 12070728565,
  12141998785, 12212554982, 12282397064, 12351524922, 12419938428, 12487637438, 12554621785, 12620891284, 12686445727, 12751284885,
  12815408506, 12878816315, 12941508012, 13003483271, 13064741740, 13125283040, 13185106762, 13244212469, 13302599692, 13360267931,
  13417216653, 13473445288, 13528953230, 13583739834, 13637804416, 13691146248, 13743764560, 13795658534, 13846827305, 13897269956,
  13946985517, 13995972958, 14044231191, 14091759062, 14138555348, 14184618753, 14229947903, 14274541339, 14318397509, 14361514763,
  14403891339, 14445525355, 14486414795, 14526557490, 14565951095, 14604593055, 14642485493, 14679630577, 14716030356, 14751686715,
  14786601587, 14820776868, 14854215137, 14886917613, 14918886121, 14950122452, 14980628357, 15010405551, 15039455711, 15067780477,
  15095381452, 15122260156, 15148418117, 15173856824, 15198577731, 15222582252, 15245871764, 15268447557, 15290310933, 15311463154,
  15331905445, 15351638991, 15370664889, 15388984247, 15406598134, 15423507580, 15439713575, 15455217070, 15470018976, 15484120162,
  15497521406, 15510223497, 15522227183, 15533533173, 15544142131, 15554054682, 15563272083, 15571796107, 15579627118, 15586765552,
  15593211686, 15598965752, 15604028055, 15608398736, 15612077890, 15615066297, 15617363953, 15618970806, 15619886756, 15620111655,
  15619645305, 15618487458, 15616637948, 15614096424, 15610862483, 15606935668, 15602315607, 15597001734, 15590993428, 15584290153,
  15576891172, 15568796131, 15560004318, 15550514810, 15540326622, 15529438704, 15517849942, 15505559315, 15492565574, 15478867398,
  15464463397, 15449352108, 15433532165, 15417001952, 15399759773, 15381803852, 15363132595, 15343744194, 15323636353, 15302807106,
  15281254298, 15258975505, 15235968521, 15212230693, 15187759662, 15162552515, 15136606524, 15109918760, 15082486157, 15054305551,
  15025373614, 14995686849, 14965241640, 14934034217, 14902060650, 14869316857, 14835798540, 14801501401, 14766420752, 14730551693,
  14693889107, 14656427639, 14618161682, 14579085367, 14539192534, 14498476721, 14456931137, 14414548724, 14371321926, 14327242768,
  14282302823, 14236493162, 14189804304, 14142226161, 14093747965, 14044358218, 13994044502, 13942793410, 13890590392, 13837419552,
  13783263403, 13728102504, 13671915011, 13614676013, 13556355813, 13497559965, 13438296391, 13378551712, 13318306944, 13257570028,
  13196338083, 13134701805, 13072486893, 13009773634, 12946559015, 12882839984, 12818613445, 12753876261, 12688625249, 12622857184,
  12556562890, 12489744955, 12422400011, 12354524640, 12286115375, 12217168697, 12147674843, 12077636386, 12007049645, 11935910894,
  11864216325, 11791955615, 11719131324, 11645739488, 11571776052, 11497236907, 11422117878, 11346414721, 11270123120, 11193231762,
  11115743119, 11037652653, 10958955745, 10879647695, 10799723722, 10719266732, 10638345103, 10556777497, 10474573526, 10391712911,
  10308190151, 10224015034, 10139166472, 10053638672, 9967520750, 9880711514, 9793204783, 9704994281, 9616073570, 9526436095,
  9436075179, 9345001119, 9253189752, 9160633957, 9067326418, 8973277690, 8878462092, 8782871835, 8686517627, 8589372530,
  8491485737, 8392810389, 8293318230, 8193000255, 8091847186, 7989849527, 7887018388, 7783322858, 7678752655, 7573297239,
  7466945729, 7359709437, 7251554349, 7142468608, 7032440026, 6921490345, 6809590415, 6696674853, 6582784207, 6467892005,
  6351961132, 6235017447, 6117000790, 5997946585, 5877780437, 5756523547, 5634147123, 5510630342, 5385957294, 5260103706,
  5133044101, 5004759582, 4875226514, 4744420397, 4612317507, 4478885533, 4344120439, 4207966894, 4070393069, 3931365406,
  3790848171, 3648803169, 3505190620, 3359966969, 3213086791, 3064500747, 2914167391, 2762014859, 2607981353, 2451999844,
  2293996810, 2133891562, 1971595675, 1807010587, 1640030738, 1470525033, 1298352507, 1123351058, 945331100, 764070112,
  579296434, 390678288, 197795207, 0]

private def eVec130 : List Nat :=
[0, 12240922, 24417155, 36528257, 48573794, 60553336, 72466458, 84312742, 96091775, 107803150,
  119446465, 131021324, 142527335, 153964114, 165331281, 176628462, 187855288, 199011394, 210096423, 221110022,
  232051844, 242921545, 253718789, 264443244, 275094583, 285672485, 296176633, 306606720, 316962448, 327243527,
  337449678, 347580629, 357636117, 367615887, 377519693, 387347298, 397098472, 406772993, 416370647, 425891229,
  435334540, 444700391, 453988597, 463198983, 472331382, 481385631, 490361577, 499259072, 508077977, 516818158,
  525479488, 534061847, 542565123, 550989207, 559333999, 567599404, 575785334, 583891707, 591918446, 599865480,
  607732745, 615520183, 623227738, 630855365, 638403020, 645870666, 653258272, 660565811, 667793262, 674940609,
  682007840, 688994949, 695901935, 702728801, 709475554, 716142208, 722728779, 729235289, 735661764, 742008234,
  748274735, 754461304, 760567985, 766594824, 772541873, 778409187, 784196824, 789904847, 795533323, 801082322,
  806551916, 811942184, 817253207, 822485068, 827637855, 832711660, 837706576, 842622701, 847460135, 852218982,
  856899350, 861501348, 866025088, 870470687, 874838262, 879127936, 883339832, 887474077, 891530800, 895510134,
  899412213, 903237175, 906985158, 910656305, 914250759, 917768669, 921210183, 924575451, 927864627, 931077868,
  934215330, 937277173, 940263559, 943174651, 946010616, 948771621, 951457835, 954069430, 956606579, 959069456,
  961458238, 963773103, 966014232, 968181805, 970276005, 972297018, 974245030, 976120226, 977922798, 979652935,
  981310829, 982896673, 984410661, 985852989, 987223854, 988523454, 989751989, 990909658, 991996663, 993013208,
  993959495, 994835730, 995642118, 996378866, 997046181, 997644273, 998173673, 998634911, 999028510, 999354992,
  999614871, 999808660, 999936868, 1000000000, 999998555, 999933031, 999803921, 999611713, 999356893, 999039943,
  998661340, 998221559, 997721071, 997160342, 996539835, 995860012, 995121327, 994324234, 993469181, 992556616,
  991586980, 990560712, 989478248, 988340020, 987146457, 985897984, 984595025, 983237998, 981827320, 980363402,
  978846654, 977277484, 975656293, 973983482, 972259449, 970484587, 968659287, 966783938, 964858923, 962884626,
  960861426, 958789697, 956669815, 954502149, 952287067, 950024934, 947716110, 945360957, 942959830, 940513082,
  938021065, 935484126, 932902613, 930276866, 927607227, 924894033, 922137619, 919338318, 916496460, 913612371,
  910686377, 907718801, 904709961, 901660176, 898569760, 895439026, 892268284, 889057841, 885808004, 882519075,
  879191356, 875825143, 872420734, 868978422, 865498499, 861981254, 858426974, 854835944, 851208447, 847544764,
  843845172, 840109948, 836339366, 832533697, 828693213, 824818180, 820908865, 816965531, 812988440, 808977851,
  804934022, 800857209, 796747666, 792605644, 788431394, 784225162, 779987195, 775717738, 771417032, 767085318,
  762722835, 758329818, 753906503, 749453123, 744969910, 740457092, 735914898, 731343553, 726743282, 722114307,
  717456849, 712771127, 708057358, 703315759, 698546543, 693749923, 688926109, 684075311, 679197736, 674293591,
  669363079, 664406404, 659423767, 654415367, 649381403, 644347439, 639313475, 634279511, 629245547, 624211583,
  619177619, 614143655, 609109691, 604075727, 599041763, 594007799, 588973835, 583939871, 578905907, 573871943,
  568837979, 563804015, 558770051, 553736087, 548702123, 543668159, 538634195, 533600231, 528566267, 523532303,
  518498339, 513464375, 508430411, 503396447, 498362483, 493328519, 488294555, 483260591, 478226627, 473192663,
  468158699, 463124735, 458090771, 453056807, 448022843, 442988879, 437954915, 432920951, 427886987, 422853023,
  417819059, 412785095, 407751131, 402717167, 397683203, 392649239, 387615275, 382581311, 377547347, 372513383,
  367479419, 362445455, 357411491, 352377527, 347343563, 342309599, 337275635, 332241671, 327207707, 322173743,
  317139779, 312105815, 307071851, 302037887, 297003923, 291969959, 286935995, 281902031, 276868067, 271834103,
  266800139, 261766175, 256732211, 251698247, 246664283, 241630319, 236596355, 231562390, 226528425, 221494460,
  216460495, 211426530, 206392565, 201358600, 196324635, 191290670, 186256705, 181222740, 176188775, 171154810,
  166120845, 161086880, 156052915, 151018950, 145984985, 140951020, 135917055, 130883090, 125849125, 120815160,
  115781195, 110747230, 105713265, 100679300, 95645335, 90611370, 85577405, 80543440, 75509475, 70475510,
  65441545, 60407580, 55373615, 50339650, 45305685, 40271720, 35237755, 30203790, 25169825, 20135860,
  15101895, 10067930, 5033965, 0]

private def u130 : List Nat :=
[0, 149617437, 298516498, 446697166, 594159418, 740903226, 886928558, 1032235374, 1176823630, 1320693274,
  1463844249, 1606276490, 1747989925, 1888984474, 2029260048, 2168816551, 2307653876, 2445771908, 2583170520, 2719849574,
  2855808922, 2991048403, 3125567842, 3259367050, 3392445823, 3524803941, 3656441166, 3787357277, 3917552072, 4047025367,
  4175776993, 4303806798, 4431114645, 4557700419, 4683564013, 4808705337, 4933124315, 5056820885, 5179794998, 5302046619,
  5423575726, 5544382309, 5664466370, 5783827922, 5902466991, 6020383613, 6137577834, 6254049711, 6369799310, 6484826708,
  6599131989, 6712715247, 6825576584, 6937716110, 7049133942, 7159830206, 7269805033, 7379058561, 7487590935, 7595402305,
  7702492828, 7808862664, 7914511979, 8019440943, 8123649730, 8227138518, 8329907489, 8431956833, 8533286751, 8633897447,
  8733789125, 8832961991, 8931416251, 9029152112, 9126169779, 9222469457, 9318051356, 9412915684, 9507062647, 9600492448,
  9693205289, 9785201367, 9876480876, 9967044008, 10056890950, 10146021885, 10234436992, 10322136443, 10409120407, 10495389046,
  10580942517, 10665780969, 10749904548, 10833313393, 10916007635, 10997987397, 11079252792, 11159803924, 11239640889, 11318763772,
  11397172647, 11474867576, 11551848611, 11628115793, 11703669149, 11778508693, 11852634426, 11926046336, 11998744397, 12070728566,
  12141998786, 12212554983, 12282397065, 12351524923, 12419938429, 12487637439, 12554621786, 12620891285, 12686445728, 12751284886,
  12815408507, 12878816316, 12941508013, 13003483272, 13064741741, 13125283041, 13185106763, 13244212470, 13302599693, 13360267932,
  13417216654, 13473445289, 13528953231, 13583739835, 13637804417, 13691146249, 13743764561, 13795658535, 13846827306, 13897269957,
  13946985518, 13995972959, 14044231192, 14091759063, 14138555349, 14184618754, 14229947904, 14274541340, 14318397510, 14361514764,
  14403891340, 14445525356, 14486414796, 14526557491, 14565951096, 14604593056, 14642485494, 14679630578, 14716030357, 14751686716,
  14786601588, 14820776869, 14854215138, 14886917614, 14918886122, 14950122453, 14980628358, 15010405552, 15039455712, 15067780478,
  15095381453, 15122260157, 15148418118, 15173856825, 15198577732, 15222582253, 15245871765, 15268447558, 15290310934, 15311463155,
  15331905446, 15351638992, 15370664890, 15388984248, 15406598135, 15423507581, 15439713576, 15455217071, 15470018977, 15484120163,
  15497521407, 15510223498, 15522227184, 15533533174, 15544142132, 15554054683, 15563272084, 15571796108, 15579627119, 15586765553,
  15593211687, 15598965753, 15604028056, 15608398737, 15612077891, 15615066298, 15617363954, 15618970807, 15619886757, 15620111656,
  15619645306, 15618487459, 15616637949, 15614096425, 15610862484, 15606935669, 15602315608, 15597001735, 15590993429, 15584290154,
  15576891173, 15568796132, 15560004319, 15550514811, 15540326623, 15529438705, 15517849943, 15505559316, 15492565575, 15478867399,
  15464463398, 15449352109, 15433532166, 15417001953, 15399759774, 15381803853, 15363132596, 15343744195, 15323636354, 15302807107,
  15281254299, 15258975506, 15235968522, 15212230694, 15187759663, 15162552516, 15136606525, 15109918761, 15082486158, 15054305552,
  15025373615, 14995686850, 14965241641, 14934034218, 14902060651, 14869316858, 14835798541, 14801501402, 14766420753, 14730551694,
  14693889108, 14656427640, 14618161683, 14579085368, 14539192535, 14498476722, 14456931138, 14414548725, 14371321927, 14327242769,
  14282302824, 14236493163, 14189804305, 14142226162, 14093747966, 14044358219, 13994044503, 13942793411, 13890590393, 13837419553,
  13783263404, 13728102505, 13671915012, 13614676014, 13556355814, 13497559966, 13438296392, 13378551713, 13318306945, 13257570029,
  13196338084, 13134701806, 13072486894, 13009773635, 12946559016, 12882839985, 12818613446, 12753876262, 12688625250, 12622857185,
  12556562891, 12489744956, 12422400012, 12354524641, 12286115376, 12217168698, 12147674844, 12077636387, 12007049646, 11935910895,
  11864216326, 11791955616, 11719131325, 11645739489, 11571776053, 11497236908, 11422117879, 11346414722, 11270123121, 11193231763,
  11115743120, 11037652654, 10958955746, 10879647696, 10799723723, 10719266733, 10638345104, 10556777498, 10474573527, 10391712912,
  10308190152, 10224015035, 10139166473, 10053638673, 9967520751, 9880711515, 9793204784, 9704994282, 9616073571, 9526436096,
  9436075180, 9345001120, 9253189753, 9160633958, 9067326419, 8973277691, 8878462093, 8782871836, 8686517628, 8589372531,
  8491485738, 8392810390, 8293318231, 8193000256, 8091847187, 7989849528, 7887018389, 7783322859, 7678752656, 7573297240,
  7466945730, 7359709438, 7251554350, 7142468609, 7032440027, 6921490346, 6809590416, 6696674854, 6582784208, 6467892006,
  6351961133, 6235017448, 6117000791, 5997946586, 5877780438, 5756523548, 5634147124, 5510630343, 5385957295, 5260103707,
  5133044102, 5004759583, 4875226515, 4744420398, 4612317508, 4478885534, 4344120440, 4207966895, 4070393070, 3931365407,
  3790848172, 3648803170, 3505190621, 3359966970, 3213086792, 3064500748, 2914167392, 2762014860, 2607981354, 2451999845,
  2293996811, 2133891563, 1971595676, 1807010588, 1640030739, 1470525034, 1298352508, 1123351059, 945331101, 764070113,
  579296435, 390678289, 197795208, 0]

private def c172_m0 : List Nat :=
[0, 124041945, 247496915, 370364936, 492646027, 614340201, 735447466, 855967821, 975901261, 1095247774,
  1214007341, 1332179933, 1449765515, 1566764043, 1683175466, 1798999722, 1914236742, 2028886447, 2142948748, 2256423548,
  2369310739, 2481610203, 2593321812, 2704445426, 2814980897, 2924928063, 3034286750, 3143056774, 3251237936, 3358830026,
  3465832819, 3572246079, 3678069554, 3783302978, 3887946070, 3991998534, 4095460059, 4198330316, 4300608960, 4402295629,
  4503389942, 4603891499, 4703799882, 4803114652, 4901835351, 4999961499, 5097492593, 5194428107, 5290767492, 5386510172,
  5481655546, 5576202985, 5670151831, 5763501398, 5856250967, 5948399787, 6039947073, 6130892002, 6221233714, 6310971306,
  6400103834, 6488630308, 6576549686, 6663860876, 6750562728, 6836654030, 6922133502, 7006999790, 7091251457, 7174886974,
  7257904704, 7340302883, 7422082878, 7503246039, 7583793697, 7663727166, 7743048100, 7821758301, 7899859013, 7977351462,
  8054236831, 8130516310, 8206191071, 8281262270, 8355731043, 8429598485, 8502865697, 8575533763, 8647603749, 8719076703,
  8789953630, 8860235489, 8929923275, 8999018019, 9067520625, 9135431954, 9202752956, 9269484537, 9335627612, 9401183216,
  9466152171, 9530535252, 9594333245, 9657546973, 9720177185, 9782224610, 9843689960, 9904573926, 9964877183, 10024600416,
  10083744291, 10142309424, 10200296414, 10257705870, 10314538383, 10370794586, 10426475030, 10481580153, 10536110437, 10590066344,
  10643448860, 10696257953, 10748494058, 10800157588, 10851248938, 10901768482, 10951716573, 11001093544, 11049899707, 11098135320,
  11145800652, 11192895953, 11239421451, 11285377353, 11330763844, 11375581050, 11419829112, 11463508150, 11506618260, 11549159516,
  11591131931, 11632535533, 11673370327, 11713636295, 11753333394, 11792461557, 11831020694, 11869010689, 11906431361, 11943282545,
  11979564050, 12015275660, 12050417133, 12084988199, 12118989073, 12152420366, 12185281631, 12217572479, 12249292406, 12280440879,
  12311017424, 12341021448, 12370452327, 12399309960, 12427593657, 12455302697, 12482436325, 12508993755, 12534974166, 12560376703,
  12585200576, 12609444860, 12633108593, 12656190776, 12678690477, 12700606620, 12721938091, 12742683843, 12762842680, 12782413698,
  12801395726, 12819787435, 12837587453, 12854794359, 12871406688, 12887423046, 12902841869, 12917661540, 12931880392, 12945496704,
  12958508830, 12970914935, 12982713128, 12993901457, 13004478106, 13014441102, 13023788103, 13032517016, 13040625605, 13048111433,
  13054972226, 13061205374, 13066808488, 13071778759, 13076113519, 13079809948, 13082865119, 13085276032, 13087039562, 13088152453,
  13088611359, 13088412815, 13087553235, 13086028913, 13083835979, 13080970560, 13077428485, 13073205421, 13068296864, 13062698129,
  13056404335, 13049410398, 13041711011, 13033300631, 13024173461, 13014323495, 13003744345, 12992429299, 12980371293, 12967562875,
  12953996167, 12939662820, 12924553960, 12908660147, 12891971232, 12874476302, 12856163560, 12837020170, 12817032068, 12796183680,
  12774457572, 12751833927, 12728288904, 12704359516, 12680044059, 12655340801, 12630248002, 12604825501, 12579100544, 12552978710,
  12526458195, 12499532912, 12472205285, 12444473455, 12416335541, 12387789644, 12358829456, 12329457428, 12299671599, 12269469988,
  12238850592, 12207806867, 12176332183, 12144433582, 12112118191, 12079365399, 12046168347, 12012543582, 11978484213, 11943992779,
  11909090969, 11873743008, 11837941752, 11801689693, 11764994258, 11727843242, 11690234215, 11652164709, 11613632246, 11574634306,
  11535173444, 11495247110, 11454847551, 11413972111, 11372623378, 11330798663, 11288505887, 11245731667, 11202457017, 11158689875,
  11114427358, 11069760158, 11024513972, 10978769084, 10932522478, 10885771099, 10838511848, 10790741584, 10742457122, 10693655233,
  10644326738, 10594474222, 10544094313, 10493183590, 10441738582, 10389755767, 10337225378, 10284149985, 10230525902, 10176349399,
  10121616665, 10066317374, 10010454080, 9954022816, 9897019521, 9839440083, 9781280323, 9722535992, 9663202770, 9603269338,
  9542738164, 9481604705, 9419864337, 9357512355, 9294543972, 9231042089, 9167075079, 9102461597, 9037211251, 8971303755,
  8904733603, 8837510576, 8769613580, 8701036815, 8631869391, 8562010109, 8491452781, 8420191124, 8348218693, 8275528925,
  8202115135, 8127987612, 8053122186, 7977511726, 7901148908, 7824044278, 7746172147, 7667524715, 7588112681, 7507909096,
  7426963144, 7345227955, 7262675262, 7179296048, 7095081024, 7010020682, 6924126119, 6837366411, 6749731263, 6661210120,
  6571792088, 6481488462, 6390265214, 6298110471, 6205012027, 6110991607, 6016020042, 5920031931, 5823067802, 5725101162,
  5626094874, 5526074775, 5424980681, 5322847991, 5219602283, 5115264731, 5009806514, 4903206778, 4795449582, 4686510618,
  4576364373, 4464991911, 4352369557, 4238472769, 4123277775, 4006752215, 3888892000, 3769641742, 3648969552, 3526841804,
  3403222694, 3278073948, 3151355702, 3023024308, 2893034238, 2761336041, 2627888144, 2492618543, 2355465282, 2216361153,
  2075232430, 1931998187, 1786569723, 1638848151, 1488727520, 1336076259, 1180752805, 1022594288, 861410100, 696976287,
  529019041, 357203001, 181100539, 0]

private def c172_out : List Nat :=
[0, 124041793, 247496611, 370364481, 492645423, 614339449, 735446567, 855966776, 975900071, 1095246440,
  1214005864, 1332178315, 1449763757, 1566762146, 1683173430, 1798997549, 1914234433, 2028884003, 2142946170, 2256420837,
  2369307896, 2481607230, 2593318709, 2704442195, 2814977539, 2924924579, 3034283141, 3143053041, 3251234080, 3358826048,
  3465828721, 3572241862, 3678065219, 3783298526, 3887941502, 3991993852, 4095455263, 4198325408, 4300603941, 4402290500,
  4503384704, 4603886153, 4703794429, 4803109094, 4901829689, 4999955734, 5097486726, 5194422139, 5290761424, 5386504005,
  5481649281, 5576196623, 5670145374, 5763494846, 5856244322, 5948393050, 6039940245, 6130885084, 6221226707, 6310964212,
  6400096654, 6488623042, 6576542336, 6663853443, 6750555213, 6836646434, 6922125826, 7006992035, 7091243625, 7174879066,
  7257896722, 7340294827, 7422074750, 7503237839, 7583785427, 7663718827, 7743039692, 7821749826, 7899850472, 7977342856,
  8054228161, 8130507577, 8206182277, 8281253415, 8355722129, 8429589512, 8502856667, 8575524677, 8647594608, 8719067508,
  8789944381, 8860226187, 8929913922, 8999008615, 9067511172, 9135422453, 9202743408, 9269474943, 9335617972, 9401173532,
  9466142444, 9530525483, 9594323434, 9657537122, 9720167294, 9782214680, 9843679992, 9904563922, 9964867143, 10024590341,
  10083734181, 10142299281, 10200286239, 10257695664, 10314528146, 10370784319, 10426464734, 10481569829, 10536100086, 10590055967,
  10643438458, 10696247527, 10748483608, 10800147115, 10851238443, 10901757966, 10951706037, 11001082989, 11049889134, 11098124729,
  11145790044, 11192885329, 11239410812, 11285366699, 11330753176, 11375570369, 11419818419, 11463497445, 11506607544, 11549148790,
  11591121196, 11632524790, 11673359577, 11713625538, 11753322631, 11792450789, 11831009921, 11868999912, 11906420581, 11943271762,
  11979553266, 12015264875, 12050406347, 12084977413, 12118978288, 12152409583, 12185270850, 12217561701, 12249281632, 12280430109,
  12311006659, 12341010689, 12370441575, 12399299215, 12427582920, 12455291968, 12482425605, 12508983044, 12534963465, 12560366013,
  12585189898, 12609434194, 12633097940, 12656180136, 12678679851, 12700596009, 12721927495, 12742673263, 12762832117, 12782403152,
  12801385198, 12819776926, 12837576963, 12854783889, 12871396238, 12887412617, 12902831461, 12917651154, 12931870029, 12945486364,
  12958498513, 12970904643, 12982702861, 12993891215, 13004467890, 13014430913, 13023777941, 13032506881, 13040615498, 13048101355,
  13054962177, 13061195355, 13066798499, 13071768801, 13076103593, 13079800053, 13082855257, 13085266203, 13087029766, 13088142691,
  13088601631, 13088403122, 13087543577, 13086019291, 13083826393, 13080961011, 13077418973, 13073195946, 13068287427, 13062688730,
  13056394975, 13049401078, 13041701731, 13033291392, 13024164263, 13014314339, 13003735231, 12992420227, 12980362263, 12967553888,
  12953987224, 12939653922, 12924545107, 12908651339, 12891962470, 12874467586, 12856154891, 12837011548, 12817023493, 12796175152,
  12774449092, 12751825495, 12728280521, 12704351182, 12680035774, 12655332565, 12630239815, 12604817363, 12579092455, 12552970670,
  12526450204, 12499524970, 12472197392, 12444465611, 12416327746, 12387781898, 12358821759, 12329449780, 12299664000, 12269462438,
  12238843091, 12207799415, 12176324780, 12144426228, 12112110886, 12079358143, 12046161140, 12012536424, 11978477104, 11943985719,
  11909083958, 11873736046, 11837934839, 11801682829, 11764987443, 11727836476, 11690227498, 11652158041, 11613625627, 11574627736,
  11535166923, 11495240638, 11454841128, 11413965737, 11372617053, 11330792387, 11288499660, 11245725489, 11202450888, 11158683795,
  11114421327, 11069754176, 11024508040, 10978763201, 10932516644, 10885765314, 10838506112, 10790735897, 10742451484, 10693649644,
  10644321198, 10594468731, 10544088871, 10493178197, 10441733238, 10389750472, 10337220132, 10284144788, 10230520754, 10176344301,
  10121611616, 10066312374, 10010449129, 9954017914, 9897014668, 9839435279, 9781275568, 9722531286, 9663198113, 9603264730,
  9542733605, 9481600195, 9419859876, 9357507943, 9294539609, 9231037775, 9167070814, 9102457381, 9037207084, 8971299637,
  8904729534, 8837506556, 8769609609, 8701032893, 8631865518, 8562006285, 8491449006, 8420187398, 8348215016, 8275525297,
  8202111556, 8127984082, 8053118705, 7977508294, 7901145525, 7824040944, 7746168862, 7667521479, 7588109494, 7507905958,
  7426960055, 7345224915, 7262672271, 7179293106, 7095078131, 7010017838, 6924123324, 6837363665, 6749728566, 6661207472,
  6571789489, 6481485912, 6390262713, 6298108019, 6205009624, 6110989253, 6016017737, 5920029675, 5823065595, 5725099004,
  5626092765, 5526072715, 5424978670, 5322846029, 5219600370, 5115262867, 5009804699, 4903205012, 4795447865, 4686508950,
  4576362754, 4464990341, 4352368036, 4238471297, 4123276352, 4006750841, 3888890675, 3769640467, 3648968326, 3526840627,
  3403221566, 3278072869, 3151354672, 3023023327, 2893033306, 2761335158, 2627887310, 2492617758, 2355464546, 2216360466,
  2075231792, 1931997598, 1786569183, 1638847660, 1488727078, 1336075866, 1180752461, 1022593993, 861409854, 696976091,
  529018894, 357202903, 181100490, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 413 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 283 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 77943735 78547950 1000000 tailC_130_1024 283 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 167436732079 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    167436732079 * 604215 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 413, (runPrimalTours 413 130 1024 60 (gsInitList180 413)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 413) (b := 130) (epsP := 1024) (s_sub_b := 283) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 77943735) (bp := 78547950) (p := 604215) (q := 1000000)
    (D := 1000000000) (A := 167436732079) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 413 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 241) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 413 172 44000 4 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 241) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 413 172 44000 18 u130 = c172_out := by
  have ha0 : runPrimalTours 413 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 413 172 44000 18 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 413 172 44000 t u130) (show (18 : Nat) = 14 + 4 from rfl)).trans
      ((runPrimalTours_add 413 172 44000 14 4 u130).trans
        ((congrArg (runPrimalTours 413 172 44000 4) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 413 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 413 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 124041789 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 413 W14_D_FIN W14_EPS_172 (runCone 413 w14OuterCone c172_out) = 124041789 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 124041789 D24 (403154 * 403154) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 413 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 413 413 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 413 413 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 413, (gsSchedUQ24_180 413 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 413 w14OuterStages = (runPrimalTours 413 172 W14_EPS_172 18 (runPrimalTours 413 130 W14_EPS_PRE 60 (gsInitList180 413))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 413 w14OuterStages = (runPrimalTours 413 172 44000 18 (runPrimalTours 413 130 1024 60 (gsInitList180 413))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 18 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 413 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 413) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 413) (le_refl 413)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 413) (le_refl 413)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 124041789 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 413 W14_D_FIN W14_EPS_172
            (runCone 413 w14OuterCone (gsSchedUQ24_180 413 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 413 W14_D_FIN W14_EPS_172 (runCone 413 w14OuterCone c172_out) := hmono_n
      _ = 124041789 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((124041789 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((403154 * 403154 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
