import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 445` Hermite Multiplier (`gamma = 530446 / 10000 = 53.044600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x24` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `133248343` (`gamma_exact = 53.043380 <= 53.044600`).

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
def W14_GAMMA_NUM : Nat := 530446
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 24 W14_EPS_172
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
[0, 1121494272, 2237936768, 3349327488, 4455666432, 5556953600, 6653188992, 7744372608, 8830504448, 9911584512,
  10987612800, 12058589312, 13124514048, 14185387008, 15241208192, 16291977600, 17337695232, 18378361088, 19413975168, 20444537472,
  21470048000, 22490506752, 23505913728, 24516268928, 25521572352, 26521824000, 27517023872, 28507171968, 29492268288, 30472312832,
  31447305600, 32417246592, 33382135808, 34341973248, 35296758912, 36246492800, 37191174912, 38130805248, 39065383808, 39994910592,
  40919385600, 41838808832, 42753180288, 43662499968, 44566767872, 45465984000, 46360148352, 47249260928, 48133321728, 49012330752,
  49886288000, 50755193472, 51619047168, 52477849088, 53331599232, 54180297600, 55023944192, 55862539008, 56696082048, 57524573312,
  58348012800, 59166400512, 59979736448, 60788020608, 61591252992, 62389433600, 63182562432, 63970639488, 64753664768, 65531638272,
  66304560000, 67072429952, 67835248128, 68593014528, 69345729152, 70093392000, 70836003072, 71573562368, 72306069888, 73033525632,
  73755929600, 74473281792, 75185582208, 75892830848, 76595027712, 77292172800, 77984266112, 78671307648, 79353297408, 80030235392,
  80702121600, 81368956032, 82030738688, 82687469568, 83339148672, 83985776000, 84627351552, 85263875328, 85895347328, 86521767552,
  87143136000, 87759452672, 88370717568, 88976930688, 89578092032, 90174201600, 90765259392, 91351265408, 91932219648, 92508122112,
  93078972800, 93644771712, 94205518848, 94761214208, 95311857792, 95857449600, 96397989632, 96933477888, 97463914368, 97989299072,
  98509632000, 99024913152, 99535142528, 100040320128, 100540445952, 101035520000, 101525542272, 102010512768, 102490431488, 102965298432,
  103435113600, 103899876992, 104359588608, 104814248448, 105263856512, 105708412800, 106147917312, 106582370048, 107011771008, 107436120192,
  107855417600, 108269663232, 108678857088, 109082999168, 109482089472, 109876128000, 110265114752, 110649049728, 111027932928, 111401764352,
  111770544000, 112134271872, 112492947968, 112846572288, 113195144832, 113538665600, 113877134592, 114210551808, 114538917248, 114862230912,
  115180492800, 115493702912, 115801861248, 116104967808, 116403022592, 116696025600, 116983976832, 117266876288, 117544723968, 117817519872,
  118085264000, 118347956352, 118605596928, 118858185728, 119105722752, 119348208000, 119585641472, 119818023168, 120045353088, 120267631232,
  120484857600, 120697032192, 120904155008, 121106226048, 121303245312, 121495212800, 121682128512, 121863992448, 122040804608, 122212564992,
  122379273600, 122540930432, 122697535488, 122849088768, 122995590272, 123137040000, 123273437952, 123404784128, 123531078528, 123652321152,
  123768512000, 123879651072, 123985738368, 124086773888, 124182757632, 124273689600, 124359569792, 124440398208, 124516174848, 124586899712,
  124652572800, 124713194112, 124768763648, 124819281408, 124864747392, 124905161600, 124940524032, 124970834688, 124996093568, 125016300672,
  125031456000, 125041559552, 125046611328, 125046611328, 125041559552, 125031456000, 125016300672, 124996093568, 124970834688, 124940524032,
  124905161600, 124864747392, 124819281408, 124768763648, 124713194112, 124652572800, 124586899712, 124516174848, 124440398208, 124359569792,
  124273689600, 124182757632, 124086773888, 123985738368, 123879651072, 123768512000, 123652321152, 123531078528, 123404784128, 123273437952,
  123137040000, 122995590272, 122849088768, 122697535488, 122540930432, 122379273600, 122212564992, 122040804608, 121863992448, 121682128512,
  121495212800, 121303245312, 121106226048, 120904155008, 120697032192, 120484857600, 120267631232, 120045353088, 119818023168, 119585641472,
  119348208000, 119105722752, 118858185728, 118605596928, 118347956352, 118085264000, 117817519872, 117544723968, 117266876288, 116983976832,
  116696025600, 116403022592, 116104967808, 115801861248, 115493702912, 115180492800, 114862230912, 114538917248, 114210551808, 113877134592,
  113538665600, 113195144832, 112846572288, 112492947968, 112134271872, 111770544000, 111401764352, 111027932928, 110649049728, 110265114752,
  109876128000, 109482089472, 109082999168, 108678857088, 108269663232, 107855417600, 107436120192, 107011771008, 106582370048, 106147917312,
  105708412800, 105263856512, 104814248448, 104359588608, 103899876992, 103435113600, 102965298432, 102490431488, 102010512768, 101525542272,
  101035520000, 100540445952, 100040320128, 99535142528, 99024913152, 98509632000, 97989299072, 97463914368, 96933477888, 96397989632,
  95857449600, 95311857792, 94761214208, 94205518848, 93644771712, 93078972800, 92508122112, 91932219648, 91351265408, 90765259392,
  90174201600, 89578092032, 88976930688, 88370717568, 87759452672, 87143136000, 86521767552, 85895347328, 85263875328, 84627351552,
  83985776000, 83339148672, 82687469568, 82030738688, 81368956032, 80702121600, 80030235392, 79353297408, 78671307648, 77984266112,
  77292172800, 76595027712, 75892830848, 75185582208, 74473281792, 73755929600, 73033525632, 72306069888, 71573562368, 70836003072,
  70093392000, 69345729152, 68593014528, 67835248128, 67072429952, 66304560000, 65531638272, 64753664768, 63970639488, 63182562432,
  62389433600, 61591252992, 60788020608, 59979736448, 59166400512, 58348012800, 57524573312, 56696082048, 55862539008, 55023944192,
  54180297600, 53331599232, 52477849088, 51619047168, 50755193472, 49886288000, 49012330752, 48133321728, 47249260928, 46360148352,
  45465984000, 44566767872, 43662499968, 42753180288, 41838808832, 40919385600, 39994910592, 39065383808, 38130805248, 37191174912,
  36246492800, 35296758912, 34341973248, 33382135808, 32417246592, 31447305600, 30472312832, 29492268288, 28507171968, 27517023872,
  26521824000, 25521572352, 24516268928, 23505913728, 22490506752, 21470048000, 20444537472, 19413975168, 18378361088, 17337695232,
  16291977600, 15241208192, 14185387008, 13124514048, 12058589312, 10987612800, 9911584512, 8830504448, 7744372608, 6653188992,
  5556953600, 4455666432, 3349327488, 2237936768, 1121494272, 0]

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
[0, 161002450, 321285738, 480849903, 639694986, 797821026, 955228063, 1111916137, 1267885287, 1423135553,
  1577666974, 1731479588, 1884573434, 2036948548, 2188604966, 2339542724, 2489761855, 2639262393, 2788044369, 2936107813,
  3083452754, 3230079218, 3375987229, 3521176810, 3665647981, 3809400760, 3952435162, 4094751199, 4236348880, 4377228211,
  4517389195, 4656831831, 4795556113, 4933562033, 5070849578, 5207418730, 5343269466, 5478401758, 5612815573, 5746510873,
  5879487613, 6011745741, 6143285200, 6274105925, 6404207844, 6533590877, 6662254935, 6790199922, 6917425731, 7043932247,
  7169719343, 7294786881, 7419134713, 7542762678, 7665670601, 7787858293, 7909325550, 8030072152, 8150097861, 8269402456,
  8387985735, 8505847514, 8622987624, 8739405913, 8855102244, 8970076502, 9084328580, 9197858388, 9310665850, 9422750904,
  9534113501, 9644753606, 9754671197, 9863866264, 9972338809, 10080088845, 10187116398, 10293421504, 10399004209, 10503864570,
  10608002653, 10711418535, 10814112300, 10916084042, 11017333863, 11117861873, 11217668189, 11316752937, 11415116248, 11512758260,
  11609679118, 11705878972, 11801357979, 11896116299, 11990154098, 12083471546, 12176068817, 12267946089, 12359103544, 12449541372,
  12539259774, 12628258954, 12716539116, 12804100466, 12890943210, 12977067555, 13062473706, 13147161868, 13231132251, 13314385063,
  13396920510, 13478738795, 13559840120, 13640224682, 13719892675, 13798844291, 13877079717, 13954599136, 14031402727, 14107490662,
  14182863110, 14257520233, 14331462188, 14404689124, 14477201187, 14548998516, 14620081242, 14690449488, 14760103367, 14829042983,
  14897268432, 14964779799, 15031577158, 15097660571, 15163030090, 15227685756, 15291627596, 15354855624, 15417369841, 15479170235,
  15540256780, 15600629433, 15660288137, 15719232818, 15777463383, 15834979725, 15891781715, 15947869209, 16003242040, 16057900023,
  16111842950, 16165070592, 16217582697, 16269378990, 16320459171, 16370822914, 16420469867, 16469399651, 16517611857, 16565106048,
  16611881755, 16657938478, 16703275684, 16747892803, 16791789229, 16834964317, 16877417383, 16919147699, 16960154495, 17000436953,
  17039994208, 17078825343, 17116929388, 17154305313, 17190952030, 17226868385, 17262053155, 17296505044, 17330222678, 17363204598,
  17395449252, 17426954989, 17457720049, 17487742549, 17517020473, 17545551652, 17573333741, 17600364185, 17626645107, 17652178675,
  17676966938, 17701011781, 17724315137, 17746878902, 17768705655, 17789796615, 17810153607, 17829778422, 17848672811, 17866838489,
  17884277133, 17900990383, 17916979842, 17932247030, 17946793475, 17960620666, 17973730057, 17986123062, 17997801058, 18008765335,
  18019017195, 18028557900, 18037388675, 18045510705, 18052925087, 18059632929, 18065635300, 18070933230, 18075527709, 18079419688,
  18082610078, 18085099748, 18086889476, 18087980051, 18088372221, 18088066694, 18087064136, 18085365171, 18082971056, 18079883564,
  18076103059, 18071629977, 18066464595, 18060607145, 18054057932, 18046817097, 18038884735, 18030261626, 18020947766, 18010943103,
  18000247537, 17988860920, 17976783054, 17964013691, 17950552665, 17936399625, 17921554168, 17906015837, 17889784260, 17872858871,
  17855239049, 17836924258, 17817913761, 17798207204, 17777803875, 17756702851, 17734903147, 17712403713, 17689203435, 17665301292,
  17640696035, 17615386343, 17589370826, 17562648021, 17535216562, 17507074833, 17478221138, 17448653701, 17418370928, 17387371011,
  17355651654, 17323210891, 17290046567, 17256156258, 17221537757, 17186188413, 17150105866, 17113287203, 17075729696, 17037430416,
  16998386297, 16958594175, 16918050722, 16876752441, 16834695716, 16791876777, 16748291694, 16703936385, 16658806552, 16612897897,
  16566205732, 16518725157, 16470451055, 16421378071, 16371500598, 16320812767, 16269308418, 16216981089, 16163823989, 16109830060,
  16054991746, 15999301072, 15942749611, 15885328434, 15827028060, 15767838401, 15707748689, 15646747426, 15584822194, 15521959586,
  15458145052, 15393362696, 15327595031, 15260822616, 15193023607, 15124173093, 15054241377, 14983834013, 14912958923, 14841602728,
  14769746444, 14697398012, 14624554551, 14551306757, 14477480329, 14403155554, 14328329419, 14252998872, 14177160817, 14100812117,
  14023949589, 13946570008, 13868664198, 13790234747, 13711278287, 13631791400, 13551770619, 13471212425, 13390107055, 13308457082,
  13226258825, 13143508558, 13060202473, 12976330247, 12891894440, 12806891088, 12721316136, 12635165475, 12548434930, 12461120257,
  12373217140, 12284714266, 12195614107, 12105912125, 12015603701, 11924684135, 11833148646, 11741080140, 11648546995, 11555367873,
  11461552386, 11367080255, 11271945979, 11176159346, 11079699268, 10982559952, 10884830514, 10786409762, 10687291515, 10587469497,
  10486937270, 10385688279, 10283715847, 10181030271, 10077607388, 9973440077, 9868521022, 9762860778, 9656433664, 9549231891,
  9441266167, 9332509554, 9223011245, 9112724381, 9001620706, 8889691215, 8776926630, 8663317455, 8548874800, 8433567754,
  8317386035, 8200319103, 8082356077, 7963508269, 7843741665, 7723044408, 7601404310, 7478843113, 7355331667, 7230804589,
  7105302427, 6978798709, 6851256320, 6722701119, 6593072946, 6462407225, 6330629561, 6197761155, 6063773215, 5928644918,
  5792360354, 5654895250, 5516224129, 5376328094, 5235183510, 5092765877, 4949051471, 4804007981, 4657631371, 4509866310,
  4360680969, 4210041790, 4057913039, 3904256521, 3749032456, 3592197289, 3433705595, 3273508035, 3111563163, 2947799115,
  2782154093, 2614561068, 2444946518, 2273229754, 2099322351, 1923125747, 1744534382, 1563417161, 1379633119, 1193020154,
  1003388680, 810516176, 614130982, 413901320, 209406723, 0]

private def eVec130 : List Nat :=
[0, 10994972, 21940121, 32835084, 43679499, 54473013, 65215274, 75905934, 86544652, 97131089,
  107664910, 118145785, 128573389, 138947399, 149267499, 159533374, 169744716, 179901218, 190002581, 200048506,
  210038700, 219972876, 229850747, 239672032, 249436456, 259143744, 268793628, 278385843, 287920127, 297396223,
  306813878, 316172842, 325472870, 334713719, 343895153, 353016936, 362078838, 371080633, 380022097, 388903012,
  397723162, 406482335, 415180323, 423816921, 432391929, 440905150, 449356389, 457745457, 466072168, 474336337,
  482537786, 490676339, 498751823, 506764069, 514712911, 522598188, 530419740, 538177411, 545871050, 553500511,
  561065653, 568566343, 576002452, 583373858, 590680445, 597922101, 605098720, 612210203, 619256455, 626237387,
  633152914, 640002958, 646787445, 653506305, 660159475, 666746896, 673268514, 679724279, 686114145, 692438074,
  698696029, 704887978, 711013896, 717073759, 723067548, 728995250, 734856855, 740652356, 746381752, 752045045,
  757642240, 763173348, 768638381, 774037356, 779370295, 784637222, 789838165, 794973155, 800042227, 805045419,
  809982773, 814854333, 819660147, 824400267, 829074746, 833683643, 838227016, 842704930, 847117450, 851464645,
  855746588, 859963353, 864115017, 868201659, 872223364, 876180214, 880072300, 883899709, 887662536, 891360875,
  894994823, 898564481, 902069949, 905511333, 908888739, 912202274, 915452051, 918638181, 921760779, 924819962,
  927815850, 930748561, 933618220, 936424951, 939168879, 941850132, 944468841, 947025138, 949519154, 951951024,
  954320887, 956628878, 958875138, 961059807, 963183029, 965244947, 967245707, 969185455, 971064340, 972882511,
  974640118, 976337315, 977974253, 979551088, 981067976, 982525072, 983922536, 985260526, 986539203, 987758727,
  988919261, 990020968, 991064013, 992048561, 992974777, 993842829, 994652885, 995405114, 996099684, 996736767,
  997316534, 997839157, 998304808, 998713662, 999065891, 999361671, 999601178, 999784587, 999912075, 999983820,
  1000000000, 999960793, 999866378, 999716934, 999512643, 999253684, 998940238, 998572487, 998150848, 997675737,
  997147563, 996566737, 995933662, 995248740, 994512371, 993724950, 992886870, 991998520, 991060287, 990072555,
  989035705, 987950114, 986816158, 985634208, 984404634, 983127801, 981804074, 980433814, 979017377, 977555120,
  976047394, 974494550, 972896935, 971254893, 969568766, 967838892, 966065609, 964249250, 962390147, 960488629,
  958545021, 956559647, 954532830, 952464887, 950356135, 948206888, 946017457, 943788151, 941519278, 939211142,
  936864044, 934478284, 932054160, 929591966, 927091997, 924554541, 921979889, 919368324, 916720133, 914035596,
  911314993, 908558601, 905766696, 902939551, 900077437, 897180622, 894249375, 891283959, 888284638, 885251672,
  882185321, 879085841, 875953486, 872788510, 869591164, 866361696, 863100354, 859807383, 856483027, 853127526,
  849741120, 846324047, 842876543, 839398842, 835891176, 832353776, 828786870, 825190686, 821565449, 817911381,
  814228706, 810517642, 806778409, 803011222, 799216298, 795393850, 791544088, 787667223, 783763465, 779833019,
  775876090, 771892884, 767883601, 763848442, 759787607, 755701293, 751589696, 747453009, 743291428, 739105142,
  734894342, 730659216, 726399952, 722116736, 717809750, 713479180, 709125205, 704748005, 700347760, 695924647,
  691478842, 687010518, 682519851, 678007010, 673472167, 668915492, 664337151, 659737312, 655116140, 650473799,
  645810453, 641126262, 636421386, 631695986, 626950219, 622184241, 617398209, 612612177, 607826145, 603040113,
  598254081, 593468049, 588682017, 583895985, 579109953, 574323921, 569537889, 564751857, 559965825, 555179793,
  550393761, 545607729, 540821697, 536035665, 531249633, 526463601, 521677569, 516891537, 512105505, 507319473,
  502533441, 497747409, 492961377, 488175345, 483389313, 478603281, 473817249, 469031217, 464245185, 459459153,
  454673121, 449887089, 445101057, 440315025, 435528993, 430742961, 425956929, 421170897, 416384865, 411598833,
  406812801, 402026769, 397240737, 392454705, 387668673, 382882640, 378096607, 373310574, 368524541, 363738508,
  358952475, 354166442, 349380409, 344594376, 339808343, 335022310, 330236277, 325450244, 320664211, 315878178,
  311092145, 306306112, 301520079, 296734046, 291948013, 287161980, 282375947, 277589914, 272803881, 268017848,
  263231815, 258445782, 253659749, 248873716, 244087683, 239301650, 234515617, 229729584, 224943551, 220157518,
  215371485, 210585452, 205799419, 201013386, 196227353, 191441320, 186655287, 181869254, 177083221, 172297188,
  167511155, 162725122, 157939089, 153153056, 148367023, 143580990, 138794957, 134008924, 129222891, 124436858,
  119650825, 114864792, 110078759, 105292726, 100506693, 95720660, 90934627, 86148594, 81362561, 76576528,
  71790495, 67004462, 62218429, 57432396, 52646363, 47860330, 43074297, 38288264, 33502231, 28716198,
  23930165, 19144132, 14358099, 9572066, 4786033, 0]

private def u130 : List Nat :=
[0, 161002451, 321285739, 480849904, 639694987, 797821027, 955228064, 1111916138, 1267885288, 1423135554,
  1577666975, 1731479589, 1884573435, 2036948549, 2188604967, 2339542725, 2489761856, 2639262394, 2788044370, 2936107814,
  3083452755, 3230079219, 3375987230, 3521176811, 3665647982, 3809400761, 3952435163, 4094751200, 4236348881, 4377228212,
  4517389196, 4656831832, 4795556114, 4933562034, 5070849579, 5207418731, 5343269467, 5478401759, 5612815574, 5746510874,
  5879487614, 6011745742, 6143285201, 6274105926, 6404207845, 6533590878, 6662254936, 6790199923, 6917425732, 7043932248,
  7169719344, 7294786882, 7419134714, 7542762680, 7665670603, 7787858295, 7909325552, 8030072154, 8150097863, 8269402458,
  8387985737, 8505847516, 8622987626, 8739405915, 8855102246, 8970076504, 9084328582, 9197858390, 9310665852, 9422750906,
  9534113503, 9644753608, 9754671199, 9863866266, 9972338811, 10080088847, 10187116400, 10293421506, 10399004211, 10503864572,
  10608002655, 10711418537, 10814112302, 10916084044, 11017333865, 11117861875, 11217668191, 11316752939, 11415116250, 11512758262,
  11609679120, 11705878974, 11801357981, 11896116301, 11990154100, 12083471548, 12176068819, 12267946091, 12359103546, 12449541374,
  12539259776, 12628258956, 12716539118, 12804100468, 12890943212, 12977067557, 13062473708, 13147161870, 13231132253, 13314385065,
  13396920512, 13478738797, 13559840122, 13640224684, 13719892677, 13798844293, 13877079719, 13954599138, 14031402729, 14107490664,
  14182863112, 14257520235, 14331462190, 14404689126, 14477201189, 14548998518, 14620081244, 14690449490, 14760103369, 14829042985,
  14897268434, 14964779801, 15031577160, 15097660573, 15163030092, 15227685758, 15291627598, 15354855626, 15417369843, 15479170237,
  15540256782, 15600629435, 15660288139, 15719232820, 15777463385, 15834979727, 15891781717, 15947869211, 16003242042, 16057900025,
  16111842952, 16165070594, 16217582699, 16269378992, 16320459173, 16370822916, 16420469869, 16469399653, 16517611859, 16565106050,
  16611881757, 16657938480, 16703275686, 16747892805, 16791789231, 16834964319, 16877417385, 16919147701, 16960154497, 17000436955,
  17039994210, 17078825345, 17116929390, 17154305315, 17190952032, 17226868387, 17262053157, 17296505046, 17330222680, 17363204600,
  17395449254, 17426954991, 17457720051, 17487742551, 17517020475, 17545551654, 17573333743, 17600364187, 17626645109, 17652178677,
  17676966940, 17701011783, 17724315139, 17746878904, 17768705657, 17789796617, 17810153609, 17829778424, 17848672813, 17866838491,
  17884277135, 17900990385, 17916979844, 17932247032, 17946793477, 17960620668, 17973730059, 17986123064, 17997801060, 18008765337,
  18019017197, 18028557902, 18037388677, 18045510707, 18052925089, 18059632931, 18065635302, 18070933232, 18075527711, 18079419690,
  18082610080, 18085099750, 18086889478, 18087980053, 18088372223, 18088066696, 18087064138, 18085365173, 18082971058, 18079883566,
  18076103061, 18071629979, 18066464597, 18060607147, 18054057934, 18046817099, 18038884737, 18030261628, 18020947768, 18010943105,
  18000247539, 17988860922, 17976783056, 17964013693, 17950552667, 17936399627, 17921554170, 17906015839, 17889784262, 17872858873,
  17855239051, 17836924260, 17817913763, 17798207206, 17777803877, 17756702853, 17734903149, 17712403715, 17689203437, 17665301294,
  17640696037, 17615386345, 17589370828, 17562648023, 17535216564, 17507074835, 17478221140, 17448653703, 17418370930, 17387371013,
  17355651656, 17323210893, 17290046569, 17256156260, 17221537759, 17186188415, 17150105868, 17113287205, 17075729698, 17037430418,
  16998386299, 16958594177, 16918050724, 16876752443, 16834695718, 16791876779, 16748291696, 16703936387, 16658806554, 16612897899,
  16566205734, 16518725159, 16470451057, 16421378073, 16371500600, 16320812769, 16269308420, 16216981091, 16163823991, 16109830062,
  16054991748, 15999301074, 15942749613, 15885328436, 15827028062, 15767838403, 15707748691, 15646747428, 15584822196, 15521959588,
  15458145054, 15393362698, 15327595033, 15260822618, 15193023609, 15124173095, 15054241379, 14983834015, 14912958925, 14841602730,
  14769746446, 14697398014, 14624554553, 14551306759, 14477480331, 14403155556, 14328329421, 14252998874, 14177160819, 14100812119,
  14023949591, 13946570010, 13868664200, 13790234749, 13711278289, 13631791402, 13551770621, 13471212427, 13390107057, 13308457084,
  13226258827, 13143508559, 13060202474, 12976330248, 12891894441, 12806891089, 12721316137, 12635165476, 12548434931, 12461120258,
  12373217141, 12284714267, 12195614108, 12105912126, 12015603702, 11924684136, 11833148647, 11741080141, 11648546996, 11555367874,
  11461552387, 11367080256, 11271945980, 11176159347, 11079699269, 10982559953, 10884830515, 10786409763, 10687291516, 10587469498,
  10486937271, 10385688280, 10283715848, 10181030272, 10077607389, 9973440078, 9868521023, 9762860779, 9656433665, 9549231892,
  9441266168, 9332509555, 9223011246, 9112724382, 9001620707, 8889691216, 8776926631, 8663317456, 8548874801, 8433567755,
  8317386036, 8200319104, 8082356078, 7963508270, 7843741666, 7723044409, 7601404311, 7478843114, 7355331668, 7230804590,
  7105302428, 6978798710, 6851256321, 6722701120, 6593072947, 6462407226, 6330629562, 6197761156, 6063773216, 5928644919,
  5792360355, 5654895251, 5516224130, 5376328095, 5235183511, 5092765878, 4949051472, 4804007982, 4657631372, 4509866311,
  4360680970, 4210041791, 4057913040, 3904256522, 3749032457, 3592197290, 3433705596, 3273508036, 3111563164, 2947799116,
  2782154094, 2614561069, 2444946519, 2273229755, 2099322352, 1923125748, 1744534383, 1563417162, 1379633120, 1193020155,
  1003388681, 810516177, 614130983, 413901321, 209406724, 0]

private def c172_m0 : List Nat :=
[0, 133249320, 265908739, 397978379, 529458362, 660348809, 790649840, 920361573, 1049484125, 1178017612,
  1305962148, 1433317844, 1560084811, 1686263156, 1811852986, 1936854407, 2061267528, 2185092456, 2308329294, 2430978142,
  2553039095, 2674512247, 2795397686, 2915695497, 3035405764, 3154528566, 3273063977, 3391012067, 3508372900, 3625146536,
  3741333029, 3856932428, 3971944777, 4086370113, 4200208469, 4313459870, 4426124336, 4538201880, 4649692510, 4760596225,
  4870913020, 4980642883, 5089785794, 5198341725, 5306310641, 5413692498, 5520487244, 5626694818, 5732315150, 5837348162,
  5941793765, 6045651862, 6148922345, 6251605095, 6353699984, 6455206874, 6556125615, 6656456046, 6756197993, 6855351271,
  6953915682, 7051891016, 7149277048, 7246073542, 7342280245, 7437896892, 7532923202, 7627358879, 7721203612, 7814457072,
  7907118913, 7999188774, 8090666273, 8181551012, 8271842571, 8361540513, 8450644378, 8539153687, 8627067937, 8714386602,
  8801109132, 8887234952, 8972763460, 9057694028, 9142025999, 9225758685, 9308891368, 9391423297, 9473353687, 9554681715,
  9635406520, 9715527201, 9795042813, 9873952365, 9952254816, 10029949074, 10107033989, 10183508348, 10259370872, 10334620207,
  10409254916, 10483273470, 10556674233, 10629455439, 10701618456, 10773164634, 10844095304, 10914411780, 10984115716, 11053208915,
  11121692620, 11189568057, 11256836409, 11323498866, 11389556601, 11455010769, 11519862507, 11584112908, 11647763075, 11710814091,
  11773267023, 11835122918, 11896382781, 11957047572, 12017118285, 12076595952, 12135481477, 12193775720, 12251479632, 12308594119,
  12365120095, 12421058596, 12476410444, 12531176414, 12585357291, 12638953899, 12691966987, 12744397284, 12796245501, 12847512331,
  12898198448, 12948304536, 12997831262, 13046779243, 13095149076, 13142941372, 13190156720, 13236795754, 13282859026, 13328346973,
  13373260077, 13417598800, 13461364129, 13504556031, 13547174940, 13589221271, 13630695418, 13671597755, 13711928636, 13751688393,
  13790877339, 13829495731, 13867543839, 13905021912, 13941930179, 13978268846, 14014038098, 14049238062, 14083868879, 14117930668,
  14151423526, 14184347526, 14216702682, 14248489022, 14279706551, 14310355250, 14340435076, 14369945963, 14398887821, 14427260533,
  14455063919, 14482297814, 14508962028, 14535056343, 14560580518, 14585534283, 14609917853, 14633731838, 14656975792, 14679649326,
  14701751936, 14723283089, 14744242311, 14764629009, 14784442560, 14803682861, 14822349223, 14840440925, 14857957213, 14874897299,
  14891260363, 14907045551, 14922252072, 14936879001, 14950925376, 14964390198, 14977272535, 14989571312, 15001285414, 15012413795,
  15022955258, 15032908899, 15042273548, 15051047875, 15059230508, 15066820027, 15073814966, 15080213932, 15086015359, 15091217632,
  15095819084, 15099817993, 15103212713, 15106001411, 15108182194, 15109753110, 15110712344, 15111057923, 15110787504, 15109898994,
  15108390158, 15106258559, 15103501922, 15100117638, 15096103317, 15091456151, 15086173472, 15080252459, 15073690186, 15066483653,
  15058629734, 15050125174, 15040966627, 15031150628, 15020673590, 15009531809, 14997721413, 14985238530, 14972078989, 14958238456,
  14943712428, 14928496220, 14912584951, 14895973538, 14878656672, 14860628811, 14841884158, 14822416707, 14802220070, 14781287534,
  14759612036, 14737186125, 14714001921, 14690051077, 14665324718, 14639813404, 14613506986, 14586394551, 14558464302, 14529703403,
  14500097790, 14469631889, 14438288267, 14406047105, 14372884564, 14339337658, 14305404682, 14271083906, 14236373588, 14201333568,
  14165991092, 14130251739, 14094113706, 14057570904, 14020625758, 13983276409, 13945520977, 13907357561, 13868779854, 13829790307,
  13790386960, 13750567830, 13710330916, 13669669673, 13628577470, 13587061351, 13545128441, 13502758130, 13459943559, 13416701276,
  13373024388, 13328915435, 13284396107, 13239430628, 13194011854, 13148142276, 13101829323, 13055060789, 13007834244, 12960147219,
  12911997237, 12863381779, 12814303398, 12764759546, 12714742469, 12664249511, 12613283260, 12561841027, 12509930732, 12457538994,
  12404646825, 12351262165, 12297382130, 12243097412, 12188233708, 12132871301, 12077007177, 12020638279, 11963761510, 11906373728,
  11848471748, 11790052340, 11731106327, 11671636292, 11611638864, 11551110622, 11490048096, 11428447762, 11366299855, 11303606943,
  11240365341, 11176571320, 11112221068, 11047304258, 10981823446, 10915774663, 10849153850, 10781956894, 10714179615, 10645817766,
  10576867025, 10507316074, 10437167381, 10366416403, 10295058516, 10223089015, 10150503114, 10077383713, 10003799184, 9929568184,
  9854700319, 9779175305, 9702987635, 9626147090, 9548632576, 9470438293, 9391653351, 9312176551, 9232001705, 9151122529,
  9069532580, 8987225293, 8904193984, 8820448942, 8735965997, 8650738019, 8564757683, 8478035535, 8390545885, 8302280934,
  8213251381, 8123430278, 8032866807, 7941514099, 7849343887, 7756347155, 7662514613, 7567836752, 7472324670, 7375947443,
  7278694776, 7180556114, 7081520563, 6981599419, 6880758652, 6778986390, 6676270428, 6572632490, 6468043407, 6362437778,
  6255856131, 6148271972, 6039648166, 5930010548, 5819298935, 5707548726, 5594685499, 5480730428, 5365654692, 5249437438,
  5132062724, 5013506242, 4893742479, 4772752499, 4650512627, 4526998320, 4402185807, 4276042729, 4148564996, 4019697220,
  3889407511, 3757662245, 3624425616, 3489659352, 3353323588, 3215374676, 3075767088, 2934451372, 2791385956, 2646498837,
  2499728057, 2351006409, 2200260167, 2047408405, 1892362422, 1735023332, 1575285183, 1413016403, 1248075431, 1080299396,
  909497690, 735446359, 557871595, 376438037, 190718057, 0]

private def c172_out : List Nat :=
[0, 133248344, 265906793, 397975469, 529454494, 660343989, 790644074, 920354867, 1049476485, 1178009044,
  1305952658, 1433307438, 1560073495, 1686250937, 1811839870, 1936840400, 2061252636, 2185076685, 2308312650, 2430960631,
  2553020724, 2674493022, 2795377614, 2915674584, 3035384016, 3154505989, 3273040577, 3390987850, 3508347873, 3625120705,
  3741306400, 3856905008, 3971916572, 4086341130, 4200178713, 4313429348, 4426093054, 4538169845, 4649659728, 4760562702,
  4870878762, 4980607896, 5089750085, 5198305301, 5306273508, 5413654662, 5520448711, 5626655595, 5732275244, 5837307579,
  5941752511, 6045609943, 6148879768, 6251561867, 6353656111, 6455162362, 6556080471, 6656410276, 6756151604, 6855304269,
  6953868074, 7051842808, 7149228246, 7246024152, 7342230274, 7437846346, 7532872088, 7627307203, 7721151380, 7814404290,
  7907065589, 7999134913, 8090611882, 8181496097, 8271787139, 8361484570, 8450587931, 8539096742, 8627010500, 8714328679,
  8801050730, 8887176077, 8972704119, 9057634227, 9141965744, 9225697983, 9308830225, 9391361720, 9473291681, 9554619287,
  9635343676, 9715463948, 9794979157, 9873888312, 9952190373, 10029884247, 10106968784, 10183442772, 10259304931, 10334553907,
  10409188264, 10483206471, 10556606893, 10629387765, 10701550454, 10773096310, 10844026664, 10914342830, 10984046462, 11053139363,
  11121622776, 11189497927, 11256765999, 11323428182, 11389485649, 11454939554, 11519791035, 11584041186, 11647691108, 11710741885,
  11773194583, 11835050250, 11896309891, 11956974465, 12017044967, 12076522428, 12135407752, 12193701800, 12251405522, 12308519824,
  12365045621, 12420983948, 12476335627, 12531101433, 12585282152, 12638878607, 12691891547, 12744321701, 12796169780, 12847436477,
  12898122466, 12948228432, 12997755040, 13046702908, 13095072633, 13142864826, 13190080076, 13236719017, 13282782200, 13328270063,
  13373183088, 13417521737, 13461286996, 13504478833, 13547097682, 13589143957, 13630618053, 13671520344, 13711851183, 13751610903,
  13790799816, 13829418179, 13867466262, 13904944315, 13941852566, 13978191222, 14013960467, 14049160428, 14083791246, 14117853041,
  14151345909, 14184269923, 14216625097, 14248411459, 14279629014, 14310277743, 14340357604, 14369868530, 14398810430, 14427183189,
  14454986626, 14482220576, 14508884848, 14534979226, 14560503467, 14585457302, 14609840946, 14633655009, 14656899045, 14679572665,
  14701675365, 14723206611, 14744165930, 14764552728, 14784366383, 14803606792, 14822273266, 14840365083, 14857881489, 14874821697,
  14891184887, 14906970204, 14922176858, 14936803923, 14950850437, 14964315402, 14977197886, 14989496813, 15001211068, 15012339605,
  15022881228, 15032835032, 15042199847, 15050974344, 15059157150, 15066746845, 15073741963, 15080141111, 15085942724, 15091145186,
  15095746830, 15099745934, 15103140852, 15105929751, 15108110738, 15109681861, 15110641305, 15110987097, 15110716895, 15109828605,
  15108319992, 15106188618, 15103432210, 15100048157, 15096034070, 15091387141, 15086104702, 15080183932, 15073621905, 15066415620,
  15058561952, 15050057646, 15040899356, 15031083617, 15020606841, 15009465325, 14997655197, 14985172585, 14972013317, 14958173060,
  14943647311, 14928431384, 14912520399, 14895909272, 14878592694, 14860565124, 14841820765, 14822353611, 14802157273, 14781225039,
  14759549845, 14737124240, 14713940345, 14689989812, 14665263766, 14639752768, 14613446669, 14586334555, 14558404630, 14529644057,
  14500038772, 14469573201, 14438229911, 14405989084, 14372826880, 14339280311, 14305347673, 14271027234, 14236317254, 14201277572,
  14165935434, 14130196418, 14094058722, 14057516258, 14020571450, 13983222439, 13945467344, 13907304266, 13868726896, 13829737686,
  13790334676, 13750515883, 13710279306, 13669618400, 13628526534, 13587010752, 13545078180, 13502708207, 13459893974, 13416652028,
  13372975478, 13328866862, 13284347871, 13239382729, 13193964292, 13148095052, 13101782436, 13055014239, 13007788031, 12960101344,
  12911951700, 12863336579, 12814258535, 12764715020, 12714698280, 12664205659, 12613239745, 12561797849, 12509887892, 12457496491,
  12404604660, 12351220337, 12297340639, 12243056258, 12188192891, 12132830822, 12076967035, 12020598475, 11963722043, 11906334598,
  11848432955, 11790013885, 11731068209, 11671598512, 11611601421, 11551073517, 11490011328, 11428411332, 11366263762, 11303571187,
  11240329922, 11176536238, 11112186323, 11047269850, 10981789375, 10915740930, 10849120454, 10781923835, 10714146894, 10645785382,
  10576834979, 10507284365, 10437136010, 10366385370, 10295027821, 10223058658, 10150473094, 10077354030, 10003769839, 9929539176,
  9854671649, 9779146972, 9702959639, 9626119431, 9548605254, 9470411308, 9391626703, 9312150240, 9231975731, 9151096893,
  9069507281, 8987200332, 8904169360, 8820424656, 8735942048, 8650714407, 8564734408, 8478012597, 8390523285, 8302258672,
  8213229456, 8123408690, 8032845557, 7941493186, 7849323312, 7756326917, 7662494712, 7567817189, 7472305445, 7375928556,
  7278676227, 7180537903, 7081502689, 6981581882, 6880741452, 6778969527, 6676253902, 6572616301, 6468027555, 6362422263,
  6255840953, 6148257132, 6039633663, 5929996383, 5819285107, 5707535235, 5594672346, 5480717612, 5365642214, 5249425297,
  5132050920, 5013494775, 4893731349, 4772741706, 4650502171, 4526988201, 4402176026, 4276033285, 4148555889, 4019688450,
  3889399079, 3757654150, 3624417859, 3489651932, 3353316505, 3215367930, 3075760679, 2934445300, 2791380222, 2646493440,
  2499722997, 2351001687, 2200255783, 2047404359, 1892358714, 1735019961, 1575282149, 1413013707, 1248073072, 1080297374,
  909496005, 735445011, 557870584, 376437363, 190717720, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 445 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 315 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 83739576 84388720 1000000 tailC_130_1024 315 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 190572766423 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    190572766423 * 649144 ^ 60 ≤ 2 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 2 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 445, (runPrimalTours 445 130 1024 60 (gsInitList180 445)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 445) (b := 130) (epsP := 1024) (s_sub_b := 315) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 83739576) (bp := 84388720) (p := 649144) (q := 1000000)
    (D := 1000000000) (A := 190572766423) (B := 2) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 445 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 273) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 445 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 273) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 445 172 44000 24 u130 = c172_out := by
  have ha0 : runPrimalTours 445 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 445 172 44000 24 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 445 172 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 445 172 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 445 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 445 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 445 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 133248343 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 445 W14_D_FIN W14_EPS_172 (runCone 445 w14OuterCone c172_out) = 133248343 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 133248343 D24 (530446 * 530446) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 445 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 445 445 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 445 445 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 445, (gsSchedUQ24_180 445 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 445 w14OuterStages = (runPrimalTours 445 172 W14_EPS_172 24 (runPrimalTours 445 130 W14_EPS_PRE 60 (gsInitList180 445))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 445 w14OuterStages = (runPrimalTours 445 172 44000 24 (runPrimalTours 445 130 1024 60 (gsInitList180 445))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 445 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 445) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 445) (le_refl 445)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 445) (le_refl 445)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 133248343 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 445 W14_D_FIN W14_EPS_172
            (runCone 445 w14OuterCone (gsSchedUQ24_180 445 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 445 W14_D_FIN W14_EPS_172 (runCone 445 w14OuterCone c172_out) := hmono_n
      _ = 133248343 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((133248343 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((530446 * 530446 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
