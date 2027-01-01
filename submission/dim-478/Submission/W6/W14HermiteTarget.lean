import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 478` Hermite Multiplier (`gamma = 706976 / 10000 = 70.697600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 171x4 -> 172x23` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `142888539` (`gamma_exact = 70.697507 <= 70.697600`).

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
def W14_GAMMA_NUM : Nat := 706976
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 171 4 W14_EPS_172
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
[0, 1204848576, 2404645376, 3599390400, 4789083648, 5973725120, 7153314816, 8327852736, 9497338880, 10661773248,
  11821155840, 12975486656, 14124765696, 15268992960, 16408168448, 17542292160, 18671364096, 19795384256, 20914352640, 22028269248,
  23137134080, 24240947136, 25339708416, 26433417920, 27522075648, 28605681600, 29684235776, 30757738176, 31826188800, 32889587648,
  33947934720, 35001230016, 36049473536, 37092665280, 38130805248, 39163893440, 40191929856, 41214914496, 42232847360, 43245728448,
  44253557760, 45256335296, 46254061056, 47246735040, 48234357248, 49216927680, 50194446336, 51166913216, 52134328320, 53096691648,
  54054003200, 55006262976, 55953470976, 56895627200, 57832731648, 58764784320, 59691785216, 60613734336, 61530631680, 62442477248,
  63349271040, 64251013056, 65147703296, 66039341760, 66925928448, 67807463360, 68683946496, 69555377856, 70421757440, 71283085248,
  72139361280, 72990585536, 73836758016, 74677878720, 75513947648, 76344964800, 77170930176, 77991843776, 78807705600, 79618515648,
  80424273920, 81224980416, 82020635136, 82811238080, 83596789248, 84377288640, 85152736256, 85923132096, 86688476160, 87448768448,
  88204008960, 88954197696, 89699334656, 90439419840, 91174453248, 91904434880, 92629364736, 93349242816, 94064069120, 94773843648,
  95478566400, 96178237376, 96872856576, 97562424000, 98246939648, 98926403520, 99600815616, 100270175936, 100934484480, 101593741248,
  102247946240, 102897099456, 103541200896, 104180250560, 104814248448, 105443194560, 106067088896, 106685931456, 107299722240, 107908461248,
  108512148480, 109110783936, 109704367616, 110292899520, 110876379648, 111454808000, 112028184576, 112596509376, 113159782400, 113718003648,
  114271173120, 114819290816, 115362356736, 115900370880, 116433333248, 116961243840, 117484102656, 118001909696, 118514664960, 119022368448,
  119525020160, 120022620096, 120515168256, 121002664640, 121485109248, 121962502080, 122434843136, 122902132416, 123364369920, 123821555648,
  124273689600, 124720771776, 125162802176, 125599780800, 126031707648, 126458582720, 126880406016, 127297177536, 127708897280, 128115565248,
  128517181440, 128913745856, 129305258496, 129691719360, 130073128448, 130449485760, 130820791296, 131187045056, 131548247040, 131904397248,
  132255495680, 132601542336, 132942537216, 133278480320, 133609371648, 133935211200, 134255998976, 134571734976, 134882419200, 135188051648,
  135488632320, 135784161216, 136074638336, 136360063680, 136640437248, 136915759040, 137186029056, 137451247296, 137711413760, 137966528448,
  138216591360, 138461602496, 138701561856, 138936469440, 139166325248, 139391129280, 139610881536, 139825582016, 140035230720, 140239827648,
  140439372800, 140633866176, 140823307776, 141007697600, 141187035648, 141361321920, 141530556416, 141694739136, 141853870080, 142007949248,
  142156976640, 142300952256, 142439876096, 142573748160, 142702568448, 142826336960, 142945053696, 143058718656, 143167331840, 143270893248,
  143369402880, 143462860736, 143551266816, 143634621120, 143712923648, 143786174400, 143854373376, 143917520576, 143975616000, 144028659648,
  144076651520, 144119591616, 144157479936, 144190316480, 144218101248, 144240834240, 144258515456, 144271144896, 144278722560, 144281248448,
  144278722560, 144271144896, 144258515456, 144240834240, 144218101248, 144190316480, 144157479936, 144119591616, 144076651520, 144028659648,
  143975616000, 143917520576, 143854373376, 143786174400, 143712923648, 143634621120, 143551266816, 143462860736, 143369402880, 143270893248,
  143167331840, 143058718656, 142945053696, 142826336960, 142702568448, 142573748160, 142439876096, 142300952256, 142156976640, 142007949248,
  141853870080, 141694739136, 141530556416, 141361321920, 141187035648, 141007697600, 140823307776, 140633866176, 140439372800, 140239827648,
  140035230720, 139825582016, 139610881536, 139391129280, 139166325248, 138936469440, 138701561856, 138461602496, 138216591360, 137966528448,
  137711413760, 137451247296, 137186029056, 136915759040, 136640437248, 136360063680, 136074638336, 135784161216, 135488632320, 135188051648,
  134882419200, 134571734976, 134255998976, 133935211200, 133609371648, 133278480320, 132942537216, 132601542336, 132255495680, 131904397248,
  131548247040, 131187045056, 130820791296, 130449485760, 130073128448, 129691719360, 129305258496, 128913745856, 128517181440, 128115565248,
  127708897280, 127297177536, 126880406016, 126458582720, 126031707648, 125599780800, 125162802176, 124720771776, 124273689600, 123821555648,
  123364369920, 122902132416, 122434843136, 121962502080, 121485109248, 121002664640, 120515168256, 120022620096, 119525020160, 119022368448,
  118514664960, 118001909696, 117484102656, 116961243840, 116433333248, 115900370880, 115362356736, 114819290816, 114271173120, 113718003648,
  113159782400, 112596509376, 112028184576, 111454808000, 110876379648, 110292899520, 109704367616, 109110783936, 108512148480, 107908461248,
  107299722240, 106685931456, 106067088896, 105443194560, 104814248448, 104180250560, 103541200896, 102897099456, 102247946240, 101593741248,
  100934484480, 100270175936, 99600815616, 98926403520, 98246939648, 97562424000, 96872856576, 96178237376, 95478566400, 94773843648,
  94064069120, 93349242816, 92629364736, 91904434880, 91174453248, 90439419840, 89699334656, 88954197696, 88204008960, 87448768448,
  86688476160, 85923132096, 85152736256, 84377288640, 83596789248, 82811238080, 82020635136, 81224980416, 80424273920, 79618515648,
  78807705600, 77991843776, 77170930176, 76344964800, 75513947648, 74677878720, 73836758016, 72990585536, 72139361280, 71283085248,
  70421757440, 69555377856, 68683946496, 67807463360, 66925928448, 66039341760, 65147703296, 64251013056, 63349271040, 62442477248,
  61530631680, 60613734336, 59691785216, 58764784320, 57832731648, 56895627200, 55953470976, 55006262976, 54054003200, 53096691648,
  52134328320, 51166913216, 50194446336, 49216927680, 48234357248, 47246735040, 46254061056, 45256335296, 44253557760, 43245728448,
  42232847360, 41214914496, 40191929856, 39163893440, 38130805248, 37092665280, 36049473536, 35001230016, 33947934720, 32889587648,
  31826188800, 30757738176, 29684235776, 28605681600, 27522075648, 26433417920, 25339708416, 24240947136, 23137134080, 22028269248,
  20914352640, 19795384256, 18671364096, 17542292160, 16408168448, 15268992960, 14124765696, 12975486656, 11821155840, 10661773248,
  9497338880, 8327852736, 7153314816, 5973725120, 4789083648, 3599390400, 2404645376, 1204848576, 0]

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
[0, 172792159, 344864361, 516216609, 686848906, 856761258, 1025953672, 1194426157, 1362178723, 1529211382,
  1695524147, 1861117032, 2025990054, 2190143230, 2353576580, 2516290124, 2678283883, 2839557882, 3000112144, 3159946696,
  3319061564, 3477456777, 3635132364, 3792088356, 3948324784, 4103841681, 4258639081, 4412717018, 4566075527, 4718714645,
  4870634408, 5021834854, 5172316020, 5322077946, 5471120670, 5619444232, 5767048672, 5913934029, 6060100343, 6205547654,
  6350276002, 6494285427, 6637575968, 6780147663, 6922000552, 7063134672, 7203550060, 7343246752, 7482224784, 7620484190,
  7758025002, 7894847252, 8030950970, 8166336185, 8301002923, 8434951208, 8568181063, 8700692508, 8832485561, 8963560237,
  9093916548, 9223554503, 9352474108, 9480675366, 9608158276, 9734922833, 9860969028, 9986296847, 10110906273, 10234797283,
  10357969850, 10480423940, 10602159514, 10723176528, 10843474930, 10963054663, 11081915662, 11200057855, 11317481162, 11434185495,
  11550170756, 11665436839, 11779983629, 11893810999, 12006918812, 12119306918, 12230975157, 12341923354, 12452151320, 12561658851,
  12670445727, 12778511710, 12885856579, 12992480132, 13098382185, 13203562570, 13308021133, 13411757739, 13514772271, 13617064624,
  13718634707, 13819482444, 13919607772, 14019010644, 14117691024, 14215648889, 14312884230, 14409397049, 14505187360, 14600255187,
  14694600567, 14788223546, 14881124181, 14973302539, 15064758695, 15155492734, 15245504750, 15334794845, 15423363129, 15511209720,
  15598334742, 15684738327, 15770420613, 15855381745, 15939621873, 16023141154, 16105939748, 16188017821, 16269375543, 16350013088,
  16429930635, 16509128364, 16587606466, 16665365142, 16742404596, 16818725033, 16894326658, 16969209677, 17043374296, 17116820721,
  17189549158, 17261559816, 17332852903, 17403428624, 17473287184, 17542428783, 17610853619, 17678561886, 17745553776, 17811829477,
  17877389171, 17942233036, 18006361246, 18069773969, 18132471366, 18194453595, 18255720805, 18316273142, 18376110745, 18435233745,
  18493642265, 18551336418, 18608316309, 18664582032, 18720133673, 18774971306, 18829094994, 18882504788, 18935200728, 18987182842,
  19038451144, 19089005635, 19138846303, 19187973122, 19236386050, 19284085028, 19331069983, 19377340823, 19422897439, 19467739704,
  19511867472, 19555280578, 19597978835, 19639962036, 19681229952, 19721782331, 19761618898, 19800739353, 19839143370, 19876830598,
  19913800656, 19950053136, 19985587601, 20020403582, 20054500580, 20087878060, 20120535453, 20152472153, 20183687515, 20214180855,
  20243951445, 20272998515, 20301321247, 20328918777, 20355790187, 20381934506, 20407350706, 20432037697, 20455994326, 20479219370,
  20501711534, 20523469443, 20544491637, 20564776566, 20584322578, 20603127912, 20621190687, 20638508885, 20655080338, 20670902701,
  20685973419, 20700294616, 20713868459, 20726696996, 20738782113, 20750125743, 20760729783, 20770596811, 20779728045, 20788125312,
  20795790401, 20802725064, 20808931016, 20814409934, 20819163458, 20823193191, 20826500653, 20829087372, 20830954838, 20832104503,
  20832537782, 20832256052, 20831260604, 20829552738, 20827133718, 20824004767, 20820167071, 20815621727, 20810369843, 20804412488,
  20797750692, 20790385446, 20782317699, 20773548363, 20764078308, 20753908310, 20743039159, 20731471604, 20719206352, 20706244069,
  20692585378, 20678231537, 20663184319, 20647444088, 20631011281, 20613886173, 20596068997, 20577560058, 20558359497, 20538467409,
  20517884574, 20496610988, 20474646599, 20451991308, 20428644965, 20404607373, 20379878285, 20354457534, 20328344768, 20301539585,
  20274041528, 20245850225, 20216965111, 20187385563, 20157111046, 20126140823, 20094474540, 20062111485, 20029050735, 19995291305,
  19960832145, 19925672141, 19889810272, 19853245289, 19815975872, 19778000630, 19739318099, 19699926914, 19659825459, 19619012038,
  19577484876, 19535242377, 19492282734, 19448603652, 19404203164, 19359079114, 19313229079, 19266650853, 19219341783, 19171299510,
  19122521121, 19073003888, 19022744882, 18971741038, 18919989190, 18867486012, 18814228005, 18760211554, 18705432889, 18649888080,
  18593573045, 18536483486, 18478615106, 18419963215, 18360522915, 18300289087, 18239256377, 18177419178, 18114771621, 18051307546,
  17987020491, 17921903665, 17855950010, 17789151970, 17721501571, 17652990384, 17583609481, 17513349381, 17442199997, 17370150559,
  17297189570, 17223304612, 17148482279, 17072708020, 16995965938, 16918238547, 16839506406, 16759747671, 16678937431, 16597045990,
  16514678900, 16431844085, 16348528164, 16264712154, 16180403996, 16095600809, 16010393289, 15924607136, 15838322635, 15751536775,
  15664246502, 15576448722, 15488140296, 15399318043, 15309978736, 15220113200, 15129724023, 15038807837, 14947361224, 14855380717,
  14762862797, 14669797701, 14576188002, 14482030019, 14387320026, 14292054215, 14196222264, 14099826732, 14002863655, 13905328977,
  13807218590, 13708528319, 13609253920, 13509391078, 13408928478, 13307868593, 13206206885, 13103938735, 13001059444, 12897564229,
  12793535997, 12689043127, 12583904279, 12478129066, 12371697209, 12264603208, 12156856850, 12048437047, 11939338005, 11829648841,
  11719268363, 11608190390, 11496408646, 11383916694, 11270707978, 11156775820, 11042130518, 10926747910, 10810620874, 10693742093,
  10576122123, 10457735284, 10338573785, 10218648335, 10097931996, 9976473961, 9854227371, 9731163970, 9607274753, 9482550443,
  9356981543, 9230579162, 9103312390, 8975170946, 8846144288, 8716221537, 8585414003, 8453687673, 8321030691, 8187430868,
  8052909946, 7917438774, 7780951970, 7643490083, 7505026639, 7365524524, 7225009597, 7083421698, 6940796252, 6797058862,
  6652230730, 6506283064, 6359195041, 6210950752, 6061525923, 5910895076, 5759039315, 5605935005, 5451557646, 5295883514,
  5138880299, 4980543963, 4820819176, 4659674109, 4497075204, 4332986727, 4167370483, 4000186692, 3831391800, 3660940380,
  3488783095, 3314878497, 3139154724, 2961549976, 2781997225, 2600422950, 2416746461, 2230879332, 2042723002, 1852171911,
  1659094964, 1463351197, 1264778506, 1063187307, 858355078, 650010159, 437820771, 221366448, 0]

private def eVec130 : List Nat :=
[0, 9946231, 19853506, 29721519, 39549965, 49338541, 59086951, 68794899, 78462093, 88088244,
  97673066, 107216278, 116717599, 126176753, 135593467, 144967471, 154298498, 163586284, 172830569, 182031093,
  191187604, 200299849, 209367580, 218390552, 227368522, 236301251, 245188503, 254030045, 262825646, 271575080,
  280278122, 288934551, 297544150, 306106703, 314621998, 323089826, 331509982, 339882260, 348206463, 356482391,
  364709851, 372888652, 381018604, 389099522, 397131223, 405113528, 413046259, 420929242, 428762306, 436545281,
  444278004, 451960309, 459592038, 467173032, 474703138, 482182203, 489610078, 496986616, 504311675, 511585113,
  518806791, 525976575, 533094330, 540159927, 547173237, 554134137, 561042503, 567898214, 574701155, 581451210,
  588148267, 594792215, 601382949, 607920362, 614404354, 620834824, 627211674, 633534811, 639804141, 646019575,
  652181024, 658288404, 664341632, 670340627, 676285312, 682175609, 688011447, 693792752, 699519458, 705191496,
  710808802, 716371314, 721878975, 727331729, 732729528, 738072326, 743360080, 748592753, 753770310, 758892722,
  763959961, 768972005, 773928835, 778830434, 783676791, 788467896, 793203745, 797884335, 802509667, 807079746,
  811594581, 816054181, 820458560, 824807737, 829101730, 833340562, 837524261, 841652853, 845726372, 849744851,
  853708327, 857616841, 861470434, 865269152, 869013042, 872702155, 876336542, 879916259, 883441364, 886911916,
  890327977, 893689611, 896996885, 900249868, 903448631, 906593246, 909683790, 912720338, 915702970, 918631768,
  921506815, 924328195, 927095995, 929810305, 932471214, 935078815, 937633202, 940134471, 942582719, 944978045,
  947320550, 949610336, 951847508, 954032169, 956164428, 958244393, 960272172, 962247878, 964171623, 966043520,
  967863685, 969632235, 971349287, 973014960, 974629374, 976192651, 977704913, 979166285, 980576890, 981936855,
  983246307, 984505373, 985714184, 986872868, 987981557, 989040383, 990049478, 991008977, 991919015, 992779726,
  993591247, 994353715, 995067269, 995732047, 996348189, 996915834, 997435125, 997906202, 998329208, 998704287,
  999031581, 999311235, 999543394, 999728204, 999865810, 999956360, 1000000000, 999996878, 999947143, 999850942,
  999708426, 999519743, 999285045, 999004480, 998678201, 998306358, 997889104, 997426589, 996918967, 996366390,
  995769012, 995126985, 994440463, 993709600, 992934550, 992115468, 991252509, 990345826, 989395575, 988401913,
  987364993, 986285149, 985162710, 983998006, 982791360, 981543095, 980253532, 978922988, 977551779, 976140216,
  974688612, 973197273, 971666505, 970096612, 968487894, 966840651, 965155178, 963431769, 961670718, 959872312,
  958036839, 956164585, 954255832, 952310862, 950329952, 948313380, 946261419, 944174341, 942052418, 939895916,
  937705103, 935480241, 933221593, 930929419, 928603976, 926245521, 923854307, 921430587, 918974610, 916486625,
  913966877, 911415612, 908833071, 906219495, 903575123, 900900192, 898194936, 895459590, 892694385, 889899549,
  887075312, 884221899, 881339535, 878428443, 875488842, 872520954, 869524995, 866501181, 863449727, 860370845,
  857264746, 854131640, 850971734, 847785234, 844572345, 841333270, 838068211, 834777367, 831460937, 828119117,
  824752102, 821360088, 817943265, 814501825, 811035957, 807545849, 804031687, 800493657, 796931942, 793346724,
  789738184, 786106501, 782451854, 778774420, 775074372, 771351886, 767607134, 763840287, 760051515, 756240988,
  752408871, 748555331, 744680534, 740784642, 736867818, 732930223, 728972017, 724993358, 720994403, 716975309,
  712936230, 708877321, 704798734, 700700619, 696583128, 692446410, 688290612, 684115881, 679922363, 675710202,
  671479542, 667230525, 662963291, 658677983, 654374737, 650053693, 645714988, 641358756, 636985133, 632594253,
  628186248, 623761251, 619319391, 614860799, 610385604, 605893932, 601385911, 596861667, 592321324, 587765007,
  583208690, 578652373, 574096056, 569539739, 564983422, 560427105, 555870788, 551314471, 546758154, 542201837,
  537645520, 533089203, 528532886, 523976569, 519420252, 514863934, 510307616, 505751298, 501194980, 496638662,
  492082344, 487526026, 482969708, 478413390, 473857072, 469300754, 464744436, 460188118, 455631800, 451075482,
  446519164, 441962846, 437406528, 432850210, 428293892, 423737574, 419181256, 414624938, 410068620, 405512302,
  400955984, 396399666, 391843348, 387287030, 382730712, 378174394, 373618076, 369061758, 364505440, 359949122,
  355392804, 350836486, 346280168, 341723850, 337167532, 332611214, 328054896, 323498578, 318942260, 314385942,
  309829624, 305273306, 300716988, 296160670, 291604352, 287048034, 282491716, 277935398, 273379080, 268822762,
  264266444, 259710126, 255153808, 250597490, 246041172, 241484854, 236928536, 232372218, 227815900, 223259582,
  218703264, 214146946, 209590628, 205034310, 200477992, 195921674, 191365356, 186809038, 182252720, 177696402,
  173140084, 168583766, 164027448, 159471130, 154914812, 150358494, 145802176, 141245858, 136689540, 132133222,
  127576904, 123020586, 118464268, 113907950, 109351632, 104795314, 100238996, 95682678, 91126360, 86570042,
  82013724, 77457406, 72901088, 68344770, 63788452, 59232134, 54675816, 50119498, 45563180, 41006862,
  36450544, 31894226, 27337908, 22781590, 18225272, 13668954, 9112636, 4556318, 0]

private def u130 : List Nat :=
[0, 172792160, 344864362, 516216611, 686848908, 856761261, 1025953675, 1194426160, 1362178727, 1529211386,
  1695524152, 1861117037, 2025990059, 2190143236, 2353576586, 2516290130, 2678283890, 2839557889, 3000112152, 3159946704,
  3319061572, 3477456786, 3635132373, 3792088365, 3948324794, 4103841691, 4258639092, 4412717029, 4566075538, 4718714657,
  4870634420, 5021834866, 5172316033, 5322077959, 5471120683, 5619444246, 5767048686, 5913934043, 6060100358, 6205547669,
  6350276017, 6494285443, 6637575984, 6780147679, 6922000569, 7063134689, 7203550077, 7343246770, 7482224802, 7620484208,
  7758025021, 7894847271, 8030950989, 8166336205, 8301002943, 8434951228, 8568181084, 8700692529, 8832485582, 8963560258,
  9093916570, 9223554525, 9352474130, 9480675389, 9608158299, 9734922856, 9860969052, 9986296871, 10110906297, 10234797307,
  10357969875, 10480423965, 10602159539, 10723176553, 10843474956, 10963054689, 11081915688, 11200057881, 11317481189, 11434185522,
  11550170783, 11665436866, 11779983657, 11893811027, 12006918840, 12119306946, 12230975186, 12341923383, 12452151349, 12561658880,
  12670445757, 12778511740, 12885856609, 12992480162, 13098382216, 13203562601, 13308021164, 13411757770, 13514772302, 13617064656,
  13718634739, 13819482476, 13919607804, 14019010676, 14117691057, 14215648922, 14312884263, 14409397082, 14505187393, 14600255221,
  14694600601, 14788223580, 14881124215, 14973302573, 15064758729, 15155492769, 15245504785, 15334794880, 15423363164, 15511209755,
  15598334778, 15684738363, 15770420649, 15855381781, 15939621909, 16023141190, 16105939784, 16188017858, 16269375580, 16350013125,
  16429930672, 16509128401, 16587606503, 16665365179, 16742404634, 16818725071, 16894326696, 16969209715, 17043374334, 17116820759,
  17189549196, 17261559854, 17332852942, 17403428663, 17473287223, 17542428822, 17610853658, 17678561925, 17745553815, 17811829516,
  17877389210, 17942233075, 18006361286, 18069774009, 18132471406, 18194453635, 18255720845, 18316273182, 18376110785, 18435233785,
  18493642305, 18551336458, 18608316349, 18664582072, 18720133713, 18774971347, 18829095035, 18882504829, 18935200769, 18987182883,
  19038451185, 19089005676, 19138846344, 19187973163, 19236386091, 19284085069, 19331070024, 19377340864, 19422897480, 19467739745,
  19511867513, 19555280619, 19597978876, 19639962077, 19681229993, 19721782372, 19761618939, 19800739394, 19839143411, 19876830639,
  19913800697, 19950053177, 19985587642, 20020403623, 20054500621, 20087878101, 20120535494, 20152472194, 20183687556, 20214180896,
  20243951486, 20272998556, 20301321288, 20328918818, 20355790228, 20381934547, 20407350747, 20432037738, 20455994367, 20479219411,
  20501711575, 20523469484, 20544491678, 20564776607, 20584322619, 20603127953, 20621190728, 20638508926, 20655080379, 20670902742,
  20685973460, 20700294657, 20713868500, 20726697037, 20738782154, 20750125784, 20760729824, 20770596852, 20779728086, 20788125353,
  20795790441, 20802725104, 20808931056, 20814409974, 20819163498, 20823193231, 20826500693, 20829087412, 20830954878, 20832104543,
  20832537822, 20832256092, 20831260644, 20829552778, 20827133757, 20824004806, 20820167110, 20815621766, 20810369882, 20804412527,
  20797750731, 20790385485, 20782317738, 20773548402, 20764078347, 20753908348, 20743039197, 20731471642, 20719206390, 20706244107,
  20692585416, 20678231575, 20663184357, 20647444126, 20631011319, 20613886210, 20596069034, 20577560095, 20558359534, 20538467446,
  20517884611, 20496611025, 20474646636, 20451991345, 20428645001, 20404607409, 20379878321, 20354457570, 20328344804, 20301539621,
  20274041564, 20245850261, 20216965146, 20187385598, 20157111081, 20126140858, 20094474575, 20062111520, 20029050770, 19995291339,
  19960832179, 19925672175, 19889810306, 19853245323, 19815975906, 19778000664, 19739318132, 19699926947, 19659825492, 19619012071,
  19577484909, 19535242410, 19492282767, 19448603684, 19404203196, 19359079146, 19313229111, 19266650885, 19219341815, 19171299542,
  19122521152, 19073003919, 19022744913, 18971741069, 18919989221, 18867486043, 18814228035, 18760211584, 18705432919, 18649888110,
  18593573075, 18536483516, 18478615135, 18419963244, 18360522944, 18300289116, 18239256406, 18177419207, 18114771649, 18051307574,
  17987020519, 17921903693, 17855950038, 17789151998, 17721501598, 17652990411, 17583609508, 17513349408, 17442200024, 17370150585,
  17297189596, 17223304638, 17148482305, 17072708046, 16995965964, 16918238572, 16839506431, 16759747696, 16678937456, 16597046015,
  16514678924, 16431844109, 16348528188, 16264712178, 16180404020, 16095600832, 16010393312, 15924607159, 15838322658, 15751536798,
  15664246525, 15576448744, 15488140318, 15399318065, 15309978758, 15220113222, 15129724044, 15038807858, 14947361245, 14855380738,
  14762862818, 14669797721, 14576188022, 14482030039, 14387320046, 14292054235, 14196222284, 14099826751, 14002863674, 13905328996,
  13807218609, 13708528338, 13609253938, 13509391096, 13408928496, 13307868611, 13206206903, 13103938752, 13001059461, 12897564246,
  12793536014, 12689043144, 12583904296, 12478129082, 12371697225, 12264603224, 12156856866, 12048437063, 11939338020, 11829648856,
  11719268378, 11608190405, 11496408661, 11383916709, 11270707992, 11156775834, 11042130532, 10926747924, 10810620888, 10693742106,
  10576122136, 10457735297, 10338573798, 10218648348, 10097932008, 9976473973, 9854227383, 9731163982, 9607274765, 9482550455,
  9356981554, 9230579173, 9103312401, 8975170957, 8846144299, 8716221547, 8585414013, 8453687683, 8321030701, 8187430878,
  8052909955, 7917438783, 7780951979, 7643490092, 7505026648, 7365524533, 7225009605, 7083421706, 6940796260, 6797058870,
  6652230738, 6506283071, 6359195048, 6210950759, 6061525930, 5910895083, 5759039321, 5605935011, 5451557652, 5295883520,
  5138880305, 4980543969, 4820819181, 4659674114, 4497075209, 4332986732, 4167370488, 4000186696, 3831391804, 3660940384,
  3488783099, 3314878501, 3139154727, 2961549979, 2781997228, 2600422953, 2416746464, 2230879335, 2042723004, 1852171913,
  1659094966, 1463351199, 1264778508, 1063187308, 858355079, 650010160, 437820772, 221366449, 0]

private def c171_out : List Nat :=
[0, 146920213, 293225957, 438917234, 583994051, 728456418, 872304352, 1015537873, 1158157007, 1300161784,
  1441552239, 1582328410, 1722490340, 1862038075, 2000971666, 2139291166, 2276996635, 2414088134, 2550565726, 2686429479,
  2821679462, 2956315747, 3090338410, 3223747529, 3356543184, 3488725457, 3620294433, 3751250197, 3881592838, 4011322446,
  4140439112, 4268942928, 4396833988, 4524112387, 4650778221, 4776831586, 4902272579, 5027101297, 5151317839, 5274922303,
  5397914786, 5520295387, 5642064204, 5763221335, 5883766876, 6003700924, 6123023574, 6241734920, 6359835056, 6477324074,
  6594202067, 6710469133, 6826125367, 6941170862, 7055605708, 7169429994, 7282643804, 7395247221, 7507240323, 7618623189,
  7729395893, 7839558506, 7949111095, 8058053723, 8166386448, 8274109323, 8381222398, 8487725718, 8593619321, 8698903242,
  8803577510, 8907642148, 9011097173, 9113942598, 9216178428, 9317804664, 9418821300, 9519228325, 9619025718, 9718213453,
  9816791495, 9914759802, 10012118324, 10108867001, 10205005767, 10300534544, 10395453248, 10489761783, 10583460046, 10676547921,
  10769025284, 10860892001, 10952147925, 11042792899, 11132826754, 11222249309, 11311060370, 11399259730, 11486847170, 11573822456,
  11660185342, 11745935565, 11831072848, 11915596900, 11999507412, 12082804059, 12165486499, 12247554372, 12329007300, 12409844885,
  12490066711, 12569672341, 12648661317, 12727033158, 12804787361, 12881923399, 12958440719, 13034338743, 13109616865, 13184274450,
  13258310835, 13331725325, 13404517192, 13476685674, 13548229972, 13619149248, 13689442624, 13759109179, 13828147944, 13896557902,
  13964337982, 14031487057, 14098003937, 14163887364, 14229136004, 14293748442, 14357723168, 14421058566, 14483752888, 14545807625,
  14607224250, 14668004216, 14728149318, 14787661501, 14846542144, 14904792610, 14962414217, 15019408289, 15075776132, 15131519034,
  15186638263, 15241135044, 15295010609, 15348266170, 15400902922, 15452922041, 15504324656, 15555111853, 15605284752, 15654844508,
  15703792148, 15752128654, 15799855099, 15846972509, 15893481919, 15939384484, 15984681144, 16029372792, 16073460329, 16116944696,
  16159826755, 16202107350, 16243787306, 16284867428, 16325348502, 16365231324, 16404516670, 16443205267, 16481297821, 16518795051,
  16555697654, 16592006371, 16627721859, 16662844661, 16697375362, 16731314529, 16764663254, 16797421604, 16829590115, 16861169303,
  16892159662, 16922561665, 16952375765, 16981602392, 17010241957, 17038294812, 17065761325, 17092641840, 17118936680, 17144646145,
  17169770514, 17194310006, 17218264854, 17241635269, 17264421437, 17286623523, 17308241629, 17329275872, 17349726345, 17369593116,
  17388876230, 17407575706, 17425691538, 17443223696, 17460172084, 17476536619, 17492317194, 17507513675, 17522125900, 17536153682,
  17549597319, 17562457506, 17574733875, 17586426116, 17597533802, 17608056476, 17617993741, 17627345079, 17636109942, 17644288305,
  17651879552, 17658883034, 17665298070, 17671123944, 17676359907, 17681005174, 17685059026, 17688520606, 17691389021, 17693663340,
  17695342699, 17696426089, 17696912461, 17696800835, 17696090080, 17694779357, 17692867560, 17690353424, 17687235637, 17683512841,
  17679183632, 17674246677, 17668700471, 17662543457, 17655774026, 17648390514, 17640391333, 17631774706, 17622538797, 17612681708,
  17602201680, 17591096794, 17579364759, 17567003536, 17554010940, 17540384585, 17526122248, 17511221367, 17495679603, 17479494195,
  17462662522, 17445181809, 17427049177, 17408261669, 17388816204, 17368709569, 17347938461, 17326499455, 17304389005, 17281603445,
  17258138942, 17233991662, 17209157469, 17183632064, 17157410978, 17130489557, 17102862952, 17074526108, 17045473745, 17015700347,
  16985200142, 16953967148, 16921994998, 16889276998, 16855806101, 16821574871, 16786575440, 16750799470, 16714238092, 16676881869,
  16638720651, 16599743518, 16559938662, 16519293230, 16477793134, 16435422766, 16392164651, 16347998913, 16302901631, 16257418279,
  16211547126, 16165286432, 16118696036, 16071803184, 16024513455, 15976825046, 15928731868, 15880236346, 15831336621, 15782030813,
  15732317021, 15682188938, 15631649015, 15580695291, 15529325785, 15477538495, 15425326875, 15372684296, 15319617800, 15266134514,
  15212213827, 15157848880, 15103056220, 15047828956, 14992169627, 14936099922, 14879584066, 14822614915, 14765194961, 14707331631,
  14649012720, 14590235798, 14530998397, 14471298039, 14411132204, 14350503447, 14289409218, 14227841764, 14165798429, 14103281801,
  14040289192, 13976828521, 13912886407, 13848443862, 13783508826, 13718078414, 13652243320, 13585829240, 13518916457, 13451501956,
  13383582682, 13315155536, 13246217377, 13176765020, 13106795236, 13036298846, 12965278435, 12893730631, 12821652013, 12749039111,
  12675888401, 12602190117, 12527946829, 12453154851, 12377810454, 12301909825, 12225442639, 12148411451, 12070812292, 11992641103,
  11913893771, 11834566116, 11754653890, 11674152773, 11593051446, 11511352377, 11429051023, 11346142760, 11262622883, 11178486605,
  11093816827, 11008681922, 10922900546, 10836482305, 10749406914, 10661668868, 10573277947, 10484213057, 10394468397, 10304133079,
  10213105902, 10121380679, 10028951127, 9935810801, 9841953138, 9747371453, 9652076035, 9556042714, 9459264360, 9361733647,
  9263461122, 9164421096, 9064605769, 8964025840, 8862654361, 8760540514, 8657637430, 8553916842, 8449369734, 8343986816,
  8237758579, 8130696121, 8022768518, 7913965475, 7804276437, 7693690510, 7582218990, 7469827847, 7356505209, 7242238870,
  7127050555, 7010911096, 6893755090, 6775623066, 6656488531, 6536314348, 6415126354, 6292864365, 6169563780, 6045150177,
  5919644730, 5793018618, 5665250988, 5536325897, 5406219039, 5274904899, 5142364542, 5008574294, 4873509611, 4737146722,
  4599453268, 4460425158, 4320007006, 4178166921, 4034871279, 3890084274, 3743767634, 3595881493, 3446382204, 3295224239,
  3142358147, 2987742355, 2831304859, 2672983703, 2512711679, 2350415061, 2186012923, 2019416564, 1850527097, 1679238572,
  1505419416, 1328928067, 1149601656, 967249573, 781647866, 592522725, 399538790, 202268433, 0]

private def c172_m0 : List Nat :=
[0, 142888933, 285184284, 426886132, 567994560, 708509652, 848431497, 987760187, 1126495815, 1264638479,
  1402188279, 1539145317, 1675509697, 1811281526, 1946460914, 2081047973, 2215042814, 2348445552, 2481256303, 2613475184,
  2745102314, 2876137813, 3006581801, 3136434401, 3265695735, 3394365927, 3522445101, 3649933381, 3776830892, 3903137760,
  4028854109, 4153980064, 4278515750, 4402461291, 4525816811, 4648582434, 4770758282, 4892344477, 5013341139, 5133748389,
  5253566345, 5372795124, 5491434841, 5609485611, 5726947545, 5843820753, 5960105344, 6075801423, 6190909097, 6305428476,
  6419359665, 6532702768, 6645457884, 6757625110, 6869204539, 6980196259, 7090600355, 7200416910, 7309646004, 7418287711,
  7526342101, 7633809238, 7740689182, 7846981987, 7952687702, 8057806371, 8162338032, 8266282716, 8369640449, 8472411251,
  8574595136, 8676192110, 8777202173, 8877625320, 8977461539, 9076710810, 9175373106, 9273448390, 9370936619, 9467837741,
  9564151696, 9659878413, 9755017814, 9849569810, 9943534304, 10036911188, 10129700344, 10221901643, 10313514947, 10404540106,
  10494976959, 10584825332, 10674085040, 10762755885, 10850837657, 10938330131, 11025233071, 11111546225, 11197269327, 11282402096,
  11366944236, 11450895436, 11534255367, 11617023684, 11699200024, 11780784007, 11861775233, 11942173284, 12021977721, 12101188086,
  12179803899, 12257824657, 12335249834, 12412078880, 12488311220, 12563946253, 12638983350, 12713421853, 12787261076, 12860500300,
  12933138774, 13005175713, 13076610294, 13147441657, 13217668899, 13287291076, 13356307197, 13424716222, 13492517058, 13559708555,
  13626289500, 13692258614, 13757614543, 13822355851, 13886481007, 13949988376, 14012876193, 14075145825, 14136798621, 14197835914,
  14258259016, 14318069582, 14377269415, 14435859758, 14493841837, 14551216834, 14607985941, 14664150329, 14719711154, 14774669553,
  14829026619, 14882783454, 14935941142, 14988500749, 15040463324, 15091829870, 15142601347, 15192778751, 15242363112, 15291355334,
  15339756278, 15387566895, 15434788090, 15481420777, 15527465993, 15572924559, 15617797250, 15662084852, 15705788189, 15748908008,
  15791445040, 15833399996, 15874773568, 15915566430, 15955779266, 15995412743, 16034467478, 16072944069, 16110843126, 16148165239,
  16184911041, 16221081083, 16256675804, 16291695685, 16326141188, 16360013299, 16393311986, 16426037684, 16458190807, 16489771749,
  16520780884, 16551218566, 16581085127, 16610380879, 16639106080, 16667261000, 16694845888, 16721860973, 16748306461, 16774182536,
  16799489326, 16824226972, 16848395593, 16871995285, 16895026122, 16917488118, 16939381300, 16960705674, 16981461221, 17001647898,
  17021265639, 17040314352, 17058793923, 17076704170, 17094044929, 17110816009, 17127017193, 17142648239, 17157708878, 17172199324,
  17186120188, 17199471023, 17212251441, 17224460937, 17236098978, 17247165091, 17257658682, 17267579128, 17276926327, 17285699590,
  17293898195, 17301521388, 17308568382, 17315038356, 17320930456, 17326243892, 17330977738, 17335131032, 17338702775, 17341692036,
  17344097739, 17345918769, 17347154080, 17347802475, 17347863050, 17347334635, 17346215901, 17344505474, 17342201936, 17339303820,
  17335809733, 17331718109, 17327027333, 17321735738, 17315841602, 17309343279, 17302238936, 17294526680, 17286204559, 17277270758,
  17267723304, 17257559854, 17246778315, 17235376452, 17223351827, 17210702167, 17197424861, 17183517521, 17168977338, 17153801643,
  17137987616, 17121532331, 17104432788, 17086685861, 17068288295, 17049236743, 17029527741, 17009157702, 16988122921, 16966419527,
  16944043648, 16920991113, 16897257588, 16872838569, 16847729372, 16821925116, 16795420717, 16768210867, 16740290024, 16711652390,
  16682291960, 16652202346, 16621376835, 16589808363, 16557489479, 16524412305, 16490568492, 16455949165, 16420544885, 16384345503,
  16347340105, 16309516895, 16270863036, 16231364464, 16191005606, 16149769028, 16107634912, 16064579418, 16021139560, 15977313632,
  15933099903, 15888496633, 15843563661, 15798328233, 15752695928, 15706664943, 15660229189, 15613391091, 15566148790, 15518500406,
  15470444038, 15421973379, 15373090880, 15323794580, 15274082498, 15223952632, 15173398436, 15122413281, 15071004209, 15019178347,
  14966915084, 14914207561, 14861072325, 14807502485, 14753500580, 14699088299, 14644229867, 14588918140, 14533155610, 14476949704,
  14420288217, 14363168719, 14305588742, 14247545808, 14189037397, 14130066064, 14070629259, 14010719229, 13950333318, 13889474114,
  13828138929, 13766335682, 13704050992, 13641265871, 13577988259, 13514215271, 13450037601, 13385280945, 13320025586, 13254268509,
  13188006659, 13121236937, 13053956202, 12986161269, 12917848909, 12849009943, 12779646956, 12709756576, 12639335382, 12568379904,
  12496886618, 12424845758, 12352259894, 12279125340, 12205438367, 12131195162, 12056385400, 11981011636, 11905069901, 11828556135,
  11751466226, 11673795995, 11595541193, 11516697500, 11437253597, 11357211952, 11276568022, 11195317183, 11113454730, 11030975876,
  10947963522, 10864486041, 10780362089, 10695601272, 10610183305, 10524102682, 10437369185, 10349961718, 10261874482, 10173196587,
  10083826834, 9993759035, 9902986907, 9811504005, 9719303766, 9626379505, 9532741511, 9438365614, 9343244684, 9247371395,
  9150756294, 9053373692, 8955215789, 8856293284, 8756579229, 8656122806, 8554877146, 8452813982, 8349924297, 8246198803,
  8141627990, 8036222956, 7929952777, 7822807158, 7714775544, 7605847041, 7496032945, 7385299226, 7273634012, 7161025097,
  7047494206, 6933012171, 6817513589, 6701038989, 6583561878, 6465045119, 6345514549, 6224909984, 6103266823, 5980510644,
  5856662621, 5731693933, 5605583727, 5478316060, 5349866625, 5220209909, 5089326976, 4957194151, 4823786892, 4689081427,
  4553045396, 4415674710, 4276913982, 4136731321, 3995093103, 3851963522, 3707304306, 3561075589, 3413233724, 3263733183,
  3112524515, 2959566147, 2804786075, 2648122343, 2489507743, 2328868549, 2166123835, 2001184900, 1833952857, 1664321756,
  1492160024, 1317326099, 1139657112, 958962453, 775018170, 587550453, 396223942, 200611009, 0]

private def c172_out : List Nat :=
[0, 142888540, 285183501, 426884961, 567993002, 708507710, 848429173, 987757482, 1126492732, 1264635020,
  1402184446, 1539141112, 1675505123, 1811276584, 1946455607, 2081042303, 2215036784, 2348439164, 2481249559, 2613468086,
  2745094864, 2876130013, 3006573654, 3136425909, 3265686900, 3394356751, 3522435586, 3649923530, 3776820707, 3903127242,
  4028843261, 4153968888, 4278504248, 4402449466, 4525804665, 4648569969, 4770745500, 4892331381, 5013327732, 5133734672,
  5253552321, 5372780795, 5491420210, 5609470679, 5726932315, 5843805228, 5960089525, 6075785313, 6190892698, 6305411790,
  6419342695, 6532685516, 6645440353, 6757607302, 6869186455, 6980177902, 7090581727, 7200398014, 7309626842, 7418268285,
  7526322413, 7633789291, 7740668978, 7846961528, 7952666991, 8057785410, 8162316823, 8266261262, 8369618752, 8472389314,
  8574572960, 8676169698, 8777179528, 8877602444, 8977438434, 9076687478, 9175349549, 9273424611, 9370912620, 9467813525,
  9564127264, 9659853768, 9754992958, 9849544746, 9943509034, 10036885714, 10129674668, 10221875768, 10313488875, 10404513840,
  10494950500, 10584798683, 10674058204, 10762728864, 10850810453, 10938302747, 11025205509, 11111518487, 11197241415, 11282374012,
  11366915983, 11450867015, 11534226781, 11616994935, 11699171115, 11780754940, 11861746010, 11942143908, 12021948194, 12101158410,
  12179774076, 12257794689, 12335219724, 12412048630, 12488280832, 12563915729, 12638952693, 12713391065, 12787230159, 12860469257,
  12933107607, 13005144424, 13076578885, 13147410130, 13217637257, 13287259321, 13356275331, 13424684247, 13492484976, 13559676368,
  13626257211, 13692226225, 13757582056, 13822323268, 13886448331, 13949955609, 14012843336, 14075112881, 14136765592, 14197802802,
  14258225824, 14318036312, 14377236068, 14435826337, 14493808343, 14551183270, 14607952308, 14664116630, 14719677391, 14774635727,
  14828992733, 14882749510, 14935907142, 14988466695, 15040429217, 15091795713, 15142567142, 15192744499, 15242328815, 15291320995,
  15339721898, 15387532476, 15434753633, 15481386285, 15527431467, 15572890001, 15617762663, 15662050237, 15705753547, 15748873342,
  15791410351, 15833365286, 15874738839, 15915531683, 15955744504, 15995377967, 16034432690, 16072909271, 16110808319, 16148130424,
  16184876220, 16221046258, 16256640976, 16291660856, 16326106360, 16359978474, 16393277166, 16426002870, 16458156001, 16489736952,
  16520746098, 16551183792, 16581050367, 16610346135, 16639071353, 16667226292, 16694811200, 16721826306, 16748271817, 16774147917,
  16799454733, 16824192407, 16848361057, 16871960780, 16894991649, 16917453678, 16939346895, 16960671305, 16981426890, 17001613606,
  17021231387, 17040280143, 17058759757, 17076670049, 17094010854, 17110781981, 17126983214, 17142614310, 17157675000, 17172165499,
  17186086417, 17199437308, 17212217783, 17224427338, 17236065439, 17247131613, 17257625267, 17267545777, 17276893041, 17285666370,
  17293865042, 17301488303, 17308535366, 17315005411, 17320897583, 17326211092, 17330945012, 17335098382, 17338670202, 17341659541,
  17344065323, 17345886433, 17347121825, 17347770303, 17347830962, 17347302632, 17346183984, 17344473645, 17342170195, 17339272168,
  17335778171, 17331686639, 17326995956, 17321704455, 17315810414, 17309312187, 17302207941, 17294495783, 17286173761, 17277240060,
  17267692707, 17257529360, 17246747925, 17235346167, 17223321648, 17210672095, 17197394897, 17183487665, 17168947591, 17153772007,
  17137958092, 17121502920, 17104403490, 17086656677, 17068259226, 17049207791, 17029498907, 17009128986, 16988094325, 16966391052,
  16944015295, 16920962882, 16897229480, 16872810586, 16847701514, 16821897384, 16795393112, 16768183389, 16740262674, 16711625170,
  16682264871, 16652175388, 16621350009, 16589781670, 16557462920, 16524385880, 16490542202, 16455923011, 16420518868, 16384319624,
  16347314365, 16309491295, 16270837577, 16231339147, 16190980431, 16149743996, 16107610024, 16064554675, 16021114961, 15977289178,
  15933075594, 15888472469, 15843539642, 15798304359, 15752672198, 15706641357, 15660205748, 15613367795, 15566125639, 15518477399,
  15470421176, 15421950661, 15373068306, 15323772151, 15274060213, 15223930491, 15173376440, 15122391429, 15070982502, 15019156785,
  14966893667, 14914186289, 14861051198, 14807481503, 14753479742, 14699067606, 14644209319, 14588897737, 14533135352, 14476929591,
  14420268249, 14363148896, 14305569064, 14247526275, 14189018009, 14130046820, 14070610160, 14010700275, 13950314509, 13889455450,
  13828120409, 13766317307, 13704032761, 13641247785, 13577970317, 13514197474, 13450019948, 13385263436, 13320008222, 13254251290,
  13187989585, 13121220008, 13053939418, 12986144630, 12917832415, 12848993594, 12779630752, 12709740516, 12639319467, 12568364133,
  12496870992, 12424830277, 12352244557, 12279110147, 12205423318, 12131180258, 12056370640, 11980997020, 11905055430, 11828541809,
  11751452045, 11673781959, 11595527302, 11516683754, 11437239995, 11357198495, 11276554710, 11195304016, 11113441708, 11030962999,
  10947950790, 10864473454, 10780349646, 10695588974, 10610171152, 10524090674, 10437357321, 10349949999, 10261862908, 10173185158,
  10083815550, 9993747896, 9902975913, 9811493156, 9719293062, 9626368945, 9532731096, 9438355343, 9343234557, 9247361413,
  9150746457, 9053364000, 8955206242, 8856283881, 8756569970, 8656113692, 8554868176, 8452805157, 8349915617, 8246190267,
  8141619599, 8036214710, 7929944676, 7822799202, 7714767733, 7605839374, 7496025422, 7385291847, 7273626777, 7161018007,
  7047487261, 6933005370, 6817506933, 6701032478, 6583555512, 6465038898, 6345508473, 6224904052, 6103261035, 5980505001,
  5856657122, 5731688579, 5605578517, 5478310995, 5349861705, 5220205134, 5089322346, 4957189666, 4823782551, 4689077231,
  4553041345, 4415670804, 4276910220, 4136727704, 3995089630, 3851960194, 3707301122, 3561072550, 3413230830, 3263730434,
  3112521910, 2959563687, 2804783760, 2648120172, 2489505717, 2328866668, 2166122099, 2001183309, 1833951411, 1664320454,
  1492158867, 1317325087, 1139656244, 958961730, 775017591, 587550019, 396223653, 200610865, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 478 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 348 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 88828884 89517480 1000000 tailC_130_1024 348 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 215850194829 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    215850194829 * 688596 ^ 60 ≤ 41 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 41 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 478, (runPrimalTours 478 130 1024 60 (gsInitList180 478)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 478) (b := 130) (epsP := 1024) (s_sub_b := 348) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 88828884) (bp := 89517480) (p := 688596) (q := 1000000)
    (D := 1000000000) (A := 215850194829) (B := 41) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c171_all : runPrimalTours 478 171 44000 4 u130 = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 307) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 478 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 306) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 478 172 44000 9 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 306) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 478 172 44000 23 c171_out = c172_out := by
  have ha0 : runPrimalTours 478 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 478 172 44000 23 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 478 172 44000 t c171_out) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 478 172 44000 14 9 c171_out).trans
        ((congrArg (runPrimalTours 478 172 44000 9) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 478 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 478 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 142888539 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 478 W14_D_FIN W14_EPS_172 (runCone 478 w14OuterCone c172_out) = 142888539 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 142888539 D24 (706976 * 706976) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 478 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 478 478 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 478 478 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 478, (gsSchedUQ24_180 478 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 478 w14OuterStages = (runPrimalTours 478 172 W14_EPS_172 23 (runPrimalTours 478 171 W14_EPS_172 4 (runPrimalTours 478 130 W14_EPS_PRE 60 (gsInitList180 478)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 478 w14OuterStages = (runPrimalTours 478 172 44000 23 (runPrimalTours 478 171 44000 4 (runPrimalTours 478 130 1024 60 (gsInitList180 478)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 478, (runPrimalTours 478 171 44000 4 (runPrimalTours 478 130 1024 60 (gsInitList180 478))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 478 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 478) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 478) (le_refl 478)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 478) (le_refl 478)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 142888539 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 478 W14_D_FIN W14_EPS_172
            (runCone 478 w14OuterCone (gsSchedUQ24_180 478 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 478 W14_D_FIN W14_EPS_172 (runCone 478 w14OuterCone c172_out) := hmono_n
      _ = 142888539 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((142888539 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((706976 * 706976 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
