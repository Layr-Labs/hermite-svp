import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 415` Hermite Multiplier (`gamma = 410086 / 10000 = 41.008600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x20` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `124613803` (`gamma_exact = 41.008556 <= 41.008600`).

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
def W14_GAMMA_NUM : Nat := 410086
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
[0, 1045717632, 2086383488, 3121997568, 4152559872, 5178070400, 6198529152, 7213936128, 8224291328, 9229594752,
  10229846400, 11225046272, 12215194368, 13200290688, 14180335232, 15155328000, 16125268992, 17090158208, 18049995648, 19004781312,
  19954515200, 20899197312, 21838827648, 22773406208, 23702932992, 24627408000, 25546831232, 26461202688, 27370522368, 28274790272,
  29174006400, 30068170752, 30957283328, 31841344128, 32720353152, 33594310400, 34463215872, 35327069568, 36185871488, 37039621632,
  37888320000, 38731966592, 39570561408, 40404104448, 41232595712, 42056035200, 42874422912, 43687758848, 44496043008, 45299275392,
  46097456000, 46890584832, 47678661888, 48461687168, 49239660672, 50012582400, 50780452352, 51543270528, 52301036928, 53053751552,
  53801414400, 54544025472, 55281584768, 56014092288, 56741548032, 57463952000, 58181304192, 58893604608, 59600853248, 60303050112,
  61000195200, 61692288512, 62379330048, 63061319808, 63738257792, 64410144000, 65076978432, 65738761088, 66395491968, 67047171072,
  67693798400, 68335373952, 68971897728, 69603369728, 70229789952, 70851158400, 71467475072, 72078739968, 72684953088, 73286114432,
  73882224000, 74473281792, 75059287808, 75640242048, 76216144512, 76786995200, 77352794112, 77913541248, 78469236608, 79019880192,
  79565472000, 80106012032, 80641500288, 81171936768, 81697321472, 82217654400, 82732935552, 83243164928, 83748342528, 84248468352,
  84743542400, 85233564672, 85718535168, 86198453888, 86673320832, 87143136000, 87607899392, 88067611008, 88522270848, 88971878912,
  89416435200, 89855939712, 90290392448, 90719793408, 91144142592, 91563440000, 91977685632, 92386879488, 92791021568, 93190111872,
  93584150400, 93973137152, 94357072128, 94735955328, 95109786752, 95478566400, 95842294272, 96200970368, 96554594688, 96903167232,
  97246688000, 97585156992, 97918574208, 98246939648, 98570253312, 98888515200, 99201725312, 99509883648, 99812990208, 100111044992,
  100404048000, 100691999232, 100974898688, 101252746368, 101525542272, 101793286400, 102055978752, 102313619328, 102566208128, 102813745152,
  103056230400, 103293663872, 103526045568, 103753375488, 103975653632, 104192880000, 104405054592, 104612177408, 104814248448, 105011267712,
  105203235200, 105390150912, 105572014848, 105748827008, 105920587392, 106087296000, 106248952832, 106405557888, 106557111168, 106703612672,
  106845062400, 106981460352, 107112806528, 107239100928, 107360343552, 107476534400, 107587673472, 107693760768, 107794796288, 107890780032,
  107981712000, 108067592192, 108148420608, 108224197248, 108294922112, 108360595200, 108421216512, 108476786048, 108527303808, 108572769792,
  108613184000, 108648546432, 108678857088, 108704115968, 108724323072, 108739478400, 108749581952, 108754633728, 108754633728, 108749581952,
  108739478400, 108724323072, 108704115968, 108678857088, 108648546432, 108613184000, 108572769792, 108527303808, 108476786048, 108421216512,
  108360595200, 108294922112, 108224197248, 108148420608, 108067592192, 107981712000, 107890780032, 107794796288, 107693760768, 107587673472,
  107476534400, 107360343552, 107239100928, 107112806528, 106981460352, 106845062400, 106703612672, 106557111168, 106405557888, 106248952832,
  106087296000, 105920587392, 105748827008, 105572014848, 105390150912, 105203235200, 105011267712, 104814248448, 104612177408, 104405054592,
  104192880000, 103975653632, 103753375488, 103526045568, 103293663872, 103056230400, 102813745152, 102566208128, 102313619328, 102055978752,
  101793286400, 101525542272, 101252746368, 100974898688, 100691999232, 100404048000, 100111044992, 99812990208, 99509883648, 99201725312,
  98888515200, 98570253312, 98246939648, 97918574208, 97585156992, 97246688000, 96903167232, 96554594688, 96200970368, 95842294272,
  95478566400, 95109786752, 94735955328, 94357072128, 93973137152, 93584150400, 93190111872, 92791021568, 92386879488, 91977685632,
  91563440000, 91144142592, 90719793408, 90290392448, 89855939712, 89416435200, 88971878912, 88522270848, 88067611008, 87607899392,
  87143136000, 86673320832, 86198453888, 85718535168, 85233564672, 84743542400, 84248468352, 83748342528, 83243164928, 82732935552,
  82217654400, 81697321472, 81171936768, 80641500288, 80106012032, 79565472000, 79019880192, 78469236608, 77913541248, 77352794112,
  76786995200, 76216144512, 75640242048, 75059287808, 74473281792, 73882224000, 73286114432, 72684953088, 72078739968, 71467475072,
  70851158400, 70229789952, 69603369728, 68971897728, 68335373952, 67693798400, 67047171072, 66395491968, 65738761088, 65076978432,
  64410144000, 63738257792, 63061319808, 62379330048, 61692288512, 61000195200, 60303050112, 59600853248, 58893604608, 58181304192,
  57463952000, 56741548032, 56014092288, 55281584768, 54544025472, 53801414400, 53053751552, 52301036928, 51543270528, 50780452352,
  50012582400, 49239660672, 48461687168, 47678661888, 46890584832, 46097456000, 45299275392, 44496043008, 43687758848, 42874422912,
  42056035200, 41232595712, 40404104448, 39570561408, 38731966592, 37888320000, 37039621632, 36185871488, 35327069568, 34463215872,
  33594310400, 32720353152, 31841344128, 30957283328, 30068170752, 29174006400, 28274790272, 27370522368, 26461202688, 25546831232,
  24627408000, 23702932992, 22773406208, 21838827648, 20899197312, 19954515200, 19004781312, 18049995648, 17090158208, 16125268992,
  15155328000, 14180335232, 13200290688, 12215194368, 11225046272, 10229846400, 9229594752, 8224291328, 7213936128, 6198529152,
  5178070400, 4152559872, 3121997568, 2086383488, 1045717632, 0]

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
[0, 150327911, 299937469, 448828665, 597001485, 744455912, 891191923, 1037209490, 1182508581, 1327089156,
  1470951171, 1614094574, 1756519308, 1898225308, 2039212502, 2179480810, 2319030143, 2457860405, 2595971489, 2733363280,
  2870035651, 3005988464, 3141221571, 3275734811, 3409528009, 3542600976, 3674953508, 3806585385, 3937496369, 4067686239,
  4197154793, 4325901847, 4453927233, 4581230797, 4707812403, 4833671936, 4958809290, 5083224374, 5206917112, 5329887441,
  5452135314, 5573660695, 5694463561, 5814543903, 5933901723, 6052537035, 6170449863, 6287640244, 6404108224, 6519853860,
  6634877219, 6749178376, 6862757416, 6975614433, 7087749529, 7199162814, 7309854406, 7419824429, 7529073015, 7637600302,
  7745406435, 7852491564, 7958855846, 8064499441, 8169422515, 8273625238, 8377107784, 8479870331, 8581913061, 8683236164,
  8783839841, 8883724296, 8982889733, 9081336359, 9179064378, 9276073998, 9372365424, 9467938861, 9562794519, 9656932606,
  9750353328, 9843056889, 9935043489, 10026313326, 10116866594, 10206703485, 10295824186, 10384228881, 10471917747, 10558890958,
  10645148681, 10730691079, 10815518309, 10899630520, 10983027858, 11065710462, 11147678463, 11228931984, 11309471138, 11389296030,
  11468406754, 11546803396, 11624486030, 11701454719, 11777709514, 11853250455, 11928077570, 12002190873, 12075590365, 12148276034,
  12220247854, 12291505783, 12362049762, 12431879718, 12500995559, 12569397176, 12637084442, 12704057211, 12770315317, 12835858575,
  12900686777, 12964799694, 13028197074, 13090878642, 13152844098, 13214093116, 13274625345, 13334440404, 13393537885, 13451917351,
  13509578333, 13566520332, 13622742813, 13678245207, 13733026908, 13787087271, 13840425612, 13893041203, 13944933274, 13996101007,
  14046543537, 14096259948, 14145249268, 14193510468, 14241042460, 14287844090, 14333914135, 14379251299, 14423854208, 14467721403,
  14510851332, 14553242345, 14594892680, 14635800456, 14675963655, 14715380109, 14754047473, 14791963192, 14829129389, 14865548233,
  14901221771, 14936151889, 14970340520, 15003789560, 15036501588, 15068477823, 15099720091, 15130230181, 15160009845, 15189060798,
  15217384717, 15244983242, 15271857976, 15298010439, 15323442159, 15348154626, 15372149292, 15395427572, 15417990843, 15439840396,
  15460977531, 15481403512, 15501119562, 15520126867, 15538426524, 15556019641, 15572907287, 15589090492, 15604570246, 15619347500,
  15633423165, 15646798110, 15659473113, 15671448963, 15682726408, 15693306157, 15703188875, 15712375185, 15720866345, 15728664128,
  15735768898, 15742181092, 15747900985, 15752928810, 15757264872, 15760909312, 15763862225, 15766124391, 15767695806, 15768576418,
  15768766128, 15768264786, 15767072195, 15765188108, 15762612357, 15759344592, 15755384410, 15750731354, 15745385052, 15739344939,
  15732610392, 15725180876, 15717055654, 15708234372, 15698716318, 15688500569, 15677586140, 15665971981, 15653656978, 15640640110,
  15626920128, 15612495711, 15597365469, 15581527939, 15564981755, 15547725301, 15529756881, 15511074720, 15491677222, 15471562580,
  15450728499, 15429173011, 15406893962, 15383888928, 15360155703, 15335691634, 15310494362, 15284560974, 15257888742, 15230474737,
  15202315893, 15173409046, 15143750868, 15113337862, 15082166412, 15050232748, 15017532940, 14984062906, 14949818348, 14914794968,
  14878988078, 14842392779, 14805003952, 14766816243, 14727824045, 14688021489, 14647402415, 14605960361, 14563688536, 14520579882,
  14476626843, 14431821444, 14386155258, 14339619356, 14292204257, 14243899873, 14194695436, 14144579448, 14093539491, 14041562158,
  13988632900, 13934735819, 13879853429, 13823966289, 13767052555, 13709087316, 13650040876, 13590518787, 13530528972, 13470058052,
  13409087043, 13347623886, 13285665700, 13223303181, 13160362028, 13096922528, 13032981668, 12968536396, 12903583617, 12838120192,
  12772142940, 12705648634, 12638628099, 12571083923, 12503012738, 12434411126, 12365275620, 12295602701, 12225382606, 12154617908,
  12083304926, 12011439934, 11939019124, 11866032173, 11792481642, 11718363566, 11643673889, 11568408503, 11492563233, 11416133835,
  11339115994, 11261498395, 11183283511, 11104466804, 11025043655, 10945009365, 10864359151, 10783175920, 10701528050, 10619234203,
  10536303991, 10452717135, 10368468135, 10283566778, 10197991976, 10111737935, 10024893772, 9937358295, 9849125323, 9760188580,
  9670541629, 9580177913, 9489090756, 9397290455, 9304752847, 9211470811, 9117437031, 9022662062, 8927120224, 8830803726,
  8733723277, 8635851939, 8537238905, 8437837316, 8337618916, 8236574700, 8134695390, 8031971490, 7928414110, 7823992339,
  7718695896, 7612514239, 7505436489, 7397473956, 7288592627, 7178780646, 7068025824, 6956349902, 6843723731, 6730081928,
  6615465042, 6499846599, 6383189485, 6265519559, 6146776661, 6026996215, 5906103826, 5784120695, 5661018030, 5536775008,
  5411375720, 5284795892, 5157010046, 5027999286, 4897739977, 4766207619, 4633378488, 4499220273, 4363728938, 4226849152,
  4088549086, 3948795182, 3807551706, 3664780463, 3520441673, 3374491782, 3226885363, 3077573079, 2926513482, 2773634710,
  2618874963, 2462167213, 2303437939, 2142606451, 1979584323, 1814272994, 1646566904, 1476334958, 1303436192, 1127708502,
  948962303, 766975075, 581475156, 392130769, 198521447, 0]

private def eVec130 : List Nat :=
[0, 12155095, 24246604, 36274094, 48237133, 60135298, 71968171, 83735337, 95436390, 107070928,
  118638554, 130138876, 141571509, 152936072, 164232191, 175459496, 186617622, 197706211, 208724907, 219673363,
  230551236, 241358187, 252093882, 262757994, 273350201, 283870183, 294317630, 304692231, 314993686, 325221700,
  335375988, 345456275, 355462291, 365393779, 375250487, 385032174, 394738604, 404369552, 413924799, 423404135,
  432807356, 442134269, 451384684, 460558422, 469655310, 478675182, 487617880, 496483251, 505271152, 513981443,
  522613994, 531168680, 539645383, 548043991, 556364399, 564606508, 572770225, 580855463, 588862140, 596790182,
  604639520, 612410090, 620101834, 627714700, 635248641, 642703616, 650079588, 657376526, 664594404, 671733203,
  678792906, 685773502, 692674985, 699497354, 706240613, 712904770, 719489838, 725995833, 732422777, 738770697,
  745039622, 751229587, 757340630, 763372794, 769326127, 775200677, 780996501, 786713656, 792352204, 797912211,
  803393747, 808796884, 814121700, 819368273, 824536688, 829627031, 834639392, 839573865, 844430546, 849209534,
  853910933, 858534847, 863081385, 867550660, 871942785, 876257877, 880496057, 884657448, 888742174, 892750363,
  896682147, 900537657, 904317030, 908020404, 911647919, 915199718, 918675945, 922076748, 925402276, 928652681,
  931828116, 934928738, 937954704, 940906174, 943783310, 946586275, 949315236, 951970359, 954551813, 957059771,
  959494404, 961855886, 964144395, 966360108, 968503203, 970573862, 972572267, 974498603, 976353053, 978135805,
  979847047, 981486969, 983055761, 984553614, 985980724, 987337283, 988623487, 989839534, 990985622, 992061949,
  993068716, 994006123, 994874374, 995673671, 996404219, 997066222, 997659887, 998185421, 998643347, 999034187,
  999358455, 999616664, 999809323, 999936935, 1000000000, 999999016, 999934474, 999806865, 999616672, 999364378,
  999050460, 998675392, 998239644, 997743684, 997187974, 996572974, 995899140, 995166925, 994376777, 993529144,
  992624465, 991663181, 990645727, 989572535, 988444034, 987260648, 986022801, 984730911, 983385394, 981986663,
  980535126, 979031191, 977475259, 975867732, 974209005, 972499474, 970739527, 968929555, 967069940, 965161066,
  963203310, 961197050, 959142657, 957040503, 954890955, 952694377, 950451132, 948161577, 945826069, 943444963,
  941018608, 938547352, 936031542, 933471519, 930867624, 928220194, 925529565, 922796068, 920020033, 917201788,
  914341657, 911439962, 908497024, 905513158, 902488681, 899423905, 896319139, 893174691, 889990866, 886767968,
  883506297, 880206151, 876867825, 873491615, 870077811, 866626702, 863138576, 859613716, 856052407, 852454927,
  848821555, 845152568, 841448240, 837708841, 833934643, 830125912, 826282914, 822405913, 818495171, 814550946,
  810573497, 806563080, 802519946, 798444350, 794336539, 790196762, 786025265, 781822292, 777588085, 773322884,
  769026927, 764700452, 760343693, 755956882, 751540252, 747094030, 742618446, 738113725, 733580091, 729017767,
  724426972, 719807927, 715160848, 710485951, 705783451, 701053558, 696296485, 691512440, 686701631, 681864263,
  677000542, 672110668, 667194845, 662253271, 657286144, 652293662, 647276019, 642258376, 637240733, 632223090,
  627205447, 622187804, 617170161, 612152518, 607134875, 602117232, 597099589, 592081946, 587064303, 582046660,
  577029017, 572011374, 566993731, 561976088, 556958445, 551940802, 546923159, 541905516, 536887873, 531870230,
  526852587, 521834944, 516817301, 511799658, 506782015, 501764372, 496746729, 491729086, 486711443, 481693800,
  476676157, 471658514, 466640871, 461623228, 456605585, 451587942, 446570299, 441552656, 436535013, 431517370,
  426499727, 421482084, 416464441, 411446798, 406429155, 401411512, 396393869, 391376226, 386358583, 381340940,
  376323297, 371305654, 366288011, 361270368, 356252724, 351235080, 346217436, 341199792, 336182148, 331164504,
  326146860, 321129216, 316111572, 311093928, 306076284, 301058640, 296040996, 291023352, 286005708, 280988064,
  275970420, 270952776, 265935132, 260917488, 255899844, 250882200, 245864556, 240846912, 235829268, 230811624,
  225793980, 220776336, 215758692, 210741048, 205723404, 200705760, 195688116, 190670472, 185652828, 180635184,
  175617540, 170599896, 165582252, 160564608, 155546964, 150529320, 145511676, 140494032, 135476388, 130458744,
  125441100, 120423456, 115405812, 110388168, 105370524, 100352880, 95335236, 90317592, 85299948, 80282304,
  75264660, 70247016, 65229372, 60211728, 55194084, 50176440, 45158796, 40141152, 35123508, 30105864,
  25088220, 20070576, 15052932, 10035288, 5017644, 0]

private def u130 : List Nat :=
[0, 150327912, 299937470, 448828666, 597001486, 744455913, 891191924, 1037209491, 1182508582, 1327089157,
  1470951172, 1614094575, 1756519309, 1898225309, 2039212503, 2179480811, 2319030144, 2457860406, 2595971490, 2733363281,
  2870035652, 3005988465, 3141221572, 3275734812, 3409528010, 3542600977, 3674953509, 3806585386, 3937496370, 4067686240,
  4197154794, 4325901848, 4453927234, 4581230798, 4707812404, 4833671937, 4958809291, 5083224375, 5206917113, 5329887442,
  5452135315, 5573660696, 5694463562, 5814543904, 5933901724, 6052537036, 6170449864, 6287640245, 6404108225, 6519853861,
  6634877220, 6749178377, 6862757417, 6975614434, 7087749530, 7199162815, 7309854407, 7419824430, 7529073016, 7637600303,
  7745406436, 7852491565, 7958855847, 8064499442, 8169422516, 8273625239, 8377107785, 8479870332, 8581913062, 8683236165,
  8783839842, 8883724297, 8982889734, 9081336360, 9179064379, 9276073999, 9372365425, 9467938862, 9562794520, 9656932607,
  9750353329, 9843056890, 9935043490, 10026313327, 10116866595, 10206703486, 10295824187, 10384228882, 10471917748, 10558890959,
  10645148682, 10730691080, 10815518310, 10899630521, 10983027859, 11065710463, 11147678464, 11228931985, 11309471139, 11389296031,
  11468406755, 11546803397, 11624486031, 11701454720, 11777709515, 11853250456, 11928077571, 12002190874, 12075590366, 12148276035,
  12220247855, 12291505784, 12362049763, 12431879719, 12500995560, 12569397177, 12637084443, 12704057212, 12770315318, 12835858576,
  12900686778, 12964799695, 13028197075, 13090878643, 13152844099, 13214093117, 13274625346, 13334440405, 13393537886, 13451917352,
  13509578334, 13566520333, 13622742814, 13678245208, 13733026909, 13787087272, 13840425613, 13893041204, 13944933275, 13996101008,
  14046543538, 14096259949, 14145249269, 14193510469, 14241042461, 14287844091, 14333914136, 14379251300, 14423854209, 14467721404,
  14510851333, 14553242346, 14594892681, 14635800457, 14675963656, 14715380110, 14754047474, 14791963193, 14829129390, 14865548234,
  14901221772, 14936151890, 14970340521, 15003789561, 15036501589, 15068477824, 15099720092, 15130230182, 15160009846, 15189060799,
  15217384718, 15244983243, 15271857977, 15298010440, 15323442160, 15348154627, 15372149293, 15395427573, 15417990844, 15439840397,
  15460977532, 15481403513, 15501119563, 15520126868, 15538426525, 15556019642, 15572907288, 15589090493, 15604570247, 15619347501,
  15633423166, 15646798111, 15659473114, 15671448964, 15682726409, 15693306158, 15703188876, 15712375186, 15720866346, 15728664129,
  15735768899, 15742181093, 15747900986, 15752928811, 15757264873, 15760909313, 15763862226, 15766124392, 15767695807, 15768576419,
  15768766129, 15768264787, 15767072196, 15765188109, 15762612358, 15759344593, 15755384411, 15750731355, 15745385053, 15739344940,
  15732610393, 15725180877, 15717055655, 15708234373, 15698716319, 15688500570, 15677586141, 15665971982, 15653656979, 15640640111,
  15626920129, 15612495712, 15597365470, 15581527940, 15564981756, 15547725302, 15529756882, 15511074721, 15491677223, 15471562581,
  15450728500, 15429173012, 15406893963, 15383888929, 15360155704, 15335691635, 15310494363, 15284560975, 15257888743, 15230474738,
  15202315894, 15173409047, 15143750869, 15113337863, 15082166413, 15050232749, 15017532941, 14984062907, 14949818349, 14914794969,
  14878988079, 14842392780, 14805003953, 14766816244, 14727824046, 14688021490, 14647402416, 14605960362, 14563688537, 14520579883,
  14476626844, 14431821445, 14386155259, 14339619357, 14292204258, 14243899874, 14194695437, 14144579449, 14093539492, 14041562159,
  13988632901, 13934735820, 13879853430, 13823966290, 13767052556, 13709087317, 13650040877, 13590518788, 13530528973, 13470058053,
  13409087044, 13347623887, 13285665701, 13223303182, 13160362029, 13096922529, 13032981669, 12968536397, 12903583618, 12838120193,
  12772142941, 12705648635, 12638628100, 12571083924, 12503012739, 12434411127, 12365275621, 12295602702, 12225382607, 12154617909,
  12083304927, 12011439935, 11939019125, 11866032174, 11792481643, 11718363567, 11643673890, 11568408504, 11492563234, 11416133836,
  11339115995, 11261498396, 11183283512, 11104466805, 11025043656, 10945009366, 10864359152, 10783175921, 10701528051, 10619234204,
  10536303992, 10452717136, 10368468136, 10283566779, 10197991977, 10111737936, 10024893773, 9937358296, 9849125324, 9760188581,
  9670541630, 9580177914, 9489090757, 9397290456, 9304752848, 9211470812, 9117437032, 9022662063, 8927120225, 8830803727,
  8733723278, 8635851940, 8537238906, 8437837317, 8337618917, 8236574701, 8134695391, 8031971491, 7928414111, 7823992340,
  7718695897, 7612514240, 7505436490, 7397473957, 7288592628, 7178780647, 7068025825, 6956349903, 6843723732, 6730081929,
  6615465043, 6499846600, 6383189486, 6265519560, 6146776662, 6026996216, 5906103827, 5784120696, 5661018031, 5536775009,
  5411375721, 5284795893, 5157010047, 5027999287, 4897739978, 4766207620, 4633378489, 4499220274, 4363728939, 4226849153,
  4088549087, 3948795183, 3807551707, 3664780464, 3520441674, 3374491783, 3226885364, 3077573080, 2926513483, 2773634711,
  2618874964, 2462167214, 2303437940, 2142606452, 1979584324, 1814272995, 1646566905, 1476334959, 1303436193, 1127708503,
  948962304, 766975076, 581475157, 392130770, 198521448, 0]

private def c172_m0 : List Nat :=
[0, 124613981, 248640917, 372080846, 494933799, 617199803, 738878877, 859971034, 980476282, 1100394620,
  1219726043, 1338470539, 1456628088, 1574198662, 1691182226, 1807578736, 1923388140, 2038610378, 2153245379, 2267293065,
  2380753347, 2493626128, 2605911300, 2717608745, 2828718334, 2939239929, 3049173380, 3158518526, 3267275193, 3375443196,
  3483022337, 3590012406, 3696413178, 3802224417, 3907445871, 4012077274, 4116118345, 4219568788, 4322428291, 4424696526,
  4526373148, 4627457795, 4727950085, 4827849620, 4927155981, 5025868729, 5123987405, 5221511530, 5318440601, 5414774092,
  5510511453, 5605652109, 5700195459, 5794140874, 5887487696, 5980235239, 6072382784, 6163929580, 6254874841, 6345217745,
  6434957432, 6524092999, 6612623502, 6700547950, 6787865303, 6874574468, 6960674294, 7046163570, 7131041016, 7215305277,
  7298954918, 7381988408, 7464404112, 7546200264, 7627378232, 7707939366, 7787884997, 7867216438, 7945935344, 8024043518,
  8101542202, 8178432623, 8254715964, 8330393414, 8405466147, 8479935317, 8553802062, 8627067475, 8699732658, 8771798695,
  8843266652, 8914137577, 8984412474, 9054092303, 9123178059, 9191670773, 9259571350, 9326880649, 9393599621, 9459729172,
  9525270216, 9590223790, 9654590714, 9718371765, 9781567727, 9844179424, 9906207605, 9967652999, 10028516317, 10088798252,
  10148499478, 10207620679, 10266162522, 10324125623, 10381510581, 10438318005, 10494548486, 10550202656, 10605281068, 10659784159,
  10713712410, 10767066284, 10819846767, 10872053827, 10923687898, 10974749395, 11025238712, 11075156222, 11124502280, 11173277217,
  11221481347, 11269114926, 11316178224, 11362671491, 11408594955, 11453948823, 11498733279, 11542948451, 11586594479, 11629671482,
  11672179557, 11714118778, 11755489158, 11796290725, 11836523484, 11876187417, 11915282481, 11953808609, 11991765710, 12029153669,
  12065972305, 12102221453, 12137900923, 12173010497, 12207549934, 12241518964, 12274917802, 12307747059, 12340006288, 12371695100,
  12402812991, 12433359427, 12463333935, 12492735922, 12521564765, 12549820361, 12577502021, 12604609023, 12631140614, 12657096006,
  12682474379, 12707274878, 12731496714, 12755138960, 12778200655, 12800680800, 12822578463, 12843892568, 12864622001, 12884765715,
  12904322514, 12923291494, 12941671484, 12959461155, 12976659134, 12993264002, 13009274292, 13024688612, 13039505396, 13053723028,
  13067339841, 13080354114, 13092764200, 13104568266, 13115764420, 13126350709, 13136325319, 13145686276, 13154431238, 13162558111,
  13170064661, 13176948449, 13183207202, 13188838310, 13193839384, 13198207615, 13201940335, 13205034723, 13207487854, 13209296727,
  13210458216, 13210969067, 13210825932, 13210025348, 13208563727, 13206437365, 13203642390, 13200174931, 13196030815, 13191205710,
  13185695112, 13179494336, 13172598501, 13165002523, 13156701094, 13147688673, 13137959461, 13127507454, 13116326263, 13104409175,
  13091749127, 13078338667, 13064169917, 13049234529, 13033523627, 13017027772, 12999736816, 12981639844, 12962725060, 12942979628,
  12922389484, 12900939053, 12878610903, 12855385216, 12831238151, 12806706721, 12781789222, 12756483922, 12730789081, 12704764538,
  12678437538, 12651713661, 12624591104, 12597063778, 12569134109, 12540800237, 12512060281, 12482912341, 12453350110, 12423376039,
  12392988168, 12362184514, 12330963076, 12299317309, 12267240582, 12234739939, 12201822506, 12168467671, 12134668576, 12100441769,
  12065780357, 12030686880, 11995183028, 11959233025, 11922829727, 11885975625, 11848678148, 11810925090, 11772714021, 11734042472,
  11694907966, 11655307984, 11615245079, 11574716703, 11533715102, 11492237620, 11450286845, 11407860088, 11364965270, 11321589008,
  11277712315, 11233343131, 11188478572, 11143209330, 11097361102, 11051014171, 11004165523, 10956812101, 10908950808, 10860578502,
  10811691998, 10762288066, 10712357529, 10661902970, 10610921018, 10559408252, 10507361202, 10454776344, 10401643913, 10347966477,
  10293740351, 10238961806, 10183627030, 10127725696, 10071260360, 10014227053, 9956621716, 9898440236, 9839678433, 9780332060,
  9720396796, 9659861321, 9598728104, 9536992602, 9474650191, 9411696166, 9348125741, 9284021816, 9219452764, 9154237240,
  9088384851, 9021875313, 8954703119, 8886878050, 8818379012, 8749200205, 8679430739, 8608969415, 8537810045, 8465946346,
  8393371873, 8320080063, 8246064230, 8171334665, 8095867196, 8019654694, 7942689834, 7864983162, 7786508988, 7707259513,
  7627245436, 7546439809, 7464891814, 7382554582, 7299399846, 7215418590, 7130601524, 7044939140, 6958442535, 6871080784,
  6782843593, 6693720408, 6603700333, 6512794665, 6420969374, 6328212588, 6234512102, 6139889640, 6044316033, 5947725880,
  5850159709, 5751591026, 5651982696, 5551360554, 5449664417, 5346929684, 5243081933, 5138142338, 5032082078, 4924880300,
  4816521062, 4706980056, 4596231769, 4484257265, 4371032869, 4256534038, 4140737002, 4023609400, 3905147143, 3785294843,
  3664020610, 3541290820, 3417069667, 3291318879, 3163998591, 3035065155, 2904473043, 2772172803, 2638122863, 2502251220,
  2364495916, 2224789744, 2083058978, 1939222692, 1793192185, 1644868571, 1494145898, 1340892595, 1184967099, 1026206540,
  864420310, 699384455, 530825167, 358407085, 181702581, 0]

private def c172_out : List Nat :=
[0, 124613804, 248640564, 372080318, 494933098, 617198930, 738877833, 859969821, 980474900, 1100393071,
  1219724328, 1338468659, 1456626044, 1574196456, 1691179859, 1807576210, 1923385456, 2038607537, 2153242383, 2267289915,
  2380750044, 2493622673, 2605907694, 2717604989, 2828714430, 2939235878, 3049169184, 3158514186, 3267270710, 3375438572,
  3483017573, 3590007503, 3696408138, 3802219241, 3907440560, 4012071829, 4116112767, 4219563079, 4322422453, 4424690560,
  4526367055, 4627451576, 4727943742, 4827843154, 4927149393, 5025862020, 5123980577, 5221504584, 5318433538, 5414766914,
  5510504161, 5605644705, 5700187943, 5794133248, 5887479961, 5980227396, 6072374835, 6163921526, 6254866684, 6345209486,
  6434949072, 6524084540, 6612614945, 6700539296, 6787856553, 6874565623, 6960665356, 7046154540, 7131031895, 7215296067,
  7298945620, 7381979024, 7464394643, 7546190712, 7627368598, 7707929650, 7787875201, 7867206564, 7945925393, 8024033490,
  8101532100, 8178422447, 8254705715, 8330383094, 8405455757, 8479924859, 8553791536, 8627056883, 8699722001, 8771787974,
  8843255868, 8914126731, 8984401568, 9054081338, 9123167036, 9191659693, 9259560214, 9326869458, 9393588377, 9459717875,
  9525258868, 9590212391, 9654579266, 9718360269, 9781556184, 9844167835, 9906195971, 9967641321, 10028504597, 10088786491,
  10148487676, 10207608838, 10266150642, 10324113706, 10381498628, 10438306017, 10494536463, 10550190600, 10605268979, 10659772038,
  10713700259, 10767054104, 10819834559, 10872041592, 10923675637, 10974737109, 11025226401, 11075143888, 11124489923, 11173264839,
  11221468948, 11269102507, 11316165787, 11362659037, 11408582484, 11453936336, 11498720777, 11542935934, 11586581949, 11629658940,
  11672167004, 11714106214, 11755476584, 11796278142, 11836510893, 11876174819, 11915269876, 11953795998, 11991753095, 12029141050,
  12065959683, 12102208829, 12137888297, 12172997871, 12207537308, 12241506339, 12274905179, 12307734439, 12339993671, 12371682487,
  12402800383, 12433346825, 12463321340, 12492723335, 12521552186, 12549807791, 12577489461, 12604596474, 12631128076, 12657083480,
  12682461866, 12707262379, 12731484229, 12755126490, 12778188201, 12800668362, 12822566042, 12843880165, 12864609616, 12884753349,
  12904310168, 12923279168, 12941659179, 12959448872, 12976646874, 12993251765, 13009262079, 13024676423, 13039493232, 13053710890,
  13067327730, 13080342030, 13092752144, 13104556239, 13115752422, 13126338741, 13136313381, 13145674369, 13154419363, 13162546269,
  13170052852, 13176936674, 13183195462, 13188826605, 13193827714, 13198195981, 13201928738, 13205023164, 13207476333, 13209285244,
  13210446772, 13210957662, 13210814568, 13210014025, 13208552445, 13206426125, 13203631193, 13200163777, 13196019705, 13191194644,
  13185684091, 13179483360, 13172587571, 13164991640, 13156690258, 13147677884, 13137948721, 13127496763, 13116315621, 13104398583,
  13091738585, 13078328176, 13064159477, 13049224140, 13033513290, 13017017488, 12999726585, 12981629667, 12962714938, 12942969561,
  12922379472, 12900929097, 12878601003, 12855375372, 12831228364, 12806696991, 12781779549, 12756474306, 12730779522, 12704755036,
  12678428094, 12651704274, 12624581774, 12597054506, 12569124894, 12540791079, 12512051180, 12482903298, 12453341124, 12423367110,
  12392979296, 12362175699, 12330954318, 12299308608, 12267231938, 12234731352, 12201813976, 12168459199, 12134660162, 12100433412,
  12065772058, 12030678638, 11995174843, 11959224897, 11922821656, 11885967612, 11848670192, 11810917191, 11772706179, 11734034688,
  11694900240, 11655300315, 11615237467, 11574709148, 11533707604, 11492230179, 11450279461, 11407852761, 11364958000, 11321581795,
  11277705160, 11233336033, 11188471531, 11143202346, 11097354175, 11051007302, 11004158711, 10956805347, 10908944111, 10860571862,
  10811685415, 10762281541, 10712351061, 10661896560, 10610914665, 10559401957, 10507354964, 10454770164, 10401637790, 10347960411,
  10293734342, 10238955854, 10183621135, 10127719858, 10071254579, 10014221330, 9956616050, 9898434627, 9839672882, 9780326566,
  9720391359, 9659855941, 9598722782, 9536987338, 9474644985, 9411691018, 9348120650, 9284016782, 9219447787, 9154232320,
  9088379989, 9021870508, 8954698371, 8886873359, 8818374378, 8749195628, 8679426219, 8608964952, 8537805639, 8465941997,
  8393367581, 8320075828, 8246060052, 8171330544, 8095863132, 8019650687, 7942685884, 7864979269, 7786505153, 7707255736,
  7627241716, 7546436146, 7464888209, 7382551034, 7299396356, 7215415157, 7130598148, 7044935821, 6958439273, 6871077580,
  6782840447, 6693717319, 6603697301, 6512791690, 6420966456, 6328209727, 6234509298, 6139886893, 6044313343, 5947723247,
  5850157133, 5751588508, 5651980235, 5551358151, 5449662071, 5346927395, 5243079702, 5138140164, 5032079962, 4924878241,
  4816519060, 4706978111, 4596229881, 4484255434, 4371031095, 4256532321, 4140735342, 4023607797, 3905145597, 3785293354,
  3664019179, 3541289446, 3417068351, 3291317620, 3163997389, 3035064010, 2904471955, 2772171772, 2638121890, 2502250304,
  2364495057, 2224788943, 2083058235, 1939222007, 1793191558, 1644868001, 1494145385, 1340892139, 1184966700, 1026206198,
  864420025, 699384227, 530824996, 358406971, 181702524, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 415 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 285 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 78333702 78940940 1000000 tailC_130_1024 285 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 168843422332 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    168843422332 * 607238 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 415, (runPrimalTours 415 130 1024 60 (gsInitList180 415)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 415) (b := 130) (epsP := 1024) (s_sub_b := 285) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 78333702) (bp := 78940940) (p := 607238) (q := 1000000)
    (D := 1000000000) (A := 168843422332) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 415 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 243) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 415 172 44000 6 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 243) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 415 172 44000 20 u130 = c172_out := by
  have ha0 : runPrimalTours 415 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 415 172 44000 20 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 415 172 44000 t u130) (show (20 : Nat) = 14 + 6 from rfl)).trans
      ((runPrimalTours_add 415 172 44000 14 6 u130).trans
        ((congrArg (runPrimalTours 415 172 44000 6) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 415 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 415 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 124613803 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 415 W14_D_FIN W14_EPS_172 (runCone 415 w14OuterCone c172_out) = 124613803 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 124613803 D24 (410086 * 410086) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 415 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 415 415 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 415 415 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 415, (gsSchedUQ24_180 415 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 415 w14OuterStages = (runPrimalTours 415 172 W14_EPS_172 20 (runPrimalTours 415 130 W14_EPS_PRE 60 (gsInitList180 415))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 415 w14OuterStages = (runPrimalTours 415 172 44000 20 (runPrimalTours 415 130 1024 60 (gsInitList180 415))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 20 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 415 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 415) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 415) (le_refl 415)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 415) (le_refl 415)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 124613803 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 415 W14_D_FIN W14_EPS_172
            (runCone 415 w14OuterCone (gsSchedUQ24_180 415 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 415 W14_D_FIN W14_EPS_172 (runCone 415 w14OuterCone c172_out) := hmono_n
      _ = 124613803 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((124613803 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((410086 * 410086 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
