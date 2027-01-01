import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 299` Hermite Multiplier (`gamma = 14949053 / 1000000 = 14.949053`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x10` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `90752921` (`gamma_exact = 14.949051 <= 14.949053`).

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
def W14_GAMMA_NUM : Nat := 14949053
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 10 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 752714624, 1500377472, 2242988544, 2980547840, 3713055360, 4440511104, 5162915072, 5880267264, 6592567680,
  7299816320, 8002013184, 8699158272, 9391251584, 10078293120, 10760282880, 11437220864, 12109107072, 12775941504, 13437724160,
  14094455040, 14746134144, 15392761472, 16034337024, 16670860800, 17302332800, 17928753024, 18550121472, 19166438144, 19777703040,
  20383916160, 20985077504, 21581187072, 22172244864, 22758250880, 23339205120, 23915107584, 24485958272, 25051757184, 25612504320,
  26168199680, 26718843264, 27264435072, 27804975104, 28340463360, 28870899840, 29396284544, 29916617472, 30431898624, 30942128000,
  31447305600, 31947431424, 32442505472, 32932527744, 33417498240, 33897416960, 34372283904, 34842099072, 35306862464, 35766574080,
  36221233920, 36670841984, 37115398272, 37554902784, 37989355520, 38418756480, 38843105664, 39262403072, 39676648704, 40085842560,
  40489984640, 40889074944, 41283113472, 41672100224, 42056035200, 42434918400, 42808749824, 43177529472, 43541257344, 43899933440,
  44253557760, 44602130304, 44945651072, 45284120064, 45617537280, 45945902720, 46269216384, 46587478272, 46900688384, 47208846720,
  47511953280, 47810008064, 48103011072, 48390962304, 48673861760, 48951709440, 49224505344, 49492249472, 49754941824, 50012582400,
  50265171200, 50512708224, 50755193472, 50992626944, 51225008640, 51452338560, 51674616704, 51891843072, 52104017664, 52311140480,
  52513211520, 52710230784, 52902198272, 53089113984, 53270977920, 53447790080, 53619550464, 53786259072, 53947915904, 54104520960,
  54256074240, 54402575744, 54544025472, 54680423424, 54811769600, 54938064000, 55059306624, 55175497472, 55286636544, 55392723840,
  55493759360, 55589743104, 55680675072, 55766555264, 55847383680, 55923160320, 55993885184, 56059558272, 56120179584, 56175749120,
  56226266880, 56271732864, 56312147072, 56347509504, 56377820160, 56403079040, 56423286144, 56438441472, 56448545024, 56453596800,
  56453596800, 56448545024, 56438441472, 56423286144, 56403079040, 56377820160, 56347509504, 56312147072, 56271732864, 56226266880,
  56175749120, 56120179584, 56059558272, 55993885184, 55923160320, 55847383680, 55766555264, 55680675072, 55589743104, 55493759360,
  55392723840, 55286636544, 55175497472, 55059306624, 54938064000, 54811769600, 54680423424, 54544025472, 54402575744, 54256074240,
  54104520960, 53947915904, 53786259072, 53619550464, 53447790080, 53270977920, 53089113984, 52902198272, 52710230784, 52513211520,
  52311140480, 52104017664, 51891843072, 51674616704, 51452338560, 51225008640, 50992626944, 50755193472, 50512708224, 50265171200,
  50012582400, 49754941824, 49492249472, 49224505344, 48951709440, 48673861760, 48390962304, 48103011072, 47810008064, 47511953280,
  47208846720, 46900688384, 46587478272, 46269216384, 45945902720, 45617537280, 45284120064, 44945651072, 44602130304, 44253557760,
  43899933440, 43541257344, 43177529472, 42808749824, 42434918400, 42056035200, 41672100224, 41283113472, 40889074944, 40489984640,
  40085842560, 39676648704, 39262403072, 38843105664, 38418756480, 37989355520, 37554902784, 37115398272, 36670841984, 36221233920,
  35766574080, 35306862464, 34842099072, 34372283904, 33897416960, 33417498240, 32932527744, 32442505472, 31947431424, 31447305600,
  30942128000, 30431898624, 29916617472, 29396284544, 28870899840, 28340463360, 27804975104, 27264435072, 26718843264, 26168199680,
  25612504320, 25051757184, 24485958272, 23915107584, 23339205120, 22758250880, 22172244864, 21581187072, 20985077504, 20383916160,
  19777703040, 19166438144, 18550121472, 17928753024, 17302332800, 16670860800, 16034337024, 15392761472, 14746134144, 14094455040,
  13437724160, 12775941504, 12109107072, 11437220864, 10760282880, 10078293120, 9391251584, 8699158272, 8002013184, 7299816320,
  6592567680, 5880267264, 5162915072, 4440511104, 3713055360, 2980547840, 2242988544, 1500377472, 752714624, 0]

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
[0, 109237266, 217759869, 325567623, 432660321, 539037734, 644699611, 749645676, 853875629, 957389144,
  1060185869, 1162265424, 1263627402, 1364271364, 1464196843, 1563403338, 1661890315, 1759657205, 1856703402, 1953028262,
  2048631099, 2143511187, 2237667754, 2331099984, 2423807011, 2515787918, 2607041734, 2697567431, 2787363919, 2876430045,
  2964764587, 3052366248, 3139233654, 3225365346, 3310759772, 3395415281, 3479330112, 3562502384, 3644930080, 3726611030,
  3807542890, 3887723106, 3967153800, 4045837140, 4123775174, 4200969789, 4277422917, 4353136454, 4428112979, 4502353710,
  4575860474, 4648635060, 4720679220, 4791994669, 4862583084, 4932446106, 5001585337, 5070002297, 5137698513, 5204675476,
  5270934638, 5336477415, 5401305182, 5465419231, 5528820863, 5591511340, 5653491886, 5714763687, 5775327840, 5835185453,
  5894337596, 5952785298, 6010529549, 6067571300, 6123911461, 6179550903, 6234490402, 6288730748, 6342272690, 6395116935,
  6447264149, 6498714956, 6549470613, 6599532892, 6648902159, 6697578849, 6745563239, 6792855560, 6839456118, 6885365054,
  6930582464, 6975109127, 7018945039, 7062090148, 7104544354, 7146307509, 7187379415, 7227759824, 7267448570, 7306445302,
  7344749616, 7382361056, 7419279251, 7455503634, 7491033583, 7525868564, 7560007838, 7593451052, 7626197495, 7658246243,
  7689596310, 7720246647, 7750196140, 7779443769, 7807988283, 7835828363, 7862962618, 7889389584, 7915107897, 7940115939,
  7964412016, 7987994351, 8010861349, 8033011204, 8054441619, 8075150628, 8095136076, 8114395539, 8132926810, 8150727237,
  8167794462, 8184125570, 8199717834, 8214568326, 8228673979, 8242031629, 8254637948, 8266489439, 8277582485, 8287913317,
  8297478005, 8306272468, 8314292406, 8321533523, 8327991129, 8333660326, 8338535995, 8342612782, 8345885081, 8348347021,
  8349992443, 8350814886, 8350807558, 8349963401, 8348274858, 8345733956, 8342332267, 8338060862, 8332910260, 8326870373,
  8319930432, 8312078940, 8303303479, 8293590643, 8282925881, 8271293296, 8258675403, 8245052759, 8230403521, 8214702779,
  8197920835, 8180663243, 8162937925, 8144731502, 8126024989, 8106826329, 8087132640, 8067034618, 8046357962, 8025182958,
  8003506595, 7981325820, 7958637537, 7935438608, 7911725852, 7887496042, 7862740004, 7837460325, 7811653636, 7785316521,
  7758445512, 7731037089, 7703081491, 7674581290, 7645532804, 7615932308, 7585775994, 7555053540, 7523767505, 7491913925,
  7459488744, 7426487854, 7392907080, 7358742179, 7323988834, 7288635731, 7252685343, 7216133133, 7178974481, 7141204687,
  7102818970, 7063900236, 7024516863, 6984487512, 6943821796, 6902499436, 6860514932, 6817878071, 6774567765, 6730578220,
  6685998554, 6640727573, 6594759097, 6548086850, 6500704395, 6452605176, 6403782515, 6354246710, 6303973599, 6252956060,
  6201186777, 6148676304, 6095398962, 6041346961, 5986531008, 5930924166, 5874575628, 5817438535, 5759484632, 5700704913,
  5641090100, 5580630697, 5519337814, 5457180540, 5394148593, 5330231433, 5265418179, 5199720143, 5133103310, 5065555825,
  4997065499, 4927654074, 4857292400, 4785915094, 4713562704, 4640208758, 4565816141, 4490410712, 4413932311, 4336416362,
  4257788469, 4178069834, 4097231665, 4015253140, 3932118348, 3847803016, 3762281667, 3675535403, 3587540590, 3498272729,
  3407708094, 3315814376, 3222587537, 3127972247, 3031936678, 2934447270, 2835468290, 2734961543, 2632887250, 2529201855,
  2423859933, 2316812145, 2208017045, 2097402769, 1984907518, 1870464265, 1753999487, 1635432495, 1514674863, 1391628031,
  1266186437, 1138218987, 1007584717, 874121523, 737639821, 597917089, 454681667, 307601776, 156256951, 0]

private def eVec130 : List Nat :=
[0, 20029676, 39853097, 59469639, 78878699, 98079696, 117072070, 135855280, 154428809, 172792158,
  190944850, 208886425, 226616445, 244134491, 261440161, 278533074, 295412866, 312079192, 328531725, 344770155,
  360794189, 376603552, 392197987, 407577251, 422741119, 437689384, 452421850, 466938343, 481238698, 495322771,
  509190430, 522841558, 536276053, 549493828, 562494809, 575278936, 587846164, 600196460, 612329807, 624246197,
  635945638, 647428150, 658695402, 669749049, 680590735, 691222090, 701644732, 711860267, 721870287, 731676374,
  741280095, 750683009, 759886659, 768892579, 777702289, 786317298, 794739105, 802969196, 811009044, 818860115,
  826523859, 834001718, 841295121, 848405489, 855334227, 862082735, 868652397, 875044590, 881260679, 887302019,
  893169954, 898865817, 904390932, 909746614, 914934164, 919954877, 924810036, 929500913, 934028774, 938394872,
  942600451, 946646746, 950534983, 954266376, 957842134, 961263452, 964531519, 967647513, 970612605, 973427955,
  976094716, 978614029, 980987030, 983214844, 985298587, 987239368, 989038287, 990696434, 992214893, 993594739,
  994837037, 995942845, 996913214, 997749185, 998451792, 999022061, 999461010, 999769649, 999948981, 1000000000,
  999923693, 999721040, 999393012, 998940574, 998364683, 997666289, 996846334, 995905753, 994845473, 993666416,
  992369496, 990955618, 989425683, 987780584, 986021206, 984148428, 982163122, 980066155, 977858386, 975540665,
  973113840, 970578750, 967936226, 965187097, 962332181, 959372293, 956308240, 953140823, 949870838, 946499073,
  943026311, 939453330, 935780899, 932009785, 928140746, 924174535, 920111901, 915953584, 911700321, 907352842,
  902911871, 898378129, 893752328, 889035177, 884227379, 879329630, 874342623, 869267044, 864103574, 858852891,
  853515663, 848092558, 842584236, 836991352, 831314557, 825554497, 819711811, 813787136, 807781101, 801694334,
  795527455, 789360576, 783193697, 777026818, 770859939, 764693060, 758526181, 752359302, 746192423, 740025544,
  733858665, 727691786, 721524907, 715358028, 709191149, 703024270, 696857391, 690690512, 684523633, 678356754,
  672189875, 666022996, 659856117, 653689238, 647522359, 641355480, 635188601, 629021722, 622854843, 616687964,
  610521085, 604354206, 598187327, 592020448, 585853569, 579686690, 573519811, 567352932, 561186053, 555019174,
  548852295, 542685416, 536518537, 530351658, 524184779, 518017900, 511851021, 505684142, 499517263, 493350384,
  487183505, 481016626, 474849747, 468682868, 462515989, 456349110, 450182231, 444015352, 437848473, 431681594,
  425514715, 419347836, 413180957, 407014078, 400847199, 394680320, 388513440, 382346560, 376179680, 370012800,
  363845920, 357679040, 351512160, 345345280, 339178400, 333011520, 326844640, 320677760, 314510880, 308344000,
  302177120, 296010240, 289843360, 283676480, 277509600, 271342720, 265175840, 259008960, 252842080, 246675200,
  240508320, 234341440, 228174560, 222007680, 215840800, 209673920, 203507040, 197340160, 191173280, 185006400,
  178839520, 172672640, 166505760, 160338880, 154172000, 148005120, 141838240, 135671360, 129504480, 123337600,
  117170720, 111003840, 104836960, 98670080, 92503200, 86336320, 80169440, 74002560, 67835680, 61668800,
  55501920, 49335040, 43168160, 37001280, 30834400, 24667520, 18500640, 12333760, 6166880, 0]

private def u130 : List Nat :=
[0, 109237267, 217759870, 325567624, 432660322, 539037735, 644699612, 749645677, 853875630, 957389145,
  1060185870, 1162265425, 1263627403, 1364271365, 1464196844, 1563403339, 1661890316, 1759657206, 1856703403, 1953028263,
  2048631100, 2143511188, 2237667755, 2331099985, 2423807012, 2515787919, 2607041735, 2697567432, 2787363920, 2876430046,
  2964764588, 3052366249, 3139233655, 3225365347, 3310759773, 3395415282, 3479330113, 3562502385, 3644930081, 3726611031,
  3807542891, 3887723107, 3967153801, 4045837141, 4123775175, 4200969790, 4277422918, 4353136455, 4428112980, 4502353711,
  4575860475, 4648635061, 4720679221, 4791994670, 4862583085, 4932446107, 5001585338, 5070002298, 5137698514, 5204675477,
  5270934639, 5336477416, 5401305183, 5465419232, 5528820864, 5591511341, 5653491887, 5714763688, 5775327841, 5835185454,
  5894337597, 5952785299, 6010529550, 6067571301, 6123911462, 6179550904, 6234490403, 6288730749, 6342272691, 6395116936,
  6447264150, 6498714957, 6549470614, 6599532893, 6648902160, 6697578850, 6745563240, 6792855561, 6839456119, 6885365055,
  6930582465, 6975109128, 7018945040, 7062090149, 7104544355, 7146307510, 7187379416, 7227759825, 7267448571, 7306445303,
  7344749617, 7382361057, 7419279252, 7455503635, 7491033584, 7525868565, 7560007839, 7593451053, 7626197496, 7658246244,
  7689596311, 7720246648, 7750196141, 7779443770, 7807988284, 7835828364, 7862962619, 7889389585, 7915107898, 7940115940,
  7964412017, 7987994352, 8010861350, 8033011205, 8054441620, 8075150629, 8095136077, 8114395540, 8132926811, 8150727238,
  8167794463, 8184125571, 8199717835, 8214568327, 8228673980, 8242031630, 8254637949, 8266489440, 8277582486, 8287913318,
  8297478006, 8306272469, 8314292407, 8321533524, 8327991130, 8333660327, 8338535996, 8342612783, 8345885082, 8348347022,
  8349992444, 8350814887, 8350807559, 8349963402, 8348274859, 8345733957, 8342332268, 8338060863, 8332910261, 8326870374,
  8319930433, 8312078941, 8303303480, 8293590644, 8282925882, 8271293297, 8258675404, 8245052760, 8230403522, 8214702780,
  8197920836, 8180663244, 8162937926, 8144731503, 8126024990, 8106826330, 8087132641, 8067034619, 8046357963, 8025182959,
  8003506596, 7981325821, 7958637538, 7935438609, 7911725853, 7887496043, 7862740005, 7837460326, 7811653637, 7785316522,
  7758445513, 7731037090, 7703081492, 7674581291, 7645532805, 7615932309, 7585775995, 7555053541, 7523767506, 7491913926,
  7459488745, 7426487855, 7392907081, 7358742180, 7323988835, 7288635732, 7252685344, 7216133134, 7178974482, 7141204688,
  7102818971, 7063900237, 7024516864, 6984487513, 6943821797, 6902499437, 6860514933, 6817878072, 6774567766, 6730578221,
  6685998555, 6640727574, 6594759098, 6548086851, 6500704396, 6452605177, 6403782516, 6354246711, 6303973600, 6252956061,
  6201186778, 6148676305, 6095398963, 6041346962, 5986531009, 5930924167, 5874575629, 5817438536, 5759484633, 5700704914,
  5641090101, 5580630698, 5519337815, 5457180541, 5394148594, 5330231434, 5265418180, 5199720144, 5133103311, 5065555826,
  4997065500, 4927654075, 4857292401, 4785915095, 4713562705, 4640208759, 4565816142, 4490410713, 4413932312, 4336416363,
  4257788470, 4178069835, 4097231666, 4015253141, 3932118349, 3847803017, 3762281668, 3675535404, 3587540591, 3498272730,
  3407708095, 3315814377, 3222587538, 3127972248, 3031936679, 2934447271, 2835468291, 2734961544, 2632887251, 2529201856,
  2423859934, 2316812146, 2208017046, 2097402770, 1984907519, 1870464266, 1753999488, 1635432496, 1514674864, 1391628032,
  1266186438, 1138218988, 1007584718, 874121524, 737639822, 597917090, 454681668, 307601777, 156256952, 0]

private def c172_out : List Nat :=
[0, 90752922, 180930086, 270531930, 359558936, 448011566, 535890806, 623196624, 709929454, 796089710,
  881677787, 966694059, 1051138879, 1135012580, 1218315474, 1301047818, 1383209882, 1464801916, 1545824148, 1626276784,
  1706160010, 1785473952, 1864218751, 1942394526, 2020001374, 2097039369, 2173508524, 2249408867, 2324740403, 2399503113,
  2473696955, 2547321862, 2620377743, 2692864483, 2764781901, 2836129832, 2906908085, 2977116443, 3046754665, 3115822481,
  3184320105, 3252248149, 3319606165, 3386393765, 3452610445, 3518255671, 3583328970, 3647829749, 3711757384, 3775111773,
  3837892227, 3900098024, 3961728410, 4022782599, 4083259769, 4143159066, 4202479700, 4261220746, 4319381241, 4376960186,
  4433956650, 4490369557, 4546197792, 4601440310, 4656095913, 4710163698, 4763642493, 4816530970, 4868827756, 4920531432,
  4971640531, 5022153660, 5072069253, 5121385696, 5170101320, 5218214404, 5265723303, 5312626182, 5358921149, 5404606252,
  5449679677, 5494139449, 5537983227, 5581208917, 5623814284, 5665796890, 5707154462, 5747884389, 5787984283, 5827451335,
  5866282876, 5904476086, 5942028039, 5978935734, 6015196047, 6050805721, 6085761411, 6120059652, 6153696857, 6186669321,
  6218973173, 6250604541, 6281559253, 6311832976, 6341421207, 6370319260, 6398522255, 6426025108, 6452822511, 6478908921,
  6504278542, 6528925368, 6552843010, 6576024756, 6598463542, 6620151917, 6641082002, 6661245449, 6680633383, 6699236365,
  6717044246, 6734046112, 6750230167, 6765583574, 6780092269, 6793740678, 6806511368, 6818384521, 6829336297, 6839903708,
  6850085050, 6859878591, 6869282591, 6878356889, 6887128731, 6895503695, 6903479979, 6911051495, 6918220667, 6924985636,
  6931344521, 6937295423, 6942832033, 6947956803, 6952667773, 6956962960, 6960840363, 6964293437, 6967315552, 6969913750,
  6972095158, 6973839165, 6975138912, 6976010946, 6976448376, 6976453740, 6976048729, 6975197567, 6973893110, 6972137850,
  6969939214, 6967284997, 6964172769, 6960600062, 6956564398, 6952063257, 6947099193, 6941669658, 6935766898, 6929388257,
  6922536323, 6915208407, 6907412430, 6899135009, 6890357158, 6881086815, 6871321097, 6861150696, 6850401309, 6839153220,
  6827403413, 6815148833, 6802386381, 6789112916, 6775325253, 6761020163, 6746188467, 6730832750, 6714949640, 6698535716,
  6681587507, 6664101491, 6646067901, 6627489306, 6608362021, 6588682317, 6568446382, 6547643889, 6526277394, 6504342929,
  6481836433, 6458753794, 6435090833, 6410843301, 6386006878, 6360570244, 6334535869, 6307899209, 6280655640, 6252800457,
  6224328873, 6195323789, 6165853578, 6135736895, 6104983348, 6073572651, 6041499298, 6008773070, 5975372873, 5941292907,
  5906622282, 5871259799, 5835199270, 5798434412, 5760958780, 5722765811, 5683848819, 5644218095, 5603849468, 5562735807,
  5520869788, 5478261957, 5434886625, 5390735992, 5345820756, 5300113970, 5253664817, 5206426426, 5158370532, 5109488117,
  5059769892, 5009206349, 4957808585, 4905545676, 4852407327, 4798382983, 4743461749, 4687654922, 4630928472, 4573270527,
  4514668882, 4455145261, 4394670495, 4333179183, 4270711853, 4207242012, 4142732523, 4077209223, 4010611927, 3942976035,
  3874227126, 3804386372, 3733424954, 3661322017, 3588061620, 3513619455, 3437970009, 3361094346, 3282968791, 3203568801,
  3122870606, 3040841845, 2957478429, 2872724970, 2786549579, 2698918630, 2609796319, 2519144372, 2426922925, 2333088330,
  2237595059, 2140393660, 2041442562, 1940669760, 1838013297, 1733405967, 1626774043, 1518036599, 1407104934, 1293880161,
  1178256329, 1060101867, 939275212, 815613494, 688926105, 558989091, 425528644, 288209403, 146603740, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 299 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 169 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 48213234 48586980 1000000 tailC_130_1024 169 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 96719519920 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    96719519920 * 373746 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 299, (runPrimalTours 299 130 1024 40 (gsInitList180 299)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 299) (b := 130) (epsP := 1024) (s_sub_b := 169) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 48213234) (bp := 48586980) (p := 373746) (q := 1000000)
    (D := 1000000000) (A := 96719519920) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 299 172 44000 10 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 127) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 299 W14_D_FIN W14_EPS_172 (runCone 299 w14OuterCone c172_out) = 90752921 := by
  change gsClosingVal 299 172 44000 c172_out = 90752921
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 90752921 D24 (14949053 * 14949053) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 299 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 299 299 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 299 299 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 299, (gsSchedUQ24_180 299 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 299 w14OuterStages = (runPrimalTours 299 172 W14_EPS_172 10 (runPrimalTours 299 130 W14_EPS_PRE 40 (gsInitList180 299))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 299 w14OuterStages = (runPrimalTours 299 172 44000 10 (runPrimalTours 299 130 1024 40 (gsInitList180 299))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 10 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 299 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 299) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 299) (le_refl 299)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 299) (le_refl 299)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 90752921 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 299 W14_D_FIN W14_EPS_172
            (runCone 299 w14OuterCone (gsSchedUQ24_180 299 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 299 W14_D_FIN W14_EPS_172 (runCone 299 w14OuterCone c172_out) := hmono_n
      _ = 90752921 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((90752921 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((14949053 * 14949053 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
