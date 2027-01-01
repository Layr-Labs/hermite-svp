import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 339` Hermite Multiplier (`gamma = 21092343 / 1000000 = 21.092343`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x14` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `102304445` (`gamma_exact = 21.092342 <= 21.092343`).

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
def W14_GAMMA_NUM : Nat := 21092343
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 14 W14_EPS_172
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
[0, 853750144, 1702448512, 2546095104, 3384689920, 4218232960, 5046724224, 5870163712, 6688551424, 7501887360,
  8310171520, 9113403904, 9911584512, 10704713344, 11492790400, 12275815680, 13053789184, 13826710912, 14594580864, 15357399040,
  16115165440, 16867880064, 17615542912, 18358153984, 19095713280, 19828220800, 20555676544, 21278080512, 21995432704, 22707733120,
  23414981760, 24117178624, 24814323712, 25506417024, 26193458560, 26875448320, 27552386304, 28224272512, 28891106944, 29552889600,
  30209620480, 30861299584, 31507926912, 32149502464, 32786026240, 33417498240, 34043918464, 34665286912, 35281603584, 35892868480,
  36499081600, 37100242944, 37696352512, 38287410304, 38873416320, 39454370560, 40030273024, 40601123712, 41166922624, 41727669760,
  42283365120, 42834008704, 43379600512, 43920140544, 44455628800, 44986065280, 45511449984, 46031782912, 46547064064, 47057293440,
  47562471040, 48062596864, 48557670912, 49047693184, 49532663680, 50012582400, 50487449344, 50957264512, 51422027904, 51881739520,
  52336399360, 52786007424, 53230563712, 53670068224, 54104520960, 54533921920, 54958271104, 55377568512, 55791814144, 56201008000,
  56605150080, 57004240384, 57398278912, 57787265664, 58171200640, 58550083840, 58923915264, 59292694912, 59656422784, 60015098880,
  60368723200, 60717295744, 61060816512, 61399285504, 61732702720, 62061068160, 62384381824, 62702643712, 63015853824, 63324012160,
  63627118720, 63925173504, 64218176512, 64506127744, 64789027200, 65066874880, 65339670784, 65607414912, 65870107264, 66127747840,
  66380336640, 66627873664, 66870358912, 67107792384, 67340174080, 67567504000, 67789782144, 68007008512, 68219183104, 68426305920,
  68628376960, 68825396224, 69017363712, 69204279424, 69386143360, 69562955520, 69734715904, 69901424512, 70063081344, 70219686400,
  70371239680, 70517741184, 70659190912, 70795588864, 70926935040, 71053229440, 71174472064, 71290662912, 71401801984, 71507889280,
  71608924800, 71704908544, 71795840512, 71881720704, 71962549120, 72038325760, 72109050624, 72174723712, 72235345024, 72290914560,
  72341432320, 72386898304, 72427312512, 72462674944, 72492985600, 72518244480, 72538451584, 72553606912, 72563710464, 72568762240,
  72568762240, 72563710464, 72553606912, 72538451584, 72518244480, 72492985600, 72462674944, 72427312512, 72386898304, 72341432320,
  72290914560, 72235345024, 72174723712, 72109050624, 72038325760, 71962549120, 71881720704, 71795840512, 71704908544, 71608924800,
  71507889280, 71401801984, 71290662912, 71174472064, 71053229440, 70926935040, 70795588864, 70659190912, 70517741184, 70371239680,
  70219686400, 70063081344, 69901424512, 69734715904, 69562955520, 69386143360, 69204279424, 69017363712, 68825396224, 68628376960,
  68426305920, 68219183104, 68007008512, 67789782144, 67567504000, 67340174080, 67107792384, 66870358912, 66627873664, 66380336640,
  66127747840, 65870107264, 65607414912, 65339670784, 65066874880, 64789027200, 64506127744, 64218176512, 63925173504, 63627118720,
  63324012160, 63015853824, 62702643712, 62384381824, 62061068160, 61732702720, 61399285504, 61060816512, 60717295744, 60368723200,
  60015098880, 59656422784, 59292694912, 58923915264, 58550083840, 58171200640, 57787265664, 57398278912, 57004240384, 56605150080,
  56201008000, 55791814144, 55377568512, 54958271104, 54533921920, 54104520960, 53670068224, 53230563712, 52786007424, 52336399360,
  51881739520, 51422027904, 50957264512, 50487449344, 50012582400, 49532663680, 49047693184, 48557670912, 48062596864, 47562471040,
  47057293440, 46547064064, 46031782912, 45511449984, 44986065280, 44455628800, 43920140544, 43379600512, 42834008704, 42283365120,
  41727669760, 41166922624, 40601123712, 40030273024, 39454370560, 38873416320, 38287410304, 37696352512, 37100242944, 36499081600,
  35892868480, 35281603584, 34665286912, 34043918464, 33417498240, 32786026240, 32149502464, 31507926912, 30861299584, 30209620480,
  29552889600, 28891106944, 28224272512, 27552386304, 26875448320, 26193458560, 25506417024, 24814323712, 24117178624, 23414981760,
  22707733120, 21995432704, 21278080512, 20555676544, 19828220800, 19095713280, 18358153984, 17615542912, 16867880064, 16115165440,
  15357399040, 14594580864, 13826710912, 13053789184, 12275815680, 11492790400, 10704713344, 9911584512, 9113403904, 8310171520,
  7501887360, 6688551424, 5870163712, 5046724224, 4218232960, 3384689920, 2546095104, 1702448512, 853750144, 0]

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
[0, 123220533, 245723287, 367508470, 488576288, 608926944, 728560639, 847477571, 965677935, 1083161922,
  1199929719, 1315981509, 1431317470, 1545937776, 1659842595, 1773032089, 1885506414, 1997265721, 2108310155, 2218639855,
  2328254952, 2437155569, 2545341819, 2652813806, 2759571626, 2865615364, 2970945093, 3075560877, 3179462767, 3282650804,
  3385125014, 3486885413, 3587932000, 3688264764, 3787883680, 3886788704, 3984979779, 4082456831, 4179219767, 4275268480,
  4370602841, 4465222706, 4559127908, 4652318261, 4744793558, 4836553571, 4927598047, 5017926711, 5107539263, 5196435377,
  5284614701, 5372076856, 5458821433, 5544847994, 5630156072, 5714745166, 5798614743, 5881764233, 5964193030, 6045900489,
  6126885925, 6207148612, 6286687779, 6365502608, 6443592234, 6520955740, 6597592155, 6673500451, 6748679539, 6823128264,
  6896845405, 6969829665, 7042079670, 7113593961, 7184370986, 7254409094, 7323706525, 7392261396, 7460071691, 7527135240,
  7593449699, 7659012514, 7723825807, 7787891746, 7851212379, 7913789593, 7975625320, 8036721456, 8097080580, 8156703910,
  8215593273, 8273750458, 8331177217, 8387875265, 8443846280, 8499091901, 8553613731, 8607413290, 8660492105, 8712851667,
  8764493429, 8815418805, 8865629172, 8915125820, 8963910051, 9011983127, 9059346273, 9106000674, 9151947426, 9197187639,
  9241722381, 9285552682, 9328679532, 9371103882, 9412826642, 9453848683, 9494170781, 9533793726, 9572718267, 9610945111,
  9648474924, 9685308330, 9721446586, 9756891465, 9791643331, 9825702620, 9859069609, 9891744530, 9923727688, 9955019224,
  9985619233, 10015528495, 10044747006, 10073274714, 10101111519, 10128257273, 10154711778, 10180474786, 10205546131, 10229925462,
  10253612375, 10276606415, 10298907209, 10320514191, 10341426739, 10361644319, 10381166193, 10399992007, 10418121049, 10435552396,
  10452285062, 10468317999, 10483650091, 10498280319, 10512207432, 10525430111, 10537946965, 10549756531, 10560857443, 10571248084,
  10580926760, 10589891694, 10598141292, 10605673746, 10612486760, 10618578368, 10623946415, 10628588477, 10632502347, 10635685374,
  10638135198, 10639848906, 10640823769, 10641056860, 10640545112, 10639285361, 10637274279, 10634508369, 10630984015, 10626697446,
  10621644734, 10615821796, 10609224334, 10601848050, 10593688255, 10584740051, 10574998320, 10564457707, 10553112605, 10540957145,
  10527985167, 10514190209, 10499565480, 10484103922, 10467797978, 10450639675, 10432620585, 10413731779, 10393963776, 10373306488,
  10351749147, 10329280254, 10305887393, 10281557156, 10256274993, 10230025008, 10202789714, 10174549670, 10145283031, 10114964888,
  10083565543, 10051690550, 10019347831, 9986524007, 9953200093, 9919384032, 9885072942, 9850357519, 9815063462, 9779271058,
  9742977294, 9706179118, 9668873434, 9631057105, 9592726948, 9553879738, 9514506299, 9474609219, 9434185129, 9393230613,
  9351742203, 9309716379, 9267143380, 9224025778, 9180359891, 9136141995, 9091368280, 9046028425, 9000124989, 8953654008,
  8906611426, 8858993136, 8810794961, 8762012659, 8712641913, 8662671409, 8612103621, 8560934010, 8509157957, 8456770762,
  8403767644, 8350231509, 8296230735, 8241583984, 8186300868, 8130361108, 8073759203, 8016504941, 7958577234, 7899970289,
  7840773222, 7780884841, 7720298965, 7659009318, 7597009462, 7534292842, 7470852780, 7406699574, 7341809062, 7276174122,
  7209787438, 7142659564, 7074764821, 7006095419, 6936662066, 6866437824, 6795471885, 6723717391, 6651146087, 6577748967,
  6503516753, 6428439949, 6352529665, 6275754990, 6198105642, 6119571081, 6040140426, 5959824989, 5878590755, 5796425869,
  5713318142, 5629289316, 5544310241, 5458315534, 5371345743, 5283374396, 5194364378, 5104341548, 5013245746, 4921112396,
  4827867103, 4733531067, 4638075497, 4541479571, 4443727378, 4344794645, 4244655895, 4143292230, 4040680016, 3936794754,
  3831612719, 3725101600, 3617257361, 3508024671, 3397371701, 3285264892, 3171668511, 3056544364, 2939852670, 2821549874,
  2701590551, 2579925362, 2456512861, 2331281184, 2204168532, 2075107878, 1944025699, 1810841306, 1675466273, 1537802040,
  1397743045, 1255158195, 1109906524, 961825929, 810726826, 656386693, 498533870, 336836578, 170874352, 0]

private def eVec130 : List Nat :=
[0, 16409856, 32689068, 48837131, 64853558, 80737878, 96489632, 112108379, 127593690, 142945153,
  158162368, 173244950, 188192529, 203004746, 217681259, 232221735, 246625859, 260893324, 275023840, 289017126,
  302872917, 316590958, 330171005, 343612828, 356916209, 370080940, 383106824, 395993677, 408741326, 421349606,
  433818367, 446147467, 458336774, 470386167, 482295537, 494064781, 505693810, 517182543, 528530906, 539738839,
  550806288, 561733210, 572519569, 583165340, 593670505, 604035056, 614258992, 624342321, 634285060, 644087232,
  653748871, 663270017, 672650716, 681891025, 690991006, 699950729, 708770273, 717449720, 725989164, 734388702,
  742648439, 750768488, 758748966, 766589998, 774291716, 781854257, 789277764, 796562388, 803708282, 810715610,
  817584537, 824315236, 830907886, 837362671, 843679778, 849859403, 855901744, 861807007, 867575400, 873207138,
  878702441, 884061531, 889285456, 894375257, 899331965, 904156604, 908850190, 913413730, 917848226, 922154670,
  926334046, 930387333, 934315500, 938119510, 941800318, 945358871, 948796110, 952112968, 955310371, 958389238,
  961350481, 964195004, 966923706, 969537478, 972037202, 974423758, 976698015, 978860836, 980913081, 982855598,
  984689232, 986414820, 988033194, 989545179, 990951592, 992253246, 993450947, 994545494, 995537680, 996428294,
  997218117, 997907923, 998498482, 998990559, 999384909, 999682285, 999883433, 999989093, 1000000000, 999916882,
  999740463, 999471461, 999110587, 998658548, 998116046, 997483777, 996762430, 995952692, 995055242, 994070754,
  992999899, 991843341, 990601739, 989275747, 987866014, 986373185, 984797898, 983140789, 981402486, 979583613,
  977684792, 975706636, 973649756, 971514758, 969302242, 967012804, 964647038, 962205529, 959688860, 957097609,
  954432351, 951693654, 948882083, 945998199, 943042558, 940015712, 936918209, 933750592, 930513402, 927207171,
  923832433, 920389714, 916879536, 913302420, 909658879, 905949424, 902174564, 898334800, 894430632, 890462555,
  886431062, 882336639, 878179771, 873960939, 869680619, 865339283, 860937402, 856475441, 851953862, 847373123,
  842733681, 838035986, 833280486, 828467627, 823597849, 818671590, 813689285, 808651364, 803558257, 798410386,
  793208174, 787952038, 782642394, 777279652, 771864221, 766396507, 760876912, 755305835, 749683671, 744010814,
  738287654, 732564494, 726841334, 721118174, 715395014, 709671854, 703948694, 698225534, 692502374, 686779214,
  681056054, 675332894, 669609734, 663886574, 658163414, 652440254, 646717094, 640993934, 635270774, 629547614,
  623824454, 618101294, 612378134, 606654974, 600931814, 595208654, 589485494, 583762334, 578039174, 572316014,
  566592854, 560869694, 555146534, 549423374, 543700214, 537977054, 532253894, 526530734, 520807574, 515084414,
  509361254, 503638094, 497914934, 492191774, 486468614, 480745454, 475022294, 469299134, 463575974, 457852814,
  452129654, 446406494, 440683334, 434960174, 429237014, 423513854, 417790694, 412067534, 406344374, 400621214,
  394898054, 389174894, 383451734, 377728574, 372005414, 366282254, 360559094, 354835934, 349112774, 343389614,
  337666454, 331943294, 326220134, 320496974, 314773814, 309050654, 303327494, 297604334, 291881174, 286158014,
  280434854, 274711694, 268988534, 263265374, 257542214, 251819054, 246095894, 240372734, 234649574, 228926414,
  223203254, 217480094, 211756934, 206033774, 200310614, 194587454, 188864294, 183141134, 177417974, 171694814,
  165971654, 160248494, 154525334, 148802174, 143079014, 137355854, 131632694, 125909534, 120186374, 114463214,
  108740054, 103016894, 97293734, 91570574, 85847414, 80124254, 74401093, 68677932, 62954771, 57231610,
  51508449, 45785288, 40062127, 34338966, 28615805, 22892644, 17169483, 11446322, 5723161, 0]

private def u130 : List Nat :=
[0, 123220534, 245723288, 367508471, 488576289, 608926945, 728560640, 847477572, 965677936, 1083161923,
  1199929720, 1315981510, 1431317471, 1545937777, 1659842596, 1773032090, 1885506415, 1997265722, 2108310156, 2218639856,
  2328254953, 2437155570, 2545341820, 2652813807, 2759571627, 2865615365, 2970945094, 3075560878, 3179462768, 3282650805,
  3385125015, 3486885414, 3587932001, 3688264765, 3787883681, 3886788705, 3984979780, 4082456832, 4179219768, 4275268481,
  4370602842, 4465222707, 4559127909, 4652318262, 4744793559, 4836553572, 4927598048, 5017926712, 5107539264, 5196435378,
  5284614702, 5372076857, 5458821434, 5544847995, 5630156073, 5714745167, 5798614744, 5881764234, 5964193031, 6045900490,
  6126885926, 6207148613, 6286687780, 6365502609, 6443592235, 6520955741, 6597592156, 6673500452, 6748679540, 6823128265,
  6896845406, 6969829666, 7042079671, 7113593962, 7184370987, 7254409095, 7323706526, 7392261397, 7460071692, 7527135241,
  7593449700, 7659012515, 7723825808, 7787891747, 7851212380, 7913789594, 7975625321, 8036721457, 8097080581, 8156703911,
  8215593274, 8273750459, 8331177218, 8387875266, 8443846281, 8499091902, 8553613732, 8607413291, 8660492106, 8712851668,
  8764493430, 8815418806, 8865629173, 8915125821, 8963910052, 9011983128, 9059346274, 9106000675, 9151947427, 9197187640,
  9241722382, 9285552683, 9328679533, 9371103883, 9412826643, 9453848684, 9494170782, 9533793727, 9572718268, 9610945112,
  9648474925, 9685308331, 9721446587, 9756891466, 9791643332, 9825702621, 9859069610, 9891744531, 9923727689, 9955019225,
  9985619234, 10015528496, 10044747007, 10073274715, 10101111520, 10128257274, 10154711779, 10180474787, 10205546132, 10229925463,
  10253612376, 10276606416, 10298907210, 10320514192, 10341426740, 10361644320, 10381166194, 10399992008, 10418121050, 10435552397,
  10452285063, 10468318000, 10483650092, 10498280320, 10512207433, 10525430112, 10537946966, 10549756532, 10560857444, 10571248085,
  10580926761, 10589891695, 10598141293, 10605673747, 10612486761, 10618578369, 10623946416, 10628588478, 10632502348, 10635685375,
  10638135199, 10639848907, 10640823770, 10641056861, 10640545113, 10639285362, 10637274280, 10634508370, 10630984016, 10626697447,
  10621644735, 10615821797, 10609224335, 10601848051, 10593688256, 10584740052, 10574998321, 10564457708, 10553112606, 10540957146,
  10527985168, 10514190210, 10499565481, 10484103923, 10467797979, 10450639676, 10432620586, 10413731780, 10393963777, 10373306489,
  10351749148, 10329280255, 10305887394, 10281557157, 10256274994, 10230025009, 10202789715, 10174549671, 10145283032, 10114964889,
  10083565544, 10051690551, 10019347832, 9986524008, 9953200094, 9919384033, 9885072943, 9850357520, 9815063463, 9779271059,
  9742977295, 9706179119, 9668873435, 9631057106, 9592726949, 9553879739, 9514506300, 9474609220, 9434185130, 9393230614,
  9351742204, 9309716380, 9267143381, 9224025779, 9180359892, 9136141996, 9091368281, 9046028426, 9000124990, 8953654009,
  8906611427, 8858993137, 8810794962, 8762012660, 8712641914, 8662671410, 8612103622, 8560934011, 8509157958, 8456770763,
  8403767645, 8350231510, 8296230736, 8241583985, 8186300869, 8130361109, 8073759204, 8016504942, 7958577235, 7899970290,
  7840773223, 7780884842, 7720298966, 7659009319, 7597009463, 7534292843, 7470852781, 7406699575, 7341809063, 7276174123,
  7209787439, 7142659565, 7074764822, 7006095420, 6936662067, 6866437825, 6795471886, 6723717392, 6651146088, 6577748968,
  6503516754, 6428439950, 6352529666, 6275754991, 6198105643, 6119571082, 6040140427, 5959824990, 5878590756, 5796425870,
  5713318143, 5629289317, 5544310242, 5458315535, 5371345744, 5283374397, 5194364379, 5104341549, 5013245747, 4921112397,
  4827867104, 4733531068, 4638075498, 4541479572, 4443727379, 4344794646, 4244655896, 4143292231, 4040680017, 3936794755,
  3831612720, 3725101601, 3617257362, 3508024672, 3397371702, 3285264893, 3171668512, 3056544365, 2939852671, 2821549875,
  2701590552, 2579925363, 2456512862, 2331281185, 2204168533, 2075107879, 1944025700, 1810841307, 1675466274, 1537802041,
  1397743046, 1255158196, 1109906525, 961825930, 810726827, 656386694, 498533871, 336836579, 170874353, 0]

private def c172_out : List Nat :=
[0, 102304446, 203996358, 305077538, 405549230, 505412660, 604669011, 703319473, 801365219, 898807404,
  995647164, 1091885594, 1187523795, 1282562851, 1377003828, 1470847774, 1564095694, 1656748547, 1748807328, 1840273068,
  1931146672, 2021428999, 2111121001, 2200223582, 2288737658, 2376664264, 2464004222, 2550758308, 2636927306, 2722512040,
  2807513259, 2891931692, 2975768051, 3059023028, 3141697296, 3223791541, 3305306428, 3386242575, 3466600580, 3546381052,
  3625584581, 3704211801, 3782263263, 3859739405, 3936640709, 4012967637, 4088721175, 4163901291, 4238508419, 4312542974,
  4386005349, 4458895919, 4531215037, 4602963036, 4674140228, 4744746870, 4814783233, 4884249566, 4953146097, 5021473032,
  5089230556, 5156418796, 5223037894, 5289087968, 5354569115, 5419481408, 5483824861, 5547599502, 5610805336, 5673442345,
  5735510485, 5797009690, 5857939870, 5918300908, 5978092624, 6037314853, 6095967404, 6154050061, 6211562581, 6268504695,
  6324876618, 6380678961, 6435911276, 6490573175, 6544664154, 6598183679, 6651131277, 6703506355, 6755308289, 6806536977,
  6857191730, 6907271826, 6956776511, 7005704998, 7054056467, 7101830063, 7149024996, 7195640340, 7241675134, 7287128378,
  7331999141, 7376286347, 7419988881, 7463105697, 7505635599, 7547577683, 7588930777, 7629693553, 7669864638, 7709442612,
  7748426010, 7786813437, 7824603329, 7861794071, 7898383994, 7934371377, 7969754575, 8004531753, 8038701019, 8072260421,
  8105208145, 8137542216, 8169260293, 8200360282, 8230839948, 8260696853, 8289928724, 8318532950, 8346507143, 8373848494,
  8400554334, 8426621843, 8452048095, 8476830090, 8500964702, 8524448675, 8547278664, 8569451204, 8590962708, 8611809471,
  8631987622, 8651493289, 8670322300, 8688470322, 8705932852, 8722705204, 8738782498, 8754159650, 8768831352, 8782792061,
  8796035981, 8808557106, 8820349047, 8831405092, 8841718177, 8851280851, 8860085236, 8868122983, 8875385217, 8881862499,
  8887544679, 8892420844, 8896479198, 8899706904, 8902089898, 8903612606, 8904257596, 8904005049, 8902831124, 8901272835,
  8899328476, 8896996316, 8894274615, 8891223212, 8887869353, 8884118617, 8879969201, 8875415016, 8870458487, 8865097755,
  8859330940, 8853156141, 8846567051, 8839566121, 8832151390, 8824320877, 8816072580, 8807399953, 8798296367, 8788768864,
  8778824571, 8768442877, 8757616923, 8746363256, 8734674985, 8722554649, 8710023937, 8697047074, 8683616916, 8669735955,
  8655411618, 8640631700, 8625393771, 8609695363, 8593533998, 8576907156, 8559817392, 8542262156, 8524233695, 8505729353,
  8486751718, 8467298101, 8447376423, 8426973302, 8406069750, 8384673706, 8362782287, 8340486186, 8317611099, 8294237309,
  8270361801, 8245981520, 8221093367, 8195694201, 8169780837, 8143350046, 8116392649, 8088911231, 8060902420, 8032362795,
  8003288886, 7973677169, 7943517878, 7912813583, 7881560598, 7849755194, 7817393558, 7784465365, 7750973170, 7716913004,
  7682280807, 7647072467, 7611283805, 7574910572, 7537948448, 7500386114, 7462226038, 7423463677, 7384094407, 7344113523,
  7303516238, 7262385453, 7220789541, 7178547158, 7135667910, 7092131512, 7047932458, 7003080530, 6957554632, 6911348965,
  6864552639, 6817064455, 6768878225, 6719987666, 6670386333, 6620067663, 6569024971, 6517268546, 6464774218, 6411534856,
  6357543136, 6302809604, 6247308571, 6191032237, 6133991301, 6076158815, 6017583961, 5958219870, 5898038275, 5837030159,
  5775186234, 5712496990, 5648973525, 5584584915, 5519320865, 5453170820, 5386123886, 5318191359, 5249339209, 5179555564,
  5108828218, 5037178896, 4964578429, 4890961416, 4816368385, 4740772843, 4664137653, 4586488652, 4507765656, 4428004064,
  4347129454, 4265163000, 4182075881, 4097847244, 4012461146, 3925893280, 3838118133, 3749116769, 3658865513, 3567339823,
  3474515927, 3380361465, 3284872348, 3187993189, 3089692097, 2989935448, 2888687436, 2785909789, 2681562641, 2575602345,
  2467983373, 2358656274, 2247579475, 2134680972, 2019898809, 1903165778, 1784408153, 1663545008, 1540487642, 1415137168,
  1287387636, 1157107473, 1024155117, 888367699, 749554609, 607491895, 461905747, 312460805, 158729441, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 339 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 209 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 60457785 60926450 1000000 tailC_130_1024 209 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 119317941956 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    119317941956 * 468665 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 339, (runPrimalTours 339 130 1024 40 (gsInitList180 339)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 339) (b := 130) (epsP := 1024) (s_sub_b := 209) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 60457785) (bp := 60926450) (p := 468665) (q := 1000000)
    (D := 1000000000) (A := 119317941956) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 339 172 44000 14 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 167) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 339 W14_D_FIN W14_EPS_172 (runCone 339 w14OuterCone c172_out) = 102304445 := by
  change gsClosingVal 339 172 44000 c172_out = 102304445
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 102304445 D24 (21092343 * 21092343) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 339 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 339 339 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 339 339 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 339, (gsSchedUQ24_180 339 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 339 w14OuterStages = (runPrimalTours 339 172 W14_EPS_172 14 (runPrimalTours 339 130 W14_EPS_PRE 40 (gsInitList180 339))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 339 w14OuterStages = (runPrimalTours 339 172 44000 14 (runPrimalTours 339 130 1024 40 (gsInitList180 339))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 339 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 339) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 339) (le_refl 339)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 339) (le_refl 339)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 102304445 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 339 W14_D_FIN W14_EPS_172
            (runCone 339 w14OuterCone (gsSchedUQ24_180 339 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 339 W14_D_FIN W14_EPS_172 (runCone 339 w14OuterCone c172_out) := hmono_n
      _ = 102304445 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((102304445 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((21092343 * 21092343 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
