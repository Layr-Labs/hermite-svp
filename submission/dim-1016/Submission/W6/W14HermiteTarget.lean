import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1016` Hermite Multiplier (`gamma = 83483998 / 10000 = 8348.399800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x24 -> 171x3` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `302990654` (`gamma_exact = 8348.399735 <= 8348.399800`).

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
def W14_GAMMA_NUM : Nat := 83483998
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 24 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨685, 172, W14_EPS_172⟩
  , ⟨514, 172, W14_EPS_172⟩
  , ⟨343, 172, W14_EPS_172⟩
  , ⟨172, 172, W14_EPS_172⟩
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
[0, 2563776320, 5122500864, 7676173632, 10224794624, 12768363840, 15306881280, 17840346944, 20368760832, 22892122944,
  25410433280, 27923691840, 30431898624, 32935053632, 35433156864, 37926208320, 40414208000, 42897155904, 45375052032, 47847896384,
  50315688960, 52778429760, 55236118784, 57688756032, 60136341504, 62578875200, 65016357120, 67448787264, 69876165632, 72298492224,
  74715767040, 77127990080, 79535161344, 81937280832, 84334348544, 86726364480, 89113328640, 91495241024, 93872101632, 96243910464,
  98610667520, 100972372800, 103329026304, 105680628032, 108027177984, 110368676160, 112705122560, 115036517184, 117362860032, 119684151104,
  122000390400, 124311577920, 126617713664, 128918797632, 131214829824, 133505810240, 135791738880, 138072615744, 140348440832, 142619214144,
  144884935680, 147145605440, 149401223424, 151651789632, 153897304064, 156137766720, 158373177600, 160603536704, 162828844032, 165049099584,
  167264303360, 169474455360, 171679555584, 173879604032, 176074600704, 178264545600, 180449438720, 182629280064, 184804069632, 186973807424,
  189138493440, 191298127680, 193452710144, 195602240832, 197746719744, 199886146880, 202020522240, 204149845824, 206274117632, 208393337664,
  210507505920, 212616622400, 214720687104, 216819700032, 218913661184, 221002570560, 223086428160, 225165233984, 227238988032, 229307690304,
  231371340800, 233429939520, 235483486464, 237531981632, 239575425024, 241613816640, 243647156480, 245675444544, 247698680832, 249716865344,
  251729998080, 253738079040, 255741108224, 257739085632, 259732011264, 261719885120, 263702707200, 265680477504, 267653196032, 269620862784,
  271583477760, 273541040960, 275493552384, 277441012032, 279383419904, 281320776000, 283253080320, 285180332864, 287102533632, 289019682624,
  290931779840, 292838825280, 294740818944, 296637760832, 298529650944, 300416489280, 302298275840, 304175010624, 306046693632, 307913324864,
  309774904320, 311631432000, 313482907904, 315329332032, 317170704384, 319007024960, 320838293760, 322664510784, 324485676032, 326301789504,
  328112851200, 329918861120, 331719819264, 333515725632, 335306580224, 337092383040, 338873134080, 340648833344, 342419480832, 344185076544,
  345945620480, 347701112640, 349451553024, 351196941632, 352937278464, 354672563520, 356402796800, 358127978304, 359848108032, 361563185984,
  363273212160, 364978186560, 366678109184, 368372980032, 370062799104, 371747566400, 373427281920, 375101945664, 376771557632, 378436117824,
  380095626240, 381750082880, 383399487744, 385043840832, 386683142144, 388317391680, 389946589440, 391570735424, 393189829632, 394803872064,
  396412862720, 398016801600, 399615688704, 401209524032, 402798307584, 404382039360, 405960719360, 407534347584, 409102924032, 410666448704,
  412224921600, 413778342720, 415326712064, 416870029632, 418408295424, 419941509440, 421469671680, 422992782144, 424510840832, 426023847744,
  427531802880, 429034706240, 430532557824, 432025357632, 433513105664, 434995801920, 436473446400, 437946039104, 439413580032, 440876069184,
  442333506560, 443785892160, 445233225984, 446675508032, 448112738304, 449544916800, 450972043520, 452394118464, 453811141632, 455223113024,
  456630032640, 458031900480, 459428716544, 460820480832, 462207193344, 463588854080, 464965463040, 466337020224, 467703525632, 469064979264,
  470421381120, 471772731200, 473119029504, 474460276032, 475796470784, 477127613760, 478453704960, 479774744384, 481090732032, 482401667904,
  483707552000, 485008384320, 486304164864, 487594893632, 488880570624, 490161195840, 491436769280, 492707290944, 493972760832, 495233178944,
  496488545280, 497738859840, 498984122624, 500224333632, 501459492864, 502689600320, 503914656000, 505134659904, 506349612032, 507559512384,
  508764360960, 509964157760, 511158902784, 512348596032, 513533237504, 514712827200, 515887365120, 517056851264, 518221285632, 519380668224,
  520534999040, 521684278080, 522828505344, 523967680832, 525101804544, 526230876480, 527354896640, 528473865024, 529587781632, 530696646464,
  531800459520, 532899220800, 533992930304, 535081588032, 536165193984, 537243748160, 538317250560, 539385701184, 540449100032, 541507447104,
  542560742400, 543608985920, 544652177664, 545690317632, 546723405824, 547751442240, 548774426880, 549792359744, 550805240832, 551813070144,
  552815847680, 553813573440, 554806247424, 555793869632, 556776440064, 557753958720, 558726425600, 559693840704, 560656204032, 561613515584,
  562565775360, 563512983360, 564455139584, 565392244032, 566324296704, 567251297600, 568173246720, 569090144064, 570001989632, 570908783424,
  571810525440, 572707215680, 573598854144, 574485440832, 575366975744, 576243458880, 577114890240, 577981269824, 578842597632, 579698873664,
  580550097920, 581396270400, 582237391104, 583073460032, 583904477184, 584730442560, 585551356160, 586367217984, 587178028032, 587983786304,
  588784492800, 589580147520, 590370750464, 591156301632, 591936801024, 592712248640, 593482644480, 594247988544, 595008280832, 595763521344,
  596513710080, 597258847040, 597998932224, 598733965632, 599463947264, 600188877120, 600908755200, 601623581504, 602333356032, 603038078784,
  603737749760, 604432368960, 605121936384, 605806452032, 606485915904, 607160328000, 607829688320, 608493996864, 609153253632, 609807458624,
  610456611840, 611100713280, 611739762944, 612373760832, 613002706944, 613626601280, 614245443840, 614859234624, 615467973632, 616071660864,
  616670296320, 617263880000, 617852411904, 618435892032, 619014320384, 619587696960, 620156021760, 620719294784, 621277516032, 621830685504,
  622378803200, 622921869120, 623459883264, 623992845632, 624520756224, 625043615040, 625561422080, 626074177344, 626581880832, 627084532544,
  627582132480, 628074680640, 628562177024, 629044621632, 629522014464, 629994355520, 630461644800, 630923882304, 631381068032, 631833201984,
  632280284160, 632722314560, 633159293184, 633591220032, 634018095104, 634439918400, 634856689920, 635268409664, 635675077632, 636076693824,
  636473258240, 636864770880, 637251231744, 637632640832, 638008998144, 638380303680, 638746557440, 639107759424, 639463909632, 639815008064,
  640161054720, 640502049600, 640837992704, 641168884032, 641494723584, 641815511360, 642131247360, 642441931584, 642747564032, 643048144704,
  643343673600, 643634150720, 643919576064, 644199949632, 644475271424, 644745541440, 645010759680, 645270926144, 645526040832, 645776103744,
  646021114880, 646261074240, 646495981824, 646725837632, 646950641664, 647170393920, 647385094400, 647594743104, 647799340032, 647998885184,
  648193378560, 648382820160, 648567209984, 648746548032, 648920834304, 649090068800, 649254251520, 649413382464, 649567461632, 649716489024,
  649860464640, 649999388480, 650133260544, 650262080832, 650385849344, 650504566080, 650618231040, 650726844224, 650830405632, 650928915264,
  651022373120, 651110779200, 651194133504, 651272436032, 651345686784, 651413885760, 651477032960, 651535128384, 651588172032, 651636163904,
  651679104000, 651716992320, 651749828864, 651777613632, 651800346624, 651818027840, 651830657280, 651838234944, 651840760832, 651838234944,
  651830657280, 651818027840, 651800346624, 651777613632, 651749828864, 651716992320, 651679104000, 651636163904, 651588172032, 651535128384,
  651477032960, 651413885760, 651345686784, 651272436032, 651194133504, 651110779200, 651022373120, 650928915264, 650830405632, 650726844224,
  650618231040, 650504566080, 650385849344, 650262080832, 650133260544, 649999388480, 649860464640, 649716489024, 649567461632, 649413382464,
  649254251520, 649090068800, 648920834304, 648746548032, 648567209984, 648382820160, 648193378560, 647998885184, 647799340032, 647594743104,
  647385094400, 647170393920, 646950641664, 646725837632, 646495981824, 646261074240, 646021114880, 645776103744, 645526040832, 645270926144,
  645010759680, 644745541440, 644475271424, 644199949632, 643919576064, 643634150720, 643343673600, 643048144704, 642747564032, 642441931584,
  642131247360, 641815511360, 641494723584, 641168884032, 640837992704, 640502049600, 640161054720, 639815008064, 639463909632, 639107759424,
  638746557440, 638380303680, 638008998144, 637632640832, 637251231744, 636864770880, 636473258240, 636076693824, 635675077632, 635268409664,
  634856689920, 634439918400, 634018095104, 633591220032, 633159293184, 632722314560, 632280284160, 631833201984, 631381068032, 630923882304,
  630461644800, 629994355520, 629522014464, 629044621632, 628562177024, 628074680640, 627582132480, 627084532544, 626581880832, 626074177344,
  625561422080, 625043615040, 624520756224, 623992845632, 623459883264, 622921869120, 622378803200, 621830685504, 621277516032, 620719294784,
  620156021760, 619587696960, 619014320384, 618435892032, 617852411904, 617263880000, 616670296320, 616071660864, 615467973632, 614859234624,
  614245443840, 613626601280, 613002706944, 612373760832, 611739762944, 611100713280, 610456611840, 609807458624, 609153253632, 608493996864,
  607829688320, 607160328000, 606485915904, 605806452032, 605121936384, 604432368960, 603737749760, 603038078784, 602333356032, 601623581504,
  600908755200, 600188877120, 599463947264, 598733965632, 597998932224, 597258847040, 596513710080, 595763521344, 595008280832, 594247988544,
  593482644480, 592712248640, 591936801024, 591156301632, 590370750464, 589580147520, 588784492800, 587983786304, 587178028032, 586367217984,
  585551356160, 584730442560, 583904477184, 583073460032, 582237391104, 581396270400, 580550097920, 579698873664, 578842597632, 577981269824,
  577114890240, 576243458880, 575366975744, 574485440832, 573598854144, 572707215680, 571810525440, 570908783424, 570001989632, 569090144064,
  568173246720, 567251297600, 566324296704, 565392244032, 564455139584, 563512983360, 562565775360, 561613515584, 560656204032, 559693840704,
  558726425600, 557753958720, 556776440064, 555793869632, 554806247424, 553813573440, 552815847680, 551813070144, 550805240832, 549792359744,
  548774426880, 547751442240, 546723405824, 545690317632, 544652177664, 543608985920, 542560742400, 541507447104, 540449100032, 539385701184,
  538317250560, 537243748160, 536165193984, 535081588032, 533992930304, 532899220800, 531800459520, 530696646464, 529587781632, 528473865024,
  527354896640, 526230876480, 525101804544, 523967680832, 522828505344, 521684278080, 520534999040, 519380668224, 518221285632, 517056851264,
  515887365120, 514712827200, 513533237504, 512348596032, 511158902784, 509964157760, 508764360960, 507559512384, 506349612032, 505134659904,
  503914656000, 502689600320, 501459492864, 500224333632, 498984122624, 497738859840, 496488545280, 495233178944, 493972760832, 492707290944,
  491436769280, 490161195840, 488880570624, 487594893632, 486304164864, 485008384320, 483707552000, 482401667904, 481090732032, 479774744384,
  478453704960, 477127613760, 475796470784, 474460276032, 473119029504, 471772731200, 470421381120, 469064979264, 467703525632, 466337020224,
  464965463040, 463588854080, 462207193344, 460820480832, 459428716544, 458031900480, 456630032640, 455223113024, 453811141632, 452394118464,
  450972043520, 449544916800, 448112738304, 446675508032, 445233225984, 443785892160, 442333506560, 440876069184, 439413580032, 437946039104,
  436473446400, 434995801920, 433513105664, 432025357632, 430532557824, 429034706240, 427531802880, 426023847744, 424510840832, 422992782144,
  421469671680, 419941509440, 418408295424, 416870029632, 415326712064, 413778342720, 412224921600, 410666448704, 409102924032, 407534347584,
  405960719360, 404382039360, 402798307584, 401209524032, 399615688704, 398016801600, 396412862720, 394803872064, 393189829632, 391570735424,
  389946589440, 388317391680, 386683142144, 385043840832, 383399487744, 381750082880, 380095626240, 378436117824, 376771557632, 375101945664,
  373427281920, 371747566400, 370062799104, 368372980032, 366678109184, 364978186560, 363273212160, 361563185984, 359848108032, 358127978304,
  356402796800, 354672563520, 352937278464, 351196941632, 349451553024, 347701112640, 345945620480, 344185076544, 342419480832, 340648833344,
  338873134080, 337092383040, 335306580224, 333515725632, 331719819264, 329918861120, 328112851200, 326301789504, 324485676032, 322664510784,
  320838293760, 319007024960, 317170704384, 315329332032, 313482907904, 311631432000, 309774904320, 307913324864, 306046693632, 304175010624,
  302298275840, 300416489280, 298529650944, 296637760832, 294740818944, 292838825280, 290931779840, 289019682624, 287102533632, 285180332864,
  283253080320, 281320776000, 279383419904, 277441012032, 275493552384, 273541040960, 271583477760, 269620862784, 267653196032, 265680477504,
  263702707200, 261719885120, 259732011264, 257739085632, 255741108224, 253738079040, 251729998080, 249716865344, 247698680832, 245675444544,
  243647156480, 241613816640, 239575425024, 237531981632, 235483486464, 233429939520, 231371340800, 229307690304, 227238988032, 225165233984,
  223086428160, 221002570560, 218913661184, 216819700032, 214720687104, 212616622400, 210507505920, 208393337664, 206274117632, 204149845824,
  202020522240, 199886146880, 197746719744, 195602240832, 193452710144, 191298127680, 189138493440, 186973807424, 184804069632, 182629280064,
  180449438720, 178264545600, 176074600704, 173879604032, 171679555584, 169474455360, 167264303360, 165049099584, 162828844032, 160603536704,
  158373177600, 156137766720, 153897304064, 151651789632, 149401223424, 147145605440, 144884935680, 142619214144, 140348440832, 138072615744,
  135791738880, 133505810240, 131214829824, 128918797632, 126617713664, 124311577920, 122000390400, 119684151104, 117362860032, 115036517184,
  112705122560, 110368676160, 108027177984, 105680628032, 103329026304, 100972372800, 98610667520, 96243910464, 93872101632, 91495241024,
  89113328640, 86726364480, 84334348544, 81937280832, 79535161344, 77127990080, 74715767040, 72298492224, 69876165632, 67448787264,
  65016357120, 62578875200, 60136341504, 57688756032, 55236118784, 52778429760, 50315688960, 47847896384, 45375052032, 42897155904,
  40414208000, 37926208320, 35433156864, 32935053632, 30431898624, 27923691840, 25410433280, 22892122944, 20368760832, 17840346944,
  15306881280, 12768363840, 10224794624, 7676173632, 5122500864, 2563776320, 0]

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

private def tailC_170_44000 : List Nat :=
[50416069, 50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283,
  49640045, 49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360,
  48647499, 48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974,
  47602348, 47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144,
  46451052, 46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797,
  45243136, 45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117,
  43947570, 43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142,
  42536933, 42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010,
  41003976, 40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069,
  39595536, 39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796,
  37601635, 37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036,
  35439910, 35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574,
  32863765, 32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911,
  29825491, 29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229,
  26087431, 25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163,
  21161145, 20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857,
  13764184, 12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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

private def sStar130 : List Nat :=
[0, 365710401, 730701297, 1094972688, 1458524574, 1821356955, 2183469830, 2544863200, 2905537065, 3265491425,
  3624726280, 3983241630, 4341037475, 4698113815, 5054470649, 5410107978, 5765025802, 6119224121, 6472702935, 6825462244,
  7177502048, 7528822347, 7879423141, 8229304430, 8578466214, 8926908493, 9274631267, 9621634536, 9967918300, 10313482559,
  10658327313, 11002452562, 11345858306, 11688544545, 12030511279, 12371758508, 12712286232, 13052094451, 13391183165, 13729552374,
  14067202078, 14404132277, 14740342971, 15075834160, 15410605844, 15744658023, 16077990697, 16410603867, 16742497532, 17073671692,
  17404126347, 17733861497, 18062877142, 18391173282, 18718749917, 19045607047, 19371744672, 19697162792, 20021861408, 20345840519,
  20669100125, 20991640226, 21313460822, 21634561913, 21954943499, 22274605580, 22593548156, 22911771227, 23229274793, 23546058854,
  23862123410, 24177468461, 24492094007, 24806000048, 25119186584, 25431653615, 25743401140, 26054429160, 26364737675, 26674326685,
  26983196190, 27291346190, 27598776684, 27905487673, 28211479157, 28516751136, 28821303609, 29125136577, 29428250040, 29730643997,
  30032318449, 30333273396, 30633508837, 30933024773, 31231821204, 31529898129, 31827255549, 32123893463, 32419811872, 32715010775,
  33009490173, 33303250065, 33596290452, 33888611333, 34180212709, 34471094579, 34761256944, 35050699803, 35339423157, 35627427005,
  35914711348, 36201276185, 36487121517, 36772247343, 37056653664, 37340340480, 37623307790, 37905555595, 38187083894, 38467892688,
  38747981977, 39027351760, 39306002038, 39583932811, 39861144079, 40137635841, 40413408098, 40688460850, 40962794097, 41236407839,
  41509302076, 41781476808, 42052932035, 42323667757, 42593683974, 42862980687, 43131557895, 43399415598, 43666553796, 43932972490,
  44198671679, 44463651364, 44727911544, 44991452220, 45254273391, 45516375058, 45777757221, 46038419879, 46298363033, 46557586683,
  46816090829, 47073875470, 47330940607, 47587286240, 47842912369, 48097818994, 48352006115, 48605473732, 48858221845, 49110250454,
  49361559559, 49612149160, 49862019256, 50111169848, 50359600936, 50607312520, 50854304600, 51100577176, 51346130248, 51590963815,
  51835077878, 52078472437, 52321147491, 52563103041, 52804339086, 53044855627, 53284652663, 53523730195, 53762088222, 53999726744,
  54236645761, 54472845273, 54708325280, 54943085782, 55177126779, 55410448271, 55643050257, 55874932738, 56106095713, 56336539183,
  56566263147, 56795267605, 57023552557, 57251118003, 57477963943, 57704090377, 57929497304, 58154184725, 58378152639, 58601401047,
  58823929948, 59045739342, 59266829229, 59487199609, 59706850482, 59925781848, 60143993707, 60361486059, 60578258903, 60794312240,
  61009646069, 61224260391, 61438155206, 61651330513, 61863786312, 62075522604, 62286539388, 62496836665, 62706414434, 62915272696,
  63123411451, 63330830698, 63537530438, 63743510671, 63948771396, 64153312614, 64357134325, 64560236529, 64762619227, 64964282418,
  65165226102, 65365450280, 65564954952, 65763740118, 65961805778, 66159151932, 66355778581, 66551685725, 66746873364, 66941341498,
  67135090128, 67328119253, 67520428874, 67712018992, 67902889606, 68093040717, 68282472325, 68471184430, 68659177033, 68846450133,
  69033003732, 69218837829, 69403952424, 69588347518, 69772023111, 69954979204, 70137215796, 70318732888, 70499530480, 70679608572,
  70858967164, 71037606257, 71215525850, 71392725944, 71569206538, 71744967633, 71920009229, 72094331326, 72267933924, 72440817023,
  72612980623, 72784424724, 72955149325, 73125154427, 73294440030, 73463006133, 73630852736, 73797979839, 73964387442, 74130075545,
  74295044147, 74459293248, 74622822847, 74785632945, 74947723541, 75109094634, 75269746225, 75429678312, 75588890896, 75747383976,
  75905157551, 76062211621, 76218546186, 76374161245, 76529056797, 76683232842, 76836689379, 76989426408, 77141443928, 77292741939,
  77443320440, 77593179431, 77742318911, 77890738879, 78038439335, 78185420279, 78331681710, 78477223627, 78622046030, 78766148918,
  78909532291, 79052196149, 79194140491, 79335365316, 79475870625, 79615656416, 79754722690, 79893069446, 80030696684, 80167604404,
  80303792606, 80439261289, 80574010453, 80708040098, 80841350225, 80973940833, 81105811922, 81236963492, 81367395544, 81497108078,
  81626101094, 81754374592, 81881928573, 82008763037, 82134877984, 82260273415, 82384949331, 82508905732, 82632142619, 82754659993,
  82876457855, 82997536205, 83117895044, 83237534374, 83356454195, 83474654508, 83592135315, 83708896617, 83824938415, 83940260710,
  84054863504, 84168746798, 84281910593, 84394354891, 84506079693, 84617085001, 84727370816, 84836937140, 84945783974, 85053911320,
  85161319180, 85268007555, 85373976446, 85479225855, 85583755784, 85687566234, 85790657206, 85893028702, 85994680723, 86095613270,
  86195826344, 86295319947, 86394094079, 86492148741, 86589483933, 86686099657, 86781995912, 86877172699, 86971630018, 87065367868,
  87158386250, 87250685163, 87342264606, 87433124579, 87523265080, 87612686109, 87701387664, 87789369744, 87876632347, 87963175472,
  88048999117, 88134103279, 88218487957, 88302153148, 88385098849, 88467325058, 88548831773, 88629618991, 88709686708, 88789034922,
  88867663630, 88945572829, 89022762516, 89099232687, 89174983339, 89250014469, 89324326074, 89397918150, 89470790695, 89542943704,
  89614377175, 89685091104, 89755085488, 89824360325, 89892915611, 89960751343, 90027867518, 90094264133, 90159941186, 90224898674,
  90289136595, 90352654946, 90415453725, 90477532931, 90538892561, 90599532614, 90659453089, 90718653984, 90777135298, 90834897031,
  90891939182, 90948261750, 91003864736, 91058748140, 91112911962, 91166356202, 91219080862, 91271085943, 91322371446, 91372937373,
  91422783726, 91471910507, 91520317719, 91568005364, 91614973446, 91661221968, 91706750934, 91751560348, 91795650214, 91839020536,
  91881671319, 91923602568, 91964814289, 92005306487, 92045079168, 92084132338, 92122466003, 92160080170, 92196974845, 92233150036,
  92268605749, 92303341992, 92337358772, 92370656096, 92403233973, 92435092410, 92466231415, 92496650996, 92526351162, 92555331920,
  92583593278, 92611135245, 92637957828, 92664061036, 92689444876, 92714109356, 92738054484, 92761280267, 92783786712, 92805573826,
  92826641616, 92846990088, 92866619247, 92885529099, 92903719649, 92921190902, 92937942861, 92953975529, 92969288909, 92983883002,
  92997757809, 93010913330, 93023349564, 93035066509, 93046064162, 93056342519, 93065901573, 93074741318, 93082861745, 93090262843,
  93096944601, 93102907004, 93108150038, 93112673687, 93116477933, 93119562757, 93121928140, 93123574061, 93124500500, 93124707435,
  93124194844, 93122962705, 93121010996, 93118339694, 93114948777, 93110838222, 93106008007, 93100458111, 93094188512, 93087199188,
  93079490119, 93071061285, 93061912667, 93052044246, 93041456004, 93030147925, 93018119992, 93005372191, 92991904507, 92977716927,
  92962809440, 92947182034, 92930834701, 92913767432, 92895980220, 92877473059, 92858245945, 92838298874, 92817631845, 92796244858,
  92774137914, 92751311015, 92727764166, 92703497372, 92678510640, 92652803979, 92626377399, 92599230912, 92571364531, 92542778270,
  92513472146, 92483446176, 92452700380, 92421234778, 92389049391, 92356144243, 92322519359, 92288174764, 92253110486, 92217326553,
  92180822994, 92143599840, 92105657122, 92066994873, 92027613127, 91987511918, 91946691281, 91905151252, 91862891869, 91819913168,
  91776215188, 91731797968, 91686661546, 91640805962, 91594231255, 91546937466, 91498924634, 91450192799, 91400742001, 91350572280,
  91299683675, 91248076224, 91195749967, 91142704941, 91088941183, 91034458729, 90979257615, 90923337874, 90866699540, 90809342644,
  90751267216, 90692473285, 90632960877, 90572730016, 90511780725, 90450113024, 90387726931, 90324622461, 90260799626, 90196258435,
  90130998894, 90065021006, 89998324770, 89930910181, 89862777230, 89793925903, 89724356183, 89654068047, 89583061467, 89511336411,
  89438892839, 89365730707, 89291849963, 89217250550, 89141932403, 89065895450, 88989139611, 88911664797, 88833470912, 88754557849,
  88674925493, 88594573717, 88513502383, 88431711343, 88349200436, 88265969487, 88182018307, 88097346692, 88011954422, 87925841259,
  87839006982, 87751451389, 87663174296, 87574175534, 87484454951, 87394012410, 87302847796, 87210961003, 87118351940, 87025020531,
  86930966713, 86836190439, 86740691673, 86644470392, 86547526587, 86449860260, 86351471425, 86252360106, 86152526340, 86051970173,
  85950691662, 85848690874, 85745967884, 85642522777, 85538355647, 85433466596, 85327855734, 85221523179, 85114469055, 85006693494,
  84898196634, 84788978620, 84679039602, 84568379737, 84456999185, 84344898112, 84232076688, 84118535087, 84004273487, 83889292070,
  83773591026, 83657170556, 83540030864, 83422172154, 83303594633, 83184298505, 83064283978, 82943551257, 82822100547, 82699932058,
  82577045998, 82453442573, 82329121987, 82204084440, 82078330130, 81951859251, 81824671995, 81696768549, 81568149097, 81438813816,
  81308762880, 81177996456, 81046514707, 80914317790, 80781405854, 80647779045, 80513437502, 80378381356, 80242610730, 80106125737,
  79968926482, 79831013059, 79692385554, 79553044041, 79412988583, 79272219231, 79130736025, 78988538993, 78845628149, 78702003494,
  78557665016, 78412612689, 78266846471, 78120366303, 77973172112, 77825263806, 77676641276, 77527304395, 77377253017, 77226486976,
  77075006087, 76922810142, 76769898912, 76616272145, 76461929566, 76306870875, 76151095746, 75994603828, 75837394740, 75679468074,
  75520823393, 75361460228, 75201378080, 75040576414, 74879054661, 74716812215, 74553848431, 74390162625, 74225754069, 74060621993,
  73894765579, 73728183962, 73560876226, 73392841399, 73224078452, 73054586297, 72884363780, 72713409678, 72541722695, 72369301457,
  72196144505, 72022250287, 71847617153, 71672243341, 71496126970, 71319266022, 71141658329, 70963301546, 70784193118, 70604335168,
  70423729865, 70242379256, 70060285227, 69877449711, 69693874604, 69509562485, 69324514573, 69138732694, 68952218637, 68764974154,
  68577000960, 68388300732, 68198875110, 68008725697, 67817854013, 67626261586, 67433949906, 67240920425, 67047174558, 66852713682,
  66657539088, 66461652076, 66265053910, 66067745813, 65869728971, 65671004481, 65471573451, 65271436950, 65070596008, 64869051615,
  64666804722, 64463856240, 64260207038, 64055857894, 63850809597, 63645062895, 63438618497, 63231477068, 63023639231, 62815106244,
  62605879880, 62395960503, 62185348550, 61974044296, 61762047974, 61549359889, 61335980182, 61121908948, 60907146967, 60691694235,
  60475550700, 60258716263, 60041190774, 59822974036, 59604065802, 59384465904, 59164173992, 58943189663, 58721512460, 58499142011,
  58276077751, 58052319057, 57827865394, 57602716025, 57376870596, 57150328395, 56923088499, 56695149923, 56466511617, 56237172467,
  56007131452, 55776387323, 55544938759, 55312784370, 55079922693, 54846352362, 54612071761, 54377079194, 54141372886, 53904951241,
  53667812452, 53429954224, 53191374589, 52952071393, 52712042212, 52471284840, 52229796624, 51987575205, 51744617670, 51500921291,
  51256483139, 51011300148, 50765369154, 50518686829, 50271249676, 50023054079, 49774096268, 49524372313, 49273878132, 49022609427,
  48770561900, 48517730863, 48264111417, 48009698443, 47754486587, 47498470242, 47241643539, 46984000318, 46725534117, 46466238145,
  46206105344, 45945128158, 45683298612, 45420608279, 45157048230, 44892608984, 44627280453, 44361051869, 44093911734, 43825847630,
  43556846150, 43286892745, 43015971517, 42744064980, 42471153693, 42197215812, 41922226426, 41646155839, 41369609603, 41092595641,
  40815100574, 40537105418, 40258618114, 39979635781, 39700249115, 39420283815, 39139820168, 38858855161, 38577385742, 38295408816,
  38012921244, 37729919845, 37446401392, 37162356710, 36877788387, 36592693055, 36307067296, 36020907643, 35734210577, 35446966335,
  35159177490, 34870840361, 34581951222, 34292506265, 34002495167, 33711920489, 33420778266, 33129064442, 32836774909, 32543905492,
  32250451947, 31956409959, 31661768213, 31366529182, 31070688328, 30774241032, 30477182595, 30179508234, 29881300856, 29582628839,
  29283310845, 28983356486, 28682745483, 28381472336, 28079546832, 27776947883, 27473669695, 27169801385, 26865241761, 26559984642,
  26254023752, 25947352654, 25639964791, 25331853487, 25023029039, 24713467284, 24403161101, 24092103174, 23780304058, 23467738073,
  23154397428, 22840292832, 22525397347, 22209760166, 21893334430, 21576091883, 21258023520, 20939120063, 20619372016, 20298790489,
  19977344571, 19655023981, 19331818177, 19007716280, 18682729600, 18356824124, 18029987996, 17702209027, 17373508958, 17043858640,
  16713192690, 16381551657, 16048909067, 15715227806, 15380533733, 15044766688, 14707962095, 14370045559, 14031038281, 13690911469,
  13349644300, 13007220865, 12663616890, 12318806897, 11972771990, 11625488534, 11276932029, 10927078751, 10575896389, 10223380907,
  9869476974, 9514152761, 9157374710, 8799107087, 8439311697, 8077948760, 7714974722, 7350344156, 6984007725, 6615923981,
  6246021062, 5874237168, 5500505271, 5124751850, 4746896215, 4366849940, 3984514464, 3599784227, 3212528134, 2822605221,
  2429853384, 2034083038, 1635071663, 1232547597, 826179063, 415545594, 0]

private def eVec130 : List Nat :=
[0, 3783214, 7563240, 11340044, 15113591, 18883847, 22650780, 26414354, 30174536, 33931293,
  37684590, 41434395, 45180673, 48923391, 52662516, 56398014, 60129852, 63857997, 67582416, 71303075,
  75019942, 78732984, 82442167, 86147459, 89848827, 93546238, 97239660, 100929061, 104614407, 108295666,
  111972806, 115645795, 119314599, 122979188, 126639529, 130295590, 133947339, 137594744, 141237774, 144876396,
  148510578, 152140290, 155765500, 159386175, 163002286, 166613800, 170220686, 173822913, 177420449, 181013265,
  184601328, 188184608, 191763074, 195336696, 198905441, 202469281, 206028184, 209582120, 213131059, 216674970,
  220213822, 223747587, 227276232, 230799730, 234318049, 237831160, 241339033, 244841638, 248338945, 251830926,
  255317550, 258798788, 262274611, 265744989, 269209893, 272669295, 276123165, 279571473, 283014192, 286451293,
  289882746, 293308523, 296728596, 300142936, 303551514, 306954303, 310351273, 313742398, 317127648, 320506996,
  323880414, 327247874, 330609348, 333964808, 337314228, 340657578, 343994833, 347325965, 350650946, 353969749,
  357282347, 360588713, 363888820, 367182641, 370470150, 373751319, 377026122, 380294534, 383556526, 386812073,
  390061149, 393303727, 396539781, 399769285, 402992214, 406208541, 409418241, 412621288, 415817656, 419007321,
  422190255, 425366435, 428535835, 431698430, 434854194, 438003103, 441145132, 444280256, 447408450, 450529690,
  453643951, 456751209, 459851439, 462944617, 466030719, 469109721, 472181599, 475246328, 478303885, 481354247,
  484397389, 487433288, 490461921, 493483264, 496497293, 499503987, 502503321, 505495272, 508479819, 511456937,
  514426604, 517388797, 520343494, 523290673, 526230311, 529162385, 532086874, 535003755, 537913006, 540814606,
  543708533, 546594764, 549473279, 552344055, 555207072, 558062307, 560909740, 563749350, 566581114, 569405014,
  572221026, 575029132, 577829309, 580621538, 583405797, 586182067, 588950327, 591710557, 594462737, 597206846,
  599942865, 602670774, 605390553, 608102182, 610805642, 613500914, 616187978, 618866814, 621537404, 624199729,
  626853769, 629499506, 632136920, 634765994, 637386708, 639999044, 642602984, 645198508, 647785600, 650364241,
  652934413, 655496098, 658049278, 660593936, 663130053, 665657612, 668176597, 670686988, 673188771, 675681926,
  678166437, 680642287, 683109460, 685567938, 688017705, 690458744, 692891039, 695314574, 697729332, 700135297,
  702532453, 704920784, 707300274, 709670908, 712032670, 714385543, 716729514, 719064566, 721390684, 723707853,
  726016058, 728315283, 730605515, 732886739, 735158938, 737422100, 739676210, 741921253, 744157214, 746384081,
  748601838, 750810472, 753009969, 755200316, 757381497, 759553501, 761716313, 763869920, 766014309, 768149467,
  770275380, 772392036, 774499421, 776597524, 778686331, 780765830, 782836008, 784896854, 786948354, 788990496,
  791023269, 793046661, 795060660, 797065253, 799060430, 801046179, 803022488, 804989346, 806946742, 808894664,
  810833102, 812762044, 814681481, 816591400, 818491792, 820382646, 822263951, 824135698, 825997875, 827850473,
  829693482, 831526891, 833350692, 835164874, 836969427, 838764343, 840549611, 842325223, 844091169, 845847440,
  847594027, 849330921, 851058113, 852775595, 854483358, 856181394, 857869694, 859548249, 861217052, 862876095,
  864525369, 866164867, 867794580, 869414502, 871024624, 872624940, 874215441, 875796120, 877366971, 878927985,
  880479157, 882020479, 883551945, 885073547, 886585280, 888087136, 889579110, 891061195, 892533385, 893995674,
  895448056, 896890525, 898323075, 899745701, 901158397, 902561158, 903953978, 905336852, 906709775, 908072741,
  909425747, 910768787, 912101856, 913424949, 914738063, 916041192, 917334333, 918617480, 919890631, 921153780,
  922406925, 923650060, 924883183, 926106290, 927319377, 928522440, 929715477, 930898484, 932071458, 933234397,
  934387296, 935530153, 936662966, 937785732, 938898448, 940001112, 941093721, 942176274, 943248768, 944311201,
  945363572, 946405877, 947438117, 948460288, 949472389, 950474420, 951466378, 952448263, 953420073, 954381807,
  955333464, 956275043, 957206545, 958127967, 959039309, 959940572, 960831754, 961712855, 962583876, 963444816,
  964295674, 965136452, 965967149, 966787766, 967598304, 968398761, 969189140, 969969442, 970739665, 971499813,
  972249885, 972989883, 973719808, 974439661, 975149444, 975849158, 976538804, 977218385, 977887902, 978547357,
  979196752, 979836088, 980465369, 981084596, 981693772, 982292900, 982881980, 983461018, 984030014, 984588972,
  985137895, 985676785, 986205647, 986724483, 987233296, 987732090, 988220868, 988699634, 989168392, 989627145,
  990075897, 990514653, 990943416, 991362190, 991770980, 992169789, 992558624, 992937487, 993306384, 993665319,
  994014297, 994353324, 994682403, 995001541, 995310742, 995610012, 995899355, 996178778, 996448286, 996707885,
  996957581, 997197378, 997427284, 997647304, 997857444, 998057711, 998248111, 998428650, 998599335, 998760173,
  998911169, 999052331, 999183665, 999305179, 999416880, 999518775, 999610870, 999693173, 999765692, 999828434,
  999881407, 999924618, 999958075, 999981785, 999995758, 1000000000, 999994520, 999979326, 999954426, 999919829,
  999875544, 999821577, 999757939, 999684638, 999601682, 999509081, 999406844, 999294979, 999173496, 999042403,
  998901711, 998751428, 998591564, 998422129, 998243132, 998054583, 997856491, 997648867, 997431720, 997205060,
  996968898, 996723244, 996468108, 996203500, 995929431, 995645911, 995352951, 995050562, 994738753, 994417537,
  994086923, 993746924, 993397549, 993038811, 992670720, 992293287, 991906524, 991510442, 991105054, 990690369,
  990266401, 989833161, 989390661, 988938912, 988477927, 988007718, 987528297, 987039676, 986541867, 986034884,
  985518738, 984993442, 984459009, 983915451, 983362782, 982801015, 982230161, 981650235, 981061250, 980463218,
  979856154, 979240070, 978614980, 977980898, 977337838, 976685813, 976024836, 975354923, 974676086, 973988341,
  973291700, 972586179, 971871792, 971148552, 970416476, 969675576, 968925868, 968167367, 967400087, 966624043,
  965839250, 965045724, 964243479, 963432530, 962612892, 961784582, 960947614, 960102004, 959247768, 958384920,
  957513477, 956633455, 955744869, 954847735, 953942070, 953027889, 952105208, 951174044, 950234412, 949286330,
  948329814, 947364879, 946391543, 945409822, 944419733, 943421292, 942414517, 941399423, 940376029, 939344351,
  938304405, 937256210, 936199782, 935135138, 934062296, 932981273, 931892087, 930794754, 929689293, 928575720,
  927454054, 926324312, 925186512, 924040672, 922886808, 921724940, 920555086, 919377262, 918191487, 916997780,
  915796158, 914586639, 913369242, 912143985, 910910886, 909669963, 908421235, 907164721, 905900438, 904628405,
  903348642, 902061165, 900765995, 899463149, 898152647, 896834506, 895508747, 894175387, 892834445, 891485941,
  890129894, 888766321, 887395243, 886016678, 884630645, 883237163, 881836252, 880427930, 879012217, 877589132,
  876158694, 874720923, 873275838, 871823459, 870363806, 868896899, 867422758, 865941403, 864452854, 862957133,
  861454259, 859944254, 858427137, 856902930, 855371655, 853833331, 852287981, 850735625, 849176284, 847609981,
  846036737, 844456574, 842869512, 841275574, 839674782, 838067157, 836452722, 834831499, 833203509, 831568776,
  829927320, 828279164, 826624332, 824962844, 823294724, 821619995, 819938677, 818250795, 816556371, 814855427,
  813147986, 811434071, 809713705, 807986910, 806253710, 804514126, 802768183, 801015903, 799257309, 797492423,
  795721270, 793943871, 792160250, 790370430, 788574435, 786772286, 784964007, 783149622, 781329152, 779502622,
  777670055, 775831473, 773986900, 772136359, 770279873, 768417464, 766549157, 764674974, 762794938, 760909072,
  759017400, 757119945, 755216729, 753307775, 751393108, 749472748, 747546721, 745615048, 743677752, 741734857,
  739786386, 737832360, 735872804, 733907740, 731937191, 729961179, 727979728, 725992860, 724000598, 722002964,
  719999982, 717991674, 715978062, 713959169, 711935018, 709905631, 707871030, 705831238, 703786278, 701736171,
  699680941, 697620609, 695555197, 693484728, 691409224, 689328707, 687243199, 685152722, 683057299, 680956950,
  678851698, 676741565, 674626573, 672506743, 670382098, 668252658, 666118445, 663979481, 661835788, 659687386,
  657534298, 655376545, 653214148, 651047128, 648875506, 646699304, 644518543, 642333244, 640143427, 637949128,
  635750381, 633547220, 631339680, 629127793, 626911594, 624691115, 622466389, 620237450, 618004329, 615767059,
  613525671, 611280198, 609030670, 606777119, 604519576, 602258071, 599992636, 597723300, 595450093, 593173044,
  590892185, 588607543, 586319149, 584027030, 581731215, 579431734, 577128614, 574821882, 572511568, 570197698,
  567880300, 565559401, 563235028, 560907207, 558575966, 556241330, 553903325, 551561978, 549217314, 546869359,
  544518137, 542163675, 539805997, 537445128, 535081092, 532713914, 530343617, 527970227, 525593766, 523214258,
  520831727, 518446196, 516057688, 513666226, 511271833, 508874531, 506474343, 504071290, 501665395, 499256680,
  496845166, 494430875, 492013828, 489594047, 487171553, 484746365, 482318506, 479887996, 477454854, 475019102,
  472580759, 470139845, 467696381, 465250385, 462801877, 460350877, 457897404, 455441476, 452983112, 450522332,
  448059154, 445593596, 443125677, 440655415, 438182827, 435707932, 433230748, 430751291, 428269581, 425785633,
  423299465, 420811094, 418320538, 415827812, 413332934, 410835920, 408336787, 405835551, 403332228, 400826834,
  398319384, 395809896, 393298385, 390784865, 388269353, 385751864, 383232413, 380711016, 378187686, 375662440,
  373135291, 370606255, 368075345, 365542577, 363007965, 360471522, 357933264, 355393203, 352851354, 350307730,
  347762346, 345215214, 342666348, 340115762, 337563468, 335009481, 332453812, 329896475, 327339138, 324781801,
  322224464, 319667127, 317109790, 314552453, 311995116, 309437779, 306880442, 304323105, 301765768, 299208431,
  296651094, 294093757, 291536420, 288979083, 286421746, 283864409, 281307072, 278749735, 276192398, 273635061,
  271077724, 268520387, 265963050, 263405713, 260848376, 258291039, 255733702, 253176365, 250619028, 248061691,
  245504354, 242947017, 240389680, 237832343, 235275006, 232717669, 230160332, 227602995, 225045658, 222488321,
  219930984, 217373647, 214816310, 212258973, 209701636, 207144299, 204586962, 202029625, 199472288, 196914951,
  194357614, 191800277, 189242940, 186685603, 184128266, 181570929, 179013592, 176456255, 173898918, 171341581,
  168784244, 166226907, 163669570, 161112233, 158554896, 155997559, 153440222, 150882885, 148325548, 145768211,
  143210874, 140653537, 138096200, 135538863, 132981526, 130424189, 127866852, 125309515, 122752178, 120194841,
  117637504, 115080167, 112522830, 109965493, 107408156, 104850819, 102293482, 99736145, 97178808, 94621471,
  92064134, 89506797, 86949460, 84392123, 81834786, 79277449, 76720112, 74162775, 71605438, 69048101,
  66490764, 63933427, 61376090, 58818753, 56261416, 53704079, 51146742, 48589405, 46032068, 43474731,
  40917394, 38360057, 35802720, 33245383, 30688046, 28130709, 25573372, 23016035, 20458698, 17901361,
  15344024, 12786687, 10229350, 7672013, 5114676, 2557338, 0]

private def u130 : List Nat :=
[0, 365710402, 730701298, 1094972689, 1458524575, 1821356956, 2183469831, 2544863201, 2905537066, 3265491426,
  3624726281, 3983241632, 4341037477, 4698113817, 5054470651, 5410107980, 5765025804, 6119224123, 6472702937, 6825462246,
  7177502050, 7528822350, 7879423144, 8229304433, 8578466217, 8926908496, 9274631270, 9621634539, 9967918303, 10313482562,
  10658327316, 11002452566, 11345858310, 11688544549, 12030511283, 12371758512, 12712286236, 13052094455, 13391183169, 13729552378,
  14067202082, 14404132281, 14740342976, 15075834165, 15410605849, 15744658028, 16077990702, 16410603872, 16742497537, 17073671697,
  17404126352, 17733861502, 18062877147, 18391173288, 18718749923, 19045607053, 19371744678, 19697162798, 20021861414, 20345840525,
  20669100131, 20991640232, 21313460828, 21634561920, 21954943506, 22274605587, 22593548163, 22911771234, 23229274800, 23546058861,
  23862123417, 24177468468, 24492094014, 24806000055, 25119186591, 25431653623, 25743401148, 26054429168, 26364737683, 26674326693,
  26983196198, 27291346198, 27598776692, 27905487681, 28211479165, 28516751144, 28821303618, 29125136586, 29428250049, 29730644006,
  30032318458, 30333273405, 30633508846, 30933024782, 31231821213, 31529898138, 31827255558, 32123893473, 32419811882, 32715010785,
  33009490183, 33303250075, 33596290462, 33888611343, 34180212719, 34471094589, 34761256954, 35050699813, 35339423167, 35627427016,
  35914711359, 36201276196, 36487121528, 36772247354, 37056653675, 37340340491, 37623307801, 37905555606, 38187083905, 38467892699,
  38747981988, 39027351772, 39306002050, 39583932823, 39861144091, 40137635853, 40413408110, 40688460862, 40962794109, 41236407851,
  41509302088, 41781476820, 42052932047, 42323667770, 42593683987, 42862980700, 43131557908, 43399415611, 43666553809, 43932972503,
  44198671692, 44463651377, 44727911557, 44991452233, 45254273404, 45516375071, 45777757235, 46038419893, 46298363047, 46557586697,
  46816090843, 47073875484, 47330940621, 47587286254, 47842912383, 48097819008, 48352006129, 48605473746, 48858221859, 49110250469,
  49361559574, 49612149175, 49862019271, 50111169863, 50359600951, 50607312535, 50854304615, 51100577191, 51346130263, 51590963830,
  51835077893, 52078472452, 52321147507, 52563103057, 52804339102, 53044855643, 53284652679, 53523730211, 53762088238, 53999726760,
  54236645777, 54472845289, 54708325296, 54943085798, 55177126795, 55410448287, 55643050274, 55874932755, 56106095730, 56336539200,
  56566263164, 56795267622, 57023552574, 57251118020, 57477963960, 57704090394, 57929497321, 58154184742, 58378152656, 58601401064,
  58823929965, 59045739360, 59266829247, 59487199627, 59706850500, 59925781866, 60143993725, 60361486077, 60578258921, 60794312258,
  61009646087, 61224260409, 61438155224, 61651330531, 61863786330, 62075522622, 62286539407, 62496836684, 62706414453, 62915272715,
  63123411470, 63330830717, 63537530457, 63743510690, 63948771415, 64153312633, 64357134344, 64560236548, 64762619246, 64964282437,
  65165226121, 65365450299, 65564954971, 65763740138, 65961805798, 66159151952, 66355778601, 66551685745, 66746873384, 66941341518,
  67135090148, 67328119273, 67520428894, 67712019012, 67902889626, 68093040737, 68282472345, 68471184450, 68659177053, 68846450153,
  69033003753, 69218837850, 69403952445, 69588347539, 69772023132, 69954979225, 70137215817, 70318732909, 70499530501, 70679608593,
  70858967185, 71037606278, 71215525871, 71392725965, 71569206559, 71744967654, 71920009250, 72094331347, 72267933945, 72440817045,
  72612980645, 72784424746, 72955149347, 73125154449, 73294440052, 73463006155, 73630852758, 73797979861, 73964387464, 74130075567,
  74295044169, 74459293270, 74622822869, 74785632967, 74947723563, 75109094656, 75269746247, 75429678334, 75588890918, 75747383998,
  75905157574, 76062211644, 76218546209, 76374161268, 76529056820, 76683232865, 76836689402, 76989426431, 77141443951, 77292741962,
  77443320463, 77593179454, 77742318934, 77890738902, 78038439358, 78185420302, 78331681733, 78477223650, 78622046053, 78766148941,
  78909532314, 79052196172, 79194140514, 79335365340, 79475870649, 79615656440, 79754722714, 79893069470, 80030696708, 80167604428,
  80303792630, 80439261313, 80574010477, 80708040122, 80841350249, 80973940857, 81105811946, 81236963516, 81367395568, 81497108102,
  81626101118, 81754374616, 81881928597, 82008763061, 82134878008, 82260273439, 82384949355, 82508905756, 82632142643, 82754660017,
  82876457879, 82997536230, 83117895069, 83237534399, 83356454220, 83474654533, 83592135340, 83708896642, 83824938440, 83940260735,
  84054863529, 84168746823, 84281910618, 84394354916, 84506079718, 84617085026, 84727370841, 84836937165, 84945783999, 85053911345,
  85161319205, 85268007580, 85373976471, 85479225880, 85583755809, 85687566259, 85790657231, 85893028727, 85994680748, 86095613295,
  86195826369, 86295319972, 86394094104, 86492148766, 86589483958, 86686099682, 86781995937, 86877172725, 86971630044, 87065367894,
  87158386276, 87250685189, 87342264632, 87433124605, 87523265106, 87612686135, 87701387690, 87789369770, 87876632373, 87963175498,
  88048999143, 88134103305, 88218487983, 88302153174, 88385098875, 88467325084, 88548831799, 88629619017, 88709686734, 88789034948,
  88867663656, 88945572855, 89022762542, 89099232713, 89174983365, 89250014495, 89324326100, 89397918176, 89470790721, 89542943730,
  89614377201, 89685091130, 89755085514, 89824360351, 89892915637, 89960751369, 90027867544, 90094264159, 90159941212, 90224898700,
  90289136621, 90352654972, 90415453751, 90477532957, 90538892587, 90599532640, 90659453115, 90718654010, 90777135324, 90834897057,
  90891939208, 90948261776, 91003864762, 91058748166, 91112911988, 91166356228, 91219080888, 91271085969, 91322371472, 91372937399,
  91422783752, 91471910533, 91520317745, 91568005390, 91614973472, 91661221994, 91706750960, 91751560374, 91795650240, 91839020562,
  91881671345, 91923602594, 91964814315, 92005306513, 92045079194, 92084132364, 92122466029, 92160080196, 92196974871, 92233150062,
  92268605775, 92303342018, 92337358798, 92370656122, 92403233999, 92435092436, 92466231441, 92496651022, 92526351188, 92555331946,
  92583593304, 92611135271, 92637957854, 92664061062, 92689444902, 92714109382, 92738054510, 92761280293, 92783786738, 92805573852,
  92826641642, 92846990114, 92866619273, 92885529125, 92903719675, 92921190928, 92937942887, 92953975555, 92969288935, 92983883028,
  92997757835, 93010913356, 93023349590, 93035066535, 93046064188, 93056342545, 93065901599, 93074741344, 93082861771, 93090262869,
  93096944627, 93102907030, 93108150064, 93112673713, 93116477959, 93119562783, 93121928166, 93123574087, 93124500526, 93124707461,
  93124194870, 93122962731, 93121011022, 93118339720, 93114948803, 93110838248, 93106008033, 93100458137, 93094188538, 93087199214,
  93079490145, 93071061311, 93061912693, 93052044272, 93041456030, 93030147951, 93018120018, 93005372217, 92991904533, 92977716953,
  92962809466, 92947182060, 92930834727, 92913767458, 92895980246, 92877473085, 92858245971, 92838298900, 92817631871, 92796244884,
  92774137940, 92751311041, 92727764192, 92703497398, 92678510666, 92652804005, 92626377425, 92599230938, 92571364557, 92542778296,
  92513472172, 92483446202, 92452700406, 92421234804, 92389049417, 92356144269, 92322519384, 92288174789, 92253110511, 92217326578,
  92180823019, 92143599865, 92105657147, 92066994898, 92027613152, 91987511943, 91946691306, 91905151277, 91862891894, 91819913193,
  91776215213, 91731797993, 91686661571, 91640805987, 91594231280, 91546937491, 91498924659, 91450192824, 91400742026, 91350572305,
  91299683700, 91248076249, 91195749992, 91142704966, 91088941208, 91034458754, 90979257640, 90923337899, 90866699565, 90809342669,
  90751267241, 90692473310, 90632960902, 90572730041, 90511780749, 90450113048, 90387726955, 90324622485, 90260799650, 90196258459,
  90130998918, 90065021030, 89998324794, 89930910205, 89862777254, 89793925927, 89724356207, 89654068071, 89583061491, 89511336435,
  89438892863, 89365730731, 89291849987, 89217250574, 89141932427, 89065895474, 88989139635, 88911664821, 88833470936, 88754557873,
  88674925517, 88594573741, 88513502407, 88431711367, 88349200460, 88265969510, 88182018330, 88097346715, 88011954445, 87925841282,
  87839007005, 87751451412, 87663174319, 87574175557, 87484454974, 87394012433, 87302847819, 87210961026, 87118351963, 87025020554,
  86930966736, 86836190462, 86740691696, 86644470415, 86547526610, 86449860283, 86351471448, 86252360129, 86152526363, 86051970196,
  85950691684, 85848690896, 85745967906, 85642522799, 85538355669, 85433466618, 85327855756, 85221523201, 85114469077, 85006693516,
  84898196656, 84788978642, 84679039624, 84568379759, 84456999207, 84344898134, 84232076710, 84118535109, 84004273509, 83889292092,
  83773591048, 83657170578, 83540030886, 83422172176, 83303594654, 83184298526, 83064283999, 82943551278, 82822100568, 82699932079,
  82577046019, 82453442594, 82329122008, 82204084461, 82078330151, 81951859272, 81824672016, 81696768570, 81568149118, 81438813837,
  81308762901, 81177996477, 81046514728, 80914317811, 80781405875, 80647779065, 80513437522, 80378381376, 80242610750, 80106125757,
  79968926502, 79831013079, 79692385574, 79553044061, 79412988603, 79272219251, 79130736045, 78988539013, 78845628169, 78702003514,
  78557665036, 78412612709, 78266846491, 78120366323, 77973172132, 77825263825, 77676641295, 77527304414, 77377253036, 77226486995,
  77075006106, 76922810161, 76769898931, 76616272164, 76461929585, 76306870894, 76151095765, 75994603847, 75837394759, 75679468093,
  75520823412, 75361460247, 75201378099, 75040576433, 74879054679, 74716812233, 74553848449, 74390162643, 74225754087, 74060622011,
  73894765597, 73728183980, 73560876244, 73392841417, 73224078470, 73054586315, 72884363798, 72713409696, 72541722713, 72369301475,
  72196144523, 72022250305, 71847617170, 71672243358, 71496126987, 71319266039, 71141658346, 70963301563, 70784193135, 70604335185,
  70423729882, 70242379273, 70060285244, 69877449728, 69693874621, 69509562502, 69324514590, 69138732711, 68952218654, 68764974171,
  68577000976, 68388300748, 68198875126, 68008725713, 67817854029, 67626261602, 67433949922, 67240920441, 67047174574, 66852713698,
  66657539104, 66461652092, 66265053926, 66067745829, 65869728987, 65671004497, 65471573467, 65271436965, 65070596023, 64869051630,
  64666804737, 64463856255, 64260207053, 64055857909, 63850809612, 63645062910, 63438618512, 63231477083, 63023639246, 62815106259,
  62605879895, 62395960518, 62185348565, 61974044310, 61762047988, 61549359903, 61335980196, 61121908962, 60907146981, 60691694249,
  60475550714, 60258716277, 60041190788, 59822974050, 59604065816, 59384465918, 59164174006, 58943189677, 58721512474, 58499142024,
  58276077764, 58052319070, 57827865407, 57602716038, 57376870609, 57150328408, 56923088512, 56695149936, 56466511630, 56237172480,
  56007131465, 55776387336, 55544938772, 55312784383, 55079922706, 54846352374, 54612071773, 54377079206, 54141372898, 53904951253,
  53667812464, 53429954236, 53191374601, 52952071405, 52712042224, 52471284852, 52229796636, 51987575217, 51744617682, 51500921303,
  51256483151, 51011300159, 50765369165, 50518686840, 50271249687, 50023054090, 49774096279, 49524372324, 49273878143, 49022609438,
  48770561911, 48517730874, 48264111428, 48009698454, 47754486598, 47498470253, 47241643549, 46984000328, 46725534127, 46466238155,
  46206105354, 45945128168, 45683298622, 45420608289, 45157048240, 44892608994, 44627280463, 44361051879, 44093911744, 43825847640,
  43556846160, 43286892754, 43015971526, 42744064989, 42471153702, 42197215821, 41922226435, 41646155848, 41369609612, 41092595650,
  40815100583, 40537105427, 40258618123, 39979635790, 39700249124, 39420283824, 39139820176, 38858855169, 38577385750, 38295408824,
  38012921252, 37729919853, 37446401400, 37162356718, 36877788395, 36592693063, 36307067304, 36020907651, 35734210585, 35446966343,
  35159177498, 34870840368, 34581951229, 34292506272, 34002495174, 33711920496, 33420778273, 33129064449, 32836774916, 32543905499,
  32250451954, 31956409966, 31661768220, 31366529189, 31070688335, 30774241039, 30477182601, 30179508240, 29881300862, 29582628845,
  29283310851, 28983356492, 28682745489, 28381472342, 28079546838, 27776947889, 27473669701, 27169801391, 26865241767, 26559984648,
  26254023758, 25947352659, 25639964796, 25331853492, 25023029044, 24713467289, 24403161106, 24092103179, 23780304063, 23467738078,
  23154397433, 22840292837, 22525397352, 22209760171, 21893334435, 21576091888, 21258023524, 20939120067, 20619372020, 20298790493,
  19977344575, 19655023985, 19331818181, 19007716284, 18682729604, 18356824128, 18029988000, 17702209031, 17373508962, 17043858644,
  16713192694, 16381551660, 16048909070, 15715227809, 15380533736, 15044766691, 14707962098, 14370045562, 14031038284, 13690911472,
  13349644303, 13007220868, 12663616893, 12318806900, 11972771993, 11625488537, 11276932031, 10927078753, 10575896391, 10223380909,
  9869476976, 9514152763, 9157374712, 8799107089, 8439311699, 8077948762, 7714974724, 7350344158, 6984007727, 6615923983,
  6246021064, 5874237169, 5500505272, 5124751851, 4746896216, 4366849941, 3984514465, 3599784228, 3212528135, 2822605222,
  2429853385, 2034083039, 1635071664, 1232547598, 826179064, 415545595, 0]

private def c170_m0 : List Nat :=
[0, 313356228, 626105109, 938246559, 1249780495, 1560706834, 1871025493, 2180736390, 2489839442, 2798334567,
  3106221684, 3413500710, 3720171564, 4026234165, 4331688432, 4636534283, 4940771638, 5244400416, 5547420537, 5849831921,
  6151634488, 6452828158, 6753412852, 7053388490, 7352754993, 7651512282, 7949660278, 8247198903, 8544128078, 8840447725,
  9136157766, 9431258124, 9725748721, 10019629479, 10312900321, 10605561171, 10897611951, 11189052585, 11479882997, 11770103111,
  12059712850, 12348712139, 12637100902, 12924879064, 13212046550, 13498603285, 13784549194, 14069884203, 14354608237, 14638721223,
  14922223086, 15205113753, 15487393150, 15769061204, 16050117842, 16330562991, 16610396578, 16889618531, 17168228778, 17446227247,
  17723613866, 18000388563, 18276551267, 18552101907, 18827040412, 19101366711, 19375080734, 19648182411, 19920671671, 20192548445,
  20463812663, 20734464256, 21004503155, 21273929290, 21542742593, 21810942996, 22078530430, 22345504828, 22611866121, 22877614242,
  23142749124, 23407270700, 23671178903, 23934473666, 24197154923, 24459222607, 24720676653, 24981516996, 25241743570, 25501356309,
  25760355149, 26018740025, 26276510873, 26533667628, 26790210227, 27046138606, 27301452702, 27556152451, 27810237791, 28063708658,
  28316564991, 28568806727, 28820433805, 29071446162, 29321843738, 29571626471, 29820794301, 30069347167, 30317285008, 30564607765,
  30811315378, 31057407787, 31302884933, 31547746757, 31791993201, 32035624205, 32278639712, 32521039664, 32762824003, 33003992672,
  33244545614, 33484482772, 33723804090, 33962509511, 34200598980, 34438072440, 34674929837, 34911171115, 35146796219, 35381805095,
  35616197688, 35849973945, 36083133811, 36315677234, 36547604160, 36778914536, 37009608310, 37239685429, 37469145841, 37697989494,
  37926216337, 38153826319, 38380819389, 38607195496, 38832954590, 39058096620, 39282621537, 39506529291, 39729819833, 39952493114,
  40174549085, 40395987698, 40616808904, 40837012656, 41056598905, 41275567605, 41493918708, 41711652167, 41928767936, 42145265968,
  42361146217, 42576408637, 42791053183, 43005079809, 43218488470, 43431279121, 43643451717, 43855006214, 44065942567, 44276260733,
  44485960668, 44695042328, 44903505669, 45111350648, 45318577223, 45525185350, 45731174987, 45936546091, 46141298621, 46345432534,
  46548947788, 46751844341, 46954122152, 47155781180, 47356821383, 47557242720, 47757045151, 47956228635, 48154793131, 48352738599,
  48550064999, 48746772291, 48942860435, 49138329392, 49333179122, 49527409586, 49721020745, 49914012561, 50106384994, 50298138006,
  50489271559, 50679785615, 50869680137, 51058955086, 51247610425, 51435646117, 51623062125, 51809858412, 51996034942, 52181591678,
  52366528584, 52550845624, 52734542763, 52917619965, 53100077196, 53281914420, 53463131603, 53643728710, 53823705707, 54003062561,
  54181799237, 54359915703, 54537411925, 54714287871, 54890543508, 55066178805, 55241193729, 55415588248, 55589362332, 55762515949,
  55935049069, 56106961661, 56278253696, 56448925143, 56618975974, 56788406159, 56957215669, 57125404477, 57292972554, 57459919872,
  57626246404, 57791952123, 57957037003, 58121501017, 58285344139, 58448566344, 58611167606, 58773147901, 58934507204, 59095245491,
  59255362738, 59414858923, 59573734022, 59731988012, 59889620872, 60046632580, 60203023114, 60358792453, 60513940577, 60668467466,
  60822373099, 60975657458, 61128320523, 61280362276, 61431782699, 61582581773, 61732759482, 61882315808, 62031250735, 62179564247,
  62327256328, 62474326963, 62620776137, 62766603835, 62911810043, 63056394747, 63200357934, 63343699591, 63486419706, 63628518266,
  63769995259, 63910850674, 64051084500, 64190696727, 64329687344, 64468056341, 64605803709, 64742929439, 64879433521, 65015315948,
  65150576711, 65285215803, 65419233216, 65552628942, 65685402976, 65817555310, 65949085939, 66079994857, 66210282058, 66339947536,
  66468991287, 66597413306, 66725213589, 66852392131, 66978948928, 67104883977, 67230197274, 67354888815, 67478958598, 67602406619,
  67725232875, 67847437364, 67969020083, 68089981030, 68210320202, 68330037597, 68449133213, 68567607047, 68685459098, 68802689363,
  68919297840, 69035284527, 69150649422, 69265392523, 69379513827, 69493013331, 69605891033, 69718146930, 69829781020, 69940793298,
  70051183762, 70160952408, 70270099231, 70378624227, 70486527391, 70593808719, 70700468204, 70806505840, 70911921620, 71016715537,
  71120887583, 71224437749, 71327366026, 71429672404, 71531356873, 71632419423, 71732860043, 71832678722, 71931875450, 72030450215,
  72128403005, 72225733809, 72322442616, 72418529415, 72513994194, 72608836942, 72703057648, 72796656302, 72889632893, 72981987411,
  73073719845, 73164830187, 73255318427, 73345184556, 73434428566, 73523050450, 73611050200, 73698427809, 73785183271, 73871316580,
  73956827732, 74041716722, 74125983547, 74209628203, 74292650688, 74375051001, 74456829141, 74537985108, 74618518903, 74698430527,
  74777719983, 74856387273, 74934432402, 75011855375, 75088656198, 75164834877, 75240391420, 75315325835, 75389638132, 75463328321,
  75536396413, 75608842420, 75680666356, 75751868234, 75822448070, 75892405879, 75961741679, 76030455487, 76098547322, 76166017204,
  76232865153, 76299091191, 76364695341, 76429677626, 76494038071, 76557776701, 76620893542, 76683388622, 76745261969, 76806513612,
  76867143581, 76927151907, 76986538622, 77045303758, 77103447349, 77160969429, 77217870033, 77274149197, 77329806958, 77384843353,
  77439258420, 77493052199, 77546224730, 77598776053, 77650706209, 77702015241, 77752703191, 77802770102, 77852216019, 77901040986,
  77949245048, 77996828252, 78043790643, 78090132269, 78135853176, 78180953413, 78225433027, 78269292068, 78312530584, 78355148624,
  78397146238, 78438523475, 78479280386, 78519417020, 78558933428, 78597829660, 78636105766, 78673761796, 78710797801, 78747213831,
  78783009936, 78818186166, 78852742570, 78886679198, 78919996099, 78952693321, 78984770912, 79016228921, 79047067394, 79077286378,
  79106885919, 79135866062, 79164226851, 79191968329, 79219090540, 79245593525, 79271477324, 79296741977, 79321387522, 79345413996,
  79368821435, 79391609873, 79413779342, 79435329874, 79456261498, 79476574242, 79496268131, 79515343189, 79533799439, 79551636899,
  79568855587, 79585455519, 79601436707, 79616799160, 79631542887, 79645667891, 79659174175, 79672061736, 79684330570, 79695980669,
  79707012022, 79717424613, 79727218423, 79736393428, 79744949602, 79752886912, 79760205322, 79766904791, 79772985273, 79778446717,
  79783289065, 79787512254, 79791116215, 79794100873, 79796466145, 79798211942, 79799338166, 79799844711, 79799731463, 79798998298,
  79797645101, 79795671767, 79793078202, 79789864325, 79786030062, 79781575348, 79776500127, 79770804351, 79764487980, 79757550981,
  79749993330, 79741815010, 79733016011, 79723596331, 79713555974, 79702894953, 79691613285, 79679710995, 79667188115, 79654044682,
  79640280740, 79625896339, 79610891534, 79595266386, 79579020962, 79562155336, 79544669586, 79526563796, 79507838055, 79488492455,
  79468527095, 79447942078, 79426737510, 79404913502, 79382470169, 79359407631, 79335726010, 79311425433, 79286506030, 79260967934,
  79234811283, 79208036217, 79180642879, 79152631416, 79124001976, 79094754711, 79064889777, 79034407331, 79003307531, 78971590538,
  78939256514, 78906305624, 78872738034, 78838553912, 78803753428, 78768336752, 78732304055, 78695655511, 78658391293, 78620511575,
  78582016532, 78542906340, 78503181175, 78462841212, 78421886627, 78380317597, 78338134297, 78295336902, 78251925587, 78207900526,
  78163261893, 78118009860, 78072144599, 78025666280, 77978575072, 77930871143, 77882554658, 77833625781, 77784084674, 77733931498,
  77683166413, 77631789583, 77579801170, 77527201331, 77473990222, 77420167993, 77365734793, 77310690765, 77255036050, 77198770786,
  77141895109, 77084409148, 77026313028, 76967606870, 76908290788, 76848364893, 76787829289, 76726684076, 76664929347, 76602565190,
  76539591686, 76476008911, 76411816933, 76347015815, 76281605612, 76215586375, 76148958147, 76081720963, 76013874852, 75945419833,
  75876355917, 75806683107, 75736401398, 75665510774, 75594011212, 75521902678, 75449185128, 75375858509, 75301922757, 75227377798,
  75152223547, 75076459908, 75000086773, 74923104022, 74845511523, 74767309131, 74688496687, 74609074021, 74529040947, 74448397265,
  74367142762, 74285277208, 74202800358, 74119711951, 74036011709, 73951699337, 73866774523, 73781236935, 73695086223, 73608322017,
  73520943927, 73432951542, 73344344430, 73255122135, 73165284177, 73074830053, 72983759233, 72892071161, 72799765252, 72706840893,
  72613297440, 72519134218, 72424350517, 72328945592, 72232918662, 72136268905, 72038995458, 71941097415, 71842573821, 71743423671,
  71643645907, 71543239412, 71442203007, 71340535441, 71238235390, 71135301445, 71031732100, 70927525742, 70822680626, 70717198229,
  70611080007, 70504327761, 70396943442, 70288928433, 70180284099, 70071011761, 69961112746, 69850588363, 69739439902, 69627668634,
  69515275785, 69402262589, 69288630262, 69174379999, 69059512978, 68944030331, 68827933144, 68711222538, 68593899670, 68475965568,
  68357421215, 68238267685, 68118506004, 67998137208, 67877162455, 67755582684, 67633398788, 67510611669, 67387222267, 67263231445,
  67138640047, 67013448897, 66887658799, 66761270539, 66634284912, 66506702694, 66378524611, 66249751368, 66120383682, 65990422251,
  65859867813, 65728721025, 65596982427, 65464652604, 65331732119, 65198222067, 65064122510, 64929433981, 64794156995, 64658292043,
  64521839596, 64384800105, 64247173998, 64108961682, 63970163507, 63830779837, 63690811014, 63550257358, 63409119166, 63267396713,
  63125090215, 62982199901, 62838725978, 62694668630, 62550028016, 62404804235, 62258997399, 62112607597, 61965634894, 61818079329,
  61669940917, 61521219648, 61371915487, 61222028331, 61071558094, 60920504663, 60768867899, 60616647635, 60463843677, 60310456321,
  60156486263, 60001933127, 59846796597, 59691076239, 59534771590, 59377882246, 59220407682, 59062347342, 58903701197, 58744468623,
  58584648963, 58424241528, 58263245595, 58101660405, 57939485166, 57776719150, 57613361492, 57449411289, 57284867602, 57119729558,
  56953996138, 56787666284, 56620739007, 56453213165, 56285087912, 56116362131, 55947034546, 55777103835, 55606568630, 55435427514,
  55263679143, 55091322001, 54918354519, 54744775076, 54570581996, 54395773679, 54220348334, 54044304112, 53867639101, 53690351531,
  53512439468, 53333900606, 53154732891, 52974934125, 52794501904, 52613433991, 52431727808, 52249381000, 52066390788, 51882754534,
  51698469446, 51513532626, 51327941100, 51141691767, 50954781394, 50767206658, 50578964113, 50390050192, 50200461207, 50010193302,
  49819242621, 49627605002, 49435276122, 49242251486, 49048526413, 48854096026, 48658955241, 48463098748, 48266521000, 48069216192,
  47871178308, 47672400945, 47472877372, 47272600503, 47071562860, 46869756532, 46667173134, 46463803749, 46259638887, 46054668342,
  45848881134, 45642265390, 45434808186, 45226495356, 45017311208, 44807238168, 44596256250, 44384341400, 44172038749, 43959346557,
  43746324663, 43533000313, 43319279086, 43105159179, 42890634503, 42675707483, 42460376260, 42244638954, 42028493664, 41811934083,
  41594962662, 41377577440, 41159776436, 40941557648, 40722914530, 40503840453, 40284342460, 40064427676, 39844075491, 39623279046,
  39402054889, 39180396127, 38958305300, 38735804098, 38512856745, 38289456096, 38065604644, 37841309816, 37616559408, 37391350989,
  37165682090, 36939550234, 36712952901, 36485892646, 36258366920, 36030367969, 35801893137, 35572945012, 35343520905, 35113628736,
  34883255124, 34652381081, 34421014547, 34189152638, 33956886046, 33724040468, 33490696187, 33256850189, 33022499417, 32787640774,
  32552271118, 32316387264, 32079985982, 31843058095, 31605606186, 31367626884, 31129116768, 30890072368, 30650490160, 30410360379,
  30169685593, 29928462117, 29686686222, 29444354096, 29201455412, 28957992726, 28713962069, 28469359382, 28224180552, 27978421399,
  27732077675, 27485145060, 27237612235, 26989481668, 26740748816, 26491409055, 26241457680, 25990889904, 25739788629, 25488222226,
  25236009352, 24983159613, 24729652725, 24475483181, 24220660762, 23965164374, 23708988217, 23452221401, 23194762726, 22936606006,
  22677744956, 22418173132, 22157883971, 21896870788, 21635143872, 21372679053, 21109469201, 20845506991, 20580802969, 20315331445,
  20049084620, 19782073193, 19514270216, 19245724871, 18976390289, 18706238203, 18435259597, 18163445181, 17890785446, 17617291490,
  17342932389, 17067697848, 16791577312, 16514559887, 16236656869, 15957834228, 15678080092, 15397382256, 15115762444, 14833191487,
  14549603984, 14265040463, 13979474430, 13692868750, 13405249258, 13116555771, 12826823688, 12535978587, 12244041642, 11950984032,
  11656784904, 11361428316, 11064889960, 10767144322, 10468172468, 10167950722, 9866454541, 9563660154, 9259535202, 8954075595,
  8647225945, 8338954362, 8029227222, 7718008719, 7405260581, 7090942943, 6775012157, 6457422695, 6138125105, 5817077815,
  5494208822, 5169456168, 4842752646, 4514024530, 4183190894, 3850163037, 3514842073, 3177122050, 2836871396, 2493948550,
  2148190641, 1799407061, 1447373856, 1091817217, 732401785, 368699931, 0]

private def c170_out : List Nat :=
[0, 306054956, 611510590, 916366882, 1220623811, 1524281357, 1827339499, 2129798217, 2431657490, 2732917298,
  3033577620, 3333638436, 3633099726, 3931961470, 4230223648, 4527886239, 4824949224, 5121412582, 5417276294, 5712540340,
  6007204700, 6301269354, 6594734282, 6887599465, 7179864882, 7471530515, 7762596344, 8053062349, 8342928510, 8632194809,
  8920861226, 9208927741, 9496394335, 9783260989, 10069527684, 10355194401, 10640261120, 10924727822, 11208594489, 11491861101,
  11774527639, 12056594085, 12338060419, 12618926623, 12899192678, 13178858565, 13457924266, 13736389762, 14014255034, 14291520063,
  14568184832, 14844249321, 15119713512, 15394577387, 15668840928, 15942504116, 16215566933, 16488029360, 16759891380, 17031152974,
  17301814125, 17571874814, 17841335023, 18110194735, 18378453931, 18646112594, 18913170706, 19179628249, 19445485206, 19710741559,
  19975397290, 20239452382, 20502906817, 20765760578, 21028013648, 21289666009, 21550717644, 21811168536, 22071018667, 22330268021,
  22588916581, 22846964329, 23104411249, 23361257324, 23617502537, 23873146871, 24128190310, 24382632837, 24636474436, 24889715090,
  25142354783, 25394393499, 25645831221, 25896667933, 26146903619, 26396538263, 26645571849, 26894004362, 27141835785, 27389066103,
  27635695299, 27881723359, 28127150267, 28371976007, 28616200564, 28859823923, 29102846068, 29345266985, 29587086658, 29828305073,
  30068922214, 30308938067, 30548352617, 30787165850, 31025377751, 31262988305, 31499997499, 31736405318, 31972211747, 32207416773,
  32442020382, 32676022559, 32909423291, 33142222564, 33374420365, 33606016680, 33837011496, 34067404799, 34297196576, 34526386813,
  34754975498, 34982962617, 35210348158, 35437132108, 35663314454, 35888895184, 36113874285, 36338251744, 36562027549, 36785201688,
  37007774149, 37229744919, 37451113987, 37671881340, 37892046967, 38111610856, 38330572995, 38548933373, 38766691978, 38983848799,
  39200403824, 39416357042, 39631708442, 39846458013, 40060605744, 40274151624, 40487095641, 40699437785, 40911178046, 41122316412,
  41332852873, 41542787418, 41752120036, 41960850718, 42168979452, 42376506228, 42583431036, 42789753865, 42995474705, 43200593546,
  43405110377, 43609025189, 43812337970, 44015048711, 44217157401, 44418664031, 44619568589, 44819871066, 45019571451, 45218669734,
  45417165905, 45615059953, 45812351868, 46009041640, 46205129258, 46400614712, 46595497992, 46789779087, 46983457987, 47176534681,
  47369009159, 47560881410, 47752151424, 47942819190, 48132884698, 48322347937, 48511208897, 48699467567, 48887123937, 49074177996,
  49260629734, 49446479140, 49631726203, 49816370913, 50000413259, 50183853231, 50366690819, 50548926012, 50730558799, 50911589170,
  51092017115, 51271842623, 51451065684, 51629686288, 51807704425, 51985120084, 52161933255, 52338143929, 52513752095, 52688757743,
  52863160864, 53036961447, 53210159483, 53382754963, 53554747877, 53726138215, 53896925968, 54067111127, 54236693682, 54405673625,
  54574050946, 54741825637, 54908997689, 55075567094, 55241533843, 55406897927, 55571659339, 55735818070, 55899374113, 56062327460,
  56224678103, 56386426034, 56547571247, 56708113734, 56868053488, 57027390502, 57186124770, 57344256285, 57501785040, 57658711030,
  57815034248, 57970754689, 58125872347, 58280387217, 58434299293, 58587608571, 58740315045, 58892418711, 59043919565, 59194817602,
  59345112818, 59494805209, 59643894771, 59792381501, 59940265396, 60087546452, 60234224667, 60380300038, 60525772563, 60670642239,
  60814909064, 60958573037, 61101634156, 61244092419, 61385947825, 61527200374, 61667850064, 61807896895, 61947340866, 62086181977,
  62224420228, 62362055619, 62499088150, 62635517822, 62771344636, 62906568592, 63041189692, 63175207936, 63308623326, 63441435864,
  63573645551, 63705252389, 63836256380, 63966657526, 64096455829, 64225651291, 64354243915, 64482233704, 64609620660, 64736404785,
  64862586083, 64988164556, 65113140208, 65237513041, 65361283059, 65484450264, 65607014660, 65728976249, 65850335035, 65971091021,
  66091244210, 66210794604, 66329742207, 66448087022, 66565829051, 66682968297, 66799504762, 66915438449, 67030769361, 67145497499,
  67259622865, 67373145461, 67486065288, 67598382347, 67710096640, 67821208166, 67931716927, 68041622921, 68150926149, 68259626610,
  68367724302, 68475219223, 68582111372, 68688400745, 68794087339, 68899171150, 69003652173, 69107530403, 69210805834, 69313478459,
  69415548270, 69517015259, 69617879417, 69718140733, 69817799198, 69916854800, 70015307528, 70113157370, 70210404314, 70307048347,
  70403089457, 70498527630, 70593362854, 70687595115, 70781224399, 70874250693, 70966673984, 71058494258, 71149711501, 71240325700,
  71330336842, 71419744913, 71508549901, 71596751793, 71684350577, 71771346241, 71857738773, 71943528161, 72028714394, 72113297462,
  72197277354, 72280654061, 72363427574, 72445597883, 72527164980, 72608128858, 72688489509, 72768246927, 72847401106, 72925952040,
  73003899725, 73081244156, 73157985330, 73234123245, 73309657898, 73384589288, 73458917413, 73532642274, 73605763872, 73678282208,
  73750197285, 73821509105, 73892217672, 73962322991, 74031825067, 74100723905, 74169019513, 74236711898, 74303801068, 74370287033,
  74436169802, 74501449386, 74566125796, 74630199044, 74693669143, 74756536107, 74818799951, 74880460689, 74941518337, 75001972912,
  75061824432, 75121072914, 75179718377, 75237760840, 75295200324, 75352036849, 75408270437, 75463901110, 75518928890, 75573353801,
  75627175867, 75680395112, 75733011562, 75785025242, 75836436178, 75887244397, 75937449927, 75987052795, 76036053030, 76084450660,
  76132245715, 76179438224, 76226028217, 76272015724, 76317400776, 76362183404, 76406363640, 76449941514, 76492917058, 76535290304,
  76577061284, 76618230030, 76658796573, 76698760946, 76738123180, 76776883308, 76815041361, 76852597371, 76889551369, 76925903387,
  76961653455, 76996801604, 77031347864, 77065292265, 77098634836, 77131375606, 77163514604, 77195051856, 77225987390, 77256321232,
  77286053407, 77315183940, 77343712854, 77371640172, 77398965915, 77425690104, 77451812758, 77477333894, 77502253530, 77526571681,
  77550288360, 77573403580, 77595917351, 77617829682, 77639140580, 77659850051, 77679958097, 77699464720, 77718369919, 77736673690,
  77754376028, 77771476924, 77787976368, 77803874346, 77819170843, 77833865839, 77847959312, 77861451236, 77874341583, 77886630320,
  77898317412, 77909402819, 77919886498, 77929768401, 77939048476, 77947726666, 77955802910, 77963277142, 77970149291, 77976419280,
  77982087027, 77987152443, 77991615434, 77995475899, 77998733730, 78001388811, 78003441019, 78004890223, 78005736282, 78005979046,
  78005618374, 78004654134, 78003086205, 78000914478, 77998138853, 77994759237, 77990775546, 77986187704, 77980995642, 77975199299,
  77968798622, 77961793565, 77954184088, 77945970160, 77937151756, 77927728858, 77917701454, 77907069538, 77895833111, 77883992180,
  77871546757, 77858496861, 77844842517, 77830583753, 77815720606, 77800253117, 77784181332, 77767505303, 77750225086, 77732340742,
  77713852336, 77694759937, 77675063620, 77654763462, 77633859545, 77612351955, 77590240781, 77567526116, 77544208056, 77520286700,
  77495762151, 77470634516, 77444903904, 77418570426, 77391634196, 77364095330, 77335953951, 77307210179, 77277864138, 77247915954,
  77217365753, 77186213665, 77154459821, 77122104352, 77089147393, 77055589077, 77021429541, 76986668921, 76951307355, 76915344981,
  76878781938, 76841618364, 76803854399, 76765490182, 76726525853, 76686961551, 76646797415, 76606033583, 76564670193, 76522707383,
  76480145288, 76436984045, 76393223788, 76348864649, 76303906761, 76258350253, 76212195254, 76165441891, 76118090288, 76070140568,
  76021592854, 75972447273, 75922703948, 75872363000, 75821424546, 75769888699, 75717755569, 75665025263, 75611697883, 75557773530,
  75503252301, 75448134288, 75392419578, 75336108253, 75279200391, 75221696063, 75163595337, 75104898273, 75045604927, 74985715349,
  74925229582, 74864147663, 74802469624, 74740195488, 74677325273, 74613858991, 74549796648, 74485138241, 74419883759, 74354033185,
  74287586491, 74220543642, 74152904595, 74084669297, 74015837685, 73946409688, 73876385224, 73805764202, 73734546520, 73662732066,
  73590320716, 73517312338, 73443706785, 73369503899, 73294703510, 73219305435, 73143309478, 73066715430, 72989523068, 72911732155,
  72833342439, 72754353652, 72674765512, 72594577720, 72513789961, 72432401902, 72350413193, 72267823465, 72184632331, 72100839383,
  72016444193, 71931446313, 71845845273, 71759640580, 71672831718, 71585418146, 71497399296, 71408774576, 71319543363, 71229705007,
  71139258827, 71048204111, 70956540112, 70864266049, 70771381103, 70677884416, 70583775088, 70489052175, 70393714686, 70297761581,
  70201191764, 70104004082, 70006197318, 69907770187, 69808721328, 69709049294, 69608752545, 69507829431, 69406278170, 69304100177,
  69201296847, 69097869918, 68993821280, 68889152255, 68783864148, 68677958219, 68571435736, 68464297947, 68356546084, 68248181359,
  68139204940, 68029618002, 67919421703, 67808617181, 67697205557, 67585187905, 67472565256, 67359338674, 67245509261, 67131077990,
  67016045787, 66900413672, 66784182617, 66667353604, 66549927736, 66431905899, 66313288933, 66194077687, 66074273048, 65953875828,
  65832886817, 65711306788, 65589136495, 65466376671, 65343028062, 65219091392, 65094567337, 64969456553, 64843759708, 64717477449,
  64590610466, 64463159366, 64335124642, 64206506830, 64077306446, 63947524537, 63817161117, 63686216673, 63554691672, 63422586560,
  63289901762, 63156637681, 63022794701, 62888373183, 62753373432, 62617795768, 62481640487, 62344907865, 62207598156, 62069711590,
  61931248339, 61792208590, 61652592507, 61512400230, 61371631876, 61230287502, 61088367178, 60945870951, 60802798844, 60659150856,
  60514926960, 60370127105, 60224751215, 60078799149, 59932270779, 59785165952, 59637484489, 59489226185, 59340390807, 59190978611,
  59040990254, 58890425322, 58739283461, 58587564199, 58435267035, 58282391527, 58128937113, 57974903200, 57820289722, 57665096018,
  57509321395, 57352965128, 57196026457, 57038504588, 56880398693, 56721708008, 56562431633, 56402568631, 56242118027, 56081078914,
  55919450239, 55757230909, 55594419901, 55431016040, 55267018446, 55102425968, 54937237298, 54771451080, 54605065913, 54438080348,
  54270493009, 54102302347, 53933506761, 53764104598, 53594094150, 53423473786, 53252241685, 53080395965, 52907934685, 52734856042,
  52561158073, 52386838441, 52211895061, 52036325706, 51860127942, 51683299503, 51505837780, 51327740390, 51149004524, 50969627515,
  50789606543, 50608938681, 50427620926, 50245650149, 50063023089, 49879736394, 49695786592, 49511170087, 49325883164, 49139921940,
  48953282531, 48765960749, 48577952244, 48389252493, 48199856790, 48009760230, 47818957704, 47627443876, 47435213173, 47242259764,
  47048577607, 46854160274, 46659001009, 46463092700, 46266427844, 46068998507, 45870796277, 45671812213, 45472036801, 45271459810,
  45070070237, 44867856185, 44664804705, 44460901608, 44256131178, 44050475818, 43843915518, 43636426202, 43428549085, 43220282427,
  43011686067, 42802787251, 42593491558, 42383797185, 42173698043, 41963196557, 41752290868, 41540979096, 41329259340, 41117125293,
  40904579406, 40691619718, 40478244248, 40264450994, 40050233410, 39835584867, 39620512407, 39405023157, 39189096506, 38972725595,
  38755926971, 38538693743, 38321028450, 38102952781, 37884430961, 37665455846, 37446029928, 37226160634, 37005835759, 36785052873,
  36563809508, 36342103186, 36119931387, 35897296666, 35674196473, 35450623055, 35226573756, 35002051164, 34777052591, 34551585956,
  34325637878, 34099189369, 33872248369, 33644811993, 33416970935, 33188550891, 32959632144, 32730211679, 32500286441, 32269853331,
  32038909208, 31807450887, 31575475139, 31342972785, 31109946410, 30876392642, 30642308060, 30407689194, 30172532520, 29936828272,
  29700579020, 29463781078, 29226430717, 28988524124, 28750050974, 28511013822, 28271408699, 28031231546, 27790478250, 27549144631,
  27307226441, 27064719360, 26821612069, 26577907036, 26333599718, 26088685491, 25843159650, 25597017408, 25350341666, 25103200797,
  24855413457, 24606989252, 24357907897, 24108163886, 23857767001, 23606696146, 23354945522, 23102604239, 22849571098, 22595839911,
  22341404395, 22086258105, 21830394478, 21573806829, 21316505447, 21058466162, 20799681844, 20540145167, 20279866678, 20018820688,
  19756999397, 19494413504, 19231036061, 18966916250, 18702007202, 18436280650, 18169727577, 17902338695, 17634104494, 17365036072,
  17095102505, 16824293498, 16552598496, 16280006605, 16006529121, 15732132014, 15456803412, 15180531109, 14903336830, 14625191407,
  14346029437, 14065891449, 13784750950, 13502570803, 13219376845, 12935108892, 12649802343, 12363382776, 12075871365, 11787239289,
  11497465695, 11206534640, 10914421817, 10621101713, 10326555392, 10030759179, 9733688532, 9435319679, 9135620260, 8834586186,
  8532162070, 8228316021, 7923014415, 7616221446, 7307898842, 6998006737, 6686501484, 6373337555, 6058465499, 5741843743,
  5423400283, 5103073163, 4780795175, 4456492593, 4130084491, 3801482168, 3470586737, 3137292248, 2801467128, 2462969815,
  2121637440, 1777279393, 1429671722, 1078540617, 723550718, 364274397, 0]

private def c171_out : List Nat :=
[0, 304775894, 608955091, 912537572, 1215523317, 1517912308, 1819704525, 2120899949, 2421498562, 2721500344,
  3020905277, 3319713342, 3617924520, 3915538792, 4212556140, 4508976545, 4804799988, 5100026451, 5394655915, 5688688362,
  5982123773, 6274962130, 6567203415, 6858847609, 7149894694, 7440344652, 7730197465, 8019453114, 8308111582, 8596172850,
  8883636900, 9170503715, 9456773276, 9742445566, 10027520566, 10311998259, 10595878627, 10879161652, 11161847316, 11443935602,
  11725426492, 12006319969, 12286616015, 12566314612, 12845415743, 13123919390, 13401825536, 13679134164, 13955845256, 14231958795,
  14507474764, 14782393146, 15056713923, 15330437078, 15603562594, 15876090454, 16148020641, 16419353138, 16690087928, 16960224994,
  17229764320, 17498705888, 17767049682, 18034795685, 18301943880, 18568494251, 18834446781, 19099801453, 19364558251, 19628717159,
  19892278160, 20155241237, 20417606375, 20679373557, 20940542767, 21201113989, 21461087207, 21720462404, 21979239565, 22237418673,
  22494999713, 22751982669, 23008367525, 23264154266, 23519342875, 23773933337, 24027925637, 24281319759, 24534115687, 24786313407,
  25037912902, 25288914158, 25539317159, 25789121891, 26038328338, 26286936485, 26534946317, 26782357820, 27029170978, 27275385777,
  27521002202, 27766020239, 28010439873, 28254261090, 28497483875, 28740108214, 28982134092, 29223561496, 29464390411, 29704620824,
  29944252720, 30183286086, 30421720908, 30659557172, 30896794865, 31133433973, 31369474482, 31604916379, 31839759651, 32074004285,
  32307650267, 32540697584, 32773146224, 33004996173, 33236247419, 33466899949, 33696953750, 33926408810, 34155265116, 34383522656,
  34611181417, 34838241387, 35064702554, 35290564906, 35515828431, 35740493117, 35964558952, 36188025924, 36410894022, 36633163234,
  36854833548, 37075904953, 37296377438, 37516250991, 37735525601, 37954201257, 38172277947, 38389755661, 38606634387, 38822914115,
  39038594834, 39253676533, 39468159202, 39682042829, 39895327404, 40108012917, 40320099357, 40531586713, 40742474975, 40952764133,
  41162454176, 41371545094, 41580036877, 41787929514, 41995222996, 42201917312, 42408012451, 42613508404, 42818405160, 43022702710,
  43226401043, 43429500149, 43632000017, 43833900638, 44035202001, 44235904096, 44436006913, 44635510441, 44834414670, 45032719590,
  45230425190, 45427531460, 45624038389, 45819945968, 46015254185, 46209963030, 46404072493, 46597582563, 46790493229, 46982804481,
  47174516308, 47365628699, 47556141644, 47746055132, 47935369152, 48124083694, 48312198747, 48499714300, 48686630342, 48872946863,
  49058663852, 49243781298, 49428299190, 49612217517, 49795536269, 49978255435, 50160375004, 50341894966, 50522815310, 50703136025,
  50882857101, 51061978527, 51240500293, 51418422388, 51595744801, 51772467522, 51948590541, 52124113848, 52299037432, 52473361283,
  52647085391, 52820209746, 52992734338, 53164659157, 53335984193, 53506709437, 53676834879, 53846360509, 54015286318, 54183612297,
  54351338436, 54518464727, 54684991160, 54850917727, 55016244418, 55180971226, 55345098141, 55508625156, 55671552262, 55833879451,
  55995606715, 56156734046, 56317261437, 56477188880, 56636516368, 56795243893, 56953371449, 57110899029, 57267826626, 57424154233,
  57579881845, 57735009455, 57889537057, 58043464645, 58196792213, 58349519756, 58501647269, 58653174747, 58804102184, 58954429576,
  59104156918, 59253284206, 59401811436, 59549738604, 59697065706, 59843792739, 59989919699, 60135446582, 60280373386, 60424700108,
  60568426745, 60711553295, 60854079755, 60996006123, 61137332398, 61278058577, 61418184659, 61557710643, 61696636527, 61834962311,
  61972687993, 62109813573, 62246339050, 62382264424, 62517589694, 62652314860, 62786439923, 62919964882, 63052889738, 63185214491,
  63316939142, 63448063691, 63578588139, 63708512487, 63837836736, 63966560887, 64094684941, 64222208899, 64349132763, 64475456533,
  64601180211, 64726303799, 64850827297, 64974750707, 65098074031, 65220797269, 65342920423, 65464443495, 65585366485, 65705689395,
  65825412226, 65944534978, 66063057653, 66180980251, 66298302773, 66415025219, 66531147589, 66646669884, 66761592103, 66875914245,
  66989636310, 67102758297, 67215280205, 67327202032, 67438523776, 67549245435, 67659367006, 67768888485, 67877809869, 67986131153,
  68093852333, 68200973404, 68307494359, 68413415192, 68518735896, 68623456462, 68727576882, 68831097146, 68934017244, 69036337164,
  69138056895, 69239176424, 69339695739, 69439614826, 69538933671, 69637652260, 69735770579, 69833288613, 69930206346, 70026523764,
  70122240851, 70217357592, 70311873971, 70405789972, 70499105580, 70591820779, 70683935554, 70775449890, 70866363771, 70956677182,
  71046390108, 71135502535, 71224014448, 71311925834, 71399236678, 71485946968, 71572056690, 71657565832, 71742474381, 71826782326,
  71910489656, 71993596360, 72076102428, 72158007850, 72239312618, 72320016722, 72400120155, 72479622909, 72558524978, 72636826355,
  72714527036, 72791627015, 72868126288, 72944024852, 73019322704, 73094019842, 73168116265, 73241611972, 73314506963, 73386801239,
  73458494801, 73529587652, 73600079795, 73669971234, 73739261973, 73807952017, 73876041373, 73943530047, 74010418046, 74076705379,
  74142392055, 74207478084, 74271963476, 74335848242, 74399132394, 74461815944, 74523898906, 74585381294, 74646263122, 74706544406,
  74766225162, 74825305407, 74883785158, 74941664432, 74998943249, 75055621627, 75111699587, 75167177148, 75222054332, 75276331160,
  75330007654, 75383083837, 75435559732, 75487435362, 75538710752, 75589385926, 75639460910, 75688935728, 75737810407, 75786084973,
  75833759452, 75880833871, 75927308257, 75973182637, 76018457039, 76063131491, 76107206021, 76150680656, 76193555425, 76235830355,
  76277505475, 76318580813, 76359056396, 76398932253, 76438208411, 76476884897, 76514961739, 76552438964, 76589316598, 76625594668,
  76661273199, 76696352217, 76730831747, 76764711813, 76797992438, 76830673645, 76862755457, 76894237895, 76925120979, 76955404730,
  76985089165, 77014174303, 77042660160, 77070546751, 77097834090, 77124522190, 77150611063, 77176100718, 77200991164, 77225282407,
  77248974453, 77272067305, 77294560964, 77316455430, 77337750701, 77358446772, 77378543636, 77398041283, 77416939702, 77435238879,
  77452938797, 77470039436, 77486540774, 77502442785, 77517745440, 77532448708, 77546552553, 77560056936, 77572961814, 77585267141,
  77596972866, 77608078935, 77618585287, 77628491859, 77637798582, 77646505382, 77654612180, 77662118892, 77669025426, 77675331686,
  77681037568, 77686142962, 77690647751, 77694551810, 77697855005, 77700557194, 77702658226, 77704157958, 77705056257, 77705352998,
  77705048067, 77704141361, 77702632787, 77700522258, 77697809696, 77694495031, 77690578199, 77686059144, 77680937819, 77675214182,
  77668888198, 77661959841, 77654429089, 77646295928, 77637560350, 77628222353, 77618281942, 77607739126, 77596593922, 77584846351,
  77572496439, 77559544219, 77545989729, 77531833013, 77517074119, 77501713101, 77485750016, 77469184927, 77452017900, 77434249007,
  77415878322, 77396905925, 77377331898, 77357156327, 77336379302, 77315000917, 77293021268, 77270440455, 77247258581, 77223475752,
  77199092077, 77174107668, 77148522638, 77122337103, 77095551184, 77068165002, 77040178680, 77011592342, 76982406115, 76952620126,
  76922234506, 76891249385, 76859664896, 76827481172, 76794698347, 76761316557, 76727335937, 76692756624, 76657578755, 76621802467,
  76585427897, 76548455183, 76510884463, 76472715873, 76433949551, 76394585633, 76354624254, 76314065550, 76272909654, 76231156700,
  76188806820, 76145860145, 76102316804, 76058176924, 76013440632, 75968108051, 75922179304, 75875654510, 75828533791, 75780817270,
  75732505068, 75683597303, 75634094088, 75583995535, 75533301751, 75482012840, 75430128901, 75377650032, 75324576328, 75270907878,
  75216644766, 75161787071, 75106334869, 75050288228, 74993647213, 74936411882, 74878582288, 74820158477, 74761140491, 74701528365,
  74641322126, 74580521797, 74519127392, 74457138922, 74394556389, 74331379788, 74267609107, 74203244325, 74138285413, 74072732334,
  74006585043, 73939843484, 73872507593, 73804577296, 73736052511, 73666933144, 73597219091, 73526910239, 73456006463, 73384507629,
  73312413589, 73239724184, 73166439242, 73092558580, 73018082001, 72943009295, 72867340238, 72791074593, 72714212107, 72636752513,
  72558695527, 72480040852, 72400788172, 72320937154, 72240487449, 72159438689, 72077790486, 71995542435, 71912694109, 71829245061,
  71745194822, 71660542902, 71575288786, 71489431935, 71402971785, 71315907744, 71228239195, 71139965490, 71051085951, 70961599870,
  70871506505, 70780805079, 70689494777, 70597574748, 70505044097, 70411901886, 70318147132, 70223778800, 70128795803, 70033196996,
  69936981171, 69840147052, 69742693288, 69644618445, 69545920994, 69446599299, 69346651593, 69246079280, 69144883745, 69043066354,
  68940628815, 68837572986, 68733900163, 68629611621, 68524708595, 68419192325, 68313064034, 68206324925, 68098976185, 67991018957,
  67882454390, 67773283616, 67663507749, 67553127884, 67442145072, 67330560319, 67218374665, 67105589188, 66992204837, 66878222516,
  66763643221, 66648467902, 66532697517, 66416333146, 66299375654, 66181825859, 66063684588, 65944952707, 65825631006, 65705720256,
  65585221209, 65464134597, 65342461135, 65220201547, 65097356539, 64973926766, 64849912866, 64725315487, 64600135257, 64474372848,
  64348028849, 64221103734, 64093598022, 63965512211, 63836847327, 63707603371, 63577780812, 63447380100, 63316401664, 63184845913,
  63052713234, 62920003994, 62786718539, 62652857160, 62518420159, 62383407819, 62247820400, 62111658141, 61974921258, 61837609909,
  61699724267, 61561264482, 61422230680, 61282622966, 61142441382, 61001685986, 60860356813, 60718453872, 60575977150, 60432926608,
  60289302184, 60145103790, 60000331272, 59854984492, 59709063286, 59562567465, 59415496812, 59267851084, 59119630524, 58970835773,
  58821466409, 58671522068, 58521002270, 58369906504, 58218234321, 58065985150, 57913158390, 57759753964, 57605771205, 57451209413,
  57296067855, 57140345765, 56984042343, 56827156755, 56669688231, 56511635864, 56352998713, 56193775797, 56033966204, 55873568876,
  55712582716, 55551006697, 55388839638, 55226080656, 55062728596, 54898782145, 54734239947, 54569100597, 54403362644, 54237024710,
  54070085245, 53902542646, 53734395260, 53565641378, 53396279368, 53226307409, 53055723620, 52884526061, 52712712929, 52540282262,
  52367231726, 52193559238, 52019262573, 51844339302, 51668787160, 51492603544, 51315786073, 51138331945, 50960238498, 50781502917,
  50602122282, 50422093596, 50241413738, 50060079456, 49878087407, 49695434127, 49512116031, 49328129414, 49143470405, 48958135131,
  48772119418, 48585418930, 48398029159, 48209945414, 48021162809, 47831676252, 47641480427, 47450569781, 47258938505, 47066580582,
  46873489607, 46679658852, 46485081235, 46289749283, 46093655095, 45896790297, 45699145985, 45500712688, 45301480221, 45101437630,
  44900573074, 44698873666, 44496325284, 44292912288, 44088617168, 43883420017, 43677296880, 43470787674, 43263890667, 43056604119,
  42848987869, 42641069163, 42432753579, 42224039315, 42014920283, 41805398907, 41595473328, 41385141665, 41174402019, 40963248081,
  40751682303, 40539702725, 40327307364, 40114494219, 39901256745, 39687588311, 39473495961, 39258986821, 39044040279, 38828649478,
  38612830964, 38396577846, 38179892662, 37962797103, 37745255393, 37527260388, 37308814580, 37089925396, 36870580631, 36650777855,
  36430514600, 36209788388, 35988596699, 35766942087, 35544822004, 35322228696, 35099159507, 34875617025, 34651598561, 34427112036,
  34202144067, 33976675668, 33750714777, 33524258511, 33297397562, 33069957627, 32842018990, 32613578635, 32384633506, 32155180506,
  31925216493, 31694738282, 31463742644, 31232220400, 31000174135, 30767600476, 30534496004, 30300857247, 30066680682, 29831956544,
  29596687401, 29360869568, 29124499316, 28887572833, 28650079792, 28412022749, 28173397736, 27934200692, 27694427505, 27454073995,
  27213135915, 26971608944, 26729481762, 26486756839, 26243429631, 25999495514, 25754949783, 25509787651, 25264092019, 25017931260,
  24771124029, 24523679934, 24275578689, 24026814788, 23777398012, 23527307267, 23276536753, 23025175580, 22773122549, 22520371472,
  22266916066, 22012749886, 21757866369, 21502258829, 21245937557, 20988878381, 20731074172, 20472517605, 20213219226, 19953153346,
  19692312165, 19430706381, 19168309047, 18905169346, 18641240407, 18376493965, 18110921002, 17844512229, 17577258138, 17309169826,
  17040216368, 16770387470, 16499672578, 16228060796, 15955563421, 15682146423, 15407797930, 15132505737, 14856291568, 14579126254,
  14300944394, 14021786516, 13741626127, 13460426090, 13178212242, 12894924398, 12610597958, 12325158501, 12038627199, 11750975233,
  11462181748, 11172230803, 10881098090, 10588758096, 10295191885, 10000375782, 9704285244, 9406896501, 9108177192, 8808123228,
  8506679221, 8203813281, 7899491784, 7593678924, 7286336429, 6977424434, 6666899291, 6354715472, 6040823525, 5725181879,
  5407718529, 5088371518, 4767073640, 4443751167, 4118323175, 3790700962, 3460785641, 3128471261, 2793626251, 2456109048,
  2115756782, 1772378845, 1425751283, 1075600288, 721590499, 363294288, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1016 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 886 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118990632 119913040 1000000 tailC_130_1024 886 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 840026123258 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    840026123258 * 922408 ^ 300 ≤ 26 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 26 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1016, (runPrimalTours 1016 130 1024 300 (gsInitList180 1016)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1016) (b := 130) (epsP := 1024) (s_sub_b := 886) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118990632) (bp := 119913040) (p := 922408) (q := 1000000)
    (D := 1000000000) (A := 840026123258) (B := 26) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1016 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 846) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1016 170 44000 10 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 846) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1016 170 44000 24 u130 = c170_out := by
  have ha0 : runPrimalTours 1016 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1016 170 44000 24 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1016 170 44000 t u130) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 1016 170 44000 14 10 u130).trans
        ((congrArg (runPrimalTours 1016 170 44000 10) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1016 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 845) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1016 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1016 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 302990654 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1016 W14_D_FIN W14_EPS_172 (runCone 1016 w14OuterCone c171_out) = 302990654 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 302990654 D24 (83483998 * 83483998) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1016 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1016 1016 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1016 1016 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1016, (gsSchedUQ24_180 1016 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1016 w14OuterStages = (runPrimalTours 1016 171 W14_EPS_172 3 (runPrimalTours 1016 170 W14_EPS_172 24 (runPrimalTours 1016 130 W14_EPS_PRE 300 (gsInitList180 1016)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1016 w14OuterStages = (runPrimalTours 1016 171 44000 3 (runPrimalTours 1016 170 44000 24 (runPrimalTours 1016 130 1024 300 (gsInitList180 1016)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1016, (runPrimalTours 1016 170 44000 24 (runPrimalTours 1016 130 1024 300 (gsInitList180 1016))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1016 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1016) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1016) (le_refl 1016)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1016) (le_refl 1016)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 302990654 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1016 W14_D_FIN W14_EPS_172
            (runCone 1016 w14OuterCone (gsSchedUQ24_180 1016 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1016 W14_D_FIN W14_EPS_172 (runCone 1016 w14OuterCone c171_out) := hmono_n
      _ = 302990654 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((302990654 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((83483998 * 83483998 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
