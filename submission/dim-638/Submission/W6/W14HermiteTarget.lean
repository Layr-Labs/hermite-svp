import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 638` Hermite Multiplier (`gamma = 2863353 / 10000 = 286.335300`)

Certifies the complete Wave-16 outer schedule (`130x120 -> 170x8 -> 171x3 -> 172x17` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `189822901` (`gamma_exact = 286.335240 <= 286.335300`).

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
def W14_GAMMA_NUM : Nat := 2863353
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 120 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 3 W14_EPS_172
  , .primal 172 17 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1608990656, 3212929536, 4811816640, 6405651968, 7994435520, 9578167296, 11156847296, 12730475520, 14299051968,
  15862576640, 17421049536, 18974470656, 20522840000, 22066157568, 23604423360, 25137637376, 26665799616, 28188910080, 29706968768,
  31219975680, 32727930816, 34230834176, 35728685760, 37221485568, 38709233600, 40191929856, 41669574336, 43142167040, 44609707968,
  46072197120, 47529634496, 48982020096, 50429353920, 51871635968, 53308866240, 54741044736, 56168171456, 57590246400, 59007269568,
  60419240960, 61826160576, 63228028416, 64624844480, 66016608768, 67403321280, 68784982016, 70161590976, 71533148160, 72899653568,
  74261107200, 75617509056, 76968859136, 78315157440, 79656403968, 80992598720, 82323741696, 83649832896, 84970872320, 86286859968,
  87597795840, 88903679936, 90204512256, 91500292800, 92791021568, 94076698560, 95357323776, 96632897216, 97903418880, 99168888768,
  100429306880, 101684673216, 102934987776, 104180250560, 105420461568, 106655620800, 107885728256, 109110783936, 110330787840, 111545739968,
  112755640320, 113960488896, 115160285696, 116355030720, 117544723968, 118729365440, 119908955136, 121083493056, 122252979200, 123417413568,
  124576796160, 125731126976, 126880406016, 128024633280, 129163808768, 130297932480, 131427004416, 132551024576, 133669992960, 134783909568,
  135892774400, 136996587456, 138095348736, 139189058240, 140277715968, 141361321920, 142439876096, 143513378496, 144581829120, 145645227968,
  146703575040, 147756870336, 148805113856, 149848305600, 150886445568, 151919533760, 152947570176, 153970554816, 154988487680, 156001368768,
  157009198080, 158011975616, 159009701376, 160002375360, 160989997568, 161972568000, 162950086656, 163922553536, 164889968640, 165852331968,
  166809643520, 167761903296, 168709111296, 169651267520, 170588371968, 171520424640, 172447425536, 173369374656, 174286272000, 175198117568,
  176104911360, 177006653376, 177903343616, 178794982080, 179681568768, 180563103680, 181439586816, 182311018176, 183177397760, 184038725568,
  184895001600, 185746225856, 186592398336, 187433519040, 188269587968, 189100605120, 189926570496, 190747484096, 191563345920, 192374155968,
  193179914240, 193980620736, 194776275456, 195566878400, 196352429568, 197132928960, 197908376576, 198678772416, 199444116480, 200204408768,
  200959649280, 201709838016, 202454974976, 203195060160, 203930093568, 204660075200, 205385005056, 206104883136, 206819709440, 207529483968,
  208234206720, 208933877696, 209628496896, 210318064320, 211002579968, 211682043840, 212356455936, 213025816256, 213690124800, 214349381568,
  215003586560, 215652739776, 216296841216, 216935890880, 217569888768, 218198834880, 218822729216, 219441571776, 220055362560, 220664101568,
  221267788800, 221866424256, 222460007936, 223048539840, 223632019968, 224210448320, 224783824896, 225352149696, 225915422720, 226473643968,
  227026813440, 227574931136, 228117997056, 228656011200, 229188973568, 229716884160, 230239742976, 230757550016, 231270305280, 231778008768,
  232280660480, 232778260416, 233270808576, 233758304960, 234240749568, 234718142400, 235190483456, 235657772736, 236120010240, 236577195968,
  237029329920, 237476412096, 237918442496, 238355421120, 238787347968, 239214223040, 239636046336, 240052817856, 240464537600, 240871205568,
  241272821760, 241669386176, 242060898816, 242447359680, 242828768768, 243205126080, 243576431616, 243942685376, 244303887360, 244660037568,
  245011136000, 245357182656, 245698177536, 246034120640, 246365011968, 246690851520, 247011639296, 247327375296, 247638059520, 247943691968,
  248244272640, 248539801536, 248830278656, 249115704000, 249396077568, 249671399360, 249941669376, 250206887616, 250467054080, 250722168768,
  250972231680, 251217242816, 251457202176, 251692109760, 251921965568, 252146769600, 252366521856, 252581222336, 252790871040, 252995467968,
  253195013120, 253389506496, 253578948096, 253763337920, 253942675968, 254116962240, 254286196736, 254450379456, 254609510400, 254763589568,
  254912616960, 255056592576, 255195516416, 255329388480, 255458208768, 255581977280, 255700694016, 255814358976, 255922972160, 256026533568,
  256125043200, 256218501056, 256306907136, 256390261440, 256468563968, 256541814720, 256610013696, 256673160896, 256731256320, 256784299968,
  256832291840, 256875231936, 256913120256, 256945956800, 256973741568, 256996474560, 257014155776, 257026785216, 257034362880, 257036888768,
  257034362880, 257026785216, 257014155776, 256996474560, 256973741568, 256945956800, 256913120256, 256875231936, 256832291840, 256784299968,
  256731256320, 256673160896, 256610013696, 256541814720, 256468563968, 256390261440, 256306907136, 256218501056, 256125043200, 256026533568,
  255922972160, 255814358976, 255700694016, 255581977280, 255458208768, 255329388480, 255195516416, 255056592576, 254912616960, 254763589568,
  254609510400, 254450379456, 254286196736, 254116962240, 253942675968, 253763337920, 253578948096, 253389506496, 253195013120, 252995467968,
  252790871040, 252581222336, 252366521856, 252146769600, 251921965568, 251692109760, 251457202176, 251217242816, 250972231680, 250722168768,
  250467054080, 250206887616, 249941669376, 249671399360, 249396077568, 249115704000, 248830278656, 248539801536, 248244272640, 247943691968,
  247638059520, 247327375296, 247011639296, 246690851520, 246365011968, 246034120640, 245698177536, 245357182656, 245011136000, 244660037568,
  244303887360, 243942685376, 243576431616, 243205126080, 242828768768, 242447359680, 242060898816, 241669386176, 241272821760, 240871205568,
  240464537600, 240052817856, 239636046336, 239214223040, 238787347968, 238355421120, 237918442496, 237476412096, 237029329920, 236577195968,
  236120010240, 235657772736, 235190483456, 234718142400, 234240749568, 233758304960, 233270808576, 232778260416, 232280660480, 231778008768,
  231270305280, 230757550016, 230239742976, 229716884160, 229188973568, 228656011200, 228117997056, 227574931136, 227026813440, 226473643968,
  225915422720, 225352149696, 224783824896, 224210448320, 223632019968, 223048539840, 222460007936, 221866424256, 221267788800, 220664101568,
  220055362560, 219441571776, 218822729216, 218198834880, 217569888768, 216935890880, 216296841216, 215652739776, 215003586560, 214349381568,
  213690124800, 213025816256, 212356455936, 211682043840, 211002579968, 210318064320, 209628496896, 208933877696, 208234206720, 207529483968,
  206819709440, 206104883136, 205385005056, 204660075200, 203930093568, 203195060160, 202454974976, 201709838016, 200959649280, 200204408768,
  199444116480, 198678772416, 197908376576, 197132928960, 196352429568, 195566878400, 194776275456, 193980620736, 193179914240, 192374155968,
  191563345920, 190747484096, 189926570496, 189100605120, 188269587968, 187433519040, 186592398336, 185746225856, 184895001600, 184038725568,
  183177397760, 182311018176, 181439586816, 180563103680, 179681568768, 178794982080, 177903343616, 177006653376, 176104911360, 175198117568,
  174286272000, 173369374656, 172447425536, 171520424640, 170588371968, 169651267520, 168709111296, 167761903296, 166809643520, 165852331968,
  164889968640, 163922553536, 162950086656, 161972568000, 160989997568, 160002375360, 159009701376, 158011975616, 157009198080, 156001368768,
  154988487680, 153970554816, 152947570176, 151919533760, 150886445568, 149848305600, 148805113856, 147756870336, 146703575040, 145645227968,
  144581829120, 143513378496, 142439876096, 141361321920, 140277715968, 139189058240, 138095348736, 136996587456, 135892774400, 134783909568,
  133669992960, 132551024576, 131427004416, 130297932480, 129163808768, 128024633280, 126880406016, 125731126976, 124576796160, 123417413568,
  122252979200, 121083493056, 119908955136, 118729365440, 117544723968, 116355030720, 115160285696, 113960488896, 112755640320, 111545739968,
  110330787840, 109110783936, 107885728256, 106655620800, 105420461568, 104180250560, 102934987776, 101684673216, 100429306880, 99168888768,
  97903418880, 96632897216, 95357323776, 94076698560, 92791021568, 91500292800, 90204512256, 88903679936, 87597795840, 86286859968,
  84970872320, 83649832896, 82323741696, 80992598720, 79656403968, 78315157440, 76968859136, 75617509056, 74261107200, 72899653568,
  71533148160, 70161590976, 68784982016, 67403321280, 66016608768, 64624844480, 63228028416, 61826160576, 60419240960, 59007269568,
  57590246400, 56168171456, 54741044736, 53308866240, 51871635968, 50429353920, 48982020096, 47529634496, 46072197120, 44609707968,
  43142167040, 41669574336, 40191929856, 38709233600, 37221485568, 35728685760, 34230834176, 32727930816, 31219975680, 29706968768,
  28188910080, 26665799616, 25137637376, 23604423360, 22066157568, 20522840000, 18974470656, 17421049536, 15862576640, 14299051968,
  12730475520, 11156847296, 9578167296, 7994435520, 6405651968, 4811816640, 3212929536, 1608990656, 0]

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
[0, 230057020, 459394571, 688012653, 915911265, 1143090407, 1369550078, 1595290276, 1820311001, 2044612250,
  2268194023, 2491056317, 2713199131, 2934622462, 3155326309, 3375310669, 3594575540, 3813120919, 4030946803, 4248053190,
  4464440077, 4680107461, 4895055339, 5109283707, 5322792563, 5535581904, 5747651726, 5959002026, 6169632800, 6379544046,
  6588735760, 6797207939, 7004960579, 7211993678, 7418307232, 7623901238, 7828775693, 8032930594, 8236365938, 8439081722,
  8641077944, 8842354601, 9042911691, 9242749211, 9441867160, 9640265535, 9837944334, 10034903556, 10231143200, 10426663264,
  10621463748, 10815544650, 11008905970, 11201547708, 11393469863, 11584672436, 11775155427, 11964918837, 12153962666, 12342286916,
  12529891588, 12716776684, 12902942206, 13088388156, 13273114537, 13457121352, 13640408603, 13822976295, 14004824430, 14185953013,
  14366362048, 14546051539, 14725021492, 14903271911, 15080802801, 15257614168, 15433706018, 15609078357, 15783731191, 15957664527,
  16130878372, 16303372732, 16475147614, 16646203026, 16816538975, 16986155469, 17155052515, 17323230121, 17490688296, 17657427047,
  17823446382, 17988746309, 18153326837, 18317187973, 18480329726, 18642752103, 18804455112, 18965438762, 19125703059, 19285248011,
  19444073625, 19602179908, 19759566867, 19916234508, 20072182837, 20227411859, 20381921579, 20535712001, 20688783129, 20841134966,
  20992767515, 21143680777, 21293874753, 21443349444, 21592104848, 21740140963, 21887457785, 22034055311, 22179933535, 22325092449,
  22469532045, 22613252312, 22756253239, 22898534812, 23040097016, 23180939834, 23321063249, 23460467242, 23599151794, 23737116884,
  23874362492, 24010888596, 24146695174, 24281782204, 24416149664, 24549797531, 24682725783, 24814934398, 24946423353, 25077192626,
  25207242196, 25336572042, 25465182143, 25593072479, 25720243030, 25846693779, 25972424707, 26097435797, 26221727034, 26345298402,
  26468149887, 26590281477, 26711693159, 26832384923, 26952356759, 27071608659, 27190140616, 27307952624, 27425044679, 27541416778,
  27657068919, 27772001102, 27886213327, 27999705598, 28112477918, 28224530293, 28335862730, 28446475238, 28556367827, 28665540509,
  28773993297, 28881726206, 28988739251, 29095032451, 29200605824, 29305459391, 29409593174, 29513007196, 29615701481, 29717676056,
  29818930947, 29919466183, 30019281793, 30118377808, 30216754260, 30314411181, 30411348604, 30507566564, 30603065096, 30697844237,
  30791904023, 30885244492, 30977865682, 31069767631, 31160950379, 31251413964, 31341158427, 31430183807, 31518490144, 31606077478,
  31692945849, 31779095297, 31864525861, 31949237580, 32033230492, 32116504635, 32199060046, 32280896762, 32362014817, 32442414246,
  32522095081, 32601057355, 32679301097, 32756826335, 32833633096, 32909721405, 32985091284, 33059742753, 33133675829, 33206890528,
  33279386862, 33351164840, 33422224469, 33492565750, 33562188683, 33631093263, 33699279481, 33766747323, 33833496772, 33899527805,
  33964840395, 34029434508, 34093310105, 34156467142, 34218905568, 34280625325, 34341626348, 34401908564, 34461471894, 34520316250,
  34578441534, 34635847641, 34692534454, 34748501847, 34803749683, 34858277813, 34912086075, 34965174295, 35017542284, 35069189839,
  35120116739, 35170322745, 35219807637, 35268571214, 35316613291, 35363933699, 35410532286, 35456408915, 35501563470, 35545995846,
  35589705952, 35632693712, 35674959064, 35716501959, 35757322362, 35797420251, 35836795616, 35875448458, 35913378792, 35950586642,
  35987072045, 36022835047, 36057875705, 36092194086, 36125790265, 36158664327, 36190816366, 36222246485, 36252954792, 36282941406,
  36312206451, 36340750059, 36368572368, 36395673523, 36422053675, 36447712979, 36472651596, 36496869692, 36520367437, 36543145005,
  36565202575, 36586540328, 36607158453, 36627057153, 36646236630, 36664697090, 36682438738, 36699461780, 36715766422, 36731352870,
  36746221330, 36760372011, 36773805121, 36786520866, 36798519449, 36809801071, 36820365930, 36830214220, 36839346133, 36847761857,
  36855461574, 36862445462, 36868713695, 36874266441, 36879103862, 36883226114, 36886633347, 36889325707, 36891303333, 36892566357,
  36893114900, 36892949077, 36892068991, 36890474738, 36888166402, 36885144058, 36881407769, 36876957586, 36871793549, 36865915686,
  36859324011, 36852018525, 36843999216, 36835266058, 36825819009, 36815658011, 36804782989, 36793193852, 36780890491, 36767872779,
  36754140571, 36739693700, 36724531980, 36708655204, 36692063143, 36674755546, 36656732137, 36637992615, 36618536656, 36598363907,
  36577473988, 36555866492, 36533540980, 36510496985, 36486734006, 36462251509, 36437048925, 36411125648, 36384481033, 36357114396,
  36329025010, 36300212103, 36270674859, 36240412412, 36209423845, 36177708187, 36145264410, 36112091424, 36078188076, 36043553143,
  36008185330, 35972083262, 35935245479, 35897670431, 35859356466, 35820301823, 35780504621, 35739962843, 35698674319, 35656636705,
  35613847446, 35570308666, 35526022532, 35480991092, 35435216232, 35388699886, 35341443949, 35293451000, 35244722257, 35195259547,
  35145064659, 35094139345, 35042485320, 34990104261, 34936997809, 34883167566, 34828615051, 34773341793, 34717349282, 34660638970,
  34603212272, 34545070565, 34486215140, 34426647298, 34366368301, 34305379373, 34243681700, 34181276379, 34118164518, 34054347186,
  33989825414, 33924600191, 33858672468, 33792043155, 33724713123, 33656683148, 33587954020, 33518526488, 33448401259, 33377578999,
  33306060332, 33233846514, 33160939319, 33087339112, 33013046328, 32938061244, 32862384091, 32786015175, 32708954637, 32631202572,
  32552759761, 32473626199, 32393801834, 32313286566, 32232080247, 32150182679, 32067593614, 31984312886, 31900340143, 31815674983,
  31730316949, 31644265670, 31557520579, 31470081054, 31381946561, 31293116361, 31203590101, 31113367070, 31022446344, 30930826937,
  30838507800, 30745487819, 30651765974, 30557341014, 30462211620, 30366376401, 30269833893, 30172582731, 30074621299, 29975947901,
  29876560762, 29776458286, 29675638667, 29574099608, 29471839143, 29368855116, 29265145104, 29160706901, 29055537854, 28949635604,
  28842997238, 28735620028, 28627501045, 28518637224, 28409025399, 28298662244, 28187544260, 28075667832, 27963029190, 27849624404,
  27735449393, 27620499857, 27504771500, 27388259632, 27270959355, 27152865550, 27033972863, 26914275688, 26793768154, 26672444102,
  26550297071, 26427320269, 26303506638, 26178848621, 26053338245, 25926967081, 25799726201, 25671606125, 25542596764, 25412687349,
  25281866383, 25150121448, 25017439138, 24883804902, 24749202843, 24613615475, 24477023357, 24339404645, 24200734428, 24060983010,
  23920755943, 23780061151, 23638885253, 23497209266, 23355041131, 23212377968, 23069310471, 22925664341, 22781519863, 22636874026,
  22491723776, 22346066019, 22199897616, 22053215386, 21906016102, 21758290590, 21610041436, 21461265273, 21311958683, 21162118200,
  21011740303, 20860815231, 20709345555, 20557327595, 20404757625, 20251631837, 20097939909, 19943684400, 19788861346, 19633466691,
  19477496327, 19320946079, 19163811703, 19006088884, 18847766307, 18688846445, 18529324760, 18369196634, 18208457366, 18047102175,
  17885213967, 17722861120, 17559862295, 17396227105, 17231935271, 17066981293, 16901374958, 16735095178, 16568136159, 16400587018,
  16232346563, 16063408613, 15893766892, 15723414963, 15552346270, 15380554135, 15208048856, 15034806271, 14860819258, 14686080501,
  14510600554, 14334353738, 14157332262, 13979546835, 13800970519, 13621652507, 13441545940, 13260622562, 13078873368, 12896289081,
  12712860204, 12528597847, 12343471098, 12157469677, 11970583042, 11782800314, 11594132803, 11404546496, 11214029537, 11022569737,
  10830188838, 10636857689, 10442510908, 10247189044, 10050865623, 9853503531, 9655128628, 9455680753, 9255195330, 9053597963,
  8850909854, 8647102211, 8442154211, 8236049945, 8028765139, 7820274315, 7610558577, 7399594290, 7187356954, 6973822845,
  6758959653, 6542763340, 6325178576, 6106173532, 5885714650, 5663766196, 5440289975, 5215246207, 4988591338, 4760279942,
  4530262680, 4298498105, 4064914355, 3829449630, 3592036902, 3352602650, 3111066184, 2867339078, 2621322771, 2372911703,
  2121974779, 1868371035, 1611938367, 1352487191, 1089794985, 823590089, 553540724, 279226425, 0]

private def eVec130 : List Nat :=
[0, 6749215, 13483823, 20203686, 26908664, 33598621, 40273420, 46932925, 53576999, 60205509,
  66818321, 73415300, 79996314, 86561231, 93109919, 99642249, 106158089, 112657311, 119139786, 125605386,
  132053983, 138485452, 144899667, 151296502, 157675832, 164037535, 170381487, 176707566, 183015651, 189305620,
  195577353, 201830732, 208065636, 214281949, 220479554, 226658333, 232818170, 238958952, 245080562, 251182889,
  257265819, 263329239, 269373040, 275397109, 281401336, 287385614, 293349833, 299293886, 305217666, 311121066,
  317003982, 322866307, 328707940, 334528776, 340328713, 346107649, 351865484, 357602116, 363317448, 369011380,
  374683814, 380334653, 385963801, 391571162, 397156642, 402720145, 408261580, 413780853, 419277872, 424752547,
  430204787, 435634503, 441041606, 446426008, 451787621, 457126360, 462442139, 467734872, 473004476, 478250867,
  483473962, 488673680, 493849940, 499002662, 504131764, 509237170, 514318801, 519376580, 524410429, 529420274,
  534406040, 539367652, 544305037, 549218122, 554106835, 558971105, 563810862, 568626036, 573416558, 578182361,
  582923376, 587639537, 592330779, 596997036, 601638244, 606254339, 610845258, 615410941, 619951324, 624466348,
  628955952, 633420079, 637858669, 642271664, 646659009, 651020647, 655356522, 659666580, 663950767, 668209031,
  672441318, 676647576, 680827756, 684981807, 689109679, 693211324, 697286694, 701335742, 705358420, 709354685,
  713324489, 717267791, 721184545, 725074710, 728938243, 732775104, 736585252, 740368648, 744125253, 747855029,
  751557939, 755233946, 758883015, 762505110, 766100199, 769668247, 773209223, 776723093, 780209828, 783669398,
  787101772, 790506923, 793884822, 797235442, 800558758, 803854744, 807123374, 810364626, 813578476, 816764902,
  819923882, 823055395, 826159421, 829235942, 832284937, 835306391, 838300286, 841266605, 844205333, 847116455,
  849999958, 852855829, 855684054, 858484623, 861257524, 864002747, 866720282, 869410122, 872072257, 874706682,
  877313388, 879892371, 882443625, 884967146, 887462931, 889930976, 892371279, 894783839, 897168655, 899525727,
  901855056, 904156642, 906430488, 908676597, 910894972, 913085616, 915248535, 917383735, 919491220, 921570998,
  923623077, 925647464, 927644168, 929613198, 931554565, 933468279, 935354351, 937212793, 939043618, 940846839,
  942622470, 944370525, 946091019, 947783968, 949449388, 951087296, 952697710, 954280646, 955836125, 957364165,
  958864786, 960338008, 961783853, 963202341, 964593495, 965957337, 967293892, 968603181, 969885230, 971140063,
  972367707, 973568185, 974741526, 975887756, 977006902, 978098992, 979164056, 980202121, 981213217, 982197375,
  983154624, 984084996, 984988522, 985865234, 986715164, 987538345, 988334812, 989104596, 989847733, 990564258,
  991254204, 991917609, 992554509, 993164940, 993748943, 994306556, 994837820, 995342777, 995821468, 996273938,
  996700230, 997100389, 997474462, 997822495, 998144536, 998440632, 998710834, 998955191, 999173754, 999366575,
  999533705, 999675197, 999791106, 999881486, 999946390, 999985876, 1000000000, 999988818, 999952388, 999890768,
  999804018, 999692196, 999555362, 999393577, 999206902, 998995398, 998759128, 998498155, 998212541, 997902349,
  997567646, 997208493, 996824958, 996417105, 995985000, 995528710, 995048301, 994543840, 994015395, 993463035,
  992886826, 992286839, 991663141, 991015803, 990344893, 989650483, 988932642, 988191441, 987426952, 986639244,
  985828390, 984994462, 984137532, 983257672, 982354954, 981429452, 980481238, 979510386, 978516969, 977501061,
  976462736, 975402068, 974319131, 973214000, 972086749, 970937453, 969766187, 968573027, 967358046, 966121322,
  964862929, 963582943, 962281439, 960958494, 959614184, 958248585, 956861772, 955453822, 954024812, 952574818,
  951103916, 949612183, 948099695, 946566530, 945012763, 943438473, 941843734, 940228626, 938593223, 936937603,
  935261843, 933566021, 931850211, 930114493, 928358942, 926583636, 924788652, 922974065, 921139954, 919286395,
  917413465, 915521241, 913609799, 911679217, 909729570, 907760936, 905773391, 903767011, 901741874, 899698055,
  897635631, 895554678, 893455273, 891337491, 889201408, 887047101, 884874645, 882684116, 880475590, 878249143,
  876004849, 873742846, 871463271, 869166259, 866851943, 864520457, 862171932, 859806501, 857424293, 855025437,
  852610061, 850178292, 847730256, 845266079, 842785884, 840289795, 837777935, 835250423, 832707381, 830148929,
  827575184, 824986265, 822382288, 819763369, 817129623, 814481164, 811818104, 809140558, 806448635, 803742447,
  801022103, 798287712, 795539382, 792777220, 790001333, 787211827, 784408806, 781592374, 778762634, 775919688,
  773063639, 770194587, 767312632, 764417873, 761510409, 758590337, 755657755, 752712758, 749755443, 746785904,
  743804234, 740810528, 737804878, 734787375, 731758112, 728717178, 725664663, 722600656, 719525246, 716438520,
  713340566, 710231470, 707111317, 703980192, 700838181, 697685366, 694521831, 691347658, 688162929, 684967726,
  681762129, 678546217, 675320070, 672083768, 668837387, 665581006, 662314701, 659038550, 655752626, 652457007,
  649151765, 645836976, 642512713, 639179048, 635836055, 632483804, 629122367, 625751814, 622372216, 618983643,
  615586163, 612179844, 608764756, 605340965, 601908538, 598467541, 595018041, 591560104, 588093793, 584619173,
  581136309, 577645263, 574146099, 570638879, 567123665, 563600518, 560069500, 556530671, 552984091, 549429819,
  545867916, 542298439, 538721448, 535136999, 531545150, 527945957, 524339479, 520725770, 517104886, 513476882,
  509841814, 506199735, 502550699, 498894760, 495231971, 491562385, 487886054, 484203029, 480513363, 476817107,
  473120851, 469424595, 465728339, 462032083, 458335827, 454639571, 450943315, 447247059, 443550803, 439854547,
  436158291, 432462035, 428765779, 425069523, 421373267, 417677011, 413980755, 410284499, 406588243, 402891987,
  399195731, 395499475, 391803219, 388106963, 384410707, 380714451, 377018195, 373321939, 369625683, 365929427,
  362233171, 358536915, 354840659, 351144403, 347448147, 343751891, 340055635, 336359379, 332663123, 328966867,
  325270611, 321574355, 317878099, 314181843, 310485587, 306789331, 303093074, 299396817, 295700560, 292004303,
  288308046, 284611789, 280915532, 277219275, 273523018, 269826761, 266130504, 262434247, 258737990, 255041733,
  251345476, 247649219, 243952962, 240256705, 236560448, 232864191, 229167934, 225471677, 221775420, 218079163,
  214382906, 210686649, 206990392, 203294135, 199597878, 195901621, 192205364, 188509107, 184812850, 181116593,
  177420336, 173724079, 170027822, 166331565, 162635308, 158939051, 155242794, 151546537, 147850280, 144154023,
  140457766, 136761509, 133065252, 129368995, 125672738, 121976481, 118280224, 114583967, 110887710, 107191453,
  103495196, 99798939, 96102682, 92406425, 88710168, 85013911, 81317654, 77621397, 73925140, 70228883,
  66532626, 62836369, 59140112, 55443855, 51747598, 48051341, 44355084, 40658827, 36962570, 33266313,
  29570056, 25873799, 22177542, 18481285, 14785028, 11088771, 7392514, 3696257, 0]

private def u130 : List Nat :=
[0, 230057021, 459394572, 688012654, 915911266, 1143090408, 1369550079, 1595290277, 1820311002, 2044612251,
  2268194024, 2491056318, 2713199132, 2934622463, 3155326310, 3375310670, 3594575541, 3813120920, 4030946804, 4248053191,
  4464440078, 4680107462, 4895055340, 5109283708, 5322792564, 5535581905, 5747651728, 5959002028, 6169632802, 6379544048,
  6588735762, 6797207941, 7004960581, 7211993680, 7418307234, 7623901240, 7828775695, 8032930596, 8236365940, 8439081724,
  8641077946, 8842354603, 9042911693, 9242749213, 9441867162, 9640265537, 9837944336, 10034903558, 10231143202, 10426663266,
  10621463750, 10815544652, 11008905972, 11201547711, 11393469866, 11584672439, 11775155430, 11964918840, 12153962669, 12342286919,
  12529891591, 12716776687, 12902942209, 13088388159, 13273114540, 13457121355, 13640408606, 13822976298, 14004824433, 14185953016,
  14366362051, 14546051542, 14725021495, 14903271914, 15080802804, 15257614171, 15433706021, 15609078360, 15783731194, 15957664530,
  16130878375, 16303372735, 16475147617, 16646203029, 16816538979, 16986155473, 17155052519, 17323230125, 17490688300, 17657427051,
  17823446386, 17988746313, 18153326841, 18317187977, 18480329730, 18642752107, 18804455116, 18965438766, 19125703063, 19285248015,
  19444073629, 19602179912, 19759566871, 19916234512, 20072182841, 20227411863, 20381921583, 20535712005, 20688783133, 20841134970,
  20992767519, 21143680781, 21293874757, 21443349448, 21592104852, 21740140967, 21887457789, 22034055315, 22179933539, 22325092454,
  22469532050, 22613252317, 22756253244, 22898534817, 23040097021, 23180939839, 23321063254, 23460467247, 23599151799, 23737116889,
  23874362497, 24010888601, 24146695179, 24281782209, 24416149669, 24549797536, 24682725788, 24814934403, 24946423358, 25077192631,
  25207242201, 25336572047, 25465182148, 25593072484, 25720243035, 25846693784, 25972424712, 26097435802, 26221727039, 26345298407,
  26468149892, 26590281482, 26711693164, 26832384928, 26952356764, 27071608664, 27190140621, 27307952629, 27425044684, 27541416783,
  27657068924, 27772001107, 27886213332, 27999705603, 28112477923, 28224530299, 28335862736, 28446475244, 28556367833, 28665540515,
  28773993303, 28881726212, 28988739257, 29095032457, 29200605830, 29305459397, 29409593180, 29513007202, 29615701487, 29717676062,
  29818930953, 29919466189, 30019281799, 30118377814, 30216754266, 30314411187, 30411348610, 30507566570, 30603065102, 30697844243,
  30791904029, 30885244498, 30977865688, 31069767637, 31160950385, 31251413970, 31341158433, 31430183813, 31518490150, 31606077484,
  31692945855, 31779095303, 31864525867, 31949237586, 32033230498, 32116504641, 32199060052, 32280896768, 32362014823, 32442414252,
  32522095087, 32601057361, 32679301103, 32756826341, 32833633102, 32909721411, 32985091290, 33059742759, 33133675835, 33206890534,
  33279386868, 33351164846, 33422224475, 33492565756, 33562188689, 33631093269, 33699279487, 33766747329, 33833496778, 33899527811,
  33964840401, 34029434514, 34093310111, 34156467148, 34218905574, 34280625331, 34341626354, 34401908570, 34461471900, 34520316256,
  34578441540, 34635847647, 34692534460, 34748501853, 34803749689, 34858277819, 34912086081, 34965174301, 35017542290, 35069189845,
  35120116745, 35170322751, 35219807643, 35268571220, 35316613297, 35363933705, 35410532292, 35456408921, 35501563476, 35545995852,
  35589705958, 35632693718, 35674959070, 35716501965, 35757322368, 35797420257, 35836795622, 35875448464, 35913378798, 35950586648,
  35987072051, 36022835053, 36057875711, 36092194092, 36125790271, 36158664333, 36190816372, 36222246491, 36252954798, 36282941412,
  36312206457, 36340750065, 36368572374, 36395673529, 36422053681, 36447712985, 36472651602, 36496869698, 36520367443, 36543145011,
  36565202581, 36586540334, 36607158459, 36627057159, 36646236636, 36664697096, 36682438744, 36699461786, 36715766428, 36731352876,
  36746221336, 36760372017, 36773805127, 36786520872, 36798519455, 36809801077, 36820365936, 36830214226, 36839346139, 36847761863,
  36855461580, 36862445468, 36868713701, 36874266447, 36879103868, 36883226120, 36886633353, 36889325713, 36891303339, 36892566363,
  36893114906, 36892949083, 36892068997, 36890474744, 36888166408, 36885144064, 36881407775, 36876957592, 36871793555, 36865915692,
  36859324017, 36852018531, 36843999222, 36835266064, 36825819015, 36815658017, 36804782995, 36793193858, 36780890497, 36767872785,
  36754140577, 36739693706, 36724531986, 36708655210, 36692063149, 36674755552, 36656732143, 36637992621, 36618536662, 36598363913,
  36577473994, 36555866498, 36533540986, 36510496991, 36486734012, 36462251515, 36437048931, 36411125654, 36384481039, 36357114402,
  36329025016, 36300212109, 36270674865, 36240412418, 36209423851, 36177708193, 36145264416, 36112091430, 36078188082, 36043553149,
  36008185336, 35972083268, 35935245485, 35897670437, 35859356472, 35820301829, 35780504627, 35739962849, 35698674325, 35656636711,
  35613847452, 35570308672, 35526022538, 35480991098, 35435216238, 35388699892, 35341443955, 35293451006, 35244722263, 35195259553,
  35145064665, 35094139351, 35042485326, 34990104267, 34936997815, 34883167572, 34828615057, 34773341799, 34717349287, 34660638975,
  34603212277, 34545070570, 34486215145, 34426647303, 34366368306, 34305379378, 34243681705, 34181276384, 34118164523, 34054347191,
  33989825419, 33924600196, 33858672473, 33792043160, 33724713128, 33656683153, 33587954025, 33518526493, 33448401264, 33377579004,
  33306060337, 33233846519, 33160939324, 33087339117, 33013046333, 32938061249, 32862384096, 32786015180, 32708954642, 32631202577,
  32552759766, 32473626204, 32393801839, 32313286571, 32232080252, 32150182684, 32067593619, 31984312891, 31900340148, 31815674988,
  31730316954, 31644265675, 31557520584, 31470081059, 31381946566, 31293116366, 31203590106, 31113367075, 31022446349, 30930826942,
  30838507805, 30745487824, 30651765979, 30557341019, 30462211625, 30366376405, 30269833897, 30172582735, 30074621303, 29975947905,
  29876560766, 29776458290, 29675638671, 29574099612, 29471839147, 29368855120, 29265145108, 29160706905, 29055537858, 28949635608,
  28842997242, 28735620032, 28627501049, 28518637228, 28409025403, 28298662248, 28187544264, 28075667836, 27963029194, 27849624408,
  27735449397, 27620499861, 27504771504, 27388259636, 27270959359, 27152865554, 27033972867, 26914275692, 26793768158, 26672444106,
  26550297075, 26427320273, 26303506642, 26178848625, 26053338249, 25926967085, 25799726205, 25671606129, 25542596768, 25412687353,
  25281866387, 25150121452, 25017439142, 24883804905, 24749202846, 24613615478, 24477023360, 24339404648, 24200734431, 24060983013,
  23920755946, 23780061154, 23638885256, 23497209269, 23355041134, 23212377971, 23069310474, 22925664344, 22781519866, 22636874029,
  22491723779, 22346066022, 22199897619, 22053215389, 21906016105, 21758290593, 21610041439, 21461265276, 21311958686, 21162118203,
  21011740306, 20860815234, 20709345558, 20557327598, 20404757628, 20251631840, 20097939912, 19943684403, 19788861349, 19633466694,
  19477496330, 19320946082, 19163811706, 19006088887, 18847766310, 18688846448, 18529324763, 18369196637, 18208457368, 18047102177,
  17885213969, 17722861122, 17559862297, 17396227107, 17231935273, 17066981295, 16901374960, 16735095180, 16568136161, 16400587020,
  16232346565, 16063408615, 15893766894, 15723414965, 15552346272, 15380554137, 15208048858, 15034806273, 14860819260, 14686080503,
  14510600556, 14334353740, 14157332264, 13979546837, 13800970521, 13621652509, 13441545942, 13260622564, 13078873370, 12896289083,
  12712860206, 12528597849, 12343471100, 12157469679, 11970583044, 11782800316, 11594132805, 11404546498, 11214029539, 11022569739,
  10830188840, 10636857691, 10442510910, 10247189045, 10050865624, 9853503532, 9655128629, 9455680754, 9255195331, 9053597964,
  8850909855, 8647102212, 8442154212, 8236049946, 8028765140, 7820274316, 7610558578, 7399594291, 7187356955, 6973822846,
  6758959654, 6542763341, 6325178577, 6106173533, 5885714651, 5663766197, 5440289976, 5215246208, 4988591339, 4760279943,
  4530262681, 4298498106, 4064914356, 3829449631, 3592036903, 3352602651, 3111066185, 2867339079, 2621322772, 2372911704,
  2121974780, 1868371036, 1611938368, 1352487192, 1089794986, 823590090, 553540725, 279226426, 0]

private def c170_out : List Nat :=
[0, 194330449, 388055413, 581174833, 773688651, 965596809, 1156899250, 1347595920, 1537686764, 1727171729,
  1916050762, 2104323813, 2291990831, 2479051767, 2665506573, 2851355203, 3036597610, 3221233750, 3405263579, 3588687055,
  3771504137, 3953714784, 4135318957, 4316316618, 4496707730, 4676492257, 4855670164, 5034241417, 5212205984, 5389563833,
  5566314934, 5742459257, 5917996773, 6092927456, 6267251279, 6440968217, 6614078245, 6786581340, 6958477480, 7129766643,
  7300448809, 7470523958, 7639992072, 7808853133, 7977107124, 8144754030, 8311793835, 8478226526, 8644052089, 8809270512,
  8973881784, 9137885893, 9301282829, 9464072584, 9626255148, 9787830513, 9948798672, 10109159619, 10268913347, 10428059850,
  10586599123, 10744531162, 10901855962, 11058573520, 11214683832, 11370186894, 11525082704, 11679371259, 11833052557, 11986126595,
  12138593371, 12290452883, 12441705129, 12592350106, 12742387813, 12891818247, 13040641405, 13188857285, 13336465884, 13483467198,
  13629861224, 13775647958, 13920827394, 14065399528, 14209364354, 14352721865, 14495472053, 14637614911, 14779150429, 14920078598,
  15060399406, 15200112841, 15339218890, 15477717538, 15615608769, 15752892566, 15889568910, 16025637780, 16161099154, 16295953008,
  16430199316, 16563838050, 16696869181, 16829292676, 16961108500, 17092316617, 17222916987, 17352909568, 17482294315, 17611071180,
  17739240113, 17866801059, 17993753961, 18120098758, 18245835385, 18370963774, 18495483852, 18619395542, 18742698763, 18865393429,
  18987479450, 19108956729, 19229825165, 19350084651, 19469735074, 19588776314, 19707208245, 19825030734, 19942243641, 20058846816,
  20174840102, 20290223332, 20404996348, 20519159003, 20632711160, 20745652695, 20857983493, 20969703447, 21080812460, 21191310441,
  21301197309, 21410472990, 21519137418, 21627190535, 21734632291, 21841462643, 21947681555, 22053288998, 22158284950, 22262669396,
  22366442328, 22469603743, 22572153646, 22674092046, 22775418960, 22876134410, 22976238424, 23075731036, 23174612287, 23272882222,
  23370540890, 23467588347, 23564024653, 23659849872, 23755064073, 23849667330, 23943659720, 24037041325, 24129812231, 24221972527,
  24313522307, 24404461667, 24494790707, 24584509532, 24673618249, 24762116968, 24850005801, 24937284864, 25023954278, 25110014163,
  25195464642, 25280305841, 25364537887, 25448160910, 25531175041, 25613580413, 25695377161, 25776565421, 25857145330, 25937117027,
  26016480651, 26095236343, 26173384244, 26250924495, 26327857239, 26404182618, 26479900775, 26555011853, 26629515995, 26703413343,
  26776704038, 26849388223, 26921466039, 26992937625, 27063803121, 27134062666, 27203716396, 27272764447, 27341206953, 27409044046,
  27476275857, 27542902515, 27608924150, 27674340894, 27739152878, 27803360229, 27866963072, 27929961526, 27992355710, 28054145737,
  28115331717, 28175913759, 28235891968, 28295266444, 28354037282, 28412204573, 28469768403, 28526728852, 28583085996, 28638839905,
  28693990644, 28748538271, 28802482840, 28855824397, 28908562982, 28960698630, 29012231367, 29063161216, 29113488193, 29163212305,
  29212333552, 29260851926, 29308767410, 29356079981, 29402789605, 29448896240, 29494399835, 29539300330, 29583597654, 29627291727,
  29670382458, 29712869747, 29754753482, 29796033542, 29836709792, 29876782086, 29916250266, 29955114160, 29993373586, 30031028345,
  30068078228, 30104523009, 30140362449, 30175596293, 30210224272, 30244246099, 30277661472, 30310470070, 30342671557, 30374265576,
  30405251753, 30435629694, 30465398984, 30494559189, 30523109851, 30551050491, 30578380606, 30605099669, 30631207126, 30656702397,
  30681584875, 30705853922, 30729508871, 30752549024, 30774973648, 30796781976, 30817973203, 30838546485, 30858500937, 30877835629,
  30896549584, 30914641775, 30932111122, 30948956485, 30965176663, 30980770384, 30995736301, 31010072983, 31023778904, 31036852429,
  31049291791, 31061098439, 31072273803, 31082819658, 31092737927, 31102029967, 31110697117, 31118740672, 31126161934, 31132962185,
  31139142689, 31144704692, 31149649396, 31153978009, 31157691721, 31160791703, 31163279108, 31165155043, 31166420570, 31167076786,
  31167124823, 31166565686, 31165400334, 31163629816, 31161255136, 31158277306, 31154697460, 31150516514, 31145735339, 31140354813,
  31134375854, 31127799302, 31120625978, 31112856684, 31104492202, 31095533295, 31085980737, 31075835282, 31065097633, 31053768475,
  31041848504, 31029338395, 31016238866, 31002550552, 30988273972, 30973409691, 30957958251, 30941920726, 30925297157, 30908088058,
  30890293922, 30871915222, 30852952408, 30833405911, 30813276139, 30792563480, 30771268264, 30749390836, 30726931519, 30703890613,
  30680268396, 30656065124, 30631280994, 30605916217, 30579970980, 30553445449, 30526339766, 30498654010, 30470388276, 30441542634,
  30412117131, 30382111789, 30351526605, 30320361551, 30288616574, 30256291554, 30223386388, 30189900945, 30155835069, 30121188576,
  30085961256, 30050153387, 30013765648, 29976797647, 29939249052, 29901119412, 29862408247, 29823115137, 29783239541, 29742780887,
  29701739129, 29660113629, 29617903714, 29575108678, 29531727782, 29487760253, 29443205283, 29398062129, 29352329910, 29306007709,
  29259094571, 29211589608, 29163491786, 29114800033, 29065513344, 29015630563, 28965150830, 28914073013, 28862395822, 28810117921,
  28757237926, 28703754407, 28649666007, 28594971195, 28539668388, 28483755952, 28427232196, 28370095507, 28312344081, 28253976054,
  28194989503, 28135382642, 28075153526, 28014299835, 27952819502, 27890710315, 27827969859, 27764595883, 27700585796, 27635937230,
  27570647394, 27504713638, 27438133157, 27370903041, 27303020302, 27234481828, 27165284375, 27095424606, 27024899064, 26953704169,
  26881836222, 26809291355, 26736065700, 26662155084, 26587555172, 26512261456, 26436269245, 26359573650, 26282169577, 26204051703,
  26125214471, 26045652064, 25965358456, 25884327231, 25802551649, 25720024612, 25636738632, 25552685787, 25467857681, 25382245385,
  25295839401, 25208629511, 25120604725, 25031753159, 24942061879, 24851516710, 24760101948, 24667800009, 24574590898, 24480450550,
  24385922402, 24291004712, 24195757320, 24100207472, 24004260747, 23907915342, 23811165168, 23714012650, 23616455929, 23518493125,
  23420122337, 23321337258, 23222140339, 23122529620, 23022503118, 22922058832, 22821190217, 22719890642, 22618167151, 22516026869,
  22413449186, 22310427243, 22206977588, 22103093328, 21998777003, 21894050303, 21788877452, 21683251306, 21577174356, 21470654031,
  21363678125, 21256244208, 21148349811, 21039992457, 20931169627, 20821883874, 20712132650, 20601908201, 20491207871, 20380034248,
  20268384643, 20156266976, 20043667866, 19930568325, 19816976293, 19702888886, 19588396796, 19473325720, 19357755941, 19241684445,
  19125108175, 19008024034, 18890428880, 18772319528, 18653692748, 18534539363, 18414861956, 18294657156, 18173921542, 18052651644,
  17930843938, 17808488659, 17685588375, 17562139401, 17438138008, 17313580384, 17188456202, 17062768018, 16936511863, 16809683678,
  16682279350, 16554294699, 16425725478, 16296567365, 16166809042, 16036452977, 15905494627, 15773929368, 15641752495, 15508959222,
  15375632449, 15241840548, 15107402176, 14972326939, 14836594553, 14700199511, 14563151594, 14425429708, 14287028053, 14148035739,
  14008351567, 13867969349, 13726882801, 13585085480, 13442570821, 13299332140, 13155379726, 13010689409, 12865254059, 12719066351,
  12572136831, 12424439809, 12275967486, 12126730561, 11976702086, 11825931243, 11674371163, 11521993579, 11368789475, 11214749561,
  11059864328, 10904144874, 10747560275, 10590100236, 10431754202, 10272511279, 10112382763, 9951334624, 9789354990, 9626431656,
  9462586346, 9297789891, 9131976890, 8965187871, 8797396340, 8628565162, 8458720172, 8287801187, 8115843606, 7942773007,
  7768610564, 7593327456, 7416902830, 7239320744, 7060556890, 6880585755, 6699388403, 6516941159, 6333219480, 6148199595,
  5961849145, 5774164040, 5585088892, 5394591811, 5202639173, 5009195172, 4814221536, 4617678400, 4419522116, 4219707156,
  4018184068, 3814911280, 3609816789, 3402838637, 3193909617, 2982956003, 2769896869, 2554643514, 2337097052, 2117151531,
  1894675379, 1669527035, 1441543628, 1210534550, 976275847, 738493711, 496852781, 250925429, 0]

private def c171_out : List Nat :=
[0, 191918255, 383238338, 573960220, 764083875, 953609275, 1142536395, 1330865210, 1518595695, 1705727827,
  1892261583, 2078196942, 2263533883, 2448272385, 2632412429, 2815953997, 2998897071, 3181241635, 3362987672, 3544135168,
  3724684108, 3904634479, 4083986268, 4262739463, 4440894054, 4618450031, 4795407384, 4971766105, 5147526186, 5322687620,
  5497250402, 5671214526, 5844579987, 6017346782, 6189514908, 6361084363, 6532055145, 6702427253, 6872200687, 7041375447,
  7209951535, 7377928953, 7545307703, 7712087788, 7878269212, 8043851980, 8208836097, 8373221568, 8537008399, 8700196597,
  8862786169, 9024777122, 9186169465, 9346963206, 9507158353, 9666754916, 9825752904, 9984152327, 10141953195, 10299155517,
  10455759305, 10611764568, 10767171317, 10921979563, 11076189316, 11229800587, 11382813386, 11535227723, 11687043609, 11838261054,
  11988880068, 12138900660, 12288322840, 12437146617, 12585371998, 12732998992, 12880027607, 13026457849, 13172289724, 13317523238,
  13462158395, 13606195199, 13749633653, 13892473760, 14034715520, 14176358933, 14317403999, 14457850714, 14597699075, 14736949077,
  14875600714, 15013653977, 15151108857, 15287965343, 15424223421, 15559883077, 15694944293, 15829407051, 15963271330, 16096537106,
  16229204354, 16361273045, 16492743149, 16623614632, 16753887458, 16883561589, 17012636981, 17141113590, 17268991367, 17396270260,
  17522950212, 17649031165, 17774513054, 17899395812, 18023679367, 18147363642, 18270448555, 18392934020, 18514819946, 18636106235,
  18756792784, 18876879485, 18996366221, 19115252871, 19233539305, 19351225387, 19468310971, 19584795904, 19700680022, 19815963171,
  19930645206, 20044725992, 20158205403, 20271083326, 20383359656, 20495034296, 20606107157, 20716578158, 20826447225, 20935714292,
  21044379301, 21152442201, 21259902947, 21366761501, 21473017834, 21578671921, 21683723745, 21788173294, 21892020563, 21995265553,
  22097908271, 22199948730, 22301386947, 22402222945, 22502456754, 22602088409, 22701117950, 22799545422, 22897370874, 22994594361,
  23091215941, 23187235677, 23282653636, 23377469890, 23471684513, 23565297583, 23658309183, 23750719399, 23842528320, 23933736038,
  24024342650, 24114348254, 24203752952, 24292556849, 24380760051, 24468362667, 24555364812, 24641766600, 24727568147, 24812769571,
  24897370992, 24981372532, 25064774314, 25147576464, 25229779107, 25311382370, 25392386382, 25472791272, 25552597171, 25631804209,
  25710412517, 25788422227, 25865833471, 25942646381, 26018861089, 26094477727, 26169496427, 26243917319, 26317740535, 26390966204,
  26463594455, 26535625417, 26607059217, 26677895981, 26748135834, 26817778898, 26886825295, 26955275144, 27023128563, 27090385668,
  27157046575, 27223111404, 27288580271, 27353453289, 27417730569, 27481412218, 27544498339, 27606989031, 27668884390, 27730184511,
  27790889484, 27850999394, 27910514323, 27969434346, 28027759534, 28085489953, 28142625664, 28199166721, 28255113175, 28310465068,
  28365222439, 28419385319, 28472953733, 28525927700, 28578307232, 28630092336, 28681283011, 28731879250, 28781881038, 28831288351,
  28880101157, 28928319416, 28975943080, 29022972091, 29069406383, 29115245879, 29160490494, 29205140132, 29249194687, 29292654043,
  29335518073, 29377786640, 29419459594, 29460536774, 29501018007, 29540903106, 29580191873, 29618884095, 29656979547, 29694477989,
  29731379167, 29767682812, 29803388638, 29838496346, 29873005618, 29906916120, 29940227501, 29972939391, 30005051401, 30036563123,
  30067474129, 30097783971, 30127492179, 30156598260, 30185101699, 30213001954, 30240298460, 30266990625, 30293077829, 30318559424,
  30343434731, 30367703039, 30391363606, 30414415654, 30436858367, 30458690892, 30479912333, 30500521752, 30520518163, 30539900532,
  30558667770, 30576818731, 30594352206, 30611266919, 30627561518, 30643234567, 30658284537, 30672709791, 30686508562, 30699682256,
  30712232260, 30724159944, 30735467019, 30746155345, 30756226220, 30765680923, 30774520691, 30782746767, 30790360375, 30797362723,
  30803755000, 30809538350, 30814713926, 30819282862, 30823246275, 30826605262, 30829360877, 30831514128, 30833066058, 30834017746,
  30834370145, 30834124161, 30833280793, 30831840992, 30829805720, 30827176059, 30823952876, 30820136991, 30815729233, 30810730472,
  30805141499, 30798963087, 30792195990, 30784840944, 30776898665, 30768369879, 30759255295, 30749555571, 30739271346, 30728403270,
  30716951974, 30704918132, 30692302334, 30679105058, 30665326824, 30650968132, 30636030010, 30620512461, 30604415957, 30587740949,
  30570487869, 30552657128, 30534249115, 30515264199, 30495702727, 30475564992, 30454851299, 30433561933, 30411697155, 30389257207,
  30366242306, 30342652613, 30318488302, 30293749525, 30268436410, 30242549064, 30216087531, 30189051871, 30161442120, 30133258290,
  30104500368, 30075168319, 30045262081, 30014781569, 29983726630, 29952097129, 29919892903, 29887113764, 29853759497, 29819829861,
  29785325101, 29750245860, 29714591717, 29678362310, 29641557160, 29604175759, 29566217658, 29527682289, 29488569052, 29448877873,
  29408608085, 29367758990, 29326329857, 29284319921, 29241728384, 29198554413, 29154797240, 29110455960, 29065529632, 29020017278,
  28973917987, 28927230703, 28879954330, 28832087843, 28783630063, 28734580106, 28684936821, 28634698896, 28583864975, 28532433656,
  28480403489, 28427773098, 28374540933, 28320705394, 28266264828, 28211217529, 28155561865, 28099296017, 28042418105, 27984926190,
  27926818471, 27868092987, 27808747406, 27748779646, 27688187484, 27626968491, 27565120404, 27502640621, 27439526762, 27375776027,
  27311385755, 27246353133, 27180675241, 27114349085, 27047371544, 26979739367, 26911449212, 26842497618, 26772880999, 26702595653,
  26631637709, 26560003296, 26487688241, 26414688208, 26340998692, 26266615003, 26191532255, 26115745358, 26039248996, 25962037619,
  25884105418, 25805446377, 25726054093, 25645921839, 25565042533, 25483408704, 25401012452, 25317845403, 25233898655, 25149162739,
  25063627470, 24977281896, 24890114176, 24802111424, 24713259520, 24623542825, 24532943829, 24441442626, 24349015263, 24256201831,
  24163000598, 24069409824, 23975489348, 23881266416, 23786646607, 23691628117, 23596204859, 23500379257, 23404149452, 23307513563,
  23210469691, 23113011528, 23015141525, 22916857721, 22818158135, 22719040764, 22619499064, 22519526405, 22419129829, 22318316463,
  22217065696, 22115370669, 22013247929, 21910690585, 21807701176, 21704301391, 21600455455, 21496156224, 21391406190, 21286212780,
  21180563789, 21074456787, 20967889306, 20860858868, 20753362953, 20645404116, 20536979807, 20428082273, 20318708858, 20208862150,
  20098539460, 19987748709, 19876476514, 19764703889, 19652438772, 19539678280, 19426513105, 19312768945, 19198526082, 19083781501,
  18968532147, 18852774921, 18736506682, 18619724245, 18502424381, 18384597911, 18266247420, 18147369536, 18027960838, 17908017855,
  17787537065, 17666508701, 17544935333, 17422813275, 17300138797, 17176908088, 17053110822, 16928749553, 16803820314, 16678319044,
  16552241631, 16425583896, 16298341590, 16170510393, 16042078986, 15913049837, 15783418403, 15653180060, 15522330103, 15390863745,
  15258863887, 15126398902, 14993287445, 14859539124, 14725133653, 14590065526, 14454344524, 14317949553, 14180874813, 14043209414,
  13904852157, 13765796854, 13626037222, 13485566816, 13344379073, 13202467308, 13059841810, 12916478409, 12772369974, 12627509181,
  12481906576, 12335536470, 12188391063, 12040481054, 11891779494, 11742335567, 11592102403, 11441051735, 11289174546, 11136461547,
  10982903230, 10828510692, 10673253009, 10517119886, 10360100768, 10202184761, 10043383160, 9883661937, 9723009219, 9561412800,
  9398894405, 9235424865, 9070938779, 8905476675, 8739012060, 8571507797, 8402989723, 8233397654, 8062766989, 7891023306,
  7718187779, 7544231587, 7369133876, 7192878705, 7015441766, 6836797546, 6656927109, 6475806780, 6293412017, 6109719048,
  5924695513, 5738337323, 5550589091, 5361418926, 5170793203, 4978676118, 4785029397, 4589813176, 4392983807, 4194495762,
  3994299590, 3792353718, 3588586142, 3382934906, 3175332802, 2965706104, 2753973886, 2540047447, 2323827900, 2105209294,
  1884060058, 1660238629, 1433582137, 1203899974, 970968187, 734512966, 494198951, 249598514, 0]

private def c172_m0 : List Nat :=
[0, 189835334, 379078516, 567729544, 755788416, 943255131, 1130129690, 1316412092, 1502102339, 1687200433,
  1871706376, 2055620172, 2238941825, 2421671339, 2603808719, 2785353972, 2966307104, 3146668123, 3326437037, 3505613854,
  3684198584, 3862191237, 4039591824, 4216400356, 4392616846, 4568241306, 4743273749, 4917714190, 5091562643, 5264819123,
  5437483646, 5609556228, 5781036887, 5951925640, 6122222504, 6291927499, 6461040644, 6629561958, 6797491461, 6964829174,
  7131575118, 7297729314, 7463291785, 7628262553, 7792641640, 7956429070, 8119624866, 8282229052, 8444241653, 8605662692,
  8766492194, 8926730184, 9086376687, 9245431729, 9403895334, 9561767528, 9719048336, 9875737783, 10031835895, 10187342697,
  10342258214, 10496582471, 10650315493, 10803457304, 10956007929, 11107967392, 11259335717, 11410112927, 11560299045, 11709894093,
  11858898093, 12007311067, 12155133035, 12302364017, 12449004032, 12595053099, 12740511235, 12885378457, 13029654780, 13173340219,
  13316434788, 13458938499, 13600851363, 13742173391, 13882904591, 14023044969, 14162594532, 14301553283, 14439921225, 14577698359,
  14714884683, 14851480195, 14987484889, 15122898758, 15257721793, 15391953982, 15525595311, 15658645764, 15791105322, 15922973964,
  16054251664, 16184938396, 16315034129, 16444538829, 16573452460, 16701774981, 16829506349, 16956646515, 17083195429, 17209153034,
  17334519271, 17459294076, 17583477379, 17707069107, 17830069181, 17952477517, 18074294025, 18195518610, 18316151170, 18436191597,
  18555639777, 18674495587, 18792758897, 18910429569, 19027507457, 19143992405, 19259884266, 19375182901, 19489888181, 19603999984,
  19717518198, 19830442724, 19942773470, 20054510350, 20165653288, 20276202214, 20386157066, 20495517787, 20604284330, 20712456652,
  20820034718, 20927018499, 21033407973, 21139203124, 21244403941, 21349010420, 21453022562, 21556440375, 21659263870, 21761493065,
  21863127983, 21964168652, 22064615105, 22164467380, 22263725522, 22362389577, 22460459598, 22557935642, 22654817769, 22751106043,
  22846800532, 22941901309, 23036408448, 23130322029, 23223642133, 23316368846, 23408502257, 23500042456, 23590989538, 23681343601,
  23771104745, 23860273071, 23948848684, 24036831690, 24124222201, 24211020327, 24297226181, 24382839877, 24467861530, 24552291259,
  24636129181, 24719375417, 24802030088, 24884093316, 24965565224, 25046445935, 25126735574, 25206434265, 25285542133, 25364059303,
  25441985900, 25519322049, 25596067875, 25672223502, 25747789054, 25822764655, 25897150427, 25970946493, 26044152973, 26116769987,
  26188797653, 26260236089, 26331085411, 26401345732, 26471017164, 26540099818, 26608593801, 26676499220, 26743816181, 26810544794,
  26876685165, 26942237397, 27007201590, 27071577841, 27135366242, 27198566882, 27261179846, 27323205218, 27384643077, 27445493497,
  27505756548, 27565432295, 27624520798, 27683022110, 27740936281, 27798263355, 27855003370, 27911156357, 27966722343, 28021701347,
  28076093383, 28129898458, 28183116571, 28235747718, 28287791887, 28339249058, 28390119203, 28440402287, 28490098266, 28539207089,
  28587728695, 28635663014, 28683009967, 28729769466, 28775941414, 28821525703, 28866522215, 28910930821, 28954751383, 28997983752,
  29040627766, 29082683252, 29124150025, 29165027887, 29205316628, 29245016024, 29284125837, 29322645816, 29360575696, 29397915196,
  29434664020, 29470821856, 29506388376, 29541363235, 29575746070, 29609536501, 29642734129, 29675338535, 29707349281, 29738765909,
  29769587938, 29799814866, 29829446167, 29858481292, 29886919665, 29914760685, 29942003724, 29968648124, 29994693198, 30020138228,
  30044982464, 30069225119, 30092865372, 30115902362, 30138335187, 30160162903, 30181384518, 30201998993, 30222005235, 30241402094,
  30260188357, 30278362746, 30295923906, 30312870401, 30329200701, 30344913171, 30360006046, 30374480693, 30388338462, 30401580685,
  30414208675, 30426224087, 30437628724, 30448423830, 30458610631, 30468190310, 30477164057, 30485533045, 30493298430, 30500461349,
  30507022895, 30512984171, 30518346261, 30523110231, 30527277130, 30530847961, 30533823685, 30536205297, 30537993829, 30539190185,
  30539795225, 30539809900, 30539235116, 30538071788, 30536320952, 30533983430, 30531059997, 30527551439, 30523458580, 30518782168,
  30513522933, 30507681586, 30501258821, 30494255311, 30486671741, 30478508778, 30469767038, 30460447120, 30450549634, 30440075171,
  30429024363, 30417397763, 30405195808, 30392418981, 30379067743, 30365143081, 30350644963, 30335573824, 30319930078, 30303714120,
  30286926323, 30269567041, 30251636608, 30233135335, 30214063480, 30194421314, 30174209086, 30153427024, 30132075335, 30110154204,
  30087663758, 30064604138, 30040975463, 30016777831, 29992011315, 29966675928, 29940771699, 29914298634, 29887256713, 29859645894,
  29831466111, 29802717273, 29773399265, 29743511906, 29713055031, 29682028449, 29650431945, 29618265276, 29585528173, 29552220851,
  29518343920, 29483896934, 29448879505, 29413291128, 29377131271, 29340399460, 29303095101, 29265217572, 29226766771, 29187742008,
  29148142562, 29107967679, 29067216573, 29025888423, 28983982374, 28941497637, 28898433286, 28854788359, 28810561858, 28765752851,
  28720360262, 28674382977, 28627819949, 28580669983, 28532932174, 28484605352, 28435688188, 28386179309, 28336077296, 28285380683,
  28234088076, 28182197911, 28129708572, 28076618392, 28022925649, 27968628698, 27913725705, 27858214778, 27802093965, 27745361451,
  27688015263, 27630053058, 27571472744, 27512272085, 27452448644, 27392000148, 27330923986, 27269217769, 27206878689, 27143904078,
  27080291115, 27016036875, 26951138356, 26885592434, 26819395854, 26752545269, 26685037215, 26616868105, 26548034234, 26478531732,
  26408356726, 26337505045, 26265972356, 26193754155, 26120845757, 26047242282, 25972938646, 25897929541, 25822209425, 25745772501,
  25668612764, 25590723825, 25512098971, 25432731140, 25352612880, 25271736312, 25190093088, 25107674333, 25024470609, 24940471766,
  24855666891, 24770044187, 24683590818, 24596292720, 24508134319, 24419098182, 24329164492, 24238309408, 24147069959, 24055444441,
  23963431122, 23871028262, 23778295700, 23685260681, 23591828785, 23497998209, 23403762864, 23309125175, 23214083283, 23118635308,
  23022779349, 22926509099, 22829827009, 22732731119, 22635219446, 22537289989, 22438936203, 22340151457, 22240942795, 22141317343,
  22041254489, 21940747375, 21839812549, 21738443118, 21636641622, 21534429751, 21431771729, 21328660412, 21225098291, 21121092795,
  21016631718, 20911712630, 20806333062, 20700490537, 20594182536, 20487411612, 20380175217, 20272465597, 20164280096, 20055621302,
  19946486526, 19836883689, 19726799408, 19616214696, 19505137493, 19393564915, 19281587654, 19169031407, 19055976457, 18942419790,
  18828358349, 18713789037, 18598708712, 18483114189, 18367002238, 18250363682, 18133201104, 18015511133, 17897290348, 17778535279,
  17659242402, 17539401952, 17419016497, 17298082352, 17176595788, 17054552993, 16931943640, 16808770285, 16685028959, 16560715603,
  16435826104, 16310356282, 16184301890, 16057658606, 15930415112, 15802573876, 15674130355, 15545079925, 15415417881, 15285139437,
  15154327493, 15023050422, 14891126879, 14758566471, 14625348914, 14491468701, 14356935613, 14221728556, 14085841730, 13949364245,
  13812194902, 13674327513, 13535755794, 13396473302, 13256473472, 13115749620, 12974312035, 12832136547, 12689216026, 12545543147,
  12401128456, 12255946263, 12109988769, 11963266673, 11815753027, 11667497013, 11518451762, 11368589007, 11217899732, 11066374647,
  10914004244, 10760799620, 10606729850, 10451784640, 10295953435, 10139225341, 9981611654, 9823078344, 9663613539, 9503205034,
  9341874553, 9179592927, 9016294755, 8852020565, 8686743863, 8520427514, 8353097353, 8184693197, 8015250445, 7844694675,
  7673047061, 7500278782, 7326368985, 7151301728, 6975052703, 6797596397, 6618913874, 6438981459, 6257774609, 6075269554,
  5891433933, 5706263657, 5519703338, 5331721086, 5142283277, 4951354105, 4758895298, 4564866991, 4369225536, 4171925405,
  3972917146, 3772159187, 3569579525, 3365116202, 3158702011, 2950263226, 2739718921, 2526980395, 2311948762, 2094518070,
  1874556747, 1651923232, 1426454654, 1197960405, 966216531, 730949224, 491823123, 248410600, 0]

private def c172_out : List Nat :=
[0, 189826002, 379059879, 567701629, 755751251, 943208744, 1130074108, 1316347343, 1502028451, 1687117434,
  1871614295, 2055519037, 2238831664, 2421552182, 2603680595, 2785216910, 2966161133, 3146513272, 3326273336, 3505441333,
  3684017273, 3862001166, 4039393023, 4216192855, 4392400675, 4568016496, 4743040331, 4917472194, 5091312100, 5264560064,
  5437216103, 5609280232, 5780752469, 5951632832, 6121921338, 6291618007, 6460722857, 6629235909, 6797157182, 6964486697,
  7131224476, 7297370540, 7462924911, 7627887612, 7792258665, 7956038094, 8119225922, 8281822174, 8443826873, 8605240044,
  8766061712, 8926291902, 9085930639, 9244977948, 9403433854, 9561298383, 9718571560, 9875253411, 10031343961, 10186843235,
  10341751259, 10496068058, 10649793656, 10802928079, 10955471351, 11107423496, 11258784538, 11409554500, 11559733405, 11709321276,
  11858318134, 12006724001, 12154538898, 12301762845, 12448395861, 12594437964, 12739889172, 12884749502, 13029018970, 13172697590,
  13315785376, 13458282340, 13600188494, 13741503848, 13882228410, 14022362188, 14161905187, 14300857411, 14439218863, 14576989543,
  14714169451, 14850758583, 14986756934, 15122164498, 15256981265, 15391207223, 15524842359, 15657886656, 15790340095, 15922202655,
  16053474311, 16184155036, 16314244800, 16443743569, 16572651306, 16700967972, 16828693522, 16955827908, 17082371079, 17208322980,
  17333683551, 17458452727, 17582630440, 17706216616, 17829211176, 17951614036, 18073425107, 18194644293, 18315271492, 18435306597,
  18554749492, 18673600056, 18791858159, 18909523662, 19026596420, 19143076276, 19258963084, 19374256704, 19488957007, 19603063872,
  19716577187, 19829496853, 19941822777, 20053554875, 20164693069, 20275237290, 20385187475, 20494543568, 20603305521, 20711473293,
  20819046847, 20926026156, 21032411196, 21138201952, 21243398413, 21348000575, 21452008438, 21555422011, 21658241305, 21760466338,
  21862097132, 21963133716, 22063576123, 22163424391, 22262678564, 22361338689, 22459404819, 22556877010, 22653755323, 22750039822,
  22845730575, 22940827654, 23035331134, 23129241094, 23222557616, 23315280786, 23407410691, 23498947424, 23589891078, 23680241751,
  23769999543, 23859164556, 23947736894, 24035716664, 24123103977, 24209898943, 24296101675, 24381712287, 24466730895, 24551157616,
  24634992570, 24718235875, 24800887654, 24882948027, 24964417118, 25045295050, 25125581948, 25205277935, 25284383137, 25362897679,
  25440821685, 25518155281, 25594898591, 25671051740, 25746614852, 25821588050, 25895971457, 25969765194, 26042969383, 26115584143,
  26187609593, 26259045850, 26329893029, 26400151244, 26469820608, 26538901230, 26607393218, 26675296679, 26742611719, 26809338447,
  26875476970, 26941027390, 27005989808, 27070364320, 27134151019, 27197349993, 27259961328, 27321985106, 27383421407, 27444270306,
  27504531872, 27564206170, 27623293259, 27681793193, 27739706022, 27797031790, 27853770534, 27909922286, 27965487072, 28020464912,
  28074855819, 28128659800, 28181876855, 28234506978, 28286550158, 28338006375, 28388875602, 28439157802, 28488852932, 28537960940,
  28586481766, 28634415340, 28681761582, 28728520405, 28774691711, 28820275392, 28865271330, 28909679397, 28953499454, 28996731351,
  29039374928, 29081430010, 29122896413, 29163773939, 29204062377, 29243761503, 29282871080, 29321390857, 29359320567, 29396659930,
  29433408650, 29469566416, 29505132899, 29540107754, 29574490618, 29608281111, 29641478833, 29674083366, 29706094271, 29737511090,
  29768333343, 29798560527, 29828192117, 29857227562, 29885666287, 29913507692, 29940751147, 29967395995, 29993441549, 30018887091,
  30043731869, 30067975098, 30091615956, 30114653582, 30137087075, 30158915490, 30180137835, 30200753071, 30220760105, 30240157786,
  30258944903, 30277120176, 30294682251, 30311629691, 30327960967, 30343674443, 30358768353, 30373244066, 30387102930, 30400346278,
  30412975423, 30424992020, 30436397871, 30447194220, 30457382292, 30466963271, 30475938347, 30484308692, 30492075462, 30499239793,
  30505802780, 30511765524, 30517129110, 30521894603, 30526063052, 30529635461, 30532612790, 30534996034, 30536786223, 30537984263,
  30538591013, 30538607425, 30538034404, 30536872865, 30535123843, 30532788160, 30529866592, 30526359924, 30522268980, 30517594508,
  30512337238, 30506497881, 30500077130, 30493075658, 30485494151, 30477333274, 30468593645, 30459275862, 30449380534, 30438908252,
  30427859649, 30416235277, 30404035574, 30391261021, 30377912080, 30363989738, 30349493963, 30334425189, 30318783830, 30302570281,
  30285784915, 30268428087, 30250500129, 30232001353, 30212932016, 30193292389, 30173082722, 30152303242, 30130954156, 30109035649,
  30086547848, 30063490894, 30039864906, 30015669980, 29990906191, 29965573552, 29939672091, 29913201813, 29886162699, 29858554707,
  29830377770, 29801631798, 29772316675, 29742432220, 29711978269, 29680954630, 29649361088, 29617197399, 29584463295, 29551158991,
  29517285097, 29482841166, 29447826810, 29412241525, 29376084777, 29339356093, 29302054880, 29264180514, 29225732894, 29186711330,
  29147115100, 29106943451, 29066195595, 29024870712, 28982967948, 28940486512, 28897425479, 28853783887, 28809560738, 28764755099,
  28719365895, 28673392011, 28626832401, 28579685868, 28531951509, 28483628153, 28434714471, 28385209090, 28335110590, 28284417506,
  28233128444, 28181241839, 28128756076, 28075669487, 28021980350, 27967687020, 27912787663, 27857280387, 27801163240, 27744434407,
  27687091914, 27629133419, 27570556829, 27511359909, 27451540221, 27391095492, 27330023111, 27268320689, 27205985418, 27143014630,
  27079405504, 27015155114, 26950260460, 26884718416, 26818525727, 26751679047, 26684174911, 26616009732, 26547179806, 26477681262,
  26407510227, 26336662530, 26265133837, 26192919646, 26120015271, 26046415831, 25972116243, 25897111198, 25821395155, 25744962316,
  25667806676, 25589921846, 25511301114, 25431937417, 25351823302, 25270950892, 25189311838, 25106897265, 25023697734, 24939703096,
  24854902437, 24769283961, 24682834831, 24595540984, 24507386846, 24418354983, 24328425578, 24237574790, 24146339637, 24054718415,
  23962709392, 23870310828, 23777582562, 23684551839, 23591124239, 23497297959, 23403066910, 23308433518, 23213395923, 23117952244,
  23022100581, 22925834627, 22829156833, 22732065239, 22634557862, 22536632701, 22438283211, 22339502761, 22240298395, 22140677239,
  22040618681, 21940115863, 21839185333, 21737820198, 21636022998, 21533815423, 21431161697, 21328054676, 21224496851, 21120495651,
  21016038870, 20911124078, 20805748806, 20699910577, 20593606872, 20486840244, 20379608145, 20271902821, 20163721616, 20055067118,
  19945936638, 19836338097, 19726258112, 19615677696, 19504604789, 19393036507, 19281063542, 19168511591, 19055460937, 18941908566,
  18827851421, 18713286405, 18598210376, 18482620149, 18366512494, 18249878234, 18132719952, 18015034277, 17896817788, 17778067015,
  17658778434, 17538942280, 17418561121, 17297631272, 17176149004, 17054110505, 16931505448, 16808336389, 16684599359, 16560290299,
  16435405096, 16309939570, 16183889474, 16057250486, 15930011288, 15802174348, 15673735123, 15544688989, 15415031241, 15284757093,
  15153949445, 15022676670, 14890757423, 14758201311, 14624988050, 14491112133, 14356583341, 14221380580, 14085498050, 13949024861,
  13811859814, 13673996721, 13535429298, 13396151102, 13256155568, 13115436012, 12974002723, 12831831531, 12688915306, 12545246723,
  12400836328, 12255658431, 12109705233, 11962987433, 11815478083, 11667226365, 11518185410, 11368326951, 11217641972, 11066121183,
  10913755076, 10760554748, 10606489274, 10451548360, 10295721451, 10138997653, 9981388262, 9822859248, 9663398739, 9502994530,
  9341668345, 9179391015, 9016097139, 8851827245, 8686554839, 8520242786, 8352916921, 8184517061, 8015078605, 7844527131,
  7672883813, 7500119830, 7326214329, 7151151368, 6974906639, 6797454629, 6618776402, 6438848283, 6257645729, 6075144970,
  5891313645, 5706147665, 5519591642, 5331613686, 5142180173, 4951255297, 4758800786, 4564776775, 4369139616, 4171843781,
  3972839818, 3772086155, 3569510789, 3365051762, 3158641867, 2950207378, 2739667369, 2526933139, 2311905802, 2094479406,
  1874522379, 1651893160, 1426428878, 1197938925, 966199347, 730936336, 491814531, 248406304, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 638 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 508 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 104880225 105693250 1000000 tailC_130_1024 508 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 359759678778 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    359759678778 * 813025 ^ 120 ≤ 6 * 1000000 ^ 120 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 6 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 638, (runPrimalTours 638 130 1024 120 (gsInitList180 638)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 638) (b := 130) (epsP := 1024) (s_sub_b := 508) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 104880225) (bp := 105693250) (p := 813025) (q := 1000000)
    (D := 1000000000) (A := 359759678778) (B := 6) (t := 120)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 638 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 468) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 638 171 44000 3 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 467) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 638 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 466) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 638 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 466) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 638 172 44000 17 c171_out = c172_out := by
  have ha0 : runPrimalTours 638 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 638 172 44000 17 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 638 172 44000 t c171_out) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 638 172 44000 14 3 c171_out).trans
        ((congrArg (runPrimalTours 638 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 638 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 638 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 189822901 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 638 W14_D_FIN W14_EPS_172 (runCone 638 w14OuterCone c172_out) = 189822901 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 189822901 D24 (2863353 * 2863353) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 638 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 638 638 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 638 638 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 638, (gsSchedUQ24_180 638 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 638 w14OuterStages = (runPrimalTours 638 172 W14_EPS_172 17 (runPrimalTours 638 171 W14_EPS_172 3 (runPrimalTours 638 170 W14_EPS_172 8 (runPrimalTours 638 130 W14_EPS_PRE 120 (gsInitList180 638))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 638 w14OuterStages = (runPrimalTours 638 172 44000 17 (runPrimalTours 638 171 44000 3 (runPrimalTours 638 170 44000 8 (runPrimalTours 638 130 1024 120 (gsInitList180 638))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 638, (runPrimalTours 638 170 44000 8 (runPrimalTours 638 130 1024 120 (gsInitList180 638))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 638, (runPrimalTours 638 171 44000 3 (runPrimalTours 638 170 44000 8 (runPrimalTours 638 130 1024 120 (gsInitList180 638)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 638 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 638) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 638) (le_refl 638)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 638) (le_refl 638)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 189822901 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 638 W14_D_FIN W14_EPS_172
            (runCone 638 w14OuterCone (gsSchedUQ24_180 638 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 638 W14_D_FIN W14_EPS_172 (runCone 638 w14OuterCone c172_out) := hmono_n
      _ = 189822901 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((189822901 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((2863353 * 2863353 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
