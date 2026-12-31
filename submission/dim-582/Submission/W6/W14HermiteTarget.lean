import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 582` Hermite Multiplier (`gamma = 1753908 / 10000 = 175.390800`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 170x8 -> 171x1 -> 172x21` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `173376302` (`gamma_exact = 175.390768 <= 175.390800`).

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
def W14_GAMMA_NUM : Nat := 1753908
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 170 8 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 21 W14_EPS_172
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
[0, 1467540928, 2930030080, 4387467456, 5839853056, 7287186880, 8729468928, 10166699200, 11598877696, 13026004416,
  14448079360, 15865102528, 17277073920, 18683993536, 20085861376, 21482677440, 22874441728, 24261154240, 25642814976, 27019423936,
  28390981120, 29757486528, 31118940160, 32475342016, 33826692096, 35172990400, 36514236928, 37850431680, 39181574656, 40507665856,
  41828705280, 43144692928, 44455628800, 45761512896, 47062345216, 48358125760, 49648854528, 50934531520, 52215156736, 53490730176,
  54761251840, 56026721728, 57287139840, 58542506176, 59792820736, 61038083520, 62278294528, 63513453760, 64743561216, 65968616896,
  67188620800, 68403572928, 69613473280, 70818321856, 72018118656, 73212863680, 74402556928, 75587198400, 76766788096, 77941326016,
  79110812160, 80275246528, 81434629120, 82588959936, 83738238976, 84882466240, 86021641728, 87155765440, 88284837376, 89408857536,
  90527825920, 91641742528, 92750607360, 93854420416, 94953181696, 96046891200, 97135548928, 98219154880, 99297709056, 100371211456,
  101439662080, 102503060928, 103561408000, 104614703296, 105662946816, 106706138560, 107744278528, 108777366720, 109805403136, 110828387776,
  111846320640, 112859201728, 113867031040, 114869808576, 115867534336, 116860208320, 117847830528, 118830400960, 119807919616, 120780386496,
  121747801600, 122710164928, 123667476480, 124619736256, 125566944256, 126509100480, 127446204928, 128378257600, 129305258496, 130227207616,
  131144104960, 132055950528, 132962744320, 133864486336, 134761176576, 135652815040, 136539401728, 137420936640, 138297419776, 139168851136,
  140035230720, 140896558528, 141752834560, 142604058816, 143450231296, 144291352000, 145127420928, 145958438080, 146784403456, 147605317056,
  148421178880, 149231988928, 150037747200, 150838453696, 151634108416, 152424711360, 153210262528, 153990761920, 154766209536, 155536605376,
  156301949440, 157062241728, 157817482240, 158567670976, 159312807936, 160052893120, 160787926528, 161517908160, 162242838016, 162962716096,
  163677542400, 164387316928, 165092039680, 165791710656, 166486329856, 167175897280, 167860412928, 168539876800, 169214288896, 169883649216,
  170547957760, 171207214528, 171861419520, 172510572736, 173154674176, 173793723840, 174427721728, 175056667840, 175680562176, 176299404736,
  176913195520, 177521934528, 178125621760, 178724257216, 179317840896, 179906372800, 180489852928, 181068281280, 181641657856, 182209982656,
  182773255680, 183331476928, 183884646400, 184432764096, 184975830016, 185513844160, 186046806528, 186574717120, 187097575936, 187615382976,
  188128138240, 188635841728, 189138493440, 189636093376, 190128641536, 190616137920, 191098582528, 191575975360, 192048316416, 192515605696,
  192977843200, 193435028928, 193887162880, 194334245056, 194776275456, 195213254080, 195645180928, 196072056000, 196493879296, 196910650816,
  197322370560, 197729038528, 198130654720, 198527219136, 198918731776, 199305192640, 199686601728, 200062959040, 200434264576, 200800518336,
  201161720320, 201517870528, 201868968960, 202215015616, 202556010496, 202891953600, 203222844928, 203548684480, 203869472256, 204185208256,
  204495892480, 204801524928, 205102105600, 205397634496, 205688111616, 205973536960, 206253910528, 206529232320, 206799502336, 207064720576,
  207324887040, 207580001728, 207830064640, 208075075776, 208315035136, 208549942720, 208779798528, 209004602560, 209224354816, 209439055296,
  209648704000, 209853300928, 210052846080, 210247339456, 210436781056, 210621170880, 210800508928, 210974795200, 211144029696, 211308212416,
  211467343360, 211621422528, 211770449920, 211914425536, 212053349376, 212187221440, 212316041728, 212439810240, 212558526976, 212672191936,
  212780805120, 212884366528, 212982876160, 213076334016, 213164740096, 213248094400, 213326396928, 213399647680, 213467846656, 213530993856,
  213589089280, 213642132928, 213690124800, 213733064896, 213770953216, 213803789760, 213831574528, 213854307520, 213871988736, 213884618176,
  213892195840, 213894721728, 213892195840, 213884618176, 213871988736, 213854307520, 213831574528, 213803789760, 213770953216, 213733064896,
  213690124800, 213642132928, 213589089280, 213530993856, 213467846656, 213399647680, 213326396928, 213248094400, 213164740096, 213076334016,
  212982876160, 212884366528, 212780805120, 212672191936, 212558526976, 212439810240, 212316041728, 212187221440, 212053349376, 211914425536,
  211770449920, 211621422528, 211467343360, 211308212416, 211144029696, 210974795200, 210800508928, 210621170880, 210436781056, 210247339456,
  210052846080, 209853300928, 209648704000, 209439055296, 209224354816, 209004602560, 208779798528, 208549942720, 208315035136, 208075075776,
  207830064640, 207580001728, 207324887040, 207064720576, 206799502336, 206529232320, 206253910528, 205973536960, 205688111616, 205397634496,
  205102105600, 204801524928, 204495892480, 204185208256, 203869472256, 203548684480, 203222844928, 202891953600, 202556010496, 202215015616,
  201868968960, 201517870528, 201161720320, 200800518336, 200434264576, 200062959040, 199686601728, 199305192640, 198918731776, 198527219136,
  198130654720, 197729038528, 197322370560, 196910650816, 196493879296, 196072056000, 195645180928, 195213254080, 194776275456, 194334245056,
  193887162880, 193435028928, 192977843200, 192515605696, 192048316416, 191575975360, 191098582528, 190616137920, 190128641536, 189636093376,
  189138493440, 188635841728, 188128138240, 187615382976, 187097575936, 186574717120, 186046806528, 185513844160, 184975830016, 184432764096,
  183884646400, 183331476928, 182773255680, 182209982656, 181641657856, 181068281280, 180489852928, 179906372800, 179317840896, 178724257216,
  178125621760, 177521934528, 176913195520, 176299404736, 175680562176, 175056667840, 174427721728, 173793723840, 173154674176, 172510572736,
  171861419520, 171207214528, 170547957760, 169883649216, 169214288896, 168539876800, 167860412928, 167175897280, 166486329856, 165791710656,
  165092039680, 164387316928, 163677542400, 162962716096, 162242838016, 161517908160, 160787926528, 160052893120, 159312807936, 158567670976,
  157817482240, 157062241728, 156301949440, 155536605376, 154766209536, 153990761920, 153210262528, 152424711360, 151634108416, 150838453696,
  150037747200, 149231988928, 148421178880, 147605317056, 146784403456, 145958438080, 145127420928, 144291352000, 143450231296, 142604058816,
  141752834560, 140896558528, 140035230720, 139168851136, 138297419776, 137420936640, 136539401728, 135652815040, 134761176576, 133864486336,
  132962744320, 132055950528, 131144104960, 130227207616, 129305258496, 128378257600, 127446204928, 126509100480, 125566944256, 124619736256,
  123667476480, 122710164928, 121747801600, 120780386496, 119807919616, 118830400960, 117847830528, 116860208320, 115867534336, 114869808576,
  113867031040, 112859201728, 111846320640, 110828387776, 109805403136, 108777366720, 107744278528, 106706138560, 105662946816, 104614703296,
  103561408000, 102503060928, 101439662080, 100371211456, 99297709056, 98219154880, 97135548928, 96046891200, 94953181696, 93854420416,
  92750607360, 91641742528, 90527825920, 89408857536, 88284837376, 87155765440, 86021641728, 84882466240, 83738238976, 82588959936,
  81434629120, 80275246528, 79110812160, 77941326016, 76766788096, 75587198400, 74402556928, 73212863680, 72018118656, 70818321856,
  69613473280, 68403572928, 67188620800, 65968616896, 64743561216, 63513453760, 62278294528, 61038083520, 59792820736, 58542506176,
  57287139840, 56026721728, 54761251840, 53490730176, 52215156736, 50934531520, 49648854528, 48358125760, 47062345216, 45761512896,
  44455628800, 43144692928, 41828705280, 40507665856, 39181574656, 37850431680, 36514236928, 35172990400, 33826692096, 32475342016,
  31118940160, 29757486528, 28390981120, 27019423936, 25642814976, 24261154240, 22874441728, 21482677440, 20085861376, 18683993536,
  17277073920, 15865102528, 14448079360, 13026004416, 11598877696, 10166699200, 8729468928, 7287186880, 5839853056, 4387467456,
  2930030080, 1467540928, 0]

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
[0, 209995635, 419271690, 627828166, 835665064, 1042782386, 1249180134, 1454858310, 1659816917, 1864055957,
  2067575434, 2270375351, 2472455712, 2673816521, 2874457782, 3074379499, 3273581677, 3472064322, 3669827438, 3866871031,
  4063195107, 4258799672, 4453684732, 4647850294, 4841296364, 5034022950, 5226030058, 5417317696, 5607885871, 5797734591,
  5986863863, 6175273695, 6362964095, 6549935072, 6736186633, 6921718786, 7106531539, 7290624901, 7473998879, 7656653482,
  7838588717, 8019804592, 8200301115, 8380078293, 8559136133, 8737474642, 8915093827, 9091993694, 9268174248, 9443635495,
  9618377440, 9792400088, 9965703442, 10138287505, 10310152280, 10481297768, 10651723970, 10821430886, 10990418515, 11158686855,
  11326235903, 11493065655, 11659176104, 11824567244, 11989239066, 12153191559, 12316424712, 12478938511, 12640732940, 12801807984,
  12962163625, 13121799844, 13280716622, 13438913938, 13596391772, 13753150102, 13909188906, 14064508162, 14219107848, 14372987941,
  14526148419, 14678589259, 14830310440, 14981311939, 15131593735, 15281155806, 15429998132, 15578120693, 15725523470, 15872206444,
  16018169598, 16163412914, 16307936376, 16451739970, 16594823681, 16737187496, 16878831404, 17019755394, 17159959456, 17299443582,
  17438207765, 17576251999, 17713576280, 17850180604, 17986064971, 18121229379, 18255673830, 18389398327, 18522402873, 18654687474,
  18786252137, 18917096871, 19047221686, 19176626594, 19305311608, 19433276742, 19560522013, 19687047438, 19812853037, 19937938830,
  20062304839, 20185951087, 20308877598, 20431084399, 20552571516, 20673338978, 20793386814, 20912715055, 21031323732, 21149212878,
  21266382527, 21382832713, 21498563471, 21613574838, 21727866850, 21841439545, 21954292960, 22066427135, 22177842108, 22288537919,
  22398514608, 22507772214, 22616310777, 22724130337, 22831230934, 22937612608, 23043275398, 23148219342, 23252444480, 23355950849,
  23458738486, 23560807427, 23662157708, 23762789363, 23862702424, 23961896923, 24060372890, 24158130354, 24255169341, 24351489875,
  24447091979, 24541975673, 24636140975, 24729587900, 24822316460, 24914326664, 25005618518, 25096192025, 25186047184, 25275183990,
  25363602434, 25451302502, 25538284177, 25624547436, 25710092252, 25794918591, 25879026414, 25962415677, 26045086329, 26127038311,
  26208271559, 26288786001, 26368581557, 26447658139, 26526015649, 26603653982, 26680573021, 26756772640, 26832252702, 26907013057,
  26981053545, 27054373991, 27126974206, 27198853987, 27270013112, 27340451344, 27410168462, 27479164265, 27547438567, 27614991201,
  27681822013, 27747930868, 27813317649, 27877982251, 27941924583, 28005144569, 28067642146, 28129417267, 28190469896, 28250800010,
  28310407600, 28369292668, 28427455228, 28484895304, 28541612933, 28597608161, 28652881045, 28707431652, 28761260057, 28814366345,
  28866750610, 28918412954, 28969353487, 29019572327, 29069069598, 29117845432, 29165899967, 29213233348, 29259845725, 29305737255,
  29350908098, 29395358420, 29439088391, 29482098185, 29524387981, 29565957959, 29606808310, 29646939235, 29686350938, 29725043624,
  29763017498, 29800272766, 29836809634, 29872628308, 29907728994, 29942111901, 29975777237, 30008725207, 30040956016, 30072469864,
  30103266949, 30133347465, 30162711604, 30191359554, 30219291497, 30246507611, 30273008070, 30298793042, 30323862688, 30348217166,
  30371856625, 30394781211, 30416991063, 30438486313, 30459267082, 30479333484, 30498685624, 30517323596, 30535247486, 30552457368,
  30568953305, 30584735348, 30599803537, 30614157900, 30627798451, 30640725191, 30652938108, 30664437176, 30675222353, 30685293580,
  30694650784, 30703293873, 30711222738, 30718437252, 30724937269, 30730722624, 30735793130, 30740148580, 30743788745, 30746713373,
  30748922189, 30750414893, 30751191160, 30751250637, 30750592944, 30749217673, 30747124387, 30744312617, 30740781864, 30736531593,
  30731561235, 30725870184, 30719457795, 30712323384, 30704466223, 30695885542, 30686580523, 30676550302, 30665793961, 30654310529,
  30642098978, 30629158218, 30615487096, 30601084389, 30585948802, 30570078960, 30553473403, 30536130581, 30518048842, 30499226425,
  30479661449, 30459351896, 30438295598, 30416490210, 30393933177, 30370626623, 30346572715, 30321773501, 30296230867, 30269946746,
  30242923035, 30215162312, 30186665795, 30157435311, 30127472649, 30096779561, 30065357762, 30033208929, 30000334702, 29966736684,
  29932416395, 29897375363, 29861615078, 29825136992, 29787942520, 29750033039, 29711409840, 29672074223, 29632027452, 29591270750,
  29549805303, 29507632208, 29464752573, 29421167467, 29376877920, 29331884923, 29286189425, 29239792338, 29192694532, 29144896783,
  29096399881, 29047204575, 28997311572, 28946721538, 28895435096, 28843453504, 28790778535, 28737410553, 28683349995, 28628597136,
  28573152209, 28517015519, 28460187207, 28402667368, 28344456782, 28285555445, 28225963305, 28165680263, 28104706169, 28043040826,
  27980683987, 27917635485, 27853894968, 27789462034, 27724336226, 27658517172, 27592004307, 27524797008, 27456894740, 27388296766,
  27319002732, 27249011926, 27178323425, 27106936244, 27034849333, 26962061578, 26888571958, 26814379224, 26739482056, 26663879063,
  26587568781, 26510549845, 26432820639, 26354379467, 26275224554, 26195354304, 26114766910, 26033460077, 25951431838, 25868680037,
  25785202251, 25700996274, 25616059453, 25530389429, 25443983289, 25356838305, 25268951548, 25180319953, 25090940354, 25000809425,
  24909923667, 24818279465, 24725873049, 24632700489, 24538757703, 24444040393, 24348544262, 24252264620, 24155196569, 24057334990,
  23958674529, 23859209579, 23758934271, 23657842445, 23555927639, 23453183062, 23349601656, 23245175865, 23139897715, 23033758777,
  22926750123, 22818862272, 22710085137, 22600407948, 22489819208, 22378306499, 22265856415, 22152454405, 22038084572, 21922729430,
  21806369538, 21688983052, 21570545061, 21451025869, 21331031028, 21210568462, 21089624790, 20968181029, 20846245120, 20723814182,
  20600978911, 20477565007, 20353652755, 20229239144, 20104321120, 19978895589, 19852959412, 19726509408, 19599542350, 19472049063,
  19344032135, 19215488198, 19086413834, 18956805576, 18826659905, 18695967058, 18564729608, 18432943874, 18300606130, 18167712568,
  18034252866, 17900229583, 17765638755, 17630476326, 17494738188, 17358420166, 17221518016, 17084027423, 16945937072, 16807249436,
  16667959977, 16528064076, 16387557034, 16246434068, 16104778085, 15962657464, 15819890865, 15676487901, 15532428293, 15387706541,
  15242332432, 15096284878, 14949558085, 14802241170, 14654232941, 14505527217, 14356117722, 14205998019, 14055161552, 13903601643,
  13751328590, 13598318231, 13444563444, 13290056912, 13134809191, 12978794601, 12822005351, 12664452150, 12506108060, 12347022274,
  12187147933, 12026456781, 11864939813, 11702587752, 11539391101, 11375360969, 11210466446, 11044697251, 10878042842, 10710492340,
  10542057055, 10372702974, 10202418241, 10031190667, 9859041994, 9685943071, 9511828516, 9336738878, 9160647683, 8983517817,
  8805375139, 8626159489, 8445906292, 8264541151, 8082085268, 7898509851, 7713794077, 7527922037, 7340869457, 7152610859,
  6963127347, 6772395286, 6580390176, 6387088293, 6192457327, 5996493240, 5799140702, 5600367884, 5400141228, 5198425000,
  4995181005, 4790369463, 4583946820, 4375867649, 4166082613, 3954550264, 3741198740, 3525966241, 3308785739, 3089583713,
  2868279473, 2644784593, 2419000512, 2190821670, 1960116972, 1726745454, 1490545012, 1251326062, 1008866082, 762893412,
  513076273, 258994199, 0]

private def eVec130 : List Nat :=
[0, 7614938, 15209990, 22784974, 30339712, 37874023, 45387731, 52880659, 60352633, 67803477,
  75233018, 82641085, 90027507, 97392114, 104734737, 112055209, 119353363, 126629034, 133882058, 141112271,
  148319512, 155503620, 162664435, 169801799, 176915553, 184005543, 191071612, 198113607, 205131374, 212124763,
  219093621, 226037800, 232957152, 239851528, 246720784, 253564774, 260383353, 267176381, 273943714, 280685213,
  287400738, 294090151, 300753316, 307390096, 314000357, 320583964, 327140787, 333670692, 340173551, 346649235,
  353097614, 359518564, 365911957, 372277670, 378615580, 384925564, 391207500, 397461270, 403686755, 409883836,
  416052398, 422192324, 428303502, 434385816, 440439157, 446463412, 452458472, 458424229, 464360574, 470267402,
  476144607, 481992086, 487809735, 493597453, 499355140, 505082695, 510780022, 516447022, 522083600, 527689661,
  533265113, 538809862, 544323818, 549806892, 555258993, 560680036, 566069934, 571428601, 576755955, 582051912,
  587316392, 592549313, 597750599, 602920169, 608057949, 613163863, 618237837, 623279798, 628289674, 633267396,
  638212893, 643126099, 648006946, 652855369, 657671303, 662454686, 667205456, 671923551, 676608913, 681261483,
  685881204, 690468020, 695021877, 699542721, 704030499, 708485161, 712906657, 717294938, 721649956, 725971665,
  730260019, 734514976, 738736491, 742924523, 747079031, 751199976, 755287320, 759341026, 763361056, 767347378,
  771299956, 775218758, 779103753, 782954910, 786772201, 790555595, 794305068, 798020592, 801702144, 805349698,
  808963232, 812542725, 816088156, 819599506, 823076756, 826519888, 829928886, 833303736, 836644422, 839950932,
  843223252, 846461373, 849665284, 852834975, 855970439, 859071667, 862138655, 865171397, 868169888, 871134126,
  874064108, 876959832, 879821299, 882648508, 885441462, 888200163, 890924614, 893614820, 896270785, 898892516,
  901480020, 904033305, 906552379, 909037253, 911487936, 913904441, 916286780, 918634965, 920949011, 923228932,
  925474745, 927686466, 929864113, 932007702, 934117255, 936192789, 938234327, 940241888, 942215496, 944155174,
  946060945, 947932833, 949770865, 951575065, 953345462, 955082082, 956784954, 958454109, 960089579, 961691399,
  963259602, 964794226, 966295309, 967762890, 969197010, 970597711, 971965036, 973299031, 974599741, 975867214,
  977101499, 978302645, 979470703, 980605725, 981707765, 982776878, 983813118, 984816542, 985787209, 986725177,
  987630506, 988503256, 989343490, 990151271, 990926662, 991669727, 992380533, 993059147, 993705634, 994320065,
  994902507, 995453032, 995971709, 996458611, 996913809, 997337377, 997729389, 998089919, 998419043, 998716837,
  998983377, 999218742, 999423008, 999596255, 999738562, 999850009, 999930677, 999980647, 1000000000, 999988819,
  999947186, 999875186, 999772901, 999640416, 999477817, 999285188, 999062615, 998810185, 998527984, 998216100,
  997874619, 997503631, 997103223, 996673484, 996214504, 995726371, 995209177, 994663010, 994087961, 993484122,
  992851584, 992190437, 991500774, 990782687, 990036268, 989261610, 988458805, 987627947, 986769129, 985882444,
  984967986, 984025850, 983056129, 982058917, 981034310, 979982401, 978903287, 977797060, 976663818, 975503655,
  974316667, 973102949, 971862597, 970595706, 969302373, 967982693, 966636763, 965264679, 963866537, 962442433,
  960992464, 959516725, 958015315, 956488328, 954935862, 953358012, 951754877, 950126552, 948473133, 946794719,
  945091404, 943363286, 941610461, 939833026, 938031078, 936204712, 934354026, 932479116, 930580078, 928657009,
  926710004, 924739161, 922744575, 920726343, 918684560, 916619407, 914531065, 912419712, 910285524, 908128678,
  905949348, 903747706, 901523925, 899278174, 897010623, 894721439, 892410789, 890078837, 887725749, 885351685,
  882956809, 880541278, 878105254, 875648893, 873172351, 870675785, 868159347, 865623191, 863067469, 860492330,
  857897925, 855284402, 852651907, 850000587, 847330586, 844642048, 841935116, 839209931, 836466633, 833705363,
  830926257, 828129454, 825315089, 822483298, 819634215, 816767972, 813884701, 810984535, 808067602, 805134031,
  802183951, 799217488, 796234769, 793235919, 790221061, 787190319, 784143815, 781081671, 778004006, 774910939,
  771802591, 768679077, 765540515, 762387020, 759218707, 756035691, 752838084, 749625998, 746399546, 743158837,
  739903981, 736635087, 733352263, 730055616, 726745253, 723421278, 720083797, 716732914, 713368731, 709991351,
  706600875, 703197405, 699781040, 696351879, 692910021, 689455563, 685988603, 682509236, 679017559, 675513664,
  671997648, 668469602, 664929620, 661377793, 657814212, 654238968, 650652151, 647053849, 643444151, 639823144,
  636190916, 632547553, 628893140, 625227763, 621551505, 617864451, 614166683, 610458285, 606739337, 603009921,
  599270118, 595520006, 591759667, 587989177, 584208616, 580418061, 576617589, 572807275, 568987197, 565157428,
  561318043, 557469117, 553610723, 549742933, 545865819, 541979455, 538083910, 534179255, 530265561, 526342897,
  522411332, 518470934, 514521771, 510563912, 506606053, 502648194, 498690335, 494732476, 490774617, 486816758,
  482858899, 478901040, 474943181, 470985322, 467027463, 463069604, 459111745, 455153886, 451196027, 447238168,
  443280309, 439322450, 435364591, 431406732, 427448873, 423491014, 419533155, 415575296, 411617437, 407659578,
  403701719, 399743860, 395786000, 391828140, 387870280, 383912420, 379954560, 375996700, 372038840, 368080980,
  364123120, 360165260, 356207400, 352249540, 348291680, 344333820, 340375960, 336418100, 332460240, 328502380,
  324544520, 320586660, 316628800, 312670940, 308713080, 304755220, 300797360, 296839500, 292881640, 288923780,
  284965920, 281008060, 277050200, 273092340, 269134480, 265176620, 261218760, 257260900, 253303040, 249345180,
  245387320, 241429460, 237471600, 233513740, 229555880, 225598020, 221640160, 217682300, 213724440, 209766580,
  205808720, 201850860, 197893000, 193935140, 189977280, 186019420, 182061560, 178103700, 174145840, 170187980,
  166230120, 162272260, 158314400, 154356540, 150398680, 146440820, 142482960, 138525100, 134567240, 130609380,
  126651520, 122693660, 118735800, 114777940, 110820080, 106862220, 102904360, 98946500, 94988640, 91030780,
  87072920, 83115060, 79157200, 75199340, 71241480, 67283620, 63325760, 59367900, 55410040, 51452180,
  47494320, 43536460, 39578600, 35620740, 31662880, 27705020, 23747160, 19789300, 15831440, 11873580,
  7915720, 3957860, 0]

private def u130 : List Nat :=
[0, 209995636, 419271691, 627828167, 835665065, 1042782387, 1249180135, 1454858311, 1659816918, 1864055958,
  2067575435, 2270375352, 2472455713, 2673816522, 2874457783, 3074379500, 3273581678, 3472064323, 3669827439, 3866871032,
  4063195108, 4258799673, 4453684733, 4647850295, 4841296365, 5034022951, 5226030059, 5417317697, 5607885873, 5797734593,
  5986863865, 6175273697, 6362964097, 6549935074, 6736186635, 6921718788, 7106531541, 7290624903, 7473998881, 7656653484,
  7838588719, 8019804594, 8200301117, 8380078295, 8559136135, 8737474644, 8915093829, 9091993696, 9268174250, 9443635497,
  9618377442, 9792400090, 9965703444, 10138287507, 10310152282, 10481297770, 10651723972, 10821430888, 10990418518, 11158686858,
  11326235906, 11493065658, 11659176107, 11824567247, 11989239069, 12153191562, 12316424715, 12478938514, 12640732943, 12801807987,
  12962163628, 13121799847, 13280716625, 13438913941, 13596391775, 13753150105, 13909188909, 14064508165, 14219107851, 14372987944,
  14526148422, 14678589262, 14830310443, 14981311942, 15131593738, 15281155809, 15429998135, 15578120696, 15725523473, 15872206447,
  16018169601, 16163412917, 16307936379, 16451739974, 16594823685, 16737187500, 16878831408, 17019755398, 17159959460, 17299443586,
  17438207769, 17576252003, 17713576284, 17850180608, 17986064975, 18121229383, 18255673834, 18389398331, 18522402877, 18654687478,
  18786252141, 18917096875, 19047221690, 19176626598, 19305311612, 19433276746, 19560522017, 19687047442, 19812853041, 19937938834,
  20062304843, 20185951091, 20308877602, 20431084403, 20552571520, 20673338982, 20793386818, 20912715059, 21031323736, 21149212882,
  21266382531, 21382832717, 21498563475, 21613574842, 21727866854, 21841439549, 21954292964, 22066427139, 22177842113, 22288537924,
  22398514613, 22507772219, 22616310782, 22724130342, 22831230939, 22937612613, 23043275403, 23148219347, 23252444485, 23355950854,
  23458738491, 23560807432, 23662157713, 23762789368, 23862702429, 23961896928, 24060372895, 24158130359, 24255169346, 24351489880,
  24447091984, 24541975678, 24636140980, 24729587905, 24822316465, 24914326669, 25005618523, 25096192030, 25186047189, 25275183995,
  25363602439, 25451302507, 25538284182, 25624547441, 25710092257, 25794918596, 25879026419, 25962415682, 26045086334, 26127038316,
  26208271564, 26288786006, 26368581562, 26447658144, 26526015654, 26603653987, 26680573026, 26756772645, 26832252707, 26907013062,
  26981053550, 27054373996, 27126974211, 27198853992, 27270013117, 27340451349, 27410168467, 27479164270, 27547438572, 27614991206,
  27681822018, 27747930873, 27813317654, 27877982256, 27941924588, 28005144574, 28067642151, 28129417272, 28190469901, 28250800015,
  28310407605, 28369292673, 28427455233, 28484895309, 28541612938, 28597608166, 28652881050, 28707431657, 28761260062, 28814366350,
  28866750615, 28918412959, 28969353492, 29019572332, 29069069603, 29117845437, 29165899972, 29213233353, 29259845730, 29305737260,
  29350908103, 29395358425, 29439088396, 29482098190, 29524387986, 29565957964, 29606808315, 29646939240, 29686350943, 29725043629,
  29763017503, 29800272771, 29836809639, 29872628313, 29907728999, 29942111906, 29975777242, 30008725212, 30040956021, 30072469869,
  30103266954, 30133347470, 30162711609, 30191359559, 30219291502, 30246507616, 30273008075, 30298793047, 30323862693, 30348217171,
  30371856630, 30394781216, 30416991068, 30438486318, 30459267087, 30479333489, 30498685629, 30517323601, 30535247491, 30552457373,
  30568953310, 30584735353, 30599803542, 30614157905, 30627798456, 30640725196, 30652938113, 30664437181, 30675222358, 30685293585,
  30694650789, 30703293878, 30711222743, 30718437257, 30724937274, 30730722629, 30735793135, 30740148585, 30743788750, 30746713378,
  30748922194, 30750414898, 30751191165, 30751250642, 30750592949, 30749217678, 30747124392, 30744312622, 30740781869, 30736531598,
  30731561240, 30725870189, 30719457800, 30712323389, 30704466228, 30695885547, 30686580528, 30676550307, 30665793966, 30654310534,
  30642098983, 30629158223, 30615487101, 30601084394, 30585948807, 30570078965, 30553473408, 30536130586, 30518048847, 30499226430,
  30479661454, 30459351901, 30438295603, 30416490215, 30393933182, 30370626628, 30346572720, 30321773506, 30296230872, 30269946751,
  30242923040, 30215162317, 30186665800, 30157435316, 30127472654, 30096779566, 30065357767, 30033208934, 30000334707, 29966736689,
  29932416400, 29897375368, 29861615083, 29825136997, 29787942525, 29750033044, 29711409845, 29672074228, 29632027457, 29591270755,
  29549805308, 29507632213, 29464752578, 29421167472, 29376877925, 29331884928, 29286189430, 29239792343, 29192694537, 29144896788,
  29096399886, 29047204580, 28997311577, 28946721543, 28895435101, 28843453509, 28790778540, 28737410558, 28683350000, 28628597141,
  28573152214, 28517015523, 28460187211, 28402667372, 28344456786, 28285555449, 28225963309, 28165680267, 28104706173, 28043040830,
  27980683991, 27917635489, 27853894972, 27789462038, 27724336230, 27658517176, 27592004311, 27524797012, 27456894744, 27388296770,
  27319002736, 27249011930, 27178323429, 27106936248, 27034849337, 26962061582, 26888571962, 26814379228, 26739482060, 26663879067,
  26587568785, 26510549849, 26432820643, 26354379471, 26275224558, 26195354308, 26114766914, 26033460081, 25951431842, 25868680041,
  25785202255, 25700996278, 25616059457, 25530389433, 25443983293, 25356838309, 25268951552, 25180319957, 25090940358, 25000809429,
  24909923671, 24818279469, 24725873053, 24632700493, 24538757707, 24444040397, 24348544266, 24252264624, 24155196573, 24057334994,
  23958674532, 23859209582, 23758934274, 23657842448, 23555927642, 23453183065, 23349601659, 23245175868, 23139897718, 23033758780,
  22926750126, 22818862275, 22710085140, 22600407951, 22489819211, 22378306502, 22265856418, 22152454408, 22038084575, 21922729433,
  21806369541, 21688983055, 21570545064, 21451025872, 21331031031, 21210568465, 21089624793, 20968181032, 20846245123, 20723814185,
  20600978914, 20477565010, 20353652758, 20229239147, 20104321123, 19978895592, 19852959415, 19726509411, 19599542353, 19472049066,
  19344032138, 19215488201, 19086413837, 18956805579, 18826659908, 18695967061, 18564729611, 18432943877, 18300606133, 18167712571,
  18034252869, 17900229585, 17765638757, 17630476328, 17494738190, 17358420168, 17221518018, 17084027425, 16945937074, 16807249438,
  16667959979, 16528064078, 16387557036, 16246434070, 16104778087, 15962657466, 15819890867, 15676487903, 15532428295, 15387706543,
  15242332434, 15096284880, 14949558087, 14802241172, 14654232943, 14505527219, 14356117724, 14205998021, 14055161554, 13903601645,
  13751328592, 13598318233, 13444563446, 13290056914, 13134809193, 12978794603, 12822005353, 12664452152, 12506108062, 12347022276,
  12187147935, 12026456783, 11864939815, 11702587754, 11539391103, 11375360971, 11210466448, 11044697253, 10878042844, 10710492342,
  10542057057, 10372702976, 10202418242, 10031190668, 9859041995, 9685943072, 9511828517, 9336738879, 9160647684, 8983517818,
  8805375140, 8626159490, 8445906293, 8264541152, 8082085269, 7898509852, 7713794078, 7527922038, 7340869458, 7152610860,
  6963127348, 6772395287, 6580390177, 6387088294, 6192457328, 5996493241, 5799140703, 5600367885, 5400141229, 5198425001,
  4995181006, 4790369464, 4583946821, 4375867650, 4166082614, 3954550265, 3741198741, 3525966242, 3308785740, 3089583714,
  2868279474, 2644784594, 2419000513, 2190821671, 1960116973, 1726745455, 1490545013, 1251326063, 1008866083, 762893413,
  513076274, 258994200, 0]

private def c170_out : List Nat :=
[0, 176346797, 352091794, 527234987, 701776371, 875715942, 1049053696, 1221789630, 1393923741, 1565456025,
  1736386480, 1906715103, 2076441892, 2245566844, 2414089957, 2582011228, 2749330655, 2916048235, 3082163965, 3247677843,
  3412589865, 3576900027, 3740608326, 3903714757, 4066219316, 4228121997, 4389422794, 4550121701, 4710218711, 4869713815,
  5028607004, 5186898269, 5344587599, 5501674982, 5658160405, 5814043854, 5969325314, 6124004768, 6278082198, 6431557584,
  6584430905, 6736702137, 6888371257, 7039438237, 7189903049, 7339765663, 7489026046, 7637684162, 7785739975, 7933193444,
  8080044527, 8226293179, 8371939351, 8516982993, 8661424050, 8805262465, 8948498177, 9091131121, 9233161229, 9374588429,
  9515412645, 9655633796, 9795251797, 9934266558, 10072677984, 10210485975, 10347690426, 10484291225, 10620288255, 10755681393,
  10890470508, 11024655462, 11158236110, 11291212299, 11423583866, 11555350640, 11686512458, 11817069168, 11947020629, 12076366711,
  12205107293, 12333242264, 12460771520, 12587694965, 12714012512, 12839724082, 12964829603, 13089329011, 13213222249, 13336509267,
  13459190024, 13581264484, 13702732619, 13823594407, 13943849832, 14063498885, 14182541564, 14300977871, 14418807815, 14536031412,
  14652648681, 14768659651, 14884064353, 14998862825, 15113055109, 15226641252, 15339621307, 15451995330, 15563763382, 15674925528,
  15785481838, 15895432385, 16004777246, 16113516503, 16221650240, 16329178545, 16436101510, 16542419230, 16648131804, 16753239333,
  16857741920, 16961639672, 17064932700, 17167621116, 17269705034, 17371184570, 17472059842, 17572330970, 17671998077, 17771061285,
  17869520720, 17967376509, 18064628778, 18161277657, 18257323275, 18352765763, 18447605253, 18541841876, 18635475764, 18728507050,
  18820935866, 18912762346, 19003986621, 19094608824, 19184629087, 19274047541, 19362864316, 19451079542, 19538693349, 19625705864,
  19712117213, 19797927522, 19883136914, 19967745511, 20051753433, 20135160798, 20217967725, 20300174336, 20381780751, 20462787086,
  20543193455, 20622999967, 20702206729, 20780813844, 20858821410, 20936229526, 21013038285, 21089247777, 21164858086, 21239869291,
  21314281467, 21388094684, 21461309006, 21533924492, 21605941195, 21677359163, 21748178437, 21818399053, 21888021040, 21957044421,
  22025469212, 22093295424, 22160523060, 22227152117, 22293182584, 22358614441, 22423447661, 22487682207, 22551318036, 22614355094,
  22676793318, 22738632636, 22799872966, 22860514217, 22920556286, 22979999061, 23038842420, 23097086229, 23154730342, 23211774602,
  23268218838, 23324062869, 23379306499, 23433949519, 23487991707, 23541432827, 23594272627, 23646510842, 23698147189, 23749181372,
  23799613075, 23849441968, 23898667702, 23947289909, 23995308202, 24042722177, 24089531407, 24135735445, 24181333823, 24226326051,
  24270711613, 24314489970, 24357660558, 24400222785, 24442176031, 24483519648, 24524252958, 24564375250, 24603885780, 24642783769,
  24681068401, 24718738820, 24755794129, 24792233388, 24828055607, 24863259749, 24897844721, 24931809373, 24965152491, 24997872792,
  25029968918, 25061439427, 25092282780, 25122497331, 25152081302, 25181036121, 25209363197, 25237064284, 25264141285, 25290595536,
  25316428355, 25341641017, 25366234803, 25390210976, 25413570780, 25436315441, 25458446141, 25479964068, 25500870393, 25521166267,
  25540852824, 25559931153, 25578402296, 25596267331, 25613527371, 25630183403, 25646236366, 25661687291, 25676537164, 25690786979,
  25704437851, 25717490679, 25729946315, 25741805620, 25753069493, 25763738757, 25773814216, 25783296654, 25792186836, 25800485508,
  25808193426, 25815311327, 25821839898, 25827779806, 25833131731, 25837896330, 25842074306, 25845666277, 25848672747, 25851094262,
  25852931350, 25854185068, 25854855442, 25854942969, 25854448127, 25853371373, 25851713142, 25849473848, 25846653885, 25843253624,
  25839273382, 25834713487, 25829574248, 25823855949, 25817558854, 25810683204, 25803229181, 25795196982, 25786586780, 25777398726,
  25767632946, 25757289507, 25746368488, 25734869947, 25722793915, 25710140401, 25696909388, 25683100834, 25668714672, 25653750770,
  25638209010, 25622089248, 25605391314, 25588115011, 25570260116, 25551826894, 25532816010, 25513227061, 25493059700, 25472313464,
  25450987860, 25429082456, 25406596697, 25383529999, 25359882305, 25335652963, 25310841288, 25285446562, 25259468035, 25232904920,
  25205756398, 25178021713, 25149699973, 25120790249, 25091291573, 25061203047, 25030523626, 24999252224, 24967387827, 24934929266,
  24901875670, 24868225896, 24833978642, 24799132562, 24763686261, 24727638297, 24690987302, 24653731735, 24615870002, 24577400457,
  24538321399, 24498631205, 24458328060, 24417410090, 24375875361, 24333722077, 24290948282, 24247551646, 24203530092, 24158881398,
  24113603138, 24067693052, 24021148539, 23973967221, 23926146297, 23877683107, 23828574837, 23778818567, 23728411299, 23677349912,
  23625631151, 23573251671, 23520208006, 23466496566, 23412113642, 23357055358, 23301317835, 23244896893, 23187788187, 23129987200,
  23071489233, 23012289387, 22952382558, 22891763416, 22830426395, 22768365669, 22705575203, 22642048574, 22577779032, 22512759471,
  22446982393, 22380439870, 22313123496, 22245024335, 22176132879, 22106438903, 22035931409, 21964598505, 21892427249, 21819403457,
  21745511417, 21670733538, 21595049817, 21518436182, 21441434746, 21364043769, 21286323090, 21208299955, 21129879942, 21051061249,
  20971837787, 20892211982, 20812181974, 20731745882, 20650901807, 20569643440, 20487973233, 20405889226, 20323389436, 20240471862,
  20157129959, 20073357096, 19989160317, 19904546748, 19819495777, 19734000546, 19648077603, 19561720056, 19474930443, 19387730455,
  19300084316, 19211984882, 19123434645, 19034441032, 18944991838, 18855084633, 18764716949, 18673886308, 18582590190, 18490831149,
  18398606637, 18305908900, 18212735282, 18119088371, 18024965478, 17930374524, 17835302126, 17739729298, 17643663978, 17547103283,
  17450137905, 17352593541, 17254550475, 17156005691, 17056956133, 16957398704, 16857330262, 16756747622, 16655647555, 16554020882,
  16451870187, 16349192099, 16245983198, 16142240012, 16037959018, 15933130451, 15827756879, 15721834617, 15615359936, 15508329024,
  15400731554, 15292570082, 15183840640, 15074539167, 14964661551, 14854203612, 14743161103, 14631529703, 14519298092, 14406468739,
  14293037101, 14178998555, 14064348395, 13949081834, 13833281773, 13717016585, 13600104925, 13482556401, 13364350727, 13245482397,
  13125961192, 13005766018, 12884891075, 12763425473, 12641268013, 12518412507, 12394852672, 12270582063, 12145594117, 12019882148,
  11893456447, 11766292842, 11638384204, 11509723208, 11380320400, 11250150091, 11119204481, 10987494268, 10854992505, 10721748375,
  10587715007, 10452864136, 10317186744, 10180673542, 10043315022, 9905122281, 9766064394, 9626131067, 9485311746, 9343595535,
  9200993731, 9057472304, 8913019382, 8767622760, 8621304162, 8474034419, 8325748130, 8176485823, 8026221005, 7874916539,
  7722598262, 7569205989, 7414775120, 7259231233, 7102595502, 6944839107, 6785941193, 6625885819, 6464648677, 6302204254,
  6138533614, 5973613082, 5807418115, 5639924943, 5471101205, 5300942812, 5129394376, 4956424007, 4781998081, 4606080792,
  4428633868, 4249617444, 4068987872, 3886699624, 3702703248, 3516957172, 3329389393, 3139937953, 2948535646, 2755108744,
  2559576323, 2361849681, 2161829931, 1959411122, 1754461683, 1546840051, 1336383356, 1122900990, 906168999, 685913575,
  461799357, 233398717, 0]

private def c171_out : List Nat :=
[0, 175581628, 350564616, 524948964, 698734671, 871921736, 1044510159, 1216499940, 1387891079, 1558683576,
  1728877431, 1898472645, 2067469218, 2235867151, 2403666444, 2570867097, 2737469110, 2903472483, 3068877215, 3233683306,
  3397890754, 3561499558, 3724509716, 3886921226, 4048734084, 4209948286, 4370563829, 4530580706, 4689998912, 4848818440,
  5007039282, 5164661429, 5321684872, 5478109599, 5633935597, 5789162854, 5943791353, 6097821079, 6251252013, 6404084136,
  6556317426, 6707951860, 6858987412, 7009424056, 7159261762, 7308500499, 7457140233, 7605180928, 7752622545, 7899465043,
  8045708378, 8191352502, 8336397366, 8480842916, 8624689096, 8767935846, 8910583102, 9052630797, 9194078859, 9334927213,
  9475175779, 9614824473, 9753873206, 9892321883, 10030170406, 10167418669, 10304066562, 10440113968, 10575560764, 10710406821,
  10844652001, 10978296159, 11111339143, 11243780791, 11375620932, 11506859405, 11637496057, 11767530746, 11896963344, 12025793729,
  12154021789, 12281647420, 12408670525, 12535091017, 12660908815, 12786123846, 12910736044, 13034745352, 13158151719, 13280955100,
  13403155459, 13524752765, 13645746994, 13766138128, 13885926157, 14005111074, 14123692881, 14241671583, 14359047192, 14475819727,
  14591989211, 14707555674, 14822519149, 14936879676, 15050637299, 15163792066, 15276344030, 15388293248, 15499639781, 15610383695,
  15720525060, 15830063948, 15939000437, 16047334607, 16155066541, 16262196327, 16368724056, 16474649821, 16579973719, 16684695849,
  16788816312, 16892335215, 16995252664, 17097568769, 17199283640, 17300397391, 17400910136, 17500821992, 17600133077, 17698843511,
  17796953415, 17894462910, 17991372120, 18087681169, 18183390183, 18278499286, 18373008605, 18466918266, 18560228396, 18652939121,
  18745050568, 18836562864, 18927476135, 19017790506, 19107506103, 19196623050, 19285141471, 19373061489, 19460383225, 19547106799,
  19633232330, 19718759936, 19803689731, 19888021830, 19971756344, 20054893386, 20137433072, 20219375514, 20300720823, 20381469105,
  20461620464, 20541175000, 20620132809, 20698493983, 20776258614, 20853426789, 20929998591, 21005974097, 21081353381, 21156136511,
  21230323549, 21303914554, 21376909578, 21449308668, 21521111864, 21592319202, 21662930711, 21732946414, 21802366327, 21871190459,
  21939418815, 22007051392, 22074088181, 22140529164, 22206374314, 22271623598, 22336276974, 22400334392, 22463795791, 22526661103,
  22588930249, 22650603141, 22711679682, 22772159764, 22832043268, 22891330066, 22950020018, 23008112973, 23065608767, 23122507225,
  23178808158, 23234511366, 23289616634, 23344123735, 23398032426, 23451342451, 23504053539, 23556165403, 23607677739, 23658590229,
  23708902536, 23758614307, 23807725169, 23856234731, 23904142582, 23951448292, 23998151410, 24044251463, 24089747956, 24134640370,
  24178928162, 24222610764, 24265687579, 24308157985, 24350021330, 24391276932, 24431924078, 24471962020, 24511389977, 24550207130,
  24588412621, 24626005550, 24662984974, 24699349904, 24735099299, 24770232066, 24804747054, 24838643049, 24871918767, 24904572851,
  24936603858, 24968010252, 24998790388, 25028942490, 25058467963, 25087368194, 25115644911, 25143299991, 25170334749, 25196750481,
  25222548440, 25247729885, 25272296059, 25296248184, 25319587466, 25342315066, 25364432153, 25385939876, 25406839368, 25427131743,
  25446818070, 25465899372, 25484376709, 25502251175, 25519523738, 25536195320, 25552266934, 25567739547, 25582614135, 25596891796,
  25610573411, 25623659815, 25636151853, 25648050407, 25659356285, 25670070273, 25680193140, 25689725636, 25698668491, 25707022446,
  25714788223, 25721966494, 25728557912, 25734563141, 25739982825, 25744817652, 25749068226, 25752735037, 25755818619, 25758319486,
  25760238679, 25761576214, 25762332576, 25762508230, 25762103619, 25761119167, 25759555277, 25757412330, 25754690686, 25751390650,
  25747512540, 25743056652, 25738023261, 25732412620, 25726224959, 25719460451, 25712119282, 25704201615, 25695707591, 25686637328,
  25676990883, 25666768326, 25655969706, 25644595046, 25632644345, 25620117578, 25607014696, 25593335624, 25579080221, 25564248362,
  25548839896, 25532854646, 25516292408, 25499152952, 25481436534, 25463143807, 25444274361, 25424827844, 25404803789, 25384201697,
  25363021131, 25341261532, 25318922311, 25296003403, 25272504153, 25248423872, 25223761839, 25198517300, 25172689466, 25146277515,
  25119280688, 25091698090, 25063528790, 25034771820, 25005426277, 24975491116, 24944965251, 24913847664, 24882137187, 24849832946,
  24816933798, 24783438441, 24749345528, 24714653666, 24679361414, 24643467405, 24606970099, 24569867904, 24532159176, 24493842217,
  24454915405, 24415376929, 24375224918, 24334457441, 24293072706, 24251068761, 24208443281, 24165194194, 24121319284, 24076816131,
  24031682481, 23985915739, 23939513534, 23892473074, 23844791706, 23796466624, 23747494918, 23697873599, 23647599556, 23596669546,
  23545080234, 23492828167, 23439909767, 23386321339, 23332059020, 23277118946, 23221496952, 23165188710, 23108189722, 23050495305,
  22992100581, 22933000467, 22873189654, 22812662599, 22751413501, 22689436351, 22626724753, 22563271986, 22499070976, 22434114259,
  22368393941, 22301901657, 22234628510, 22166565038, 22097701063, 22028025640, 21957526934, 21886192067, 21814006924, 21740955873,
  21667021412, 21592183640, 21516418611, 21440267512, 21363728612, 21286800171, 21209542028, 21131981429, 21054023953, 20975667797,
  20896906872, 20817743603, 20738176131, 20658202576, 20577821037, 20497025207, 20415817537, 20334196066, 20252158813, 20169703776,
  20086824409, 20003514083, 19919779840, 19835628807, 19751040373, 19666007679, 19580547272, 19494652261, 19408325185, 19321587733,
  19234404130, 19146767232, 19058679531, 18970148454, 18881161796, 18791717127, 18701811979, 18611443874, 18520610292, 18429313788,
  18337551812, 18245316611, 18152605529, 18059421154, 17965760798, 17871632380, 17777022519, 17681912227, 17586309444, 17490211285,
  17393708444, 17296626617, 17199046087, 17100963839, 17002376818, 16903281925, 16803676019, 16703555915, 16602918384, 16501754248,
  16400066090, 16297850539, 16195104174, 16091823525, 15988005068, 15883639038, 15778728003, 15673268278, 15567256134, 15460687758,
  15353552825, 15245853890, 15137586984, 15028748048, 14919332969, 14809337567, 14698757594, 14587588730, 14475819656, 14363452840,
  14250483739, 14136907729, 14022720105, 13907916080, 13792578555, 13676775903, 13560326780, 13443240792, 13325497654, 13207091861,
  13088033193, 12968300556, 12847888149, 12726885084, 12605190160, 12482797190, 12359699891, 12235891818, 12111366408, 11986116976,
  11860153811, 11733452743, 11606006642, 11477808183, 11348867911, 11219160138, 11088677064, 10957429388, 10825390162, 10692608568,
  10559037737, 10424649402, 10289434547, 10153383882, 10016487898, 9878757693, 9740162343, 9600691553, 9460334768, 9319081094,
  9176941827, 9033882937, 8889892552, 8744958466, 8599102404, 8452295198, 8304471445, 8155671675, 8005869393, 7855027463,
  7703171722, 7550241986, 7396273654, 7241192304, 7085019110, 6927725251, 6769289874, 6609697037, 6448922432, 6286940545,
  6123732442, 5959274447, 5793542017, 5626511381, 5458150180, 5288454323, 5117368424, 4944860592, 4770897203, 4595442451,
  4418458064, 4239904177, 4059737142, 3877911430, 3694377591, 3509094052, 3321988809, 3132999906, 2942060135, 2749095770,
  2554025885, 2356761779, 2157204566, 1955248294, 1750761391, 1543602296, 1333608138, 1120588308, 904318854, 684525966,
  460874284, 232936180, 0]

private def c172_m0 : List Nat :=
[0, 173381587, 346171871, 518370878, 689978633, 860995161, 1031420487, 1201254635, 1370497630, 1539149496,
  1707210257, 1874679936, 2041558556, 2207846140, 2373542709, 2538648285, 2703162888, 2867086538, 3030419255, 3193161057,
  3355311962, 3516871986, 3677841145, 3838219453, 3998006925, 4157203572, 4315809406, 4473824437, 4631248674, 4788082123,
  4944324790, 5099976680, 5255037794, 5409508134, 5563387698, 5716676483, 5869374484, 6021481694, 6172998103, 6323923700,
  6474258472, 6624002401, 6773155469, 6921717654, 7069688932, 7217069275, 7363858653, 7510057033, 7655664377, 7800680646,
  7945105795, 8088939777, 8232182540, 8374834029, 8516894183, 8658362939, 8799240228, 8939525975, 9079220103, 9218322527,
  9356833157, 9494751898, 9632078648, 9768813299, 9904955736, 10040505837, 10175463473, 10309828505, 10443600787, 10576780163,
  10709366486, 10841359617, 10972759426, 11103565792, 11233778604, 11363397762, 11492423173, 11620854753, 11748692425, 11875936119,
  12002585772, 12128641329, 12254102741, 12378969966, 12503242969, 12626921721, 12750006200, 12872496389, 12994392278, 13115693863,
  13236401145, 13356514131, 13476032833, 13594957269, 13713287461, 13831023438, 13948165232, 14064712882, 14180666432, 14296025929,
  14410791426, 14524962978, 14638540647, 14751524496, 14863914594, 14975711012, 15086913826, 15197523115, 15307538961, 15416961449,
  15525790667, 15634026707, 15741669663, 15848719633, 15955176716, 16061041015, 16166312633, 16270991677, 16375078259, 16478572489,
  16581474479, 16683784343, 16785502198, 16886628161, 16987162350, 17087104885, 17186455888, 17285215480, 17383383784, 17480960924,
  17577947023, 17674342206, 17770146598, 17865360324, 17959983509, 18054016278, 18147458756, 18240311067, 18332573335, 18424245684,
  18515328236, 18605821112, 18695724434, 18785038322, 18873762894, 18961898267, 19049444556, 19136401876, 19222770338, 19308550053,
  19393741129, 19478343671, 19562357786, 19645783584, 19728621171, 19810870650, 19892532121, 19973605680, 20054091420, 20133989430,
  20213299794, 20292022596, 20370157915, 20447705826, 20524666398, 20601039696, 20676825780, 20752024703, 20826636515, 20900661260,
  20974098976, 21046949694, 21119213440, 21190890234, 21261980089, 21332483013, 21402399005, 21471728060, 21540470166, 21608625303,
  21676193444, 21743174553, 21809568586, 21875375491, 21940595208, 22005227667, 22069272789, 22132730486, 22195600660, 22257883203,
  22319577998, 22380684916, 22441203818, 22501134555, 22560476965, 22619230876, 22677396102, 22734972445, 22791959694, 22848357626,
  22904166003, 22959384574, 23014013073, 23068051219, 23121498717, 23174355254, 23226620503, 23278294118, 23329375737, 23379864979,
  23429761445, 23479064716, 23527774354, 23575889900, 23623410874, 23670336774, 23716667074, 23762401224, 23807538648, 23852078746,
  23896020889, 23939364419, 23982108650, 24024252863, 24065796307, 24106738197, 24147077710, 24186813986, 24225946123, 24264473176,
  24302394154, 24339708018, 24376413674, 24412509972, 24447995700, 24482869579, 24517130254, 24550776289, 24583806155, 24616218215,
  24648010705, 24679184991, 24709742424, 24739684335, 24769012038, 24797727188, 24825831587, 24853326478, 24880213087, 24906492598,
  24932166201, 24957235069, 24981700356, 25005563200, 25028824695, 25051485942, 25073548026, 25095012012, 25115878949, 25136149841,
  25155825648, 25174907365, 25193396023, 25211292527, 25228597737, 25245312604, 25261438033, 25276974939, 25291924358, 25306287112,
  25320063976, 25333255736, 25345863215, 25357887162, 25369328307, 25380187360, 25390465015, 25400161945, 25409278835, 25417816351,
  25425775111, 25433155713, 25439958766, 25446184861, 25451834630, 25456908626, 25461407286, 25465331093, 25468680508, 25471456518,
  25473659090, 25475288660, 25476345641, 25476830428, 25476743394, 25476084894, 25474855260, 25473054804, 25470683784, 25467742470,
  25464231112, 25460149937, 25455499152, 25450278943, 25444489436, 25438130772, 25431203071, 25423706429, 25415640919, 25407006556,
  25397803367, 25388031358, 25377690510, 25366780780, 25355302102, 25343254385, 25330637514, 25317451308, 25303695601, 25289370204,
  25274474900, 25259009446, 25242973574, 25226367498, 25209191829, 25191446120, 25173129983, 25154242913, 25134784377, 25114753902,
  25094150894, 25072974731, 25051225310, 25028901942, 25006003905, 24982530446, 24958480777, 24933854078, 24908649495, 24882866237,
  24856503379, 24829559959, 24802034979, 24773927506, 24745236465, 24715960741, 24686099288, 24655650910, 24624614703, 24592989496,
  24560773960, 24527966722, 24494566363, 24460571416, 24425980489, 24390792016, 24355004382, 24318615919, 24281624906, 24244029698,
  24205828460, 24167019300, 24127600266, 24087569543, 24046925158, 24005664769, 23963786282, 23921287463, 23878165873, 23834419239,
  23790044951, 23745040620, 23699403437, 23653130735, 23606219692, 23558667383, 23510470807, 23461626839, 23412132224, 23361983615,
  23311177548, 23259710436, 23207578574, 23154778092, 23101305117, 23047155477, 22992324839, 22936808700, 22880602375, 22823700984,
  22766099442, 22707792441, 22648774439, 22589039640, 22528582037, 22467395242, 22405472543, 22342806876, 22279390790, 22215216406,
  22150275376, 22084558825, 22018057314, 21950760694, 21882658051, 21813737589, 21743986471, 21673390634, 21601934503, 21529600646,
  21456369244, 21382216458, 21307679307, 21232756086, 21157445065, 21081744502, 21005714237, 20929381516, 20852651918, 20775523640,
  20697990593, 20620055202, 20541715608, 20462969931, 20383816270, 20304248318, 20224268526, 20143874934, 20063065559, 19981838400,
  19900186912, 19818104464, 19735598100, 19652674945, 19569314389, 19485509573, 19401277045, 19316609912, 19231510714, 19146001141,
  19060045417, 18973636398, 18886776575, 18799473377, 18711714598, 18623497808, 18534820538, 18445680311, 18356074608, 18266005982,
  18175471885, 18084464563, 17992981360, 17901024864, 17808592386, 17715691846, 17622309863, 17528427449, 17434052544, 17339182264,
  17243907301, 17148053352, 17051700700, 16954846331, 16857487188, 16759620174, 16661242147, 16562349922, 16462940269, 16363004011,
  16262543731, 16161556058, 16060037571, 15957984800, 15855394221, 15752256069, 15648572912, 15544341065, 15439556799, 15334216302,
  15228309247, 15121838190, 15014799162, 14907188104, 14799000903, 14690233379, 14580881285, 14470940299, 14360399103, 14249260165,
  14137518942, 14025170810, 13912211064, 13798634918, 13684525272, 13569950498, 13454729253, 13338871143, 13222355884, 13105177969,
  12987347179, 12868842420, 12749657892, 12629882705, 12509415660, 12388250569, 12266381148, 12143800954, 12020503422, 11896481868,
  11771746581, 11646273391, 11520055168, 11393084587, 11265372194, 11136892299, 11007637103, 10877617305, 10746805957, 10615252241,
  10482909288, 10349748831, 10215761854, 10080939067, 9945270961, 9808768635, 9671401163, 9533158251, 9394029344, 9254003548,
  9113092159, 8971261147, 8828498640, 8684792433, 8540164250, 8394584922, 8247989048, 8100417156, 7951842752, 7802228701,
  7651600838, 7499898980, 7347158526, 7193305054, 7038359738, 6882293757, 6725086258, 6566721299, 6407174572, 6246420564,
  6084440339, 5921210222, 5756705670, 5590902912, 5423769589, 5255301611, 5085443590, 4914163636, 4741428125, 4567201251,
  4391444742, 4214118733, 4035179576, 3854581743, 3672275782, 3488220121, 3302342757, 3114581732, 2924869839, 2733133352,
  2539291345, 2343255117, 2144925782, 1944197388, 1740938363, 1535007146, 1326240866, 1114448915, 899407339, 680842330,
  458418527, 231708302, 0]

private def c172_out : List Nat :=
[0, 173376478, 346161672, 518355607, 689958308, 860969800, 1031390108, 1201219257, 1370457271, 1539104175,
  1707159992, 1874624746, 2041498460, 2207781156, 2373472857, 2538573584, 2703083357, 2867002197, 3030330123, 3193067153,
  3355213305, 3516768596, 3677733042, 3838106657, 3997889455, 4157081449, 4315682650, 4473693068, 4631112711, 4787941587,
  4944179701, 5099827058, 5254883660, 5409349508, 5563224601, 5716508936, 5869202507, 6021305308, 6172817330, 6323738561,
  6474068987, 6623808592, 6772957357, 6921515260, 7069482277, 7216858381, 7363643541, 7509837724, 7655440893, 7800453008,
  7944874025, 8088703896, 8231942570, 8374589992, 8516646101, 8658110834, 8798984121, 8939265889, 9078956059, 9218054547,
  9356561264, 9494476114, 9631798996, 9768529801, 9904668415, 10040214715, 10175168572, 10309529848, 10443298396, 10576474061,
  10709056695, 10841046160, 10972442326, 11103245072, 11233454287, 11363069870, 11492091730, 11620519781, 11748353947, 11875594158,
  12002240351, 12128292471, 12253750469, 12378614304, 12502883940, 12626559348, 12749640506, 12872127398, 12994020013, 13115318347,
  13236022401, 13356132182, 13475647703, 13594568981, 13712896039, 13830628905, 13947767611, 14064312197, 14180262706, 14295619186,
  14410381689, 14524550271, 14638124993, 14751105919, 14863493117, 14975286659, 15086486620, 15197093079, 15307106119, 15416525824,
  15525352283, 15633585588, 15741225832, 15848273113, 15954727531, 16060589188, 16165858188, 16270534638, 16374618649, 16478110331,
  16581009797, 16683317161, 16785032539, 16886156048, 16986687807, 17086627936, 17185976555, 17284733787, 17382899755, 17480474581,
  17577458390, 17673851307, 17769653456, 17864864963, 17959485952, 18053516548, 18146956876, 18239807061, 18332067226, 18423737495,
  18514817990, 18605308833, 18695210145, 18784522045, 18873244653, 18961378085, 19048922457, 19135877882, 19222244473, 19308022339,
  19393211589, 19477812329, 19561824665, 19645248706, 19728084559, 19810332327, 19891992110, 19973064004, 20053548101, 20133444491,
  20212753258, 20291474486, 20369608254, 20447154636, 20524113702, 20600485517, 20676270140, 20751467625, 20826078021, 20900101373,
  20973537717, 21046387086, 21118649506, 21190324996, 21261413570, 21331915234, 21401829989, 21471157829, 21539898742, 21608052708,
  21675619700, 21742599682, 21808992610, 21874798433, 21940017089, 22004648509, 22068692614, 22132149316, 22195018517, 22257300109,
  22318993974, 22380099983, 22440617998, 22500547870, 22559889437, 22618642526, 22676806951, 22734382515, 22791369007, 22847766202,
  22903573864, 22958791741, 23013419568, 23067457063, 23120903930, 23173759858, 23226024519, 23277697567, 23328778640, 23379267357,
  23429163318, 23478466105, 23527175280, 23575290384, 23622810937, 23669736436, 23716066356, 23761800146, 23806937232, 23851477011,
  23895418856, 23938762109, 23981506082, 24023650058, 24065193285, 24106134978, 24146474315, 24186210434, 24225342434, 24263869371,
  24301790253, 24339104040, 24375809639, 24411905900, 24447391611, 24482265492, 24516526190, 24550172267, 24583202194, 24615614335,
  24647406925, 24678581331, 24709138903, 24739080973, 24768408854, 24797124200, 24825228814, 24852723939, 24879610801, 24905890583,
  24931564475, 24956633650, 24981099263, 25004962450, 25028224306, 25050885932, 25072948413, 25094412814, 25115280183, 25135551525,
  25155227799, 25174310001, 25192799161, 25210696184, 25228001929, 25244717348, 25260843346, 25276380838, 25291330860, 25305694233,
  25319471732, 25332664143, 25345272290, 25357296920, 25368738764, 25379598533, 25389876919, 25399574596, 25408692248, 25417230542,
  25425190095, 25432571505, 25439375382, 25445602316, 25451252939, 25456327804, 25460827348, 25464752053, 25468102381, 25470879319,
  25473082834, 25474713361, 25475771313, 25476257086, 25476171052, 25475513566, 25474284960, 25472485547, 25470115583, 25467175339,
  25463665064, 25459584986, 25454935312, 25449716227, 25443927857, 25437570344, 25430643807, 25423148342, 25415084023, 25406450863,
  25397248891, 25387478111, 25377138505, 25366230030, 25354752619, 25342706182, 25330090603, 25316905702, 25303151313, 25288827245,
  25273933283, 25258469183, 25242434677, 25225829979, 25208655700, 25190911393, 25172596669, 25153711024, 25134253925, 25114224898,
  25093623351, 25072448659, 25050700721, 25028378847, 25005482316, 24982010373, 24957962232, 24933337072, 24908134039, 24882352342,
  24855991056, 24829049219, 24801525832, 24773419963, 24744730537, 24715456438, 24685596621, 24655149889, 24624115338, 24592491797,
  24560277938, 24527472387, 24494073725, 24460080486, 24425491276, 24390304531, 24354518634, 24318131918, 24281142662, 24243549220,
  24205349758, 24166542384, 24127125146, 24087096228, 24046453658, 24005195093, 23963318439, 23920821462, 23877701724, 23833956951,
  23789584533, 23744582081, 23698946787, 23652675982, 23605766845, 23558216451, 23510021799, 23461179763, 23411687089, 23361540430,
  23310736321, 23259271176, 23207141290, 23154342792, 23100871809, 23046724170, 22991895541, 22936381420, 22880177121, 22823277763,
  22765678263, 22707373312, 22648357368, 22588624634, 22528169105, 22466984392, 22405063783, 22342400213, 22278986232, 22214813961,
  22149875052, 22084160629, 22017661254, 21950366777, 21882266285, 21813347981, 21743599029, 21673005365, 21601551415, 21529219745,
  21455990538, 21381839953, 21307305004, 21232383985, 21157075165, 21081376804, 21005348741, 20929018222, 20852290826, 20775164750,
  20697633905, 20619700716, 20541363324, 20462619849, 20383468390, 20303902640, 20223925050, 20143533659, 20062726486, 19981501529,
  19899852242, 19817771996, 19735267833, 19652346880, 19568988526, 19485185912, 19400955585, 19316290654, 19231193658, 19145686287,
  19059732764, 18973325946, 18886468325, 18799167328, 18711410750, 18623196162, 18534521094, 18445383069, 18355779567, 18265713143,
  18175181247, 18084176126, 17992695124, 17900740829, 17808310553, 17715412215, 17622032434, 17528152222, 17433779519, 17338911440,
  17243638679, 17147786932, 17051436482, 16954584314, 16857227373, 16759362560, 16660986734, 16562096711, 16462689260, 16362755204,
  16262297126, 16161311655, 16059795370, 15957744801, 15855156424, 15752020474, 15648339519, 15544109874, 15439327810, 15333989514,
  15228084661, 15121615806, 15014578980, 14906970124, 14798785125, 14690019803, 14580669910, 14470731126, 14360192132, 14249055396,
  14137316375, 14024970445, 13912012901, 13798438956, 13684331512, 13569758940, 13454539897, 13338683989, 13222170932, 13104995219,
  12987166631, 12868664074, 12749481748, 12629708763, 12509243919, 12388081029, 12266213810, 12143635817, 12020340487, 11896321135,
  11771588050, 11646117062, 11519901041, 11392932662, 11265222470, 11136744777, 11007491783, 10877474187, 10746665041, 10615113527,
  10482772776, 10349614521, 10215629746, 10080809161, 9945143257, 9808643132, 9671277862, 9533037152, 9393910447, 9253886853,
  9112977666, 8971148856, 8828388551, 8684684545, 8540058563, 8394481437, 8247887764, 8100318074, 7951745872, 7802134022,
  7651508361, 7499808705, 7347070453, 7193219183, 7038276069, 6882212290, 6725006993, 6566644236, 6407099711, 6246347904,
  6084369881, 5921141966, 5756639616, 5590839060, 5423707939, 5255242163, 5085386344, 4914108592, 4741375283, 4567150611,
  4391396304, 4214072497, 4035135542, 3854539910, 3672236151, 3488182692, 3302307529, 3114548706, 2924839015, 2733104730,
  2539264925, 2343230899, 2144903766, 1944177574, 1740920751, 1534991736, 1326227658, 1114437908, 899398534, 680835726,
  458414124, 231706100, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 582 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 452 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 100511898 101291060 1000000 tailC_130_1024 452 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 305353582239 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    305353582239 * 779162 ^ 100 ≤ 5 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 582, (runPrimalTours 582 130 1024 100 (gsInitList180 582)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 582) (b := 130) (epsP := 1024) (s_sub_b := 452) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 100511898) (bp := 101291060) (p := 779162) (q := 1000000)
    (D := 1000000000) (A := 305353582239) (B := 5) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 582 170 44000 8 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 412) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 582 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 411) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 582 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 410) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 582 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 410) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 582 172 44000 21 c171_out = c172_out := by
  have ha0 : runPrimalTours 582 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 582 172 44000 21 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 582 172 44000 t c171_out) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 582 172 44000 14 7 c171_out).trans
        ((congrArg (runPrimalTours 582 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 582 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 582 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 173376302 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 582 W14_D_FIN W14_EPS_172 (runCone 582 w14OuterCone c172_out) = 173376302 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 173376302 D24 (1753908 * 1753908) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 582 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 582 582 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 582 582 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 582, (gsSchedUQ24_180 582 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 582 w14OuterStages = (runPrimalTours 582 172 W14_EPS_172 21 (runPrimalTours 582 171 W14_EPS_172 1 (runPrimalTours 582 170 W14_EPS_172 8 (runPrimalTours 582 130 W14_EPS_PRE 100 (gsInitList180 582))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 582 w14OuterStages = (runPrimalTours 582 172 44000 21 (runPrimalTours 582 171 44000 1 (runPrimalTours 582 170 44000 8 (runPrimalTours 582 130 1024 100 (gsInitList180 582))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 582, (runPrimalTours 582 170 44000 8 (runPrimalTours 582 130 1024 100 (gsInitList180 582))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h_stage0_le r hr
  have h2 : ∀ r ≤ 582, (runPrimalTours 582 171 44000 1 (runPrimalTours 582 170 44000 8 (runPrimalTours 582 130 1024 100 (gsInitList180 582)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 582 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 582) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 582) (le_refl 582)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 582) (le_refl 582)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 173376302 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 582 W14_D_FIN W14_EPS_172
            (runCone 582 w14OuterCone (gsSchedUQ24_180 582 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 582 W14_D_FIN W14_EPS_172 (runCone 582 w14OuterCone c172_out) := hmono_n
      _ = 173376302 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((173376302 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1753908 * 1753908 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
