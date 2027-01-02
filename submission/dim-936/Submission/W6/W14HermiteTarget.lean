import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 936` Hermite Multiplier (`gamma = 40254679 / 10000 = 4025.467900`)

Certifies the complete Wave-16 outer schedule (`130x250 -> 169x1 -> 170x19 -> 171x6 -> 172x1` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `278515040` (`gamma_exact = 4025.462185 <= 4025.467900`).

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
def W14_GAMMA_NUM : Nat := 40254679
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 250 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 19 W14_EPS_172
  , .primal 171 6 W14_EPS_172
  , .primal 172 1 W14_EPS_172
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
[0, 2361705280, 4718358784, 7069960512, 9416510464, 11758008640, 14094455040, 16425849664, 18752192512, 21073483584,
  23389722880, 25700910400, 28007046144, 30308130112, 32604162304, 34895142720, 37181071360, 39461948224, 41737773312, 44008546624,
  46274268160, 48534937920, 50790555904, 53041122112, 55286636544, 57527099200, 59762510080, 61992869184, 64218176512, 66438432064,
  68653635840, 70863787840, 73068888064, 75268936512, 77463933184, 79653878080, 81838771200, 84018612544, 86193402112, 88363139904,
  90527825920, 92687460160, 94842042624, 96991573312, 99136052224, 101275479360, 103409854720, 105539178304, 107663450112, 109782670144,
  111896838400, 114005954880, 116110019584, 118209032512, 120302993664, 122391903040, 124475760640, 126554566464, 128628320512, 130697022784,
  132760673280, 134819272000, 136872818944, 138921314112, 140964757504, 143003149120, 145036488960, 147064777024, 149088013312, 151106197824,
  153119330560, 155127411520, 157130440704, 159128418112, 161121343744, 163109217600, 165092039680, 167069809984, 169042528512, 171010195264,
  172972810240, 174930373440, 176882884864, 178830344512, 180772752384, 182710108480, 184642412800, 186569665344, 188491866112, 190409015104,
  192321112320, 194228157760, 196130151424, 198027093312, 199918983424, 201805821760, 203687608320, 205564343104, 207436026112, 209302657344,
  211164236800, 213020764480, 214872240384, 216718664512, 218560036864, 220396357440, 222227626240, 224053843264, 225875008512, 227691121984,
  229502183680, 231308193600, 233109151744, 234905058112, 236695912704, 238481715520, 240262466560, 242038165824, 243808813312, 245574409024,
  247334952960, 249090445120, 250840885504, 252586274112, 254326610944, 256061896000, 257792129280, 259517310784, 261237440512, 262952518464,
  264662544640, 266367519040, 268067441664, 269762312512, 271452131584, 273136898880, 274816614400, 276491278144, 278160890112, 279825450304,
  281484958720, 283139415360, 284788820224, 286433173312, 288072474624, 289706724160, 291335921920, 292960067904, 294579162112, 296193204544,
  297802195200, 299406134080, 301005021184, 302598856512, 304187640064, 305771371840, 307350051840, 308923680064, 310492256512, 312055781184,
  313614254080, 315167675200, 316716044544, 318259362112, 319797627904, 321330841920, 322859004160, 324382114624, 325900173312, 327413180224,
  328921135360, 330424038720, 331921890304, 333414690112, 334902438144, 336385134400, 337862778880, 339335371584, 340802912512, 342265401664,
  343722839040, 345175224640, 346622558464, 348064840512, 349502070784, 350934249280, 352361376000, 353783450944, 355200474112, 356612445504,
  358019365120, 359421232960, 360818049024, 362209813312, 363596525824, 364978186560, 366354795520, 367726352704, 369092858112, 370454311744,
  371810713600, 373162063680, 374508361984, 375849608512, 377185803264, 378516946240, 379843037440, 381164076864, 382480064512, 383791000384,
  385096884480, 386397716800, 387693497344, 388984226112, 390269903104, 391550528320, 392826101760, 394096623424, 395362093312, 396622511424,
  397877877760, 399128192320, 400373455104, 401613666112, 402848825344, 404078932800, 405303988480, 406523992384, 407738944512, 408948844864,
  410153693440, 411353490240, 412548235264, 413737928512, 414922569984, 416102159680, 417276697600, 418446183744, 419610618112, 420770000704,
  421924331520, 423073610560, 424217837824, 425357013312, 426491137024, 427620208960, 428744229120, 429863197504, 430977114112, 432085978944,
  433189792000, 434288553280, 435382262784, 436470920512, 437554526464, 438633080640, 439706583040, 440775033664, 441838432512, 442896779584,
  443950074880, 444998318400, 446041510144, 447079650112, 448112738304, 449140774720, 450163759360, 451181692224, 452194573312, 453202402624,
  454205180160, 455202905920, 456195579904, 457183202112, 458165772544, 459143291200, 460115758080, 461083173184, 462045536512, 463002848064,
  463955107840, 464902315840, 465844472064, 466781576512, 467713629184, 468640630080, 469562579200, 470479476544, 471391322112, 472298115904,
  473199857920, 474096548160, 474988186624, 475874773312, 476756308224, 477632791360, 478504222720, 479370602304, 480231930112, 481088206144,
  481939430400, 482785602880, 483626723584, 484462792512, 485293809664, 486119775040, 486940688640, 487756550464, 488567360512, 489373118784,
  490173825280, 490969480000, 491760082944, 492545634112, 493326133504, 494101581120, 494871976960, 495637321024, 496397613312, 497152853824,
  497903042560, 498648179520, 499388264704, 500123298112, 500853279744, 501578209600, 502298087680, 503012913984, 503722688512, 504427411264,
  505127082240, 505821701440, 506511268864, 507195784512, 507875248384, 508549660480, 509219020800, 509883329344, 510542586112, 511196791104,
  511845944320, 512490045760, 513129095424, 513763093312, 514392039424, 515015933760, 515634776320, 516248567104, 516857306112, 517460993344,
  518059628800, 518653212480, 519241744384, 519825224512, 520403652864, 520977029440, 521545354240, 522108627264, 522666848512, 523220017984,
  523768135680, 524311201600, 524849215744, 525382178112, 525910088704, 526432947520, 526950754560, 527463509824, 527971213312, 528473865024,
  528971464960, 529464013120, 529951509504, 530433954112, 530911346944, 531383688000, 531850977280, 532313214784, 532770400512, 533222534464,
  533669616640, 534111647040, 534548625664, 534980552512, 535407427584, 535829250880, 536246022400, 536657742144, 537064410112, 537466026304,
  537862590720, 538254103360, 538640564224, 539021973312, 539398330624, 539769636160, 540135889920, 540497091904, 540853242112, 541204340544,
  541550387200, 541891382080, 542227325184, 542558216512, 542884056064, 543204843840, 543520579840, 543831264064, 544136896512, 544437477184,
  544733006080, 545023483200, 545308908544, 545589282112, 545864603904, 546134873920, 546400092160, 546660258624, 546915373312, 547165436224,
  547410447360, 547650406720, 547885314304, 548115170112, 548339974144, 548559726400, 548774426880, 548984075584, 549188672512, 549388217664,
  549582711040, 549772152640, 549956542464, 550135880512, 550310166784, 550479401280, 550643584000, 550802714944, 550956794112, 551105821504,
  551249797120, 551388720960, 551522593024, 551651413312, 551775181824, 551893898560, 552007563520, 552116176704, 552219738112, 552318247744,
  552411705600, 552500111680, 552583465984, 552661768512, 552735019264, 552803218240, 552866365440, 552924460864, 552977504512, 553025496384,
  553068436480, 553106324800, 553139161344, 553166946112, 553189679104, 553207360320, 553219989760, 553227567424, 553230093312, 553227567424,
  553219989760, 553207360320, 553189679104, 553166946112, 553139161344, 553106324800, 553068436480, 553025496384, 552977504512, 552924460864,
  552866365440, 552803218240, 552735019264, 552661768512, 552583465984, 552500111680, 552411705600, 552318247744, 552219738112, 552116176704,
  552007563520, 551893898560, 551775181824, 551651413312, 551522593024, 551388720960, 551249797120, 551105821504, 550956794112, 550802714944,
  550643584000, 550479401280, 550310166784, 550135880512, 549956542464, 549772152640, 549582711040, 549388217664, 549188672512, 548984075584,
  548774426880, 548559726400, 548339974144, 548115170112, 547885314304, 547650406720, 547410447360, 547165436224, 546915373312, 546660258624,
  546400092160, 546134873920, 545864603904, 545589282112, 545308908544, 545023483200, 544733006080, 544437477184, 544136896512, 543831264064,
  543520579840, 543204843840, 542884056064, 542558216512, 542227325184, 541891382080, 541550387200, 541204340544, 540853242112, 540497091904,
  540135889920, 539769636160, 539398330624, 539021973312, 538640564224, 538254103360, 537862590720, 537466026304, 537064410112, 536657742144,
  536246022400, 535829250880, 535407427584, 534980552512, 534548625664, 534111647040, 533669616640, 533222534464, 532770400512, 532313214784,
  531850977280, 531383688000, 530911346944, 530433954112, 529951509504, 529464013120, 528971464960, 528473865024, 527971213312, 527463509824,
  526950754560, 526432947520, 525910088704, 525382178112, 524849215744, 524311201600, 523768135680, 523220017984, 522666848512, 522108627264,
  521545354240, 520977029440, 520403652864, 519825224512, 519241744384, 518653212480, 518059628800, 517460993344, 516857306112, 516248567104,
  515634776320, 515015933760, 514392039424, 513763093312, 513129095424, 512490045760, 511845944320, 511196791104, 510542586112, 509883329344,
  509219020800, 508549660480, 507875248384, 507195784512, 506511268864, 505821701440, 505127082240, 504427411264, 503722688512, 503012913984,
  502298087680, 501578209600, 500853279744, 500123298112, 499388264704, 498648179520, 497903042560, 497152853824, 496397613312, 495637321024,
  494871976960, 494101581120, 493326133504, 492545634112, 491760082944, 490969480000, 490173825280, 489373118784, 488567360512, 487756550464,
  486940688640, 486119775040, 485293809664, 484462792512, 483626723584, 482785602880, 481939430400, 481088206144, 480231930112, 479370602304,
  478504222720, 477632791360, 476756308224, 475874773312, 474988186624, 474096548160, 473199857920, 472298115904, 471391322112, 470479476544,
  469562579200, 468640630080, 467713629184, 466781576512, 465844472064, 464902315840, 463955107840, 463002848064, 462045536512, 461083173184,
  460115758080, 459143291200, 458165772544, 457183202112, 456195579904, 455202905920, 454205180160, 453202402624, 452194573312, 451181692224,
  450163759360, 449140774720, 448112738304, 447079650112, 446041510144, 444998318400, 443950074880, 442896779584, 441838432512, 440775033664,
  439706583040, 438633080640, 437554526464, 436470920512, 435382262784, 434288553280, 433189792000, 432085978944, 430977114112, 429863197504,
  428744229120, 427620208960, 426491137024, 425357013312, 424217837824, 423073610560, 421924331520, 420770000704, 419610618112, 418446183744,
  417276697600, 416102159680, 414922569984, 413737928512, 412548235264, 411353490240, 410153693440, 408948844864, 407738944512, 406523992384,
  405303988480, 404078932800, 402848825344, 401613666112, 400373455104, 399128192320, 397877877760, 396622511424, 395362093312, 394096623424,
  392826101760, 391550528320, 390269903104, 388984226112, 387693497344, 386397716800, 385096884480, 383791000384, 382480064512, 381164076864,
  379843037440, 378516946240, 377185803264, 375849608512, 374508361984, 373162063680, 371810713600, 370454311744, 369092858112, 367726352704,
  366354795520, 364978186560, 363596525824, 362209813312, 360818049024, 359421232960, 358019365120, 356612445504, 355200474112, 353783450944,
  352361376000, 350934249280, 349502070784, 348064840512, 346622558464, 345175224640, 343722839040, 342265401664, 340802912512, 339335371584,
  337862778880, 336385134400, 334902438144, 333414690112, 331921890304, 330424038720, 328921135360, 327413180224, 325900173312, 324382114624,
  322859004160, 321330841920, 319797627904, 318259362112, 316716044544, 315167675200, 313614254080, 312055781184, 310492256512, 308923680064,
  307350051840, 305771371840, 304187640064, 302598856512, 301005021184, 299406134080, 297802195200, 296193204544, 294579162112, 292960067904,
  291335921920, 289706724160, 288072474624, 286433173312, 284788820224, 283139415360, 281484958720, 279825450304, 278160890112, 276491278144,
  274816614400, 273136898880, 271452131584, 269762312512, 268067441664, 266367519040, 264662544640, 262952518464, 261237440512, 259517310784,
  257792129280, 256061896000, 254326610944, 252586274112, 250840885504, 249090445120, 247334952960, 245574409024, 243808813312, 242038165824,
  240262466560, 238481715520, 236695912704, 234905058112, 233109151744, 231308193600, 229502183680, 227691121984, 225875008512, 224053843264,
  222227626240, 220396357440, 218560036864, 216718664512, 214872240384, 213020764480, 211164236800, 209302657344, 207436026112, 205564343104,
  203687608320, 201805821760, 199918983424, 198027093312, 196130151424, 194228157760, 192321112320, 190409015104, 188491866112, 186569665344,
  184642412800, 182710108480, 180772752384, 178830344512, 176882884864, 174930373440, 172972810240, 171010195264, 169042528512, 167069809984,
  165092039680, 163109217600, 161121343744, 159128418112, 157130440704, 155127411520, 153119330560, 151106197824, 149088013312, 147064777024,
  145036488960, 143003149120, 140964757504, 138921314112, 136872818944, 134819272000, 132760673280, 130697022784, 128628320512, 126554566464,
  124475760640, 122391903040, 120302993664, 118209032512, 116110019584, 114005954880, 111896838400, 109782670144, 107663450112, 105539178304,
  103409854720, 101275479360, 99136052224, 96991573312, 94842042624, 92687460160, 90527825920, 88363139904, 86193402112, 84018612544,
  81838771200, 79653878080, 77463933184, 75268936512, 73068888064, 70863787840, 68653635840, 66438432064, 64218176512, 61992869184,
  59762510080, 57527099200, 55286636544, 53041122112, 50790555904, 48534937920, 46274268160, 44008546624, 41737773312, 39461948224,
  37181071360, 34895142720, 32604162304, 30308130112, 28007046144, 25700910400, 23389722880, 21073483584, 18752192512, 16425849664,
  14094455040, 11758008640, 9416510464, 7069960512, 4718358784, 2361705280, 0]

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

private def tailC_169_44000 : List Nat :=
[50326588, 50236610, 50207726, 50207726, 50115138, 50022038, 49924153, 49829983, 49735283, 49640045,
  49544263, 49443543, 49346630, 49249154, 49151108, 49052487, 48948762, 48839834, 48739360, 48647499,
  48536591, 48420281, 48321958, 48218326, 48118801, 48042584, 47932395, 47816652, 47704974, 47602348,
  47489230, 47375344, 47260670, 47145218, 47028965, 46917005, 46804293, 46685646, 46566144, 46451052,
  46335156, 46229088, 46111653, 45977188, 45852514, 45726917, 45693998, 45489553, 45366797, 45243136,
  45118557, 44993046, 44866589, 44739172, 44610781, 44475498, 44345065, 44213610, 44081117, 43947570,
  43812951, 43671053, 43534189, 43396199, 43257077, 43116779, 42968831, 42826092, 42682142, 42536933,
  42390456, 42242689, 42093610, 41943194, 41784491, 41631265, 41476628, 41320552, 41163010, 41003976,
  40931195, 40931195, 40755197, 40592230, 40412636, 40231083, 40062920, 39877523, 39690069, 39595536,
  39404887, 39212032, 39016950, 38819557, 38619814, 38417681, 38230218, 38023290, 37813796, 37601635,
  37404774, 37187343, 36967077, 36762582, 36536610, 36365127, 36153114, 35918725, 35681036, 35439910,
  35195268, 34967862, 34716188, 34460680, 34201243, 33937710, 33692451, 33420760, 33144574, 32863765,
  32612478, 32340760, 32012315, 31732217, 31434866, 31109647, 30819316, 30479114, 30183911, 29825491,
  29498403, 29154012, 28800440, 28442992, 28073881, 27692302, 27305246, 26908643, 26502229, 26087431,
  25656432, 25238078, 24782779, 24314030, 23831034, 23332631, 22817458, 22285115, 21733163, 21161145,
  20566762, 19959660, 19312054, 18635397, 17926889, 17182787, 16399020, 15571384, 14693857, 13764184,
  12762907, 11686078, 10520455, 9248193, 7848207, 6286825, 4523640, 2499038]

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
[0, 336978201, 673236896, 1008776086, 1343595771, 1677695951, 2011076625, 2343737794, 2675679458, 3006901617,
  3337404270, 3667187418, 3996251060, 4324595197, 4652219829, 4979124955, 5305310576, 5630776691, 5955523301, 6279550405,
  6602858004, 6925446097, 7247314685, 7568463767, 7888893344, 8208603415, 8527593981, 8845865041, 9163416596, 9480248645,
  9796361189, 10111754227, 10426427760, 10740381787, 11053616309, 11366131326, 11677926837, 11989002843, 12299359343, 12608996338,
  12917913828, 13226111812, 13533590291, 13840349265, 14146388734, 14451708697, 14756309155, 15060190108, 15363351556, 15665793499,
  15967515937, 16268518870, 16568802298, 16868366221, 17167210639, 17465335553, 17762740962, 18059426866, 18355393266, 18650640161,
  18945167551, 19238975437, 19532063818, 19824432695, 20116082067, 20407011935, 20697222299, 20986713158, 21275484513, 21563536364,
  21850868711, 22137481554, 22423374892, 22708548726, 22993003056, 23276737882, 23559753204, 23842049022, 24123625336, 24404482146,
  24684619452, 24964037254, 25242735552, 25520714345, 25797973634, 26074513419, 26350333700, 26625434477, 26899815750, 27173477518,
  27446419782, 27718642542, 27990145797, 28260929548, 28530993795, 28800338537, 29068963774, 29336869507, 29604055735, 29870522458,
  30136269676, 30401297389, 30665605597, 30929194300, 31192063498, 31454213191, 31715643378, 31976354060, 32236345236, 32495616907,
  32754169072, 33012001731, 33269114884, 33525508531, 33781182672, 34036137307, 34290372435, 34543888057, 34796684172, 35048760781,
  35300117883, 35550755478, 35800673566, 36049872147, 36298351221, 36546110788, 36793150848, 37039471401, 37285072446, 37529953984,
  37774116015, 38017558538, 38260281554, 38502285062, 38743569063, 38984133556, 39223978542, 39463104020, 39701509991, 39939196454,
  40176163410, 40412410858, 40647938799, 40882747233, 41116836159, 41350205578, 41582855490, 41814785895, 42045996794, 42276488186,
  42506260072, 42735312451, 42963645324, 43191258691, 43418152552, 43644326908, 43869781758, 44094517103, 44318532943, 44541829278,
  44764406109, 44986263435, 45207401257, 45427819576, 45647518391, 45866497703, 46084757512, 46302297818, 46519118622, 46735219924,
  46950601724, 47165264022, 47379206819, 47592430114, 47804933908, 48016718202, 48227782995, 48438128288, 48647754081, 48856660374,
  49064847167, 49272314461, 49479062255, 49685090550, 49890399346, 50094988642, 50298858439, 50502008737, 50704439536, 50906150836,
  51107142637, 51307414939, 51506967741, 51705801044, 51903914848, 52101309152, 52297983956, 52493939260, 52689175064, 52883691368,
  53077488171, 53270565473, 53462923274, 53654561573, 53845480370, 54035679665, 54225159457, 54413919746, 54601960531, 54789281812,
  54975883588, 55161765859, 55346928625, 55531371885, 55715095638, 55898099884, 56080384622, 56261949852, 56442795573, 56622921785,
  56802328487, 56981015679, 57158983360, 57336231530, 57512760188, 57688569333, 57863658965, 58038029083, 58211679687, 58384610776,
  58556822350, 58728314409, 58899086952, 59069139978, 59238473488, 59407087481, 59574981956, 59742156913, 59908612352, 60074348273,
  60239364676, 60403661560, 60567238925, 60730096772, 60892235100, 61053653909, 61214353199, 61374332970, 61533593223, 61692133958,
  61849955175, 62007056874, 62163439056, 62319101721, 62474044869, 62628268501, 62781772618, 62934557220, 63086622308, 63237967883,
  63388593946, 63538500497, 63687687537, 63836155068, 63983903090, 64130931605, 64277240613, 64422830116, 64567700115, 64711850611,
  64855281606, 64997993101, 65139985097, 65281257596, 65421810599, 65561644108, 65700758124, 65839152649, 65976827684, 66113783231,
  66250019292, 66385535868, 66520332960, 66654410570, 66787768700, 66920407351, 67052326524, 67183526221, 67314006443, 67443767191,
  67572808466, 67701130270, 67828732603, 67955615466, 68081778860, 68207222785, 68331947241, 68455952229, 68579237749, 68701803801,
  68823650384, 68944777498, 69065185142, 69184873316, 69303842019, 69422091249, 69539621005, 69656431286, 69772522090, 69887893416,
  70002545262, 70116477625, 70229690504, 70342183896, 70453957798, 70565012209, 70675347125, 70784962544, 70893858463, 71002034878,
  71109491787, 71216229187, 71322247075, 71427545447, 71532124301, 71635983632, 71739123438, 71841543716, 71943244462, 72044225672,
  72144487344, 72244029474, 72342852060, 72440955098, 72538338585, 72635002518, 72730946894, 72826171710, 72920676964, 73014462653,
  73107528775, 73199875327, 73291502307, 73382409714, 73472597545, 73562065799, 73650814475, 73738843571, 73826153086, 73912743020,
  73998613372, 74083764141, 74168195328, 74251906933, 74334898956, 74417171397, 74498724258, 74579557540, 74659671244, 74739065372,
  74817739926, 74895694908, 74972930321, 75049446167, 75125242450, 75200319173, 75274676340, 75348313955, 75421232022, 75493430545,
  75564909529, 75635668980, 75705708902, 75775029301, 75843630183, 75911511554, 75978673420, 76045115788, 76110838664, 76175842056,
  76240125970, 76303690414, 76366535395, 76428660921, 76490066999, 76550753637, 76610720843, 76669968626, 76728496993, 76786305952,
  76843395511, 76899765679, 76955416463, 77010347872, 77064559913, 77118052594, 77170825923, 77222879907, 77274214553, 77324829868,
  77374725859, 77423902532, 77472359892, 77520097945, 77567116696, 77613416150, 77658996310, 77703857179, 77747998760, 77791421054,
  77834124062, 77876107784, 77917372219, 77957917365, 77997743219, 78036849777, 78075237032, 78112904978, 78149853606, 78186082905,
  78221592864, 78256383469, 78290454704, 78323806554, 78356439001, 78388352026, 78419545610, 78450019732, 78479774372, 78508809508,
  78537125118, 78564721180, 78591597672, 78617754571, 78643191855, 78667909501, 78691907488, 78715185793, 78737744395, 78759583272,
  78780702404, 78801101771, 78820781354, 78839741134, 78857981094, 78875501216, 78892301484, 78908381884, 78923742401, 78938383022,
  78952303736, 78965504531, 78977985399, 78989746331, 79000787320, 79011108360, 79020709447, 79029590577, 79037751749, 79045192963,
  79051914220, 79057915522, 79063196874, 79067758281, 79071599750, 79074721290, 79077122911, 79078804625, 79079766445, 79080008385,
  79079530462, 79078332693, 79076415098, 79073777697, 79070420511, 79066343564, 79061546881, 79056030488, 79049794411, 79042838679,
  79035163321, 79026768368, 79017653851, 79007819803, 78997266258, 78985993250, 78974000814, 78961288987, 78947857805, 78933707306,
  78918837527, 78903248508, 78886940287, 78869912904, 78852166399, 78833700811, 78814516180, 78794612546, 78773989949, 78752648429,
  78730588025, 78707808775, 78684310719, 78660093894, 78635158337, 78609504084, 78583131171, 78556039632, 78528229499, 78499700804,
  78470453577, 78440487847, 78409803640, 78378400980, 78346279890, 78313440390, 78279882498, 78245606229, 78210611595, 78174898605,
  78138467265, 78101317578, 78063449543, 78024863155, 77985558405, 77945535279, 77904793760, 77863333825, 77821155446, 77778258591,
  77734643220, 77690309289, 77645256746, 77599485534, 77552995588, 77505786836, 77457859198, 77409212586, 77359846902, 77309762040,
  77258957885, 77207434310, 77155191178, 77102228339, 77048545633, 76994142885, 76939019906, 76883176492, 76826612423, 76769327461,
  76711321385, 76652593993, 76593145101, 76532974541, 76472082159, 76410467819, 76348131406, 76285072814, 76221291952, 76156788744,
  76091563127, 76025615054, 75958944489, 75891551409, 75823435805, 75754597679, 75685037045, 75614753927, 75543748362, 75472020396,
  75399570086, 75326397499, 75252502710, 75177885804, 75102546875, 75026486025, 74949703364, 74872199010, 74793973087, 74715025727,
  74635357068, 74554967255, 74473856438, 74392024774, 74309472423, 74226199551, 74142206328, 74057492928, 73972059529, 73885906313,
  73799033470, 73711441201, 73623129710, 73534099202, 73444349882, 73353881955, 73262695629, 73170791109, 73078168601, 72984828314,
  72890770455, 72795995231, 72700502846, 72604293500, 72507367391, 72409724713, 72311365658, 72212290413, 72112499162, 72011992082,
  71910769347, 71808831125, 71706177577, 71602808861, 71498725126, 71393926518, 71288413176, 71182185231, 71075242806, 70967586014,
  70859214960, 70750129738, 70640330434, 70529817122, 70418589865, 70306648714, 70193993709, 70080624878, 69966542235, 69851745781,
  69736235504, 69620011378, 69503073361, 69385421394, 69267055404, 69147975299, 69028180970, 68907672290, 68786449113, 68664511273,
  68541858585, 68418490841, 68294407812, 68169609246, 68044094868, 67917864378, 67790917450, 67663253733, 67534872846, 67405774381,
  67275957901, 67145422937, 67014168990, 66882195525, 66749501973, 66616087728, 66481952145, 66347094540, 66211514185, 66075210310,
  65938182097, 65800428681, 65661949146, 65522742520, 65382807775, 65242143821, 65100749505, 64958623604, 64815764822, 64672171785,
  64527843034, 64382777017, 64236972084, 64090426473, 63943138303, 63795105556, 63646326064, 63496797482, 63346517255, 63195487506,
  63043710404, 62891187996, 62737922168, 62583914853, 62429167947, 62273684029, 62117464318, 61960510640, 61802824784, 61644408502,
  61485263509, 61325391482, 61164794061, 61003472849, 60841429366, 60678665140, 60515181661, 60350980381, 60186062715, 60020430040,
  59854083647, 59687024836, 59519254871, 59350774975, 59181586334, 59011690045, 58841087216, 58669778916, 58497766175, 58325049984,
  58151631292, 57977511011, 57802690010, 57627169067, 57450948971, 57274030471, 57096414274, 56918101046, 56739091410, 56559386624,
  56378988461, 56197897285, 56016113533, 55833637480, 55650469359, 55466609475, 55282057969, 55096814936, 54910881156, 54724256625,
  54536941291, 54348935055, 54160237767, 53970849230, 53780769197, 53589997500, 53398533789, 53206377661, 53013528659, 52819986411,
  52625750352, 52430819859, 52235194397, 52038873229, 51841856001, 51644142001, 51445730306, 51246619931, 51046809826, 50846298877,
  50645086063, 50443170135, 50240549772, 50037223584, 49833190108, 49628447978, 49422995578, 49216831212, 49009953105, 48802359661,
  48594049073, 48385019046, 48175267612, 47964792617, 47753591637, 47541662466, 47329002451, 47115609233, 46901479899, 46686611721,
  46471001770, 46254646981, 46037544188, 45819690064, 45601081112, 45381713716, 45161584106, 44940688352, 44719022372, 44496581868,
  44273362543, 44049359707, 43824568462, 43598983689, 43372600034, 43145411890, 42917413388, 42688598368, 42458960368, 42228492597,
  41997187997, 41765039012, 41532037667, 41298175535, 41063443687, 40827832642, 40591332312, 40353931929, 40115619995, 39876384092,
  39636210814, 39395085610, 39152992583, 38909914247, 38665831161, 38420721481, 38174560296, 37927317910, 37679599875, 37431414114,
  37182747248, 36933580293, 36683921190, 36433767058, 36183208593, 35932071494, 35680436048, 35428299242, 35175658024, 34922509299,
  34668849928, 34414676730, 34159986478, 33904769997, 33649029875, 33392762744, 33135965186, 32878633734, 32620764869, 32362348828,
  32103388184, 31843879256, 31583818318, 31323201562, 31062018665, 30800272188, 30537958166, 30275072543, 30011611211, 29747569995,
  29482944651, 29217730864, 28951917319, 28685506489, 28418493836, 28150874741, 27882644505, 27613798345, 27344419168, 27074575352,
  26804085559, 26532959401, 26261176599, 25988731653, 25715634350, 25441863602, 25167413615, 24892373506, 24616642083, 24340213165,
  24063080476, 23785237579, 23506677917, 23227394814, 22947398567, 22666665013, 22385187031, 22102957305, 21819986390, 21536248606,
  21251736162, 20966459767, 20680392483, 20393583503, 20105985968, 19817571622, 19528331460, 19238256204, 18947336358, 18655583032,
  18362965315, 18069472926, 17775095323, 17479821627, 17183663148, 16886585873, 16588577946, 16289627178, 15989755310, 15688933193,
  15387095444, 15084282612, 14780468223, 14475615163, 14169749291, 13862810447, 13554834055, 13245745720, 12935566643, 12624268032,
  12311829064, 11998233830, 11683458056, 11367476264, 11050269558, 10731814303, 10412085999, 10091060922, 9768706761, 9445019480,
  9119943748, 8793447736, 8465497886, 8136058464, 7805091275, 7472556539, 7138410702, 6802608337, 6465100107, 6125844564,
  5784769846, 5441814153, 5096910457, 4749985237, 4400957803, 4049739729, 3696232454, 3340330418, 2981902526, 2620807814,
  2256884178, 1889942033, 1519758859, 1146062994, 768522661, 386717393, 0]

private def eVec130 : List Nat :=
[0, 4175373, 8346593, 12513617, 16676401, 20834901, 24989075, 29138877, 33284266, 37425198,
  41561629, 45693516, 49820817, 53943489, 58061489, 62174774, 66283301, 70387028, 74485913, 78579913,
  82668987, 86753091, 90832184, 94906225, 98975170, 103038980, 107097611, 111151022, 115199172, 119242020,
  123279525, 127311644, 131338338, 135359566, 139375286, 143385458, 147390041, 151388995, 155382279, 159369853,
  163351678, 167327712, 171297916, 175262250, 179220675, 183173150, 187119636, 191060094, 194994484, 198922767,
  202844904, 206760856, 210670584, 214574050, 218471214, 222362038, 226246484, 230124513, 233996088, 237861169,
  241719719, 245571700, 249417075, 253255805, 257087853, 260913182, 264731754, 268543532, 272348480, 276146559,
  279937733, 283721966, 287499220, 291269460, 295032649, 298788750, 302537727, 306279545, 310014168, 313741559,
  317461682, 321174503, 324879986, 328578096, 332268796, 335952053, 339627831, 343296096, 346956812, 350609945,
  354255461, 357893324, 361523502, 365145959, 368760662, 372367577, 375966669, 379557907, 383141255, 386716680,
  390284150, 393843631, 397395090, 400938494, 404473810, 408001006, 411520050, 415030908, 418533549, 422027940,
  425514049, 428991845, 432461295, 435922369, 439375034, 442819259, 446255014, 449682265, 453100984, 456511139,
  459912699, 463305633, 466689911, 470065503, 473432379, 476790507, 480139860, 483480406, 486812115, 490134959,
  493448908, 496753932, 500050003, 503337091, 506615167, 509884203, 513144170, 516395039, 519636782, 522869371,
  526092778, 529306975, 532511933, 535707625, 538894024, 542071101, 545238831, 548397185, 551546136, 554685658,
  557815723, 560936306, 564047380, 567148917, 570240893, 573323280, 576396054, 579459187, 582512655, 585556431,
  588590491, 591614809, 594629360, 597634119, 600629061, 603614161, 606589395, 609554738, 612510166, 615455655,
  618391180, 621316718, 624232245, 627137737, 630033171, 632918524, 635793771, 638658891, 641513860, 644358656,
  647193255, 650017635, 652831774, 655635650, 658429240, 661212523, 663985476, 666748078, 669500307, 672242143,
  674973563, 677694547, 680405073, 683105121, 685794670, 688473699, 691142189, 693800118, 696447467, 699084215,
  701710344, 704325832, 706930660, 709524810, 712108261, 714680995, 717242992, 719794234, 722334702, 724864377,
  727383242, 729891276, 732388463, 734874785, 737350223, 739814760, 742268378, 744711060, 747142788, 749563546,
  751973316, 754372081, 756759825, 759136531, 761502183, 763856764, 766200258, 768532650, 770853922, 773164061,
  775463049, 777750871, 780027513, 782292959, 784547195, 786790204, 789021973, 791242486, 793451730, 795649691,
  797836353, 800011703, 802175728, 804328413, 806469744, 808599709, 810718295, 812825487, 814921273, 817005641,
  819078577, 821140069, 823190104, 825228671, 827255756, 829271349, 831275437, 833268008, 835249051, 837218555,
  839176508, 841122900, 843057718, 844980953, 846892594, 848792630, 850681050, 852557845, 854423004, 856276518,
  858118376, 859948569, 861767087, 863573921, 865369062, 867152500, 868924227, 870684233, 872432511, 874169051,
  875893845, 877606885, 879308163, 880997671, 882675400, 884341344, 885995494, 887637844, 889268386, 890887113,
  892494018, 894089094, 895672334, 897243733, 898803283, 900350978, 901886812, 903410779, 904922874, 906423090,
  907911422, 909387865, 910852413, 912305062, 913745805, 915174639, 916591559, 917996559, 919389637, 920770786,
  922140004, 923497286, 924842628, 926176027, 927497479, 928806980, 930104527, 931390118, 932663749, 933925416,
  935175118, 936412852, 937638615, 938852406, 940054221, 941244058, 942421917, 943587795, 944741690, 945883601,
  947013526, 948131465, 949237417, 950331380, 951413353, 952483336, 953541329, 954587331, 955621342, 956643361,
  957653390, 958651427, 959637474, 960611530, 961573597, 962523675, 963461765, 964387867, 965301984, 966204117,
  967094266, 967972434, 968838622, 969692832, 970535066, 971365326, 972183614, 972989933, 973784285, 974566673,
  975337100, 976095569, 976842082, 977576643, 978299256, 979009923, 979708649, 980395436, 981070290, 981733213,
  982384211, 983023287, 983650446, 984265693, 984869031, 985460467, 986040004, 986607648, 987163404, 987707278,
  988239274, 988759400, 989267659, 989764059, 990248604, 990721302, 991182159, 991631180, 992068373, 992493744,
  992907299, 993309047, 993698993, 994077145, 994443510, 994798096, 995140910, 995471959, 995791252, 996098797,
  996394601, 996678672, 996951020, 997211652, 997460576, 997697802, 997923339, 998137194, 998339378, 998529898,
  998708765, 998875988, 999031577, 999175540, 999307888, 999428630, 999537777, 999635339, 999721325, 999795746,
  999858613, 999909935, 999949724, 999977991, 999994746, 1000000000, 999993765, 999976051, 999946870, 999906234,
  999854154, 999790642, 999715709, 999629368, 999531631, 999422510, 999302018, 999170166, 999026967, 998872435,
  998706581, 998529420, 998340963, 998141225, 997930218, 997707956, 997474453, 997229722, 996973777, 996706632,
  996428301, 996138798, 995838138, 995526335, 995203404, 994869359, 994524215, 994167987, 993800690, 993422339,
  993032949, 992632537, 992221117, 991798705, 991365317, 990920968, 990465675, 989999454, 989522321, 989034292,
  988535384, 988025613, 987504997, 986973551, 986431293, 985878239, 985314408, 984739816, 984154480, 983558418,
  982951648, 982334187, 981706052, 981067263, 980417836, 979757791, 979087145, 978405916, 977714123, 977011784,
  976298918, 975575544, 974841681, 974097347, 973342561, 972577343, 971801712, 971015686, 970219286, 969412531,
  968595441, 967768034, 966930332, 966082353, 965224118, 964355647, 963476959, 962588075, 961689016, 960779801,
  959860452, 958930988, 957991430, 957041799, 956082116, 955112402, 954132677, 953142962, 952143280, 951133649,
  950114093, 949084633, 948045289, 946996083, 945937036, 944868171, 943789509, 942701072, 941602881, 940494958,
  939377326, 938250005, 937113019, 935966390, 934810139, 933644289, 932468862, 931283880, 930089366, 928885343,
  927671832, 926448857, 925216440, 923974604, 922723371, 921462765, 920192807, 918913522, 917624932, 916327059,
  915019928, 913703561, 912377983, 911043216, 909699285, 908346213, 906984026, 905612747, 904232402, 902843014,
  901444609, 900037212, 898620848, 897195543, 895761321, 894318209, 892866233, 891405418, 889935790, 888457375,
  886970201, 885474292, 883969676, 882456379, 880934429, 879403851, 877864672, 876316920, 874760622, 873195805,
  871622497, 870040724, 868450513, 866851894, 865244893, 863629537, 862005855, 860373875, 858733624, 857085130,
  855428422, 853763526, 852090472, 850409288, 848720002, 847022641, 845317235, 843603812, 841882399, 840153026,
  838415721, 836670513, 834917430, 833156500, 831387752, 829611215, 827826917, 826034887, 824235154, 822427746,
  820612693, 818790022, 816959762, 815121943, 813276592, 811423739, 809563413, 807695642, 805820455, 803937880,
  802047947, 800150683, 798246119, 796334282, 794415202, 792488906, 790555425, 788614785, 786667017, 784712148,
  782750207, 780781223, 778805225, 776822241, 774832299, 772835428, 770831657, 768821014, 766803527, 764779225,
  762748136, 760710288, 758665710, 756614430, 754556477, 752491878, 750420661, 748342855, 746258488, 744167587,
  742070181, 739966298, 737855966, 735739211, 733616063, 731486549, 729350697, 727208533, 725060087, 722905385,
  720744455, 718577325, 716404021, 714224571, 712039003, 709847343, 707649619, 705445858, 703236087, 701020333,
  698798622, 696570983, 694337441, 692098023, 689852756, 687601667, 685344783, 683082128, 680813731, 678539635,
  676259885, 673974523, 671683593, 669387137, 667085199, 664777819, 662465041, 660146906, 657823455, 655494728,
  653160767, 650821611, 648477301, 646127876, 643773376, 641413840, 639049305, 636679812, 634305397, 631926100,
  629541957, 627153005, 624759282, 622360824, 619957668, 617549851, 615137406, 612720371, 610298781, 607872671,
  605442075, 603007028, 600567564, 598123717, 595675522, 593223010, 590766216, 588305173, 585839913, 583370469,
  580896872, 578419155, 575937349, 573451487, 570961598, 568467715, 565969867, 563468086, 560962401, 558452843,
  555939442, 553422226, 550901225, 548376469, 545847986, 543315805, 540779955, 538240463, 535697358, 533150667,
  530600418, 528046639, 525489356, 522928597, 520364387, 517796755, 515225726, 512651326, 510073581, 507492517,
  504908160, 502320534, 499729665, 497135578, 494538298, 491937848, 489334255, 486727541, 484117730, 481504848,
  478888916, 476269959, 473648000, 471023062, 468395168, 465764341, 463130603, 460493976, 457854483, 455212147,
  452566987, 449919028, 447268289, 444614793, 441958560, 439299612, 436637970, 433973654, 431306684, 428637082,
  425964867, 423290060, 420612681, 417932749, 415250283, 412565304, 409877831, 407187883, 404495479, 401800638,
  399103378, 396403719, 393701678, 390997275, 388290526, 385581451, 382870067, 380156392, 377440443, 374722238,
  372001795, 369279130, 366554261, 363827204, 361097977, 358366596, 355633078, 352897439, 350161800, 347426161,
  344690522, 341954883, 339219244, 336483605, 333747966, 331012327, 328276688, 325541049, 322805410, 320069771,
  317334132, 314598493, 311862854, 309127215, 306391576, 303655937, 300920298, 298184659, 295449020, 292713381,
  289977742, 287242103, 284506464, 281770825, 279035186, 276299547, 273563908, 270828269, 268092630, 265356991,
  262621352, 259885713, 257150074, 254414435, 251678796, 248943157, 246207518, 243471879, 240736240, 238000601,
  235264962, 232529323, 229793684, 227058045, 224322406, 221586767, 218851128, 216115489, 213379850, 210644211,
  207908572, 205172933, 202437294, 199701655, 196966016, 194230377, 191494738, 188759099, 186023460, 183287821,
  180552182, 177816543, 175080904, 172345265, 169609626, 166873987, 164138348, 161402709, 158667070, 155931431,
  153195792, 150460153, 147724514, 144988875, 142253236, 139517597, 136781958, 134046319, 131310680, 128575041,
  125839402, 123103763, 120368124, 117632485, 114896846, 112161207, 109425568, 106689929, 103954290, 101218651,
  98483012, 95747373, 93011734, 90276095, 87540456, 84804817, 82069178, 79333539, 76597900, 73862261,
  71126622, 68390983, 65655344, 62919705, 60184066, 57448427, 54712788, 51977149, 49241510, 46505871,
  43770232, 41034593, 38298954, 35563315, 32827676, 30092037, 27356398, 24620759, 21885120, 19149480,
  16413840, 13678200, 10942560, 8206920, 5471280, 2735640, 0]

private def u130 : List Nat :=
[0, 336978202, 673236897, 1008776087, 1343595772, 1677695952, 2011076626, 2343737795, 2675679460, 3006901619,
  3337404272, 3667187420, 3996251062, 4324595199, 4652219831, 4979124958, 5305310579, 5630776694, 5955523304, 6279550408,
  6602858007, 6925446100, 7247314688, 7568463771, 7888893348, 8208603419, 8527593985, 8845865045, 9163416600, 9480248649,
  9796361194, 10111754232, 10426427765, 10740381792, 11053616314, 11366131331, 11677926842, 11989002848, 12299359349, 12608996344,
  12917913834, 13226111818, 13533590297, 13840349271, 14146388740, 14451708704, 14756309162, 15060190115, 15363351563, 15665793506,
  15967515944, 16268518877, 16568802305, 16868366229, 17167210647, 17465335561, 17762740970, 18059426874, 18355393274, 18650640169,
  18945167559, 19238975446, 19532063827, 19824432704, 20116082076, 20407011944, 20697222308, 20986713167, 21275484522, 21563536374,
  21850868721, 22137481564, 22423374902, 22708548736, 22993003066, 23276737892, 23559753214, 23842049033, 24123625347, 24404482157,
  24684619463, 24964037265, 25242735563, 25520714356, 25797973645, 26074513431, 26350333712, 26625434489, 26899815762, 27173477530,
  27446419794, 27718642554, 27990145809, 28260929561, 28530993808, 28800338550, 29068963787, 29336869520, 29604055748, 29870522471,
  30136269689, 30401297402, 30665605611, 30929194314, 31192063512, 31454213205, 31715643392, 31976354074, 32236345250, 32495616921,
  32754169087, 33012001746, 33269114899, 33525508546, 33781182687, 34036137322, 34290372450, 34543888072, 34796684187, 35048760797,
  35300117899, 35550755494, 35800673582, 36049872163, 36298351237, 36546110804, 36793150864, 37039471417, 37285072463, 37529954001,
  37774116032, 38017558555, 38260281571, 38502285079, 38743569080, 38984133573, 39223978559, 39463104038, 39701510009, 39939196472,
  40176163428, 40412410876, 40647938817, 40882747251, 41116836177, 41350205596, 41582855508, 41814785914, 42045996813, 42276488205,
  42506260091, 42735312470, 42963645343, 43191258710, 43418152571, 43644326927, 43869781778, 44094517123, 44318532963, 44541829298,
  44764406129, 44986263455, 45207401277, 45427819596, 45647518411, 45866497723, 46084757533, 46302297839, 46519118643, 46735219945,
  46950601745, 47165264043, 47379206840, 47592430135, 47804933929, 48016718223, 48227783016, 48438128310, 48647754103, 48856660396,
  49064847189, 49272314483, 49479062277, 49685090572, 49890399368, 50094988664, 50298858461, 50502008760, 50704439559, 50906150859,
  51107142660, 51307414962, 51506967764, 51705801067, 51903914871, 52101309175, 52297983979, 52493939283, 52689175087, 52883691392,
  53077488195, 53270565497, 53462923298, 53654561597, 53845480394, 54035679689, 54225159481, 54413919770, 54601960555, 54789281836,
  54975883613, 55161765884, 55346928650, 55531371910, 55715095663, 55898099909, 56080384647, 56261949877, 56442795598, 56622921810,
  56802328512, 56981015704, 57158983385, 57336231556, 57512760214, 57688569359, 57863658991, 58038029109, 58211679713, 58384610802,
  58556822376, 58728314435, 58899086978, 59069140004, 59238473514, 59407087507, 59574981983, 59742156940, 59908612379, 60074348300,
  60239364703, 60403661587, 60567238952, 60730096799, 60892235127, 61053653936, 61214353226, 61374332997, 61533593250, 61692133985,
  61849955203, 62007056902, 62163439084, 62319101749, 62474044897, 62628268529, 62781772646, 62934557248, 63086622336, 63237967911,
  63388593974, 63538500525, 63687687565, 63836155096, 63983903118, 64130931634, 64277240642, 64422830145, 64567700144, 64711850640,
  64855281635, 64997993130, 65139985126, 65281257625, 65421810628, 65561644137, 65700758153, 65839152678, 65976827713, 66113783260,
  66250019321, 66385535897, 66520332990, 66654410600, 66787768730, 66920407381, 67052326554, 67183526251, 67314006473, 67443767221,
  67572808496, 67701130300, 67828732633, 67955615496, 68081778890, 68207222815, 68331947271, 68455952259, 68579237779, 68701803831,
  68823650414, 68944777529, 69065185173, 69184873347, 69303842050, 69422091280, 69539621036, 69656431317, 69772522121, 69887893447,
  70002545293, 70116477656, 70229690535, 70342183927, 70453957829, 70565012240, 70675347156, 70784962575, 70893858494, 71002034909,
  71109491818, 71216229218, 71322247106, 71427545478, 71532124333, 71635983664, 71739123470, 71841543748, 71943244494, 72044225704,
  72144487376, 72244029506, 72342852092, 72440955130, 72538338617, 72635002550, 72730946926, 72826171742, 72920676996, 73014462685,
  73107528807, 73199875359, 73291502339, 73382409746, 73472597577, 73562065831, 73650814507, 73738843603, 73826153118, 73912743052,
  73998613404, 74083764173, 74168195360, 74251906965, 74334898989, 74417171430, 74498724291, 74579557573, 74659671277, 74739065405,
  74817739959, 74895694941, 74972930354, 75049446200, 75125242483, 75200319206, 75274676373, 75348313988, 75421232055, 75493430578,
  75564909562, 75635669013, 75705708935, 75775029334, 75843630216, 75911511587, 75978673453, 76045115821, 76110838697, 76175842089,
  76240126003, 76303690447, 76366535428, 76428660954, 76490067032, 76550753670, 76610720876, 76669968659, 76728497026, 76786305985,
  76843395544, 76899765712, 76955416496, 77010347905, 77064559946, 77118052627, 77170825956, 77222879940, 77274214586, 77324829901,
  77374725892, 77423902565, 77472359925, 77520097978, 77567116729, 77613416183, 77658996343, 77703857212, 77747998793, 77791421087,
  77834124095, 77876107817, 77917372252, 77957917398, 77997743252, 78036849810, 78075237065, 78112905011, 78149853639, 78186082938,
  78221592897, 78256383502, 78290454737, 78323806587, 78356439034, 78388352059, 78419545643, 78450019765, 78479774405, 78508809541,
  78537125151, 78564721213, 78591597705, 78617754604, 78643191888, 78667909534, 78691907521, 78715185826, 78737744428, 78759583305,
  78780702437, 78801101804, 78820781387, 78839741167, 78857981127, 78875501249, 78892301517, 78908381917, 78923742434, 78938383055,
  78952303769, 78965504564, 78977985432, 78989746364, 79000787353, 79011108393, 79020709480, 79029590610, 79037751782, 79045192996,
  79051914253, 79057915555, 79063196907, 79067758314, 79071599783, 79074721323, 79077122944, 79078804658, 79079766478, 79080008418,
  79079530495, 79078332726, 79076415131, 79073777730, 79070420544, 79066343597, 79061546914, 79056030521, 79049794444, 79042838712,
  79035163354, 79026768401, 79017653884, 79007819836, 78997266291, 78985993283, 78974000847, 78961289020, 78947857838, 78933707339,
  78918837560, 78903248541, 78886940320, 78869912937, 78852166432, 78833700844, 78814516213, 78794612579, 78773989982, 78752648461,
  78730588057, 78707808807, 78684310751, 78660093926, 78635158369, 78609504116, 78583131203, 78556039664, 78528229531, 78499700836,
  78470453609, 78440487879, 78409803672, 78378401012, 78346279922, 78313440422, 78279882530, 78245606261, 78210611627, 78174898637,
  78138467297, 78101317610, 78063449575, 78024863187, 77985558437, 77945535311, 77904793792, 77863333857, 77821155478, 77778258623,
  77734643251, 77690309320, 77645256777, 77599485565, 77552995619, 77505786867, 77457859229, 77409212617, 77359846933, 77309762071,
  77258957916, 77207434341, 77155191209, 77102228370, 77048545664, 76994142916, 76939019937, 76883176523, 76826612454, 76769327492,
  76711321416, 76652594024, 76593145132, 76532974572, 76472082190, 76410467849, 76348131436, 76285072844, 76221291982, 76156788774,
  76091563157, 76025615084, 75958944519, 75891551439, 75823435835, 75754597709, 75685037075, 75614753957, 75543748392, 75472020426,
  75399570116, 75326397529, 75252502740, 75177885834, 75102546905, 75026486055, 74949703393, 74872199039, 74793973116, 74715025756,
  74635357097, 74554967284, 74473856467, 74392024803, 74309472452, 74226199580, 74142206357, 74057492957, 73972059558, 73885906342,
  73799033499, 73711441230, 73623129739, 73534099231, 73444349911, 73353881983, 73262695657, 73170791137, 73078168629, 72984828342,
  72890770483, 72795995259, 72700502874, 72604293528, 72507367419, 72409724741, 72311365686, 72212290441, 72112499190, 72011992110,
  71910769375, 71808831153, 71706177604, 71602808888, 71498725153, 71393926545, 71288413203, 71182185258, 71075242833, 70967586041,
  70859214987, 70750129765, 70640330461, 70529817149, 70418589892, 70306648741, 70193993736, 70080624905, 69966542261, 69851745807,
  69736235530, 69620011404, 69503073387, 69385421420, 69267055430, 69147975325, 69028180996, 68907672316, 68786449139, 68664511299,
  68541858611, 68418490867, 68294407838, 68169609271, 68044094893, 67917864403, 67790917475, 67663253758, 67534872871, 67405774406,
  67275957926, 67145422962, 67014169015, 66882195550, 66749501998, 66616087753, 66481952170, 66347094564, 66211514209, 66075210334,
  65938182121, 65800428705, 65661949170, 65522742544, 65382807799, 65242143845, 65100749529, 64958623628, 64815764846, 64672171809,
  64527843058, 64382777040, 64236972107, 64090426496, 63943138326, 63795105579, 63646326087, 63496797505, 63346517278, 63195487529,
  63043710427, 62891188019, 62737922191, 62583914876, 62429167970, 62273684051, 62117464340, 61960510662, 61802824806, 61644408524,
  61485263531, 61325391504, 61164794083, 61003472871, 60841429388, 60678665162, 60515181683, 60350980403, 60186062736, 60020430061,
  59854083668, 59687024857, 59519254892, 59350774996, 59181586355, 59011690066, 58841087237, 58669778937, 58497766196, 58325050005,
  58151631312, 57977511031, 57802690030, 57627169087, 57450948991, 57274030491, 57096414294, 56918101066, 56739091430, 56559386644,
  56378988481, 56197897305, 56016113553, 55833637499, 55650469378, 55466609494, 55282057988, 55096814955, 54910881175, 54724256644,
  54536941310, 54348935074, 54160237786, 53970849249, 53780769216, 53589997518, 53398533807, 53206377679, 53013528677, 52819986429,
  52625750370, 52430819877, 52235194415, 52038873247, 51841856019, 51644142019, 51445730324, 51246619948, 51046809843, 50846298894,
  50645086080, 50443170152, 50240549789, 50037223601, 49833190125, 49628447995, 49422995595, 49216831229, 49009953121, 48802359677,
  48594049089, 48385019062, 48175267628, 47964792633, 47753591653, 47541662482, 47329002467, 47115609249, 46901479915, 46686611737,
  46471001785, 46254646996, 46037544203, 45819690079, 45601081127, 45381713731, 45161584121, 44940688367, 44719022387, 44496581883,
  44273362558, 44049359721, 43824568476, 43598983703, 43372600048, 43145411904, 42917413402, 42688598382, 42458960382, 42228492611,
  41997188011, 41765039026, 41532037680, 41298175548, 41063443700, 40827832655, 40591332325, 40353931942, 40115620008, 39876384105,
  39636210827, 39395085623, 39152992596, 38909914260, 38665831173, 38420721493, 38174560308, 37927317922, 37679599887, 37431414126,
  37182747260, 36933580305, 36683921202, 36433767070, 36183208605, 35932071505, 35680436059, 35428299253, 35175658035, 34922509310,
  34668849939, 34414676741, 34159986489, 33904770008, 33649029886, 33392762755, 33135965196, 32878633744, 32620764879, 32362348838,
  32103388194, 31843879266, 31583818328, 31323201572, 31062018675, 30800272198, 30537958176, 30275072552, 30011611220, 29747570004,
  29482944660, 29217730873, 28951917328, 28685506498, 28418493845, 28150874750, 27882644514, 27613798354, 27344419176, 27074575360,
  26804085567, 26532959409, 26261176607, 25988731661, 25715634358, 25441863610, 25167413623, 24892373514, 24616642091, 24340213172,
  24063080483, 23785237586, 23506677924, 23227394821, 22947398574, 22666665020, 22385187038, 22102957312, 21819986397, 21536248613,
  21251736168, 20966459773, 20680392489, 20393583509, 20105985974, 19817571628, 19528331466, 19238256210, 18947336364, 18655583038,
  18362965321, 18069472931, 17775095328, 17479821632, 17183663153, 16886585878, 16588577951, 16289627183, 15989755315, 15688933198,
  15387095449, 15084282617, 14780468227, 14475615167, 14169749295, 13862810451, 13554834059, 13245745724, 12935566647, 12624268036,
  12311829068, 11998233834, 11683458060, 11367476267, 11050269561, 10731814306, 10412086002, 10091060925, 9768706764, 9445019483,
  9119943751, 8793447739, 8465497889, 8136058467, 7805091277, 7472556541, 7138410704, 6802608339, 6465100109, 6125844566,
  5784769848, 5441814155, 5096910459, 4749985239, 4400957805, 4049739730, 3696232455, 3340330419, 2981902527, 2620807815,
  2256884179, 1889942034, 1519758860, 1146062995, 768522662, 386717394, 0]

private def c169_out : List Nat :=
[0, 326866351, 653073031, 978619685, 1303505961, 1627731509, 1951295982, 2274199033, 2596440320, 2918019500,
  3238936234, 3559190184, 3878781015, 4197708393, 4515971987, 4833571467, 5150506505, 5466776775, 5782381953, 6097321718,
  6411595749, 6725203729, 7038145341, 7350420270, 7662028205, 7972968834, 8283241849, 8592846942, 8901783809, 9210052146,
  9517651651, 9824582025, 10130842970, 10436434189, 10741355388, 11045606274, 11349186556, 11652095944, 11954334151, 12255900891,
  12556795880, 12857018835, 13156569475, 13455447522, 13753652697, 14051184725, 14348043331, 14644228242, 14939739188, 15234575899,
  15528738107, 15822225546, 16115037951, 16407175059, 16698636608, 16989422338, 17279531991, 17568965309, 17857722038, 18145801923,
  18433204711, 18719930152, 19005977996, 19291347995, 19576039903, 19860053474, 20143388465, 20426044634, 20708021739, 20989319542,
  21269937804, 21549876289, 21829134762, 22107712989, 22385610737, 22662827776, 22939363875, 23215218807, 23490392345, 23764884263,
  24038694337, 24311822344, 24584268062, 24856031271, 25127111752, 25397509287, 25667223660, 25936254656, 26204602061, 26472265662,
  26739245249, 27005540611, 27271151539, 27536077826, 27800319265, 28063875651, 28326746781, 28588932451, 28850432461, 29111246610,
  29371374699, 29630816530, 29889571906, 30147640632, 30405022513, 30661717357, 30917724971, 31173045164, 31427677747, 31681622530,
  31934879327, 32187447951, 32439328216, 32690519939, 32941022936, 33190837025, 33439962026, 33688397759, 33936144045, 34183200706,
  34429567565, 34675244447, 34920231178, 35164527584, 35408133492, 35651048731, 35893273131, 36134806522, 36375648736, 36615799606,
  36855258965, 37094026647, 37332102489, 37569486326, 37806177996, 38042177338, 38277484191, 38512098395, 38746019792, 38979248224,
  39211783534, 39443625566, 39674774165, 39905229177, 40134990448, 40364057826, 40592431160, 40820110299, 41047095094, 41273385395,
  41498981055, 41723881927, 41948087864, 42171598721, 42394414353, 42616534617, 42837959369, 43058688468, 43278721772, 43498059141,
  43716700436, 43934645517, 44151894247, 44368446488, 44584302104, 44799460959, 45013922918, 45227687848, 45440755614, 45653126085,
  45864799129, 46075774614, 46286052411, 46495632390, 46704514422, 46912698379, 47120184134, 47326971561, 47533060534, 47738450928,
  47943142618, 48147135481, 48350429394, 48553024236, 48754919884, 48956116219, 49156613120, 49356410468, 49555508144, 49753906031,
  49951604011, 50148601969, 50344899788, 50540497354, 50735394552, 50929591269, 51123087391, 51315882807, 51507977405, 51699371074,
  51890063704, 52080055185, 52269345409, 52457934267, 52645821652, 52833007458, 53019491578, 53205273906, 53390354338, 53574732770,
  53758409098, 53941383219, 54123655031, 54305224433, 54486091323, 54666255602, 54845717169, 55024475926, 55202531775, 55379884617,
  55556534356, 55732480895, 55907724138, 56082263990, 56256100357, 56429233144, 56601662258, 56773387606, 56944409096, 57114726636,
  57284340135, 57453249503, 57621454650, 57788955487, 57955751924, 58121843874, 58287231249, 58451913961, 58615891925, 58779165054,
  58941733262, 59103596465, 59264754578, 59425207517, 59584955199, 59743997540, 59902334458, 60059965871, 60216891697, 60373111855,
  60528626265, 60683434846, 60837537518, 60990934201, 61143624816, 61295609285, 61446887529, 61597459470, 61747325030, 61896484132,
  62044936698, 62192682652, 62339721918, 62486054419, 62631680080, 62776598825, 62920810580, 63064315269, 63207112818, 63349203152,
  63490586198, 63631261882, 63771230131, 63910490871, 64049044031, 64186889537, 64324027318, 64460457303, 64596179419, 64731193596,
  64865499763, 64999097850, 65131987787, 65264169504, 65395642932, 65526408002, 65656464646, 65785812795, 65914452382, 66042383339,
  66169605599, 66296119095, 66421923761, 66547019532, 66671406342, 66795084126, 66918052819, 67040312357, 67161862677, 67282703715,
  67402835409, 67522257696, 67640970514, 67758973802, 67876267499, 67992851544, 68108725878, 68223890441, 68338345174, 68452090019,
  68565124918, 68677449813, 68789064647, 68899969364, 69010163908, 69119648224, 69228422257, 69336485952, 69443839256, 69550482115,
  69656414477, 69761636290, 69866147501, 69969948060, 70073037916, 70175417019, 70277085320, 70378042770, 70478289320, 70577824922,
  70676649529, 70774763093, 70872165569, 70968856910, 71064837072, 71160106009, 71254663677, 71348510031, 71441645029, 71534068627,
  71625780783, 71716781455, 71807070601, 71896648179, 71985514149, 72073668470, 72161111103, 72247842007, 72333861143, 72419168472,
  72503763955, 72587647553, 72670819229, 72753278944, 72835026660, 72916062340, 72996385947, 73075997443, 73154896791, 73233083954,
  73310558895, 73387321577, 73463371962, 73538710014, 73613335696, 73687248970, 73760449799, 73832938145, 73904713971, 73975777238,
  74046127908, 74115765941, 74184691299, 74252903941, 74320403827, 74387190916, 74453265166, 74518626534, 74583274977, 74647210450,
  74710432908, 74772942305, 74834738592, 74895821722, 74956191644, 75015848309, 75074791666, 75133021664, 75190538251, 75247341376,
  75303430986, 75358807029, 75413469453, 75467418205, 75520653233, 75573174485, 75624981910, 75676075456, 75726455072, 75776120707,
  75825072311, 75873309835, 75920833230, 75967642447, 76013737440, 76059118161, 76103784565, 76147736606, 76190974241, 76233497426,
  76275306119, 76316400279, 76356779866, 76396444842, 76435395168, 76473630808, 76511151726, 76547957888, 76584049260, 76619425811,
  76654087510, 76688034328, 76721266237, 76753783210, 76785585222, 76816672248, 76847044266, 76876701255, 76905643195, 76933870067,
  76961381854, 76988178540, 77014260110, 77039626551, 77064277851, 77088214000, 77111434987, 77133940805, 77155731446, 77176806904,
  77197167175, 77216812254, 77235742139, 77253956828, 77271456320, 77288240616, 77304309717, 77319663624, 77334302340, 77348225869,
  77361434215, 77373927382, 77385705376, 77396768203, 77407115870, 77416748383, 77425665750, 77433867977, 77441355073, 77448127045,
  77454183901, 77459525649, 77464152296, 77468063850, 77471260317, 77473741705, 77475508020, 77476559267, 77476895452, 77476516578,
  77475422649, 77473613667, 77471089634, 77467850549, 77463896411, 77459227218, 77453842964, 77447743644, 77440929249, 77433399770,
  77425155193, 77416195505, 77406520688, 77396130722, 77385025584, 77373205249, 77360669688, 77347418869, 77333452755, 77318771307,
  77303374481, 77287262228, 77270434496, 77252891228, 77234632361, 77215657826, 77195967550, 77175561454, 77154439451, 77132601449,
  77110047348, 77086777040, 77062790410, 77038087334, 77012667679, 76986531302, 76959678050, 76932107760, 76903820256, 76874815349,
  76845092836, 76814652529, 76783494253, 76751617846, 76719023158, 76685710053, 76651678404, 76616928103, 76581459048, 76545271149,
  76508364327, 76470738514, 76432393653, 76393329696, 76353546606, 76313044356, 76271822927, 76229882310, 76187222504, 76143843518,
  76099745368, 76054928079, 76009391683, 75963136219, 75916161735, 75868468284, 75820055926, 75770924728, 75721074763, 75670506110,
  75619218853, 75567213081, 75514488890, 75461046379, 75406885652, 75352006817, 75296409986, 75240095276, 75183062805, 75125312697,
  75066845077, 75007660077, 74947757839, 74887138507, 74825802226, 74763749142, 74700979401, 74637493150, 74573290536, 74508371707,
  74442736813, 74376386004, 74309319429, 74241537234, 74173039565, 74103826566, 74033898377, 73963255138, 73891896985, 73819824051,
  73747036466, 73673534356, 73599317844, 73524387048, 73448742082, 73372383056, 73295310076, 73217523244, 73139022655, 73059808399,
  72979880558, 72899239208, 72817884417, 72735816247, 72653034750, 72569539971, 72485331945, 72400410699, 72314776251, 72228428609,
  72141367769, 72053593718, 71965106433, 71875905877, 71785992002, 71695364748, 71604024040, 71511969791, 71419201898, 71325720246,
  71231524702, 71136615119, 71040991333, 70944653162, 70847600408, 70749832853, 70651350260, 70552152372, 70452238912, 70351609580,
  70250264055, 70148201992, 70045423022, 69941926751, 69837712758, 69732780595, 69627129784, 69520759817, 69413670155, 69305860224,
  69197329417, 69088077089, 68978102559, 68867405103, 68755983955, 68643838304, 68530967291, 68417370006, 68303045484, 68187992702,
  68072210576, 67955697955, 67838453614, 67720476250, 67601764474, 67482316801, 67362131640, 67241207281, 67119541876, 66997133412,
  66873983471, 66750093673, 66625465549, 66500100509, 66374000001, 66247165448, 66119598801, 65991300968, 65862273326, 65732517228,
  65602033999, 65470824938, 65338891319, 65206234389, 65072855369, 64938755417, 64803935701, 64668397361, 64532141511, 64395169237,
  64257481599, 64119079591, 63979964219, 63840136459, 63699597260, 63558347543, 63416388162, 63273719981, 63130343837, 62986260536,
  62841470856, 62695975546, 62549775325, 62402870881, 62255262833, 62106951810, 61957938411, 61808223203, 61657806722, 61506689474,
  61354872451, 61202357045, 61049143566, 60895232378, 60740623725, 60585317816, 60429314917, 60272615166, 60115218668, 59957126054,
  59798337353, 59638852556, 59478671617, 59317794454, 59156220945, 58993950929, 58830984308, 58667320842, 58502960248, 58337902204,
  58172146450, 58005692578, 57838540134, 57670688732, 57502137828, 57332887172, 57162936239, 56992284339, 56820930733, 56648874632,
  56476115195, 56302651652, 56128483055, 55953608400, 55778026627, 55601736618, 55424737328, 55247027517, 55068605883, 54889471059,
  54709621815, 54529056755, 54347774105, 54165772341, 53983049793, 53799604579, 53615434982, 53430538940, 53244914612, 53058559728,
  52871472156, 52683649608, 52495089684, 52305789907, 52115747668, 51924960225, 51733424739, 51541138248, 51348097663, 51154299774,
  50959741197, 50764418545, 50568328123, 50371466070, 50173828350, 49975410738, 49776208809, 49576217928, 49375433231, 49173849613,
  48971461707, 48768263934, 48564250321, 48359414565, 48153750005, 47947249583, 47739905806, 47531710702, 47322655762, 47112731905,
  46901929326, 46690237444, 46477644782, 46264138810, 46049705754, 45834330314, 45617995319, 45400681210, 45182364714, 44963658677,
  44744622938, 44525284743, 44305549671, 44085415919, 43864877398, 43643936533, 43422591465, 43200840314, 42978681179, 42756107753,
  42533122487, 42309723420, 42085908571, 41861675938, 41637018975, 41411931053, 41186419214, 40960490585, 40734124555, 40507314265,
  40280076263, 40052403656, 39824298984, 39595783937, 39366822739, 39137408245, 38907542948, 38677234275, 38446470022, 38215247758,
  37983565014, 37751419313, 37518808135, 37285734035, 37052194464, 36818181668, 36583692991, 36348731020, 36113293068, 35877387054,
  35640999597, 35404111709, 35166731330, 34928855575, 34690575138, 34451715715, 34212357589, 33972497746, 33732133129, 33491260641,
  33249877140, 33007979441, 32765564314, 32522622582, 32279156828, 32035163681, 31790639720, 31545581475, 31299985422, 31053841796,
  30807153165, 30559915844, 30312126104, 30063780132, 29814867603, 29565391072, 29315346570, 29064730038, 28813537363, 28561764365,
  28309406796, 28056460336, 27802913666, 27548769254, 27294022557, 27038668951, 26782703731, 26526122110, 26269006990, 26011426742,
  25753200023, 25494336439, 25234815706, 24974632317, 24713796053, 24452285820, 24190095818, 23927315157, 23663842637, 23399672072,
  23134797177, 22869211508, 22602908502, 22335881474, 22068140713, 21799662049, 21530438352, 21260462297, 20989744430, 20718259061,
  20445998391, 20172973119, 19899156297, 19624597107, 19349248680, 19073082749, 18796090298, 18518262037, 18239588457, 17960080656,
  17679707710, 17398459324, 17116324943, 16833293673, 16549376810, 16264540324, 15978772343, 15692060662, 15404427005, 15115842203,
  14826240855, 14535663489, 14244083611, 13951464086, 13657830749, 13363123417, 13067377489, 12770518543, 12472567753, 12173496298,
  11873283325, 11571912892, 11269360691, 10965601208, 10660615509, 10354379918, 10046869892, 9738061660, 9427922863, 9116449411,
  8803585916, 8489300488, 8173559503, 7856327155, 7537565172, 7217233689, 6895289058, 6571685751, 6246374316, 5919313181,
  5590430342, 5259663843, 4926946476, 4592204515, 4255357034, 3916315332, 3574980523, 3231246655, 2884982156, 2536045465,
  2184273711, 1829476286, 1471429236, 1109858752, 744429475, 374713776, 0]

private def c170_m0 : List Nat :=
[0, 285372518, 570141163, 854305879, 1137866611, 1420823305, 1703175905, 1984924357, 2266068606, 2546608598,
  2826544279, 3105875595, 3384602492, 3662724916, 3940242814, 4217156133, 4493464819, 4769168820, 5044268082, 5318762553,
  5592652181, 5865936913, 6138616697, 6410691482, 6682161215, 6953025845, 7223285321, 7492939591, 7761988605, 8030432312,
  8298270661, 8565503601, 8832131083, 9098153056, 9363569471, 9628380278, 9892585427, 10156184869, 10419178555, 10681566436,
  10943348464, 11204524590, 11465094766, 11725058943, 11984417074, 12243169111, 12501315006, 12758854713, 13015788184, 13272115372,
  13527836230, 13782950713, 14037458773, 14291360365, 14544655443, 14797343961, 15049425873, 15300901135, 15551769701, 15802031527,
  16051686567, 16300734777, 16549176113, 16797010531, 17044237987, 17290858438, 17536871840, 17782278149, 18027077323, 18271269318,
  18514854092, 18757831603, 19000201808, 19241964665, 19483120132, 19723668167, 19963608729, 20202941776, 20441667267, 20679785161,
  20917295418, 21154197996, 21390492855, 21626179955, 21861259255, 22095730716, 22329594297, 22562849959, 22795497662, 23027537367,
  23258969034, 23489792625, 23720008100, 23949615420, 24178614547, 24407005442, 24634788066, 24861962381, 25088528349, 25314485931,
  25539835089, 25764575786, 25988707983, 26212231642, 26435146726, 26657453198, 26879151019, 27100240153, 27320720562, 27540592209,
  27759855057, 27978509069, 28196554208, 28413990437, 28630817720, 28847036020, 29062645301, 29277645526, 29492036659, 29705818665,
  29918991507, 30131555149, 30343509556, 30554854693, 30765590524, 30975717013, 31185234126, 31394141827, 31602440082, 31810128856,
  32017208115, 32223677824, 32429537949, 32634788457, 32839429313, 33043460483, 33246881935, 33449693634, 33651895548, 33853487644,
  34054469889, 34254842251, 34454604697, 34653757195, 34852299713, 35050232220, 35247554684, 35444267074, 35640369359, 35835861508,
  36030743491, 36225015277, 36418676836, 36611728139, 36804169156, 36995999858, 37187220215, 37377830199, 37567829782, 37757218935,
  37945997630, 38134165840, 38321723537, 38508670695, 38695007286, 38880733284, 39065848663, 39250353397, 39434247460, 39617530827,
  39800203473, 39982265374, 40163716505, 40344556842, 40524786361, 40704405039, 40883412852, 41061809778, 41239595795, 41416770880,
  41593335012, 41769288169, 41944630330, 42119361475, 42293481583, 42466990633, 42639888606, 42812175483, 42983851244, 43154915871,
  43325369346, 43495211650, 43664442765, 43833062674, 44001071360, 44168468806, 44335254996, 44501429914, 44666993543, 44831945869,
  44996286876, 45160016550, 45323134875, 45485641838, 45647537425, 45808821622, 45969494416, 46129555794, 46289005744, 46447844253,
  46606071308, 46763686898, 46920691012, 47077083638, 47232864765, 47388034382, 47542592479, 47696539045, 47849874070, 48002597544,
  48154709458, 48306209802, 48457098567, 48607375744, 48757041324, 48906095298, 49054537657, 49202368393, 49349587497, 49496194961,
  49642190777, 49787574937, 49932347433, 50076508257, 50220057401, 50362994857, 50505320617, 50647034674, 50788137019, 50928627644,
  51068506542, 51207773704, 51346429122, 51484472787, 51621904691, 51758724825, 51894933180, 52030529747, 52165514517, 52299887480,
  52433648626, 52566797945, 52699335425, 52831261056, 52962574826, 53093276723, 53223366735, 53352844848, 53481711048, 53609965321,
  53737607652, 53864638025, 53991056423, 54116862830, 54242057228, 54366639600, 54490609927, 54613968191, 54736714373, 54858848454,
  54980370416, 55101280239, 55221577904, 55341263391, 55460336682, 55578797757, 55696646598, 55813883185, 55930507500, 56046519525,
  56161919241, 56276706630, 56390881675, 56504444359, 56617394664, 56729732575, 56841458075, 56952571149, 57063071782, 57172959959,
  57282235667, 57390898892, 57498949621, 57606387843, 57713213546, 57819426719, 57925027352, 58030015436, 58134390962, 58238153922,
  58341304310, 58443842118, 58545767342, 58647079976, 58747780016, 58847867460, 58947342305, 59046204549, 59144454192, 59242091234,
  59339115676, 59435527521, 59531326771, 59626513429, 59721087501, 59815048992, 59908397908, 60001134257, 60093258047, 60184769287,
  60275667987, 60365954158, 60455627812, 60544688961, 60633137619, 60720973800, 60808197520, 60894808795, 60980807642, 61066194078,
  61150968123, 61235129796, 61318679117, 61401616108, 61483940790, 61565653186, 61646753320, 61727241216, 61807116899, 61886380395,
  61965031731, 62043070933, 62120498030, 62197313050, 62273516022, 62349106977, 62424085944, 62498452956, 62572208044, 62645351240,
  62717882577, 62789802089, 62861109810, 62931805774, 63001890016, 63071362571, 63140223474, 63208472762, 63276110470, 63343136635,
  63409551294, 63475354484, 63540546242, 63605126604, 63669095608, 63732453291, 63795199691, 63857334845, 63918858789, 63979771561,
  64040073197, 64099763734, 64158843209, 64217311657, 64275169114, 64332415615, 64389051195, 64445075887, 64500489726, 64555292744,
  64609484974, 64663066447, 64716037193, 64768397243, 64820146625, 64871285366, 64921813494, 64971731034, 65021038010, 65069734445,
  65117820361, 65165295778, 65212160714, 65258415186, 65304059210, 65349092799, 65393515965, 65437328717, 65480531062, 65523123006,
  65565104552, 65606475701, 65647236450, 65687386796, 65726926731, 65765856245, 65804175325, 65841883955, 65878982115, 65915469783,
  65951346933, 65986613534, 66021269553, 66055314951, 66088749687, 66121573714, 66153786980, 66185389430, 66216381003, 66246761632,
  66276531245, 66305689764, 66334237105, 66362173177, 66389497883, 66416211118, 66442312769, 66467802716, 66492680829, 66516946969,
  66540601006, 66563642819, 66586072299, 66607889349, 66629093880, 66649685811, 66669665070, 66689031593, 66707785324, 66725926215,
  66743454225, 66760369320, 66776671475, 66792360671, 66807436896, 66821900145, 66835750420, 66848987729, 66861612087, 66873623514,
  66885022038, 66895807691, 66905980511, 66915540542, 66924487835, 66932822446, 66940544436, 66947653871, 66954150823, 66960035367,
  66965307584, 66969967559, 66974015381, 66977451144, 66980274945, 66982486885, 66984087070, 66985075608, 66985452611, 66985218196,
  66984372481, 66982915589, 66980847645, 66978168777, 66974879116, 66970978795, 66966467952, 66961346726, 66955615257, 66949273687,
  66942322161, 66934760825, 66926589826, 66917809315, 66908419442, 66898420359, 66887812220, 66876595178, 66864769389, 66852335009,
  66839292194, 66825641101, 66811381887, 66796514709, 66781039724, 66764957091, 66748266965, 66730969504, 66713064864, 66694553200,
  66675434666, 66655709417, 66635377606, 66614439384, 66592894901, 66570744306, 66547987745, 66524625364, 66500657306, 66476083713,
  66450904726, 66425120491, 66398731150, 66371736843, 66344137705, 66315933869, 66287125464, 66257712615, 66227695443, 66197074068,
  66165848606, 66134019169, 66101585862, 66068548788, 66034908042, 66000663715, 65965815894, 65930364659, 65894310084, 65857652238,
  65820391185, 65782526980, 65744059674, 65704989311, 65665315927, 65625039553, 65584160215, 65542677929, 65500592704, 65457904542,
  65414613434, 65370719365, 65326222311, 65281122239, 65235419105, 65189112857, 65142203433, 65094690762, 65046574760, 64997855335,
  64948532383, 64898605791, 64848075431, 64796941165, 64745202843, 64692860301, 64639913362, 64586361837, 64532205522, 64477444199,
  64422077636, 64366105585, 64309527783, 64252343950, 64194553791, 64136156992, 64077153222, 64017542132, 63957323353, 63896496498,
  63835061158, 63773016905, 63710363287, 63647099831, 63583226040, 63518741392, 63453645340, 63387937309, 63321616697, 63254682872,
  63187135173, 63118972906, 63050195344, 62980801725, 62910791250, 62840163079, 62768916332, 62697050084, 62624563363, 62551455147,
  62477724360, 62403369868, 62328390473, 62252784909, 62176551833, 62099689818, 62022197343, 61944072776, 61865314355, 61785923528,
  61705901723, 61625250712, 61543972417, 61462068194, 61379539379, 61296387265, 61212613152, 61128218322, 61043204037, 60957571540,
  60871322032, 60784456719, 60696976789, 60608883413, 60520177741, 60430860878, 60340933885, 60250397858, 60159253927, 60067503095,
  59975146319, 59882184647, 59788619081, 59694450631, 59599680431, 59504309395, 59408338391, 59311768297, 59214600029, 59116834425,
  59018472305, 58919514469, 58819961699, 58719814755, 58619074410, 58517741416, 58415816476, 58313300273, 58210193500, 58106496832,
  58002210985, 57897336593, 57791874174, 57685824290, 57579187483, 57471964825, 57364156356, 57255762589, 57146784015, 57037221105,
  56927074309, 56816344056, 56705030753, 56593134786, 56480656485, 56367596192, 56253954229, 56139730896, 56024926469, 55909541202,
  55793575292, 55677028948, 55559902356, 55442195681, 55323909063, 55205042580, 55085596326, 54965570370, 54844964758, 54723779510,
  54602014622, 54479670065, 54356745784, 54233241659, 54109157585, 53984493431, 53859249039, 53733424224, 53607018774, 53480032967,
  53352467481, 53224321922, 53095595957, 52966289134, 52836400972, 52705931051, 52574878828, 52443243729, 52311025709, 52178224127,
  52044838309, 51910867549, 51776311107, 51641168208, 51505438044, 51369119870, 51232212805, 51094715930, 50956628289, 50817948993,
  50678677008, 50538811260, 50398350744, 50257294302, 50115641073, 49973389925, 49830539566, 49687088659, 49543035820, 49398379618,
  49253118694, 49107251517, 48960776503, 48813692016, 48665996365, 48517687936, 48368764924, 48219225465, 48069067634, 47918289645,
  47766889551, 47614865031, 47462214018, 47308934299, 47155023458, 47000479243, 46845299062, 46689480547, 46533020905, 46375917486,
  46218167484, 46059767988, 45900716009, 45741008435, 45580642020, 45419613426, 45257919197, 45095555751, 44932519388, 44768806240,
  44604412437, 44439333806, 44273566011, 44107104544, 43939944713, 43772081628, 43603510193, 43434225086, 43264220748, 43093491362,
  42922030901, 42749832949, 42576890764, 42403197248, 42228744911, 42053525832, 41877531614, 41700753327, 41523181472, 41344805830,
  41165615411, 40985598331, 40804741655, 40623031206, 40440451280, 40256984292, 40072610247, 39887305080, 39701612112, 39515529603,
  39329117392, 39142402725, 38955291180, 38767780955, 38579865962, 38391548625, 38202827085, 38013699461, 37824163854, 37634213955,
  37443852216, 37253076677, 37061885355, 36870276249, 36678242814, 36485778419, 36292890108, 36099585007, 35905842504, 35711655742,
  35517041267, 35321992188, 35126511043, 34930619523, 34734281852, 34537490886, 34340249117, 34142563972, 33944423246, 33745824509,
  33546765293, 33347243120, 33147255470, 32946804897, 32745888853, 32544499584, 32342634434, 32140295991, 31937481566, 31734199080,
  31530435150, 31326170790, 31121413938, 30916161711, 30710504801, 30504268905, 30297534307, 30090297991, 29882556902, 29674307941,
  29465547967, 29256273795, 29046482196, 28836163991, 28625321765, 28413952145, 28202051712, 27989616994, 27776644468, 27563124369,
  27349059265, 27134445471, 26919279258, 26703556814, 26487267812, 26270414808, 26052993834, 25835000829, 25616431681, 25397282210,
  25177548169, 24957225237, 24736302094, 24514781210, 24292658041, 24069927963, 23846586271, 23622628178, 23398136585, 23173179865,
  22947576673, 22721336617, 22494439411, 22266879549, 22038666812, 21809780106, 21580213631, 21350056497, 21119207505, 20887660467,
  20655409100, 20422446959, 20188767481, 19954363980, 19719246747, 19483391610, 19246791440, 19009438912, 18771344572, 18532482731,
  18292845589, 18052443844, 17811250549, 17569314887, 17326589987, 17083047584, 16838678660, 16593473926, 16347423874, 16100539601,
  15852790182, 15604165324, 15354654471, 15104246728, 14852953392, 14600740433, 14347595979, 14093507825, 13838497695, 13582536420,
  13325558599, 13067604760, 12808648410, 12548652412, 12287642603, 12025558798, 11762436397, 11498200979, 11232873716, 10966425789,
  10698836343, 10430089437, 10160160763, 9889024808, 9616662636, 9343050572, 9068164073, 8791979369, 8514464099, 8235614174,
  7955374206, 7673712305, 7390594847, 7105986027, 6819847571, 6532139615, 6242818511, 5951838731, 5659150823, 5364713216,
  5068453905, 4770310933, 4470217094, 4168098660, 3863874707, 3557456533, 3248745251, 2937634910, 2623993939, 2307680775,
  1988532548, 1666358650, 1340935127, 1011988171, 679182421, 342090249, 0]

private def c170_out : List Nat :=
[0, 282273319, 563946808, 845020443, 1125494200, 1405368054, 1684641981, 1963315956, 2241389956, 2518863956,
  2795737933, 3072011862, 3347685719, 3622759481, 3897233124, 4171106625, 4444379960, 4717053105, 4989126037, 5260598733,
  5531471169, 5801743323, 6071415171, 6340486691, 6608957859, 6876828653, 7144099050, 7410769028, 7676838564, 7942307636,
  8207176222, 8471444299, 8735111845, 8998178838, 9260645257, 9522511079, 9783776283, 10044440847, 10304504750, 10563967970,
  10822830486, 11081092277, 11338753322, 11595813599, 11852273088, 12108131768, 12363389619, 12618046619, 12872102749, 13125557988,
  13378412315, 13630665711, 13882318155, 14133369628, 14383820110, 14633669580, 14882918020, 15131565409, 15379611729, 15627056960,
  15873901083, 16120144078, 16365785927, 16610826610, 16855266109, 17099104406, 17342341481, 17584977316, 17827011893, 18068445193,
  18309277198, 18549507890, 18789137251, 19028165262, 19266591906, 19504417165, 19741641022, 19978263459, 20214284458, 20449704002,
  20684522073, 20918738654, 21152353728, 21385367277, 21617779284, 21849589733, 22080798606, 22311405886, 22541411556, 22770815600,
  22999618000, 23227818740, 23455417803, 23682415172, 23908810830, 24134604760, 24359796946, 24584387371, 24808376019, 25031762872,
  25254547914, 25476731128, 25698312498, 25919292007, 26139669638, 26359445374, 26578619199, 26797191096, 27015161048, 27232529038,
  27449295050, 27665459067, 27881021072, 28095981049, 28310338981, 28524094851, 28737248643, 28949800340, 29161749925, 29373097382,
  29583842694, 29793985844, 30003526816, 30212465593, 30420802159, 30628536498, 30835668592, 31042198426, 31248125983, 31453451247,
  31658174201, 31862294830, 32065813117, 32268729046, 32471042601, 32672753766, 32873862525, 33074368862, 33274272762, 33473574209,
  33672273187, 33870369681, 34067863676, 34264755156, 34461044106, 34656730512, 34851814358, 35046295629, 35240174311, 35433450389,
  35626123848, 35818194675, 36009662855, 36200528374, 36390791218, 36580451373, 36769508826, 36957963563, 37145815572, 37333064838,
  37519711350, 37705755094, 37891196057, 38076034228, 38260269594, 38443902143, 38626931863, 38809358742, 38991182769, 39172403932,
  39353022221, 39533037624, 39712450131, 39891259732, 40069466416, 40247070173, 40424070993, 40600468866, 40776263783, 40951455735,
  41126044713, 41300030708, 41473413711, 41646193715, 41818370711, 41989944691, 42160915647, 42331283572, 42501048459, 42670210301,
  42838769091, 43006724823, 43174077490, 43340827087, 43506973607, 43672517045, 43837457395, 44001794652, 44165528811, 44328659868,
  44491187818, 44653112656, 44814434378, 44975152981, 45135268460, 45294780812, 45453690034, 45611996123, 45769699075, 45926798888,
  46083295559, 46239189086, 46394479466, 46549166698, 46703250779, 46856731707, 47009609481, 47161884099, 47313555559, 47464623860,
  47615089001, 47764950980, 47914209797, 48062865450, 48210917939, 48358367262, 48505213419, 48651456409, 48797096231, 48942132884,
  49086566367, 49230396680, 49373623821, 49516247790, 49658268585, 49799686206, 49940500651, 50080711919, 50220320008, 50359324917,
  50497726644, 50635525187, 50772720544, 50909312712, 51045301689, 51180687472, 51315470057, 51449649441, 51583225620, 51716198589,
  51848568344, 51980334879, 52111498189, 52242058267, 52372015107, 52501368701, 52630119041, 52758266119, 52885809925, 53012750449,
  53139087680, 53264821607, 53389952217, 53514479497, 53638403433, 53761724011, 53884441217, 54006555036, 54128065452, 54248972450,
  54369276014, 54488976128, 54608072776, 54726565941, 54844455607, 54961741758, 55078424377, 55194503447, 55309978952, 55424850876,
  55539119203, 55652783917, 55765845002, 55878302443, 55990156225, 56101406333, 56212052752, 56322095469, 56431534469, 56540369739,
  56648601267, 56756229040, 56863253046, 56969673274, 57075489713, 57180702352, 57285311182, 57389316194, 57492717380, 57595514732,
  57697708242, 57799297904, 57900283713, 58000665663, 58100443749, 58199617968, 58298188317, 58396154794, 58493517397, 58590276125,
  58686430979, 58781981959, 58876929067, 58971272305, 59065011677, 59158147186, 59250678837, 59342606635, 59433930587, 59524650700,
  59614766981, 59704279439, 59793188084, 59881492926, 59969193976, 60056291246, 60142784748, 60228674496, 60313960503, 60398642785,
  60482721357, 60566196235, 60649067436, 60731334978, 60812998880, 60894059161, 60974515840, 61054368938, 61133618476, 61212264475,
  61290306958, 61367745948, 61444581469, 61520813545, 61596442200, 61671467460, 61745889351, 61819707899, 61892923131, 61965535075,
  62037543758, 62108949209, 62179751456, 62249950528, 62319546455, 62388539266, 62456928991, 62524715660, 62591899304, 62658479953,
  62724457638, 62789832390, 62854604240, 62918773218, 62982339355, 63045302682, 63107663230, 63169421029, 63230576110, 63291128503,
  63351078238, 63410425344, 63469169851, 63527311788, 63584851183, 63641788064, 63698122458, 63753854392, 63808983892, 63863510983,
  63917435690, 63970758036, 64023478045, 64075595738, 64127111136, 64178024258, 64228335123, 64278043749, 64327150151, 64375654344,
  64423556341, 64470856153, 64517553791, 64563649263, 64609142575, 64654033732, 64698322737, 64742009590, 64785094290, 64827576832,
  64869457211, 64910735418, 64951411442, 64991485270, 65030956884, 65069826265, 65108093391, 65145758235, 65182820769, 65219280960,
  65255138772, 65290394165, 65325047095, 65359097514, 65392545370, 65425390606, 65457633161, 65489272969, 65520309958, 65550744051,
  65580575165, 65609803213, 65638428099, 65666449722, 65693867974, 65720682740, 65746893896, 65772501311, 65797504843, 65821904343,
  65845699670, 65868890692, 65891477288, 65913459349, 65934836775, 65955609473, 65975777359, 65995340358, 66014298400, 66032651425,
  66050399380, 66067542219, 66084079904, 66100012402, 66115339689, 66130061747, 66144178565, 66157690137, 66170596465, 66182897556,
  66194593423, 66205684085, 66216169566, 66226049897, 66235325114, 66243995259, 66252060379, 66259520526, 66266375756, 66272626131,
  66278271717, 66283312584, 66287748807, 66291580464, 66294807638, 66297430415, 66299448885, 66300863142, 66301673282, 66301879406,
  66301481617, 66300480023, 66298874733, 66296665860, 66293853519, 66290437826, 66286418905, 66281796878, 66276571869, 66270744004,
  66264313412, 66257280222, 66249644567, 66241406579, 66232566394, 66223124146, 66213079973, 66202434012, 66191186402, 66179337281,
  66166886790, 66153835069, 66140182258, 66125928498, 66111073929, 66095618692, 66079562926, 66062906771, 66045650366, 66027793850,
  66009337360, 65990281033, 65970625005, 65950369410, 65929514380, 65908060047, 65886006541, 65863353990, 65840102519, 65816252252,
  65791803314, 65766755833, 65741109933, 65714865737, 65688023362, 65660582924, 65632544534, 65603908299, 65574674323, 65544842709,
  65514413555, 65483386954, 65451762995, 65419541761, 65386723331, 65353307778, 65319295171, 65284685572, 65249479038, 65213675620,
  65177275363, 65140278305, 65102684479, 65064493911, 65025706619, 64986322617, 64946341912, 64905764503, 64864590381, 64822819529,
  64780451922, 64737487526, 64693926299, 64649768189, 64605013136, 64559661069, 64513711909, 64467165565, 64420021938, 64372280916,
  64323942378, 64275006192, 64225472213, 64175340285, 64124610240, 64073281895, 64021355057, 63968829518, 63915705056, 63861981436,
  63807658407, 63752735704, 63697213045, 63641090134, 63584366656, 63527042281, 63469116659, 63410589424, 63351460189, 63291728549,
  63231394077, 63170456327, 63108914831, 63046769097, 62984018610, 62920662831, 62856701194, 62792133107, 62726957951, 62661175076,
  62594783803, 62527783421, 62460173185, 62391952316, 62323119996, 62253675369, 62183617537, 62112945557, 62041658440, 61969755147,
  61897234584, 61824095599, 61750336978, 61675957436, 61600955614, 61525330067, 61449079256, 61372201534, 61294695120, 61216561431,
  61137801866, 61058418167, 60978412226, 60897785369, 60816538903, 60734674092, 60652192206, 60569094498, 60485382201, 60401056531,
  60316118659, 60230569763, 60144411004, 60057643523, 59970268444, 59882286844, 59793699756, 59704508248, 59614713424, 59524316260,
  59433317686, 59341718723, 59249520347, 59156723542, 59063329414, 58969338853, 58874752700, 58779571808, 58683797066, 58587429288,
  58490469268, 58392917782, 58294775585, 58196043414, 58096722016, 57996812119, 57896314402, 57795229523, 57693558151, 57591300937,
  57488458573, 57385031670, 57281020722, 57176426268, 57071248826, 56965489445, 56859148143, 56752225409, 56644721712, 56536637500,
  56427973200, 56318729219, 56208905942, 56098503733, 55987522899, 55875963762, 55763826621, 55651111754, 55537819417, 55423949843,
  55309503206, 55194479695, 55078879475, 54962702690, 54845949459, 54728619840, 54610713906, 54492231706, 54373173266, 54253538585,
  54133327640, 54012540382, 53891176737, 53769236564, 53646719739, 53523626111, 53399955503, 53275707712, 53150882506, 53025480144,
  52899501285, 52772945518, 52645812489, 52518101729, 52389812738, 52260945077, 52131498186, 52001471473, 51870864874, 51739677731,
  51607909352, 51475559014, 51342625958, 51209109393, 51075008492, 50940322494, 50805050501, 50669191576, 50532744747, 50395709108,
  50258083608, 50119867157, 49981058732, 49841657160, 49701661563, 49561070793, 49419883542, 49278098457, 49135714138, 48992729137,
  48849142081, 48704951422, 48560155561, 48414752846, 48268741571, 48122120107, 47974886633, 47827039270, 47678576078, 47529495256,
  47379794843, 47229472503, 47078526153, 46926953567, 46774752313, 46621920125, 46468454398, 46314352748, 46159612369, 46004230596,
  45848204610, 45691531485, 45534208219, 45376231685, 45217598624, 45058305685, 44898349398, 44737726167, 44576432280, 44414463854,
  44251817007, 44088487553, 43924471142, 43759763254, 43594359183, 43428254026, 43261442675, 43093919796, 42925679816, 42756716907,
  42587025028, 42416597751, 42245428322, 42073509631, 41900834176, 41727394023, 41553180764, 41378185457, 41202398590, 41025809933,
  40848408484, 40670182347, 40491118575, 40311202981, 40130419848, 39948751581, 39766178173, 39582675547, 39398785120, 39214505152,
  39029895482, 38844983356, 38659674353, 38473966670, 38287854218, 38101339422, 37914420423, 37727095341, 37539362275, 37351214918,
  37162655721, 36973682723, 36784293943, 36594487379, 36404256485, 36213594632, 36022508862, 35831006302, 35639066341, 35446682120,
  35253870187, 35060623649, 34866945046, 34672856068, 34478320939, 34283332514, 34087893286, 33892010682, 33695672498, 33498876303,
  33301619628, 33103899996, 32905714887, 32707066856, 32507953354, 32308366627, 32108304019, 31907768118, 31706756235, 31505276290,
  31303314902, 31100853083, 30897898773, 30694449087, 30490594719, 30286161365, 30081229308, 29875795534, 29669856986, 29463410567,
  29256453135, 29048981505, 28840992447, 28632476784, 28423437099, 28213870021, 28003772129, 27793139953, 27581969969, 27370252412,
  27157989850, 26945178598, 26731814927, 26517895025, 26303408565, 26088358103, 25872739670, 25656549207, 25439782601, 25222435672,
  25004504172, 24785983781, 24566863180, 24347144837, 24126824209, 23905896672, 23684357521, 23462201969, 23239512918, 23016358739,
  22792558089, 22568120574, 22343025910, 22117268590, 21890858395, 21663774231, 21436010298, 21207655706, 20978609255, 20748864759,
  20518415933, 20287256333, 20055379396, 19822778437, 19589463745, 19355411150, 19120613522, 18885063536, 18648771738, 18411712438,
  18173877837, 17935278634, 17695887881, 17455754760, 17214832402, 16973092540, 16730526158, 16487123966, 16242876455, 15997794723,
  15751847846, 15505025529, 15257317217, 15008712016, 14759221222, 14508810805, 14257468893, 14005183281, 13751975693, 13497816960,
  13242641681, 12986490384, 12729336575, 12471143119, 12211935851, 11951654588, 11690334729, 11427901852, 11164377131, 10899731745,
  10633944841, 10367000477, 10098874345, 9829540931, 9558981301, 9287171779, 9014087822, 8739705659, 8463992931, 8186945548,
  7908508122, 7628648763, 7347333847, 7064527568, 6780191654, 6494286240, 6206767678, 5917590440, 5626705074, 5334070008,
  5039613238, 4743272808, 4444981510, 4144665618, 3842244206, 3537628573, 3230719833, 2921412034, 2609573604, 2295062982,
  1977717297, 1657345941, 1333724960, 1006580545, 675577337, 340287707, 0]

private def c171_out : List Nat :=
[0, 280053807, 559511710, 838373696, 1116639751, 1394309861, 1671384014, 1947862195, 2223744392, 2499030591,
  2773720779, 3047814942, 3321313068, 3594215143, 3866521154, 4138231088, 4409344932, 4679862673, 4949784299, 5219109796,
  5487839152, 5755972354, 6023509389, 6290450244, 6556794907, 6822543366, 7087695608, 7352251621, 7616211392, 7879574909,
  8142342160, 8404513132, 8666087814, 8927066193, 9187448258, 9447233996, 9706423396, 9965016446, 10223013134, 10480413448,
  10737217377, 10993424910, 11249036034, 11504050739, 11758469013, 12012290845, 12265516223, 12518145137, 12770177575, 13021613527,
  13272452981, 13522695926, 13772342352, 14021392248, 14269845603, 14517702407, 14764962649, 15011626318, 15257693404, 15503163897,
  15748037786, 15992315061, 16235995712, 16479079728, 16721567100, 16963457817, 17204751869, 17445449247, 17685549940, 17925053939,
  18163961234, 18402271815, 18639985672, 18877102796, 19113623176, 19349546804, 19584873669, 19819603762, 20053737074, 20287273595,
  20520213315, 20752556225, 20984302316, 21215451578, 21446004001, 21675959576, 21905318293, 22134080143, 22362245117, 22589813204,
  22816784396, 23043158682, 23268936053, 23494116500, 23718700012, 23942686580, 24166076194, 24388868845, 24611064522, 24832663216,
  25053664916, 25274069613, 25493877297, 25713087958, 25931701585, 26149718168, 26367137698, 26583960164, 26800185556, 27015813863,
  27230845075, 27445279182, 27659116174, 27872356040, 28084998770, 28297044353, 28508492779, 28719344037, 28929598117, 29139255009,
  29348314702, 29556777185, 29764642448, 29971910481, 30178581273, 30384654813, 30590131091, 30795010097, 30999291820, 31202976249,
  31406063375, 31608553187, 31810445674, 32011740827, 32212438635, 32412539088, 32612042176, 32810947888, 33009256215, 33206967147,
  33404080673, 33600596784, 33796515471, 33991836723, 34186560531, 34380686886, 34574215778, 34767147197, 34959481135, 35151217582,
  35342356530, 35532897969, 35722841891, 35912188287, 36100937148, 36289088466, 36476642233, 36663598440, 36849957080, 37035718144,
  37220881625, 37405447516, 37589415808, 37772786495, 37955559569, 38137735023, 38319312851, 38500293045, 38680675599, 38860460507,
  39039647763, 39218237360, 39396229293, 39573623556, 39750420144, 39926619051, 40102220272, 40277223802, 40451629636, 40625437769,
  40798648198, 40971260918, 41143275924, 41314693213, 41485512782, 41655734626, 41825358743, 41994385129, 42162813781, 42330644697,
  42497877874, 42664513309, 42830551000, 42995990946, 43160833144, 43325077592, 43488724289, 43651773234, 43814224425, 43976077862,
  44137333543, 44297991468, 44458051636, 44617514047, 44776378700, 44934645595, 45092314732, 45249386112, 45405859734, 45561735599,
  45717013707, 45871694058, 46025776654, 46179261495, 46332148581, 46484437914, 46636129494, 46787223323, 46937719401, 47087617730,
  47236918310, 47385621143, 47533726229, 47681233570, 47828143167, 47974455021, 48120169132, 48265285502, 48409804131, 48553725021,
  48697048171, 48839773583, 48981901256, 49123431191, 49264363388, 49404697847, 49544434567, 49683573548, 49822114789, 49960058289,
  50097404047, 50234152061, 50370302328, 50505854847, 50640809614, 50775166627, 50908925881, 51042087373, 51174651098, 51306617051,
  51437985226, 51568755616, 51698928215, 51828503014, 51957480006, 52085859181, 52213640529, 52340824039, 52467409700, 52593397499,
  52718787423, 52843579459, 52967773593, 53091369811, 53214368099, 53336768441, 53458570822, 53579775226, 53700381638, 53820390042,
  53939800422, 54058612761, 54176827044, 54294443254, 54411461376, 54527881393, 54643703290, 54758927051, 54873552660, 54987580102,
  55101009362, 55213840425, 55326073276, 55437707902, 55548744288, 55659182421, 55769022287, 55878263875, 55986907172, 56094952166,
  56202398846, 56309247201, 56415497221, 56521148897, 56626202219, 56730657179, 56834513769, 56937771982, 57040431812, 57142493252,
  57243956297, 57344820943, 57445087185, 57544755020, 57643824446, 57742295461, 57840168063, 57937442252, 58034118029, 58130195395,
  58225674351, 58320554900, 58414837045, 58508520790, 58601606140, 58694093101, 58785981679, 58877271880, 58967963713, 59058057186,
  59147552308, 59236449089, 59324747540, 59412447672, 59499549498, 59586053030, 59671958282, 59757265268, 59841974003, 59926084503,
  60009596784, 60092510862, 60174826756, 60256544483, 60337664062, 60418185513, 60498108856, 60577434111, 60656161299, 60734290442,
  60811821563, 60888754684, 60965089828, 61040827019, 61115966282, 61190507641, 61264451121, 61337796748, 61410544548, 61482694547,
  61554246772, 61625201250, 61695558007, 61765317072, 61834478471, 61903042233, 61971008385, 62038376956, 62105147973, 62171321464,
  62236897458, 62301875982, 62366257065, 62430040734, 62493227016, 62555815939, 62617807530, 62679201816, 62739998824, 62800198579,
  62859801107, 62918806434, 62977214584, 63035025580, 63092239447, 63148856207, 63204875882, 63260298493, 63315124060, 63369352602,
  63422984138, 63476018685, 63528456259, 63580296876, 63631540548, 63682187289, 63732237109, 63781690017, 63830546022, 63878805130,
  63926467345, 63973532670, 64020001106, 64065872652, 64111147305, 64155825060, 64199905909, 64243389842, 64286276847, 64328566909,
  64370260010, 64411356131, 64451855247, 64491757333, 64531062359, 64569770292, 64607881096, 64645394731, 64682311154, 64718630317,
  64754352169, 64789476654, 64824003711, 64857933276, 64891265278, 64923999643, 64956136291, 64987675136, 65018616086, 65048959043,
  65078703903, 65107850555, 65136398880, 65164348752, 65191700036, 65218452589, 65244606258, 65270160900, 65295116379, 65319472570,
  65343229357, 65366386636, 65388944312, 65410902297, 65432260510, 65453018880, 65473177341, 65492735836, 65511694315, 65530052734,
  65547811057, 65564969255, 65581527304, 65597485188, 65612842897, 65627600427, 65641757779, 65655314962, 65668271989, 65680628878,
  65692385654, 65703542347, 65714098992, 65724055630, 65733412307, 65742169073, 65750325984, 65757883099, 65764840482, 65771198201,
  65776956328, 65782114939, 65786674113, 65790633934, 65793994489, 65796755867, 65798918162, 65800481471, 65801445893, 65801811531,
  65801578491, 65800746881, 65799316811, 65797288394, 65794661747, 65791436988, 65787614235, 65783193610, 65778175235, 65772559235,
  65766345736, 65759534865, 65752126750, 65744121522, 65735519310, 65726320246, 65716524462, 65706132091, 65695143266, 65683558120,
  65671376786, 65658599399, 65645226091, 65631256996, 65616692246, 65601531974, 65585776311, 65569425388, 65552479336, 65534938283,
  65516802357, 65498071685, 65478746391, 65458826599, 65438312431, 65417204006, 65395501442, 65373204855, 65350314361, 65326830080,
  65302752128, 65278080618, 65252815661, 65226957362, 65200505825, 65173461148, 65145823427, 65117592755, 65088769222, 65059352913,
  65029343907, 64998742280, 64967548101, 64935761435, 64903382341, 64870410874, 64836847082, 64802691006, 64767942684, 64732602145,
  64696669413, 64660144505, 64623027431, 64585318196, 64547016799, 64508123230, 64468637472, 64428559499, 64387889277, 64346626765,
  64304771912, 64262324658, 64219284935, 64175652663, 64131427755, 64086610113, 64041199629, 63995196184, 63948599648, 63901409882,
  63853626734, 63805250039, 63756279622, 63706715294, 63656556853, 63605804084, 63554456759, 63502514635, 63449977455, 63396844946,
  63343116821, 63288792776, 63233872491, 63178355629, 63122241835, 63065530736, 63008221941, 62950315038, 62891809595, 62832705161,
  62773001262, 62712697403, 62651793064, 62590287701, 62528180744, 62465471598, 62402159640, 62338244217, 62273724647, 62208600216,
  62142870177, 62076533749, 62009590113, 61942038410, 61873877742, 61805107167, 61735725695, 61665732287, 61595125851, 61523905237,
  61452069233, 61379616557, 61306545854, 61232855684, 61158544514, 61083610702, 61008052478, 60931871235, 60855068348, 60777645175,
  60699603415, 60620944917, 60541670967, 60461782832, 60381281738, 60300168915, 60218445578, 60136112921, 60053172123, 59969624316,
  59885470643, 59800712226, 59715350170, 59629385563, 59542819446, 59455652817, 59367886708, 59279522188, 59190560199, 59101001636,
  59010847487, 58920098694, 58828756207, 58736821098, 58644294224, 58551176394, 58457468429, 58363171186, 58268285447, 58172811975,
  58076751515, 57980104792, 57882872512, 57785055392, 57686654130, 57587669375, 57488101757, 57387951916, 57287220473, 57185908092,
  57084015356, 56981542731, 56878490729, 56774859841, 56670651085, 56565864456, 56460500416, 56354559407, 56248041852, 56140948153,
  56033278690, 55925033824, 55816213893, 55706819181, 55596849985, 55486306580, 55375189220, 55263498137, 55151233541, 55038395583,
  54924984430, 54811000224, 54696443087, 54581313116, 54465610348, 54349334834, 54232486602, 54115065656, 53997071976, 53878505518,
  53759366213, 53639653967, 53519368620, 53398510028, 53277078022, 53155072406, 53032492957, 52909339426, 52785612051, 52661311468,
  52536437248, 52410989021, 52284966301, 52158368573, 52031195381, 51903446149, 51775120271, 51646217665, 51516737657, 51386679542,
  51256042581, 51124826004, 50993029004, 50860650742, 50727690444, 50594147198, 50460020056, 50325308032, 50190010210, 50054125526,
  49917652879, 49780591235, 49642939410, 49504696514, 49365861388, 49226432715, 49086409132, 48945789231, 48804571556, 48662754723,
  48520337177, 48377317312, 48233693469, 48089463935, 47944627073, 47799181056, 47653124000, 47506453959, 47359169126, 47211267535,
  47062746847, 46913604975, 46763839689, 46613448555, 46462429304, 46310779329, 46158496245, 46005577245, 45852019662, 45697820678,
  45542977368, 45387486731, 45231345642, 45074550844, 44917098990, 44758986612, 44600210121, 44440765808, 44280649798, 44119858213,
  43958386876, 43796231446, 43633387412, 43469850079, 43305614557, 43140675750, 42975028337, 42808666762, 42641585213, 42473777667,
  42305237717, 42135958631, 41965933323, 41795154316, 41623613705, 41451303113, 41278213632, 41104335787, 40929659390, 40754173484,
  40577866224, 40400724718, 40222734842, 40043880952, 39864145535, 39683508679, 39501946427, 39319998106, 39137661984, 38954936321,
  38771880956, 38588523135, 38404768436, 38220615057, 38036056910, 37851096419, 37665731725, 37479960947, 37293782186, 37107189133,
  36920184240, 36732765547, 36544931071, 36356678811, 36168002222, 35978894673, 35789363208, 35599414953, 35409029296, 35218199380,
  35026941751, 34835249518, 34643125219, 34450590545, 34257609720, 34064175600, 33870290677, 33675962378, 33481178498, 33285936607,
  33090234237, 32894068910, 32697438106, 32500344379, 32302785181, 32104752758, 31906244454, 31707262857, 31507805278, 31307879638,
  31107472554, 30906565040, 30705165034, 30503269653, 30300969589, 30098090539, 29894712787, 29690833317, 29486449074, 29281556959,
  29076153831, 28870236505, 28663801752, 28456840393, 28249355013, 28041342239, 27832798652, 27623720780, 27414105100, 27203941847,
  26993233589, 26781976641, 26570167274, 26357801676, 26144869520, 25931373362, 25717309234, 25502673075, 25287460773, 25071668148,
  24855290953, 24638324867, 24420758570, 24202594532, 23983828209, 23764454977, 23544470131, 23323868884, 23102734137, 22881134263,
  22658887917, 22436004707, 22212464347, 21988261331, 21763405440, 21537875580, 21311665951, 21084865663, 20857373517, 20629183325,
  20400288804, 20170683509, 19940360877, 19709314222, 19477553835, 19245055544, 19011812220, 18777816538, 18543079044, 18307574049,
  18071293753, 17834248854, 17596412405, 17357833589, 17118465535, 16878279978, 16637267900, 16395420012, 16152726806, 15909199379,
  15664806806, 15419538794, 15173384787, 14926333890, 14678397400, 14429541287, 14179753679, 13929022371, 13677369087, 13424764658,
  13171143683, 12916546690, 12660947186, 12404308034, 12146655071, 11887928112, 11628162557, 11367283985, 11105313568, 10842222487,
  10577989887, 10312599827, 10046027999, 9778248890, 9509243564, 9238988346, 8967458693, 8694630835, 8420472411, 8144979332,
  7868096210, 7589791155, 7310030543, 7028778569, 6745996959, 6461645849, 6175681591, 5888058657, 5598727595, 5307646834,
  5014744369, 4719958243, 4423221250, 4124459662, 3823592555, 3520531227, 3215176791, 2907423296, 2597139171, 2284182853,
  1968391472, 1649574420, 1327507743, 1001917633, 672468729, 338733403, 0]

private def c172_out : List Nat :=
[0, 279641391, 558688322, 837140774, 1114998729, 1392262168, 1668931073, 1945005425, 2220485206, 2495370398,
  2769660982, 3043356941, 3316458257, 3588964911, 3860876886, 4132194164, 4402916728, 4673044560, 4942577642, 5211515957,
  5479859488, 5747608218, 6014762129, 6281321205, 6547285428, 6812654782, 7077429250, 7341608815, 7605193461, 7868183171,
  8130577929, 8392377718, 8653582522, 8914192325, 9174207111, 9433626865, 9692451570, 9950681210, 10208315770, 10465355235,
  10721799589, 10977648816, 11232902901, 11487561829, 11741625585, 11995094154, 12247967521, 12500245671, 12751928590, 13003016263,
  13253508675, 13503405812, 13752707659, 14001414203, 14249525429, 14497041323, 14743961871, 14990287059, 15236016873, 15481151299,
  15725690324, 15969633934, 16212982116, 16455734856, 16697892141, 16939453957, 17180420292, 17420791132, 17660566464, 17899746276,
  18138330554, 18376319285, 18613712457, 18850510057, 19086712072, 19322318489, 19557329296, 19791744481, 20025564031, 20258787933,
  20491416175, 20723448745, 20954885630, 21185726818, 21415972297, 21645622054, 21874676077, 22103134354, 22330996872, 22558263619,
  22784934583, 23011009752, 23236489113, 23461372654, 23685660362, 23909352225, 24132448231, 24354948367, 24576852621, 24798160980,
  25018873432, 25238989965, 25458510566, 25677435222, 25895763921, 26113496650, 26330633397, 26547174149, 26763118893, 26978467617,
  27193220308, 27407376953, 27620937540, 27833902056, 28046270488, 28258042824, 28469219051, 28679799156, 28889783127, 29099170951,
  29307962615, 29516158107, 29723757414, 29930760523, 30137167422, 30342978098, 30548192539, 30752810732, 30956832665, 31160258326,
  31363087702, 31565320780, 31766957549, 31967997996, 32168442109, 32368289876, 32567541285, 32766196324, 32964254981, 33161717245,
  33358583103, 33554852545, 33750525558, 33945602131, 34140082253, 34333965912, 34527253098, 34719943799, 34912038005, 35103535704,
  35294436886, 35484741541, 35674449658, 35863561227, 36052076237, 36239994679, 36427316543, 36614041819, 36800170497, 36985702568,
  37170638023, 37354976853, 37538719049, 37721864601, 37904413502, 38086365742, 38267721314, 38448480209, 38628642420, 38808207938,
  38987176756, 39165548867, 39343324263, 39520502938, 39697084884, 39873070095, 40048458564, 40223250285, 40397445252, 40571043458,
  40744044899, 40916449568, 41088257460, 41259468571, 41430082895, 41600100427, 41769521163, 41938345098, 42106572228, 42274202549,
  42441236057, 42607672749, 42773512621, 42938755670, 43103401892, 43267451285, 43430903846, 43593759573, 43756018463, 43917680513,
  44078745722, 44239214087, 44399085607, 44558360280, 44717038105, 44875119080, 45032603204, 45189490476, 45345780895, 45501474460,
  45656571171, 45811071026, 45964974025, 46118280168, 46270989454, 46423101882, 46574617453, 46725536166, 46875858020, 47025583016,
  47174711154, 47323242433, 47471176853, 47618514414, 47765255115, 47911398957, 48056945939, 48201896061, 48346249322, 48490005721,
  48633165258, 48775727932, 48917693742, 49059062687, 49199834766, 49340009977, 49479588319, 49618569789, 49756954385, 49894742105,
  50031932945, 50168526903, 50304523975, 50439924157, 50574727445, 50708933834, 50842543318, 50975555892, 51107971550, 51239790285,
  51371012089, 51501636954, 51631664871, 51761095831, 51889929824, 52018166838, 52145806862, 52272849882, 52399295886, 52525144860,
  52650396789, 52775051658, 52899109452, 53022570156, 53145433753, 53267700227, 53389369562, 53510441741, 53630916747, 53750794563,
  53870075172, 53988758556, 54106844699, 54224333584, 54341225194, 54457519511, 54573216519, 54688316202, 54802818543, 54916723526,
  55030031135, 55142741355, 55254854171, 55366369567, 55477287529, 55587608043, 55697331096, 55806456674, 55914984764, 56022915354,
  56130248433, 56236983989, 56343122012, 56448662492, 56553605419, 56657950784, 56761698579, 56864848796, 56967401428, 57069356469,
  57170713913, 57271473755, 57371635991, 57471200617, 57570167631, 57668537030, 57766308812, 57863482977, 57960059525, 58056038456,
  58151419772, 58246203475, 58340389568, 58433978055, 58526968940, 58619362228, 58711157925, 58802356037, 58892956572, 58982959538,
  59072364944, 59161172799, 59249383114, 59336995900, 59424011168, 59510428930, 59596249200, 59681471991, 59766097318, 59850125196,
  59933555641, 60016388669, 60098624296, 60180262541, 60261303422, 60341746957, 60421593166, 60500842068, 60579493684, 60657548035,
  60735005143, 60811865030, 60888127718, 60963793230, 61038861590, 61113332822, 61187206950, 61260483998, 61333163992, 61405246957,
  61476732918, 61547621902, 61617913934, 61687609041, 61756707249, 61825208585, 61893113076, 61960420748, 62027131628, 62093245743,
  62158763120, 62223683785, 62288007764, 62351735084, 62414865771, 62477399851, 62539337349, 62600678290, 62661422700, 62721570602,
  62781122021, 62840076980, 62898435501, 62956197607, 63013363319, 63069932658, 63125905644, 63181282295, 63236062630, 63290246665,
  63343834417, 63396825901, 63449221130, 63501020117, 63552222873, 63602829407, 63652839728, 63702253843, 63751071756, 63799293471,
  63846918990, 63893948313, 63940381437, 63986218358, 64031459069, 64076103562, 64120151826, 64163603848, 64206459611, 64248719097,
  64290382285, 64331449150, 64371919665, 64411793799, 64451071519, 64489752787, 64527837563, 64565325802, 64602217456, 64638512472,
  64674210793, 64709312359, 64743817103, 64777724956, 64811035841, 64843749677, 64875866378, 64907385852, 64938308000, 64968632716,
  64998359889, 65027489400, 65056021123, 65083954922, 65111290653, 65138028164, 65164167310, 65189707956, 65214649975, 65238993251,
  65262737679, 65285883163, 65308429615, 65330376953, 65351725104, 65372474002, 65392623589, 65412173813, 65431124630, 65449476002,
  65467227899, 65484380296, 65500933175, 65516886525, 65532240341, 65546994622, 65561149375, 65574704612, 65587660350, 65600016612,
  65611773426, 65622930826, 65633488851, 65643447545, 65652806957, 65661567140, 65669728152, 65677290055, 65684252915, 65690616802,
  65696381790, 65701547957, 65706115384, 65710084156, 65713454361, 65716226090, 65718399438, 65719974502, 65720951383, 65721330185,
  65721111014, 65720293977, 65718879185, 65716866754, 65714256799, 65711049436, 65707244785, 65702842966, 65697844101, 65692248314,
  65686055730, 65679266475, 65671880677, 65663898464, 65655319965, 65646145309, 65636374628, 65626008052, 65615045712, 65603487739,
  65591334265, 65578585421, 65565241338, 65551302146, 65536767976, 65521638956, 65505915216, 65489596883, 65472684084, 65455176945,
  65437075590, 65418380142, 65399090723, 65379207451, 65358730445, 65337659820, 65315995690, 65293738169, 65270887374, 65247443420,
  65223406418, 65198776475, 65173553696, 65147738183, 65121330032, 65094329336, 65066736187, 65038550672, 65009772875, 64980402873,
  64950440740, 64919886544, 64888740347, 64857002208, 64824672179, 64791750306, 64758236630, 64724131186, 64689434002, 64654145100,
  64618264496, 64581792199, 64544728212, 64507072533, 64468825150, 64429986045, 64390555191, 64350532554, 64309918090, 64268711747,
  64226913465, 64184523174, 64141540795, 64097966238, 64053799406, 64009040189, 63963688467, 63917744110, 63871206979, 63824076920,
  63776353769, 63728037350, 63679127473, 63629623937, 63579526526, 63528835013, 63477549154, 63425668692, 63373193355, 63320122855,
  63266456889, 63212195138, 63157337264, 63101882914, 63045831715, 62989183275, 62931937185, 62874093014, 62815650312, 62756608606,
  62696967402, 62636726181, 62575884401, 62514441495, 62452396869, 62389749901, 62326499941, 62262646309, 62198188294, 62133125151,
  62067456101, 62001180329, 61934296980, 61866805159, 61798703926, 61729992296, 61660669235, 61590733654, 61520184409, 61449020292,
  61377240027, 61304842264, 61231825570, 61158188419, 61083929176, 61009046079, 60933540509, 60857413832, 60780667393, 60703302879,
  60625322125, 60546726406, 60467516980, 60387695061, 60307261871, 60226218614, 60144566476, 60062306625, 59979440186, 59895968291,
  59811892054, 59727212572, 59641930922, 59556048139, 59469565212, 59382483165, 59294803059, 59206525828, 59117652360, 59028183636,
  58938120589, 58847464162, 58756215420, 58664375212, 58571944342, 58478923623, 58385313906, 58291115968, 58196330565, 58100958435,
  58005000298, 57908456855, 57811328817, 57713616877, 57615321679, 57516443846, 57416984015, 57316942801, 57216320864, 57115118781,
  57013337015, 56910976073, 56808036443, 56704519136, 56600424144, 56495751927, 56390502923, 56284677552, 56178276211, 56071299279,
  55963747112, 55855620046, 55746918362, 55637642354, 55527792295, 55417368437, 55306371009, 55194800219, 55082656217, 54969939167,
  54856649210, 54742786466, 54628351031, 54513342941, 54397762246, 54281608973, 54164883125, 54047584681, 53929713596, 53811269802,
  53692253204, 53572663642, 53452500973, 53331765027, 53210455608, 53088572495, 52966115439, 52843084676, 52719480836, 52595303493,
  52470552279, 52345226710, 52219326272, 52092850511, 51965798854, 51838170698, 51709965959, 51581183968, 51451824022, 51321885387,
  51191367295, 51060268944, 50928589498, 50796328186, 50663484101, 50530056299, 50396043800, 50261445691, 50126260914, 49990488372,
  49854127038, 49717175732, 49579633568, 49441499393, 49302771896, 49163449722, 49023531468, 48883015685, 48741900997, 48600185856,
  48457868664, 48314947769, 48171421467, 48027288129, 47882545938, 47737193018, 47591227433, 47444647384, 47297450915, 47149635699,
  47001199658, 46852140574, 46702456024, 46552143751, 46401201160, 46249625877, 46097415110, 45944566206, 45791076359, 45636942659,
  45482162119, 45326731630, 45170647951, 45013907751, 44856507580, 44698443866, 44539712918, 44380310880, 44220233894, 44059477803,
  43898038288, 43735910859, 43573090846, 43409573382, 43245353396, 43080425595, 42914784450, 42748424178, 42581338786, 42413521900,
  42244966821, 42075666498, 41905613493, 41734799941, 41563217507, 41390857328, 41217709979, 41043765323, 40869012460, 40693439605,
  40517033935, 40339781399, 40161666435, 39982671623, 39802777157, 39621959208, 39440756895, 39259168512, 39077192328, 38894826603,
  38712131176, 38529133293, 38345738533, 38161945093, 37977746884, 37793146331, 37608141575, 37422730736, 37236911913, 37050678799,
  36864033845, 36676975090, 36489500553, 36301608232, 36113291581, 35924543971, 35735372444, 35545784127, 35355758409, 35165288431,
  34974390740, 34783058445, 34591294085, 34399119349, 34206498462, 34013424280, 33819899295, 33625930934, 33431506992, 33236625039,
  33041282607, 32845477218, 32649206352, 32452472564, 32255273304, 32057600819, 31859452453, 31660830794, 31461733154, 31262167452,
  31062120307, 30861572731, 30660532664, 30458997221, 30257057096, 30054537985, 29851520171, 29648000639, 29443976334, 29239444157,
  29034400967, 28828843579, 28622768764, 28416167344, 28209041902, 28001389067, 27793205418, 27584487485, 27375231744, 27165428429,
  26955080110, 26744183101, 26532733673, 26320728013, 26108155796, 25895019577, 25681315387, 25467039167, 25252186804, 25036754118,
  24820736861, 24604130713, 24386924355, 24169120255, 23950713870, 23731700576, 23512075668, 23291834359, 23071059550, 22849819614,
  22627933207, 22405409935, 22182229513, 21958386436, 21733890484, 21508720563, 21282870872, 21056430523, 20829298315, 20601468061,
  20372933478, 20143688121, 19913725427, 19683038711, 19451638262, 19219499910, 18986616525, 18752980782, 18518603226, 18283458169,
  18047537811, 17810852851, 17573376341, 17335157463, 17096149348, 16856323729, 16615671590, 16374183641, 16131850373, 15888682884,
  15644650250, 15399742176, 15153948107, 14907257149, 14659680598, 14411184424, 14161756755, 13911385385, 13660092039, 13407847549,
  13154586512, 12900349457, 12645109891, 12388830677, 12131537652, 11873170632, 11613765016, 11353246382, 11091635904, 10828904761,
  10565032100, 10300001979, 10033790090, 9766370919, 9497725532, 9227830253, 8956660539, 8684192619, 8410394134, 8135260993,
  7858737810, 7580792694, 7301392021, 7020499985, 6738078314, 6454087142, 6168482823, 5881219827, 5592248704, 5301527881,
  5008985354, 4714559167, 4418182112, 4119780463, 3819273294, 3516571904, 3211577407, 2904183851, 2594259664, 2281663284,
  1966231842, 1647774728, 1326067990, 1000837818, 671748852, 338373464, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 936 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 806 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117275061 118184170 1000000 tailC_130_1024 806 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 721947290945 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    721947290945 * 909109 ^ 250 ≤ 33 * 1000000 ^ 250 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 33 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 936, (runPrimalTours 936 130 1024 250 (gsInitList180 936)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 936) (b := 130) (epsP := 1024) (s_sub_b := 806) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117275061) (bp := 118184170) (p := 909109) (q := 1000000)
    (D := 1000000000) (A := 721947290945) (B := 33) (t := 250)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 936 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 767) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 936 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 766) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 936 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 766) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 936 170 44000 19 c169_out = c170_out := by
  have ha0 : runPrimalTours 936 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 936 170 44000 19 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 936 170 44000 t c169_out) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 936 170 44000 14 5 c169_out).trans
        ((congrArg (runPrimalTours 936 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 936 171 44000 6 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 765) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_all : runPrimalTours 936 172 44000 1 c171_out = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 764) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 936 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 936 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c172_out)))) = 278515040 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 936 W14_D_FIN W14_EPS_172 (runCone 936 w14OuterCone c172_out) = 278515040 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 278515040 D24 (40254679 * 40254679) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 936 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 936 936 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 936 936 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 936, (gsSchedUQ24_180 936 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 936 w14OuterStages = (runPrimalTours 936 172 W14_EPS_172 1 (runPrimalTours 936 171 W14_EPS_172 6 (runPrimalTours 936 170 W14_EPS_172 19 (runPrimalTours 936 169 W14_EPS_172 1 (runPrimalTours 936 130 W14_EPS_PRE 250 (gsInitList180 936)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 936 w14OuterStages = (runPrimalTours 936 172 44000 1 (runPrimalTours 936 171 44000 6 (runPrimalTours 936 170 44000 19 (runPrimalTours 936 169 44000 1 (runPrimalTours 936 130 1024 250 (gsInitList180 936)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 936, (runPrimalTours 936 169 44000 1 (runPrimalTours 936 130 1024 250 (gsInitList180 936))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 936, (runPrimalTours 936 170 44000 19 (runPrimalTours 936 169 44000 1 (runPrimalTours 936 130 1024 250 (gsInitList180 936)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h1 r hr
  have h3 : ∀ r ≤ 936, (runPrimalTours 936 171 44000 6 (runPrimalTours 936 170 44000 19 (runPrimalTours 936 169 44000 1 (runPrimalTours 936 130 1024 250 (gsInitList180 936))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 936 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 936) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 936) (le_refl 936)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 936) (le_refl 936)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 278515040 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 936 W14_D_FIN W14_EPS_172
            (runCone 936 w14OuterCone (gsSchedUQ24_180 936 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 936 W14_D_FIN W14_EPS_172 (runCone 936 w14OuterCone c172_out) := hmono_n
      _ = 278515040 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((278515040 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((40254679 * 40254679 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
