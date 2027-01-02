import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1002` Hermite Multiplier (`gamma = 73402439 / 10000 = 7340.243900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x23 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `298671988` (`gamma_exact = 7340.181689 <= 7340.243900`).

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
def W14_GAMMA_NUM : Nat := 73402439
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 23 W14_EPS_172
  , .primal 171 4 W14_EPS_172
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
[0, 2528413888, 5051776000, 7570086336, 10083344896, 12591551680, 15094706688, 17592809920, 20085861376, 22573861056,
  25056808960, 27534705088, 30007549440, 32475342016, 34938082816, 37395771840, 39848409088, 42295994560, 44738528256, 47176010176,
  49608440320, 52035818688, 54458145280, 56875420096, 59287643136, 61694814400, 64096933888, 66494001600, 68886017536, 71272981696,
  73654894080, 76031754688, 78403563520, 80770320576, 83132025856, 85488679360, 87840281088, 90186831040, 92528329216, 94864775616,
  97196170240, 99522513088, 101843804160, 104160043456, 106471230976, 108777366720, 111078450688, 113374482880, 115665463296, 117951391936,
  120232268800, 122508093888, 124778867200, 127044588736, 129305258496, 131560876480, 133811442688, 136056957120, 138297419776, 140532830656,
  142763189760, 144988497088, 147208752640, 149423956416, 151634108416, 153839208640, 156039257088, 158234253760, 160424198656, 162609091776,
  164788933120, 166963722688, 169133460480, 171298146496, 173457780736, 175612363200, 177761893888, 179906372800, 182045799936, 184180175296,
  186309498880, 188433770688, 190552990720, 192667158976, 194776275456, 196880340160, 198979353088, 201073314240, 203162223616, 205246081216,
  207324887040, 209398641088, 211467343360, 213530993856, 215589592576, 217643139520, 219691634688, 221735078080, 223773469696, 225806809536,
  227835097600, 229858333888, 231876518400, 233889651136, 235897732096, 237900761280, 239898738688, 241891664320, 243879538176, 245862360256,
  247840130560, 249812849088, 251780515840, 253743130816, 255700694016, 257653205440, 259600665088, 261543072960, 263480429056, 265412733376,
  267339985920, 269262186688, 271179335680, 273091432896, 274998478336, 276900472000, 278797413888, 280689304000, 282576142336, 284457928896,
  286334663680, 288206346688, 290072977920, 291934557376, 293791085056, 295642560960, 297488985088, 299330357440, 301166678016, 302997946816,
  304824163840, 306645329088, 308461442560, 310272504256, 312078514176, 313879472320, 315675378688, 317466233280, 319252036096, 321032787136,
  322808486400, 324579133888, 326344729600, 328105273536, 329860765696, 331611206080, 333356594688, 335096931520, 336832216576, 338562449856,
  340287631360, 342007761088, 343722839040, 345432865216, 347137839616, 348837762240, 350532633088, 352222452160, 353907219456, 355586934976,
  357261598720, 358931210688, 360595770880, 362255279296, 363909735936, 365559140800, 367203493888, 368842795200, 370477044736, 372106242496,
  373730388480, 375349482688, 376963525120, 378572515776, 380176454656, 381775341760, 383369177088, 384957960640, 386541692416, 388120372416,
  389694000640, 391262577088, 392826101760, 394384574656, 395937995776, 397486365120, 399029682688, 400567948480, 402101162496, 403629324736,
  405152435200, 406670493888, 408183500800, 409691455936, 411194359296, 412692210880, 414185010688, 415672758720, 417155454976, 418633099456,
  420105692160, 421573233088, 423035722240, 424493159616, 425945545216, 427392879040, 428835161088, 430272391360, 431704569856, 433131696576,
  434553771520, 435970794688, 437382766080, 438789685696, 440191553536, 441588369600, 442980133888, 444366846400, 445748507136, 447125116096,
  448496673280, 449863178688, 451224632320, 452581034176, 453932384256, 455278682560, 456619929088, 457956123840, 459287266816, 460613358016,
  461934397440, 463250385088, 464561320960, 465867205056, 467168037376, 468463817920, 469754546688, 471040223680, 472320848896, 473596422336,
  474866944000, 476132413888, 477392832000, 478648198336, 479898512896, 481143775680, 482383986688, 483619145920, 484849253376, 486074309056,
  487294312960, 488509265088, 489719165440, 490924014016, 492123810816, 493318555840, 494508249088, 495692890560, 496872480256, 498047018176,
  499216504320, 500380938688, 501540321280, 502694652096, 503843931136, 504988158400, 506127333888, 507261457600, 508390529536, 509514549696,
  510633518080, 511747434688, 512856299520, 513960112576, 515058873856, 516152583360, 517241241088, 518324847040, 519403401216, 520476903616,
  521545354240, 522608753088, 523667100160, 524720395456, 525768638976, 526811830720, 527849970688, 528883058880, 529911095296, 530934079936,
  531952012800, 532964893888, 533972723200, 534975500736, 535973226496, 536965900480, 537953522688, 538936093120, 539913611776, 540886078656,
  541853493760, 542815857088, 543773168640, 544725428416, 545672636416, 546614792640, 547551897088, 548483949760, 549410950656, 550332899776,
  551249797120, 552161642688, 553068436480, 553970178496, 554866868736, 555758507200, 556645093888, 557526628800, 558403111936, 559274543296,
  560140922880, 561002250688, 561858526720, 562709750976, 563555923456, 564397044160, 565233113088, 566064130240, 566890095616, 567711009216,
  568526871040, 569337681088, 570143439360, 570944145856, 571739800576, 572530403520, 573315954688, 574096454080, 574871901696, 575642297536,
  576407641600, 577167933888, 577923174400, 578673363136, 579418500096, 580158585280, 580893618688, 581623600320, 582348530176, 583068408256,
  583783234560, 584493009088, 585197731840, 585897402816, 586592022016, 587281589440, 587966105088, 588645568960, 589319981056, 589989341376,
  590653649920, 591312906688, 591967111680, 592616264896, 593260366336, 593899416000, 594533413888, 595162360000, 595786254336, 596405096896,
  597018887680, 597627626688, 598231313920, 598829949376, 599423533056, 600012064960, 600595545088, 601173973440, 601747350016, 602315674816,
  602878947840, 603437169088, 603990338560, 604538456256, 605081522176, 605619536320, 606152498688, 606680409280, 607203268096, 607721075136,
  608233830400, 608741533888, 609244185600, 609741785536, 610234333696, 610721830080, 611204274688, 611681667520, 612154008576, 612621297856,
  613083535360, 613540721088, 613992855040, 614439937216, 614881967616, 615318946240, 615750873088, 616177748160, 616599571456, 617016342976,
  617428062720, 617834730688, 618236346880, 618632911296, 619024423936, 619410884800, 619792293888, 620168651200, 620539956736, 620906210496,
  621267412480, 621623562688, 621974661120, 622320707776, 622661702656, 622997645760, 623328537088, 623654376640, 623975164416, 624290900416,
  624601584640, 624907217088, 625207797760, 625503326656, 625793803776, 626079229120, 626359602688, 626634924480, 626905194496, 627170412736,
  627430579200, 627685693888, 627935756800, 628180767936, 628420727296, 628655634880, 628885490688, 629110294720, 629330046976, 629544747456,
  629754396160, 629958993088, 630158538240, 630353031616, 630542473216, 630726863040, 630906201088, 631080487360, 631249721856, 631413904576,
  631573035520, 631727114688, 631876142080, 632020117696, 632159041536, 632292913600, 632421733888, 632545502400, 632664219136, 632777884096,
  632886497280, 632990058688, 633088568320, 633182026176, 633270432256, 633353786560, 633432089088, 633505339840, 633573538816, 633636686016,
  633694781440, 633747825088, 633795816960, 633838757056, 633876645376, 633909481920, 633937266688, 633959999680, 633977680896, 633990310336,
  633997888000, 634000413888, 633997888000, 633990310336, 633977680896, 633959999680, 633937266688, 633909481920, 633876645376, 633838757056,
  633795816960, 633747825088, 633694781440, 633636686016, 633573538816, 633505339840, 633432089088, 633353786560, 633270432256, 633182026176,
  633088568320, 632990058688, 632886497280, 632777884096, 632664219136, 632545502400, 632421733888, 632292913600, 632159041536, 632020117696,
  631876142080, 631727114688, 631573035520, 631413904576, 631249721856, 631080487360, 630906201088, 630726863040, 630542473216, 630353031616,
  630158538240, 629958993088, 629754396160, 629544747456, 629330046976, 629110294720, 628885490688, 628655634880, 628420727296, 628180767936,
  627935756800, 627685693888, 627430579200, 627170412736, 626905194496, 626634924480, 626359602688, 626079229120, 625793803776, 625503326656,
  625207797760, 624907217088, 624601584640, 624290900416, 623975164416, 623654376640, 623328537088, 622997645760, 622661702656, 622320707776,
  621974661120, 621623562688, 621267412480, 620906210496, 620539956736, 620168651200, 619792293888, 619410884800, 619024423936, 618632911296,
  618236346880, 617834730688, 617428062720, 617016342976, 616599571456, 616177748160, 615750873088, 615318946240, 614881967616, 614439937216,
  613992855040, 613540721088, 613083535360, 612621297856, 612154008576, 611681667520, 611204274688, 610721830080, 610234333696, 609741785536,
  609244185600, 608741533888, 608233830400, 607721075136, 607203268096, 606680409280, 606152498688, 605619536320, 605081522176, 604538456256,
  603990338560, 603437169088, 602878947840, 602315674816, 601747350016, 601173973440, 600595545088, 600012064960, 599423533056, 598829949376,
  598231313920, 597627626688, 597018887680, 596405096896, 595786254336, 595162360000, 594533413888, 593899416000, 593260366336, 592616264896,
  591967111680, 591312906688, 590653649920, 589989341376, 589319981056, 588645568960, 587966105088, 587281589440, 586592022016, 585897402816,
  585197731840, 584493009088, 583783234560, 583068408256, 582348530176, 581623600320, 580893618688, 580158585280, 579418500096, 578673363136,
  577923174400, 577167933888, 576407641600, 575642297536, 574871901696, 574096454080, 573315954688, 572530403520, 571739800576, 570944145856,
  570143439360, 569337681088, 568526871040, 567711009216, 566890095616, 566064130240, 565233113088, 564397044160, 563555923456, 562709750976,
  561858526720, 561002250688, 560140922880, 559274543296, 558403111936, 557526628800, 556645093888, 555758507200, 554866868736, 553970178496,
  553068436480, 552161642688, 551249797120, 550332899776, 549410950656, 548483949760, 547551897088, 546614792640, 545672636416, 544725428416,
  543773168640, 542815857088, 541853493760, 540886078656, 539913611776, 538936093120, 537953522688, 536965900480, 535973226496, 534975500736,
  533972723200, 532964893888, 531952012800, 530934079936, 529911095296, 528883058880, 527849970688, 526811830720, 525768638976, 524720395456,
  523667100160, 522608753088, 521545354240, 520476903616, 519403401216, 518324847040, 517241241088, 516152583360, 515058873856, 513960112576,
  512856299520, 511747434688, 510633518080, 509514549696, 508390529536, 507261457600, 506127333888, 504988158400, 503843931136, 502694652096,
  501540321280, 500380938688, 499216504320, 498047018176, 496872480256, 495692890560, 494508249088, 493318555840, 492123810816, 490924014016,
  489719165440, 488509265088, 487294312960, 486074309056, 484849253376, 483619145920, 482383986688, 481143775680, 479898512896, 478648198336,
  477392832000, 476132413888, 474866944000, 473596422336, 472320848896, 471040223680, 469754546688, 468463817920, 467168037376, 465867205056,
  464561320960, 463250385088, 461934397440, 460613358016, 459287266816, 457956123840, 456619929088, 455278682560, 453932384256, 452581034176,
  451224632320, 449863178688, 448496673280, 447125116096, 445748507136, 444366846400, 442980133888, 441588369600, 440191553536, 438789685696,
  437382766080, 435970794688, 434553771520, 433131696576, 431704569856, 430272391360, 428835161088, 427392879040, 425945545216, 424493159616,
  423035722240, 421573233088, 420105692160, 418633099456, 417155454976, 415672758720, 414185010688, 412692210880, 411194359296, 409691455936,
  408183500800, 406670493888, 405152435200, 403629324736, 402101162496, 400567948480, 399029682688, 397486365120, 395937995776, 394384574656,
  392826101760, 391262577088, 389694000640, 388120372416, 386541692416, 384957960640, 383369177088, 381775341760, 380176454656, 378572515776,
  376963525120, 375349482688, 373730388480, 372106242496, 370477044736, 368842795200, 367203493888, 365559140800, 363909735936, 362255279296,
  360595770880, 358931210688, 357261598720, 355586934976, 353907219456, 352222452160, 350532633088, 348837762240, 347137839616, 345432865216,
  343722839040, 342007761088, 340287631360, 338562449856, 336832216576, 335096931520, 333356594688, 331611206080, 329860765696, 328105273536,
  326344729600, 324579133888, 322808486400, 321032787136, 319252036096, 317466233280, 315675378688, 313879472320, 312078514176, 310272504256,
  308461442560, 306645329088, 304824163840, 302997946816, 301166678016, 299330357440, 297488985088, 295642560960, 293791085056, 291934557376,
  290072977920, 288206346688, 286334663680, 284457928896, 282576142336, 280689304000, 278797413888, 276900472000, 274998478336, 273091432896,
  271179335680, 269262186688, 267339985920, 265412733376, 263480429056, 261543072960, 259600665088, 257653205440, 255700694016, 253743130816,
  251780515840, 249812849088, 247840130560, 245862360256, 243879538176, 241891664320, 239898738688, 237900761280, 235897732096, 233889651136,
  231876518400, 229858333888, 227835097600, 225806809536, 223773469696, 221735078080, 219691634688, 217643139520, 215589592576, 213530993856,
  211467343360, 209398641088, 207324887040, 205246081216, 203162223616, 201073314240, 198979353088, 196880340160, 194776275456, 192667158976,
  190552990720, 188433770688, 186309498880, 184180175296, 182045799936, 179906372800, 177761893888, 175612363200, 173457780736, 171298146496,
  169133460480, 166963722688, 164788933120, 162609091776, 160424198656, 158234253760, 156039257088, 153839208640, 151634108416, 149423956416,
  147208752640, 144988497088, 142763189760, 140532830656, 138297419776, 136056957120, 133811442688, 131560876480, 129305258496, 127044588736,
  124778867200, 122508093888, 120232268800, 117951391936, 115665463296, 113374482880, 111078450688, 108777366720, 106471230976, 104160043456,
  101843804160, 99522513088, 97196170240, 94864775616, 92528329216, 90186831040, 87840281088, 85488679360, 83132025856, 80770320576,
  78403563520, 76031754688, 73654894080, 71272981696, 68886017536, 66494001600, 64096933888, 61694814400, 59287643136, 56875420096,
  54458145280, 52035818688, 49608440320, 47176010176, 44738528256, 42295994560, 39848409088, 37395771840, 34938082816, 32475342016,
  30007549440, 27534705088, 25056808960, 22573861056, 20085861376, 17592809920, 15094706688, 12591551680, 10083344896, 7570086336,
  5051776000, 2528413888, 0]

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
[0, 360681711, 720643917, 1079886618, 1438409814, 1796213505, 2153297691, 2509662372, 2865307548, 3220233219,
  3574439385, 3927926046, 4280693202, 4632740853, 4984068999, 5334677640, 5684566776, 6033736407, 6382186533, 6729917154,
  7076928270, 7423219881, 7768791987, 8113644588, 8457777684, 8801191275, 9143885361, 9485859942, 9827115018, 10167650589,
  10507466655, 10846563216, 11184940272, 11522597823, 11859535870, 12195754412, 12531253449, 12866032981, 13200093008, 13533433530,
  13866054547, 14197956059, 14529138066, 14859600568, 15189343565, 15518367058, 15846671046, 16174255529, 16501120507, 16827265980,
  17152691948, 17477398411, 17801385369, 18124652822, 18447200770, 18769029213, 19090138151, 19410527584, 19730197512, 20049147935,
  20367378853, 20684890265, 21001682172, 21317754574, 21633107471, 21947740863, 22261654750, 22574849132, 22887324008, 23199079379,
  23510115245, 23820431606, 24130028461, 24438905811, 24747063656, 25054501995, 25361220829, 25667220158, 25972499981, 26277060299,
  26580901111, 26884022418, 27186424220, 27488106516, 27789069307, 28089312592, 28388836372, 28687640646, 28985725415, 29283090678,
  29579736436, 29875662688, 30170869435, 30465356676, 30759124412, 31052172642, 31344501367, 31636110586, 31927000300, 32217170508,
  32506621211, 32795352408, 33083364100, 33370656287, 33657228968, 33943082144, 34228215814, 34512629979, 34796324639, 35079299794,
  35361555443, 35643091587, 35923908226, 36204005360, 36483382989, 36762041113, 37039979732, 37317198846, 37593698455, 37869478559,
  38144539158, 38418880252, 38692501842, 38965403927, 39237586507, 39509049583, 39779793154, 40049817221, 40319121783, 40587706841,
  40855572394, 41122718443, 41389144988, 41654852028, 41919839564, 42184107596, 42447656123, 42710485146, 42972594665, 43233984680,
  43494655191, 43754606198, 44013837701, 44272349700, 44530142195, 44787215185, 45043568671, 45299202653, 45554117131, 45808312105,
  46061787575, 46314543541, 46566580003, 46817896961, 47068494414, 47318372363, 47567530808, 47815969749, 48063689185, 48310689117,
  48556969544, 48802530467, 49047371885, 49291493799, 49534896208, 49777579112, 50019542511, 50260786405, 50501310794, 50741115678,
  50980201057, 51218566931, 51456213299, 51693140162, 51929347519, 52164835370, 52399603716, 52633652556, 52866981890, 53099591718,
  53331482040, 53562652855, 53793104164, 54022835967, 54251848263, 54480141052, 54707714335, 54934568111, 55160702380, 55386117142,
  55610812397, 55834788145, 56058044386, 56280581119, 56502398345, 56723496064, 56943874275, 57163532979, 57382472175, 57600691864,
  57818192045, 58034972719, 58251033885, 58466375544, 58680997695, 58894900339, 59108083475, 59320547104, 59532291226, 59743315840,
  59953620947, 60163206547, 60372072640, 60580219226, 60787646305, 60994353878, 61200341944, 61405610504, 61610159558, 61813989106,
  62017099148, 62219489684, 62421160715, 62622112241, 62822344262, 63021856778, 63220649789, 63418723296, 63616077299, 63812711798,
  64008626794, 64203822287, 64398298277, 64592054764, 64785091748, 64977409230, 65169007210, 65359885689, 65550044666, 65739484142,
  65928204117, 66116204591, 66303485565, 66490047039, 66675889013, 66861011487, 67045414461, 67229097935, 67412061910, 67594306386,
  67775831362, 67956636839, 68136722817, 68316089296, 68494736276, 68672663757, 68849871739, 69026360221, 69202129204, 69377178688,
  69551508672, 69725119157, 69898010142, 70070181627, 70241633612, 70412366096, 70582379080, 70751672563, 70920246544, 71088101024,
  71255236002, 71421651477, 71587347449, 71752323918, 71916580884, 72080118346, 72242936303, 72405034755, 72566413701, 72727073141,
  72887013075, 73046233502, 73204734421, 73362515832, 73519577734, 73675920127, 73831543010, 73986446383, 74140630245, 74294094595,
  74446839433, 74598864759, 74750170572, 74900756871, 75050623656, 75199770926, 75348198681, 75495906921, 75642895645, 75789164852,
  75934714542, 76079544715, 76223655371, 76367046509, 76509718129, 76651670231, 76792902814, 76933415879, 77073209425, 77212283452,
  77350637960, 77488272950, 77625188421, 77761384373, 77896860807, 78031617722, 78165655119, 78298972999, 78431571361, 78563450206,
  78694609535, 78825049348, 78954769646, 79083770429, 79212051698, 79339613454, 79466455697, 79592578429, 79717981650, 79842665362,
  79966629565, 80089874260, 80212399449, 80334205133, 80455291313, 80575657990, 80695305166, 80814232842, 80932441019, 81049929699,
  81166698883, 81282748573, 81398078770, 81512689476, 81626580692, 81739752420, 81852204661, 81963937417, 82074950690, 82185244481,
  82294818792, 82403673623, 82511808977, 82619224855, 82725921258, 82831898187, 82937155643, 83041693627, 83145512141, 83248611185,
  83350990759, 83452650864, 83553591501, 83653812670, 83753314371, 83852096603, 83950159367, 84047502662, 84144126487, 84240030842,
  84335215725, 84429681136, 84523427073, 84616453535, 84708760520, 84800348027, 84891216053, 84981364597, 85070793656, 85159503228,
  85247493311, 85334763902, 85421314999, 85507146598, 85592258697, 85676651293, 85760324383, 85843277964, 85925512033, 86007026586,
  86087821620, 86167897132, 86247253119, 86325889577, 86403806503, 86481003894, 86557481747, 86633240058, 86708278824, 86782598042,
  86856197709, 86929077822, 87001238379, 87072679376, 87143400811, 87213402681, 87282684983, 87351247716, 87419090877, 87486214464,
  87552618476, 87618302911, 87683267768, 87747513045, 87811038741, 87873844856, 87935931389, 87997298339, 88057945707, 88117873492,
  88177081695, 88235570317, 88293339359, 88350388822, 88406718707, 88462329016, 88517219751, 88571390914, 88624842508, 88677574535,
  88729586999, 88780879903, 88831453251, 88881307047, 88930441294, 88978855998, 89026551163, 89073526794, 89119782897, 89165319477,
  89210136540, 89254234092, 89297612139, 89340270688, 89382209745, 89423429317, 89463929412, 89503710037, 89542771199, 89581112905,
  89618735164, 89655637983, 89691821370, 89727285333, 89762029881, 89796055021, 89829360761, 89861947110, 89893814075, 89924961665,
  89955389887, 89985098749, 90014088259, 90042358424, 90069909251, 90096740747, 90122852919, 90148245772, 90172919313, 90196873547,
  90220108479, 90242624113, 90264420454, 90285497504, 90305855265, 90325493740, 90344412929, 90362612832, 90380093448, 90396854775,
  90412896810, 90428219548, 90442822984, 90456707111, 90469871919, 90482317399, 90494043539, 90505050324, 90515337740, 90524905771,
  90533754398, 90541883604, 90549293368, 90555983671, 90561954492, 90567205809, 90571737600, 90575549843, 90578642516, 90581015596,
  90582669061, 90583602888, 90583817055, 90583311541, 90582086323, 90580141381, 90577476694, 90574092242, 90569988006, 90565163967,
  90559620107, 90553356410, 90546372859, 90538669440, 90530246138, 90521102940, 90511239835, 90500656811, 90489353860, 90477330972,
  90464588141, 90451125362, 90436942630, 90422039941, 90406417294, 90390074689, 90373012127, 90355229610, 90336727143, 90317504731,
  90297562381, 90276900102, 90255517904, 90233415799, 90210593800, 90187051921, 90162790179, 90137808591, 90112107177, 90085685956,
  90058544951, 90030684185, 90002103683, 89972803470, 89942783574, 89912044023, 89880584846, 89848406074, 89815507738, 89781889871,
  89747552507, 89712495680, 89676719425, 89640223778, 89603008777, 89565074458, 89526420860, 89487048022, 89446955982, 89406144780,
  89364614455, 89322365048, 89279396598, 89235709145, 89191302729, 89146177390, 89100333166, 89053770097, 89006488222, 88958487578,
  88909768202, 88860330130, 88810173398, 88759298039, 88707704087, 88655391573, 88602360527, 88548610978, 88494142952, 88438956473,
  88383051564, 88326428245, 88269086534, 88211026446, 88152247993, 88092751184, 88032536025, 87971602519, 87909950665, 87847580458,
  87784491888, 87720684943, 87656159605, 87590915851, 87524953653, 87458272979, 87390873789, 87322756039, 87253919677, 87184364646,
  87114090881, 87043098310, 86971386853, 86898956421, 86825806918, 86751938237, 86677350263, 86602042869, 86526015917, 86449269259,
  86371802734, 86293616167, 86214709369, 86135082136, 86054734248, 85973665467, 85891875572, 85809364361, 85726131650, 85642177270,
  85557501069, 85472102910, 85385982678, 85299140266, 85211575585, 85123288557, 85034279121, 84944547228, 84854092844, 84762915945,
  84671016522, 84578394577, 84485050124, 84390983187, 84296193803, 84200682018, 84104447889, 84007491482, 83909812874, 83811412149,
  83712289401, 83612444732, 83511878252, 83410590078, 83308580336, 83205849157, 83102396679, 82998223047, 82893328411, 82787712928,
  82681376758, 82574320067, 82466543025, 82358045806, 82248828588, 82138891553, 82028234891, 81916858803, 81804763493, 81691949165,
  81578416025, 81464164279, 81349194134, 81233505795, 81117099467, 80999975360, 80882133682, 80763574639, 80644298434, 80524305269,
  80403595341, 80282168844, 80160025970, 80037166906, 79913591836, 79789300937, 79664294383, 79538572341, 79412134974, 79284982439,
  79157114885, 79028532458, 78899235297, 78769223533, 78638497289, 78507056678, 78374901805, 78242032764, 78108449641, 77974152510,
  77839141433, 77703416462, 77566977638, 77429824988, 77291958526, 77153378253, 77014084157, 76874076212, 76733354376, 76591918590,
  76449768781, 76306904857, 76163326709, 76019034210, 75874027214, 75728305555, 75581869048, 75434717485, 75286850637, 75138268252,
  74988970055, 74838955746, 74688224999, 74536777462, 74384612756, 74231730472, 74078130173, 73923811390, 73768773624, 73613016340,
  73456538969, 73299340905, 73141421503, 72982780079, 72823415905, 72663328211, 72502516179, 72340978944, 72178715590, 72015725145,
  71852006580, 71687558807, 71522380672, 71356470952, 71189828351, 71022451495, 70854338925, 70685489089, 70515900337, 70345570907,
  70174498917, 70002682351, 69830119040, 69656806639, 69482742593, 69307929025, 69132368103, 68956061876, 68779012229, 68601221095,
  68422690370, 68243422633, 68063419103, 67882681605, 67701211930, 67519011829, 67336083017, 67152427171, 66968045931, 66782940900,
  66597113598, 66410565553, 66223298254, 66035313155, 65846611670, 65657195176, 65467064964, 65276222334, 65084668549, 64892404834,
  64699432374, 64505752266, 64311365618, 64116273499, 63920476939, 63723976928, 63526774417, 63328870317, 63130265497, 62930960735,
  62730956820, 62530254500, 62328854484, 62126757436, 61923963981, 61720475376, 61516293394, 61311418399, 61105850828, 60899590956,
  60692639016, 60484995313, 60276659988, 60067633136, 59857915537, 59647507187, 59436408034, 59224617978, 59012136871, 58798964515,
  58585100662, 58370545146, 58155297616, 57939357669, 57722724848, 57505398781, 57287378902, 57068664590, 56849255309, 56629150322,
  56408349275, 56186851456, 55964655942, 55741761748, 55518167824, 55293873056, 55068876423, 54843176676, 54616772494, 54389662487,
  54161845192, 53933319243, 53704083024, 53474134839, 53243472912, 53012095649, 52780001242, 52547187396, 52313652143, 52079393329,
  51844408530, 51608695540, 51372251706, 51135074669, 50897161516, 50658509519, 50419115749, 50178977140, 49938090528, 49696452585,
  49454059814, 49210908599, 48966995170, 48722315597, 48476865798, 48230641475, 47983638330, 47735851675, 47487276611, 47237908019,
  46987740545, 46736768582, 46484986261, 46232387422, 45978965603, 45724714013, 45469625594, 45213692790, 44956907626, 44699261675,
  44440746008, 44181351144, 43921066995, 43659882793, 43397787040, 43134767318, 42870810220, 42605901197, 42340024351, 42073162196,
  41805295291, 41536401792, 41266456788, 40995430583, 40723928729, 40451959149, 40179508464, 39906557690, 39633114768, 39359176817,
  39084834533, 38809913615, 38534494350, 38258573725, 37982148688, 37705216143, 37427772953, 37149815935, 36871341864, 36592341564,
  36312817623, 36032766673, 35752185296, 35471070025, 35189417341, 34907217481, 34624473018, 34341180271, 34057335514, 33772934939,
  33487968223, 33202437927, 32916340085, 32629670643, 32342425492, 32054600457, 31766191294, 31477193688, 31187596324, 30897401675,
  30606605203, 30315202289, 30023188233, 29730558254, 29437395258, 29143767623, 28849494011, 28554584034, 28259017413, 27962788648,
  27665907525, 27368352957, 27070119151, 26771295223, 26471779981, 26171567244, 25870650736, 25569024019, 25266680538, 24963613616,
  24659833550, 24355316177, 24050054376, 23744040831, 23437286097, 23129764493, 22821468230, 22512408016, 22202556913, 21891964114,
  21580582760, 21268384595, 20955360614, 20641501539, 20326797874, 20011260729, 19694859193, 19377582984, 19059421562, 18740364046,
  18420421748, 18099560654, 17777768907, 17455034319, 17131378632, 16806772696, 16481151128, 16154554476, 15826956268, 15498319389,
  15168669698, 14837947035, 14506186824, 14173314670, 13839351774, 13504269344, 13168046557, 12830667503, 12492107909, 12152342298,
  11811351773, 11469112699, 11125600576, 10780791680, 10434653700, 10087182600, 9738323049, 9388043218, 9036309549, 8683086308,
  8328335300, 7972016745, 7614087088, 7254500904, 6893208854, 6530169492, 6165310954, 5798571442, 5429883927, 5059174887,
  4686363633, 4311361740, 3934070646, 3554384791, 3172173080, 2787294548, 2399587093, 2008861129, 1614894135, 1217414451,
  816090299, 410501212, 0]

private def eVec130 : List Nat :=
[0, 3846530, 7689727, 11529554, 15365977, 19198959, 23028466, 26854462, 30676912, 34495780,
  38311032, 42122633, 45930547, 49734740, 53535176, 57331822, 61124642, 64913601, 68698666, 72479801,
  76256973, 80030146, 83799287, 87564361, 91325334, 95082172, 98834841, 102583308, 106327537, 110067496,
  113803151, 117534467, 121261412, 124983952, 128702054, 132415683, 136124808, 139829394, 143529408, 147224818,
  150915590, 154601692, 158283090, 161959752, 165631645, 169298737, 172960995, 176618386, 180270878, 183918439,
  187561037, 191198639, 194831213, 198458727, 202081150, 205698449, 209310594, 212917551, 216519289, 220115777,
  223706984, 227292878, 230873428, 234448602, 238018369, 241582699, 245141560, 248694922, 252242753, 255785024,
  259321702, 262852759, 266378162, 269897882, 273411889, 276920152, 280422641, 283919327, 287410178, 290895166,
  294374259, 297847430, 301314647, 304775882, 308231105, 311680286, 315123397, 318560407, 321991289, 325416012,
  328834548, 332246868, 335652944, 339052746, 342446245, 345833415, 349214225, 352588647, 355956654, 359318217,
  362673308, 366021900, 369363963, 372699471, 376028395, 379350708, 382666383, 385975391, 389277707, 392573301,
  395862148, 399144219, 402419489, 405687930, 408949515, 412204217, 415452011, 418692869, 421926764, 425153671,
  428373564, 431586415, 434792200, 437990891, 441182464, 444366892, 447544149, 450714211, 453877051, 457032644,
  460180964, 463321987, 466455687, 469582039, 472701019, 475812601, 478916760, 482013473, 485102714, 488184459,
  491258683, 494325362, 497384473, 500435990, 503479890, 506516149, 509544744, 512565650, 515578844, 518584302,
  521582001, 524571917, 527554028, 530528311, 533494741, 536453297, 539403955, 542346693, 545281489, 548208318,
  551127160, 554037992, 556940791, 559835536, 562722204, 565600773, 568471222, 571333529, 574187672, 577033630,
  579871381, 582700904, 585522178, 588335181, 591139892, 593936291, 596724357, 599504069, 602275406, 605038348,
  607792875, 610538965, 613276600, 616005758, 618726419, 621438565, 624142174, 626837228, 629523706, 632201589,
  634870859, 637531494, 640183477, 642826787, 645461407, 648087317, 650704499, 653312933, 655912601, 658503485,
  661085567, 663658827, 666223248, 668778812, 671325501, 673863296, 676392181, 678912138, 681423148, 683925195,
  686418262, 688902330, 691377384, 693843405, 696300377, 698748283, 701187107, 703616832, 706037441, 708448918,
  710851246, 713244410, 715628394, 718003181, 720368756, 722725102, 725072205, 727410048, 729738617, 732057896,
  734367869, 736668521, 738959839, 741241806, 743514407, 745777629, 748031456, 750275875, 752510870, 754736427,
  756952533, 759159173, 761356333, 763544000, 765722159, 767890797, 770049901, 772199457, 774339451, 776469871,
  778590704, 780701936, 782803555, 784895548, 786977901, 789050604, 791113642, 793167004, 795210678, 797244651,
  799268912, 801283448, 803288248, 805283300, 807268592, 809244113, 811209852, 813165797, 815111936, 817048260,
  818974757, 820891416, 822798227, 824695179, 826582261, 828459462, 830326774, 832184185, 834031685, 835869264,
  837696913, 839514622, 841322381, 843120180, 844908010, 846685862, 848453726, 850211594, 851959457, 853697304,
  855425129, 857142921, 858850673, 860548375, 862236020, 863913600, 865581106, 867238529, 868885863, 870523099,
  872150230, 873767248, 875374146, 876970915, 878557550, 880134042, 881700384, 883256571, 884802594, 886338447,
  887864123, 889379617, 890884920, 892380028, 893864934, 895339632, 896804115, 898258378, 899702416, 901136222,
  902559790, 903973117, 905376195, 906769020, 908151587, 909523891, 910885926, 912237688, 913579173, 914910375,
  916231290, 917541914, 918842243, 920132272, 921411997, 922681414, 923940520, 925189311, 926427782, 927655931,
  928873754, 930081248, 931278410, 932465235, 933641723, 934807868, 935963670, 937109124, 938244229, 939368982,
  940483381, 941587423, 942681106, 943764428, 944837388, 945899982, 946952211, 947994071, 949025562, 950046681,
  951057429, 952057802, 953047801, 954027425, 954996672, 955955541, 956904032, 957842145, 958769878, 959687232,
  960594206, 961490800, 962377013, 963252847, 964118300, 964973374, 965818069, 966652384, 967476321, 968289880,
  969093062, 969885868, 970668298, 971440354, 972202037, 972953349, 973694290, 974424861, 975145066, 975854904,
  976554379, 977243492, 977922244, 978590638, 979248677, 979896362, 980533695, 981160680, 981777319, 982383614,
  982979569, 983565185, 984140467, 984705418, 985260039, 985804336, 986338311, 986861967, 987375309, 987878340,
  988371063, 988853484, 989325605, 989787431, 990238966, 990680214, 991111180, 991531868, 991942283, 992342430,
  992732313, 993111938, 993481309, 993840431, 994189309, 994527950, 994856358, 995174539, 995482498, 995780242,
  996067775, 996345104, 996612235, 996869174, 997115926, 997352500, 997578900, 997795133, 998001206, 998197126,
  998382898, 998558531, 998724031, 998879405, 999024661, 999159804, 999284844, 999399787, 999504641, 999599414,
  999684112, 999758745, 999823319, 999877843, 999922326, 999956774, 999981197, 999995603, 1000000000, 999994397,
  999978802, 999953225, 999917673, 999872157, 999816684, 999751265, 999675908, 999590622, 999495417, 999390302,
  999275288, 999150382, 999015596, 998870939, 998716421, 998552052, 998377841, 998193800, 997999938, 997796265,
  997582793, 997359530, 997126489, 996883680, 996631113, 996368799, 996096750, 995814975, 995523487, 995222296,
  994911414, 994590851, 994260620, 993920731, 993571197, 993212029, 992843239, 992464838, 992076839, 991679253,
  991272093, 990855371, 990429099, 989993289, 989547955, 989093107, 988628760, 988154926, 987671617, 987178847,
  986676629, 986164975, 985643898, 985113413, 984573532, 984024269, 983465638, 982897651, 982320323, 981733667,
  981137698, 980532429, 979917874, 979294048, 978660964, 978018638, 977367082, 976706313, 976036344, 975357190,
  974668866, 973971387, 973264767, 972549022, 971824166, 971090215, 970347185, 969595089, 968833944, 968063766,
  967284569, 966496370, 965699184, 964893027, 964077914, 963253863, 962420888, 961579007, 960728234, 959868587,
  959000082, 958122735, 957236562, 956341581, 955437808, 954525259, 953603952, 952673903, 951735129, 950787647,
  949831474, 948866628, 947893125, 946910983, 945920219, 944920851, 943912896, 942896371, 941871295, 940837684,
  939795557, 938744930, 937685824, 936618254, 935542239, 934457797, 933364946, 932263705, 931154090, 930036122,
  928909817, 927775195, 926632274, 925481072, 924321607, 923153899, 921977966, 920793826, 919601499, 918401003,
  917192357, 915975579, 914750690, 913517707, 912276650, 911027537, 909770388, 908505223, 907232059, 905950917,
  904661816, 903364774, 902059812, 900746949, 899426204, 898097596, 896761146, 895416872, 894064794, 892704932,
  891337306, 889961935, 888578838, 887188036, 885789549, 884383395, 882969596, 881548171, 880119140, 878682524,
  877238343, 875786618, 874327370, 872860620, 871386388, 869904696, 868415566, 866919017, 865415073, 863903754,
  862385083, 860859080, 859325769, 857785170, 856237307, 854682200, 853119874, 851550349, 849973649, 848389795,
  846798811, 845200719, 843595542, 841983303, 840364024, 838737729, 837104441, 835464182, 833816977, 832162847,
  830501816, 828833908, 827159146, 825477554, 823789154, 822093971, 820392027, 818683347, 816967953, 815245871,
  813517122, 811781732, 810039723, 808291120, 806535946, 804774226, 803005982, 801231240, 799450021, 797662352,
  795868255, 794067755, 792260875, 790447639, 788628071, 786802196, 784970037, 783131618, 781286964, 779436097,
  777579043, 775715825, 773846467, 771970993, 770089427, 768201793, 766308115, 764408416, 762502722, 760591055,
  758673440, 756749901, 754820461, 752885144, 750943974, 748996975, 747044171, 745085585, 743121242, 741151165,
  739175377, 737193903, 735206766, 733213989, 731215597, 729211613, 727202060, 725186961, 723166342, 721140224,
  719108631, 717071587, 715029115, 712981239, 710927980, 708869364, 706805412, 704736149, 702661597, 700581779,
  698496718, 696406438, 694310961, 692210310, 690104508, 687993578, 685877543, 683756424, 681630246, 679499030,
  677362799, 675221576, 673075383, 670924243, 668768178, 666607209, 664441361, 662270654, 660095110, 657914753,
  655729604, 653539685, 651345018, 649145624, 646941527, 644732761, 642519363, 640301369, 638078813, 635851731,
  633620158, 631384128, 629143675, 626898834, 624649639, 622396122, 620138317, 617876257, 615609975, 613339504,
  611064874, 608786119, 606503271, 604216359, 601925417, 599630475, 597331563, 595028713, 592721954, 590411317,
  588096831, 585778526, 583456432, 581130577, 578800990, 576467701, 574130738, 571790128, 569445900, 567098083,
  564746702, 562391787, 560033363, 557671458, 555306100, 552937313, 550565125, 548189563, 545810651, 543428415,
  541042882, 538654076, 536262023, 533866748, 531468275, 529066630, 526661835, 524253917, 521842898, 519428803,
  517011655, 514591478, 512168294, 509742128, 507313002, 504880939, 502445962, 500008092, 497567352, 495123765,
  492677352, 490228134, 487776134, 485321373, 482863872, 480403652, 477940734, 475475139, 473006887, 470535999,
  468062495, 465586396, 463107721, 460626489, 458142722, 455656437, 453167655, 450676395, 448182676, 445686516,
  443187935, 440686951, 438183583, 435677849, 433169766, 430659354, 428146631, 425631613, 423114318, 420594765,
  418072971, 415548951, 413022725, 410494309, 407963719, 405430973, 402896086, 400359076, 397819959, 395278750,
  392735467, 390190125, 387642739, 385093326, 382541902, 379988480, 377433078, 374875710, 372316392, 369755138,
  367191963, 364626882, 362059909, 359491060, 356920349, 354347789, 351773396, 349197183, 346619165, 344039354,
  341457766, 338874413, 336289309, 333702469, 331115629, 328528789, 325941949, 323355109, 320768269, 318181429,
  315594589, 313007749, 310420909, 307834069, 305247229, 302660389, 300073549, 297486709, 294899869, 292313029,
  289726189, 287139349, 284552509, 281965669, 279378828, 276791987, 274205146, 271618305, 269031464, 266444623,
  263857782, 261270941, 258684100, 256097259, 253510418, 250923577, 248336736, 245749895, 243163054, 240576213,
  237989372, 235402531, 232815690, 230228849, 227642008, 225055167, 222468326, 219881485, 217294644, 214707803,
  212120962, 209534121, 206947280, 204360439, 201773598, 199186757, 196599916, 194013075, 191426234, 188839393,
  186252552, 183665711, 181078870, 178492029, 175905188, 173318347, 170731506, 168144665, 165557824, 162970983,
  160384142, 157797301, 155210460, 152623619, 150036778, 147449937, 144863096, 142276255, 139689414, 137102573,
  134515732, 131928891, 129342050, 126755209, 124168368, 121581527, 118994686, 116407845, 113821004, 111234163,
  108647322, 106060481, 103473640, 100886799, 98299958, 95713117, 93126276, 90539435, 87952594, 85365753,
  82778912, 80192071, 77605230, 75018389, 72431548, 69844707, 67257866, 64671025, 62084184, 59497343,
  56910502, 54323661, 51736820, 49149979, 46563138, 43976297, 41389456, 38802615, 36215774, 33628933,
  31042092, 28455251, 25868410, 23281569, 20694728, 18107887, 15521046, 12934205, 10347364, 7760523,
  5173682, 2586841, 0]

private def u130 : List Nat :=
[0, 360681712, 720643918, 1079886619, 1438409815, 1796213506, 2153297692, 2509662373, 2865307549, 3220233220,
  3574439386, 3927926047, 4280693203, 4632740854, 4984069000, 5334677641, 5684566777, 6033736408, 6382186534, 6729917155,
  7076928271, 7423219883, 7768791989, 8113644590, 8457777686, 8801191277, 9143885363, 9485859944, 9827115020, 10167650591,
  10507466657, 10846563218, 11184940274, 11522597825, 11859535872, 12195754414, 12531253451, 12866032983, 13200093010, 13533433532,
  13866054549, 14197956062, 14529138069, 14859600571, 15189343568, 15518367061, 15846671049, 16174255532, 16501120510, 16827265983,
  17152691951, 17477398414, 17801385372, 18124652825, 18447200773, 18769029216, 19090138154, 19410527587, 19730197515, 20049147938,
  20367378856, 20684890268, 21001682176, 21317754578, 21633107475, 21947740867, 22261654754, 22574849136, 22887324012, 23199079383,
  23510115249, 23820431610, 24130028465, 24438905815, 24747063660, 25054501999, 25361220833, 25667220162, 25972499985, 26277060303,
  26580901115, 26884022422, 27186424224, 27488106520, 27789069312, 28089312597, 28388836377, 28687640651, 28985725420, 29283090683,
  29579736441, 29875662693, 30170869440, 30465356681, 30759124417, 31052172647, 31344501372, 31636110591, 31927000305, 32217170513,
  32506621216, 32795352413, 33083364105, 33370656292, 33657228973, 33943082149, 34228215819, 34512629985, 34796324645, 35079299800,
  35361555449, 35643091593, 35923908232, 36204005366, 36483382995, 36762041119, 37039979738, 37317198852, 37593698461, 37869478565,
  38144539164, 38418880258, 38692501848, 38965403933, 39237586513, 39509049589, 39779793160, 40049817227, 40319121789, 40587706847,
  40855572400, 41122718450, 41389144995, 41654852035, 41919839571, 42184107603, 42447656130, 42710485153, 42972594672, 43233984687,
  43494655198, 43754606205, 44013837708, 44272349707, 44530142202, 44787215192, 45043568678, 45299202660, 45554117138, 45808312112,
  46061787582, 46314543548, 46566580010, 46817896968, 47068494421, 47318372370, 47567530816, 47815969757, 48063689193, 48310689125,
  48556969552, 48802530475, 49047371893, 49291493807, 49534896216, 49777579120, 50019542519, 50260786413, 50501310802, 50741115686,
  50980201065, 51218566939, 51456213307, 51693140170, 51929347527, 52164835378, 52399603724, 52633652564, 52866981898, 53099591726,
  53331482048, 53562652863, 53793104172, 54022835976, 54251848272, 54480141061, 54707714344, 54934568120, 55160702389, 55386117151,
  55610812406, 55834788154, 56058044395, 56280581128, 56502398354, 56723496073, 56943874284, 57163532988, 57382472184, 57600691873,
  57818192054, 58034972728, 58251033894, 58466375553, 58680997704, 58894900348, 59108083484, 59320547113, 59532291235, 59743315849,
  59953620956, 60163206556, 60372072649, 60580219236, 60787646315, 60994353888, 61200341954, 61405610514, 61610159568, 61813989116,
  62017099158, 62219489694, 62421160725, 62622112251, 62822344272, 63021856788, 63220649799, 63418723306, 63616077309, 63812711808,
  64008626804, 64203822297, 64398298287, 64592054774, 64785091758, 64977409240, 65169007220, 65359885699, 65550044676, 65739484152,
  65928204127, 66116204601, 66303485575, 66490047049, 66675889023, 66861011497, 67045414472, 67229097946, 67412061921, 67594306397,
  67775831373, 67956636850, 68136722828, 68316089307, 68494736287, 68672663768, 68849871750, 69026360232, 69202129215, 69377178699,
  69551508683, 69725119168, 69898010153, 70070181638, 70241633623, 70412366107, 70582379091, 70751672574, 70920246555, 71088101035,
  71255236013, 71421651488, 71587347460, 71752323929, 71916580895, 72080118357, 72242936314, 72405034766, 72566413712, 72727073152,
  72887013086, 73046233513, 73204734432, 73362515843, 73519577745, 73675920139, 73831543022, 73986446395, 74140630257, 74294094607,
  74446839445, 74598864771, 74750170584, 74900756883, 75050623668, 75199770938, 75348198693, 75495906933, 75642895657, 75789164864,
  75934714554, 76079544727, 76223655383, 76367046521, 76509718141, 76651670243, 76792902826, 76933415891, 77073209437, 77212283464,
  77350637972, 77488272962, 77625188433, 77761384385, 77896860819, 78031617734, 78165655131, 78298973011, 78431571373, 78563450218,
  78694609547, 78825049360, 78954769658, 79083770441, 79212051710, 79339613466, 79466455709, 79592578441, 79717981662, 79842665374,
  79966629577, 80089874272, 80212399461, 80334205145, 80455291325, 80575658002, 80695305179, 80814232855, 80932441032, 81049929712,
  81166698896, 81282748586, 81398078783, 81512689489, 81626580705, 81739752433, 81852204674, 81963937430, 82074950703, 82185244494,
  82294818805, 82403673636, 82511808990, 82619224868, 82725921271, 82831898200, 82937155656, 83041693640, 83145512154, 83248611198,
  83350990772, 83452650877, 83553591514, 83653812683, 83753314384, 83852096616, 83950159380, 84047502675, 84144126500, 84240030855,
  84335215738, 84429681149, 84523427086, 84616453548, 84708760533, 84800348040, 84891216066, 84981364610, 85070793669, 85159503241,
  85247493324, 85334763915, 85421315012, 85507146611, 85592258710, 85676651306, 85760324396, 85843277977, 85925512046, 86007026599,
  86087821633, 86167897145, 86247253132, 86325889590, 86403806516, 86481003907, 86557481760, 86633240071, 86708278837, 86782598055,
  86856197722, 86929077835, 87001238392, 87072679389, 87143400824, 87213402694, 87282684996, 87351247729, 87419090890, 87486214477,
  87552618489, 87618302924, 87683267781, 87747513058, 87811038754, 87873844869, 87935931402, 87997298352, 88057945720, 88117873505,
  88177081708, 88235570330, 88293339372, 88350388835, 88406718720, 88462329029, 88517219764, 88571390927, 88624842521, 88677574548,
  88729587012, 88780879916, 88831453264, 88881307060, 88930441307, 88978856011, 89026551176, 89073526807, 89119782910, 89165319490,
  89210136553, 89254234105, 89297612152, 89340270701, 89382209758, 89423429330, 89463929425, 89503710050, 89542771212, 89581112918,
  89618735177, 89655637996, 89691821383, 89727285346, 89762029894, 89796055034, 89829360774, 89861947123, 89893814088, 89924961678,
  89955389900, 89985098762, 90014088272, 90042358437, 90069909264, 90096740760, 90122852932, 90148245785, 90172919326, 90196873560,
  90220108492, 90242624126, 90264420467, 90285497517, 90305855278, 90325493753, 90344412942, 90362612845, 90380093461, 90396854788,
  90412896823, 90428219561, 90442822997, 90456707124, 90469871932, 90482317412, 90494043552, 90505050337, 90515337753, 90524905784,
  90533754411, 90541883617, 90549293381, 90555983684, 90561954505, 90567205822, 90571737613, 90575549856, 90578642529, 90581015609,
  90582669074, 90583602901, 90583817068, 90583311554, 90582086336, 90580141394, 90577476707, 90574092255, 90569988019, 90565163980,
  90559620120, 90553356423, 90546372872, 90538669453, 90530246151, 90521102953, 90511239848, 90500656824, 90489353873, 90477330985,
  90464588154, 90451125375, 90436942643, 90422039954, 90406417307, 90390074702, 90373012140, 90355229623, 90336727156, 90317504744,
  90297562394, 90276900115, 90255517917, 90233415812, 90210593813, 90187051934, 90162790192, 90137808604, 90112107190, 90085685969,
  90058544964, 90030684198, 90002103696, 89972803483, 89942783587, 89912044036, 89880584859, 89848406087, 89815507751, 89781889884,
  89747552520, 89712495693, 89676719438, 89640223791, 89603008790, 89565074471, 89526420873, 89487048035, 89446955995, 89406144793,
  89364614468, 89322365061, 89279396611, 89235709158, 89191302742, 89146177403, 89100333179, 89053770110, 89006488235, 88958487591,
  88909768215, 88860330143, 88810173411, 88759298052, 88707704100, 88655391586, 88602360540, 88548610991, 88494142965, 88438956486,
  88383051577, 88326428258, 88269086547, 88211026459, 88152248006, 88092751197, 88032536037, 87971602531, 87909950677, 87847580470,
  87784491900, 87720684955, 87656159617, 87590915863, 87524953665, 87458272991, 87390873801, 87322756051, 87253919689, 87184364658,
  87114090893, 87043098322, 86971386865, 86898956433, 86825806930, 86751938249, 86677350275, 86602042881, 86526015929, 86449269271,
  86371802746, 86293616179, 86214709381, 86135082148, 86054734260, 85973665479, 85891875584, 85809364373, 85726131662, 85642177282,
  85557501081, 85472102922, 85385982690, 85299140278, 85211575597, 85123288569, 85034279133, 84944547240, 84854092856, 84762915957,
  84671016534, 84578394589, 84485050136, 84390983199, 84296193815, 84200682030, 84104447901, 84007491494, 83909812886, 83811412161,
  83712289413, 83612444743, 83511878263, 83410590089, 83308580347, 83205849168, 83102396690, 82998223058, 82893328422, 82787712939,
  82681376769, 82574320078, 82466543036, 82358045817, 82248828599, 82138891564, 82028234902, 81916858814, 81804763504, 81691949176,
  81578416036, 81464164290, 81349194145, 81233505806, 81117099478, 80999975371, 80882133693, 80763574650, 80644298445, 80524305280,
  80403595352, 80282168855, 80160025981, 80037166917, 79913591847, 79789300948, 79664294394, 79538572352, 79412134985, 79284982450,
  79157114896, 79028532469, 78899235308, 78769223544, 78638497300, 78507056688, 78374901815, 78242032774, 78108449651, 77974152520,
  77839141443, 77703416472, 77566977648, 77429824998, 77291958536, 77153378263, 77014084167, 76874076222, 76733354386, 76591918600,
  76449768791, 76306904867, 76163326719, 76019034220, 75874027224, 75728305565, 75581869058, 75434717495, 75286850647, 75138268262,
  74988970065, 74838955756, 74688225009, 74536777472, 74384612766, 74231730482, 74078130183, 73923811400, 73768773634, 73613016350,
  73456538979, 73299340915, 73141421513, 72982780088, 72823415914, 72663328220, 72502516188, 72340978953, 72178715599, 72015725154,
  71852006589, 71687558816, 71522380681, 71356470961, 71189828360, 71022451504, 70854338934, 70685489098, 70515900346, 70345570916,
  70174498926, 70002682360, 69830119049, 69656806648, 69482742602, 69307929034, 69132368112, 68956061885, 68779012238, 68601221104,
  68422690379, 68243422642, 68063419112, 67882681614, 67701211939, 67519011838, 67336083026, 67152427180, 66968045940, 66782940908,
  66597113606, 66410565561, 66223298262, 66035313163, 65846611678, 65657195184, 65467064972, 65276222342, 65084668557, 64892404842,
  64699432382, 64505752274, 64311365626, 64116273507, 63920476947, 63723976936, 63526774425, 63328870325, 63130265505, 62930960743,
  62730956828, 62530254508, 62328854492, 62126757444, 61923963989, 61720475384, 61516293402, 61311418407, 61105850836, 60899590964,
  60692639024, 60484995321, 60276659995, 60067633143, 59857915544, 59647507194, 59436408041, 59224617985, 59012136878, 58798964522,
  58585100669, 58370545153, 58155297623, 57939357676, 57722724855, 57505398788, 57287378909, 57068664597, 56849255316, 56629150329,
  56408349282, 56186851463, 55964655949, 55741761755, 55518167831, 55293873063, 55068876430, 54843176683, 54616772501, 54389662494,
  54161845199, 53933319250, 53704083031, 53474134845, 53243472918, 53012095655, 52780001248, 52547187402, 52313652149, 52079393335,
  51844408536, 51608695546, 51372251712, 51135074675, 50897161522, 50658509525, 50419115755, 50178977146, 49938090534, 49696452591,
  49454059820, 49210908605, 48966995176, 48722315603, 48476865804, 48230641481, 47983638336, 47735851681, 47487276617, 47237908025,
  46987740551, 46736768588, 46484986267, 46232387428, 45978965608, 45724714018, 45469625599, 45213692795, 44956907631, 44699261680,
  44440746013, 44181351149, 43921067000, 43659882798, 43397787045, 43134767323, 42870810225, 42605901202, 42340024356, 42073162201,
  41805295296, 41536401797, 41266456793, 40995430588, 40723928734, 40451959154, 40179508469, 39906557695, 39633114773, 39359176822,
  39084834538, 38809913620, 38534494355, 38258573730, 37982148692, 37705216147, 37427772957, 37149815939, 36871341868, 36592341568,
  36312817627, 36032766677, 35752185300, 35471070029, 35189417345, 34907217485, 34624473022, 34341180275, 34057335518, 33772934943,
  33487968227, 33202437931, 32916340089, 32629670647, 32342425496, 32054600461, 31766191298, 31477193692, 31187596328, 30897401679,
  30606605207, 30315202293, 30023188237, 29730558257, 29437395261, 29143767626, 28849494014, 28554584037, 28259017416, 27962788651,
  27665907528, 27368352960, 27070119154, 26771295226, 26471779984, 26171567247, 25870650739, 25569024022, 25266680541, 24963613619,
  24659833553, 24355316180, 24050054379, 23744040834, 23437286100, 23129764496, 22821468233, 22512408019, 22202556916, 21891964117,
  21580582763, 21268384598, 20955360617, 20641501541, 20326797876, 20011260731, 19694859195, 19377582986, 19059421564, 18740364048,
  18420421750, 18099560656, 17777768909, 17455034321, 17131378634, 16806772698, 16481151130, 16154554478, 15826956270, 15498319391,
  15168669700, 14837947037, 14506186826, 14173314672, 13839351776, 13504269346, 13168046559, 12830667505, 12492107911, 12152342300,
  11811351775, 11469112701, 11125600578, 10780791681, 10434653701, 10087182601, 9738323050, 9388043219, 9036309550, 8683086309,
  8328335301, 7972016746, 7614087089, 7254500905, 6893208855, 6530169493, 6165310955, 5798571443, 5429883928, 5059174888,
  4686363634, 4311361741, 3934070647, 3554384792, 3172173081, 2787294549, 2399587094, 2008861130, 1614894136, 1217414452,
  816090300, 410501213, 0]

private def c170_m0 : List Nat :=
[0, 308583339, 616559708, 923929027, 1230691217, 1536846197, 1842393888, 2147334211, 2451667087, 2755392436,
  3058510180, 3361020241, 3662922540, 3964216999, 4264903540, 4564982085, 4864452556, 5163314876, 5461568968, 5759214754,
  6056252158, 6352681104, 6648501514, 6943713313, 7238316424, 7532310772, 7825696281, 8118472875, 8410640479, 8702199018,
  8993148417, 9283488601, 9573219496, 9862341028, 10150853122, 10438755704, 10726048701, 11012732039, 11298805645, 11584269446,
  11869123369, 12153367341, 12437001289, 12720025142, 13002438827, 13284242272, 13565435406, 13846018157, 14125990453, 14405352224,
  14684103399, 14962243907, 15239773678, 15516692641, 15793000727, 16068697865, 16343783986, 16618259021, 16892122900, 17165375555,
  17438016917, 17710046917, 17981465487, 18252272559, 18522468065, 18792051938, 19061024110, 19329384514, 19597133083, 19864269750,
  20130794449, 20396707113, 20662007677, 20926696075, 21190772241, 21454236110, 21717087617, 21979326697, 22240953285, 22501967317,
  22762368729, 23022157457, 23281333438, 23539896608, 23797846903, 24055184261, 24311908620, 24568019917, 24823518089, 25078403075,
  25332674814, 25586333243, 25839378302, 26091809930, 26343628066, 26594832650, 26845423622, 27095400921, 27344764489, 27593514266,
  27841650193, 28089172211, 28336080261, 28582374286, 28828054227, 29073120026, 29317571626, 29561408970, 29804632001, 30047240662,
  30289234897, 30530614650, 30771379865, 31011530486, 31251066458, 31489987726, 31728294235, 31965985931, 32203062759, 32439524666,
  32675371598, 32910603501, 33145220322, 33379222009, 33612608508, 33845379768, 34077535736, 34309076361, 34540001591, 34770311375,
  35000005662, 35229084401, 35457547542, 35685395034, 35912626828, 36139242874, 36365243123, 36590627525, 36815396032, 37039548595,
  37263085166, 37486005697, 37708310139, 37929998446, 38151070570, 38371526463, 38591366079, 38810589372, 39029196295, 39247186802,
  39464560847, 39681318384, 39897459368, 40112983753, 40327891495, 40542182549, 40755856870, 40968914414, 41181355136, 41393178993,
  41604385941, 41814975936, 42024948935, 42234304894, 42443043771, 42651165522, 42858670105, 43065557477, 43271827596, 43477480419,
  43682515905, 43886934012, 44090734698, 44293917921, 44496483640, 44698431814, 44899762402, 45100475363, 45300570657, 45500048243,
  45698908080, 45897150129, 46094774350, 46291780702, 46488169147, 46683939645, 46879092156, 47073626642, 47267543064, 47460841383,
  47653521561, 47845583560, 48037027342, 48227852869, 48418060104, 48607649009, 48796619547, 48984971681, 49172705375, 49359820592,
  49546317296, 49732195451, 49917455021, 50102095971, 50286118266, 50469521871, 50652306751, 50834472872, 51016020200, 51196948701,
  51377258341, 51556949087, 51736020907, 51914473767, 52092307635, 52269522479, 52446118267, 52622094968, 52797452550, 52972190983,
  53146310236, 53319810279, 53492691082, 53664952616, 53836594851, 54007617758, 54178021309, 54347805476, 54516970231, 54685515546,
  54853441395, 55020747750, 55187434585, 55353501874, 55518949591, 55683777711, 55847986210, 56011575062, 56174544243, 56336893730,
  56498623499, 56659733527, 56820223792, 56980094271, 57139344942, 57297975784, 57455986776, 57613377897, 57770149127, 57926300446,
  58081831834, 58236743272, 58391034742, 58544706225, 58697757704, 58850189161, 59002000578, 59153191939, 59303763228, 59453714429,
  59603045527, 59751756506, 59899847351, 60047318049, 60194168585, 60340398946, 60486009118, 60630999089, 60775368846, 60919118378,
  61062247672, 61204756717, 61346645503, 61487914019, 61628562254, 61768590199, 61907997844, 62046785180, 62184952198, 62322498889,
  62459425245, 62595731259, 62731416922, 62866482228, 63000927169, 63134751738, 63267955929, 63400539736, 63532503153, 63663846174,
  63794568793, 63924671005, 64054152805, 64183014189, 64311255151, 64438875687, 64565875792, 64692255463, 64818014695, 64943153484,
  65067671826, 65191569717, 65314847154, 65437504132, 65559540648, 65680956699, 65801752280, 65921927388, 66041482019, 66160416170,
  66278729836, 66396423013, 66513495697, 66629947884, 66745779568, 66860990746, 66975581411, 67089551559, 67202901184, 67315630280,
  67427738840, 67539226857, 67650094324, 67760341233, 67869967576, 67978973344, 68087358527, 68195123114, 68302267095, 68408790458,
  68514693192, 68619975285, 68724636724, 68828677497, 68932097591, 69034896993, 69137075690, 69238633669, 69339570917, 69439887420,
  69539583166, 69638658142, 69737112336, 69834945735, 69932158326, 70028750098, 70124721039, 70220071138, 70314800384, 70408908767,
  70502396276, 70595262902, 70687508636, 70779133469, 70870137393, 70960520401, 71050282486, 71139423643, 71227943865, 71315843148,
  71403121488, 71489778882, 71575815326, 71661230820, 71746025362, 71830198952, 71913751590, 71996683278, 72078994018, 72160683813,
  72241752667, 72322200585, 72402027573, 72481233637, 72559818785, 72637783025, 72715126367, 72791848821, 72867950398, 72943431110,
  73018290971, 73092529994, 73166148195, 73239145590, 73311522195, 73383278028, 73454413109, 73524927457, 73594821092, 73664094037,
  73732746313, 73800777945, 73868188957, 73934979374, 74001149222, 74066698529, 74131627322, 74195935631, 74259623485, 74322690915,
  74385137953, 74446964631, 74508170982, 74568757040, 74628722840, 74688068418, 74746793810, 74804899052, 74862384183, 74919249242,
  74975494267, 75031119299, 75086124379, 75140509548, 75194274848, 75247420321, 75299946011, 75351851962, 75403138218, 75453804824,
  75503851825, 75553279267, 75602087196, 75650275659, 75697844702, 75744794373, 75791124719, 75836835788, 75881927628, 75926400287,
  75970253813, 76013488254, 76056103658, 76098100074, 76139477550, 76180236134, 76220375874, 76259896818, 76298799013, 76337082507,
  76374747346, 76411793578, 76448221248, 76484030402, 76519221085, 76553793342, 76587747216, 76621082750, 76653799987, 76685898968,
  76717379734, 76748242324, 76778486777, 76808113130, 76837121419, 76865511679, 76893283943, 76920438244, 76946974612, 76972893076,
  76998193664, 77022876401, 77046941311, 77070388415, 77093217733, 77115429283, 77137023080, 77157999137, 77178357465, 77198098072,
  77217220962, 77235726139, 77253613601, 77270883345, 77287535364, 77303569648, 77318986184, 77333784953, 77347965935, 77361529104,
  77374474431, 77386801882, 77398511418, 77409602997, 77420076570, 77429932083, 77439169477, 77447788687, 77455789642, 77463172264,
  77469936468, 77476082163, 77481609249, 77486517618, 77490807154, 77494477731, 77497529232, 77499961549, 77501774586, 77502968260,
  77503542495, 77503497224, 77502832389, 77501547939, 77499643832, 77497120034, 77493976518, 77490213264, 77485830261, 77480827504,
  77475204995, 77468962744, 77462100767, 77454619087, 77446517732, 77437796738, 77428456147, 77418496006, 77407916368, 77396717292,
  77384898842, 77372461090, 77359404113, 77345727991, 77331432811, 77316518664, 77300985645, 77284833855, 77268063398, 77250674383,
  77232666923, 77214041134, 77194797137, 77174935057, 77154455021, 77133357160, 77111641609, 77089308506, 77066357992, 77042790211,
  77018605310, 76993803437, 76968384747, 76942349393, 76915697532, 76888429322, 76860544923, 76832044498, 76802928210, 76773196225,
  76742848710, 76711885833, 76680307764, 76648114672, 76615306729, 76581884107, 76547846979, 76513195518, 76477929897, 76442050289,
  76405556869, 76368449810, 76330729285, 76292395467, 76253448528, 76213888640, 76173715974, 76132930701, 76091532990, 76049523008,
  76006900923, 75963666899, 75919821099, 75875363686, 75830294819, 75784614655, 75738323353, 75691421075, 75643907980, 75595784224,
  75547049958, 75497705332, 75447750491, 75397185577, 75346010728, 75294226080, 75241831766, 75188827913, 75135214644, 75080992077,
  75026160325, 74970719495, 74914669690, 74858011006, 74800743535, 74742867362, 74684382566, 74625289221, 74565587392, 74505277140,
  74444358518, 74382831574, 74320696349, 74257952877, 74194601182, 74130641283, 74066073187, 74000896896, 73935112402, 73868719688,
  73801718727, 73734109483, 73665891910, 73597065953, 73527631546, 73457588612, 73386937064, 73315676804, 73243807721, 73171329693,
  73098242586, 73024546252, 72950240531, 72875325250, 72799800221, 72723665242, 72646920097, 72569564554, 72491598366, 72413021269,
  72333832984, 72254033214, 72173621643, 72092597938, 72010961747, 71928712697, 71845850396, 71762374431, 71678284368, 71593579748,
  71508260090, 71422324888, 71335773611, 71248605699, 71160820566, 71072417597, 70983396145, 70893755533, 70803495049, 70712613946,
  70621111440, 70528986708, 70436238885, 70342867062, 70248870282, 70154247539, 70058997772, 69963119862, 69866612627, 69769474815,
  69671705100, 69573302069, 69474264216, 69374589926, 69274277451, 69173328264, 69071743819, 68969525913, 68866676494, 68763196941,
  68659088616, 68554352837, 68448990928, 68343004195, 68236393924, 68129161383, 68021307795, 67912834392, 67803742385, 67694032967,
  67583707312, 67472766549, 67361211762, 67249044068, 67136264622, 67022874449, 66908874528, 66794265930, 66679049679, 66563226807,
  66446798469, 66329765603, 66212129098, 66093889853, 65975048805, 65855606814, 65735564722, 65614923349, 65493683498, 65371845951,
  65249411500, 65126380919, 65002754931, 64878534239, 64753719557, 64628311579, 64502311042, 64375718599, 64248534789, 64120760193,
  63992395372, 63863441418, 63733898391, 63603766822, 63473047222, 63341740080, 63209845866, 63077365026, 62944297987, 62810645153,
  62676406873, 62541583507, 62406175396, 62270182856, 62133606182, 61996445647, 61858701464, 61720373861, 61581463042, 61441969188,
  61301892457, 61161232944, 61019990761, 60878165993, 60735758703, 60592768928, 60449196681, 60305041950, 60160304697, 60014984818,
  59869082224, 59722596800, 59575528404, 59427876868, 59279641996, 59130824081, 58981423817, 58831440827, 58680874792, 58529725276,
  58377991814, 58225674000, 58072771307, 57919283177, 57765209579, 57610549887, 57455303443, 57299469555, 57143047497, 56986036510,
  56828435799, 56670244635, 56511462150, 56352087440, 56192119563, 56031557645, 55870400666, 55708647565, 55546297351, 55383348880,
  55219801305, 55055653507, 54890904208, 54725552085, 54559595767, 54393033835, 54225864945, 54058087578, 53889700164, 53720701079,
  53551088646, 53380861263, 53210017138, 53038554420, 52866471196, 52693765693, 52520435977, 52346479739, 52171894924, 51996679332,
  51820830558, 51644346363, 51467224167, 51289461613, 51111055922, 50932004454, 50752304415, 50571952906, 50390946950, 50209283445,
  50026959158, 49843970763, 49660314813, 49475987739, 49290985852, 49105305295, 48918942209, 48731892433, 48544151641, 48355715336,
  48166578836, 47976737263, 47786185531, 47594918329, 47402930109, 47210215064, 47016767177, 46822580043, 46627646931, 46431960752,
  46235514027, 46038298845, 45840306819, 45641529029, 45441955986, 45241577481, 45040382534, 44838359270, 44635494764, 44431774848,
  44227183829, 44021704132, 43815315770, 43607994688, 43400285805, 43192187381, 42983759255, 42775028673, 42565901213, 42356375073,
  42146444165, 41936110913, 41725373458, 41514229919, 41302678397, 41090712584, 40878334931, 40665543477, 40452336240, 40238711219,
  40024661869, 39810181560, 39595277334, 39379956318, 39164197901, 38947995224, 38731364834, 38514299840, 38296802781, 38078895346,
  37860541760, 37641734879, 37422477195, 37202776135, 36982619494, 36762004842, 36540929711, 36319391623, 36097388058, 35874921571,
  35651989612, 35428584428, 35204703363, 34980349005, 34755518665, 34530220264, 34304440419, 34078160144, 33851387377, 33624119235,
  33396446410, 33168194599, 32939444086, 32710191855, 32480434851, 32250169975, 32019394086, 31788103999, 31556296485, 31323962365,
  31091104224, 30857718690, 30623802342, 30389351709, 30154363269, 29918827255, 29682746237, 29446116529, 29208934401, 28971196042,
  28732891126, 28494022207, 28254585318, 28014576398, 27773991335, 27532825950, 27291075994, 27048737147, 26805798090, 26562261291,
  26318122207, 26073376214, 25828018607, 25582044599, 25335537091, 25088564456, 24840945349, 24592689378, 24343776257, 24094200480,
  23843971828, 23593069207, 23341486817, 23089313768, 22836448861, 22582885908, 22328618626, 22073640570, 21817945177, 21561525762,
  21304392614, 21046521563, 20787905478, 20528537035, 20268426780, 20007549024, 19745895967, 19483478308, 19220269098, 18956317521,
  18691576707, 18426018389, 18159633550, 17892412901, 17624346934, 17355446746, 17085681413, 16815040640, 16543513872, 16271090214,
  15997780963, 15723552090, 15448391722, 15172287653, 14895261608, 14617284418, 14338290682, 14058320928, 13777348663, 13495336750,
  13212311026, 12928211307, 12643072991, 12356821658, 12069478481, 11781014639, 11491409278, 11200646457, 10908701868, 10615549998,
  10321171911, 10025543932, 9728641519, 9430440900, 9130909715, 8830043875, 8527787992, 8224110177, 7918976804, 7612352069,
  7304197698, 6994473827, 6683136808, 6370141113, 6055437291, 5738983769, 5420708543, 5100549657, 4778439903, 4454305555,
  4128065687, 3799631598, 3468904401, 3135778145, 2800121259, 2461792180, 2120628038, 1776438225, 1428998787, 1078035916,
  723214251, 364106164, 0]

private def c170_out : List Nat :=
[0, 301985703, 603371901, 904158573, 1204345696, 1503933249, 1802921210, 2101309557, 2399098268, 2696287321,
  2992876695, 3288866368, 3584256318, 3879046524, 4173236964, 4466827617, 4759818461, 5052209475, 5344000638, 5635191928,
  5925783325, 6215774807, 6505166352, 6793957940, 7082149550, 7369741161, 7656732751, 7943124300, 8228915787, 8514107191,
  8798698492, 9082689668, 9366080699, 9648871565, 9931062244, 10212652717, 10493642962, 10774032960, 11053822690, 11333012131,
  11611601263, 11889590066, 12166978520, 12443766605, 12719954301, 12995541587, 13270528444, 13544914851, 13818700789, 14091886238,
  14364471178, 14636455589, 14907839452, 15178622747, 15448805454, 15718387554, 15987369028, 16255749856, 16523530019, 16790709497,
  17057288271, 17323266322, 17588643631, 17853420179, 18117595947, 18381170916, 18644145067, 18906518381, 19168290840, 19429462425,
  19690033117, 19950002898, 20209371749, 20468139652, 20726306588, 20983872540, 21240837489, 21497201417, 21752964306, 22008126138,
  22262686895, 22516646559, 22770005112, 23022762537, 23274918816, 23526473932, 23777427867, 24027780604, 24277532126, 24526682416,
  24775231456, 25023179229, 25270525719, 25517270908, 25763414780, 26008957318, 26253898506, 26498238327, 26741976765, 26985113803,
  27227649425, 27469583615, 27710916357, 27951647635, 28191777433, 28431305735, 28670232526, 28908557790, 29146281512, 29383403676,
  29619924267, 29855843269, 30091160668, 30325876448, 30559990595, 30793503094, 31026413930, 31258723088, 31490430554, 31721536314,
  31952040353, 32181942657, 32411243212, 32639942003, 32868039017, 33095534240, 33322427658, 33548719258, 33774409025, 33999496947,
  34223983010, 34447867200, 34671149505, 34893829911, 35115908405, 35337384974, 35558259606, 35778532287, 35998203005, 36217271747,
  36435738501, 36653603254, 36870865994, 37087526708, 37303585384, 37519042010, 37733896574, 37948149063, 38161799466, 38374847770,
  38587293964, 38799138036, 39010379973, 39221019765, 39431057399, 39640492863, 39849326146, 40057557236, 40265186122, 40472212791,
  40678637233, 40884459435, 41089679386, 41294297074, 41498312487, 41701725614, 41904536443, 42106744963, 42308351161, 42509355026,
  42709756547, 42909555711, 43108752507, 43307346923, 43505338948, 43702728569, 43899515775, 44095700554, 44291282894, 44486262783,
  44680640210, 44874415162, 45067587628, 45260157596, 45452125054, 45643489991, 45834252394, 46024412252, 46213969553, 46402924285,
  46591276436, 46779025995, 46966172950, 47152717289, 47338659001, 47523998074, 47708734496, 47892868256, 48076399342, 48259327743,
  48441653447, 48623376443, 48804496720, 48985014267, 49164929072, 49344241124, 49522950413, 49701056927, 49878560655, 50055461587,
  50231759712, 50407455020, 50582547500, 50757037141, 50930923933, 51104207867, 51276888932, 51448967118, 51620442415, 51791314814,
  51961584305, 52131250879, 52300314527, 52468775239, 52636633006, 52803887820, 52970539672, 53136588553, 53302034455, 53466877370,
  53631117290, 53794754207, 53957788113, 54120219001, 54282046863, 54443271693, 54603893483, 54763912226, 54923327916, 55082140547,
  55240350112, 55397956605, 55554960021, 55711360353, 55867157597, 56022351747, 56176942798, 56330930745, 56484315584, 56637097310,
  56789275920, 56940851409, 57091823773, 57242193009, 57391959114, 57541122084, 57689681917, 57837638609, 57984992159, 58131742564,
  58277889822, 58423433931, 58568374889, 58712712695, 58856447348, 58999578847, 59142107190, 59284032377, 59425354408, 59566073282,
  59706188999, 59845701560, 59984610964, 60122917212, 60260620305, 60397720243, 60534217027, 60670110658, 60805401137, 60940088466,
  61074172646, 61207653679, 61340531567, 61472806311, 61604477913, 61735546375, 61866011700, 61995873889, 62125132945, 62253788870,
  62381841667, 62509291338, 62636137885, 62762381310, 62888021617, 63013058807, 63137492883, 63261323847, 63384551702, 63507176450,
  63629198093, 63750616633, 63871432072, 63991644411, 64111253653, 64230259799, 64348662850, 64466462807, 64583659671, 64700253443,
  64816244123, 64931631711, 65046416206, 65160597609, 65274175918, 65387151131, 65499523247, 65611292264, 65722458178, 65833020987,
  65942980686, 66052337271, 66161090737, 66269241078, 66376788287, 66483732357, 66590073280, 66695811047, 66800945648, 66905477073,
  67009405311, 67112730350, 67215452179, 67317570786, 67419086158, 67519998282, 67620307144, 67720012731, 67819115030, 67917614027,
  68015509708, 68112802059, 68209491066, 68305576716, 68401058994, 68495937887, 68590213381, 68683885462, 68776954118, 68869419335,
  68961281101, 69052539403, 69143194229, 69233245567, 69322693406, 69411537735, 69499778544, 69587415822, 69674449560, 69760879749,
  69846706380, 69931929445, 70016548937, 70100564849, 70183977174, 70266785907, 70348991043, 70430592578, 70511590507, 70591984828,
  70671775539, 70750962638, 70829546124, 70907525996, 70984902256, 71061674904, 71137843943, 71213409375, 71288371204, 71362729434,
  71436484070, 71509635118, 71582182585, 71654126478, 71725466805, 71796203576, 71866336799, 71935866486, 72004792647, 72073115295,
  72140834442, 72207950102, 72274462290, 72340371020, 72405676308, 72470378171, 72534476625, 72597971689, 72660863382, 72723151723,
  72784836732, 72845918429, 72906396836, 72966271975, 73025543869, 73084212541, 73142278015, 73199740315, 73256599467, 73312855496,
  73368508429, 73423558292, 73478005112, 73531848918, 73585089738, 73637727600, 73689762534, 73741194569, 73792023736, 73842250065,
  73891873586, 73940894330, 73989312329, 74037127614, 74084340217, 74130950170, 74176957504, 74222362252, 74267164445, 74311364116,
  74354961297, 74397956019, 74440348315, 74482138216, 74523325754, 74563910960, 74603893865, 74643274500, 74682052896, 74720229082,
  74757803087, 74794774941, 74831144672, 74866912308, 74902077875, 74936641400, 74970602909, 75003962426, 75036719975, 75068875579,
  75100429259, 75131381036, 75161730929, 75191478957, 75220625136, 75249169482, 75277112009, 75304452729, 75331191653, 75357328790,
  75382864147, 75407797730, 75432129542, 75455859585, 75478987857, 75501514356, 75523439077, 75544762011, 75565483148, 75585602475,
  75605119976, 75624035632, 75642349421, 75660061318, 75677171295, 75693679319, 75709585356, 75724889365, 75739591304, 75753691125,
  75767188777, 75780084203, 75792377342, 75804068129, 75815156493, 75825642357, 75835525639, 75844806252, 75853484101, 75861559085,
  75869031097, 75875900021, 75882165735, 75887828107, 75892886998, 75897342257, 75901193744, 75904441327, 75907084886, 75909124313,
  75910559507, 75911390376, 75911616836, 75911238812, 75910256235, 75908669045, 75906477189, 75903680621, 75900279303, 75896273203,
  75891662297, 75886446566, 75880626000, 75874200593, 75867170347, 75859535269, 75851295373, 75842450677, 75833001206, 75822946990,
  75812288065, 75801024473, 75789156261, 75776683481, 75763606190, 75749924449, 75735638324, 75720747885, 75705253207, 75689154368,
  75672451450, 75655144539, 75637233726, 75618719103, 75599600768, 75579878820, 75559553363, 75538624504, 75517092352, 75494957020,
  75472218622, 75448877275, 75424933102, 75400386224, 75375236766, 75349484853, 75323130613, 75296174177, 75268615675, 75240455240,
  75211693007, 75182329111, 75152363688, 75121796875, 75090628811, 75058859635, 75026489485, 74993518502, 74959946825, 74925774595,
  74891001951, 74855629034, 74819655983, 74783082937, 74745910034, 74708137413, 74669765211, 74630793564, 74591222607, 74551052474,
  74510283297, 74468915207, 74426948333, 74384382802, 74341218740, 74297456270, 74253095516, 74208136605, 74162579661, 74116424806,
  74069672158, 74022321830, 73974373934, 73925828576, 73876685860, 73826945887, 73776608755, 73725674556, 73674143379, 73622015307,
  73569290417, 73515968782, 73462050470, 73407535543, 73352424056, 73296716060, 73240411600, 73183510713, 73126013431, 73067919779,
  73009229775, 72949943432, 72890060756, 72829581746, 72768506392, 72706834676, 72644566572, 72581702045, 72518241053, 72454183544,
  72389529456, 72324278718, 72258431249, 72191986959, 72124945747, 72057307500, 71989072097, 71920239405, 71850809279, 71780781561,
  71710156082, 71638932660, 71567111100, 71494691193, 71421672717, 71348055436, 71273839098, 71199023437, 71123608170, 71047593000,
  70970977613, 70893761676, 70815944840, 70737526737, 70658506979, 70578885161, 70498660855, 70417833614, 70336402968, 70254368426,
  70171729471, 70088485564, 70004636138, 69920180600, 69835118330, 69749448677, 69663170962, 69576284472, 69488788462, 69400682152,
  69311964723, 69222635318, 69132693038, 69042136940, 68950966034, 68859179279, 68766775581, 68673753788, 68580112683, 68485850982,
  68390967324, 68295460264, 68199328262, 68102569669, 68005182704, 67907168782, 67808529300, 67709265999, 67609380768, 67508874932,
  67407749796, 67306006622, 67203646678, 67100671215, 66997081466, 66892878643, 66788063916, 66682638462, 66576603439, 66469959987,
  66362709228, 66254852237, 66146390046, 66037323722, 65927654366, 65817382952, 65706510409, 65595037757, 65482965969, 65370296029,
  65257029040, 65143165891, 65028707422, 64913654482, 64798007961, 64681768671, 64564937404, 64447514933, 64329502013, 64210899380,
  64091707779, 63971927936, 63851560528, 63730606212, 63609065656, 63486939509, 63364228462, 63240933124, 63117053988, 62992591592,
  62867546452, 62741919615, 62615711098, 62488921389, 62361550955, 62233600243, 62105069678, 61975959666, 61846270591, 61716002815,
  61585156644, 61453732399, 61321730378, 61189150856, 61055994088, 60922260306, 60787949684, 60653062408, 60517598643, 60381558531,
  60244942189, 60107749675, 59969981061, 59831636394, 59692715698, 59553218972, 59413146191, 59272497304, 59131272237, 58989470848,
  58847093012, 58704138576, 58560607362, 58416499165, 58271813753, 58126551383, 57980712714, 57834297332, 57687304884, 57539734898,
  57391586874, 57242860371, 57093554828, 56943669653, 56793204780, 56642159550, 56490533270, 56338325216, 56185534628, 56032160713,
  55878202644, 55723659659, 55568530858, 55412815304, 55256512023, 55099620108, 54942138508, 54784066130, 54625401952, 54466144799,
  54306293793, 54145847784, 53984805463, 53823165476, 53660926422, 53498086853, 53334645393, 53170600495, 53005950558, 52840693930,
  52674828903, 52508353847, 52341266941, 52173566305, 52005249997, 51836316216, 51666762999, 51496588010, 51325789166, 51154364238,
  50982310795, 50809626569, 50636308954, 50462355566, 50287763598, 50112530383, 49936653102, 49760128828, 49582954558, 49405127164,
  49226643387, 49047499875, 48867693156, 48687219634, 48506075596, 48324257159, 48141760439, 47958581249, 47774715239, 47590157888,
  47404904489, 47218950139, 47032289729, 46844917923, 46656829149, 46468017576, 46278477164, 46088201484, 45897183781, 45705416945,
  45512893472, 45319605428, 45125544403, 44930701455, 44735067072, 44538631023, 44341382305, 44143309021, 43944398224, 43744635725,
  43544005808, 43342490877, 43140070923, 42936721869, 42732985014, 42528858618, 42324402520, 42119643966, 41914488535, 41708934424,
  41502975544, 41296614320, 41089848893, 40882677383, 40675097889, 40467104104, 40258698479, 40049879054, 39840643846, 39630990854,
  39420913532, 39210405251, 38999473054, 38788124066, 38576337677, 38364107028, 38151448667, 37938355701, 37724830670, 37510895264,
  37296513707, 37081678855, 36866393199, 36650664168, 36434479556, 36217836933, 36000733830, 35783167770, 35565136233, 35346641774,
  35127681844, 34908248689, 34688339653, 34467957324, 34247099013, 34025772640, 33803964824, 33581656577, 33358855839, 33135559726,
  32911858930, 32687579148, 32462800663, 32237520461, 32011735485, 31785442638, 31558638778, 31331320720, 31103485234, 30875123143,
  30646237030, 30416823524, 30186879204, 29956400600, 29725384188, 29493820203, 29261711213, 29029053533, 28795843434, 28562077104,
  28327744216, 28092847326, 27857382465, 27621345574, 27384732540, 27147539183, 26909761256, 26671394437, 26432427408, 26192862637,
  25952695581, 25711921616, 25470536037, 25228534058, 24985998579, 24742997972, 24499350894, 24255066951, 24010125859, 23764522111,
  23518265488, 23271334896, 23023724535, 22775523515, 22526630636, 22277039712, 22026744458, 21775738431, 21524015066, 21271567679,
  21018406559, 20764507536, 20509863480, 20254467066, 19998328840, 19741423112, 19483742083, 19225296452, 18966059271, 18706079722,
  18445310936, 18183724646, 17921311836, 17658063216, 17393969277, 17129041117, 16863247812, 16596579067, 16329024327, 16060572698,
  15791235476, 15520978631, 15249790291, 14977658251, 14704604235, 14430599074, 14155577367, 13879579642, 13602579405, 13324539521,
  13045485825, 12765358134, 12484191847, 12201912542, 11918541393, 11634049579, 11348416247, 11061625455, 10773652895, 10484473054,
  10194066996, 9902411046, 9609480661, 9315252070, 9019692914, 8722799103, 8424515249, 8124809462, 7823648118, 7520995411,
  7216813069, 6911061227, 6603696237, 6294672571, 5983940777, 5671459283, 5357156086, 5040969228, 4722831502, 4402669182,
  4080401342, 3755939281, 3429184113, 3100029886, 2768345028, 2433987978, 2096795865, 1756578081, 1413110672, 1066119829,
  715270193, 360134135, 0]

private def c171_out : List Nat :=
[0, 300345652, 600094859, 899247603, 1197803866, 1495763632, 1793126883, 2089893601, 2386063770, 2681637372,
  2976614389, 3270994805, 3564778603, 3857965765, 4150556275, 4442550115, 4733947268, 5024747717, 5314951446, 5604558437,
  5893568674, 6181982139, 6469798816, 6757018688, 7043641739, 7329667951, 7615097308, 7899929793, 8184165390, 8467804082,
  8750845852, 9033290684, 9315138561, 9596389467, 9877043385, 10157100299, 10436560192, 10715423048, 10993688851, 11271357584,
  11548429232, 11824903778, 12100781205, 12376061498, 12650744640, 12924830616, 13198319409, 13471211004, 13743505384, 14015202533,
  14286302436, 14556805076, 14826710438, 15096018506, 15364729264, 15632842697, 15900358789, 16167277524, 16433598886, 16699322861,
  16964449432, 17228978584, 17492910302, 17756244570, 18018981373, 18281120696, 18542662524, 18803606841, 19063953632, 19323702882,
  19582854576, 19841408699, 20099365237, 20356724174, 20613485495, 20869649186, 21125215232, 21380183619, 21634554332, 21888327356,
  22141502677, 22394080280, 22646060151, 22897442276, 23148226640, 23398413230, 23648002031, 23896993029, 24145386210, 24393181561,
  24640379067, 24886978715, 25132980491, 25378384381, 25623190372, 25867398450, 26111008602, 26354020815, 26596435075, 26838251369,
  27079469684, 27320090006, 27560112323, 27799536622, 28038362890, 28276591114, 28514221282, 28751253380, 28987687397, 29223523319,
  29458761135, 29693400832, 29927442398, 30160885820, 30393731087, 30625978187, 30857627107, 31088677836, 31319130362, 31548984673,
  31778240757, 32006898603, 32234958200, 32462419535, 32689282598, 32915547377, 33141213861, 33366282039, 33590751900, 33814623433,
  34037896626, 34260571469, 34482647951, 34704126062, 34925005790, 35145287125, 35364970056, 35584054573, 35802540665, 36020428322,
  36237717533, 36454408288, 36670500577, 36885994389, 37100889715, 37315186544, 37528884865, 37741984669, 37954485945, 38166388684,
  38377692875, 38588398508, 38798505573, 39008014060, 39216923959, 39425235260, 39632947952, 39840062026, 40046577471, 40252494277,
  40457812434, 40662531932, 40866652761, 41070174910, 41273098369, 41475423127, 41677149175, 41878276501, 42078805096, 42278734949,
  42478066049, 42676798386, 42874931949, 43072466728, 43269402712, 43465739891, 43661478254, 43856617790, 44051158488, 44245100338,
  44438443329, 44631187450, 44823332690, 45014879038, 45205826484, 45396175017, 45585924626, 45775075300, 45963627029, 46151579801,
  46338933606, 46525688433, 46711844271, 46897401109, 47082358937, 47266717744, 47450477519, 47633638252, 47816199932, 47998162548,
  48179526090, 48360290547, 48540455909, 48720022166, 48898989307, 49077357322, 49255126201, 49432295933, 49608866509, 49784837919,
  49960210152, 50134983199, 50309157051, 50482731697, 50655707129, 50828083336, 50999860310, 51171038041, 51341616520, 51511595739,
  51680975688, 51849756359, 52017937743, 52185519832, 52352502617, 52518886090, 52684670243, 52849855069, 53014440559, 53178426706,
  53341813502, 53504600941, 53666789015, 53828377717, 53989367040, 54149756977, 54309547523, 54468738670, 54627330413, 54785322746,
  54942715663, 55099509158, 55255703226, 55411297861, 55566293059, 55720688814, 55874485122, 56027681979, 56180279380, 56332277320,
  56483675796, 56634474804, 56784674341, 56934274403, 57083274987, 57231676090, 57379477709, 57526679841, 57673282484, 57819285635,
  57964689292, 58109493453, 58253698117, 58397303282, 58540308946, 58682715108, 58824521767, 58965728921, 59106336570, 59246344713,
  59385753350, 59524562480, 59662772103, 59800382219, 59937392828, 60073803929, 60209615523, 60344827610, 60479440191, 60613453266,
  60746866836, 60879680901, 61011895462, 61143510519, 61274526073, 61404942126, 61534758677, 61663975728, 61792593280, 61920611333,
  62048029889, 62174848948, 62301068511, 62426688578, 62551709150, 62676130228, 62799951812, 62923173902, 63045796499, 63167819603,
  63289243213, 63410067329, 63530291951, 63649917078, 63768942708, 63887368841, 64005195475, 64122422608, 64239050238, 64355078362,
  64470506978, 64585336082, 64699565670, 64813195738, 64926226281, 65038657294, 65150488771, 65261720705, 65372353090, 65482385917,
  65591819178, 65700652863, 65808886963, 65916521466, 66023556361, 66129991635, 66235827275, 66341063268, 66445699600, 66549736257,
  66653173224, 66756010486, 66858248027, 66959885832, 67060923885, 67161362171, 67261200673, 67360439375, 67459078262, 67557117317,
  67654556524, 67751395867, 67847635330, 67943274897, 68038314553, 68132754283, 68226594072, 68319833905, 68412473767, 68504513645,
  68595953524, 68686793392, 68777033235, 68866673041, 68955712798, 69044152494, 69131992119, 69219231661, 69305871111, 69391910460,
  69477349698, 69562188818, 69646427812, 69730066673, 69813105394, 69895543970, 69977382396, 70058620668, 70139258782, 70219296735,
  70298734524, 70377572149, 70455809608, 70533446902, 70610484032, 70686920998, 70762757803, 70837994451, 70912630944, 70986667288,
  71060103487, 71132939548, 71205175477, 71276811282, 71347846971, 71418282554, 71488118040, 71557353440, 71625988765, 71694024027,
  71761459238, 71828294413, 71894529565, 71960164710, 72025199863, 72089635040, 72153470258, 72216705535, 72279340890, 72341376341,
  72402811908, 72463647611, 72523883471, 72583519509, 72642555747, 72700992208, 72758828914, 72816065890, 72872703160, 72928740748,
  72984178680, 73039016981, 73093255678, 73146894797, 73199934364, 73252374408, 73304214955, 73355456034, 73406097673, 73456139900,
  73505582744, 73554426234, 73602670399, 73650315268, 73697360870, 73743807234, 73789654390, 73834902366, 73879551192, 73923600897,
  73967051509, 74009903057, 74052155569, 74093809074, 74134863599, 74175319172, 74215175819, 74254433567, 74293092442, 74331152469,
  74368613673, 74405476079, 74441739709, 74477404586, 74512470731, 74546938166, 74580806910, 74614076981, 74646748398, 74678821176,
  74710295331, 74741170877, 74771447826, 74801126189, 74830205976, 74858687195, 74886569851, 74913853949, 74940539492, 74966626480,
  74992114912, 75017004784, 75041296090, 75064988822, 75088082969, 75110578518, 75132475453, 75153773756, 75174473405, 75194574375,
  75214076639, 75232980166, 75251284921, 75268990866, 75286097960, 75302606156, 75318515405, 75333825653, 75348536842, 75362648909,
  75376161785, 75389075398, 75401389669, 75413104515, 75424219845, 75434735564, 75444651569, 75453967751, 75462683993, 75470800171,
  75478316152, 75485231796, 75491546951, 75497261476, 75502375238, 75506888113, 75510799987, 75514110759, 75516820335, 75518928630,
  75520435566, 75521341073, 75521645088, 75521347556, 75520448430, 75518947668, 75516845236, 75514141108, 75510835262, 75506927685,
  75502418369, 75497307313, 75491594520, 75485280002, 75478363774, 75470845858, 75462726280, 75454005073, 75444682275, 75434757930,
  75424232087, 75413104799, 75401376123, 75389046122, 75376114863, 75362582416, 75348448857, 75333714264, 75318378719, 75302442309,
  75285905124, 75268767256, 75251028802, 75232689862, 75213750538, 75194210936, 75174071165, 75153331335, 75131991560, 75110051956,
  75087512643, 75064373742, 75040635375, 75016297666, 74991360741, 74965824728, 74939689755, 74912955953, 74885623454, 74857692391,
  74829162898, 74800035109, 74770309159, 74739985184, 74709063321, 74677543706, 74645426475, 74612711766, 74579399716, 74545490461,
  74510984137, 74475880879, 74440180823, 74403884102, 74366990851, 74329501201, 74291415284, 74252733230, 74213455167, 74173581222,
  74133111520, 74092046184, 74050385335, 74008129093, 73965277577, 73921830910, 73877789212, 73833152600, 73787921187, 73742095083,
  73695674395, 73648659225, 73601049671, 73552845831, 73504047797, 73454655658, 73404669498, 73354089395, 73302915422, 73251147647,
  73198786134, 73145830940, 73092282116, 73038139709, 72983403758, 72928074297, 72872151353, 72815634947, 72758525092, 72700821797,
  72642525064, 72583634887, 72524151253, 72464074139, 72403403515, 72342139343, 72280281575, 72217830156, 72154785020, 72091146092,
  72026913288, 71962086514, 71896665665, 71830650625, 71764041269, 71696837461, 71629039052, 71560645882, 71491657778, 71422074555,
  71351896015, 71281121946, 71209752124, 71137786310, 71065224250, 70992065675, 70918310301, 70843957828, 70769007939, 70693460301,
  70617314562, 70540570353, 70463227286, 70385284953, 70306742926, 70227600758, 70147857978, 70067514094, 69986568589, 69905020924,
  69822870533, 69740116823, 69656759175, 69572796939, 69488229437, 69403055959, 69317275762, 69230888067, 69143892059, 69056286884,
  68968071646, 68879245406, 68789807178, 68699755928, 68609090566, 68517809946, 68425912858, 68333398026, 68240264096, 68146509633,
  68052133107, 67957132880, 67861507185, 67765257421, 67668384970, 67570891196, 67472777804, 67374046648, 67274699021, 67174736195,
  67074159402, 66972969879, 66871168846, 66768757504, 66665737036, 66562108581, 66457873287, 66353032282, 66247586677, 66141537565,
  66034885993, 65927632965, 65819779518, 65711326727, 65602275538, 65492626853, 65382381665, 65271540920, 65160105575, 65048076707,
  64935455178, 64822241802, 64708437405, 64594042850, 64479058924, 64363486395, 64247326013, 64130578508, 64013244591, 63895324984,
  63776820391, 63657731465, 63538058840, 63417803162, 63296965057, 63175545194, 63053544159, 62930962425, 62807800507, 62684058902,
  62559738632, 62434839696, 62309362562, 62183307677, 62056675468, 61929466340, 61801680679, 61673318850, 61544381196, 61414868005,
  61284779579, 61154116197, 61022878117, 60891065576, 60758678788, 60625717909, 60492183109, 60358074535, 60223392313, 60088136544,
  59952307269, 59815904544, 59678928401, 59541378847, 59403255867, 59264559421, 59125289444, 58985445845, 58845028470, 58704037178,
  58562471803, 58420332154, 58277618012, 58134329131, 57990465753, 57846028518, 57701017001, 57555430836, 57409269541, 57262532603,
  57115219571, 56967329873, 56818862906, 56669818591, 56520196259, 56369995208, 56219214703, 56067853977, 55915912227, 55763388617,
  55610282376, 55456592597, 55302318334, 55147458606, 54992012499, 54835978953, 54679356870, 54522145220, 54364342822, 54205948789,
  54046961966, 53887381039, 53727204648, 53566431388, 53405059806, 53243088523, 53080515986, 52917340592, 52753560685, 52589174555,
  52424180568, 52258576902, 52092361674, 51925532942, 51758088902, 51590027590, 51421346671, 51252044061, 51082117533, 50911564655,
  50740383162, 50568570449, 50396124134, 50223041414, 50049319625, 49874955950, 49699947468, 49524291181, 49347983966, 49171022570,
  48993403647, 48815123733, 48636179241, 48456566466, 48276281534, 48095320572, 47913679403, 47731353691, 47548338926, 47364630416,
  47180223273, 46995112405, 46809292493, 46622757984, 46435503067, 46247521724, 46058807549, 45869353812, 45679153430, 45488198929,
  45296482406, 45103995486, 44910729264, 44716674268, 44521820311, 44326156439, 44129670809, 43932350533, 43734181488, 43535148033,
  43335232656, 43134415448, 42932672455, 42730543392, 42528026528, 42325120123, 42121884016, 41918345453, 41714410013, 41510075893,
  41305337004, 41100195771, 40894650335, 40688698816, 40482339313, 40275565519, 40068379885, 39860780450, 39652765233, 39444332232,
  39235474901, 39026186611, 38816474405, 38606345408, 38395779010, 38184768352, 37973329982, 37761457007, 37549151967, 37336436552,
  37123274986, 36909660125, 36695594460, 36481085419, 36266120798, 36050698166, 35834815054, 35618468985, 35401657439, 35184382971,
  34966643032, 34748429868, 34529740823, 34310578485, 34090940165, 33870833783, 33650245958, 33429157702, 33207576955, 32985500833,
  32763020028, 32539960237, 32316401743, 32092341532, 31867776547, 31642703691, 31417119822, 31191021755, 30964406260, 30737264160,
  30509598038, 30281404523, 30052680194, 29823421581, 29593625160, 29363281166, 29132392167, 28900954478, 28668964370, 28436418031,
  28203305134, 27969628235, 27735383365, 27500566465, 27265173422, 27029200056, 26792642120, 26555495292, 26317748254, 26079403474,
  25840456409, 25600902435, 25360736847, 25119954859, 24878639371, 24636858755, 24394431668, 24151367716, 23907646615, 23663262858,
  23418226226, 23172515625, 22926125255, 22679144226, 22431471338, 22183100405, 21934025142, 21684239106, 21433735732, 21182508336,
  20930567207, 20677888175, 20424464110, 20170287687, 19915369452, 19659683715, 19403222677, 19145997037, 18887979847, 18629220289,
  18369671494, 18109305195, 17848112376, 17586083747, 17323209799, 17059501630, 16794928316, 16529479562, 16263144813, 15995913175,
  15727795944, 15458759090, 15188790741, 14917878692, 14646044667, 14373259497, 14099457781, 13824680047, 13548899801, 13272079908,
  12994246203, 12715338503, 12435392207, 12154332893, 11872181735, 11588909912, 11304496571, 11018925770, 10732173201, 10444213351,
  10155027284, 9864591325, 9572880931, 9279872331, 8985533166, 8689859346, 8392795483, 8094309687, 7794368334, 7492935618,
  7189973267, 6885441416, 6579296417, 6271492742, 5961980939, 5650719436, 5337636230, 5022669363, 4705751628, 4386809299,
  4065761450, 3742519380, 3416984203, 3089049967, 2758585100, 2425448041, 2089475919, 1750478126, 1408230708, 1062459856,
  712830211, 358914144, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1002 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 872 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118718313 119638610 1000000 tailC_130_1024 872 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 818725494146 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    818725494146 * 920297 ^ 300 ≤ 13 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 13 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1002, (runPrimalTours 1002 130 1024 300 (gsInitList180 1002)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1002) (b := 130) (epsP := 1024) (s_sub_b := 872) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118718313) (bp := 119638610) (p := 920297) (q := 1000000)
    (D := 1000000000) (A := 818725494146) (B := 13) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 1002 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 832) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1002 170 44000 9 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 832) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1002 170 44000 23 u130 = c170_out := by
  have ha0 : runPrimalTours 1002 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1002 170 44000 23 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 1002 170 44000 t u130) (show (23 : Nat) = 14 + 9 from rfl)).trans
      ((runPrimalTours_add 1002 170 44000 14 9 u130).trans
        ((congrArg (runPrimalTours 1002 170 44000 9) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1002 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 831) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1002 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1002 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 298671988 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1002 W14_D_FIN W14_EPS_172 (runCone 1002 w14OuterCone c171_out) = 298671988 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 298671988 D24 (73402439 * 73402439) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1002 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1002 1002 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1002 1002 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1002, (gsSchedUQ24_180 1002 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1002 w14OuterStages = (runPrimalTours 1002 171 W14_EPS_172 4 (runPrimalTours 1002 170 W14_EPS_172 23 (runPrimalTours 1002 130 W14_EPS_PRE 300 (gsInitList180 1002)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1002 w14OuterStages = (runPrimalTours 1002 171 44000 4 (runPrimalTours 1002 170 44000 23 (runPrimalTours 1002 130 1024 300 (gsInitList180 1002)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1002, (runPrimalTours 1002 170 44000 23 (runPrimalTours 1002 130 1024 300 (gsInitList180 1002))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 23 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1002 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1002) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1002) (le_refl 1002)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1002) (le_refl 1002)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 298671988 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1002 W14_D_FIN W14_EPS_172
            (runCone 1002 w14OuterCone (gsSchedUQ24_180 1002 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1002 W14_D_FIN W14_EPS_172 (runCone 1002 w14OuterCone c171_out) := hmono_n
      _ = 298671988 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((298671988 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((73402439 * 73402439 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
