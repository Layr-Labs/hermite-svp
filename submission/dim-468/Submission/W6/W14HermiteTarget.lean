import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 468` Hermite Multiplier (`gamma = 647749 / 10000 = 64.774900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x25` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `139952786` (`gamma_exact = 64.774891 <= 64.774900`).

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
def W14_GAMMA_NUM : Nat := 647749
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 25 W14_EPS_172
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
[0, 1179589696, 2354127616, 3523613760, 4688048128, 5847430720, 7001761536, 8151040576, 9295267840, 10434443328,
  11568567040, 12697638976, 13821659136, 14940627520, 16054544128, 17163408960, 18267222016, 19365983296, 20459692800, 21548350528,
  22631956480, 23710510656, 24784013056, 25852463680, 26915862528, 27974209600, 29027504896, 30075748416, 31118940160, 32157080128,
  33190168320, 34218204736, 35241189376, 36259122240, 37272003328, 38279832640, 39282610176, 40280335936, 41273009920, 42260632128,
  43243202560, 44220721216, 45193188096, 46160603200, 47122966528, 48080278080, 49032537856, 49979745856, 50921902080, 51859006528,
  52791059200, 53718060096, 54640009216, 55556906560, 56468752128, 57375545920, 58277287936, 59173978176, 60065616640, 60952203328,
  61833738240, 62710221376, 63581652736, 64448032320, 65309360128, 66165636160, 67016860416, 67863032896, 68704153600, 69540222528,
  70371239680, 71197205056, 72018118656, 72833980480, 73644790528, 74450548800, 75251255296, 76046910016, 76837512960, 77623064128,
  78403563520, 79179011136, 79949406976, 80714751040, 81475043328, 82230283840, 82980472576, 83725609536, 84465694720, 85200728128,
  85930709760, 86655639616, 87375517696, 88090344000, 88800118528, 89504841280, 90204512256, 90899131456, 91588698880, 92273214528,
  92952678400, 93627090496, 94296450816, 94960759360, 95620016128, 96274221120, 96923374336, 97567475776, 98206525440, 98840523328,
  99469469440, 100093363776, 100712206336, 101325997120, 101934736128, 102538423360, 103137058816, 103730642496, 104319174400, 104902654528,
  105481082880, 106054459456, 106622784256, 107186057280, 107744278528, 108297448000, 108845565696, 109388631616, 109926645760, 110459608128,
  110987518720, 111510377536, 112028184576, 112540939840, 113048643328, 113551295040, 114048894976, 114541443136, 115028939520, 115511384128,
  115988776960, 116461118016, 116928407296, 117390644800, 117847830528, 118299964480, 118747046656, 119189077056, 119626055680, 120057982528,
  120484857600, 120906680896, 121323452416, 121735172160, 122141840128, 122543456320, 122940020736, 123331533376, 123717994240, 124099403328,
  124475760640, 124847066176, 125213319936, 125574521920, 125930672128, 126281770560, 126627817216, 126968812096, 127304755200, 127635646528,
  127961486080, 128282273856, 128598009856, 128908694080, 129214326528, 129514907200, 129810436096, 130100913216, 130386338560, 130666712128,
  130942033920, 131212303936, 131477522176, 131737688640, 131992803328, 132242866240, 132487877376, 132727836736, 132962744320, 133192600128,
  133417404160, 133637156416, 133851856896, 134061505600, 134266102528, 134465647680, 134660141056, 134849582656, 135033972480, 135213310528,
  135387596800, 135556831296, 135721014016, 135880144960, 136034224128, 136183251520, 136327227136, 136466150976, 136600023040, 136728843328,
  136852611840, 136971328576, 137084993536, 137193606720, 137297168128, 137395677760, 137489135616, 137577541696, 137660896000, 137739198528,
  137812449280, 137880648256, 137943795456, 138001890880, 138054934528, 138102926400, 138145866496, 138183754816, 138216591360, 138244376128,
  138267109120, 138284790336, 138297419776, 138304997440, 138307523328, 138304997440, 138297419776, 138284790336, 138267109120, 138244376128,
  138216591360, 138183754816, 138145866496, 138102926400, 138054934528, 138001890880, 137943795456, 137880648256, 137812449280, 137739198528,
  137660896000, 137577541696, 137489135616, 137395677760, 137297168128, 137193606720, 137084993536, 136971328576, 136852611840, 136728843328,
  136600023040, 136466150976, 136327227136, 136183251520, 136034224128, 135880144960, 135721014016, 135556831296, 135387596800, 135213310528,
  135033972480, 134849582656, 134660141056, 134465647680, 134266102528, 134061505600, 133851856896, 133637156416, 133417404160, 133192600128,
  132962744320, 132727836736, 132487877376, 132242866240, 131992803328, 131737688640, 131477522176, 131212303936, 130942033920, 130666712128,
  130386338560, 130100913216, 129810436096, 129514907200, 129214326528, 128908694080, 128598009856, 128282273856, 127961486080, 127635646528,
  127304755200, 126968812096, 126627817216, 126281770560, 125930672128, 125574521920, 125213319936, 124847066176, 124475760640, 124099403328,
  123717994240, 123331533376, 122940020736, 122543456320, 122141840128, 121735172160, 121323452416, 120906680896, 120484857600, 120057982528,
  119626055680, 119189077056, 118747046656, 118299964480, 117847830528, 117390644800, 116928407296, 116461118016, 115988776960, 115511384128,
  115028939520, 114541443136, 114048894976, 113551295040, 113048643328, 112540939840, 112028184576, 111510377536, 110987518720, 110459608128,
  109926645760, 109388631616, 108845565696, 108297448000, 107744278528, 107186057280, 106622784256, 106054459456, 105481082880, 104902654528,
  104319174400, 103730642496, 103137058816, 102538423360, 101934736128, 101325997120, 100712206336, 100093363776, 99469469440, 98840523328,
  98206525440, 97567475776, 96923374336, 96274221120, 95620016128, 94960759360, 94296450816, 93627090496, 92952678400, 92273214528,
  91588698880, 90899131456, 90204512256, 89504841280, 88800118528, 88090344000, 87375517696, 86655639616, 85930709760, 85200728128,
  84465694720, 83725609536, 82980472576, 82230283840, 81475043328, 80714751040, 79949406976, 79179011136, 78403563520, 77623064128,
  76837512960, 76046910016, 75251255296, 74450548800, 73644790528, 72833980480, 72018118656, 71197205056, 70371239680, 69540222528,
  68704153600, 67863032896, 67016860416, 66165636160, 65309360128, 64448032320, 63581652736, 62710221376, 61833738240, 60952203328,
  60065616640, 59173978176, 58277287936, 57375545920, 56468752128, 55556906560, 54640009216, 53718060096, 52791059200, 51859006528,
  50921902080, 49979745856, 49032537856, 48080278080, 47122966528, 46160603200, 45193188096, 44220721216, 43243202560, 42260632128,
  41273009920, 40280335936, 39282610176, 38279832640, 37272003328, 36259122240, 35241189376, 34218204736, 33190168320, 32157080128,
  31118940160, 30075748416, 29027504896, 27974209600, 26915862528, 25852463680, 24784013056, 23710510656, 22631956480, 21548350528,
  20459692800, 19365983296, 18267222016, 17163408960, 16054544128, 14940627520, 13821659136, 12697638976, 11568567040, 10434443328,
  9295267840, 8151040576, 7001761536, 5847430720, 4688048128, 3523613760, 2354127616, 1179589696, 0]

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
[0, 169215800, 337711737, 505487828, 672544093, 838880552, 1004497226, 1169394139, 1333571316, 1497028782,
  1659766565, 1821784693, 1983083195, 2143662102, 2303521445, 2462661257, 2621081572, 2778782424, 2935763848, 3092025880,
  3247568558, 3402391918, 3556495999, 3709880840, 3862546479, 4014492956, 4165720310, 4316228582, 4466017811, 4615088037,
  4763439300, 4911071640, 5057985096, 5204179706, 5349655510, 5494412545, 5638450848, 5781770455, 5924371402, 6066253722,
  6207417449, 6347862614, 6487589247, 6626597377, 6764887030, 6902458230, 7039311000, 7175445360, 7310861328, 7445558919,
  7579538145, 7712799015, 7845341535, 7977165708, 8108271533, 8238659005, 8368328114, 8497278848, 8625511189, 8753025114,
  8879820595, 9005897600, 9131256089, 9255896018, 9379817335, 9503019983, 9625503897, 9747269005, 9868315227, 9988642474,
  10108250650, 10227139648, 10345309353, 10462759638, 10579490365, 10695501386, 10810792540, 10925363652, 11039214533, 11152344979,
  11264754770, 11376443668, 11487411452, 11597657920, 11707182888, 11815986187, 11924067665, 12031427185, 12138064632, 12243979900,
  12349172898, 12453643550, 12557391793, 12660417580, 12762720875, 12864301655, 12965159911, 13065295645, 13164708871, 13263399613,
  13361367908, 13458613802, 13555137352, 13650938625, 13746017696, 13840374650, 13934009581, 14026922591, 14119113790, 14210583296,
  14301331233, 14391357733, 14480662934, 14569246981, 14657110024, 14744252220, 14830673729, 14916374717, 15001355354, 15085615814,
  15169156275, 15251976919, 15334077936, 15415459527, 15496121896, 15576065247, 15655289787, 15733795720, 15811583254, 15888652594,
  15965003945, 16040637517, 16115553518, 16189752154, 16263233629, 16335998143, 16408045894, 16479377076, 16549991881, 16619890496,
  16689073105, 16757539885, 16825291010, 16892326647, 16958646959, 17024252103, 17089142228, 17153317480, 17216777998, 17279523913,
  17341555348, 17402872416, 17463475222, 17523363860, 17582538416, 17640998964, 17698745567, 17755778276, 17812097131, 17867702160,
  17922593377, 17976770783, 18030234366, 18082984100, 18135019943, 18186341836, 18236949706, 18286843461, 18336022992, 18384488172,
  18432238855, 18479274875, 18525596047, 18571202163, 18616092994, 18660268288, 18703727770, 18746471140, 18788498072, 18829808214,
  18870401187, 18910276582, 18949433962, 18987872858, 19025592771, 19062593166, 19098873474, 19134433089, 19169271366, 19203387621,
  19236781126, 19269451111, 19301396758, 19332617202, 19363111527, 19392878761, 19421917875, 19450227781, 19477807325, 19504655284,
  19530770362, 19556151185, 19580796294, 19604704137, 19627873064, 19650301313, 19671987003, 19692928116, 19713122484, 19732567762,
  19751261395, 19769205506, 19786402263, 19802853715, 19818561747, 19833528292, 19847755246, 19861245188, 19873999337, 19886019518,
  19897307522, 19907865100, 19917693967, 19926795800, 19935172239, 19942824887, 19949755264, 19955964898, 19961455279, 19966227859,
  19970284053, 19973625238, 19976252705, 19978167754, 19979371648, 19979865612, 19979650831, 19978728402, 19977099433, 19974764993,
  19971726112, 19967983780, 19963538948, 19958392527, 19952545386, 19945998303, 19938752067, 19930807426, 19922165089, 19912825721,
  19902789945, 19892059019, 19880634716, 19868517400, 19855707508, 19842205315, 19828011054, 19813125030, 19797547384, 19781278211,
  19764318291, 19746667620, 19728326146, 19709293769, 19689570341, 19669155664, 19648049491, 19626251654, 19603761803, 19580579535,
  19556704393, 19532136005, 19506873805, 19480917172, 19454265570, 19426918262, 19398874894, 19370134754, 19340696919, 19310560404,
  19279724159, 19248187070, 19215948116, 19183006048, 19149359545, 19115007217, 19079947601, 19044179331, 19007700791, 18970510285,
  18932606038, 18893986454, 18854649726, 18814593559, 18773815985, 18732314850, 18690087730, 18647132419, 18603446264, 18559026906,
  18513871432, 18467977114, 18421341023, 18373960093, 18325831160, 18276950896, 18227315804, 18176922268, 18125766518, 18073844624,
  18021152504, 17967685860, 17913440394, 17858411418, 17802594033, 17745983120, 17688573325, 17630359041, 17571334399, 17511493239,
  17450829099, 17389335188, 17327004448, 17263829323, 17199801838, 17134913566, 17069155578, 17002518393, 16934991923, 16866565400,
  16797227326, 16726965283, 16655765864, 16583614520, 16510495353, 16436390877, 16361281651, 16285145831, 16207958506, 16129689980,
  16050945805, 15971733904, 15892040898, 15811847803, 15731162560, 15649982288, 15568397683, 15486234444, 15403572858, 15320409912,
  15236742554, 15152567689, 15067882178, 14982682839, 14896966447, 14810723826, 14723957564, 14636664293, 14548840595, 14460483003,
  14371587998, 14282145817, 14192159033, 14101623965, 14010536887, 13918893991, 13826684954, 13733912337, 13640572174, 13546660411,
  13452172939, 13357105583, 13261454099, 13165214172, 13068374487, 12970937517, 12872898724, 12774253489, 12674997113, 12575124813,
  12474719496, 12373849540, 12272333607, 12170181309, 12067372367, 11963901281, 11859777838, 11754980949, 11649504822, 11543438573,
  11436681010, 11329225952, 11221067123, 11112198085, 11002612283, 10892303040, 10781280653, 10669520959, 10557016837, 10443760971,
  10329763916, 10214999992, 10099461408, 9983158873, 9866065449, 9748230329, 9629606654, 9510166168, 9389899866, 9268798470,
  9146852484, 9024073018, 8900429161, 8775910631, 8650506888, 8524207051, 8397022432, 8268919017, 8139884949, 8009908040,
  7879010032, 7747161775, 7614297886, 7480458914, 7345618385, 7209739185, 7072847173, 6934882189, 6795879657, 6655765182,
  6514559965, 6372235214, 6228770106, 6084148732, 5938346818, 5791338886, 5643106040, 5493624645, 5342870201, 5190818984,
  5037438683, 4882725262, 4726623390, 4569101238, 4410125248, 4249659686, 4087666357, 3924105481, 3758933504, 3592104999,
  3423570629, 3253288946, 3081188087, 2907206254, 2731276418, 2553325058, 2373271484, 2191027270, 2006493855, 1819565679,
  1630111647, 1437990794, 1243041018, 1045072733, 843863419, 639141414, 430574941, 217743533, 0]

private def eVec130 : List Nat :=
[0, 10242987, 20444080, 30602958, 40719299, 50792789, 60823113, 70809964, 80753034, 90652021,
  100506627, 110316555, 120081514, 129801215, 139475372, 149103703, 158685931, 168221778, 177710975, 187153252,
  196548345, 205895991, 215195932, 224447913, 233651683, 242806993, 251913597, 260971255, 269979727, 278938779,
  287848178, 296707696, 305517107, 314276189, 322984723, 331642493, 340249286, 348804893, 357309108, 365761727,
  374162551, 382511382, 390808028, 399052296, 407244000, 415382956, 423468981, 431501897, 439481530, 447407706,
  455280257, 463099016, 470863820, 478574508, 486230923, 493832910, 501380318, 508872999, 516310806, 523693596,
  531021229, 538293569, 545510480, 552671832, 559777494, 566827342, 573821252, 580759103, 587640778, 594466161,
  601235141, 607947607, 614603452, 621202572, 627744865, 634230233, 640658578, 647029806, 653343826, 659600550,
  665799891, 671941764, 678026092, 684052799, 690021815, 695933075, 701786519, 707582088, 713319732, 718999401,
  724621052, 730184644, 735690143, 741137515, 746526734, 751857774, 757130617, 762345244, 767501645, 772599808,
  777639729, 782621406, 787544840, 792410036, 797217003, 801965751, 806656295, 811288655, 815862850, 820378905,
  824836848, 829236709, 833578521, 837862320, 842088147, 846256042, 850366051, 854418220, 858412602, 862349247,
  866228212, 870049555, 873813336, 877519618, 881168467, 884759951, 888294139, 891771105, 895190924, 898553671,
  901859427, 905108273, 908300292, 911435571, 914514196, 917536257, 920501847, 923411058, 926263986, 929060728,
  931801384, 934486054, 937114842, 939687851, 942205188, 944666961, 947073279, 949424253, 951719996, 953960622,
  956146247, 958276988, 960352963, 962374293, 964341099, 966253504, 968111632, 969915609, 971665560, 973361615,
  975003903, 976592553, 978127698, 979609470, 981038003, 982413432, 983735893, 985005523, 986222461, 987386845,
  988498816, 989558514, 990566082, 991521662, 992425399, 993277436, 994077919, 994826996, 995524812, 996171516,
  996767256, 997312181, 997806443, 998250190, 998643576, 998986753, 999279872, 999523087, 999716553, 999860423,
  999954854, 1000000000, 999996018, 999943065, 999841298, 999690874, 999491952, 999244691, 998949249, 998605786,
  998214461, 997775436, 997288870, 996754925, 996173761, 995545541, 994870427, 994148580, 993380163, 992565339,
  991704270, 990797314, 989844822, 988847145, 987804630, 986717622, 985586465, 984411496, 983193053, 981931472,
  980627082, 979280215, 977891196, 976460349, 974987997, 973474459, 971920052, 970325089, 968689884, 967014744,
  965299979, 963545892, 961752786, 959920961, 958050715, 956142344, 954196140, 952212395, 950191398, 948133435,
  946038790, 943907746, 941740582, 939537577, 937299006, 935025143, 932716260, 930372624, 927994505, 925582167,
  923135873, 920655885, 918142462, 915595861, 913016337, 910404144, 907759532, 905082752, 902374050, 899633672,
  896861862, 894058862, 891224911, 888360248, 885465108, 882539727, 879584337, 876599169, 873584451, 870540412,
  867467276, 864365268, 861234609, 858075521, 854888221, 851672926, 848429853, 845159214, 841861222, 838536088,
  835184019, 831805223, 828399906, 824968272, 821510523, 818026860, 814517482, 810982588, 807422373, 803837033,
  800226759, 796591746, 792932181, 789248256, 785540156, 781808068, 778052176, 774272664, 770469713, 766643504,
  762794214, 758922023, 755027106, 751109638, 747169792, 743207740, 739223654, 735217703, 731190054, 727140876,
  723070333, 718978590, 714865810, 710732154, 706577784, 702402859, 698207536, 693991973, 689756326, 685500748,
  681225394, 676930415, 672615962, 668282185, 663929233, 659557253, 655166392, 650756795, 646328606, 641881967,
  637417022, 632933910, 628432772, 623913746, 619376969, 614822579, 610250711, 605661498, 601055076, 596431576,
  591808076, 587184576, 582561076, 577937576, 573314076, 568690576, 564067076, 559443576, 554820076, 550196576,
  545573076, 540949576, 536326076, 531702576, 527079076, 522455576, 517832076, 513208576, 508585076, 503961576,
  499338076, 494714576, 490091076, 485467576, 480844076, 476220576, 471597076, 466973576, 462350076, 457726576,
  453103076, 448479576, 443856076, 439232576, 434609076, 429985576, 425362076, 420738576, 416115076, 411491576,
  406868076, 402244576, 397621076, 392997576, 388374076, 383750576, 379127076, 374503576, 369880076, 365256576,
  360633076, 356009576, 351386076, 346762575, 342139074, 337515573, 332892072, 328268571, 323645070, 319021569,
  314398068, 309774567, 305151066, 300527565, 295904064, 291280563, 286657062, 282033561, 277410060, 272786559,
  268163058, 263539557, 258916056, 254292555, 249669054, 245045553, 240422052, 235798551, 231175050, 226551549,
  221928048, 217304547, 212681046, 208057545, 203434044, 198810543, 194187042, 189563541, 184940040, 180316539,
  175693038, 171069537, 166446036, 161822535, 157199034, 152575533, 147952032, 143328531, 138705030, 134081529,
  129458028, 124834527, 120211026, 115587525, 110964024, 106340523, 101717022, 97093521, 92470020, 87846519,
  83223018, 78599517, 73976016, 69352515, 64729014, 60105513, 55482012, 50858511, 46235010, 41611509,
  36988008, 32364507, 27741006, 23117505, 18494004, 13870503, 9247002, 4623501, 0]

private def u130 : List Nat :=
[0, 169215801, 337711738, 505487829, 672544094, 838880553, 1004497227, 1169394141, 1333571318, 1497028784,
  1659766567, 1821784695, 1983083197, 2143662104, 2303521448, 2462661260, 2621081575, 2778782427, 2935763851, 3092025883,
  3247568561, 3402391922, 3556496003, 3709880844, 3862546483, 4014492960, 4165720314, 4316228586, 4466017816, 4615088042,
  4763439305, 4911071645, 5057985101, 5204179711, 5349655515, 5494412550, 5638450854, 5781770461, 5924371408, 6066253728,
  6207417455, 6347862620, 6487589253, 6626597383, 6764887037, 6902458237, 7039311007, 7175445367, 7310861335, 7445558926,
  7579538152, 7712799022, 7845341543, 7977165716, 8108271541, 8238659013, 8368328122, 8497278856, 8625511197, 8753025122,
  8879820603, 9005897609, 9131256098, 9255896027, 9379817344, 9503019992, 9625503906, 9747269014, 9868315236, 9988642483,
  10108250660, 10227139658, 10345309363, 10462759648, 10579490375, 10695501396, 10810792550, 10925363662, 11039214543, 11152344989,
  11264754780, 11376443679, 11487411463, 11597657931, 11707182899, 11815986198, 11924067676, 12031427196, 12138064643, 12243979911,
  12349172909, 12453643561, 12557391805, 12660417592, 12762720887, 12864301667, 12965159923, 13065295657, 13164708883, 13263399625,
  13361367920, 13458613814, 13555137364, 13650938637, 13746017708, 13840374663, 13934009594, 14026922604, 14119113803, 14210583309,
  14301331246, 14391357746, 14480662947, 14569246994, 14657110037, 14744252233, 14830673742, 14916374730, 15001355367, 15085615827,
  15169156288, 15251976933, 15334077950, 15415459541, 15496121910, 15576065261, 15655289801, 15733795734, 15811583268, 15888652608,
  15965003959, 16040637531, 16115553532, 16189752168, 16263233643, 16335998157, 16408045908, 16479377090, 16549991895, 16619890510,
  16689073119, 16757539900, 16825291025, 16892326662, 16958646974, 17024252118, 17089142243, 17153317495, 17216778013, 17279523928,
  17341555363, 17402872431, 17463475237, 17523363875, 17582538431, 17640998979, 17698745582, 17755778291, 17812097146, 17867702175,
  17922593392, 17976770798, 18030234381, 18082984115, 18135019958, 18186341851, 18236949721, 18286843476, 18336023007, 18384488187,
  18432238870, 18479274890, 18525596062, 18571202178, 18616093009, 18660268303, 18703727785, 18746471155, 18788498087, 18829808229,
  18870401202, 18910276597, 18949433977, 18987872873, 19025592786, 19062593181, 19098873489, 19134433104, 19169271381, 19203387636,
  19236781141, 19269451126, 19301396773, 19332617217, 19363111542, 19392878776, 19421917890, 19450227796, 19477807340, 19504655299,
  19530770377, 19556151200, 19580796309, 19604704152, 19627873079, 19650301328, 19671987018, 19692928131, 19713122499, 19732567777,
  19751261410, 19769205521, 19786402278, 19802853730, 19818561762, 19833528307, 19847755261, 19861245203, 19873999352, 19886019533,
  19897307537, 19907865115, 19917693982, 19926795815, 19935172254, 19942824902, 19949755279, 19955964913, 19961455294, 19966227874,
  19970284068, 19973625253, 19976252720, 19978167769, 19979371663, 19979865627, 19979650846, 19978728417, 19977099448, 19974765008,
  19971726127, 19967983795, 19963538963, 19958392542, 19952545401, 19945998318, 19938752081, 19930807440, 19922165103, 19912825735,
  19902789959, 19892059033, 19880634730, 19868517414, 19855707522, 19842205329, 19828011068, 19813125044, 19797547398, 19781278225,
  19764318305, 19746667634, 19728326160, 19709293783, 19689570355, 19669155678, 19648049505, 19626251668, 19603761817, 19580579549,
  19556704407, 19532136018, 19506873818, 19480917185, 19454265583, 19426918275, 19398874907, 19370134767, 19340696932, 19310560417,
  19279724172, 19248187083, 19215948129, 19183006061, 19149359558, 19115007230, 19079947614, 19044179344, 19007700804, 18970510298,
  18932606051, 18893986466, 18854649738, 18814593571, 18773815997, 18732314862, 18690087742, 18647132431, 18603446276, 18559026918,
  18513871444, 18467977126, 18421341035, 18373960105, 18325831172, 18276950908, 18227315816, 18176922280, 18125766529, 18073844635,
  18021152515, 17967685871, 17913440405, 17858411429, 17802594044, 17745983131, 17688573336, 17630359052, 17571334410, 17511493250,
  17450829110, 17389335199, 17327004459, 17263829334, 17199801848, 17134913576, 17069155588, 17002518403, 16934991933, 16866565410,
  16797227336, 16726965293, 16655765874, 16583614530, 16510495363, 16436390887, 16361281661, 16285145841, 16207958516, 16129689989,
  16050945814, 15971733913, 15892040907, 15811847812, 15731162569, 15649982297, 15568397692, 15486234453, 15403572867, 15320409921,
  15236742563, 15152567698, 15067882187, 14982682847, 14896966455, 14810723834, 14723957572, 14636664301, 14548840603, 14460483011,
  14371588006, 14282145825, 14192159041, 14101623973, 14010536895, 13918893999, 13826684962, 13733912345, 13640572181, 13546660418,
  13452172946, 13357105590, 13261454106, 13165214179, 13068374494, 12970937524, 12872898731, 12774253496, 12674997120, 12575124820,
  12474719503, 12373849547, 12272333613, 12170181315, 12067372373, 11963901287, 11859777844, 11754980955, 11649504828, 11543438579,
  11436681016, 11329225958, 11221067129, 11112198091, 11002612289, 10892303046, 10781280658, 10669520964, 10557016842, 10443760976,
  10329763921, 10214999997, 10099461413, 9983158878, 9866065454, 9748230334, 9629606659, 9510166173, 9389899871, 9268798475,
  9146852489, 9024073022, 8900429165, 8775910635, 8650506892, 8524207055, 8397022436, 8268919021, 8139884953, 8009908044,
  7879010036, 7747161779, 7614297890, 7480458918, 7345618389, 7209739188, 7072847176, 6934882192, 6795879660, 6655765185,
  6514559968, 6372235217, 6228770109, 6084148735, 5938346821, 5791338889, 5643106043, 5493624648, 5342870204, 5190818987,
  5037438685, 4882725264, 4726623392, 4569101240, 4410125250, 4249659688, 4087666359, 3924105483, 3758933506, 3592105001,
  3423570631, 3253288948, 3081188089, 2907206256, 2731276419, 2553325059, 2373271485, 2191027271, 2006493856, 1819565680,
  1630111648, 1437990795, 1243041019, 1045072734, 843863420, 639141415, 430574942, 217743534, 0]

private def c172_m0 : List Nat :=
[0, 139955677, 279318683, 418089123, 556267109, 693852751, 830846162, 967247456, 1103056748, 1238274156,
  1372899799, 1506933796, 1640376269, 1773227339, 1905487129, 2037155762, 2168233363, 2298720056, 2428615965, 2557921216,
  2686635934, 2814760243, 2942294268, 3069238134, 3195591965, 3321355883, 3446530012, 3571114473, 3695109387, 3818514873,
  3941331051, 4063558037, 4185195946, 4306244893, 4426704989, 4546576345, 4665859068, 4784553265, 4902659042, 5020176508,
  5137105769, 5253446929, 5369200088, 5484365341, 5598942782, 5712932499, 5826334577, 5939149099, 6051376145, 6163015789,
  6274068100, 6384533143, 6494410978, 6603701659, 6712405235, 6820521750, 6928051241, 7034993740, 7141349273, 7247117860,
  7352299514, 7456894242, 7560902044, 7664322915, 7767156843, 7869403808, 7971063782, 8072136730, 8172622607, 8272521362,
  8371832934, 8470557254, 8568694242, 8666243810, 8763205861, 8859580286, 8955366968, 9050565778, 9145176578, 9239199218,
  9332633536, 9425479360, 9517736504, 9609404769, 9700483946, 9790973810, 9880874125, 9970184639, 10058905085, 10147035184,
  10234574639, 10321523138, 10407880353, 10493645939, 10578819533, 10663400755, 10747389205, 10830784465, 10913586097, 10995793641,
  11077406618, 11158424525, 11238846836, 11318673002, 11397902447, 11476534570, 11554568742, 11632004306, 11708840574, 11785076829,
  11860712319, 11935746259, 12010177826, 12084006160, 12157230359, 12229849478, 12301862527, 12373268465, 12444066199, 12514254579,
  12583832393, 12652798362, 12721151131, 12788889264, 12856011231, 12922515396, 12988399995, 13053666394, 13118315943, 13182349974,
  13245769801, 13308577078, 13370773608, 13432360634, 13493339382, 13553711035, 13613476783, 13672637799, 13731195238, 13789150238,
  13846503892, 13903257302, 13959411552, 14014967708, 14069926818, 14124289886, 14178057873, 14231231773, 14283812617, 14335801311,
  14387198714, 14438005777, 14488223405, 14537852514, 14586894139, 14635349102, 14683218178, 14730502153, 14777201850, 14823318018,
  14868851387, 14913802667, 14958172552, 15001961715, 15045170841, 15087800597, 15129851599, 15171324446, 15212219747, 15252538092,
  15292280115, 15331446368, 15370037288, 15408053357, 15445495037, 15482363315, 15518658158, 15554380001, 15589529258, 15624106324,
  15658111572, 15691545356, 15724408009, 15756699843, 15788421116, 15819572097, 15850153037, 15880164163, 15909605682, 15938477778,
  15966780579, 15994514226, 16021678838, 16048274511, 16074301320, 16099759278, 16124648413, 16148968730, 16172720210, 16195902811,
  16218516466, 16240561085, 16262036552, 16282942686, 16303279322, 16323046270, 16342243313, 16360870209, 16378926689, 16396412967,
  16413329655, 16429676305, 16445452529, 16460657823, 16475291653, 16489353546, 16502842909, 16515759118, 16528102072, 16539871081,
  16551065423, 16561684345, 16571727060, 16581192747, 16590080551, 16598389683, 16606119217, 16613268191, 16619835607, 16625820532,
  16631221891, 16636038569, 16640269521, 16643913549, 16646969750, 16649436953, 16651313829, 16652599005, 16653291062, 16653388533,
  16652890026, 16651793975, 16650098765, 16647802728, 16644904143, 16641401364, 16637292557, 16632575830, 16627249231, 16621310945,
  16614758999, 16607591050, 16599805005, 16591398629, 16582369485, 16572715298, 16562433459, 16551521579, 16539976849, 16527796601,
  16514978014, 16501518163, 16487414046, 16472662539, 16457260386, 16441204242, 16424490641, 16407115997, 16389076605, 16370368594,
  16350988091, 16330930925, 16310192763, 16288769102, 16266655256, 16243846345, 16220337285, 16196122768, 16171197252, 16145554939,
  16119189825, 16092095520, 16064265312, 16035692138, 16006368546, 15976286658, 15945438125, 15913814073, 15881405062, 15848200943,
  15814190803, 15779362845, 15743704233, 15707200903, 15669837281, 15631595934, 15592457044, 15552396770, 15511952132, 15471121424,
  15429902915, 15388294865, 15346357113, 15304116905, 15261479820, 15218444055, 15175003521, 15131160643, 15086913562, 15042260398,
  14997199250, 14951723811, 14905836532, 14859535452, 14812818590, 14765683944, 14718124968, 14670135033, 14621721181, 14572890539,
  14523622496, 14473910193, 14423770177, 14373195557, 14322188872, 14270771812, 14218908600, 14166592093, 14113824783, 14060614097,
  14006947830, 13952823553, 13898238796, 13843191082, 13787677891, 13731701778, 13675260193, 13618345383, 13560954693, 13503090709,
  13444750744, 13385942717, 13326653247, 13266863346, 13206580954, 13145803186, 13084620736, 13022859300, 12960599161, 12897837304,
  12834570674, 12770796172, 12706510657, 12641710945, 12576393805, 12510550060, 12444182293, 12377287133, 12309861159, 12241900901,
  12173402835, 12104357196, 12034766552, 11964627218, 11893935465, 11822687480, 11750872938, 11678494394, 11605547879, 11532029334,
  11457934646, 11383259635, 11308000053, 11232151580, 11155702897, 11078656472, 11001007762, 10922752143, 10843884910, 10764401276,
  10684384143, 10603901882, 10522773150, 10441007553, 10358584807, 10275499405, 10191761128, 10107348882, 10022256867, 9936574193,
  9850199660, 9763127081, 9675350173, 9586862491, 9497657472, 9407728431, 9317085657, 9225704980, 9133579270, 9040701202,
  8947081321, 8852693939, 8757531256, 8661603971, 8564885136, 8467423933, 8369173493, 8270105549, 8170211085, 8069480811,
  7967905218, 7865495404, 7762220445, 7658070046, 7553033652, 7447100369, 7340281493, 7232542994, 7123873000, 7014259305,
  6903723634, 6792236819, 6679733457, 6566254078, 6451772187, 6336250648, 6219715298, 6102105953, 5983458012, 5863697053,
  5742844250, 5620870782, 5497755796, 5373483350, 5248029136, 5121367640, 4993479928, 4864342324, 4733930285, 4602220040,
  4469179230, 4334803765, 4199038257, 4061850816, 3923207818, 3783073457, 3641409461, 3498175965, 3353329321, 3206824000,
  3058610552, 2908647404, 2756862552, 2603194040, 2447574660, 2289930686, 2130181192, 1968237477, 1804000655, 1637364774,
  1468198262, 1296359558, 1121685791, 943986353, 763037290, 578564793, 390233502, 197615789, 0]

private def c172_out : List Nat :=
[0, 139952787, 279312919, 418080501, 556255645, 693838462, 830829064, 967227565, 1103034081, 1238248729,
  1372871628, 1506902898, 1640342660, 1773191036, 1905448148, 2037114120, 2168189076, 2298673141, 2428566439, 2557869096,
  2686581236, 2814702984, 2942234465, 3069175804, 3195527124, 3321288549, 3446460201, 3571042203, 3695034675, 3818437736,
  3941251506, 4063476101, 4185111637, 4306158227, 4426615984, 4546485018, 4665765436, 4784457345, 4902560851, 5020076064,
  5137003090, 5253342032, 5369092990, 5484256060, 5598831334, 5712818902, 5826218848, 5939031256, 6051256205, 6162893769,
  6273944018, 6384407017, 6494282825, 6603571496, 6712273080, 6820387620, 6927915154, 7034855714, 7141209325, 7246976008,
  7352155775, 7456748634, 7560754584, 7664173621, 7767005732, 7869250897, 7970909089, 8071980272, 8172464402, 8272361428,
  8371671288, 8470393913, 8568529224, 8666077133, 8763037542, 8859410343, 8955195418, 9050392639, 9145001867, 9239022952,
  9332455733, 9425300037, 9517555678, 9609222459, 9700300169, 9790788583, 9880687465, 9969996563, 10058715612, 10146844330,
  10234382422, 10321329575, 10407685462, 10493449737, 10578622038, 10663201984, 10747189175, 10830583193, 10913383600, 10995589937,
  11077201724, 11158218458, 11238639613, 11318464640, 11397692963, 11476323981, 11554357065, 11631791558, 11708626773, 11784861991,
  11860496462, 11935529399, 12009959981, 12083787346, 12157010594, 12229628779, 12301640910, 12373045947, 12443842797, 12514030310,
  12583607274, 12652572409, 12720924361, 12788661694, 12855782877, 12922286275, 12988170123, 13053435788, 13118084620, 13182117950,
  13245537092, 13308343700, 13370539577, 13432125966, 13493104093, 13553475141, 13613240300, 13672400743, 13730957624, 13788912081,
  13846265207, 13903018105, 13959171858, 14014727532, 14069686175, 14124048791, 14177816341, 14230989819, 14283570256, 14335558556,
  14386955580, 14437762278, 14487979556, 14537608329, 14586649632, 14635104287, 14682973069, 14730256764, 14776956195, 14823072111,
  14868605241, 14913556296, 14957925969, 15001714934, 15044923875, 15087553459, 15129604303, 15171077004, 15211972172, 15252290398,
  15292032315, 15331198474, 15369789313, 15407805314, 15445246938, 15482115173, 15518409985, 15554131810, 15589281061, 15623858133,
  15657863400, 15691297215, 15724159910, 15756451799, 15788173138, 15819324197, 15849905226, 15879916453, 15909358084, 15938230305,
  15966533242, 15994267036, 16021431806, 16048027649, 16074054639, 16099512789, 16124402127, 16148722658, 16172474363, 16195657200,
  16218271102, 16240315978, 16261791713, 16282698126, 16303035052, 16322802300, 16341999653, 16360626870, 16378683681, 16396170300,
  16413087339, 16429434351, 16445210946, 16460416621, 16475050842, 16489113136, 16502602910, 16515519540, 16527862925, 16539632374,
  16550827166, 16561446548, 16571489732, 16580955897, 16589844189, 16598153818, 16605883859, 16613033349, 16619601290, 16625586749,
  16630988651, 16635805882, 16640037395, 16643681993, 16646738773, 16649206563, 16651084036, 16652369817, 16653062488, 16653160582,
  16652662706, 16651567295, 16649872733, 16647577352, 16644679431, 16641177325, 16637069199, 16632353162, 16627027261, 16621089681,
  16614538449, 16607371222, 16599585907, 16591180269, 16582151871, 16572498438, 16562217361, 16551306250, 16539762297, 16527582833,
  16514765038, 16501305987, 16487202678, 16472451986, 16457050656, 16440995341, 16424282577, 16406908777, 16388870236, 16370163083,
  16350783446, 16330727153, 16309989871, 16288567097, 16266454145, 16243646135, 16220137983, 16195924381, 16170999787, 16145358403,
  16118994224, 16091900861, 16064071602, 16035499384, 16006176754, 15976095835, 15945248278, 15913625208, 15881217186, 15848014062,
  15814004924, 15779177974, 15743520376, 15707018066, 15669655471, 15631415157, 15592277306, 15552218077, 15511774484, 15470944821,
  15429727357, 15388120352, 15346183645, 15303944482, 15261308442, 15218273722, 15174834233, 15130992400, 15086746364, 15042094245,
  14997034142, 14951559748, 14905673514, 14859373479, 14812657662, 14765524061, 14717966130, 14669977240, 14621564433, 14572734836,
  14523467838, 14473756580, 14423617609, 14373044034, 14322038394, 14270622379, 14218760212, 14166444750, 14113678485, 14060468844,
  14006803622, 13952680390, 13898096678, 13843050009, 13787537863, 13731562795, 13675122255, 13618208490, 13560818844, 13502955905,
  13444616985, 13385810003, 13326521578, 13266732722, 13206451375, 13145674652, 13084493247, 13022732856, 12960473762, 12897712950,
  12834447365, 12770673908, 12706389438, 12641590771, 12576274676, 12510431976, 12444065254, 12377171139, 12309746210, 12241786997,
  12173289976, 12104245382, 12034655783, 11964517494, 11893826786, 11822579846, 11750766349, 11678388850, 11605443380, 11531925880,
  11457832237, 11383158271, 11307899734, 11232052306, 11155604668, 11078559288, 11000911623, 10922657049, 10843790861, 10764308272,
  10684292184, 10603810968, 10522683281, 10440918729, 10358497028, 10275412671, 10191675439, 10107264238, 10022173268, 9936491639,
  9850118151, 9763046617, 9675270754, 9586784117, 9497580143, 9407652147, 9317010418, 9225630786, 9133506121, 9040629098,
  8947010262, 8852623925, 8757462287, 8661536047, 8564818257, 8467358099, 8369108704, 8270041805, 8170148386, 8069419157,
  7967844609, 7865435840, 7762161926, 7658012572, 7552977223, 7447044985, 7340227154, 7232489700, 7123820751, 7014208101,
  6903673475, 6792187705, 6679685388, 6566207054, 6451726208, 6336205714, 6219671409, 6102063109, 5983416213, 5863656299,
  5742804541, 5620832118, 5497718177, 5373446776, 5247993607, 5121333156, 4993446489, 4864309930, 4733898936, 4602189736,
  4469149971, 4334775551, 4199011088, 4061824692, 3923182739, 3783049423, 3641386472, 3498154021, 3353308422, 3206804146,
  3058591743, 2908629640, 2756845833, 2603178366, 2447560031, 2289917102, 2130168653, 1968225983, 1803990206, 1637355370,
  1468189903, 1296352244, 1121679522, 943981128, 763033110, 578561658, 390231412, 197614744, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 468 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 338 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 87372474 88049780 1000000 tailC_130_1024 338 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 208034163506 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    208034163506 * 677306 ^ 60 ≤ 15 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 15 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 468, (runPrimalTours 468 130 1024 60 (gsInitList180 468)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 468) (b := 130) (epsP := 1024) (s_sub_b := 338) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 87372474) (bp := 88049780) (p := 677306) (q := 1000000)
    (D := 1000000000) (A := 208034163506) (B := 15) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 468 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 296) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 468 172 44000 11 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 296) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 468 172 44000 25 u130 = c172_out := by
  have ha0 : runPrimalTours 468 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 468 172 44000 25 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 468 172 44000 t u130) (show (25 : Nat) = 14 + 11 from rfl)).trans
      ((runPrimalTours_add 468 172 44000 14 11 u130).trans
        ((congrArg (runPrimalTours 468 172 44000 11) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 468 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 468 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 139952786 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 468 W14_D_FIN W14_EPS_172 (runCone 468 w14OuterCone c172_out) = 139952786 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 139952786 D24 (647749 * 647749) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 468 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 468 468 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 468 468 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 468, (gsSchedUQ24_180 468 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 468 w14OuterStages = (runPrimalTours 468 172 W14_EPS_172 25 (runPrimalTours 468 130 W14_EPS_PRE 60 (gsInitList180 468))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 468 w14OuterStages = (runPrimalTours 468 172 44000 25 (runPrimalTours 468 130 1024 60 (gsInitList180 468))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 25 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 468 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 468) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 468) (le_refl 468)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 468) (le_refl 468)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 139952786 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 468 W14_D_FIN W14_EPS_172
            (runCone 468 w14OuterCone (gsSchedUQ24_180 468 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 468 W14_D_FIN W14_EPS_172 (runCone 468 w14OuterCone c172_out) := hmono_n
      _ = 139952786 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((139952786 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((647749 * 647749 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
