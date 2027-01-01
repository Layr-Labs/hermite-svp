import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 427` Hermite Multiplier (`gamma = 454360 / 10000 = 45.436000`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `128053865` (`gamma_exact = 45.435901 <= 45.436000`).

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
def W14_GAMMA_NUM : Nat := 454360
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 21 W14_EPS_172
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
[0, 1076028288, 2147004800, 3212929536, 4273802496, 5329623680, 6380393088, 7426110720, 8466776576, 9502390656,
  10532952960, 11558463488, 12578922240, 13594329216, 14604684416, 15609987840, 16610239488, 17605439360, 18595587456, 19580683776,
  20560728320, 21535721088, 22505662080, 23470551296, 24430388736, 25385174400, 26334908288, 27279590400, 28219220736, 29153799296,
  30083326080, 31007801088, 31927224320, 32841595776, 33750915456, 34655183360, 35554399488, 36448563840, 37337676416, 38221737216,
  39100746240, 39974703488, 40843608960, 41707462656, 42566264576, 43420014720, 44268713088, 45112359680, 45950954496, 46784497536,
  47612988800, 48436428288, 49254816000, 50068151936, 50876436096, 51679668480, 52477849088, 53270977920, 54059054976, 54842080256,
  55620053760, 56392975488, 57160845440, 57923663616, 58681430016, 59434144640, 60181807488, 60924418560, 61661977856, 62394485376,
  63121941120, 63844345088, 64561697280, 65273997696, 65981246336, 66683443200, 67380588288, 68072681600, 68759723136, 69441712896,
  70118650880, 70790537088, 71457371520, 72119154176, 72775885056, 73427564160, 74074191488, 74715767040, 75352290816, 75983762816,
  76610183040, 77231551488, 77847868160, 78459133056, 79065346176, 79666507520, 80262617088, 80853674880, 81439680896, 82020635136,
  82596537600, 83167388288, 83733187200, 84293934336, 84849629696, 85400273280, 85945865088, 86486405120, 87021893376, 87552329856,
  88077714560, 88598047488, 89113328640, 89623558016, 90128735616, 90628861440, 91123935488, 91613957760, 92098928256, 92578846976,
  93053713920, 93523529088, 93988292480, 94448004096, 94902663936, 95352272000, 95796828288, 96236332800, 96670785536, 97100186496,
  97524535680, 97943833088, 98358078720, 98767272576, 99171414656, 99570504960, 99964543488, 100353530240, 100737465216, 101116348416,
  101490179840, 101858959488, 102222687360, 102581363456, 102934987776, 103283560320, 103627081088, 103965550080, 104298967296, 104627332736,
  104950646400, 105268908288, 105582118400, 105890276736, 106193383296, 106491438080, 106784441088, 107072392320, 107355291776, 107633139456,
  107905935360, 108173679488, 108436371840, 108694012416, 108946601216, 109194138240, 109436623488, 109674056960, 109906438656, 110133768576,
  110356046720, 110573273088, 110785447680, 110992570496, 111194641536, 111391660800, 111583628288, 111770544000, 111952407936, 112129220096,
  112300980480, 112467689088, 112629345920, 112785950976, 112937504256, 113084005760, 113225455488, 113361853440, 113493199616, 113619494016,
  113740736640, 113856927488, 113968066560, 114074153856, 114175189376, 114271173120, 114362105088, 114447985280, 114528813696, 114604590336,
  114675315200, 114740988288, 114801609600, 114857179136, 114907696896, 114953162880, 114993577088, 115028939520, 115059250176, 115084509056,
  115104716160, 115119871488, 115129975040, 115135026816, 115135026816, 115129975040, 115119871488, 115104716160, 115084509056, 115059250176,
  115028939520, 114993577088, 114953162880, 114907696896, 114857179136, 114801609600, 114740988288, 114675315200, 114604590336, 114528813696,
  114447985280, 114362105088, 114271173120, 114175189376, 114074153856, 113968066560, 113856927488, 113740736640, 113619494016, 113493199616,
  113361853440, 113225455488, 113084005760, 112937504256, 112785950976, 112629345920, 112467689088, 112300980480, 112129220096, 111952407936,
  111770544000, 111583628288, 111391660800, 111194641536, 110992570496, 110785447680, 110573273088, 110356046720, 110133768576, 109906438656,
  109674056960, 109436623488, 109194138240, 108946601216, 108694012416, 108436371840, 108173679488, 107905935360, 107633139456, 107355291776,
  107072392320, 106784441088, 106491438080, 106193383296, 105890276736, 105582118400, 105268908288, 104950646400, 104627332736, 104298967296,
  103965550080, 103627081088, 103283560320, 102934987776, 102581363456, 102222687360, 101858959488, 101490179840, 101116348416, 100737465216,
  100353530240, 99964543488, 99570504960, 99171414656, 98767272576, 98358078720, 97943833088, 97524535680, 97100186496, 96670785536,
  96236332800, 95796828288, 95352272000, 94902663936, 94448004096, 93988292480, 93523529088, 93053713920, 92578846976, 92098928256,
  91613957760, 91123935488, 90628861440, 90128735616, 89623558016, 89113328640, 88598047488, 88077714560, 87552329856, 87021893376,
  86486405120, 85945865088, 85400273280, 84849629696, 84293934336, 83733187200, 83167388288, 82596537600, 82020635136, 81439680896,
  80853674880, 80262617088, 79666507520, 79065346176, 78459133056, 77847868160, 77231551488, 76610183040, 75983762816, 75352290816,
  74715767040, 74074191488, 73427564160, 72775885056, 72119154176, 71457371520, 70790537088, 70118650880, 69441712896, 68759723136,
  68072681600, 67380588288, 66683443200, 65981246336, 65273997696, 64561697280, 63844345088, 63121941120, 62394485376, 61661977856,
  60924418560, 60181807488, 59434144640, 58681430016, 57923663616, 57160845440, 56392975488, 55620053760, 54842080256, 54059054976,
  53270977920, 52477849088, 51679668480, 50876436096, 50068151936, 49254816000, 48436428288, 47612988800, 46784497536, 45950954496,
  45112359680, 44268713088, 43420014720, 42566264576, 41707462656, 40843608960, 39974703488, 39100746240, 38221737216, 37337676416,
  36448563840, 35554399488, 34655183360, 33750915456, 32841595776, 31927224320, 31007801088, 30083326080, 29153799296, 28219220736,
  27279590400, 26334908288, 25385174400, 24430388736, 23470551296, 22505662080, 21535721088, 20560728320, 19580683776, 18595587456,
  17605439360, 16610239488, 15609987840, 14604684416, 13594329216, 12578922240, 11558463488, 10532952960, 9502390656, 8466776576,
  7426110720, 6380393088, 5329623680, 4273802496, 3212929536, 2147004800, 1076028288, 0]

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
[0, 154592822, 308467140, 461622981, 614060370, 765779329, 916779878, 1067062035, 1216625815, 1365471230,
  1513598289, 1661006998, 1807697360, 1953669374, 2098923034, 2243458332, 2387275255, 2530373785, 2672753899, 2814415569,
  2955358762, 3095583440, 3235089557, 3373877063, 3511945900, 3649296003, 3785927300, 3921839711, 4057033147, 4191507512,
  4325262699, 4458298592, 4590615065, 4722211981, 4853089191, 4983246534, 5112683835, 5241400905, 5369397540, 5496673520,
  5623228606, 5749062579, 5874175236, 5998566393, 6122235881, 6245183548, 6367409257, 6488912892, 6609694348, 6729753534,
  6849090374, 6967704806, 7085596781, 7202766264, 7319213233, 7434937678, 7549939601, 7664219015, 7777775946, 7890610429,
  8002722512, 8114112251, 8224779712, 8334724972, 8443948115, 8552449235, 8660228434, 8767285822, 8873621516, 8979235641,
  9084128329, 9188299719, 9291749955, 9394479187, 9496487571, 9597775269, 9698342446, 9798189272, 9897315921, 9995722571,
  10093409404, 10190376609, 10286624389, 10382152947, 10476962487, 10571053215, 10664425337, 10757079059, 10849014588, 10940232128,
  11030731889, 11120514079, 11209578904, 11297926567, 11385557269, 11472471208, 11558668579, 11644149573, 11728914377, 11812963174,
  11896296142, 11978913455, 12060815281, 12142001782, 12222473115, 12302229429, 12381270870, 12459597577, 12537209681, 12614107305,
  12690290562, 12765759556, 12840514383, 12914555128, 12987881865, 13060494656, 13132393553, 13203578597, 13274049815, 13343807221,
  13412850815, 13481180586, 13548796509, 13615698540, 13681886622, 13747360681, 13812120624, 13876166344, 13939497712, 14002114584,
  14064016793, 14125204153, 14185676458, 14245433478, 14304474961, 14362800632, 14420410191, 14477303312, 14533479643, 14588938805,
  14643680389, 14697703957, 14751009042, 14803595143, 14855461727, 14906608224, 14957034028, 15006738494, 15055720937, 15103980631,
  15151516805, 15198328641, 15244415274, 15289775787, 15334409210, 15378314513, 15421490608, 15463936341, 15505650489, 15546631756,
  15586878768, 15626390066, 15665164098, 15703199213, 15740493651, 15777045529, 15812852831, 15847913387, 15882224854, 15915784676,
  15948594976, 15980657922, 16011975562, 16042549783, 16072382517, 16101475660, 16129831791, 16157452129, 16184338499, 16210492691,
  16235916458, 16260611513, 16284579535, 16307822163, 16330341000, 16352137566, 16373213388, 16393569957, 16413208726, 16432131109,
  16450338483, 16467832138, 16484613376, 16500683459, 16516043612, 16530695020, 16544638780, 16557876000, 16570407749, 16582235057,
  16593358914, 16603780271, 16613500038, 16622519086, 16630838192, 16638458145, 16645379693, 16651603544, 16657130364, 16661960777,
  16666096040, 16669537926, 16672286799, 16674343095, 16675707091, 16676379019, 16676359184, 16675647727, 16674244743, 16672151012,
  16669366530, 16665891245, 16661725057, 16656867818, 16651319330, 16645079345, 16638147697, 16630524035, 16622207955, 16613199002,
  16603496803, 16593100792, 16582010348, 16570224935, 16557743816, 16544566637, 16530692686, 16516121040, 16500850714, 16484880658,
  16468209758, 16450836993, 16432761114, 16413980800, 16394494661, 16374301234, 16353399153, 16331786802, 16309462485, 16286424426,
  16262671031, 16238200492, 16213010513, 16187099128, 16160464182, 16133103251, 16105014128, 16076194162, 16046640993, 16016351708,
  15985323578, 15953553676, 15921038935, 15887776191, 15853762116, 15818993213, 15783465866, 15747176304, 15710120599, 15672294668,
  15633694213, 15594314936, 15554152148, 15513200951, 15471456227, 15428912621, 15385564526, 15341406073, 15296431102, 15250633151,
  15204005429, 15156540878, 15108231942, 15059070646, 15009048563, 14958156764, 14906385768, 14853725487, 14800165153, 14745693268,
  14690297414, 14633964184, 14576679028, 14518426050, 14459187763, 14398944726, 14337675095, 14275353959, 14211951621, 14148073635,
  14083727923, 14018901106, 13953574200, 13887755146, 13821441063, 13754722647, 13687425597, 13619630200, 13551333443, 13482532274,
  13413223597, 13343404275, 13273071125, 13202220922, 13130844490, 13058944417, 12986517334, 12913559825, 12840068422, 12766039606,
  12691463614, 12616343019, 12540674140, 12464453251, 12387676543, 12310333695, 12232427266, 12153953292, 12074907718, 11995286435,
  11915085267, 11834299972, 11752926233, 11670952737, 11588381956, 11505209352, 11421430306, 11337040118, 11252034007, 11166494879,
  11080491112, 10993841368, 10906555259, 10818612506, 10730007608, 10640750353, 10550819653, 10460209715, 10369009655, 10277118281,
  10184529412, 10091236772, 9997233923, 9902514310, 9807071256, 9710915058, 9614021553, 9516383620, 9417993943, 9318863077,
  9218965341, 9118292946, 9016856600, 8914629365, 8811660434, 8707902948, 8603328651, 8497928538, 8391693331, 8284613534,
  8176700257, 8067922589, 7958270248, 7847732694, 7736299046, 7623980616, 7510743390, 7396575511, 7281464791, 7165432972,
  7048450904, 6930453204, 6811480420, 6691506080, 6570493069, 6448467246, 6325368451, 6201232108, 6075983822, 5949644793,
  5822186231, 5693587312, 5563832126, 5432896400, 5300754657, 5167387999, 5032772792, 4896884537, 4759699509, 4621185397,
  4481338165, 4340102482, 4197446519, 4053336718, 3907737345, 3760610205, 3611915518, 3461609729, 3309647413, 3155979231,
  3000563737, 2843329067, 2684213423, 2523149776, 2360064604, 2194877218, 2027499193, 1857831967, 1685769980, 1511182137,
  1333927473, 1153843886, 970741790, 784398664, 594542848, 400842564, 202877345, 0]

private def eVec130 : List Nat :=
[0, 11663453, 23269403, 34817447, 46307187, 57738228, 69110182, 80422667, 91675302, 102867715,
  113999537, 125070405, 136079958, 147027844, 157913712, 168737218, 179498023, 190195792, 200830194, 211400905,
  221907602, 232349971, 242727700, 253040481, 263288014, 273470000, 283586146, 293636164, 303619769, 313536684,
  323386631, 333169342, 342884549, 352531992, 362111412, 371622557, 381065179, 390439032, 399743878, 408979479,
  418145605, 427242032, 436268544, 445224931, 454110992, 462926533, 471671367, 480345314, 488948200, 497479859,
  505940132, 514328866, 522645915, 530891139, 539064405, 547165585, 555194559, 563151211, 571035434, 578847125,
  586586186, 594252527, 601846062, 609366712, 616814402, 624189063, 631490632, 638719051, 645874267, 652956232,
  659964904, 666900244, 673762221, 680550806, 687265976, 693907712, 700476001, 706970833, 713392204, 719740113,
  726014565, 732215567, 738343131, 744397276, 750378021, 756285391, 762119414, 767880125, 773567558, 779181754,
  784722757, 790190615, 795585379, 800907104, 806155847, 811331671, 816434641, 821464824, 826422293, 831307122,
  836119390, 840859177, 845526567, 850121648, 854644509, 859095244, 863473948, 867780720, 872015662, 876178876,
  880270470, 884290554, 888239238, 892116638, 895922869, 899658052, 903322308, 906915761, 910438537, 913890764,
  917272574, 920584098, 923825473, 926996835, 930098323, 933130078, 936092243, 938984964, 941808387, 944562661,
  947247936, 949864365, 952412102, 954891302, 957302123, 959644725, 961919267, 964125911, 966264823, 968336166,
  970340107, 972276816, 974146460, 975949212, 977685244, 979354728, 980957840, 982494756, 983965653, 985370710,
  986710107, 987984023, 989192642, 990336145, 991414718, 992428545, 993377812, 994262706, 995083415, 995840128,
  996533035, 997162326, 997728193, 998230828, 998670424, 999047175, 999361276, 999612922, 999802308, 999929632,
  999995372, 1000000000, 999943987, 999827799, 999651900, 999416748, 999122800, 998770507, 998360319, 997892680,
  997368033, 996786816, 996149465, 995456411, 994708083, 993904905, 993047300, 992135687, 991170480, 990152093,
  989080934, 987957409, 986781921, 985554870, 984276652, 982947661, 981568288, 980138919, 978659941, 977131733,
  975554676, 973929144, 972255510, 970534146, 968765417, 966949688, 965087321, 963178674, 961224103, 959223962,
  957178602, 955088369, 952953610, 950774666, 948551878, 946285583, 943976115, 941623807, 939228988, 936791985,
  934313123, 931792724, 929231106, 926628588, 923985484, 921302106, 918578764, 915815765, 913013414, 910172014,
  907291866, 904373267, 901416514, 898421899, 895389714, 892320248, 889213788, 886070619, 882891022, 879675277,
  876423664, 873136458, 869813933, 866456359, 863064008, 859637147, 856176040, 852680952, 849152143, 845589874,
  841994401, 838365980, 834704865, 831011306, 827285554, 823527856, 819738458, 815917604, 812065535, 808182492,
  804268713, 800324435, 796349891, 792345316, 788310939, 784246991, 780153698, 776031287, 771879981, 767700003,
  763491572, 759254909, 754990230, 750697751, 746377685, 742030245, 737655641, 733254083, 728825777, 724370930,
  719889745, 715382425, 710849172, 706290184, 701705660, 697095796, 692460786, 687800826, 683116105, 678406816,
  673673146, 668915283, 664133414, 659327723, 654498393, 649645607, 644769544, 639870384, 634948305, 630026226,
  625104147, 620182068, 615259989, 610337910, 605415831, 600493752, 595571673, 590649594, 585727515, 580805436,
  575883357, 570961278, 566039199, 561117120, 556195040, 551272960, 546350880, 541428800, 536506720, 531584640,
  526662560, 521740480, 516818400, 511896320, 506974240, 502052160, 497130080, 492208000, 487285920, 482363840,
  477441760, 472519680, 467597600, 462675520, 457753440, 452831360, 447909280, 442987200, 438065120, 433143040,
  428220960, 423298880, 418376800, 413454720, 408532640, 403610560, 398688480, 393766400, 388844320, 383922240,
  379000160, 374078080, 369156000, 364233920, 359311840, 354389760, 349467680, 344545600, 339623520, 334701440,
  329779360, 324857280, 319935200, 315013120, 310091040, 305168960, 300246880, 295324800, 290402720, 285480640,
  280558560, 275636480, 270714400, 265792320, 260870240, 255948160, 251026080, 246104000, 241181920, 236259840,
  231337760, 226415680, 221493600, 216571520, 211649440, 206727360, 201805280, 196883200, 191961120, 187039040,
  182116960, 177194880, 172272800, 167350720, 162428640, 157506560, 152584480, 147662400, 142740320, 137818240,
  132896160, 127974080, 123052000, 118129920, 113207840, 108285760, 103363680, 98441600, 93519520, 88597440,
  83675360, 78753280, 73831200, 68909120, 63987040, 59064960, 54142880, 49220800, 44298720, 39376640,
  34454560, 29532480, 24610400, 19688320, 14766240, 9844160, 4922080, 0]

private def u130 : List Nat :=
[0, 154592823, 308467141, 461622982, 614060371, 765779330, 916779879, 1067062036, 1216625816, 1365471231,
  1513598290, 1661006999, 1807697361, 1953669375, 2098923035, 2243458333, 2387275256, 2530373786, 2672753900, 2814415570,
  2955358763, 3095583441, 3235089558, 3373877064, 3511945901, 3649296004, 3785927301, 3921839712, 4057033148, 4191507513,
  4325262700, 4458298593, 4590615066, 4722211982, 4853089192, 4983246535, 5112683836, 5241400906, 5369397541, 5496673521,
  5623228607, 5749062580, 5874175237, 5998566394, 6122235882, 6245183549, 6367409258, 6488912893, 6609694349, 6729753535,
  6849090375, 6967704807, 7085596782, 7202766265, 7319213234, 7434937679, 7549939602, 7664219016, 7777775947, 7890610430,
  8002722513, 8114112252, 8224779713, 8334724973, 8443948116, 8552449236, 8660228435, 8767285823, 8873621517, 8979235642,
  9084128330, 9188299720, 9291749956, 9394479188, 9496487572, 9597775270, 9698342447, 9798189273, 9897315922, 9995722572,
  10093409405, 10190376610, 10286624390, 10382152948, 10476962488, 10571053216, 10664425338, 10757079060, 10849014589, 10940232129,
  11030731890, 11120514080, 11209578905, 11297926568, 11385557270, 11472471209, 11558668580, 11644149574, 11728914378, 11812963175,
  11896296143, 11978913456, 12060815282, 12142001783, 12222473116, 12302229430, 12381270871, 12459597578, 12537209682, 12614107306,
  12690290563, 12765759557, 12840514384, 12914555129, 12987881866, 13060494657, 13132393554, 13203578598, 13274049816, 13343807222,
  13412850816, 13481180587, 13548796510, 13615698541, 13681886623, 13747360682, 13812120625, 13876166345, 13939497713, 14002114585,
  14064016794, 14125204154, 14185676459, 14245433479, 14304474962, 14362800633, 14420410192, 14477303313, 14533479644, 14588938806,
  14643680390, 14697703958, 14751009043, 14803595144, 14855461728, 14906608225, 14957034029, 15006738495, 15055720938, 15103980632,
  15151516806, 15198328642, 15244415275, 15289775788, 15334409211, 15378314514, 15421490609, 15463936342, 15505650490, 15546631757,
  15586878769, 15626390067, 15665164099, 15703199214, 15740493652, 15777045530, 15812852832, 15847913388, 15882224855, 15915784677,
  15948594977, 15980657923, 16011975563, 16042549784, 16072382518, 16101475661, 16129831792, 16157452130, 16184338500, 16210492692,
  16235916459, 16260611514, 16284579536, 16307822164, 16330341001, 16352137567, 16373213389, 16393569958, 16413208727, 16432131110,
  16450338484, 16467832139, 16484613377, 16500683460, 16516043613, 16530695021, 16544638781, 16557876001, 16570407750, 16582235058,
  16593358915, 16603780272, 16613500039, 16622519087, 16630838193, 16638458146, 16645379694, 16651603545, 16657130365, 16661960778,
  16666096041, 16669537927, 16672286800, 16674343096, 16675707092, 16676379020, 16676359185, 16675647728, 16674244744, 16672151013,
  16669366531, 16665891246, 16661725058, 16656867819, 16651319331, 16645079346, 16638147698, 16630524036, 16622207956, 16613199003,
  16603496804, 16593100793, 16582010349, 16570224936, 16557743817, 16544566638, 16530692687, 16516121041, 16500850715, 16484880659,
  16468209759, 16450836994, 16432761115, 16413980801, 16394494662, 16374301235, 16353399154, 16331786803, 16309462486, 16286424427,
  16262671032, 16238200493, 16213010514, 16187099129, 16160464183, 16133103252, 16105014129, 16076194163, 16046640994, 16016351709,
  15985323579, 15953553677, 15921038936, 15887776192, 15853762117, 15818993214, 15783465867, 15747176305, 15710120600, 15672294669,
  15633694214, 15594314937, 15554152149, 15513200952, 15471456228, 15428912622, 15385564527, 15341406074, 15296431103, 15250633152,
  15204005430, 15156540879, 15108231943, 15059070647, 15009048564, 14958156765, 14906385769, 14853725488, 14800165154, 14745693269,
  14690297415, 14633964185, 14576679029, 14518426051, 14459187764, 14398944727, 14337675096, 14275353960, 14211951622, 14148073636,
  14083727924, 14018901107, 13953574201, 13887755147, 13821441064, 13754722648, 13687425598, 13619630201, 13551333444, 13482532275,
  13413223598, 13343404276, 13273071126, 13202220923, 13130844491, 13058944418, 12986517335, 12913559826, 12840068423, 12766039607,
  12691463615, 12616343020, 12540674141, 12464453252, 12387676544, 12310333696, 12232427267, 12153953293, 12074907719, 11995286436,
  11915085268, 11834299973, 11752926234, 11670952738, 11588381957, 11505209353, 11421430307, 11337040119, 11252034008, 11166494880,
  11080491113, 10993841369, 10906555260, 10818612507, 10730007609, 10640750354, 10550819654, 10460209716, 10369009656, 10277118282,
  10184529413, 10091236773, 9997233924, 9902514311, 9807071257, 9710915059, 9614021554, 9516383621, 9417993944, 9318863078,
  9218965342, 9118292947, 9016856601, 8914629366, 8811660435, 8707902949, 8603328652, 8497928539, 8391693332, 8284613535,
  8176700258, 8067922590, 7958270249, 7847732695, 7736299047, 7623980617, 7510743391, 7396575512, 7281464792, 7165432973,
  7048450905, 6930453205, 6811480421, 6691506081, 6570493070, 6448467247, 6325368452, 6201232109, 6075983823, 5949644794,
  5822186232, 5693587313, 5563832127, 5432896401, 5300754658, 5167388000, 5032772793, 4896884538, 4759699510, 4621185398,
  4481338166, 4340102483, 4197446520, 4053336719, 3907737346, 3760610206, 3611915519, 3461609730, 3309647414, 3155979232,
  3000563738, 2843329068, 2684213424, 2523149777, 2360064605, 2194877219, 2027499194, 1857831968, 1685769981, 1511182138,
  1333927474, 1153843887, 970741791, 784398665, 594542849, 400842565, 202877346, 0]

private def c172_m0 : List Nat :=
[0, 128054233, 255520575, 382399120, 508689956, 634393168, 759508839, 884037049, 1007977872, 1131331377,
  1254097629, 1376276688, 1497868608, 1618873438, 1739291221, 1859121996, 1978365794, 2097022641, 2215092557, 2332575555,
  2449471642, 2565780818, 2681503078, 2796638409, 2911186792, 3025148200, 3138522596, 3251309937, 3363510171, 3475123237,
  3586149065, 3696587577, 3806438684, 3915702288, 4024378282, 4132466547, 4239966955, 4346879368, 4453203636, 4558939597,
  4664087078, 4768645894, 4872615847, 4975996726, 5078788308, 5180990355, 5282602615, 5383624823, 5484056698, 5583897944,
  5683148249, 5781807285, 5879874706, 5977350150, 6074233237, 6170523567, 6266220721, 6361324261, 6455833729, 6549748644,
  6643068504, 6735792783, 6827920931, 6919452372, 7010386506, 7100722703, 7190460306, 7279598628, 7368136951, 7456074524,
  7543410561, 7630144240, 7716274700, 7801801040, 7886722315, 7971037533, 8054745655, 8137845587, 8220336179, 8302216220,
  8383484429, 8464139453, 8544179855, 8623604105, 8702410568, 8780597478, 8858166203, 8935118092, 9011454476, 9087176670,
  9162286327, 9236785251, 9310674684, 9383955853, 9456629940, 9528698136, 9600161613, 9671021527, 9741279014, 9810935168,
  9879991091, 9948447867, 10016306561, 10083568222, 10150233854, 10216304417, 10281780906, 10346664352, 10410955659, 10474655688,
  10537765389, 10600285668, 10662217439, 10723561738, 10784319387, 10844491161, 10904077845, 10963080264, 11021499165, 11079335278,
  11136589315, 11193261967, 11249353909, 11304865826, 11359798383, 11414152198, 11467927868, 11521126004, 11573747195, 11625792075,
  11677261195, 11728154993, 11778473951, 11828218531, 11877389719, 11925987483, 11974012257, 12021464456, 12068344474, 12114652685,
  12160389442, 12205555078, 12250149905, 12294174180, 12337628174, 12380512136, 12422826294, 12464570855, 12505746003, 12546351866,
  12586388585, 12625856278, 12664755042, 12703084951, 12740846018, 12778038272, 12814661717, 12850716334, 12886202082, 12921118893,
  12955466677, 12989245318, 13022454635, 13055094463, 13087164612, 13118664865, 13149594979, 13179954686, 13209744200, 13238964132,
  13267614035, 13295693520, 13323202084, 13350139192, 13376504372, 13402297030, 13427516543, 13452162808, 13476235137, 13499732807,
  13522655065, 13545001124, 13566770163, 13587961328, 13608573828, 13628606738, 13648059096, 13666929903, 13685218227, 13702922993,
  13720043086, 13736577460, 13752524918, 13767884556, 13782655203, 13796835531, 13810424166, 13823419690, 13835820635, 13847625609,
  13858833047, 13869441332, 13879448798, 13888853723, 13897654461, 13905849178, 13913435982, 13920412921, 13926778180, 13932529785,
  13937665394, 13942182914, 13946080110, 13949354544, 13952003943, 13954025696, 13955417414, 13956176289, 13956299652, 13955784683,
  13954628456, 13952827970, 13950380100, 13947281591, 13943529096, 13939119151, 13934048168, 13928312444, 13921908107, 13914831285,
  13907077806, 13898643336, 13889523373, 13879713231, 13869208030, 13858002686, 13846091891, 13833470102, 13820131523, 13806070148,
  13791279588, 13775753131, 13759483713, 13742463883, 13724685762, 13706141002, 13686820728, 13666715501, 13645815172, 13624108827,
  13601584670, 13578229864, 13554030345, 13528970539, 13503033014, 13476197951, 13448441509, 13420300703, 13391773827, 13362859150,
  13333554932, 13303921012, 13273984636, 13243651383, 13212919450, 13181782748, 13150243702, 13118300453, 13085951121, 13053193805,
  13020022198, 12986438751, 12952441503, 12918028473, 12883197659, 12847942515, 12812256412, 12776146392, 12739619582, 12702655371,
  12665246900, 12627410716, 12589139928, 12550437075, 12511323846, 12471764466, 12431751791, 12391288313, 12350381459, 12309019024,
  12267198578, 12224917653, 12182173771, 12138964412, 12095292131, 12051154378, 12006543400, 11961456541, 11915896389, 11869860256,
  11823356061, 11776370423, 11728884354, 11680905794, 11632431858, 11583553240, 11534095636, 11484139329, 11433681304, 11382718506,
  11331247836, 11279266153, 11226770272, 11173756964, 11120217051, 11066153116, 11011561788, 10956439646, 10900783220, 10844588986,
  10787847179, 10730560367, 10672724865, 10614336944, 10555392791, 10495882081, 10435807369, 10375164686, 10313949973, 10252159117,
  10189787938, 10126832188, 10063287547, 9999142696, 9934400103, 9869055225, 9803103438, 9736540037, 9669360235, 9601646933,
  9533468504, 9464643604, 9395181839, 9325062924, 9254281354, 9182846909, 9110738495, 9037950311, 8964571469, 8890500768,
  8815732021, 8740258945, 8664075095, 8587173908, 8509548699, 8431209757, 8352132912, 8272311034, 8191736798, 8110420749,
  8028337199, 7945478348, 7861854895, 7777439892, 7692282521, 7606335913, 7519571801, 7431981169, 7343554727, 7254282966,
  7164176984, 7073205857, 6981359290, 6888626728, 6794997277, 6700482233, 6605047566, 6508681404, 6411371541, 6313139702,
  6213956719, 6113757189, 6012581642, 5910403583, 5807185876, 5702954358, 5597648845, 5491304736, 5383847609, 5275298638,
  5165629002, 5054817848, 4942849234, 4829698852, 4715341188, 4599757308, 4482923536, 4364815329, 4245408916, 4124671938,
  4002600304, 3879138628, 3754255019, 3627915853, 3500085324, 3370725160, 3239795495, 3107252683, 2973051194, 2837141578,
  2699482262, 2560001242, 2418636562, 2275321014, 2129980872, 1982535210, 1832895327, 1680962337, 1526630288, 1369767608,
  1210232735, 1047862800, 882467193, 713821962, 541653297, 365625838, 185311957, 0]

private def c172_out : List Nat :=
[0, 128053866, 255519844, 382398027, 508688504, 634391359, 759506676, 884034534, 1007975007, 1131328165,
  1254094073, 1376272790, 1497864370, 1618868863, 1739286312, 1859116755, 1978360223, 2097016743, 2215086334, 2332569010,
  2449464778, 2565773637, 2681495582, 2796630601, 2911178675, 3025139776, 3138513868, 3251300907, 3363500841, 3475113610,
  3586139144, 3696577364, 3806428181, 3915691498, 4024367208, 4132455192, 4239955321, 4346867457, 4453191451, 4558927141,
  4664074354, 4768632904, 4872602593, 4975983211, 5078774534, 5180976325, 5282588332, 5383610289, 5484041916, 5583882916,
  5683132978, 5781791773, 5879858957, 5977334166, 6074217020, 6170507120, 6266204047, 6361307363, 6455816609, 6549731304,
  6643050947, 6735775011, 6827902947, 6919434179, 7010368106, 7100704099, 7190441501, 7279579624, 7368117751, 7456055130,
  7543390976, 7630124467, 7716254741, 7801780897, 7886701990, 7971017030, 8054724976, 8137824735, 8220315157, 8302195029,
  8383463072, 8464117933, 8544158174, 8623582266, 8702388573, 8780575330, 8858143904, 8935095645, 9011431884, 9087153935,
  9162263452, 9236762238, 9310651536, 9383932572, 9456606528, 9528674596, 9600137947, 9670997737, 9741255103, 9810911138,
  9879966944, 9948423605, 10016282187, 10083543739, 10150209264, 10216279722, 10281756108, 10346639453, 10410930662, 10474630595,
  10537740202, 10600260389, 10662192070, 10723536282, 10784293846, 10844465537, 10904052140, 10963054480, 11021473304, 11079309343,
  11136563307, 11193235889, 11249327763, 11304839613, 11359772106, 11414125858, 11467901468, 11521099545, 11573720680, 11625765505,
  11677234573, 11728128321, 11778447230, 11828191763, 11877362906, 11925960627, 11973985360, 12021437520, 12068317501, 12114625676,
  12160362399, 12205528003, 12250122800, 12294147047, 12337601015, 12380484953, 12422799089, 12464543629, 12505718758, 12546324604,
  12586361307, 12625828986, 12664727738, 12703057637, 12740818696, 12778010943, 12814634383, 12850688997, 12886174743, 12921091554,
  12955439339, 12989217982, 13022427304, 13055067138, 13087137295, 13118637557, 13149567682, 13179927401, 13209716929, 13238936877,
  13267586797, 13295666301, 13323174885, 13350112015, 13376477218, 13402269901, 13427489440, 13452135733, 13476208091, 13499705792,
  13522628082, 13544974175, 13566743249, 13587934450, 13608546988, 13628579937, 13648032336, 13666903185, 13685191553, 13702896364,
  13720016503, 13736550925, 13752498432, 13767858121, 13782628820, 13796809201, 13810397891, 13823393471, 13835794474, 13847599507,
  13858807004, 13869415351, 13879422879, 13888827867, 13897628670, 13905823453, 13913410324, 13920387331, 13926752660, 13932504336,
  13937640018, 13942157612, 13946054883, 13949329393, 13951978869, 13954000700, 13955392498, 13956151454, 13956274899, 13955760013,
  13954603870, 13952803470, 13950355687, 13947257265, 13943504859, 13939095004, 13934024113, 13928288481, 13921884237, 13914807509,
  13907054125, 13898619752, 13889499887, 13879689844, 13869184743, 13857979500, 13846068807, 13833447121, 13820108646, 13806047376,
  13791256922, 13775730572, 13759461262, 13742441541, 13724663531, 13706118882, 13686798721, 13666693607, 13645793392, 13624087162,
  13601563121, 13578208432, 13554009031, 13528949344, 13503011938, 13476176996, 13448420676, 13420279992, 13391753238, 13362838683,
  13333534587, 13303900789, 13273964535, 13243631404, 13212899592, 13181763012, 13150224088, 13118280961, 13085931750, 13053174556,
  13020003071, 12986419746, 12952422620, 12918009712, 12883179020, 12847923998, 12812238017, 12776128119, 12739601431, 12702637342,
  12665228993, 12627392931, 12589122265, 12550419534, 12511306427, 12471747169, 12431734616, 12391271260, 12350364528, 12309002215,
  12267181891, 12224901088, 12182157328, 12138948091, 12095275932, 12051138301, 12006527445, 11961440708, 11915880678, 11869844666,
  11823340593, 11776355076, 11728869129, 11680890690, 11632416876, 11583538380, 11534080898, 11484124713, 11433666810, 11382704134,
  11331233586, 11279252025, 11226756266, 11173743080, 11120203288, 11066139475, 11011548269, 10956426249, 10900769945, 10844575833,
  10787834147, 10730547457, 10672712077, 10614324278, 10555380247, 10495869659, 10435795069, 10375152508, 10313937916, 10252147181,
  10189776124, 10126820496, 10063275977, 9999131248, 9934388777, 9869044021, 9803092356, 9736529077, 9669349397, 9601636217,
  9533457910, 9464633132, 9395171489, 9325052696, 9254271247, 9182836924, 9110728631, 9037940569, 8964561848, 8890491269,
  8815722644, 8740249690, 8664065962, 8587164897, 8509539810, 8431200990, 8352124267, 8272302510, 8191728395, 8110412468,
  8028329040, 7945470311, 7861846980, 7777432098, 7692274849, 7606328363, 7519564373, 7431973862, 7343547541, 7254275902,
  7164170042, 7073199037, 6981352592, 6888620152, 6794990823, 6700475900, 6605041355, 6508675315, 6411365574, 6313133857,
  6213950995, 6113751587, 6012576161, 5910398224, 5807180639, 5702949243, 5597643852, 5491299865, 5383842860, 5275294011,
  5165624497, 5054813465, 4942844972, 4829694711, 4715337169, 4599753410, 4482919759, 4364811674, 4245405383, 4124668526,
  4002597014, 3879135460, 3754251973, 3627912929, 3500082522, 3370722480, 3239792937, 3107250246, 2973048879, 2837139385,
  2699480191, 2559999293, 2418634735, 2275319309, 2129979289, 1982533749, 1832893988, 1680961119, 1526629192, 1369766634,
  1210231883, 1047862069, 882466584, 713821475, 541652932, 365625595, 185311836, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 427 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 297 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 80593653 81218410 1000000 tailC_130_1024 297 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 177394707726 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    177394707726 * 624757 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 427, (runPrimalTours 427 130 1024 60 (gsInitList180 427)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 427) (b := 130) (epsP := 1024) (s_sub_b := 297) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 80593653) (bp := 81218410) (p := 624757) (q := 1000000)
    (D := 1000000000) (A := 177394707726) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 427 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 255) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 427 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 255) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 427 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 427 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 427 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 427 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 427 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 427 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 427 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 427 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 128053865 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 427 W14_D_FIN W14_EPS_172 (runCone 427 w14OuterCone c172_out) = 128053865 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 128053865 D24 (454360 * 454360) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 427 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 427 427 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 427 427 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 427, (gsSchedUQ24_180 427 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 427 w14OuterStages = (runPrimalTours 427 172 W14_EPS_172 21 (runPrimalTours 427 130 W14_EPS_PRE 60 (gsInitList180 427))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 427 w14OuterStages = (runPrimalTours 427 172 44000 21 (runPrimalTours 427 130 1024 60 (gsInitList180 427))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 427 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 427) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 427) (le_refl 427)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 427) (le_refl 427)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 128053865 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 427 W14_D_FIN W14_EPS_172
            (runCone 427 w14OuterCone (gsSchedUQ24_180 427 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 427 W14_D_FIN W14_EPS_172 (runCone 427 w14OuterCone c172_out) := hmono_n
      _ = 128053865 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((128053865 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((454360 * 454360 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
