import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 400` Hermite Multiplier (`gamma = 360916 / 10000 = 36.091600`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x17` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `120328186` (`gamma_exact = 36.091573 <= 36.091600`).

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
def W14_GAMMA_NUM : Nat := 360916
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 60 W14_EPS_PRE
  , .primal 172 17 W14_EPS_172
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
[0, 1007829312, 2010606848, 3008332608, 4001006592, 4988628800, 5971199232, 6948717888, 7921184768, 8888599872,
  9850963200, 10808274752, 11760534528, 12707742528, 13649898752, 14587003200, 15519055872, 16446056768, 17368005888, 18284903232,
  19196748800, 20103542592, 21005284608, 21901974848, 22793613312, 23680200000, 24561734912, 25438218048, 26309649408, 27176028992,
  28037356800, 28893632832, 29744857088, 30591029568, 31432150272, 32268219200, 33099236352, 33925201728, 34746115328, 35561977152,
  36372787200, 37178545472, 37979251968, 38774906688, 39565509632, 40351060800, 41131560192, 41907007808, 42677403648, 43442747712,
  44203040000, 44958280512, 45708469248, 46453606208, 47193691392, 47928724800, 48658706432, 49383636288, 50103514368, 50818340672,
  51528115200, 52232837952, 52932508928, 53627128128, 54316695552, 55001211200, 55680675072, 56355087168, 57024447488, 57688756032,
  58348012800, 59002217792, 59651371008, 60295472448, 60934522112, 61568520000, 62197466112, 62821360448, 63440203008, 64053993792,
  64662732800, 65266420032, 65865055488, 66458639168, 67047171072, 67630651200, 68209079552, 68782456128, 69350780928, 69914053952,
  70472275200, 71025444672, 71573562368, 72116628288, 72654642432, 73187604800, 73715515392, 74238374208, 74756181248, 75268936512,
  75776640000, 76279291712, 76776891648, 77269439808, 77756936192, 78239380800, 78716773632, 79189114688, 79656403968, 80118641472,
  80575827200, 81027961152, 81475043328, 81917073728, 82354052352, 82785979200, 83212854272, 83634677568, 84051449088, 84463168832,
  84869836800, 85271452992, 85668017408, 86059530048, 86445990912, 86827400000, 87203757312, 87575062848, 87941316608, 88302518592,
  88658668800, 89009767232, 89355813888, 89696808768, 90032751872, 90363643200, 90689482752, 91010270528, 91326006528, 91636690752,
  91942323200, 92242903872, 92538432768, 92828909888, 93114335232, 93394708800, 93670030592, 93940300608, 94205518848, 94465685312,
  94720800000, 94970862912, 95215874048, 95455833408, 95690740992, 95920596800, 96145400832, 96365153088, 96579853568, 96789502272,
  96994099200, 97193644352, 97388137728, 97577579328, 97761969152, 97941307200, 98115593472, 98284827968, 98449010688, 98608141632,
  98762220800, 98911248192, 99055223808, 99194147648, 99328019712, 99456840000, 99580608512, 99699325248, 99812990208, 99921603392,
  100025164800, 100123674432, 100217132288, 100305538368, 100388892672, 100467195200, 100540445952, 100608644928, 100671792128, 100729887552,
  100782931200, 100830923072, 100873863168, 100911751488, 100944588032, 100972372800, 100995105792, 101012787008, 101025416448, 101032994112,
  101035520000, 101032994112, 101025416448, 101012787008, 100995105792, 100972372800, 100944588032, 100911751488, 100873863168, 100830923072,
  100782931200, 100729887552, 100671792128, 100608644928, 100540445952, 100467195200, 100388892672, 100305538368, 100217132288, 100123674432,
  100025164800, 99921603392, 99812990208, 99699325248, 99580608512, 99456840000, 99328019712, 99194147648, 99055223808, 98911248192,
  98762220800, 98608141632, 98449010688, 98284827968, 98115593472, 97941307200, 97761969152, 97577579328, 97388137728, 97193644352,
  96994099200, 96789502272, 96579853568, 96365153088, 96145400832, 95920596800, 95690740992, 95455833408, 95215874048, 94970862912,
  94720800000, 94465685312, 94205518848, 93940300608, 93670030592, 93394708800, 93114335232, 92828909888, 92538432768, 92242903872,
  91942323200, 91636690752, 91326006528, 91010270528, 90689482752, 90363643200, 90032751872, 89696808768, 89355813888, 89009767232,
  88658668800, 88302518592, 87941316608, 87575062848, 87203757312, 86827400000, 86445990912, 86059530048, 85668017408, 85271452992,
  84869836800, 84463168832, 84051449088, 83634677568, 83212854272, 82785979200, 82354052352, 81917073728, 81475043328, 81027961152,
  80575827200, 80118641472, 79656403968, 79189114688, 78716773632, 78239380800, 77756936192, 77269439808, 76776891648, 76279291712,
  75776640000, 75268936512, 74756181248, 74238374208, 73715515392, 73187604800, 72654642432, 72116628288, 71573562368, 71025444672,
  70472275200, 69914053952, 69350780928, 68782456128, 68209079552, 67630651200, 67047171072, 66458639168, 65865055488, 65266420032,
  64662732800, 64053993792, 63440203008, 62821360448, 62197466112, 61568520000, 60934522112, 60295472448, 59651371008, 59002217792,
  58348012800, 57688756032, 57024447488, 56355087168, 55680675072, 55001211200, 54316695552, 53627128128, 52932508928, 52232837952,
  51528115200, 50818340672, 50103514368, 49383636288, 48658706432, 47928724800, 47193691392, 46453606208, 45708469248, 44958280512,
  44203040000, 43442747712, 42677403648, 41907007808, 41131560192, 40351060800, 39565509632, 38774906688, 37979251968, 37178545472,
  36372787200, 35561977152, 34746115328, 33925201728, 33099236352, 32268219200, 31432150272, 30591029568, 29744857088, 28893632832,
  28037356800, 27176028992, 26309649408, 25438218048, 24561734912, 23680200000, 22793613312, 21901974848, 21005284608, 20103542592,
  19196748800, 18284903232, 17368005888, 16446056768, 15519055872, 14587003200, 13649898752, 12707742528, 11760534528, 10808274752,
  9850963200, 8888599872, 7921184768, 6948717888, 5971199232, 4988628800, 4001006592, 3008332608, 2010606848, 1007829312,
  0]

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
[0, 144998036, 289277000, 432836786, 575677279, 717798352, 859199868, 999881677, 1139843619, 1279085519,
  1417607188, 1555408422, 1692489001, 1828848687, 1964487259, 2099404515, 2233600271, 2367074359, 2499826625, 2631856933,
  2763165168, 2893751224, 3023615010, 3152756450, 3281175481, 3408872056, 3535846139, 3662097707, 3787626751, 3912433273,
  4036517287, 4159878817, 4282517900, 4404434582, 4525628920, 4646100981, 4765850840, 4884878582, 5003184301, 5120768099,
  5237630086, 5353770380, 5469189105, 5583886393, 5697862382, 5811117217, 5923651048, 6035464032, 6146556329, 6256928105,
  6366579530, 6475510778, 6583722027, 6691213459, 6797985264, 6904037643, 7009370800, 7113984940, 7217880268, 7321056989,
  7423515311, 7525255439, 7626277579, 7726581940, 7826168729, 7925038153, 8023190416, 8120625718, 8217344257, 8313346227,
  8408631820, 8503201223, 8597054620, 8690192188, 8782614101, 8874320527, 8965311627, 9055587559, 9145148472, 9233994512,
  9322125818, 9409542521, 9496244744, 9582232600, 9667506194, 9752065620, 9835910964, 9919042300, 10001459691, 10083163188,
  10164152831, 10244428648, 10323990653, 10402838847, 10480973218, 10558393740, 10635100371, 10711093052, 10786371710, 10860936253,
  10934786572, 11007922540, 11080344011, 11152050819, 11223042779, 11293319683, 11362881302, 11431727384, 11499857654, 11567271812,
  11633969532, 11699950463, 11765214224, 11829760407, 11893588575, 11956698259, 12019088960, 12080760143, 12141711239, 12201941642,
  12261450707, 12320237750, 12378302043, 12435642816, 12492259251, 12548150483, 12603315596, 12657753618, 12711463521, 12764444215,
  12816694547, 12868213294, 12918999160, 12969050771, 13018366668, 13066945299, 13114785014, 13161884051, 13208240529, 13253852430,
  13298717586, 13342833652, 13386198073, 13428812972, 13470680518, 13511802758, 13552181578, 13591818911, 13630716653, 13668877383,
  13706302320, 13742993290, 13778952082, 13814180448, 13848680103, 13882452724, 13915499951, 13947823387, 13979424552, 14010304974,
  14040466143, 14069909511, 14098636493, 14126648466, 14153946721, 14180532558, 14206407241, 14231571993, 14256028000, 14279776359,
  14302818178, 14325154526, 14346786433, 14367714890, 14387940846, 14407465213, 14426288860, 14444412565, 14461837117, 14478563265,
  14494591716, 14509923136, 14524558148, 14538498010, 14551744495, 14564297967, 14576158863, 14587327458, 14597803985, 14607588749,
  14616681891, 14625083506, 14632794374, 14639814491, 14646143805, 14651782217, 14656729577, 14660985688, 14664550303, 14667423254,
  14669604191, 14671092711, 14671888357, 14671990757, 14671399346, 14670113501, 14668132687, 14665456167, 14662083587, 14658014235,
  14653247188, 14647781461, 14641616004, 14634749703, 14627181537, 14618910257, 14609934542, 14600253002, 14589864174, 14578766692,
  14566958940, 14554439222, 14541205763, 14527256967, 14512591027, 14497205648, 14481098862, 14464268515, 14446712183, 14428427660,
  14409412293, 14389663723, 14369179037, 14347955507, 14325990204, 14303280063, 14279821918, 14255612442, 14230648138, 14204925390,
  14178440428, 14151189322, 14123167990, 14094372134, 14064797456, 14034439268, 14003292671, 13971352546, 13938613539, 13905070043,
  13870716189, 13835545817, 13799552465, 13762729342, 13725069390, 13686565053, 13647208356, 13606990872, 13565903672, 13523937275,
  13481081593, 13437325858, 13392658572, 13347067317, 13300538686, 13253058130, 13204609751, 13155176063, 13104737625, 13053272593,
  13000756056, 12947158318, 12893084931, 12838543818, 12783521600, 12727999293, 12671984838, 12615475354, 12558561537, 12501069086,
  12443078288, 12384586130, 12325589560, 12266085483, 12206070760, 12145542210, 12084496606, 12022924773, 11960829299, 11898206816,
  11835053906, 11771367102, 11707142885, 11642371492, 11577055496, 11511191216, 11444774926, 11377802818, 11310264569, 11242162740,
  11173493366, 11104252391, 11034435707, 10964039139, 10893058443, 10821489304, 10749320407, 10676554225, 10603186220, 10529211773,
  10454626185, 10379424673, 10303690144, 10227490976, 10150645831, 10073164321, 9995026167, 9916225869, 9836773214, 9756647114,
  9675841775, 9594446314, 9512359539, 9429575269, 9346087228, 9261888979, 9176973965, 9091335510, 9004983911, 8917895005,
  8830061671, 8741476593, 8652150326, 8562057190, 8471189394, 8379557647, 8287135011, 8193970679, 8100017792, 8005248094,
  7909652580, 7813221972, 7715946774, 7617838096, 7518865027, 7419017286, 7318284331, 7216655283, 7114141452, 7010708825,
  6906345546, 6801039426, 6694812206, 6587634737, 6479441636, 6370273452, 6260103711, 6148895299, 6036674075, 5923379879,
  5809048135, 5693604448, 5577070019, 5459416056, 5340621736, 5220671150, 5099540024, 4977202880, 4853640822, 4728830215,
  4602746559, 4475366130, 4346656617, 4216613984, 4085182900, 3952331536, 3818026334, 3682231560, 3544909019, 3406018931,
  3265517742, 3123360025, 2979496443, 2833885548, 2686455478, 2537144433, 2385885385, 2232604813, 2077222027, 1919648601,
  1759785974, 1597528586, 1432745342, 1265295278, 1095016290, 921718793, 745180267, 565129050, 381233365, 193072745,
  0]

private def eVec130 : List Nat :=
[0, 12827469, 25582325, 38264083, 50872266, 63406404, 75866031, 88250691, 100559930, 112793304,
  124950374, 137030706, 149033873, 160959456, 172807044, 184576239, 196266653, 207877909, 219409639, 230861488,
  242233108, 253524164, 264734330, 275863288, 286910732, 297876364, 308759897, 319561052, 330279559, 340915158,
  351467596, 361936632, 372322030, 382623566, 392841022, 402974189, 413022866, 422986861, 432865989, 442660073,
  452368943, 461992440, 471530407, 480982700, 490349178, 499629710, 508824170, 517932442, 526954414, 535889981,
  544739046, 553501519, 562177315, 570766356, 579268570, 587683893, 596012264, 604253632, 612407947, 620475171,
  628455265, 636348202, 644153956, 651872509, 659503848, 667047965, 674504857, 681874526, 689156981, 696352235,
  703460304, 710481212, 717414986, 724261658, 731021265, 737693849, 744279454, 750778133, 757189939, 763514931,
  769753173, 775904733, 781969681, 787948093, 793840049, 799645632, 805364929, 810998033, 816545036, 822006038,
  827381140, 832670448, 837874071, 842992121, 848024715, 852971970, 857834009, 862610957, 867302944, 871910099,
  876432559, 880870460, 885223942, 889493150, 893678229, 897779327, 901796596, 905730191, 909580268, 913346986,
  917030506, 920630994, 924148615, 927583538, 930935936, 934205980, 937393847, 940499714, 943523762, 946466173,
  949327131, 952106821, 954805432, 957423154, 959960178, 962416699, 964792912, 967089014, 969305204, 971441682,
  973498652, 975476316, 977374880, 979194551, 980935538, 982598051, 984182300, 985688500, 987116863, 988467605,
  989740943, 990937095, 992056280, 993099090, 994066113, 994957932, 995775124, 996518265, 997187924, 997784666,
  998309051, 998761638, 999142977, 999453617, 999694102, 999864971, 999966760, 1000000000, 999965219, 999862940,
  999693681, 999457959, 999156285, 998789165, 998357104, 997860601, 997300151, 996676246, 995989375, 995240022,
  994428667, 993555788, 992621858, 991627346, 990572718, 989458438, 988284962, 987052748, 985762247, 984413907,
  983008173, 981545487, 980026286, 978451006, 976820077, 975133929, 973392985, 971597667, 969748394, 967845580,
  965889638, 963880975, 961819998, 959707109, 957542707, 955327189, 953060947, 950744373, 948377852, 945961770,
  943496507, 940982442, 938419951, 935809405, 933151174, 930445626, 927693124, 924894029, 922048700, 919157493,
  916220759, 913238851, 910212114, 907140894, 904025534, 900866372, 897663745, 894417988, 891129433, 887798409,
  884425242, 881010257, 877553776, 874056117, 870517597, 866938531, 863319230, 859660005, 855961162, 852223006,
  848445839, 844629961, 840775671, 836883263, 832953031, 828985266, 824980257, 820938289, 816859648, 812744615,
  808593471, 804406493, 800183957, 795926136, 791633301, 787305723, 782943668, 778547402, 774117188, 769653286,
  765155956, 760625456, 756062039, 751465960, 746837470, 742176818, 737484252, 732760016, 728004355, 723217510,
  718399721, 713551227, 708672263, 703763063, 698823861, 693854888, 688856371, 683828539, 678771616, 673685828,
  668571395, 663428539, 658285683, 653142827, 647999971, 642857115, 637714259, 632571403, 627428547, 622285691,
  617142835, 611999979, 606857123, 601714267, 596571411, 591428555, 586285698, 581142841, 575999984, 570857127,
  565714270, 560571413, 555428556, 550285699, 545142842, 539999985, 534857128, 529714271, 524571414, 519428557,
  514285700, 509142843, 503999986, 498857129, 493714272, 488571415, 483428558, 478285701, 473142844, 467999987,
  462857130, 457714273, 452571416, 447428559, 442285702, 437142845, 431999988, 426857131, 421714274, 416571417,
  411428560, 406285703, 401142846, 395999989, 390857132, 385714275, 380571418, 375428561, 370285704, 365142847,
  359999990, 354857133, 349714276, 344571419, 339428562, 334285705, 329142848, 323999991, 318857134, 313714277,
  308571420, 303428563, 298285706, 293142849, 287999992, 282857135, 277714278, 272571421, 267428564, 262285707,
  257142850, 251999993, 246857136, 241714279, 236571422, 231428565, 226285708, 221142851, 215999994, 210857137,
  205714280, 200571423, 195428566, 190285709, 185142852, 179999995, 174857138, 169714281, 164571424, 159428567,
  154285710, 149142853, 143999996, 138857139, 133714282, 128571425, 123428568, 118285711, 113142854, 107999997,
  102857140, 97714283, 92571426, 87428569, 82285712, 77142855, 71999998, 66857141, 61714284, 56571427,
  51428570, 46285713, 41142856, 35999999, 30857142, 25714285, 20571428, 15428571, 10285714, 5142857,
  0]

private def u130 : List Nat :=
[0, 144998037, 289277001, 432836787, 575677280, 717798353, 859199869, 999881678, 1139843620, 1279085520,
  1417607189, 1555408423, 1692489002, 1828848688, 1964487260, 2099404516, 2233600272, 2367074360, 2499826626, 2631856934,
  2763165169, 2893751225, 3023615011, 3152756451, 3281175482, 3408872057, 3535846140, 3662097708, 3787626752, 3912433274,
  4036517288, 4159878818, 4282517901, 4404434583, 4525628921, 4646100982, 4765850841, 4884878583, 5003184302, 5120768100,
  5237630087, 5353770381, 5469189106, 5583886394, 5697862383, 5811117218, 5923651049, 6035464033, 6146556330, 6256928106,
  6366579531, 6475510779, 6583722028, 6691213460, 6797985265, 6904037644, 7009370801, 7113984941, 7217880269, 7321056990,
  7423515312, 7525255440, 7626277580, 7726581941, 7826168730, 7925038154, 8023190417, 8120625719, 8217344258, 8313346228,
  8408631821, 8503201224, 8597054621, 8690192189, 8782614102, 8874320528, 8965311628, 9055587560, 9145148473, 9233994513,
  9322125819, 9409542522, 9496244745, 9582232601, 9667506195, 9752065621, 9835910965, 9919042301, 10001459692, 10083163189,
  10164152832, 10244428649, 10323990654, 10402838848, 10480973219, 10558393741, 10635100372, 10711093053, 10786371711, 10860936254,
  10934786573, 11007922541, 11080344012, 11152050820, 11223042780, 11293319684, 11362881303, 11431727385, 11499857655, 11567271813,
  11633969533, 11699950464, 11765214225, 11829760408, 11893588576, 11956698260, 12019088961, 12080760144, 12141711240, 12201941643,
  12261450708, 12320237751, 12378302044, 12435642817, 12492259252, 12548150484, 12603315597, 12657753619, 12711463522, 12764444216,
  12816694548, 12868213295, 12918999161, 12969050772, 13018366669, 13066945300, 13114785015, 13161884052, 13208240530, 13253852431,
  13298717587, 13342833653, 13386198074, 13428812973, 13470680519, 13511802759, 13552181579, 13591818912, 13630716654, 13668877384,
  13706302321, 13742993291, 13778952083, 13814180449, 13848680104, 13882452725, 13915499952, 13947823388, 13979424553, 14010304975,
  14040466144, 14069909512, 14098636494, 14126648467, 14153946722, 14180532559, 14206407242, 14231571994, 14256028001, 14279776360,
  14302818179, 14325154527, 14346786434, 14367714891, 14387940847, 14407465214, 14426288861, 14444412566, 14461837118, 14478563266,
  14494591717, 14509923137, 14524558149, 14538498011, 14551744496, 14564297968, 14576158864, 14587327459, 14597803986, 14607588750,
  14616681892, 14625083507, 14632794375, 14639814492, 14646143806, 14651782218, 14656729578, 14660985689, 14664550304, 14667423255,
  14669604192, 14671092712, 14671888358, 14671990758, 14671399347, 14670113502, 14668132688, 14665456168, 14662083588, 14658014236,
  14653247189, 14647781462, 14641616005, 14634749704, 14627181538, 14618910258, 14609934543, 14600253003, 14589864175, 14578766693,
  14566958941, 14554439223, 14541205764, 14527256968, 14512591028, 14497205649, 14481098863, 14464268516, 14446712184, 14428427661,
  14409412294, 14389663724, 14369179038, 14347955508, 14325990205, 14303280064, 14279821919, 14255612443, 14230648139, 14204925391,
  14178440429, 14151189323, 14123167991, 14094372135, 14064797457, 14034439269, 14003292672, 13971352547, 13938613540, 13905070044,
  13870716190, 13835545818, 13799552466, 13762729343, 13725069391, 13686565054, 13647208357, 13606990873, 13565903673, 13523937276,
  13481081594, 13437325859, 13392658573, 13347067318, 13300538687, 13253058131, 13204609752, 13155176064, 13104737626, 13053272594,
  13000756057, 12947158319, 12893084932, 12838543819, 12783521601, 12727999294, 12671984839, 12615475355, 12558561538, 12501069087,
  12443078289, 12384586131, 12325589561, 12266085484, 12206070761, 12145542211, 12084496607, 12022924774, 11960829300, 11898206817,
  11835053907, 11771367103, 11707142886, 11642371493, 11577055497, 11511191217, 11444774927, 11377802819, 11310264570, 11242162741,
  11173493367, 11104252392, 11034435708, 10964039140, 10893058444, 10821489305, 10749320408, 10676554226, 10603186221, 10529211774,
  10454626186, 10379424674, 10303690145, 10227490977, 10150645832, 10073164322, 9995026168, 9916225870, 9836773215, 9756647115,
  9675841776, 9594446315, 9512359540, 9429575270, 9346087229, 9261888980, 9176973966, 9091335511, 9004983912, 8917895006,
  8830061672, 8741476594, 8652150327, 8562057191, 8471189395, 8379557648, 8287135012, 8193970680, 8100017793, 8005248095,
  7909652581, 7813221973, 7715946775, 7617838097, 7518865028, 7419017287, 7318284332, 7216655284, 7114141453, 7010708826,
  6906345547, 6801039427, 6694812207, 6587634738, 6479441637, 6370273453, 6260103712, 6148895300, 6036674076, 5923379880,
  5809048136, 5693604449, 5577070020, 5459416057, 5340621737, 5220671151, 5099540025, 4977202881, 4853640823, 4728830216,
  4602746560, 4475366131, 4346656618, 4216613985, 4085182901, 3952331537, 3818026335, 3682231561, 3544909020, 3406018932,
  3265517743, 3123360026, 2979496444, 2833885549, 2686455479, 2537144434, 2385885386, 2232604814, 2077222028, 1919648602,
  1759785975, 1597528587, 1432745343, 1265295279, 1095016291, 921718794, 745180268, 565129051, 381233366, 193072746,
  0]

private def c172_m0 : List Nat :=
[0, 120328251, 240069336, 359223186, 477789721, 595768853, 713160485, 829964508, 946180805, 1061809247,
  1176849696, 1291302002, 1405166003, 1518441526, 1631128386, 1743226385, 1854735313, 1965654945, 2075985044, 2185725359,
  2294875624, 2403435558, 2511404865, 2618783233, 2725570334, 2831765822, 2937369335, 3042380493, 3146798896, 3250624126,
  3353855744, 3456493291, 3558536288, 3659984231, 3760836595, 3861092830, 3960752361, 4059814586, 4158278877, 4256144576,
  4353410997, 4450077421, 4546143096, 4641607238, 4736469024, 4830727593, 4924382043, 5017431430, 5109874763, 5201711001,
  5292939052, 5383557765, 5473565928, 5562962262, 5651745413, 5739913944, 5827466325, 5914400920, 6000715965, 6086412826,
  6171492854, 6255957379, 6339807716, 6423045518, 6505672589, 6587690171, 6669099490, 6749901730, 6830098080, 6909689714,
  6988677786, 7067063433, 7144847749, 7222031836, 7298616777, 7374603639, 7449993470, 7524787274, 7598986010, 7672590674,
  7745602296, 7818021782, 7889849991, 7961087874, 8031736336, 8101796292, 8171268778, 8240154616, 8308454581, 8376169458,
  8443300071, 8509847168, 8575811479, 8641193714, 8705994567, 8770214711, 8833854831, 8896915594, 8959397616, 9021301495,
  9082627841, 9143377244, 9203550337, 9263147672, 9322169687, 9380616863, 9438489662, 9495789071, 9552515058, 9608668056,
  9664248481, 9719256726, 9773693165, 9827558152, 9880852019, 9933575079, 9985727589, 10037309819, 10088322019, 10138764416,
  10188637217, 10237940607, 10286674713, 10334839676, 10382435615, 10429462626, 10475920784, 10521810101, 10567130606, 10611882303,
  10656065174, 10699679177, 10742724245, 10785200286, 10827107186, 10868444763, 10909212853, 10949411265, 10989039782, 11028098162,
  11066586136, 11104503918, 11141852119, 11178630293, 11214838050, 11250474887, 11285540270, 11320033725, 11353954660, 11387302450,
  11420076994, 11452277603, 11483903555, 11514954096, 11545428439, 11575325763, 11604645214, 11633386001, 11661547199, 11689127846,
  11716126944, 11742543560, 11768376619, 11793625006, 11818287675, 11842363429, 11865851364, 11888750310, 11911058937, 11932775873,
  11953899698, 11974428946, 11994362224, 12013697966, 12032434557, 12050570329, 12068103561, 12085032607, 12101355634, 12117070749,
  12132175999, 12146669570, 12160549489, 12173813413, 12186459249, 12198484762, 12209887514, 12220665231, 12230815303, 12240335341,
  12249222537, 12257474222, 12265087576, 12272059673, 12278387512, 12284067968, 12289097786, 12293473619, 12297192002, 12300249349,
  12302641955, 12304365949, 12305417459, 12305792313, 12305486177, 12304494549, 12302812743, 12300435879, 12297358872, 12293576415,
  12289082965, 12283872726, 12277939692, 12271277473, 12263879358, 12255738283, 12246846797, 12237197021, 12226780607, 12215588680,
  12203611800, 12190839819, 12177261823, 12162866015, 12147639559, 12131568391, 12114636937, 12096827764, 12078121054, 12058492966,
  12038480514, 12018081992, 11997295669, 11976119805, 11954614239, 11932806217, 11910601318, 11887997739, 11864989391, 11841578699,
  11817763804, 11793542826, 11768913864, 11743870611, 11718415518, 11692546624, 11666261948, 11639559488, 11612432698, 11584874949,
  11556893283, 11528494827, 11499658970, 11470378853, 11440671023, 11410528589, 11379954090, 11348969216, 11317538190, 11285653869,
  11253318745, 11220540245, 11187306164, 11153614073, 11119461502, 11084845974, 11049764969, 11014221042, 10978211643, 10941729019,
  10904770514, 10867338716, 10829430937, 10791055096, 10752197812, 10712840097, 10672989891, 10632644309, 10591894045, 10550564795,
  10508736842, 10466407171, 10423572727, 10380230411, 10336377082, 10292009556, 10247124602, 10201713043, 10155777462, 10109314488,
  10062320700, 10014792628, 9966726748, 9918113295, 9868954837, 9819247689, 9768988122, 9718172323, 9666789967, 9614843609,
  9562329280, 9509242921, 9455580419, 9401337594, 9346510198, 9291093911, 9235077414, 9178463175, 9121246651, 9063423218,
  9004988171, 8945936723, 8886351776, 8826301701, 8765605155, 8704271744, 8642281184, 8579627968, 8516321877, 8452341817,
  8387681988, 8322431500, 8256489153, 8189848760, 8122504038, 8054448542, 7985675709, 7916178854, 7845968266, 7775019775,
  7703326251, 7630880369, 7557692674, 7483737478, 7409006981, 7333511882, 7257225233, 7180196216, 7102377962, 7023742204,
  6944279926, 6863981838, 6782838431, 6700860803, 6618018030, 6534299817, 6449695609, 6364194512, 6277807822, 6190501509,
  6102263701, 6013082192, 5922978707, 5831924078, 5739852902, 5646805709, 5552756004, 5457666651, 5361563487, 5264386328,
  5166170573, 5066841800, 4966421183, 4864879901, 4762197101, 4658356841, 4553334813, 4447105503, 4339649977, 4230944559,
  4120964706, 4009686647, 3897078023, 3783134744, 3667801422, 3551046167, 3432835355, 3313133180, 3191901370, 3069100060,
  2944685602, 2818612467, 2690831205, 2561300243, 2429947577, 2296711251, 2161524057, 2024312269, 1884994961, 1743483432,
  1599678796, 1453475101, 1304740775, 1153334257, 999092676, 841825423, 681308546, 517268235, 349369130, 177183603,
  0]

private def c172_out : List Nat :=
[0, 120328189, 240069213, 359223002, 477789477, 595768549, 713160121, 829964085, 946180324, 1061808708,
  1176849099, 1291301348, 1405165293, 1518440760, 1631127565, 1743225509, 1854734382, 1965653960, 2075984006, 2185724268,
  2294874480, 2403434361, 2511403616, 2618781932, 2725568982, 2831764420, 2937367884, 3042378993, 3146797347, 3250622528,
  3353854098, 3456491598, 3558534548, 3659982445, 3760834763, 3861090953, 3960750439, 4059812620, 4158276867, 4256142523,
  4353408901, 4450075282, 4546140915, 4641605015, 4736466760, 4830725288, 4924379698, 5017429045, 5109872339, 5201708539,
  5292936552, 5383555227, 5473563353, 5562959650, 5651742765, 5739911260, 5827463606, 5914398167, 6000713178, 6086410006,
  6171490000, 6255954493, 6339804798, 6423042569, 6505669608, 6587687159, 6669096448, 6749898658, 6830094979, 6909686584,
  6988674627, 7067060246, 7144844535, 7222028595, 7298613510, 7374600346, 7449990151, 7524783929, 7598982641, 7672587281,
  7745598880, 7818018342, 7889846528, 7961084388, 8031732828, 8101792763, 8171265228, 8240151045, 8308450989, 8376165846,
  8443296439, 8509843516, 8575807808, 8641190025, 8705990860, 8770210987, 8833851090, 8896911836, 8959393841, 9021297704,
  9082624034, 9143373422, 9203546500, 9263143820, 9322165821, 9380612983, 9438485769, 9495785165, 9552511139, 9608664125,
  9664244538, 9719252771, 9773689199, 9827554175, 9880848032, 9933571082, 9985723582, 10037305803, 10088317993, 10138760381,
  10188633174, 10237936556, 10286670654, 10334835609, 10382431541, 10429458545, 10475916696, 10521806007, 10567126506, 10611878198,
  10656061064, 10699675062, 10742720125, 10785196162, 10827103058, 10868440632, 10909208719, 10949407128, 10989035643, 11028094021,
  11066581993, 11104499774, 11141847974, 11178626147, 11214833904, 11250470740, 11285536122, 11320029577, 11353950512, 11387298303,
  11420072848, 11452273458, 11483899411, 11514949953, 11545424298, 11575321624, 11604641077, 11633381867, 11661543069, 11689123720,
  11716122821, 11742539441, 11768372504, 11793620895, 11818283569, 11842359328, 11865847269, 11888746220, 11911054853, 11932771795,
  11953895627, 11974424882, 11994358166, 12013693915, 12032430514, 12050566294, 12068099534, 12085028589, 12101351624, 12117066747,
  12132172006, 12146665587, 12160545515, 12173809449, 12186455295, 12198480818, 12209883580, 12220661308, 12230811391, 12240331440,
  12249218647, 12257470344, 12265083710, 12272055819, 12278383670, 12284064138, 12289093968, 12293469814, 12297188211, 12300245571,
  12302638191, 12304362199, 12305413723, 12305788591, 12305482470, 12304490856, 12302809065, 12300432216, 12297355225, 12293572783,
  12289079349, 12283869125, 12277936107, 12271273905, 12263875807, 12255734749, 12246843280, 12237193521, 12226777124, 12215585214,
  12203608352, 12190836389, 12177258411, 12162862621, 12147636183, 12131565034, 12114633599, 12096824445, 12078117754, 12058489686,
  12038477253, 12018078750, 11997292446, 11976116601, 11954611054, 11932803051, 11910598171, 11887994611, 11864986282, 11841575609,
  11817760733, 11793539774, 11768910831, 11743867597, 11718412523, 11692543649, 11666258992, 11639556551, 11612429780, 11584872050,
  11556890404, 11528491967, 11499656129, 11470376031, 11440668221, 11410525806, 11379951326, 11348966471, 11317535465, 11285651164,
  11253316059, 11220537579, 11187303518, 11153611446, 11119458894, 11084843385, 11049762399, 11014218491, 10978209112, 10941726508,
  10904768023, 10867336245, 10829428485, 10791052663, 10752195398, 10712837702, 10672987515, 10632641953, 10591891708, 10550562477,
  10508734543, 10466404892, 10423570467, 10380228171, 10336374862, 10292007355, 10247122420, 10201710880, 10155775318, 10109312363,
  10062318594, 10014790541, 9966724680, 9918111246, 9868952807, 9819245678, 9768986130, 9718170351, 9666788014, 9614841675,
  9562327365, 9509241025, 9455578542, 9401335736, 9346508360, 9291092092, 9235075614, 9178461394, 9121244889, 9063421475,
  9004986447, 8945935019, 8886350091, 8826300035, 8765603508, 8704270116, 8642279575, 8579626378, 8516320306, 8452340265,
  8387680455, 8322429986, 8256487658, 8189847285, 8122502582, 8054447106, 7985674292, 7916177456, 7845966887, 7775018415,
  7703324910, 7630879047, 7557691372, 7483736195, 7409005717, 7333510637, 7257224007, 7180195009, 7102376774, 7023741035,
  6944278776, 6863980707, 6782837319, 6700859710, 6618016956, 6534298762, 6449694573, 6364193495, 6277806824, 6190500530,
  6102262741, 6013081252, 5922977787, 5831923177, 5739852021, 5646804847, 5552755161, 5457665828, 5361562683, 5264385543,
  5166169807, 5066841053, 4966420455, 4864879192, 4762196411, 4658356170, 4553334161, 4447104871, 4339649364, 4230943965,
  4120964131, 4009686091, 3897077486, 3783134226, 3667800923, 3551045687, 3432834894, 3313132738, 3191900947, 3069099656,
  2944685217, 2818612102, 2690830859, 2561299916, 2429947270, 2296710963, 2161523788, 2024312019, 1884994730, 1743483220,
  1599678603, 1453474927, 1304740620, 1153334121, 999092559, 841825326, 681308468, 517268176, 349369091, 177183584,
  0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 400 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 270 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 75311232 75895040 1000000 tailC_130_1024 270 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 158424892429 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    158424892429 * 583808 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 400, (runPrimalTours 400 130 1024 60 (gsInitList180 400)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 400) (b := 130) (epsP := 1024) (s_sub_b := 270) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 75311232) (bp := 75895040) (p := 583808) (q := 1000000)
    (D := 1000000000) (A := 158424892429) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 400 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 228) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 400 172 44000 3 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 228) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 400 172 44000 17 u130 = c172_out := by
  have ha0 : runPrimalTours 400 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 400 172 44000 17 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 400 172 44000 t u130) (show (17 : Nat) = 14 + 3 from rfl)).trans
      ((runPrimalTours_add 400 172 44000 14 3 u130).trans
        ((congrArg (runPrimalTours 400 172 44000 3) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 400 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 400 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 120328186 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 400 W14_D_FIN W14_EPS_172 (runCone 400 w14OuterCone c172_out) = 120328186 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 120328186 D24 (360916 * 360916) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 400 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 400 400 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 400 400 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 400, (gsSchedUQ24_180 400 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 400 w14OuterStages = (runPrimalTours 400 172 W14_EPS_172 17 (runPrimalTours 400 130 W14_EPS_PRE 60 (gsInitList180 400))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 400 w14OuterStages = (runPrimalTours 400 172 44000 17 (runPrimalTours 400 130 1024 60 (gsInitList180 400))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 17 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 400 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 400) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 400) (le_refl 400)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 400) (le_refl 400)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 120328186 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 400 W14_D_FIN W14_EPS_172
            (runCone 400 w14OuterCone (gsSchedUQ24_180 400 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 400 W14_D_FIN W14_EPS_172 (runCone 400 w14OuterCone c172_out) := hmono_n
      _ = 120328186 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((120328186 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((360916 * 360916 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
