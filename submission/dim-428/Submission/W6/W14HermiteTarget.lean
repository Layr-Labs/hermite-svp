import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 428` Hermite Multiplier (`gamma = 458269 / 10000 = 45.826900`)

Certifies the complete Wave-16 outer schedule (`130x60 -> 172x21` + 1-sweep `172`-cone [172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `128341284` (`gamma_exact = 45.826766 <= 45.826900`).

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
def W14_GAMMA_NUM : Nat := 458269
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
[0, 1078554176, 2152056576, 3220507200, 4283906048, 5342253120, 6395548416, 7443791936, 8486983680, 9525123648,
  10558211840, 11586248256, 12609232896, 13627165760, 14640046848, 15647876160, 16650653696, 17648379456, 18641053440, 19628675648,
  20611246080, 21588764736, 22561231616, 23528646720, 24491010048, 25448321600, 26400581376, 27347789376, 28289945600, 29227050048,
  30159102720, 31086103616, 32008052736, 32924950080, 33836795648, 34743589440, 35645331456, 36542021696, 37433660160, 38320246848,
  39201781760, 40078264896, 40949696256, 41816075840, 42677403648, 43533679680, 44384903936, 45231076416, 46072197120, 46908266048,
  47739283200, 48565248576, 49386162176, 50202024000, 51012834048, 51818592320, 52619298816, 53414953536, 54205556480, 54991107648,
  55771607040, 56547054656, 57317450496, 58082794560, 58843086848, 59598327360, 60348516096, 61093653056, 61833738240, 62568771648,
  63298753280, 64023683136, 64743561216, 65458387520, 66168162048, 66872884800, 67572555776, 68267174976, 68956742400, 69641258048,
  70320721920, 70995134016, 71664494336, 72328802880, 72988059648, 73642264640, 74291417856, 74935519296, 75574568960, 76208566848,
  76837512960, 77461407296, 78080249856, 78694040640, 79302779648, 79906466880, 80505102336, 81098686016, 81687217920, 82270698048,
  82849126400, 83422502976, 83990827776, 84554100800, 85112322048, 85665491520, 86213609216, 86756675136, 87294689280, 87827651648,
  88355562240, 88878421056, 89396228096, 89908983360, 90416686848, 90919338560, 91416938496, 91909486656, 92396983040, 92879427648,
  93356820480, 93829161536, 94296450816, 94758688320, 95215874048, 95668008000, 96115090176, 96557120576, 96994099200, 97426026048,
  97852901120, 98274724416, 98691495936, 99103215680, 99509883648, 99911499840, 100308064256, 100699576896, 101086037760, 101467446848,
  101843804160, 102215109696, 102581363456, 102942565440, 103298715648, 103649814080, 103995860736, 104336855616, 104672798720, 105003690048,
  105329529600, 105650317376, 105966053376, 106276737600, 106582370048, 106882950720, 107178479616, 107468956736, 107754382080, 108034755648,
  108310077440, 108580347456, 108845565696, 109105732160, 109360846848, 109610909760, 109855920896, 110095880256, 110330787840, 110560643648,
  110785447680, 111005199936, 111219900416, 111429549120, 111634146048, 111833691200, 112028184576, 112217626176, 112402016000, 112581354048,
  112755640320, 112924874816, 113089057536, 113248188480, 113402267648, 113551295040, 113695270656, 113834194496, 113968066560, 114096886848,
  114220655360, 114339372096, 114453037056, 114561650240, 114665211648, 114763721280, 114857179136, 114945585216, 115028939520, 115107242048,
  115180492800, 115248691776, 115311838976, 115369934400, 115422978048, 115470969920, 115513910016, 115551798336, 115584634880, 115612419648,
  115635152640, 115652833856, 115665463296, 115673040960, 115675566848, 115673040960, 115665463296, 115652833856, 115635152640, 115612419648,
  115584634880, 115551798336, 115513910016, 115470969920, 115422978048, 115369934400, 115311838976, 115248691776, 115180492800, 115107242048,
  115028939520, 114945585216, 114857179136, 114763721280, 114665211648, 114561650240, 114453037056, 114339372096, 114220655360, 114096886848,
  113968066560, 113834194496, 113695270656, 113551295040, 113402267648, 113248188480, 113089057536, 112924874816, 112755640320, 112581354048,
  112402016000, 112217626176, 112028184576, 111833691200, 111634146048, 111429549120, 111219900416, 111005199936, 110785447680, 110560643648,
  110330787840, 110095880256, 109855920896, 109610909760, 109360846848, 109105732160, 108845565696, 108580347456, 108310077440, 108034755648,
  107754382080, 107468956736, 107178479616, 106882950720, 106582370048, 106276737600, 105966053376, 105650317376, 105329529600, 105003690048,
  104672798720, 104336855616, 103995860736, 103649814080, 103298715648, 102942565440, 102581363456, 102215109696, 101843804160, 101467446848,
  101086037760, 100699576896, 100308064256, 99911499840, 99509883648, 99103215680, 98691495936, 98274724416, 97852901120, 97426026048,
  96994099200, 96557120576, 96115090176, 95668008000, 95215874048, 94758688320, 94296450816, 93829161536, 93356820480, 92879427648,
  92396983040, 91909486656, 91416938496, 90919338560, 90416686848, 89908983360, 89396228096, 88878421056, 88355562240, 87827651648,
  87294689280, 86756675136, 86213609216, 85665491520, 85112322048, 84554100800, 83990827776, 83422502976, 82849126400, 82270698048,
  81687217920, 81098686016, 80505102336, 79906466880, 79302779648, 78694040640, 78080249856, 77461407296, 76837512960, 76208566848,
  75574568960, 74935519296, 74291417856, 73642264640, 72988059648, 72328802880, 71664494336, 70995134016, 70320721920, 69641258048,
  68956742400, 68267174976, 67572555776, 66872884800, 66168162048, 65458387520, 64743561216, 64023683136, 63298753280, 62568771648,
  61833738240, 61093653056, 60348516096, 59598327360, 58843086848, 58082794560, 57317450496, 56547054656, 55771607040, 54991107648,
  54205556480, 53414953536, 52619298816, 51818592320, 51012834048, 50202024000, 49386162176, 48565248576, 47739283200, 46908266048,
  46072197120, 45231076416, 44384903936, 43533679680, 42677403648, 41816075840, 40949696256, 40078264896, 39201781760, 38320246848,
  37433660160, 36542021696, 35645331456, 34743589440, 33836795648, 32924950080, 32008052736, 31086103616, 30159102720, 29227050048,
  28289945600, 27347789376, 26400581376, 25448321600, 24491010048, 23528646720, 22561231616, 21588764736, 20611246080, 19628675648,
  18641053440, 17648379456, 16650653696, 15647876160, 14640046848, 13627165760, 12609232896, 11586248256, 10558211840, 9525123648,
  8486983680, 7443791936, 6395548416, 5342253120, 4283906048, 3220507200, 2152056576, 1078554176, 0]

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
[0, 154948477, 309178422, 462689864, 615482828, 767557340, 918913422, 1069551094, 1219470374, 1368671277,
  1517153815, 1664917997, 1811963829, 1958291314, 2103900451, 2248791234, 2392963655, 2536417701, 2679153354, 2821170591,
  2962469384, 3103049700, 3242911501, 3382054742, 3520479371, 3658185331, 3795172557, 3931440977, 4066990511, 4201821070,
  4335932558, 4469324868, 4601997884, 4733951480, 4865185519, 4995699852, 5125494318, 5254568742, 5382922935, 5510556693,
  5637469796, 5763662005, 5889133101, 6013882881, 6137911161, 6261217772, 6383802562, 6505665394, 6626806152, 6747224731,
  6866921040, 6985895003, 7104146558, 7221675656, 7338482262, 7454566354, 7569927922, 7684566968, 7798483505, 7911677559,
  8024149165, 8135898371, 8246925233, 8357229817, 8466812200, 8575672466, 8683810709, 8791227031, 8897921542, 9003894359,
  9109145607, 9213675418, 9317483931, 9420571290, 9522937645, 9624583152, 9725507973, 9825712273, 9925196222, 10023959994,
  10122003767, 10219327723, 10315932051, 10411816954, 10506982635, 10601429298, 10695157149, 10788166394, 10880457239, 10972029891,
  11062884554, 11153021438, 11242440751, 11331142699, 11419127485, 11506395310, 11592946372, 11678780866, 11763898983, 11848300910,
  11931986830, 12014956921, 12097211357, 12178750306, 12259573930, 12339682386, 12419075823, 12497754387, 12575718217, 12652967444,
  12729502191, 12805322571, 12880428688, 12954820638, 13028498506, 13101462366, 13173712280, 13245248300, 13316070467, 13386178808,
  13455573337, 13524254054, 13592220948, 13659473994, 13726013148, 13791838353, 13856949535, 13921346601, 13985029444, 14047997935,
  14110251930, 14171791262, 14232615745, 14292725173, 14352119316, 14410797922, 14468760716, 14526007398, 14582537642, 14638351096,
  14693447381, 14747826088, 14801486779, 14854428987, 14906652211, 14958155918, 15008939538, 15059002465, 15108344054, 15156963620,
  15204860437, 15252033734, 15298482693, 15344206449, 15389204085, 15433474631, 15477017057, 15519830275, 15561913131, 15603264402,
  15643882792, 15683766927, 15722915348, 15761326503, 15798998741, 15835930302, 15872119303, 15907563728, 15942261407, 15976209997,
  16009406942, 16041854365, 16073554434, 16104509197, 16134720541, 16164190398, 16192920664, 16220913918, 16248171379, 16274694872,
  16300486187, 16325547077, 16349879255, 16373484400, 16396364151, 16418520111, 16439953800, 16460666745, 16480660437, 16499936329,
  16518495835, 16536340332, 16553471110, 16569889471, 16585596677, 16600593953, 16614882484, 16628463367, 16641337710, 16653506582,
  16664971013, 16675731993, 16685790473, 16695147363, 16703803534, 16711759763, 16719016839, 16725575510, 16731436484, 16736600427,
  16741067963, 16744840349, 16747919358, 16750305354, 16751998773, 16752999892, 16753308943, 16752926231, 16751851897, 16750086036,
  16747629428, 16744482069, 16740643907, 16736114842, 16730894726, 16724983361, 16718380499, 16711085974, 16703099435, 16694420478,
  16685048648, 16674983572, 16664224684, 16652771363, 16640623073, 16627779077, 16614239021, 16600002193, 16585067670, 16569434467,
  16553101534, 16536067757, 16518332115, 16499893359, 16480750168, 16460901152, 16440344848, 16419079890, 16397104662, 16374417468,
  16351016532, 16326900260, 16302066844, 16276513988, 16250239726, 16223241903, 16195518095, 16167066095, 16137883252, 16107967206,
  16077315044, 16045924037, 16013791258, 15980913640, 15947288019, 15912911067, 15877779287, 15841889063, 15805236624, 15767818042,
  15729629234, 15690665902, 15650923748, 15610398083, 15569084009, 15526976408, 15484069925, 15440358953, 15395837623, 15350499775,
  15304338947, 15257348348, 15209520920, 15160849107, 15111324934, 15060939974, 15009685298, 14957551425, 14904528267, 14850605056,
  14795770294, 14740011563, 14683315456, 14625667423, 14567051568, 14507450404, 14446844490, 14385211982, 14322527969, 14258762754,
  14194521891, 14129813302, 14064623608, 13998933825, 13932751894, 13866074934, 13798993641, 13731333714, 13663175440, 13594515806,
  13525351760, 13455680206, 13385498007, 13314801980, 13243588900, 13171849591, 13099586641, 13026796681, 12953476295, 12879622015,
  12805230322, 12730291453, 12654807981, 12578776225, 12502192459, 12425052874, 12347347149, 12269077843, 12190240992, 12110832541,
  12030848381, 11950284336, 11869136164, 11787399548, 11705063175, 11622129517, 11538594036, 11454452113, 11369699048, 11284330060,
  11198428055, 11112061411, 11025048790, 10937399804, 10849094174, 10760126399, 10670506267, 10580212690, 10489239875, 10397676938,
  10305422687, 10212470941, 10118815424, 10024449698, 9929367208, 9833561277, 9737042202, 9639785820, 9541785010, 9443032456,
  9343538713, 9243278100, 9142242828, 9040443605, 8937853493, 8834521685, 8730401322, 8625464148, 8519701158, 8413103074,
  8305660400, 8197384246, 8088243701, 7978228483, 7867328052, 7755531527, 7642850220, 7529250117, 7414719361, 7299245764,
  7182851068, 7065506123, 6947145546, 6827809885, 6707472668, 6586096780, 6463708080, 6340246408, 6215747188, 6090136025,
  5963434119, 5835612680, 5706650884, 5576532821, 5445234218, 5312729598, 5179000063, 5044021979, 4907770847, 4770222942,
  4631345953, 4491135844, 4349537284, 4206518444, 4062045766, 3916083516, 3768593499, 3619535935, 3468867269, 3316542076,
  3162511017, 3006732646, 2849135099, 2689656578, 2528230054, 2364782005, 2199231742, 2031490840, 1861460737, 1689035873,
  1514085153, 1336467612, 1156021148, 972556175, 785850172, 595631479, 401568318, 203240222, 0]

private def eVec130 : List Nat :=
[0, 11624165, 23191296, 34700992, 46152857, 57546500, 68881534, 80157579, 91374258, 102531200,
  113628038, 124664410, 135639959, 146554334, 157407187, 168198175, 178926961, 189593211, 200196598, 210736797,
  221213489, 231626360, 241975101, 252259406, 262478974, 272633510, 282722721, 292746322, 302704028, 312595564,
  322420654, 332179029, 341870425, 351494581, 361051242, 370540155, 379961073, 389313752, 398597955, 407813445,
  416959993, 426037373, 435045364, 443983757, 452852347, 461650937, 470379339, 479037369, 487624851, 496141618,
  504587508, 512962364, 521266039, 529498390, 537659282, 545748586, 553766177, 561711939, 569585760, 577387537,
  585117169, 592774563, 600359632, 607872292, 615312469, 622680090, 629975090, 637197409, 644346991, 651423787,
  658427751, 665358843, 672217029, 679002278, 685714565, 692353870, 698920175, 705413470, 711833747, 718181005,
  724455244, 730656472, 736784697, 742839936, 748822205, 754731529, 760567933, 766331448, 772022108, 777639952,
  783185021, 788657361, 794057020, 799384052, 804638513, 809820462, 814929962, 819967080, 824931885, 829824449,
  834644849, 839393164, 844069476, 848673870, 853206433, 857667258, 862056437, 866374067, 870620248, 874795081,
  878898672, 882931128, 886892558, 890783075, 894602794, 898351832, 902030308, 905638346, 909176069, 912643603,
  916041078, 919368625, 922626376, 925814467, 928933035, 931982219, 934962161, 937873003, 940714891, 943487971,
  946192393, 948828307, 951395865, 953895221, 956326530, 958689951, 960985641, 963213762, 965374475, 967467943,
  969494333, 971453810, 973346542, 975172698, 976932449, 978625967, 980253424, 981814996, 983310858, 984741186,
  986106159, 987405956, 988640757, 989810744, 990916098, 991957004, 992933645, 993846207, 994694877, 995479842,
  996201289, 996859408, 997454389, 997986423, 998455700, 998862414, 999206758, 999488924, 999709109, 999867506,
  999964312, 1000000000, 999975041, 999889901, 999745044, 999540927, 999278009, 998956739, 998577568, 998140942,
  997647300, 997097084, 996490727, 995828661, 995111316, 994339115, 993512482, 992631835, 991697589, 990710156,
  989669947, 988577366, 987432817, 986236700, 984989410, 983691342, 982342887, 980944431, 979496360, 977999055,
  976452895, 974858256, 973215510, 971525028, 969787177, 968002321, 966170822, 964293039, 962369327, 960400041,
  958385529, 956326142, 954222222, 952074114, 949882158, 947646689, 945368044, 943046553, 940682548, 938276354,
  935828297, 933338698, 930807877, 928236151, 925623835, 922971241, 920278678, 917546455, 914774876, 911964244,
  909114859, 906227020, 903301022, 900337159, 897335722, 894297001, 891221281, 888108848, 884959984, 881774969,
  878554081, 875297596, 872005789, 868678930, 865317290, 861921136, 858490733, 855026345, 851528233, 847996657,
  844431875, 840834140, 837203708, 833540830, 829845754, 826118730, 822360002, 818569814, 814748409, 810896027,
  807012905, 803099281, 799155389, 795181461, 791177729, 787144423, 783081769, 778989994, 774869320, 770719972,
  766542169, 762336130, 758102072, 753840211, 749550761, 745233933, 740889940, 736518988, 732121287, 727697041,
  723246455, 718769732, 714267072, 709738675, 705184739, 700605461, 696001035, 691371655, 686717512, 682038798,
  677335701, 672608409, 667857108, 663081983, 658283216, 653460990, 648615486, 643746882, 638855355, 633941084,
  629026813, 624112542, 619198271, 614284000, 609369728, 604455456, 599541184, 594626912, 589712640, 584798368,
  579884096, 574969824, 570055552, 565141280, 560227008, 555312736, 550398464, 545484192, 540569920, 535655648,
  530741376, 525827104, 520912832, 515998560, 511084288, 506170016, 501255744, 496341472, 491427200, 486512928,
  481598656, 476684384, 471770112, 466855840, 461941568, 457027296, 452113024, 447198752, 442284480, 437370208,
  432455936, 427541664, 422627392, 417713120, 412798848, 407884576, 402970304, 398056032, 393141760, 388227488,
  383313216, 378398944, 373484672, 368570400, 363656128, 358741856, 353827584, 348913312, 343999040, 339084768,
  334170496, 329256224, 324341952, 319427680, 314513408, 309599136, 304684864, 299770592, 294856320, 289942048,
  285027776, 280113504, 275199232, 270284960, 265370688, 260456416, 255542144, 250627872, 245713600, 240799328,
  235885056, 230970784, 226056512, 221142240, 216227968, 211313696, 206399424, 201485152, 196570880, 191656608,
  186742336, 181828064, 176913792, 171999520, 167085248, 162170976, 157256704, 152342432, 147428160, 142513888,
  137599616, 132685344, 127771072, 122856800, 117942528, 113028256, 108113984, 103199712, 98285440, 93371168,
  88456896, 83542624, 78628352, 73714080, 68799808, 63885536, 58971264, 54056992, 49142720, 44228448,
  39314176, 34399904, 29485632, 24571360, 19657088, 14742816, 9828544, 4914272, 0]

private def u130 : List Nat :=
[0, 154948478, 309178423, 462689865, 615482829, 767557341, 918913423, 1069551095, 1219470375, 1368671278,
  1517153816, 1664917998, 1811963830, 1958291315, 2103900452, 2248791235, 2392963656, 2536417702, 2679153355, 2821170592,
  2962469385, 3103049701, 3242911502, 3382054743, 3520479372, 3658185332, 3795172558, 3931440978, 4066990512, 4201821071,
  4335932559, 4469324869, 4601997885, 4733951481, 4865185520, 4995699853, 5125494319, 5254568743, 5382922936, 5510556694,
  5637469797, 5763662006, 5889133102, 6013882882, 6137911162, 6261217773, 6383802563, 6505665395, 6626806153, 6747224732,
  6866921041, 6985895004, 7104146559, 7221675657, 7338482263, 7454566355, 7569927923, 7684566969, 7798483506, 7911677560,
  8024149166, 8135898372, 8246925234, 8357229818, 8466812201, 8575672467, 8683810710, 8791227032, 8897921543, 9003894360,
  9109145608, 9213675419, 9317483932, 9420571291, 9522937646, 9624583153, 9725507974, 9825712274, 9925196223, 10023959995,
  10122003768, 10219327724, 10315932052, 10411816955, 10506982636, 10601429299, 10695157150, 10788166395, 10880457240, 10972029892,
  11062884555, 11153021439, 11242440752, 11331142700, 11419127486, 11506395311, 11592946373, 11678780867, 11763898984, 11848300911,
  11931986831, 12014956922, 12097211358, 12178750307, 12259573931, 12339682387, 12419075824, 12497754388, 12575718218, 12652967445,
  12729502192, 12805322572, 12880428689, 12954820639, 13028498507, 13101462367, 13173712281, 13245248301, 13316070468, 13386178809,
  13455573338, 13524254055, 13592220949, 13659473995, 13726013149, 13791838354, 13856949536, 13921346602, 13985029445, 14047997936,
  14110251931, 14171791263, 14232615746, 14292725174, 14352119317, 14410797923, 14468760717, 14526007399, 14582537643, 14638351097,
  14693447382, 14747826089, 14801486780, 14854428988, 14906652212, 14958155919, 15008939539, 15059002466, 15108344055, 15156963621,
  15204860438, 15252033735, 15298482694, 15344206450, 15389204086, 15433474632, 15477017058, 15519830276, 15561913132, 15603264403,
  15643882793, 15683766928, 15722915349, 15761326504, 15798998742, 15835930303, 15872119304, 15907563729, 15942261408, 15976209998,
  16009406943, 16041854366, 16073554435, 16104509198, 16134720542, 16164190399, 16192920665, 16220913919, 16248171380, 16274694873,
  16300486188, 16325547078, 16349879256, 16373484401, 16396364152, 16418520112, 16439953801, 16460666746, 16480660438, 16499936330,
  16518495836, 16536340333, 16553471111, 16569889472, 16585596678, 16600593954, 16614882485, 16628463368, 16641337711, 16653506583,
  16664971014, 16675731994, 16685790474, 16695147364, 16703803535, 16711759764, 16719016840, 16725575511, 16731436485, 16736600428,
  16741067964, 16744840350, 16747919359, 16750305355, 16751998774, 16752999893, 16753308944, 16752926232, 16751851898, 16750086037,
  16747629429, 16744482070, 16740643908, 16736114843, 16730894727, 16724983362, 16718380500, 16711085975, 16703099436, 16694420479,
  16685048649, 16674983573, 16664224685, 16652771364, 16640623074, 16627779078, 16614239022, 16600002194, 16585067671, 16569434468,
  16553101535, 16536067758, 16518332116, 16499893360, 16480750169, 16460901153, 16440344849, 16419079891, 16397104663, 16374417469,
  16351016533, 16326900261, 16302066845, 16276513989, 16250239727, 16223241904, 16195518096, 16167066096, 16137883253, 16107967207,
  16077315045, 16045924038, 16013791259, 15980913641, 15947288020, 15912911068, 15877779288, 15841889064, 15805236625, 15767818043,
  15729629235, 15690665903, 15650923749, 15610398084, 15569084010, 15526976409, 15484069926, 15440358954, 15395837624, 15350499776,
  15304338948, 15257348349, 15209520921, 15160849108, 15111324935, 15060939975, 15009685299, 14957551426, 14904528268, 14850605057,
  14795770295, 14740011564, 14683315457, 14625667424, 14567051569, 14507450405, 14446844491, 14385211983, 14322527970, 14258762755,
  14194521892, 14129813303, 14064623609, 13998933826, 13932751895, 13866074935, 13798993642, 13731333715, 13663175441, 13594515807,
  13525351761, 13455680207, 13385498008, 13314801981, 13243588901, 13171849592, 13099586642, 13026796682, 12953476296, 12879622016,
  12805230323, 12730291454, 12654807982, 12578776226, 12502192460, 12425052875, 12347347150, 12269077844, 12190240993, 12110832542,
  12030848382, 11950284337, 11869136165, 11787399549, 11705063176, 11622129518, 11538594037, 11454452114, 11369699049, 11284330061,
  11198428056, 11112061412, 11025048791, 10937399805, 10849094175, 10760126400, 10670506268, 10580212691, 10489239876, 10397676939,
  10305422688, 10212470942, 10118815425, 10024449699, 9929367209, 9833561278, 9737042203, 9639785821, 9541785011, 9443032457,
  9343538714, 9243278101, 9142242829, 9040443606, 8937853494, 8834521686, 8730401323, 8625464149, 8519701159, 8413103075,
  8305660401, 8197384247, 8088243702, 7978228484, 7867328053, 7755531528, 7642850221, 7529250118, 7414719362, 7299245765,
  7182851069, 7065506124, 6947145547, 6827809886, 6707472669, 6586096781, 6463708081, 6340246409, 6215747189, 6090136026,
  5963434120, 5835612681, 5706650885, 5576532822, 5445234219, 5312729599, 5179000064, 5044021980, 4907770848, 4770222943,
  4631345954, 4491135845, 4349537285, 4206518445, 4062045767, 3916083517, 3768593500, 3619535936, 3468867270, 3316542077,
  3162511018, 3006732647, 2849135100, 2689656579, 2528230055, 2364782006, 2199231743, 2031490841, 1861460738, 1689035874,
  1514085154, 1336467613, 1156021149, 972556176, 785850173, 595631480, 401568319, 203240223, 0]

private def c172_m0 : List Nat :=
[0, 128341674, 256095361, 383261157, 509839156, 635829446, 761232111, 886047236, 1010274899, 1133915175,
  1256968133, 1379433838, 1501312350, 1622603722, 1743308004, 1863425240, 1982955467, 2101898717, 2220255016, 2338024384,
  2455206834, 2571802373, 2687811000, 2803232711, 2918067494, 3032315328, 3145976186, 3259050033, 3371536824, 3483436508,
  3594749024, 3705474302, 3815612264, 3925162820, 4034125874, 4142501317, 4250289032, 4357488889, 4464100751, 4570124468,
  4675559878, 4780406808, 4884665073, 4988334474, 5091414802, 5193905832, 5295807327, 5397119035, 5497840691, 5597972013,
  5697512706, 5796462458, 5894820941, 5992587809, 6089762700, 6186345233, 6282335009, 6377731610, 6472534597, 6566743511,
  6660357872, 6753377178, 6845800902, 6937628495, 7028859382, 7119492961, 7209528603, 7298965651, 7387803418, 7476041186,
  7563678204, 7650713686, 7737146810, 7822976714, 7908202498, 7992823216, 8076837878, 8160245443, 8243044818, 8325234854,
  8406814338, 8487781990, 8568136457, 8647876302, 8726999995, 8805505900, 8883392252, 8960660419, 9037311750, 9113347576,
  9188769212, 9263578311, 9337776676, 9411365551, 9484346161, 9556719689, 9628487326, 9699650244, 9770209598, 9840166525,
  9909522119, 9978277482, 10046433698, 10113991832, 10180952933, 10247318005, 10313088008, 10378263937, 10442846822, 10506837569,
  10570237037, 10633046177, 10695265894, 10756897104, 10817940842, 10878397929, 10938269141, 10997555264, 11056257121, 11114375460,
  11171911011, 11228864485, 11285236575, 11341027955, 11396239309, 11450871304, 11504924556, 11558399664, 11611297237, 11663617865,
  11715362182, 11766530739, 11817123974, 11867142369, 11916586385, 11965457010, 12013754210, 12061478421, 12108630056, 12155209510,
  12201217156, 12246653349, 12291518421, 12335812684, 12379536395, 12422689825, 12465273223, 12507286817, 12548730813, 12589605396,
  12629910694, 12669646847, 12708813975, 12747412174, 12785441518, 12822902020, 12859793708, 12896116587, 12931870639, 12967055821,
  13001672066, 13035719283, 13069197357, 13102106108, 13134445370, 13166214952, 13197414638, 13228044186, 13258103326, 13287592273,
  13316511638, 13344860974, 13372639892, 13399847889, 13426484430, 13452549043, 13478041134, 13502960079, 13527305777, 13551077538,
  13574274641, 13596896331, 13618941822, 13640410293, 13661300890, 13681612822, 13701345164, 13720496954, 13739067193, 13757054949,
  13774459147, 13791278671, 13807512476, 13823159365, 13838218434, 13852688513, 13866568272, 13879856339, 13892551294, 13904651670,
  13916156075, 13927062943, 13937370659, 13947077555, 13956181910, 13964682078, 13972576225, 13979862459, 13986538828, 13992603517,
  13998054552, 14002889591, 14007106541, 14010703167, 14013677031, 14016025860, 14017747043, 14018838191, 14019296495, 14019119288,
  14018303748, 14016846950, 14014745893, 14011997452, 14008598372, 14004545306, 13999834790, 13994463237, 13988426942, 13981722034,
  13974344640, 13966290589, 13957555548, 13948135014, 13938024301, 13927218529, 13915712614, 13903501247, 13890578887, 13876939736,
  13862577789, 13847486657, 13831659628, 13815089638, 13797769236, 13779690543, 13760845211, 13741224365, 13720818566, 13699617665,
  13677610748, 13654786018, 13631130639, 13606630548, 13581270170, 13555032072, 13527896436, 13499839422, 13471398043, 13442570595,
  13413355346, 13383750556, 13353816064, 13323579115, 13292945289, 13261912783, 13230475508, 13198635890, 13166392069, 13133742164,
  13100684276, 13067212096, 13033328076, 12999030256, 12964316653, 12929185266, 12893629550, 12857642874, 12821232282, 12784404900,
  12747140116, 12709431072, 12671294316, 12632722955, 12593719529, 12554305728, 12514445776, 12474132529, 12433368478, 12392161052,
  12350498045, 12308377027, 12265795529, 12222751074, 12179241143, 12135268289, 12090829964, 12045918414, 12000530983, 11954670259,
  11908333553, 11861528786, 11814242575, 11766455934, 11718176801, 11669402293, 11620223102, 11570464925, 11520208045, 11469449448,
  11418186077, 11366414835, 11314132580, 11261336127, 11208022247, 11154181761, 11099817253, 11044925352, 10989502637, 10933545638,
  10877050831, 10820008451, 10762421066, 10704284991, 10645596497, 10586351772, 10526540489, 10466165204, 10405221948, 10343706662,
  10281615233, 10218943481, 10155687159, 10091841946, 10027396522, 9962353356, 9896707905, 9830455545, 9763591571, 9696111197,
  9628097323, 9559618322, 9490492849, 9420730511, 9350311024, 9279228881, 9207493863, 9135084876, 9061996120, 8988316705,
  8913945432, 8838876113, 8763102465, 8686618043, 8609416284, 8531490502, 8452850988, 8373473570, 8293351119, 8212476310,
  8130859689, 8048475566, 7965316143, 7881392117, 7796676541, 7711218598, 7624971417, 7537906733, 7450015528, 7361288513,
  7271716180, 7181309626, 7090037926, 6997890786, 6904857652, 6810927628, 6716112011, 6620376771, 6523710036, 6426099601,
  6327567190, 6228083634, 6127583532, 6026107412, 5923628780, 5820110501, 5715578410, 5609972324, 5503327642, 5395569942,
  5286720398, 5176750189, 5065638462, 4953369275, 4839918320, 4725260084, 4609375631, 4492241286, 4373832506, 4254125521,
  4133087970, 4010715764, 3886953515, 3761769333, 3635129594, 3506998492, 3377337755, 3246107518, 3113264133, 2978762072,
  2842551883, 2704591994, 2564810402, 2423145149, 2279529029, 2133888314, 1986142080, 1836201624, 1683968061, 1529335439,
  1372172187, 1212336742, 1049666234, 883970055, 715024251, 542555014, 366226983, 185612530, 0]

private def c172_out : List Nat :=
[0, 128341285, 256094586, 383259999, 509837617, 635827529, 761229819, 886044571, 1010271864, 1133911772,
  1256964365, 1379429708, 1501307860, 1622598875, 1743302803, 1863419687, 1982949565, 2101892468, 2220248423, 2338017449,
  2455199560, 2571794763, 2687803057, 2803224437, 2918058891, 3032306400, 3145966936, 3259040463, 3371526937, 3483426306,
  3594738510, 3705463479, 3815601134, 3925151386, 4034114138, 4142489283, 4250276702, 4357476266, 4464087837, 4570111266,
  4675546391, 4780393039, 4884651024, 4988320148, 5091400201, 5193890959, 5295792185, 5397103627, 5497825019, 5597956081,
  5697496516, 5796446013, 5894804243, 5992570862, 6089745506, 6186327795, 6282317330, 6377713692, 6472516443, 6566725123,
  6660339253, 6753358331, 6845781830, 6937609201, 7028839868, 7119473230, 7209508658, 7298945495, 7387783053, 7476020615,
  7563657429, 7650692710, 7737125635, 7822955344, 7908180935, 7992801463, 8076815938, 8160223319, 8243022513, 8325212370,
  8406791677, 8487759155, 8568113451, 8647853127, 8726976654, 8805482396, 8883368588, 8960636597, 9037287773, 9113323447,
  9188744933, 9263553885, 9337752106, 9411340839, 9484321310, 9556694701, 9628462204, 9699624990, 9770184215, 9840141016,
  9909496486, 9978251727, 10046407823, 10113965840, 10180926827, 10247291787, 10313061680, 10378237501, 10442820281, 10506810925,
  10570210292, 10633019334, 10695238956, 10756870072, 10817913719, 10878370718, 10938241844, 10997527882, 11056229657, 11114347916,
  11171883390, 11228836789, 11285208806, 11341000115, 11396211400, 11450843328, 11504896515, 11558371560, 11611269072, 11663589642,
  11715333902, 11766502405, 11817095588, 11867113932, 11916557900, 11965428478, 12013725634, 12061449802, 12108601397, 12155180813,
  12201188423, 12246624581, 12291489620, 12335783852, 12379507534, 12422660937, 12465244310, 12507257881, 12548701856, 12589576420,
  12629881700, 12669617838, 12708784952, 12747383139, 12785412472, 12822872965, 12859764647, 12896087522, 12931841571, 12967026751,
  13001642997, 13035690217, 13069168295, 13102077051, 13134416320, 13166185911, 13197385608, 13228015168, 13258074322, 13287563285,
  13316482668, 13344832023, 13372610962, 13399818981, 13426455546, 13452520184, 13478012302, 13502931276, 13527277004, 13551048797,
  13574245933, 13596867658, 13618913185, 13640381694, 13661272330, 13681584303, 13701316687, 13720468521, 13739038805, 13757026608,
  13774430854, 13791250428, 13807484284, 13823131226, 13838190350, 13852660484, 13866540300, 13879828425, 13892523439, 13904623877,
  13916128344, 13927035276, 13937343058, 13947050021, 13956154444, 13964654682, 13972548900, 13979835206, 13986511648, 13992576412,
  13998027523, 14002862640, 14007079669, 14010676375, 14013650320, 14015999231, 14017720497, 14018811729, 14019270120, 14019093000,
  14018277549, 14016820841, 14014719875, 14011971527, 14008572540, 14004519569, 13999809149, 13994437693, 13988401496, 13981696687,
  13974319394, 13966265445, 13957530507, 13948110077, 13937999469, 13927193803, 13915687995, 13903476737, 13890554486, 13876915446,
  13862553611, 13847462592, 13831635677, 13815065802, 13797745516, 13779666941, 13760821727, 13741201001, 13720795322, 13699594542,
  13677587747, 13654763141, 13631107887, 13606607921, 13581247669, 13555009698, 13527874190, 13499817305, 13471376055, 13442548736,
  13413333616, 13383728955, 13353794592, 13323557773, 13292924077, 13261891700, 13230454555, 13198615066, 13166371374, 13133721598,
  13100663839, 13067191789, 13033307899, 12999010208, 12964296735, 12929165477, 12893609890, 12857623344, 12821212881, 12784385628,
  12747120974, 12709412060, 12671275433, 12632704202, 12593700906, 12554287234, 12514427411, 12474114293, 12433350372, 12392143075,
  12350480197, 12308359308, 12265777940, 12222733615, 12179223813, 12135251089, 12090812893, 12045901472, 12000514170, 11954653575,
  11908316998, 11861512360, 11814226278, 11766439766, 11718160762, 11669386383, 11620207321, 11570449274, 11520192524, 11469434056,
  11418170815, 11366399702, 11314117576, 11261321252, 11208007501, 11154167144, 11099802766, 11044910995, 10989488410, 10933531540,
  10877036863, 10819994612, 10762407357, 10704271412, 10645583047, 10586338451, 10526527298, 10466152142, 10405209016, 10343693859,
  10281602559, 10218930937, 10155674744, 10091829660, 10027384366, 9962341330, 9896696009, 9830443779, 9763579935, 9696099690,
  9628085945, 9559607073, 9490481729, 9420719521, 9350300163, 9279218149, 9207483260, 9135074402, 9061985775, 8988306489,
  8913935345, 8838866155, 8763092636, 8686608343, 8609406713, 8531481061, 8452841676, 8373464388, 8293342066, 8212467386,
  8130850894, 8048466901, 7965307607, 7881383711, 7796668264, 7711210450, 7624963399, 7537898844, 7450007768, 7361280882,
  7271708678, 7181302253, 7090030683, 6997883673, 6904850668, 6810920774, 6716105286, 6620370176, 6523703571, 6426093265,
  6327560983, 6228077556, 6127577583, 6026101592, 5923623090, 5820104940, 5715572979, 5609967023, 5503322471, 5395564901,
  5286715487, 5176745408, 5065633810, 4953364752, 4839913926, 4725255819, 4609371495, 4492237279, 4373828629, 4254121773,
  4133084351, 4010712274, 3886950154, 3761766102, 3635126492, 3506995520, 3377334912, 3246104804, 3113261548, 2978759616,
  2842549557, 2704589798, 2564808335, 2423143212, 2279527221, 2133886636, 1986140531, 1836200205, 1683966771, 1529334278,
  1372171155, 1212335839, 1049665460, 883969410, 715023735, 542554627, 366226725, 185612401, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 428 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 298 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 80775930 81402100 1000000 tailC_130_1024 298 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 178116708640 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    178116708640 * 626170 ^ 60 ≤ 1 * 1000000 ^ 60 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 428, (runPrimalTours 428 130 1024 60 (gsInitList180 428)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 428) (b := 130) (epsP := 1024) (s_sub_b := 298) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 80775930) (bp := 81402100) (p := 626170) (q := 1000000)
    (D := 1000000000) (A := 178116708640) (B := 1) (t := 60)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_ch0 : runPrimalTours 428 172 44000 14 u130 = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 256) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 428 172 44000 7 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 256) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 428 172 44000 21 u130 = c172_out := by
  have ha0 : runPrimalTours 428 172 44000 14 u130 = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 428 172 44000 21 u130 = c172_out :=
    (congrArg (fun t => runPrimalTours 428 172 44000 t u130) (show (21 : Nat) = 14 + 7 from rfl)).trans
      ((runPrimalTours_add 428 172 44000 14 7 u130).trans
        ((congrArg (runPrimalTours 428 172 44000 7) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 428 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 c172_out) := by
  have hcone_eq : w14OuterCone = [⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 428 172 44000 (gsConeStepRaw 172 172 171 50593546 c172_out) = 128341284 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 428 W14_D_FIN W14_EPS_172 (runCone 428 w14OuterCone c172_out) = 128341284 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 128341284 D24 (458269 * 458269) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 428 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 428 428 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), trivial⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 428 428 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 428, (gsSchedUQ24_180 428 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 428 w14OuterStages = (runPrimalTours 428 172 W14_EPS_172 21 (runPrimalTours 428 130 W14_EPS_PRE 60 (gsInitList180 428))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 428 w14OuterStages = (runPrimalTours 428 172 44000 21 (runPrimalTours 428 130 1024 60 (gsInitList180 428))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 21 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 428 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 428) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 428) (le_refl 428)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 428) (le_refl 428)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 128341284 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 428 W14_D_FIN W14_EPS_172
            (runCone 428 w14OuterCone (gsSchedUQ24_180 428 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 428 W14_D_FIN W14_EPS_172 (runCone 428 w14OuterCone c172_out) := hmono_n
      _ = 128341284 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((128341284 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((458269 * 458269 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
