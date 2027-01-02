import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 971` Hermite Multiplier (`gamma = 55313028 / 10000 = 5531.302800`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x14 -> 171x9` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `289178089` (`gamma_exact = 5531.302697 <= 5531.302800`).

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
def W14_GAMMA_NUM : Nat := 55313028
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 14 W14_EPS_172
  , .primal 171 9 W14_EPS_172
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
[0, 2450111360, 4895170944, 7335178752, 9770134784, 12200039040, 14624891520, 17044692224, 19459441152, 21869138304,
  24273783680, 26673377280, 29067919104, 31457409152, 33841847424, 36221233920, 38595568640, 40964851584, 43329082752, 45688262144,
  48042389760, 50391465600, 52735489664, 55074461952, 57408382464, 59737251200, 62061068160, 64379833344, 66693546752, 69002208384,
  71305818240, 73604376320, 75897882624, 78186337152, 80469739904, 82748090880, 85021390080, 87289637504, 89552833152, 91810977024,
  94064069120, 96312109440, 98555097984, 100793034752, 103025919744, 105253752960, 107476534400, 109694264064, 111906941952, 114114568064,
  116317142400, 118514664960, 120707135744, 122894554752, 125076921984, 127254237440, 129426501120, 131593713024, 133755873152, 135912981504,
  138065038080, 140212042880, 142353995904, 144490897152, 146622746624, 148749544320, 150871290240, 152987984384, 155099626752, 157206217344,
  159307756160, 161404243200, 163495678464, 165582061952, 167663393664, 169739673600, 171810901760, 173877078144, 175938202752, 177994275584,
  180045296640, 182091265920, 184132183424, 186168049152, 188198863104, 190224625280, 192245335680, 194260994304, 196271601152, 198277156224,
  200277659520, 202273111040, 204263510784, 206248858752, 208229154944, 210204399360, 212174592000, 214139732864, 216099821952, 218054859264,
  220004844800, 221949778560, 223889660544, 225824490752, 227754269184, 229678995840, 231598670720, 233513293824, 235422865152, 237327384704,
  239226852480, 241121268480, 243010632704, 244894945152, 246774205824, 248648414720, 250517571840, 252381677184, 254240730752, 256094732544,
  257943682560, 259787580800, 261626427264, 263460221952, 265288964864, 267112656000, 268931295360, 270744882944, 272553418752, 274356902784,
  276155335040, 277948715520, 279737044224, 281520321152, 283298546304, 285071719680, 286839841280, 288602911104, 290360929152, 292113895424,
  293861809920, 295604672640, 297342483584, 299075242752, 300802950144, 302525605760, 304243209600, 305955761664, 307663261952, 309365710464,
  311063107200, 312755452160, 314442745344, 316124986752, 317802176384, 319474314240, 321141400320, 322803434624, 324460417152, 326112347904,
  327759226880, 329401054080, 331037829504, 332669553152, 334296225024, 335917845120, 337534413440, 339145929984, 340752394752, 342353807744,
  343950168960, 345541478400, 347127736064, 348708941952, 350285096064, 351856198400, 353422248960, 354983247744, 356539194752, 358090089984,
  359635933440, 361176725120, 362712465024, 364243153152, 365768789504, 367289374080, 368804906880, 370315387904, 371820817152, 373321194624,
  374816520320, 376306794240, 377792016384, 379272186752, 380747305344, 382217372160, 383682387200, 385142350464, 386597261952, 388047121664,
  389491929600, 390931685760, 392366390144, 393796042752, 395220643584, 396640192640, 398054689920, 399464135424, 400868529152, 402267871104,
  403662161280, 405051399680, 406435586304, 407814721152, 409188804224, 410557835520, 411921815040, 413280742784, 414634618752, 415983442944,
  417327215360, 418665936000, 419999604864, 421328221952, 422651787264, 423970300800, 425283762560, 426592172544, 427895530752, 429193837184,
  430487091840, 431775294720, 433058445824, 434336545152, 435609592704, 436877588480, 438140532480, 439398424704, 440651265152, 441899053824,
  443141790720, 444379475840, 445612109184, 446839690752, 448062220544, 449279698560, 450492124800, 451699499264, 452901821952, 454099092864,
  455291312000, 456478479360, 457660594944, 458837658752, 460009670784, 461176631040, 462338539520, 463495396224, 464647201152, 465793954304,
  466935655680, 468072305280, 469203903104, 470330449152, 471451943424, 472568385920, 473679776640, 474786115584, 475887402752, 476983638144,
  478074821760, 479160953600, 480242033664, 481318061952, 482389038464, 483454963200, 484515836160, 485571657344, 486622426752, 487668144384,
  488708810240, 489744424320, 490774986624, 491800497152, 492820955904, 493836362880, 494846718080, 495852021504, 496852273152, 497847473024,
  498837621120, 499822717440, 500802761984, 501777754752, 502747695744, 503712584960, 504672422400, 505627208064, 506576941952, 507521624064,
  508461254400, 509395832960, 510325359744, 511249834752, 512169257984, 513083629440, 513992949120, 514897217024, 515796433152, 516690597504,
  517579710080, 518463770880, 519342779904, 520216737152, 521085642624, 521949496320, 522808298240, 523662048384, 524510746752, 525354393344,
  526192988160, 527026531200, 527855022464, 528678461952, 529496849664, 530310185600, 531118469760, 531921702144, 532719882752, 533513011584,
  534301088640, 535084113920, 535862087424, 536635009152, 537402879104, 538165697280, 538923463680, 539676178304, 540423841152, 541166452224,
  541904011520, 542636519040, 543363974784, 544086378752, 544803730944, 545516031360, 546223280000, 546925476864, 547622621952, 548314715264,
  549001756800, 549683746560, 550360684544, 551032570752, 551699405184, 552361187840, 553017918720, 553669597824, 554316225152, 554957800704,
  555594324480, 556225796480, 556852216704, 557473585152, 558089901824, 558701166720, 559307379840, 559908541184, 560504650752, 561095708544,
  561681714560, 562262668800, 562838571264, 563409421952, 563975220864, 564535968000, 565091663360, 565642306944, 566187898752, 566728438784,
  567263927040, 567794363520, 568319748224, 568840081152, 569355362304, 569865591680, 570370769280, 570870895104, 571365969152, 571855991424,
  572340961920, 572820880640, 573295747584, 573765562752, 574230326144, 574690037760, 575144697600, 575594305664, 576038861952, 576478366464,
  576912819200, 577342220160, 577766569344, 578185866752, 578600112384, 579009306240, 579413448320, 579812538624, 580206577152, 580595563904,
  580979498880, 581358382080, 581732213504, 582100993152, 582464721024, 582823397120, 583177021440, 583525593984, 583869114752, 584207583744,
  584541000960, 584869366400, 585192680064, 585510941952, 585824152064, 586132310400, 586435416960, 586733471744, 587026474752, 587314425984,
  587597325440, 587875173120, 588147969024, 588415713152, 588678405504, 588936046080, 589188634880, 589436171904, 589678657152, 589916090624,
  590148472320, 590375802240, 590598080384, 590815306752, 591027481344, 591234604160, 591436675200, 591633694464, 591825661952, 592012577664,
  592194441600, 592371253760, 592543014144, 592709722752, 592871379584, 593027984640, 593179537920, 593326039424, 593467489152, 593603887104,
  593735233280, 593861527680, 593982770304, 594098961152, 594210100224, 594316187520, 594417223040, 594513206784, 594604138752, 594690018944,
  594770847360, 594846624000, 594917348864, 594983021952, 595043643264, 595099212800, 595149730560, 595195196544, 595235610752, 595270973184,
  595301283840, 595326542720, 595346749824, 595361905152, 595372008704, 595377060480, 595377060480, 595372008704, 595361905152, 595346749824,
  595326542720, 595301283840, 595270973184, 595235610752, 595195196544, 595149730560, 595099212800, 595043643264, 594983021952, 594917348864,
  594846624000, 594770847360, 594690018944, 594604138752, 594513206784, 594417223040, 594316187520, 594210100224, 594098961152, 593982770304,
  593861527680, 593735233280, 593603887104, 593467489152, 593326039424, 593179537920, 593027984640, 592871379584, 592709722752, 592543014144,
  592371253760, 592194441600, 592012577664, 591825661952, 591633694464, 591436675200, 591234604160, 591027481344, 590815306752, 590598080384,
  590375802240, 590148472320, 589916090624, 589678657152, 589436171904, 589188634880, 588936046080, 588678405504, 588415713152, 588147969024,
  587875173120, 587597325440, 587314425984, 587026474752, 586733471744, 586435416960, 586132310400, 585824152064, 585510941952, 585192680064,
  584869366400, 584541000960, 584207583744, 583869114752, 583525593984, 583177021440, 582823397120, 582464721024, 582100993152, 581732213504,
  581358382080, 580979498880, 580595563904, 580206577152, 579812538624, 579413448320, 579009306240, 578600112384, 578185866752, 577766569344,
  577342220160, 576912819200, 576478366464, 576038861952, 575594305664, 575144697600, 574690037760, 574230326144, 573765562752, 573295747584,
  572820880640, 572340961920, 571855991424, 571365969152, 570870895104, 570370769280, 569865591680, 569355362304, 568840081152, 568319748224,
  567794363520, 567263927040, 566728438784, 566187898752, 565642306944, 565091663360, 564535968000, 563975220864, 563409421952, 562838571264,
  562262668800, 561681714560, 561095708544, 560504650752, 559908541184, 559307379840, 558701166720, 558089901824, 557473585152, 556852216704,
  556225796480, 555594324480, 554957800704, 554316225152, 553669597824, 553017918720, 552361187840, 551699405184, 551032570752, 550360684544,
  549683746560, 549001756800, 548314715264, 547622621952, 546925476864, 546223280000, 545516031360, 544803730944, 544086378752, 543363974784,
  542636519040, 541904011520, 541166452224, 540423841152, 539676178304, 538923463680, 538165697280, 537402879104, 536635009152, 535862087424,
  535084113920, 534301088640, 533513011584, 532719882752, 531921702144, 531118469760, 530310185600, 529496849664, 528678461952, 527855022464,
  527026531200, 526192988160, 525354393344, 524510746752, 523662048384, 522808298240, 521949496320, 521085642624, 520216737152, 519342779904,
  518463770880, 517579710080, 516690597504, 515796433152, 514897217024, 513992949120, 513083629440, 512169257984, 511249834752, 510325359744,
  509395832960, 508461254400, 507521624064, 506576941952, 505627208064, 504672422400, 503712584960, 502747695744, 501777754752, 500802761984,
  499822717440, 498837621120, 497847473024, 496852273152, 495852021504, 494846718080, 493836362880, 492820955904, 491800497152, 490774986624,
  489744424320, 488708810240, 487668144384, 486622426752, 485571657344, 484515836160, 483454963200, 482389038464, 481318061952, 480242033664,
  479160953600, 478074821760, 476983638144, 475887402752, 474786115584, 473679776640, 472568385920, 471451943424, 470330449152, 469203903104,
  468072305280, 466935655680, 465793954304, 464647201152, 463495396224, 462338539520, 461176631040, 460009670784, 458837658752, 457660594944,
  456478479360, 455291312000, 454099092864, 452901821952, 451699499264, 450492124800, 449279698560, 448062220544, 446839690752, 445612109184,
  444379475840, 443141790720, 441899053824, 440651265152, 439398424704, 438140532480, 436877588480, 435609592704, 434336545152, 433058445824,
  431775294720, 430487091840, 429193837184, 427895530752, 426592172544, 425283762560, 423970300800, 422651787264, 421328221952, 419999604864,
  418665936000, 417327215360, 415983442944, 414634618752, 413280742784, 411921815040, 410557835520, 409188804224, 407814721152, 406435586304,
  405051399680, 403662161280, 402267871104, 400868529152, 399464135424, 398054689920, 396640192640, 395220643584, 393796042752, 392366390144,
  390931685760, 389491929600, 388047121664, 386597261952, 385142350464, 383682387200, 382217372160, 380747305344, 379272186752, 377792016384,
  376306794240, 374816520320, 373321194624, 371820817152, 370315387904, 368804906880, 367289374080, 365768789504, 364243153152, 362712465024,
  361176725120, 359635933440, 358090089984, 356539194752, 354983247744, 353422248960, 351856198400, 350285096064, 348708941952, 347127736064,
  345541478400, 343950168960, 342353807744, 340752394752, 339145929984, 337534413440, 335917845120, 334296225024, 332669553152, 331037829504,
  329401054080, 327759226880, 326112347904, 324460417152, 322803434624, 321141400320, 319474314240, 317802176384, 316124986752, 314442745344,
  312755452160, 311063107200, 309365710464, 307663261952, 305955761664, 304243209600, 302525605760, 300802950144, 299075242752, 297342483584,
  295604672640, 293861809920, 292113895424, 290360929152, 288602911104, 286839841280, 285071719680, 283298546304, 281520321152, 279737044224,
  277948715520, 276155335040, 274356902784, 272553418752, 270744882944, 268931295360, 267112656000, 265288964864, 263460221952, 261626427264,
  259787580800, 257943682560, 256094732544, 254240730752, 252381677184, 250517571840, 248648414720, 246774205824, 244894945152, 243010632704,
  241121268480, 239226852480, 237327384704, 235422865152, 233513293824, 231598670720, 229678995840, 227754269184, 225824490752, 223889660544,
  221949778560, 220004844800, 218054859264, 216099821952, 214139732864, 212174592000, 210204399360, 208229154944, 206248858752, 204263510784,
  202273111040, 200277659520, 198277156224, 196271601152, 194260994304, 192245335680, 190224625280, 188198863104, 186168049152, 184132183424,
  182091265920, 180045296640, 177994275584, 175938202752, 173877078144, 171810901760, 169739673600, 167663393664, 165582061952, 163495678464,
  161404243200, 159307756160, 157206217344, 155099626752, 152987984384, 150871290240, 148749544320, 146622746624, 144490897152, 142353995904,
  140212042880, 138065038080, 135912981504, 133755873152, 131593713024, 129426501120, 127254237440, 125076921984, 122894554752, 120707135744,
  118514664960, 116317142400, 114114568064, 111906941952, 109694264064, 107476534400, 105253752960, 103025919744, 100793034752, 98555097984,
  96312109440, 94064069120, 91810977024, 89552833152, 87289637504, 85021390080, 82748090880, 80469739904, 78186337152, 75897882624,
  73604376320, 71305818240, 69002208384, 66693546752, 64379833344, 62061068160, 59737251200, 57408382464, 55074461952, 52735489664,
  50391465600, 48042389760, 45688262144, 43329082752, 40964851584, 38595568640, 36221233920, 33841847424, 31457409152, 29067919104,
  26673377280, 24273783680, 21869138304, 19459441152, 17044692224, 14624891520, 12200039040, 9770134784, 7335178752, 4895170944,
  2450111360, 0]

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

private def sStar130 : List Nat :=
[0, 349547564, 698375623, 1046484178, 1393873228, 1740542773, 2086492813, 2431723348, 2776234378, 3120025903,
  3463097923, 3805450438, 4147083448, 4487996953, 4828190953, 5167665449, 5506420440, 5844455926, 6181771907, 6518368383,
  6854245354, 7189402820, 7523840781, 7857559237, 8190558188, 8522837634, 8854397575, 9185238011, 9515358942, 9844760368,
  10173442288, 10501404703, 10828647613, 11155171018, 11480974918, 11806059313, 12130424203, 12454069587, 12776995466, 13099201840,
  13420688709, 13741456072, 14061503930, 14380832283, 14699441130, 15017330472, 15334500309, 15650950640, 15966681466, 16281692786,
  16595984601, 16909556911, 17222409715, 17534543014, 17845956807, 18156651095, 18466625877, 18775881154, 19084416925, 19392233191,
  19699329951, 20005707206, 20311364955, 20616303199, 20920521937, 21224021170, 21526800897, 21828861119, 22130201835, 22430823046,
  22730724751, 23029906951, 23328369646, 23626112835, 23923136519, 24219440697, 24515025370, 24809890538, 25104036201, 25397462358,
  25690169010, 25982156157, 26273423799, 26563971936, 26853800568, 27142909695, 27431299317, 27718969434, 28005920046, 28292151153,
  28577662755, 28862454853, 29146527446, 29429880534, 29712514118, 29994428197, 30275622772, 30556097842, 30835853408, 31114889469,
  31393206026, 31670803078, 31947680626, 32223838670, 32499277210, 32773996245, 33047995776, 33321275803, 33593836326, 33865677345,
  34136798860, 34407200871, 34676883378, 34945846381, 35214089879, 35481613873, 35748418363, 36014503349, 36279868831, 36544514809,
  36808441283, 37071648253, 37334135719, 37595903680, 37856952137, 38117281090, 38376890539, 38635780483, 38893950923, 39151401858,
  39408133289, 39664145215, 39919437637, 40174010554, 40427863966, 40680997873, 40933412275, 41185107172, 41436082564, 41686338451,
  41935874832, 42184691708, 42432789079, 42680166944, 42926825303, 43172764157, 43417983505, 43662483347, 43906263683, 44149324513,
  44391665836, 44633287653, 44874189964, 45114372768, 45353836065, 45592579856, 45830604140, 46067908917, 46304494187, 46540359950,
  46775506206, 47009932955, 47243640196, 47476627930, 47708896157, 47940444876, 48171274088, 48401383792, 48630773989, 48859444678,
  49087395860, 49314627534, 49541139701, 49766932360, 49992005512, 50216359156, 50439993293, 50662907923, 50885103045, 51106578660,
  51327334768, 51547371369, 51766688463, 51985286050, 52203164131, 52420322705, 52636761773, 52852481335, 53067481391, 53281761941,
  53495322985, 53708164524, 53920286558, 54131689087, 54342372111, 54552335630, 54761579645, 54970104156, 55177909163, 55384994667,
  55591360668, 55797007166, 56001934161, 56206141653, 56409629643, 56612398131, 56814447118, 57015776603, 57216386587, 57416277070,
  57615448052, 57813899534, 58011631516, 58208643998, 58404936980, 58600510462, 58795364444, 58989498927, 59182913910, 59375609394,
  59567585379, 59758841865, 59949378852, 60139196340, 60328294329, 60516672819, 60704331809, 60891271300, 61077491292, 61262991784,
  61447772777, 61631834270, 61815176263, 61997798756, 62179701748, 62360885240, 62541349231, 62721093720, 62900118708, 63078424194,
  63256010177, 63432876657, 63609023634, 63784451108, 63959159077, 64133147542, 64306416502, 64478965956, 64650795904, 64821906346,
  64992297281, 65161968708, 65330920627, 65499153037, 65666665938, 65833459329, 65999533210, 66164887580, 66329522438, 66493437784,
  66656633618, 66819109938, 66980866745, 67141904038, 67302221816, 67461820079, 67620698826, 67778858058, 67936297773, 68093017971,
  68249018652, 68404299816, 68558861462, 68712703590, 68865826200, 69018229291, 69169912864, 69320876918, 69471121453, 69620646469,
  69769451967, 69917537946, 70064904406, 70211551348, 70357478771, 70502686676, 70647175064, 70790943934, 70933993287, 71076323124,
  71217933445, 71358824251, 71498995542, 71638447319, 71777179583, 71915192334, 72052485574, 72189059303, 72324913522, 72460048233,
  72594463436, 72728159133, 72861135325, 72993392013, 73124929198, 73255746882, 73385845065, 73515223750, 73643882938, 73771822630,
  73899042828, 74025543533, 74151324747, 74276386471, 74400728707, 74524351456, 74647254720, 74769438501, 74890902800, 75011647618,
  75131672957, 75250978819, 75369565204, 75487432114, 75604579551, 75721007515, 75836716007, 75951705029, 76065974581, 76179524663,
  76292355276, 76404466421, 76515858098, 76626530306, 76736483046, 76845716318, 76954230121, 77062024454, 77169099317, 77275454708,
  77381090627, 77486007072, 77590204042, 77693681535, 77796439550, 77898478084, 77999797136, 78100396703, 78200276783, 78299437374,
  78397878473, 78495600078, 78592602185, 78688884792, 78784447896, 78879291494, 78973415583, 79066820160, 79159505221, 79251470763,
  79342716783, 79433243278, 79523050244, 79612137678, 79700505577, 79788153938, 79875082757, 79961292031, 80046781757, 80131551932,
  80215602553, 80298933617, 80381545122, 80463437064, 80544609442, 80625062252, 80704795493, 80783809162, 80862103257, 80939677777,
  81016532720, 81092668084, 81168083869, 81242780073, 81316756696, 81390013737, 81462551195, 81534369071, 81605467364, 81675846075,
  81745505205, 81814444755, 81882664726, 81950165119, 82016945936, 82083007179, 82148348850, 82212970952, 82276873487, 82340056459,
  82402519871, 82464263727, 82525288030, 82585592785, 82645177997, 82704043670, 82762189809, 82819616420, 82876323508, 82932311079,
  82987579139, 83042127694, 83095956751, 83149066316, 83201456396, 83253126999, 83304078131, 83354309801, 83403822015, 83452614782,
  83500688109, 83548042004, 83594676475, 83640591530, 83685787178, 83730263426, 83774020283, 83817057756, 83859375854, 83900974584,
  83941853954, 83982013972, 84021454645, 84060175980, 84098177984, 84135460663, 84172024024, 84207868073, 84242992815, 84277398255,
  84311084397, 84344051245, 84376298803, 84407827072, 84438636055, 84468725752, 84498096163, 84526747287, 84554679122, 84581891665,
  84608384911, 84634158855, 84659213490, 84683548806, 84707164794, 84730061441, 84752238734, 84773696658, 84794435197, 84814454332,
  84833754046, 84852334318, 84870195129, 84887336457, 84903758282, 84919460581, 84934443332, 84948706513, 84962250101, 84975074074,
  84987178409, 84998563084, 85009228078, 85019173368, 85028398934, 85036904755, 85044690811, 85051757083, 85058103552, 85063730200,
  85068637011, 85072823968, 85076291056, 85079038262, 85081065572, 85082372974, 85082960458, 85082828014, 85081975634, 85080403311,
  85078111040, 85075098815, 85071366634, 85066914495, 85061742398, 85055850344, 85049238335, 85041906376, 85033854472, 85025082630,
  85015590859, 85005379169, 84994447572, 84982796080, 84970424709, 84957333475, 84943522395, 84928991488, 84913740775, 84897770278,
  84881080020, 84863670026, 84845540321, 84826690933, 84807121890, 84786833221, 84765824957, 84744097129, 84721649770, 84698482914,
  84674596595, 84649990848, 84624665709, 84598621216, 84571857405, 84544374315, 84516171985, 84487250453, 84457609759, 84427249942,
  84396171043, 84364373101, 84331856156, 84298620248, 84264665416, 84229991700, 84194599139, 84158487771, 84121657635, 84084108767,
  84045841203, 84006854979, 83967150128, 83926726684, 83885584678, 83843724140, 83801145099, 83757847581, 83713831610, 83669097209,
  83623644398, 83577473195, 83530583615, 83482975670, 83434649369, 83385604718, 83335841720, 83285360374, 83234160674, 83182242612,
  83129606175, 83076251345, 83022178099, 82967386409, 82911876243, 82855647561, 82798700319, 82741034465, 82682649942, 82623546685,
  82563724622, 82503183673, 82441923749, 82379944754, 82317246581, 82253829115, 82189692229, 82124835785, 82059259635, 81992963618,
  81925947559, 81858211269, 81789754544, 81720577164, 81650678891, 81580059504, 81508718801, 81436656598, 81363872726, 81290367033,
  81216139382, 81141189658, 81065517754, 80989123580, 80912007060, 80834168132, 80755606747, 80676322870, 80596316479, 80515587564,
  80434136127, 80351962181, 80269065752, 80185446876, 80101105599, 80016041978, 79930256079, 79843747979, 79756517762, 79668565522,
  79579891361, 79490495389, 79400377723, 79309538489, 79217977818, 79125695848, 79032692724, 78938968596, 78844523621, 78749357959,
  78653471776, 78556865242, 78459538531, 78361491821, 78262725294, 78163239140, 78063033560, 77962108758, 77860464938, 77758102306,
  77655021068, 77551221431, 77446703600, 77341467780, 77235514181, 77128843011, 77021454476, 76913348779, 76804526122, 76694986702,
  76584730713, 76473758347, 76362069791, 76249665228, 76136544837, 76022708790, 75908157256, 75792890397, 75676908370, 75560211324,
  75442799405, 75324672752, 75205831496, 75086275760, 74966005657, 74845021291, 74723322758, 74600910143, 74477783520, 74353942951,
  74229388488, 74104120172, 73978138030, 73851442076, 73724032311, 73595908723, 73467071286, 73337519957, 73207254679, 73076275378,
  72944581962, 72812174322, 72679052330, 72545215842, 72410664691, 72275398692, 72139417637, 72002721297, 71865309420, 71727181731,
  71588337930, 71448777691, 71308500662, 71167506464, 71025794688, 70883364897, 70740216622, 70596349363, 70451762587, 70306455724,
  70160428168, 70013679274, 69866208358, 69718014692, 69569097506, 69419455982, 69269089255, 69117996408, 68966176471, 68813628414,
  68660351149, 68506343522, 68351604310, 68196132217, 68039925869, 67882983807, 67725304479, 67566886235, 67407727313, 67247825831,
  67087179773, 66925786970, 66763645077, 66600751539, 66437108479, 66272718065, 66107582346, 65941703207, 65775082581, 65607722364,
  65439625135, 65270792113, 65101225123, 64930925956, 64759896363, 64588138059, 64415652721, 64242441989, 64068507466, 63893850672,
  63718473135, 63542376344, 63365561753, 63188030776, 63009784790, 62830825085, 62651152963, 62470769686, 62289676479, 62107874527,
  61925364927, 61742148787, 61558227176, 61373601124, 61188271621, 61002239618, 60815506026, 60628071714, 60439937460, 60251104053,
  60061572241, 59871342733, 59680416193, 59488793246, 59296475149, 59103463675, 58909759188, 58715362124, 58520272760, 58324491328,
  58128018133, 57930853316, 57732996972, 57534449881, 57335212039, 57135283394, 56934663846, 56733353247, 56531351399, 56328658054,
  56125273046, 55921196024, 55716426585, 55510964272, 55304808713, 55097959342, 54890415538, 54682176765, 54473242286, 54263611747,
  54053284436, 53842259430, 53630535744, 53418112328, 53204988068, 52991161943, 52776632704, 52561399030, 52345459531, 52128812744,
  51911457303, 51693391592, 51474613915, 51255122496, 51034915741, 50813991842, 50592348503, 50369983758, 50146895452, 49923081161,
  49698538679, 49473265353, 49247258824, 49020516179, 48793034690, 48564811428, 48335843327, 48106127223, 47875659788, 47644437525,
  47412456818, 47179713897, 46946204832, 46711925541, 46476871726, 46241039089, 46004422942, 45767018385, 45528820301, 45289823335,
  45050021880, 44809410067, 44567981736, 44325730425, 44082649343, 43838731432, 43593969136, 43348354480, 43101879037, 42854533878,
  42606309522, 42357195881, 42107182187, 41856256942, 41604407728, 41351621138, 41097882622, 40843176284, 40587484637, 40330788240,
  40073065249, 39814290753, 39554435055, 39294103709, 39033304637, 38772024460, 38510244194, 38247971780, 37985204337, 37722032561,
  37458282151, 37194033394, 36929283277, 36664028748, 36398266711, 36131994029, 35865207519, 35597903956, 35330074164, 35061720731,
  34792840289, 34523429420, 34253484657, 33983002481, 33711973129, 33440399174, 33168276935, 32895602686, 32622372619, 32348576411,
  32074216622, 31799289288, 31523790354, 31247715711, 30971061184, 30693822529, 30415995430, 30137568574, 29858544433, 29578918469,
  29298686063, 29017842515, 28736383044, 28454390556, 28171933429, 27888830325, 27605090856, 27320694743, 27035636485, 26749925870,
  26463541810, 26176478512, 25888825092, 25600480358, 25311438129, 25021692129, 24731235920, 24440062947, 24148166533, 23855556975,
  23562210110, 23268118817, 22973275780, 22677691554, 22381340458, 22084214703, 21786324997, 21487644402, 21188222111, 20888011265,
  20586983608, 20285130135, 19982441568, 19678908411, 19374541774, 19069310746, 18763205045, 18456214131, 18148327123, 17839555333,
  17529864747, 17219243508, 16907679428, 16595194249, 16281758821, 15967307761, 15651881617, 15335453917, 15017987546, 14699508363,
  14379956208, 14059366505, 13737664859, 13414872471, 13090960549, 12765908270, 12439699724, 12112310638, 11783715535, 11453895518,
  11122826952, 10790485337, 10456846949, 10121879477, 9785578885, 9447889842, 9108780519, 8768217358, 8426164625, 8082584125,
  7737436078, 7390676929, 7042261253, 6692139711, 6340270857, 5986582827, 5631013823, 5273496816, 4913958284, 4552317538,
  4188486153, 3822365567, 3453850220, 3082809017, 2709100993, 2332564046, 1953008590, 1570212104, 1183902928, 793749284,
  399330705, 0]

private def eVec130 : List Nat :=
[0, 3994417, 7985146, 11972147, 15955381, 19934809, 23910392, 27882092, 31849869, 35813685,
  39773502, 43729280, 47680981, 51628567, 55572000, 59511241, 63446252, 67376995, 71303432, 75225525,
  79143237, 83056529, 86965364, 90869705, 94769513, 98664752, 102555383, 106441371, 110322677, 114199264,
  118071096, 121938136, 125800346, 129657691, 133510132, 137357635, 141200161, 145037676, 148870142, 152697523,
  156519784, 160336888, 164148798, 167955480, 171756898, 175553015, 179343796, 183129206, 186909209, 190683770,
  194452853, 198216424, 201974447, 205726887, 209473710, 213214881, 216950364, 220680125, 224404131, 228122346,
  231834735, 235541266, 239241903, 242936612, 246625361, 250308113, 253984837, 257655498, 261320063, 264978498,
  268630770, 272276845, 275916690, 279550273, 283177560, 286798518, 290413115, 294021317, 297623093, 301218409,
  304807233, 308389533, 311965277, 315534432, 319096967, 322652850, 326202048, 329744530, 333280265, 336809221,
  340331366, 343846669, 347355099, 350856625, 354351216, 357838841, 361319469, 364793069, 368259611, 371719065,
  375171399, 378616584, 382054589, 385485385, 388908941, 392325227, 395734214, 399135872, 402530172, 405917084,
  409296578, 412668626, 416033198, 419390265, 422739798, 426081769, 429416149, 432742909, 436062021, 439373456,
  442677186, 445973183, 449261419, 452541865, 455814495, 459079279, 462336191, 465585204, 468826289, 472059419,
  475284567, 478501707, 481710811, 484911851, 488104803, 491289638, 494466330, 497634854, 500795181, 503947288,
  507091146, 510226731, 513354016, 516472976, 519583585, 522685818, 525779648, 528865052, 531942003, 535010476,
  538070447, 541121891, 544164783, 547199098, 550224812, 553241901, 556250339, 559250104, 562241171, 565223515,
  568197114, 571161944, 574117980, 577065200, 580003580, 582933096, 585853727, 588765448, 591668236, 594562070,
  597446926, 600322782, 603189616, 606047404, 608896125, 611735757, 614566278, 617387666, 620199899, 623002955,
  625796814, 628581453, 631356852, 634122989, 636879844, 639627395, 642365621, 645094503, 647814018, 650524148,
  653224872, 655916169, 658598019, 661270403, 663933300, 666586691, 669230557, 671864877, 674489633, 677104805,
  679710374, 682306321, 684892627, 687469274, 690036242, 692593514, 695141071, 697678894, 700206966, 702725268,
  705233782, 707732492, 710221378, 712700423, 715169611, 717628923, 720078343, 722517853, 724947437, 727367077,
  729776757, 732176461, 734566171, 736945872, 739315548, 741675181, 744024757, 746364259, 748693671, 751012979,
  753322166, 755621217, 757910117, 760188851, 762457404, 764715760, 766963906, 769201826, 771429506, 773646931,
  775854088, 778050962, 780237538, 782413805, 784579746, 786735349, 788880601, 791015487, 793139995, 795254111,
  797357822, 799451115, 801533979, 803606399, 805668363, 807719859, 809760875, 811791398, 813811417, 815820918,
  817819892, 819808325, 821786207, 823753525, 825710269, 827656427, 829591988, 831516942, 833431277, 835334983,
  837228049, 839110465, 840982220, 842843304, 844693708, 846533420, 848362431, 850180732, 851988313, 853785165,
  855571277, 857346642, 859111249, 860865089, 862608155, 864340437, 866061926, 867772615, 869472494, 871161555,
  872839791, 874507193, 876163754, 877809465, 879444320, 881068310, 882681428, 884283667, 885875020, 887455479,
  889025039, 890583691, 892131430, 893668249, 895194141, 896709101, 898213121, 899706197, 901188322, 902659490,
  904119696, 905568934, 907007199, 908434485, 909850787, 911256100, 912650420, 914033741, 915406058, 916767368,
  918117665, 919456946, 920785206, 922102440, 923408646, 924703819, 925987956, 927261052, 928523105, 929774110,
  931014065, 932242967, 933460813, 934667599, 935863323, 937047983, 938221575, 939384097, 940535548, 941675924,
  942805224, 943923447, 945030589, 946126649, 947211626, 948285519, 949348325, 950400045, 951440675, 952470217,
  953488668, 954496029, 955492298, 956477474, 957451559, 958414550, 959366449, 960307255, 961236967, 962155588,
  963063115, 963959551, 964844896, 965719150, 966582314, 967434389, 968275376, 969105277, 969924092, 970731823,
  971528471, 972314038, 973088526, 973851936, 974604271, 975345533, 976075723, 976794845, 977502900, 978199891,
  978885822, 979560693, 980224510, 980877274, 981518988, 982149657, 982769282, 983377869, 983975420, 984561939,
  985137430, 985701897, 986255343, 986797774, 987329194, 987849606, 988359015, 988857427, 989344845, 989821275,
  990286722, 990741190, 991184685, 991617212, 992038777, 992449385, 992849042, 993237753, 993615525, 993982363,
  994338274, 994683264, 995017339, 995340505, 995652770, 995954139, 996244619, 996524219, 996792943, 997050800,
  997297797, 997533940, 997759238, 997973698, 998177328, 998370135, 998552127, 998723312, 998883699, 999033294,
  999172108, 999300147, 999417421, 999523938, 999619707, 999704737, 999779035, 999842613, 999895478, 999937640,
  999969108, 999989891, 1000000000, 999999443, 999988231, 999966373, 999933879, 999890759, 999837024, 999772683,
  999697747, 999612226, 999516131, 999409472, 999292260, 999164506, 999026221, 998877415, 998718100, 998548288,
  998367988, 998177214, 997975975, 997764284, 997542153, 997309593, 997066616, 996813234, 996549460, 996275305,
  995990781, 995695902, 995390680, 995075126, 994749255, 994413079, 994066610, 993709862, 993342848, 992965581,
  992578075, 992180342, 991772397, 991354253, 990925924, 990487423, 990038766, 989579965, 989111034, 988631989,
  988142844, 987643612, 987134309, 986614950, 986085548, 985546119, 984996678, 984437240, 983867820, 983288433,
  982699095, 982099821, 981490627, 980871529, 980242541, 979603681, 978954963, 978296404, 977628021, 976949829,
  976261845, 975564084, 974856565, 974139302, 973412314, 972675616, 971929226, 971173160, 970407436, 969632070,
  968847081, 968052485, 967248299, 966434542, 965611230, 964778382, 963936015, 963084146, 962222795, 961351978,
  960471715, 959582022, 958682918, 957774422, 956856552, 955929326, 954992763, 954046882, 953091701, 952127238,
  951153514, 950170546, 949178353, 948176955, 947166371, 946146620, 945117721, 944079694, 943032557, 941976331,
  940911035, 939836687, 938753309, 937660920, 936559539, 935449187, 934329882, 933201646, 932064498, 930918458,
  929763547, 928599783, 927427189, 926245783, 925055587, 923856621, 922648905, 921432459, 920207304, 918973462,
  917730951, 916479794, 915220010, 913951621, 912674648, 911389111, 910095031, 908792429, 907481326, 906161744,
  904833702, 903497223, 902152328, 900799038, 899437373, 898067356, 896689007, 895302350, 893907405, 892504194,
  891092741, 889673066, 888245194, 886809145, 885364944, 883912612, 882452174, 880983651, 879507068, 878022448,
  876529814, 875029191, 873520600, 872004068, 870479617, 868947271, 867407056, 865858994, 864303110, 862739430,
  861167976, 859588775, 858001849, 856407226, 854804928, 853194982, 851577411, 849952242, 848319499, 846679207,
  845031392, 843376078, 841713293, 840043059, 838365404, 836680353, 834987931, 833288163, 831581077, 829866696,
  828145047, 826416156, 824680048, 822936750, 821186286, 819428684, 817663968, 815892165, 814113301, 812327402,
  810534494, 808734602, 806927753, 805113973, 803293287, 801465723, 799631305, 797790060, 795942015, 794087195,
  792225625, 790357334, 788482345, 786600686, 784712383, 782817461, 780915947, 779007866, 777093246, 775172111,
  773244487, 771310402, 769369880, 767422948, 765469631, 763509956, 761543949, 759571634, 757593039, 755608189,
  753617110, 751619827, 749616367, 747606755, 745591016, 743569177, 741541263, 739507299, 737467312, 735421326,
  733369368, 731311462, 729247634, 727177910, 725102314, 723020872, 720933610, 718840553, 716741724, 714637151,
  712526858, 710410869, 708289211, 706161907, 704028983, 701890463, 699746373, 697596737, 695441580, 693280926,
  691114800, 688943226, 686766230, 684583835, 682396065, 680202946, 678004501, 675800755, 673591732, 671377455,
  669157949, 666933238, 664703345, 662468295, 660228127, 657982881, 655732596, 653477309, 651217061, 648951889,
  646681830, 644406924, 642127206, 639842713, 637553484, 635259553, 632960957, 630657733, 628349915, 626037539,
  623720640, 621399253, 619073412, 616743152, 614408506, 612069509, 609726193, 607378593, 605026740, 602670668,
  600310410, 597945996, 595577460, 593204833, 590828147, 588447432, 586062720, 583674041, 581281427, 578884906,
  576484510, 574080268, 571672210, 569260364, 566844761, 564425429, 562002397, 559575693, 557145345, 554711382,
  552273831, 549832720, 547388077, 544939928, 542488300, 540033221, 537574716, 535112812, 532647536, 530178912,
  527706968, 525231728, 522753218, 520271463, 517786488, 515298317, 512806976, 510312489, 507814879, 505314171,
  502810389, 500303557, 497793697, 495280833, 492764989, 490246187, 487724450, 485199800, 482672260, 480141852,
  477608598, 475072521, 472533641, 469991981, 467447561, 464900404, 462350529, 459797958, 457242712, 454684812,
  452124276, 449561127, 446995384, 444427067, 441856196, 439282790, 436706869, 434128452, 431547559, 428964209,
  426378420, 423790211, 421199601, 418606608, 416011251, 413413547, 410813516, 408211174, 405606539, 402999630,
  400390464, 397779057, 395165428, 392549593, 389931570, 387311374, 384689024, 382064535, 379437924, 376809207,
  374178400, 371545520, 368910583, 366273603, 363634598, 360993582, 358350571, 355705581, 353058626, 350409722,
  347758883, 345106126, 342451464, 339796802, 337142140, 334487478, 331832816, 329178154, 326523492, 323868830,
  321214168, 318559506, 315904844, 313250182, 310595520, 307940858, 305286196, 302631534, 299976872, 297322210,
  294667548, 292012886, 289358224, 286703562, 284048900, 281394238, 278739576, 276084914, 273430252, 270775590,
  268120928, 265466266, 262811604, 260156942, 257502280, 254847618, 252192956, 249538294, 246883632, 244228970,
  241574308, 238919646, 236264984, 233610322, 230955660, 228300998, 225646336, 222991674, 220337012, 217682350,
  215027688, 212373026, 209718364, 207063702, 204409040, 201754378, 199099716, 196445054, 193790392, 191135730,
  188481068, 185826406, 183171744, 180517082, 177862420, 175207758, 172553095, 169898432, 167243769, 164589106,
  161934443, 159279780, 156625117, 153970454, 151315791, 148661128, 146006465, 143351802, 140697139, 138042476,
  135387813, 132733150, 130078487, 127423824, 124769161, 122114498, 119459835, 116805172, 114150509, 111495846,
  108841183, 106186520, 103531857, 100877194, 98222531, 95567868, 92913205, 90258542, 87603879, 84949216,
  82294553, 79639890, 76985227, 74330564, 71675901, 69021238, 66366575, 63711912, 61057249, 58402586,
  55747923, 53093260, 50438597, 47783934, 45129271, 42474608, 39819945, 37165282, 34510619, 31855956,
  29201293, 26546630, 23891967, 21237304, 18582641, 15927978, 13273315, 10618652, 7963989, 5309326,
  2654663, 0]

private def u130 : List Nat :=
[0, 349547565, 698375624, 1046484179, 1393873229, 1740542774, 2086492814, 2431723349, 2776234379, 3120025904,
  3463097924, 3805450439, 4147083449, 4487996954, 4828190954, 5167665450, 5506420441, 5844455927, 6181771908, 6518368384,
  6854245355, 7189402821, 7523840782, 7857559238, 8190558189, 8522837635, 8854397576, 9185238012, 9515358943, 9844760369,
  10173442289, 10501404704, 10828647614, 11155171019, 11480974919, 11806059314, 12130424204, 12454069588, 12776995467, 13099201841,
  13420688710, 13741456073, 14061503931, 14380832284, 14699441131, 15017330473, 15334500310, 15650950641, 15966681467, 16281692787,
  16595984602, 16909556912, 17222409716, 17534543015, 17845956808, 18156651096, 18466625878, 18775881155, 19084416926, 19392233192,
  19699329952, 20005707207, 20311364956, 20616303200, 20920521938, 21224021171, 21526800898, 21828861120, 22130201836, 22430823047,
  22730724752, 23029906952, 23328369647, 23626112836, 23923136520, 24219440698, 24515025371, 24809890539, 25104036202, 25397462359,
  25690169011, 25982156158, 26273423800, 26563971937, 26853800569, 27142909696, 27431299318, 27718969435, 28005920047, 28292151155,
  28577662757, 28862454855, 29146527448, 29429880536, 29712514120, 29994428199, 30275622774, 30556097844, 30835853410, 31114889471,
  31393206028, 31670803080, 31947680628, 32223838672, 32499277212, 32773996247, 33047995778, 33321275805, 33593836328, 33865677347,
  34136798862, 34407200873, 34676883380, 34945846383, 35214089881, 35481613875, 35748418365, 36014503351, 36279868833, 36544514811,
  36808441285, 37071648255, 37334135721, 37595903682, 37856952139, 38117281092, 38376890541, 38635780485, 38893950925, 39151401860,
  39408133291, 39664145217, 39919437639, 40174010556, 40427863968, 40680997875, 40933412277, 41185107174, 41436082566, 41686338453,
  41935874834, 42184691710, 42432789081, 42680166946, 42926825305, 43172764159, 43417983507, 43662483349, 43906263685, 44149324515,
  44391665838, 44633287655, 44874189966, 45114372770, 45353836067, 45592579858, 45830604142, 46067908919, 46304494189, 46540359952,
  46775506208, 47009932957, 47243640198, 47476627932, 47708896159, 47940444878, 48171274090, 48401383794, 48630773991, 48859444680,
  49087395862, 49314627536, 49541139703, 49766932362, 49992005514, 50216359158, 50439993295, 50662907925, 50885103047, 51106578662,
  51327334770, 51547371371, 51766688465, 51985286052, 52203164133, 52420322707, 52636761775, 52852481337, 53067481393, 53281761943,
  53495322987, 53708164526, 53920286560, 54131689089, 54342372113, 54552335632, 54761579648, 54970104159, 55177909166, 55384994670,
  55591360671, 55797007169, 56001934164, 56206141656, 56409629646, 56612398134, 56814447121, 57015776606, 57216386590, 57416277073,
  57615448055, 57813899537, 58011631519, 58208644001, 58404936983, 58600510465, 58795364447, 58989498930, 59182913913, 59375609397,
  59567585382, 59758841868, 59949378855, 60139196343, 60328294332, 60516672822, 60704331812, 60891271303, 61077491295, 61262991787,
  61447772780, 61631834273, 61815176266, 61997798759, 62179701751, 62360885243, 62541349234, 62721093723, 62900118711, 63078424197,
  63256010180, 63432876660, 63609023637, 63784451111, 63959159080, 64133147545, 64306416505, 64478965959, 64650795907, 64821906349,
  64992297284, 65161968711, 65330920630, 65499153040, 65666665941, 65833459332, 65999533213, 66164887583, 66329522441, 66493437787,
  66656633621, 66819109941, 66980866748, 67141904041, 67302221819, 67461820082, 67620698829, 67778858061, 67936297776, 68093017974,
  68249018655, 68404299819, 68558861465, 68712703593, 68865826203, 69018229294, 69169912867, 69320876921, 69471121456, 69620646472,
  69769451970, 69917537949, 70064904409, 70211551351, 70357478774, 70502686679, 70647175067, 70790943937, 70933993290, 71076323127,
  71217933448, 71358824254, 71498995545, 71638447322, 71777179586, 71915192337, 72052485577, 72189059306, 72324913525, 72460048236,
  72594463439, 72728159136, 72861135328, 72993392016, 73124929201, 73255746885, 73385845068, 73515223753, 73643882941, 73771822633,
  73899042831, 74025543536, 74151324750, 74276386474, 74400728710, 74524351459, 74647254723, 74769438504, 74890902803, 75011647621,
  75131672960, 75250978822, 75369565207, 75487432117, 75604579554, 75721007518, 75836716010, 75951705032, 76065974584, 76179524666,
  76292355279, 76404466424, 76515858101, 76626530309, 76736483049, 76845716321, 76954230124, 77062024457, 77169099320, 77275454711,
  77381090630, 77486007075, 77590204045, 77693681538, 77796439553, 77898478087, 77999797139, 78100396706, 78200276786, 78299437377,
  78397878476, 78495600081, 78592602188, 78688884795, 78784447899, 78879291497, 78973415586, 79066820163, 79159505224, 79251470766,
  79342716786, 79433243281, 79523050247, 79612137681, 79700505580, 79788153941, 79875082760, 79961292034, 80046781760, 80131551935,
  80215602556, 80298933620, 80381545125, 80463437067, 80544609445, 80625062255, 80704795496, 80783809165, 80862103260, 80939677780,
  81016532723, 81092668087, 81168083872, 81242780076, 81316756699, 81390013740, 81462551198, 81534369074, 81605467367, 81675846078,
  81745505208, 81814444758, 81882664729, 81950165122, 82016945939, 82083007182, 82148348853, 82212970955, 82276873490, 82340056462,
  82402519874, 82464263730, 82525288033, 82585592788, 82645178000, 82704043673, 82762189812, 82819616423, 82876323511, 82932311082,
  82987579142, 83042127697, 83095956754, 83149066319, 83201456399, 83253127002, 83304078134, 83354309804, 83403822018, 83452614785,
  83500688112, 83548042007, 83594676478, 83640591533, 83685787181, 83730263429, 83774020286, 83817057759, 83859375857, 83900974587,
  83941853957, 83982013975, 84021454648, 84060175983, 84098177987, 84135460666, 84172024027, 84207868076, 84242992818, 84277398258,
  84311084400, 84344051248, 84376298806, 84407827075, 84438636058, 84468725755, 84498096166, 84526747290, 84554679125, 84581891668,
  84608384914, 84634158858, 84659213493, 84683548809, 84707164797, 84730061444, 84752238737, 84773696661, 84794435200, 84814454335,
  84833754049, 84852334321, 84870195132, 84887336460, 84903758285, 84919460584, 84934443335, 84948706516, 84962250104, 84975074077,
  84987178412, 84998563087, 85009228081, 85019173371, 85028398937, 85036904758, 85044690814, 85051757086, 85058103555, 85063730203,
  85068637014, 85072823971, 85076291059, 85079038265, 85081065575, 85082372977, 85082960461, 85082828017, 85081975637, 85080403314,
  85078111043, 85075098818, 85071366637, 85066914498, 85061742401, 85055850347, 85049238338, 85041906379, 85033854475, 85025082633,
  85015590862, 85005379172, 84994447575, 84982796083, 84970424712, 84957333478, 84943522398, 84928991491, 84913740778, 84897770281,
  84881080023, 84863670029, 84845540324, 84826690936, 84807121893, 84786833224, 84765824960, 84744097132, 84721649773, 84698482917,
  84674596598, 84649990851, 84624665712, 84598621219, 84571857408, 84544374318, 84516171988, 84487250456, 84457609762, 84427249945,
  84396171046, 84364373104, 84331856159, 84298620251, 84264665419, 84229991703, 84194599142, 84158487774, 84121657638, 84084108770,
  84045841206, 84006854982, 83967150131, 83926726687, 83885584681, 83843724143, 83801145102, 83757847584, 83713831613, 83669097212,
  83623644401, 83577473198, 83530583618, 83482975673, 83434649372, 83385604721, 83335841723, 83285360377, 83234160677, 83182242615,
  83129606178, 83076251348, 83022178102, 82967386412, 82911876246, 82855647564, 82798700322, 82741034468, 82682649945, 82623546688,
  82563724625, 82503183676, 82441923752, 82379944757, 82317246584, 82253829118, 82189692232, 82124835788, 82059259638, 81992963621,
  81925947562, 81858211272, 81789754547, 81720577167, 81650678894, 81580059507, 81508718804, 81436656601, 81363872729, 81290367036,
  81216139385, 81141189661, 81065517757, 80989123583, 80912007063, 80834168135, 80755606750, 80676322873, 80596316482, 80515587567,
  80434136130, 80351962184, 80269065755, 80185446879, 80101105602, 80016041981, 79930256082, 79843747982, 79756517765, 79668565525,
  79579891364, 79490495392, 79400377726, 79309538492, 79217977821, 79125695851, 79032692727, 78938968599, 78844523624, 78749357962,
  78653471779, 78556865245, 78459538534, 78361491824, 78262725297, 78163239143, 78063033563, 77962108761, 77860464941, 77758102309,
  77655021071, 77551221434, 77446703603, 77341467783, 77235514184, 77128843014, 77021454479, 76913348782, 76804526125, 76694986705,
  76584730716, 76473758350, 76362069794, 76249665231, 76136544840, 76022708793, 75908157259, 75792890400, 75676908373, 75560211327,
  75442799408, 75324672755, 75205831499, 75086275763, 74966005660, 74845021294, 74723322761, 74600910146, 74477783523, 74353942954,
  74229388491, 74104120175, 73978138033, 73851442079, 73724032314, 73595908726, 73467071289, 73337519960, 73207254682, 73076275381,
  72944581965, 72812174325, 72679052333, 72545215845, 72410664694, 72275398695, 72139417640, 72002721300, 71865309423, 71727181734,
  71588337933, 71448777694, 71308500665, 71167506467, 71025794691, 70883364900, 70740216625, 70596349366, 70451762590, 70306455727,
  70160428171, 70013679277, 69866208361, 69718014695, 69569097509, 69419455985, 69269089258, 69117996411, 68966176474, 68813628417,
  68660351152, 68506343525, 68351604313, 68196132220, 68039925872, 67882983810, 67725304482, 67566886238, 67407727316, 67247825834,
  67087179776, 66925786973, 66763645079, 66600751541, 66437108481, 66272718067, 66107582348, 65941703209, 65775082583, 65607722366,
  65439625137, 65270792115, 65101225125, 64930925958, 64759896365, 64588138061, 64415652723, 64242441991, 64068507468, 63893850674,
  63718473137, 63542376346, 63365561755, 63188030778, 63009784792, 62830825087, 62651152965, 62470769688, 62289676481, 62107874529,
  61925364929, 61742148789, 61558227178, 61373601126, 61188271623, 61002239620, 60815506028, 60628071716, 60439937462, 60251104055,
  60061572243, 59871342735, 59680416195, 59488793248, 59296475151, 59103463677, 58909759190, 58715362126, 58520272762, 58324491330,
  58128018135, 57930853318, 57732996974, 57534449883, 57335212041, 57135283396, 56934663848, 56733353249, 56531351401, 56328658056,
  56125273048, 55921196026, 55716426587, 55510964274, 55304808715, 55097959344, 54890415540, 54682176767, 54473242288, 54263611749,
  54053284438, 53842259432, 53630535746, 53418112330, 53204988070, 52991161945, 52776632706, 52561399032, 52345459533, 52128812746,
  51911457305, 51693391594, 51474613917, 51255122498, 51034915743, 50813991844, 50592348505, 50369983760, 50146895454, 49923081163,
  49698538681, 49473265355, 49247258826, 49020516181, 48793034692, 48564811430, 48335843329, 48106127225, 47875659790, 47644437527,
  47412456820, 47179713899, 46946204834, 46711925543, 46476871728, 46241039091, 46004422944, 45767018387, 45528820303, 45289823337,
  45050021882, 44809410069, 44567981738, 44325730427, 44082649345, 43838731434, 43593969138, 43348354482, 43101879039, 42854533880,
  42606309524, 42357195883, 42107182189, 41856256944, 41604407730, 41351621140, 41097882624, 40843176286, 40587484639, 40330788242,
  40073065251, 39814290755, 39554435057, 39294103711, 39033304639, 38772024462, 38510244195, 38247971781, 37985204338, 37722032562,
  37458282152, 37194033395, 36929283278, 36664028749, 36398266712, 36131994030, 35865207520, 35597903957, 35330074165, 35061720732,
  34792840290, 34523429421, 34253484658, 33983002482, 33711973130, 33440399175, 33168276936, 32895602687, 32622372620, 32348576412,
  32074216623, 31799289289, 31523790355, 31247715712, 30971061185, 30693822530, 30415995431, 30137568575, 29858544434, 29578918470,
  29298686064, 29017842516, 28736383045, 28454390557, 28171933430, 27888830326, 27605090857, 27320694744, 27035636486, 26749925871,
  26463541811, 26176478513, 25888825093, 25600480359, 25311438130, 25021692130, 24731235921, 24440062948, 24148166534, 23855556976,
  23562210111, 23268118818, 22973275781, 22677691555, 22381340459, 22084214704, 21786324998, 21487644403, 21188222112, 20888011266,
  20586983609, 20285130136, 19982441569, 19678908412, 19374541775, 19069310747, 18763205046, 18456214132, 18148327124, 17839555334,
  17529864748, 17219243509, 16907679429, 16595194250, 16281758822, 15967307762, 15651881618, 15335453918, 15017987547, 14699508364,
  14379956209, 14059366506, 13737664860, 13414872472, 13090960550, 12765908271, 12439699725, 12112310639, 11783715536, 11453895519,
  11122826953, 10790485338, 10456846950, 10121879478, 9785578886, 9447889843, 9108780520, 8768217359, 8426164626, 8082584126,
  7737436079, 7390676930, 7042261254, 6692139712, 6340270858, 5986582828, 5631013824, 5273496817, 4913958285, 4552317539,
  4188486154, 3822365568, 3453850221, 3082809018, 2709100994, 2332564047, 1953008591, 1570212105, 1183902929, 793749285,
  399330706, 0]

private def c169_out : List Nat :=
[0, 327998344, 655360753, 982086945, 1308176639, 1633629554, 1958445410, 2282623928, 2606164828, 2929067833,
  3251332666, 3572959050, 3893946709, 4214295368, 4534004753, 4853074589, 5171504604, 5489294525, 5806444080, 6122952999,
  6438821010, 6754047845, 7068633234, 7382576909, 7695878602, 8008538047, 8320554977, 8631929126, 8942660230, 9252748025,
  9562192247, 9870992634, 10179148923, 10486660853, 10793528163, 11099750593, 11405327884, 11710259778, 12014546016, 12318186341,
  12621180496, 12923528226, 13225229275, 13526283389, 13826690314, 14126449797, 14425561586, 14724025428, 15021841073, 15319008270,
  15615526769, 15911396322, 16206616680, 16501187595, 16795108820, 17088380109, 17381001217, 17672971898, 17964291909, 18254961005,
  18544978944, 18834345483, 19123060381, 19411123397, 19698534291, 19985292824, 20271398756, 20556851849, 20841651866, 21125798570,
  21409291725, 21692131096, 21974316447, 22255847545, 22536724156, 22816946047, 23096512986, 23375424742, 23653681084, 23931281781,
  24208226605, 24484515326, 24760147717, 25035123549, 25309442597, 25583104633, 25856109433, 26128456771, 26400146424, 26671178167,
  26941551778, 27211267035, 27480323716, 27748721600, 28016460467, 28283540097, 28549960271, 28815720771, 29080821379, 29345261877,
  29609042050, 29872161681, 30134620556, 30396418459, 30657555177, 30918030496, 31177844204, 31436996089, 31695485939, 31953313543,
  32210478691, 32466981174, 32722820783, 32977997309, 33232510545, 33486360283, 33739546317, 33992068441, 34243926450, 34495120139,
  34745649304, 34995513742, 35244713250, 35493247625, 35741116667, 35988320174, 36234857945, 36480729781, 36725935483, 36970474852,
  37214347690, 37457553800, 37700092985, 37941965049, 38183169797, 38423707033, 38663576563, 38902778194, 39141311732, 39379176985,
  39616373760, 39852901867, 40088761114, 40323951312, 40558472271, 40792323802, 41025505717, 41258017828, 41489859947, 41721031889,
  41951533467, 42181364496, 42410524791, 42639014168, 42866832443, 43093979434, 43320454958, 43546258834, 43771390880, 43995850915,
  44219638760, 44442754235, 44665197162, 44886967362, 45108064658, 45328488872, 45548239829, 45767317352, 45985721266, 46203451397,
  46420507570, 46636889613, 46852597352, 47067630615, 47281989230, 47495673026, 47708681833, 47921015481, 48132673800, 48343656622,
  48553963778, 48763595101, 48972550424, 49180829580, 49388432404, 49595358730, 49801608393, 50007181230, 50212077076, 50416295769,
  50619837146, 50822701046, 51024887307, 51226395768, 51427226269, 51627378650, 51826852752, 52025648417, 52223765486, 52421203802,
  52617963208, 52814043548, 53009444665, 53204166404, 53398208610, 53591571128, 53784253805, 53976256487, 54167579021, 54358221255,
  54548183036, 54737464213, 54926064635, 55113984151, 55301222611, 55487779865, 55673655764, 55858850159, 56043362901, 56227193842,
  56410342835, 56592809733, 56774594388, 56955696654, 57136116386, 57315853438, 57494907664, 57673278920, 57850967062, 58027971946,
  58204293429, 58379931367, 58554885618, 58729156040, 58902742491, 59075644830, 59247862916, 59419396609, 59590245769, 59760410256,
  59929889931, 60098684656, 60266794292, 60434218702, 60600957748, 60767011294, 60932379203, 61097061340, 61261057569, 61424367755,
  61586991763, 61748929460, 61910180712, 62070745387, 62230623352, 62389814474, 62548318623, 62706135667, 62863265476, 63019707920,
  63175462870, 63330530197, 63484909772, 63638601468, 63791605157, 63943920712, 64095548008, 64246486918, 64396737317, 64546299081,
  64695172086, 64843356208, 64990851325, 65137657314, 65283774053, 65429201421, 65573939297, 65717987561, 65861346094, 66004014776,
  66145993489, 66287282115, 66427880537, 66567788638, 66707006302, 66845533413, 66983369856, 67120515517, 67256970282, 67392734037,
  67527806669, 67662188066, 67795878116, 67928876708, 68061183732, 68192799077, 68323722633, 68453954292, 68583493944, 68712341482,
  68840496798, 68967959785, 69094730336, 69220808345, 69346193706, 69470886314, 69594886064, 69718192852, 69840806574, 69962727126,
  70083954405, 70204488308, 70324328733, 70443475577, 70561928739, 70679688118, 70796753612, 70913125121, 71028802544, 71143785780,
  71258074729, 71371669292, 71484569369, 71596774860, 71708285665, 71819101685, 71929222821, 72038648973, 72147380042, 72255415929,
  72362756534, 72469401758, 72575351501, 72680605663, 72785164144, 72889026843, 72992193660, 73094664494, 73196439243, 73297517804,
  73397900076, 73497585956, 73596575340, 73694868126, 73792464211, 73889363492, 73985565865, 74081071227, 74175879476, 74269990508,
  74363404221, 74456120513, 74548139281, 74639460424, 74730083840, 74820009428, 74909237088, 74997766720, 75085598224, 75172731501,
  75259166453, 75344902983, 75429940993, 75514280387, 75597921069, 75680862944, 75763105918, 75844649898, 75925494791, 76005640506,
  76085086952, 76163834038, 76241881676, 76319229777, 76395878254, 76471827020, 76547075990, 76621625080, 76695474206, 76768623286,
  76841072238, 76912820981, 76983869436, 77054217525, 77123865170, 77192812295, 77261058824, 77328604683, 77395449799, 77461594099,
  77527037512, 77591779968, 77655821398, 77719161733, 77781800906, 77843738850, 77904975500, 77965510792, 78025344661, 78084477045,
  78142907882, 78200637111, 78257664672, 78313990505, 78369614551, 78424536752, 78478757051, 78532275391, 78585091717, 78637205973,
  78688618104, 78739328055, 78789335773, 78838641205, 78887244298, 78935144999, 78982343256, 79028839018, 79074632232, 79119722847,
  79164110812, 79207796075, 79250778585, 79293058291, 79334635142, 79375509086, 79415680071, 79455148045, 79493912956, 79531974751,
  79569333376, 79605988778, 79641940902, 79677189693, 79711735095, 79745577051, 79778715503, 79811150392, 79842881657, 79873909237,
  79904233069, 79933853089, 79962769230, 79990981425, 80018489604, 80045293695, 80071393624, 80096789316, 80121480692, 80145467670,
  80168750167, 80191328097, 80213201369, 80234369890, 80254833564, 80274592290, 80293645964, 80311994478, 80329637718, 80346575567,
  80362807902, 80378334595, 80393155513, 80407270515, 80420679454, 80433382177, 80445378522, 80456668319, 80467251411, 80477127656,
  80486296928, 80494759113, 80502514110, 80509561829, 80515902192, 80521535132, 80526460594, 80530678535, 80534188920, 80536991728,
  80539086946, 80540474573, 80541154618, 80541127098, 80540392042, 80538949487, 80536799480, 80533942078, 80530377345, 80526105355,
  80521126190, 80515439941, 80509046708, 80501946600, 80494139732, 80485626228, 80476406219, 80466479844, 80455847248, 80444508584,
  80432464010, 80419713693, 80406257804, 80392096522, 80377230032, 80361658524, 80345382195, 80328401246, 80310715886, 80292326328,
  80273232789, 80253435493, 80232934666, 80211730544, 80189823364, 80167213367, 80143900798, 80119885906, 80095168945, 80069750172,
  80043629847, 80016808233, 79989285598, 79961062212, 79932138347, 79902514279, 79872190285, 79841166646, 79809443645, 79777021566,
  79743900696, 79710081323, 79675563736, 79640348227, 79604435087, 79567824610, 79530517091, 79492512824, 79453812105, 79414415229,
  79374322493, 79333534193, 79292050626, 79249872087, 79206998871, 79163431273, 79119169588, 79074214111, 79028565144, 78982222985,
  78935187931, 78887460278, 78839040318, 78789928342, 78740124637, 78689629488, 78638443180, 78586565995, 78533998210, 78480740100,
  78426791935, 78372153981, 78316826500, 78260809750, 78204103984, 78146709450, 78088626390, 78029855044, 77970395644, 77910248416,
  77849413583, 77787891359, 77725681955, 77662785576, 77599202420, 77534932677, 77469976531, 77404334156, 77338005721, 77270991386,
  77203291302, 77134905611, 77065834447, 76996077934, 76925636188, 76854509314, 76782697407, 76710200552, 76637018824, 76563152286,
  76488600990, 76413364976, 76337444271, 76260838890, 76183548834, 76105574093, 76026914640, 75947570436, 75867541426, 75786827541,
  75705428694, 75623344784, 75540575691, 75457121279, 75372981393, 75288155859, 75202644484, 75116447055, 75029563339, 74941993080,
  74853736000, 74764791797, 74675160145, 74584840692, 74493833059, 74402136839, 74309751597, 74216676867, 74122912150, 74028456915,
  73933310594, 73837472583, 73740942238, 73643718873, 73545801757, 73447190112, 73347883110, 73247879868, 73147179445, 73045780835,
  72943682963, 72840884677, 72737384741, 72633181822, 72528274477, 72422661130, 72316343654, 72209324265, 72101605326, 71993188628,
  71884075941, 71774268988, 71663769496, 71552579172, 71440699700, 71328132744, 71214879921, 71100942852, 70986323137, 70871022355,
  70755042065, 70638383776, 70521048950, 70403039082, 70284355699, 70165000199, 70044973931, 69924278332, 69802914792, 69680884706,
  69558189590, 69434830739, 69310809398, 69186126820, 69060784294, 68934783029, 68808124213, 68680809012, 68552838571, 68424214012,
  68294936467, 68165007045, 68034426804, 67903196778, 67771318012, 67638791529, 67505618391, 67371799576, 67237335943, 67102228394,
  66966477807, 66830085593, 66693052123, 66555378240, 66417064765, 66278112495, 66138522205, 65998294647, 65857430549, 65715930616,
  65573795494, 65431025841, 65287622291, 65143585453, 64998915914, 64853614235, 64707680917, 64561116472, 64413921388, 64266096128,
  64117641129, 63968556765, 63818843423, 63668501464, 63517531223, 63365933008, 63213707101, 63060853758, 62907373206, 62753265606,
  62598531130, 62443169924, 62287182106, 62130567764, 61973326958, 61815460238, 61656968556, 61497851784, 61338109853, 61177742573,
  61016749724, 60855131144, 60692886547, 60530015616, 60366518561, 60202394994, 60037644491, 59872266595, 59706260812, 59539626612,
  59372363431, 59204470766, 59035947976, 58866794381, 58697009262, 58526591966, 58355541693, 58183857600, 58011538914, 57838584705,
  57664994342, 57490766919, 57315901368, 57140396574, 56964251374, 56787464556, 56610034980, 56431961330, 56253242237, 56073876277,
  55893861972, 55713197917, 55531882516, 55349914110, 55167290980, 54984011545, 54800074059, 54615476402, 54430216704, 54244292951,
  54057702921, 53870444557, 53682515459, 53493913450, 53304635926, 53114680423, 52924044322, 52732724895, 52540719337, 52348024716,
  52154637965, 51960555923, 51765775309, 51570292716, 51374104615, 51177207308, 50979597094, 50781269967, 50582221754, 50382448110,
  50181944503, 49980706200, 49778728262, 49576005521, 49372532569, 49168303737, 48963313145, 48757554522, 48551021265, 48343706415,
  48135602617, 47926702081, 47716996537, 47506477180, 47295134630, 47082958784, 46869938760, 46656062779, 46441318001, 46225690339,
  46009164169, 45791721974, 45573343811, 45354005643, 45134277934, 44914220523, 44693860656, 44473103912, 44251948488, 44030388295,
  43808425758, 43586059018, 43363286195, 43140105388, 42916510290, 42692503352, 42468082613, 42243246092, 42017991787, 41792313152,
  41566203558, 41339670047, 41112719746, 40885332044, 40657500082, 40429240407, 40200546128, 39971419784, 39741883064, 39511900193,
  39281464027, 39050577058, 38819246713, 38587460787, 38355216850, 38122512434, 37889345061, 37655712211, 37421616439, 37187055195,
  36952020726, 36716510376, 36480526733, 36244067109, 36007139423, 35769730294, 35531820734, 35293418683, 35054521256, 34815219147,
  34575338052, 34334958254, 34094076738, 33852690449, 33610796288, 33368391114, 33125471742, 32882034943, 32638071538, 32393584112,
  32148569293, 31903023660, 31656943743, 31410326018, 31163160719, 30915450416, 30667191423, 30418380011, 30169012367, 29919078166,
  29668579963, 29417513789, 29165875585, 28913661238, 28660866568, 28407487327, 28153519195, 27898950853, 27643784769, 27388016400,
  27131641122, 26874654230, 26617050937, 26358914144, 26100312224, 25841063833, 25581178577, 25320636171, 25059431110, 24797573174,
  24535041269, 24271829594, 24008027261, 23743533069, 23478340831, 23212444264, 22945836923, 22678512245, 22410463545, 22141701112,
  21872200776, 21601955407, 21330957680, 21059218140, 20786711099, 20513428757, 20239381813, 19964543319, 19688962457, 19412592358,
  19135404755, 18857390632, 18578540699, 18298845447, 18018315974, 17736921356, 17454651298, 17171495245, 16887442303, 16602503768,
  16316645610, 16029855957, 15742122603, 15453467273, 15163860799, 14873237778, 14581638739, 14289037189, 13995395991, 13700740982,
  13405011978, 13108244378, 12810363760, 12511391298, 12211298171, 11910063526, 11607671421, 11304097548, 10999316393, 10693309022,
  10386051759, 10077520061, 9767690157, 9456529688, 9144034563, 8830149396, 8514842296, 8198079639, 7879825619, 7560041964,
  7238688808, 6915722504, 6591097524, 6264764417, 5936681610, 5606777099, 5274988928, 4941249889, 4605486256, 4267617103,
  3927553729, 3585197247, 3240441707, 2893155536, 2543197172, 2190403746, 1834584648, 1475515926, 1112923770, 746472820,
  375735448, 0]

private def c170_out : List Nat :=
[0, 295289447, 589976143, 884060041, 1177541095, 1470419257, 1762694481, 2054366720, 2345435928, 2635902058,
  2925765064, 3215024899, 3503681518, 3791734875, 4079184923, 4366031617, 4652274912, 4937914761, 5222951120, 5507383943,
  5791213185, 6074438801, 6357060746, 6639078975, 6920493444, 7201304108, 7481510923, 7761113844, 8040112827, 8318507829,
  8596298805, 8873485712, 9150068505, 9426047142, 9701421579, 9976191773, 10250357680, 10523919258, 10796876464, 11069229255,
  11340977588, 11612121422, 11882660713, 12152595420, 12421925501, 12690650914, 12958771617, 13226287568, 13493198727, 13759505051,
  14025206500, 14290303033, 14554794609, 14818681187, 15081962727, 15344639188, 15606710530, 15868176713, 16129037697, 16389293443,
  16648943911, 16907989061, 17166428854, 17424263251, 17681492213, 17938115701, 18194133677, 18449546102, 18704352938, 18958554147,
  19212149691, 19465139532, 19717523632, 19969301954, 20220474461, 20471041115, 20721001880, 20970356719, 21219105595, 21467248472,
  21714785314, 21961716084, 22208040747, 22453759267, 22698871608, 22943377735, 23187277613, 23430571206, 23673258480, 23915339400,
  24156813932, 24397682041, 24637943693, 24877598854, 25116647491, 25355089570, 25592925057, 25830153919, 26066776123, 26302791635,
  26538200423, 26773002455, 27007197698, 27240786120, 27473767688, 27706142371, 27937910137, 28169070954, 28399624791, 28629571616,
  28858911398, 29087644107, 29315769711, 29543288180, 29770199483, 29996503590, 30222200470, 30447290094, 30671772431, 30895647451,
  31118915125, 31341575423, 31563628316, 31785073774, 32005911768, 32226142269, 32445765248, 32664780676, 32883188524, 33100988763,
  33318181364, 33534766299, 33750743540, 33966113057, 34180874823, 34395028809, 34608574987, 34821513329, 35033843807, 35245566393,
  35456681059, 35667187777, 35877086519, 36086377258, 36295059966, 36503134615, 36710601178, 36917459628, 37123709937, 37329352078,
  37534386024, 37738811747, 37942629221, 38145838418, 38348439312, 38550431876, 38751816084, 38952591909, 39152759324, 39352318303,
  39551268820, 39749610849, 39947344363, 40144469337, 40340985745, 40536893561, 40732192760, 40926883316, 41120965204, 41314438399,
  41507302876, 41699558610, 41891205576, 42082243750, 42272673107, 42462493623, 42651705275, 42840308038, 43028301888, 43215686802,
  43402462757, 43588629729, 43774187695, 43959136633, 44143476520, 44327207333, 44510329051, 44692841651, 44874745112, 45056039412,
  45236724530, 45416800444, 45596267134, 45775124580, 45953372760, 46131011655, 46308041245, 46484461510, 46660272430, 46835473987,
  47010066162, 47184048936, 47357422290, 47530186207, 47702340668, 47873885656, 48044821154, 48215147145, 48384863612, 48553970538,
  48722467907, 48890355704, 49057633913, 49224302518, 49390361505, 49555810858, 49720650564, 49884880608, 50048500976, 50211511655,
  50373912631, 50535703892, 50696885425, 50857457217, 51017419256, 51176771531, 51335514030, 51493646742, 51651169657, 51808082763,
  51964386050, 52120079509, 52275163129, 52429636901, 52583500816, 52736754866, 52889399041, 53041433334, 53192857736, 53343672240,
  53493876838, 53643471523, 53792456288, 53940831126, 54088596031, 54235750996, 54382296016, 54528231085, 54673556197, 54818271347,
  54962376530, 55105871741, 55248756976, 55391032230, 55532697498, 55673752777, 55814198062, 55954033350, 56093258637, 56231873919,
  56369879193, 56507274456, 56644059704, 56780234935, 56915800145, 57050755331, 57185100490, 57318835620, 57451960717, 57584475779,
  57716380802, 57847675784, 57978360721, 58108435611, 58237900450, 58366755235, 58494999963, 58622634630, 58749659233, 58876073767,
  59001878228, 59127072613, 59251656916, 59375631132, 59498995257, 59621749284, 59743893208, 59865427022, 59986350720, 60106664294,
  60226367736, 60345461038, 60463944191, 60581817185, 60699080010, 60815732655, 60931775108, 61047207357, 61162029388, 61276241188,
  61389842744, 61502834040, 61615215063, 61726985797, 61838146227, 61948696338, 62058636115, 62167965541, 62276684602, 62384793281,
  62492291563, 62599179433, 62705456875, 62811123873, 62916180413, 63020626480, 63124462059, 63227687136, 63330301696, 63432305726,
  63533699213, 63634482144, 63734654506, 63834216288, 63933167478, 64031508065, 64129238039, 64226357389, 64322866107, 64418764184,
  64514051612, 64608728383, 64702794491, 64796249930, 64889094694, 64981328779, 65072952181, 65163964897, 65254366925, 65344158263,
  65433338910, 65521908866, 65609868132, 65697216710, 65783954602, 65870081811, 65955598342, 66040504199, 66124799389, 66208483918,
  66291557793, 66374021023, 66455873617, 66537115585, 66617746938, 66697767688, 66777177847, 66855977429, 66934166448, 67011744920,
  67088712860, 67165070286, 67240817215, 67315953665, 67390479656, 67464395208, 67537700343, 67610395081, 67682479445, 67753953459,
  67824817146, 67895070532, 67964713641, 68033746500, 68102169136, 68169981576, 68237183849, 68303775983, 68369758008, 68435129954,
  68499891852, 68564043734, 68627585631, 68690517576, 68752839603, 68814551745, 68875654036, 68936146510, 68996029203, 69055302150,
  69113965386, 69172018948, 69229462872, 69286297195, 69342521954, 69398137185, 69453142926, 69507539214, 69561326087, 69614503582,
  69667071737, 69719030589, 69770380175, 69821120532, 69871251698, 69920773709, 69969686602, 70017990414, 70065685180, 70112770935,
  70159247715, 70205115554, 70250374487, 70295024546, 70339065765, 70382498175, 70425321808, 70467536693, 70509142861, 70550140339,
  70590529155, 70630309335, 70669480904, 70708043886, 70745998304, 70783344178, 70820081528, 70856210372, 70891730726, 70926642605,
  70960946021, 70994640986, 71027727508, 71060205594, 71092075248, 71123336473, 71153989268, 71184033631, 71213469556, 71242297036,
  71270516059, 71298126611, 71325128675, 71351522231, 71377307255, 71402483720, 71427051594, 71451010842, 71474361426, 71497103302,
  71519236422, 71540760734, 71561676180, 71581982698, 71601680220, 71620768673, 71639247978, 71657118049, 71674378794, 71691030114,
  71707071903, 71722504047, 71737326424, 71751538902, 71765141341, 71778133610, 71790515586, 71802287158, 71813448227, 71823998702,
  71833938501, 71843267550, 71851985783, 71860093142, 71867589576, 71874475043, 71880749508, 71886412942, 71891465325, 71895906642,
  71899736886, 71902956057, 71905564161, 71907561209, 71908947221, 71909722221, 71909886238, 71909439309, 71908381475, 71906712784,
  71904433289, 71901543049, 71898042128, 71893930594, 71889208520, 71883875984, 71877933069, 71871379860, 71864216448, 71856442928,
  71848059398, 71839065960, 71829462720, 71819249787, 71808427274, 71796995297, 71784953975, 71772303430, 71759043788, 71745175176,
  71730697723, 71715611565, 71699916837, 71683613676, 71666702221, 71649182613, 71631054994, 71612319510, 71592976306, 71573025530,
  71552467331, 71531301858, 71509529262, 71487149694, 71464163307, 71440570254, 71416370688, 71391564763, 71366152632, 71340134449,
  71313510368, 71286280542, 71258445123, 71230004265, 71200958119, 71171306836, 71141050566, 71110189458, 71078723660, 71046653318,
  71013978577, 70980699580, 70946816469, 70912329383, 70877238459, 70841543836, 70805245655, 70768344054, 70730839169, 70692731132,
  70654020071, 70614706111, 70574789374, 70534269976, 70493148034, 70451423660, 70409096961, 70366168039, 70322636992, 70278503912,
  70233768886, 70188431995, 70142493317, 70095952922, 70048810874, 70001067232, 69952722049, 69903775370, 69854227236, 69804077678,
  69753326725, 69701974396, 69650020705, 69597465656, 69544309246, 69490551464, 69436192290, 69381231695, 69325669642, 69269506083,
  69212740962, 69155374213, 69097405760, 69038835516, 68979663384, 68919889256, 68859513014, 68798534527, 68736953653, 68674770236,
  68611984109, 68548595091, 68484602988, 68420007593, 68354808683, 68289006021, 68222599355, 68155588418, 68087972927, 68019752581,
  67950927063, 67881496037, 67811459150, 67740816029, 67669566282, 67597709497, 67525245240, 67452173057, 67378492470, 67304202977,
  67229304052, 67153795143, 67077675672, 67000945032, 66923602587, 66845647672, 66767079589, 66687897607, 66608100959, 66527688841,
  66446660410, 66365014781, 66282751025, 66199868167, 66116365180, 66032240983, 65947494438, 65862124344, 65776129429, 65689508347,
  65602259667, 65514381862, 65425873298, 65336732208, 65246960031, 65156558188, 65065528444, 64973872713, 64881592343, 64788688663,
  64695162958, 64601016521, 64506250626, 64410866527, 64314865461, 64218248621, 64121017206, 64023172397, 63924715356, 63825647228,
  63725969111, 63625682058, 63524787157, 63423285532, 63321178179, 63218466048, 63115150181, 63011231572, 62906711226, 62801590268,
  62695869607, 62589550104, 62482632629, 62375118092, 62267007326, 62158301143, 62049000337, 61939105683, 61828617936, 61717537861,
  61605866205, 61493603664, 61380750915, 61267308645, 61153277522, 61038658256, 60923451476, 60807657693, 60691277464, 60574311324,
  60456760339, 60338624544, 60219904445, 60100600528, 59980713258, 59860243079, 59739190414, 59617555664, 59495339210, 59372541376,
  59249162499, 59125202895, 59000662858, 58875542659, 58749842547, 58623562713, 58496703360, 58369264671, 58241246803, 58112649891,
  57983474009, 57853719245, 57723385663, 57592473303, 57460982180, 57328912286, 57196263586, 57063036020, 56929229464, 56794843807,
  56659878912, 56524334617, 56388210732, 56251507041, 56114223816, 55976361731, 55837920387, 55698899446, 55559298451, 55419116917,
  55278354418, 55137010407, 54995084305, 54852576063, 54709485035, 54565810543, 54421551876, 54276708290, 54131279005, 53985263208,
  53838660151, 53691468947, 53543688674, 53395318371, 53246357145, 53096803957, 52946657729, 52795917452, 52644581964, 52492650400,
  52340121623, 52186994337, 52033267201, 51878938827, 51724007780, 51568472697, 51412332042, 51255584228, 51098227615, 50940260508,
  50781681289, 50622488149, 50462679219, 50302252571, 50141206415, 49979538801, 49817247404, 49654330153, 49490784831, 49326609018,
  49161800459, 48996356558, 48830274943, 48663552819, 48496187530, 48328176268, 48159516117, 47990204086, 47820237058, 47649611784,
  47478324924, 47306373016, 47133752476, 46960459601, 46786490519, 46611841356, 46436507936, 46260485920, 46083770797, 45906357871,
  45728242248, 45549418830, 45369882291, 45189627069, 45008647344, 44826937086, 44644489875, 44461298967, 44277357260, 44092657261,
  43907191046, 43720950214, 43533925833, 43346108401, 43157487696, 42968052724, 42777791599, 42586691382, 42394737893, 42201915426,
  42008206394, 41813590797, 41618044568, 41422110538, 41225786967, 41029133694, 40832177965, 40634825358, 40437074071, 40238918015,
  40040359616, 39841397014, 39642028328, 39442251659, 39242060698, 39041457897, 38840441296, 38639008912, 38437158744, 38234884247,
  38032178790, 37829049417, 37625503254, 37421519689, 37217091864, 37012236327, 36806946186, 36601223979, 36395091397, 36188512664,
  35981480636, 35773997805, 35566071598, 35357689810, 35148850011, 34939549733, 34729786498, 34519557786, 34308866151, 34097709045,
  33886078714, 33673972502, 33461392997, 33248337510, 33034813962, 32820808970, 32606303548, 32391305634, 32175812345, 31959914373,
  31743437415, 31526461755, 31308984377, 31091002225, 30872512202, 30653511166, 30433995932, 30213963271, 29993404004, 29772320715,
  29550710033, 29328568538, 29105892758, 28882679170, 28658918009, 28434611843, 28209756987, 27984349712, 27758386206, 27531856142,
  27304762076, 27077100040, 26848865973, 26620055763, 26390665230, 26160690127, 25930126133, 25698961928, 25467199981, 25234835749,
  25001864609, 24768281855, 24534082700, 24299350045, 24064152263, 23828308009, 23591826891, 23354688623, 23116887699, 22878433900,
  22639306132, 22399498595, 22159100399, 21918010345, 21676222245, 21433729816, 21190526613, 20946606073, 20701961510, 20456603215,
  20210507016, 19963665784, 19716072194, 19467736792, 19218633889, 18968755685, 18718112878, 18466678521, 18214501797, 17961535835,
  17707752370, 17453142384, 17197696588, 16941405474, 16684280139, 16426289658, 16167423737, 15907671822, 15647023017, 15385488619,
  15123034598, 14859649082, 14595319866, 14330068674, 14063866337, 13796647454, 13528452553, 13259255141, 12989018081, 12717767210,
  12445442343, 12172078880, 11897602399, 11622034074, 11345345085, 11067514577, 10788526609, 10508356873, 10226979856, 9944376622,
  9660523496, 9375395935, 9088970169, 8801213837, 8512122850, 8221641820, 7929738857, 7636380337, 7341530454, 7045150936,
  6747201918, 6447639752, 6146418910, 5843489940, 5538811270, 5232310897, 4923926863, 4613591962, 4301232466, 3986767451,
  3670108215, 3351155871, 3029804468, 2705922435, 2379368209, 2049978920, 1717563960, 1381899375, 1042711357, 699664545,
  352331311, 0]

private def c171_out : List Nat :=
[0, 290646727, 580697355, 870151870, 1159010256, 1447272499, 1734938584, 2022008496, 2308482220, 2594359742,
  2879641046, 3164326119, 3448414945, 3731907510, 4014803799, 4297103798, 4578807492, 4859914866, 5140425906, 5420340598,
  5699658927, 5978380879, 6256506440, 6534035595, 6810968330, 7087304631, 7363044484, 7638187874, 7912734787, 8186685210,
  8460039128, 8732796527, 9004957394, 9276521714, 9547489474, 9817860659, 10087635256, 10356813252, 10625394632, 10893379383,
  11160767492, 11427558945, 11693753728, 11959351828, 12224353232, 12488757926, 12752565897, 13015777132, 13278391617, 13540409340,
  13801830288, 14062654447, 14322881805, 14582512349, 14841546066, 15099982943, 15357822968, 15615066128, 15871712410, 16127761802,
  16383214291, 16638069866, 16892328513, 17145990221, 17399054978, 17651522771, 17903393588, 18154667418, 18405344248, 18655424067,
  18904906863, 19153792624, 19402081339, 19649772996, 19896867584, 20143365091, 20389265506, 20634568818, 20879275016, 21123384088,
  21366896024, 21609810812, 21852128442, 22093848903, 22334972184, 22575498275, 22815427165, 23054758843, 23293493299, 23531630523,
  23769170504, 24006113232, 24242458697, 24478206889, 24713357798, 24947911413, 25181867725, 25415226724, 25647988401, 25880152745,
  26111719747, 26342689398, 26573061688, 26802836607, 27032014146, 27260594296, 27488577047, 27715962390, 27942750316, 28168940815,
  28394533879, 28619529498, 28843927663, 29067728365, 29290931596, 29513537346, 29735545606, 29956956367, 30177769621, 30397985358,
  30617603569, 30836624246, 31055047379, 31272872960, 31490100980, 31706731429, 31922764299, 32138199581, 32353037265, 32567277343,
  32780919805, 32993964642, 33206411845, 33418261405, 33629513313, 33840167559, 34050224134, 34259683029, 34468544234, 34676807740,
  34884473538, 35091541618, 35298011971, 35503884587, 35709159456, 35913836569, 36117915916, 36321397488, 36524281275, 36726567267,
  36928255455, 37129345829, 37329838379, 37529733096, 37729029970, 37927728991, 38125830149, 38323333435, 38520238839, 38716546352,
  38912255963, 39107367663, 39301881443, 39495797292, 39689115201, 39881835161, 40073957162, 40265481195, 40456407250, 40646735318,
  40836465389, 41025597454, 41214131504, 41402067530, 41589405523, 41776145473, 41962287372, 42147831211, 42332776981, 42517124673,
  42700874279, 42884025791, 43066579199, 43248534496, 43429891673, 43610650723, 43790811637, 43970374408, 44149339027, 44327705488,
  44505473782, 44682643903, 44859215843, 45035189595, 45210565152, 45385342507, 45559521654, 45733102586, 45906085297, 46078469780,
  46250256030, 46421444041, 46592033807, 46762025322, 46931418581, 47100213579, 47268410311, 47436008772, 47603008958, 47769410864,
  47935214485, 48100419818, 48265026858, 48429035602, 48592446046, 48755258187, 48917472021, 49079087546, 49240104759, 49400523657,
  49560344237, 49719566498, 49878190437, 50036216052, 50193643342, 50350472305, 50506702940, 50662335245, 50817369220, 50971804863,
  51125642175, 51278881154, 51431521801, 51583564115, 51735008096, 51885853745, 52036101062, 52185750047, 52334800701, 52483253025,
  52631107019, 52778362685, 52925020024, 53071079037, 53216539726, 53361402092, 53505666137, 53649331863, 53792399271, 53934868363,
  54076739142, 54218011609, 54358685767, 54498761617, 54638239162, 54777118404, 54915399345, 55053081987, 55190166333, 55326652385,
  55462540145, 55597829615, 55732520797, 55866613693, 56000108304, 56133004633, 56265302681, 56397002450, 56528103942, 56658607157,
  56788512097, 56917818762, 57046527153, 57174637270, 57302149113, 57429062682, 57555377977, 57681094996, 57806213739, 57930734203,
  58054656387, 58177980288, 58300705904, 58422833230, 58544362263, 58665292998, 58785625430, 58905359553, 59024495361, 59143032846,
  59260972000, 59378312815, 59495055280, 59611199386, 59726745121, 59841692473, 59956041430, 60069791980, 60182944109, 60295497805,
  60407453053, 60518809839, 60629568149, 60739727968, 60849289281, 60958252074, 61066616332, 61174382040, 61281549183, 61388117746,
  61494087714, 61599459073, 61704231808, 61808405905, 61911981349, 62014958127, 62117336225, 62219115629, 62320296327, 62420878306,
  62520861553, 62620246057, 62719031806, 62817218789, 62914806996, 63011796417, 63108187042, 63203978862, 63299171869, 63393766055,
  63487761413, 63581157936, 63673955617, 63766154452, 63857754436, 63948755564, 64039157833, 64128961241, 64218165785, 64306771464,
  64394778277, 64482186224, 64568995307, 64655205526, 64740816884, 64825829384, 64910243029, 64994057824, 65077273774, 65159890885,
  65241909164, 65323328618, 65404149255, 65484371085, 65563994117, 65643018361, 65721443828, 65799270531, 65876498482, 65953127694,
  66029158181, 66104589958, 66179423041, 66253657445, 66327293187, 66400330285, 66472768757, 66544608621, 66615849897, 66686492604,
  66756536764, 66825982397, 66894829525, 66963078171, 67030728357, 67097780106, 67164233443, 67230088392, 67295344978, 67360003227,
  67424063164, 67487524815, 67550388208, 67612653369, 67674320326, 67735389106, 67795859738, 67855732250, 67915006670, 67973683027,
  68031761350, 68089241668, 68146124010, 68202408406, 68258094884, 68313183474, 68367674204, 68421567104, 68474862202, 68527559528,
  68579659109, 68631160974, 68682065151, 68732371668, 68782080551, 68831191828, 68879705524, 68927621666, 68974940278, 69021661385,
  69067785011, 69113311179, 69158239911, 69202571228, 69246305151, 69289441699, 69331980891, 69373922743, 69415267272, 69456014492,
  69496164417, 69535717059, 69574672429, 69613030535, 69650791385, 69687954985, 69724521338, 69760490447, 69795862311, 69830636928,
  69864814295, 69898394404, 69931377247, 69963762813, 69995551087, 70026742054, 70057335694, 70087331984, 70116730900, 70145532413,
  70173736491, 70201343100, 70228352200, 70254763749, 70280577700, 70305794003, 70330412603, 70354433441, 70377856453, 70400681571,
  70422908720, 70444537821, 70465568790, 70486001535, 70505835960, 70525071962, 70543709430, 70561748247, 70579188287, 70596029417,
  70612271495, 70627914369, 70642957896, 70657401943, 70671246384, 70684491105, 70697136003, 70709180983, 70720625959, 70731470851,
  70741715588, 70751360107, 70760404350, 70768848269, 70776691821, 70783934971, 70790577690, 70796619956, 70802061754, 70806903075,
  70811143915, 70814784278, 70817824172, 70820263611, 70822102616, 70823341211, 70823979428, 70824017302, 70823454876, 70822292196,
  70820529315, 70818166288, 70815203175, 70811640042, 70807476957, 70802713994, 70797351229, 70791388743, 70784826620, 70777664948,
  70769903818, 70761543324, 70752583564, 70743024638, 70732866651, 70722109709, 70710753921, 70698799398, 70686246253, 70673094605,
  70659344573, 70644996276, 70630049836, 70614505377, 70598363025, 70581622906, 70564285148, 70546349881, 70527817236, 70508687344,
  70488960337, 70468636348, 70447715511, 70426197960, 70404083828, 70381373251, 70358066363, 70334163298, 70309664190, 70284569173,
  70258878380, 70232591943, 70205709995, 70178232666, 70150160086, 70121492384, 70092229688, 70062372123, 70031919813, 70000872881,
  69969231448, 69936995633, 69904165551, 69870741321, 69836723062, 69802110892, 69766904925, 69731105272, 69694712040, 69657725333,
  69620145250, 69581971888, 69543205341, 69503845699, 69463893049, 69423347470, 69382209039, 69340477827, 69298153899, 69255237315,
  69211728130, 69167626394, 69122932149, 69077645432, 69031766275, 68985294701, 68938230729, 68890574370, 68842325630, 68793484508,
  68744050995, 68694025074, 68643406721, 68592195903, 68540392579, 68487996699, 68435008205, 68381427028, 68327253090, 68272486304,
  68217126573, 68161173790, 68104627837, 68047488585, 67989755895, 67931429616, 67872509585, 67812995626, 67752887551, 67692185160,
  67630888238, 67568996558, 67506509878, 67443427941, 67379750476, 67315477196, 67250607798, 67185141963, 67119079354, 67052419617,
  66985162380, 66917307252, 66848853822, 66779801659, 66710150313, 66639899311, 66569048158, 66497596335, 66425543299, 66352888481,
  66279631287, 66205771093, 66131307248, 66056239071, 65980565848, 65904286834, 65827401247, 65749908269, 65671807043, 65593096671,
  65513776211, 65433844674, 65353301023, 65272144165, 65190372952, 65107986172, 65024982544, 64941360713, 64857119241, 64772256594,
  64686771133, 64600661086, 64513927849, 64426572798, 64338597291, 64250003029, 64160791861, 64070965074, 63980523937, 63889469675,
  63797803521, 63705526689, 63612640376, 63519145761, 63425043978, 63330336169, 63235023458, 63139106951, 63042587736, 62945466856,
  62847745310, 62749424131, 62650504388, 62550987024, 62450872936, 62350163112, 62248858494, 62146960034, 62044468805, 61941385664,
  61837711422, 61733446899, 61628592955, 61523150372, 61417119914, 61310502326, 61203298334, 61095508645, 60987133978, 60878175031,
  60768632454, 60658506876, 60547798940, 60436509267, 60324638522, 60212187288, 60099156033, 59985545269, 59871355488, 59756587709,
  59641241927, 59525318605, 59408818187, 59291741096, 59174087734, 59055858482, 58937053702, 58817673733, 58697718859, 58577189378,
  58456085566, 58334407677, 58212155945, 58089330580, 57965931734, 57841959574, 57717414243, 57592295864, 57466604534, 57340340291,
  57213503187, 57086093251, 56958110487, 56829554876, 56700426374, 56570724913, 56440450400, 56309602676, 56178181597, 56046186994,
  55913618673, 55780476411, 55646759960, 55512469558, 55377605842, 55242168383, 55106156813, 54969570646, 54832409367, 54694672521,
  54556359533, 54417469796, 54278003230, 54137959161, 53997336885, 53856135664, 53714354728, 53571993271, 53429050454, 53285525504,
  53141417509, 52996725522, 52851448558, 52705585700, 52559135887, 52412098016, 52264471056, 52116253822, 51967445425, 51818044706,
  51668050349, 51517460992, 51366275226, 51214491596, 51062108720, 50909125043, 50755538959, 50601348809, 50446552881, 50291149538,
  50135136955, 49978513247, 49821276470, 49663424816, 49504956320, 49345868644, 49186159701, 49025827262, 48864868893, 48703282325,
  48541064952, 48378214389, 48214727830, 48050602609, 47885835908, 47720424802, 47554366291, 47387657250, 47220294423, 47052274463,
  46883593903, 46714249153, 46544236506, 46373552087, 46202192019, 46030152124, 45857428062, 45684015323, 45509909212, 45335104839,
  45159597109, 44983380702, 44806450062, 44628799377, 44450422625, 44271313399, 44091464967, 43910870244, 43729521753, 43547411590,
  43364531378, 43180872209, 42996424610, 42811178392, 42625122598, 42438245384, 42250533859, 42061973899, 41872549860, 41682244229,
  41491037095, 41298904502, 41106385839, 40913479375, 40720183370, 40526557663, 40332629500, 40138304460, 39943580740, 39748452251,
  39552921418, 39356986382, 39160645263, 38963896160, 38766732766, 38569157532, 38371168497, 38172763680, 37973941079, 37774694148,
  37575016258, 37374914451, 37174395854, 36973439856, 36772039598, 36570211627, 36367949052, 36165254412, 35962149396, 35758598229,
  35554593767, 35350138502, 35145239861, 34939885639, 34734073406, 34527800694, 34321065025, 34113863879, 33906199811, 33698070271,
  33489467506, 33280388860, 33070836921, 32860809001, 32650313019, 32439335594, 32227857738, 32015887391, 31803421668, 31590551263,
  31377101872, 31163153778, 30948703966, 30733749381, 30518286924, 30302313454, 30085825786, 29868820691, 29651288990, 29433233268,
  29214650153, 28995536224, 28775888011, 28555701990, 28334968395, 28113689796, 27891862507, 27669482799, 27446546859, 27223044362,
  26998977863, 26774343393, 26549136893, 26323354250, 26096991284, 25870043747, 25642507319, 25414370681, 25185636301, 24956299636,
  24726356062, 24495800874, 24264629285, 24032924196, 23800753980, 23567937293, 23334483741, 23100373039, 22865599682, 22630173450,
  22394073248, 22157293277, 21919922648, 21681860160, 21443099626, 21203634763, 20963459126, 20722566152, 20480949156, 20238618427,
  19995549795, 19751736130, 19507170106, 19261862270, 19015786933, 18768936295, 18521321055, 18272914265, 18023765107, 17773826712,
  17523070813, 17271488394, 17019070165, 16765806617, 16511708848, 16256745934, 16000907580, 15744183231, 15486561993, 15228055162,
  14968628708, 14708270759, 14446969109, 14184745483, 13921570713, 13657379396, 13392212061, 13126042215, 12858832721, 12590609416,
  12321312116, 12050976220, 11779527306, 11506986548, 11233325125, 10958522184, 10682561782, 10405419613, 10127070162, 9847494494,
  9566668935, 9284568941, 9001170741, 8716441976, 8430378555, 8142925092, 7854049696, 7563718743, 7271896427, 6978544476,
  6683623024, 6387088424, 6088895148, 5788993745, 5487342642, 5183869835, 4878513368, 4571206033, 4261874104, 3950436655,
  3636804985, 3320880207, 3002556371, 2681701904, 2358175244, 2031813522, 1702426128, 1369789110, 1033628658, 693609412,
  349303744, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 971 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 841 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118075248 118990560 1000000 tailC_130_1024 841 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 772520148509 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    772520148509 * 915312 ^ 300 ≤ 3 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 3 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 971, (runPrimalTours 971 130 1024 300 (gsInitList180 971)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 971) (b := 130) (epsP := 1024) (s_sub_b := 841) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118075248) (bp := 118990560) (p := 915312) (q := 1000000)
    (D := 1000000000) (A := 772520148509) (B := 3) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 971 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 802) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 971 170 44000 14 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 801) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 971 171 44000 9 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 800) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 971 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 971 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 289178089 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 971 W14_D_FIN W14_EPS_172 (runCone 971 w14OuterCone c171_out) = 289178089 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 289178089 D24 (55313028 * 55313028) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 971 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 971 971 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 971 971 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 971, (gsSchedUQ24_180 971 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 971 w14OuterStages = (runPrimalTours 971 171 W14_EPS_172 9 (runPrimalTours 971 170 W14_EPS_172 14 (runPrimalTours 971 169 W14_EPS_172 3 (runPrimalTours 971 130 W14_EPS_PRE 300 (gsInitList180 971))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 971 w14OuterStages = (runPrimalTours 971 171 44000 9 (runPrimalTours 971 170 44000 14 (runPrimalTours 971 169 44000 3 (runPrimalTours 971 130 1024 300 (gsInitList180 971))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 971, (runPrimalTours 971 169 44000 3 (runPrimalTours 971 130 1024 300 (gsInitList180 971))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 971, (runPrimalTours 971 170 44000 14 (runPrimalTours 971 169 44000 3 (runPrimalTours 971 130 1024 300 (gsInitList180 971)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 14 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 9 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 971 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 971) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 971) (le_refl 971)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 971) (le_refl 971)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 289178089 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 971 W14_D_FIN W14_EPS_172
            (runCone 971 w14OuterCone (gsSchedUQ24_180 971 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 971 W14_D_FIN W14_EPS_172 (runCone 971 w14OuterCone c171_out) := hmono_n
      _ = 289178089 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((289178089 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((55313028 * 55313028 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
