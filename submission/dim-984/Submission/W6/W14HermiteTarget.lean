import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 984` Hermite Multiplier (`gamma = 62263213 / 10000 = 6226.321300`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x3 -> 170x15 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `293149659` (`gamma_exact = 6226.319367 <= 6226.321300`).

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
def W14_GAMMA_NUM : Nat := 62263213
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 3 W14_EPS_172
  , .primal 170 15 W14_EPS_172
  , .primal 171 8 W14_EPS_172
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
[0, 2482947904, 4960844032, 7433688384, 9901480960, 12364221760, 14821910784, 17274548032, 19722133504, 22164667200,
  24602149120, 27034579264, 29461957632, 31884284224, 34301559040, 36713782080, 39120953344, 41523072832, 43920140544, 46312156480,
  48699120640, 51081033024, 53457893632, 55829702464, 58196459520, 60558164800, 62914818304, 65266420032, 67612969984, 69954468160,
  72290914560, 74622309184, 76948652032, 79269943104, 81586182400, 83897369920, 86203505664, 88504589632, 90800621824, 93091602240,
  95377530880, 97658407744, 99934232832, 102205006144, 104470727680, 106731397440, 108987015424, 111237581632, 113483096064, 115723558720,
  117958969600, 120189328704, 122414636032, 124634891584, 126850095360, 129060247360, 131265347584, 133465396032, 135660392704, 137850337600,
  140035230720, 142215072064, 144389861632, 146559599424, 148724285440, 150883919680, 153038502144, 155188032832, 157332511744, 159471938880,
  161606314240, 163735637824, 165859909632, 167979129664, 170093297920, 172202414400, 174306479104, 176405492032, 178499453184, 180588362560,
  182672220160, 184751025984, 186824780032, 188893482304, 190957132800, 193015731520, 195069278464, 197117773632, 199161217024, 201199608640,
  203232948480, 205261236544, 207284472832, 209302657344, 211315790080, 213323871040, 215326900224, 217324877632, 219317803264, 221305677120,
  223288499200, 225266269504, 227238988032, 229206654784, 231169269760, 233126832960, 235079344384, 237026804032, 238969211904, 240906568000,
  242838872320, 244766124864, 246688325632, 248605474624, 250517571840, 252424617280, 254326610944, 256223552832, 258115442944, 260002281280,
  261884067840, 263760802624, 265632485632, 267499116864, 269360696320, 271217224000, 273068699904, 274915124032, 276756496384, 278592816960,
  280424085760, 282250302784, 284071468032, 285887581504, 287698643200, 289504653120, 291305611264, 293101517632, 294892372224, 296678175040,
  298458926080, 300234625344, 302005272832, 303770868544, 305531412480, 307286904640, 309037345024, 310782733632, 312523070464, 314258355520,
  315988588800, 317713770304, 319433900032, 321148977984, 322859004160, 324563978560, 326263901184, 327958772032, 329648591104, 331333358400,
  333013073920, 334687737664, 336357349632, 338021909824, 339681418240, 341335874880, 342985279744, 344629632832, 346268934144, 347903183680,
  349532381440, 351156527424, 352775621632, 354389664064, 355998654720, 357602593600, 359201480704, 360795316032, 362384099584, 363967831360,
  365546511360, 367120139584, 368688716032, 370252240704, 371810713600, 373364134720, 374912504064, 376455821632, 377994087424, 379527301440,
  381055463680, 382578574144, 384096632832, 385609639744, 387117594880, 388620498240, 390118349824, 391611149632, 393098897664, 394581593920,
  396059238400, 397531831104, 398999372032, 400461861184, 401919298560, 403371684160, 404819017984, 406261300032, 407698530304, 409130708800,
  410557835520, 411979910464, 413396933632, 414808905024, 416215824640, 417617692480, 419014508544, 420406272832, 421792985344, 423174646080,
  424551255040, 425922812224, 427289317632, 428650771264, 430007173120, 431358523200, 432704821504, 434046068032, 435382262784, 436713405760,
  438039496960, 439360536384, 440676524032, 441987459904, 443293344000, 444594176320, 445889956864, 447180685632, 448466362624, 449746987840,
  451022561280, 452293082944, 453558552832, 454818970944, 456074337280, 457324651840, 458569914624, 459810125632, 461045284864, 462275392320,
  463500448000, 464720451904, 465935404032, 467145304384, 468350152960, 469549949760, 470744694784, 471934388032, 473119029504, 474298619200,
  475473157120, 476642643264, 477807077632, 478966460224, 480120791040, 481270070080, 482414297344, 483553472832, 484687596544, 485816668480,
  486940688640, 488059657024, 489173573632, 490282438464, 491386251520, 492485012800, 493578722304, 494667380032, 495750985984, 496829540160,
  497903042560, 498971493184, 500034892032, 501093239104, 502146534400, 503194777920, 504237969664, 505276109632, 506309197824, 507337234240,
  508360218880, 509378151744, 510391032832, 511398862144, 512401639680, 513399365440, 514392039424, 515379661632, 516362232064, 517339750720,
  518312217600, 519279632704, 520241996032, 521199307584, 522151567360, 523098775360, 524040931584, 524978036032, 525910088704, 526837089600,
  527759038720, 528675936064, 529587781632, 530494575424, 531396317440, 532293007680, 533184646144, 534071232832, 534952767744, 535829250880,
  536700682240, 537567061824, 538428389632, 539284665664, 540135889920, 540982062400, 541823183104, 542659252032, 543490269184, 544316234560,
  545137148160, 545953009984, 546763820032, 547569578304, 548370284800, 549165939520, 549956542464, 550742093632, 551522593024, 552298040640,
  553068436480, 553833780544, 554594072832, 555349313344, 556099502080, 556844639040, 557584724224, 558319757632, 559049739264, 559774669120,
  560494547200, 561209373504, 561919148032, 562623870784, 563323541760, 564018160960, 564707728384, 565392244032, 566071707904, 566746120000,
  567415480320, 568079788864, 568739045632, 569393250624, 570042403840, 570686505280, 571325554944, 571959552832, 572588498944, 573212393280,
  573831235840, 574445026624, 575053765632, 575657452864, 576256088320, 576849672000, 577438203904, 578021684032, 578600112384, 579173488960,
  579741813760, 580305086784, 580863308032, 581416477504, 581964595200, 582507661120, 583045675264, 583578637632, 584106548224, 584629407040,
  585147214080, 585659969344, 586167672832, 586670324544, 587167924480, 587660472640, 588147969024, 588630413632, 589107806464, 589580147520,
  590047436800, 590509674304, 590966860032, 591418993984, 591866076160, 592308106560, 592745085184, 593177012032, 593603887104, 594025710400,
  594442481920, 594854201664, 595260869632, 595662485824, 596059050240, 596450562880, 596837023744, 597218432832, 597594790144, 597966095680,
  598332349440, 598693551424, 599049701632, 599400800064, 599746846720, 600087841600, 600423784704, 600754676032, 601080515584, 601401303360,
  601717039360, 602027723584, 602333356032, 602633936704, 602929465600, 603219942720, 603505368064, 603785741632, 604061063424, 604331333440,
  604596551680, 604856718144, 605111832832, 605361895744, 605606906880, 605846866240, 606081773824, 606311629632, 606536433664, 606756185920,
  606970886400, 607180535104, 607385132032, 607584677184, 607779170560, 607968612160, 608153001984, 608332340032, 608506626304, 608675860800,
  608840043520, 608999174464, 609153253632, 609302281024, 609446256640, 609585180480, 609719052544, 609847872832, 609971641344, 610090358080,
  610204023040, 610312636224, 610416197632, 610514707264, 610608165120, 610696571200, 610779925504, 610858228032, 610931478784, 610999677760,
  611062824960, 611120920384, 611173964032, 611221955904, 611264896000, 611302784320, 611335620864, 611363405632, 611386138624, 611403819840,
  611416449280, 611424026944, 611426552832, 611424026944, 611416449280, 611403819840, 611386138624, 611363405632, 611335620864, 611302784320,
  611264896000, 611221955904, 611173964032, 611120920384, 611062824960, 610999677760, 610931478784, 610858228032, 610779925504, 610696571200,
  610608165120, 610514707264, 610416197632, 610312636224, 610204023040, 610090358080, 609971641344, 609847872832, 609719052544, 609585180480,
  609446256640, 609302281024, 609153253632, 608999174464, 608840043520, 608675860800, 608506626304, 608332340032, 608153001984, 607968612160,
  607779170560, 607584677184, 607385132032, 607180535104, 606970886400, 606756185920, 606536433664, 606311629632, 606081773824, 605846866240,
  605606906880, 605361895744, 605111832832, 604856718144, 604596551680, 604331333440, 604061063424, 603785741632, 603505368064, 603219942720,
  602929465600, 602633936704, 602333356032, 602027723584, 601717039360, 601401303360, 601080515584, 600754676032, 600423784704, 600087841600,
  599746846720, 599400800064, 599049701632, 598693551424, 598332349440, 597966095680, 597594790144, 597218432832, 596837023744, 596450562880,
  596059050240, 595662485824, 595260869632, 594854201664, 594442481920, 594025710400, 593603887104, 593177012032, 592745085184, 592308106560,
  591866076160, 591418993984, 590966860032, 590509674304, 590047436800, 589580147520, 589107806464, 588630413632, 588147969024, 587660472640,
  587167924480, 586670324544, 586167672832, 585659969344, 585147214080, 584629407040, 584106548224, 583578637632, 583045675264, 582507661120,
  581964595200, 581416477504, 580863308032, 580305086784, 579741813760, 579173488960, 578600112384, 578021684032, 577438203904, 576849672000,
  576256088320, 575657452864, 575053765632, 574445026624, 573831235840, 573212393280, 572588498944, 571959552832, 571325554944, 570686505280,
  570042403840, 569393250624, 568739045632, 568079788864, 567415480320, 566746120000, 566071707904, 565392244032, 564707728384, 564018160960,
  563323541760, 562623870784, 561919148032, 561209373504, 560494547200, 559774669120, 559049739264, 558319757632, 557584724224, 556844639040,
  556099502080, 555349313344, 554594072832, 553833780544, 553068436480, 552298040640, 551522593024, 550742093632, 549956542464, 549165939520,
  548370284800, 547569578304, 546763820032, 545953009984, 545137148160, 544316234560, 543490269184, 542659252032, 541823183104, 540982062400,
  540135889920, 539284665664, 538428389632, 537567061824, 536700682240, 535829250880, 534952767744, 534071232832, 533184646144, 532293007680,
  531396317440, 530494575424, 529587781632, 528675936064, 527759038720, 526837089600, 525910088704, 524978036032, 524040931584, 523098775360,
  522151567360, 521199307584, 520241996032, 519279632704, 518312217600, 517339750720, 516362232064, 515379661632, 514392039424, 513399365440,
  512401639680, 511398862144, 510391032832, 509378151744, 508360218880, 507337234240, 506309197824, 505276109632, 504237969664, 503194777920,
  502146534400, 501093239104, 500034892032, 498971493184, 497903042560, 496829540160, 495750985984, 494667380032, 493578722304, 492485012800,
  491386251520, 490282438464, 489173573632, 488059657024, 486940688640, 485816668480, 484687596544, 483553472832, 482414297344, 481270070080,
  480120791040, 478966460224, 477807077632, 476642643264, 475473157120, 474298619200, 473119029504, 471934388032, 470744694784, 469549949760,
  468350152960, 467145304384, 465935404032, 464720451904, 463500448000, 462275392320, 461045284864, 459810125632, 458569914624, 457324651840,
  456074337280, 454818970944, 453558552832, 452293082944, 451022561280, 449746987840, 448466362624, 447180685632, 445889956864, 444594176320,
  443293344000, 441987459904, 440676524032, 439360536384, 438039496960, 436713405760, 435382262784, 434046068032, 432704821504, 431358523200,
  430007173120, 428650771264, 427289317632, 425922812224, 424551255040, 423174646080, 421792985344, 420406272832, 419014508544, 417617692480,
  416215824640, 414808905024, 413396933632, 411979910464, 410557835520, 409130708800, 407698530304, 406261300032, 404819017984, 403371684160,
  401919298560, 400461861184, 398999372032, 397531831104, 396059238400, 394581593920, 393098897664, 391611149632, 390118349824, 388620498240,
  387117594880, 385609639744, 384096632832, 382578574144, 381055463680, 379527301440, 377994087424, 376455821632, 374912504064, 373364134720,
  371810713600, 370252240704, 368688716032, 367120139584, 365546511360, 363967831360, 362384099584, 360795316032, 359201480704, 357602593600,
  355998654720, 354389664064, 352775621632, 351156527424, 349532381440, 347903183680, 346268934144, 344629632832, 342985279744, 341335874880,
  339681418240, 338021909824, 336357349632, 334687737664, 333013073920, 331333358400, 329648591104, 327958772032, 326263901184, 324563978560,
  322859004160, 321148977984, 319433900032, 317713770304, 315988588800, 314258355520, 312523070464, 310782733632, 309037345024, 307286904640,
  305531412480, 303770868544, 302005272832, 300234625344, 298458926080, 296678175040, 294892372224, 293101517632, 291305611264, 289504653120,
  287698643200, 285887581504, 284071468032, 282250302784, 280424085760, 278592816960, 276756496384, 274915124032, 273068699904, 271217224000,
  269360696320, 267499116864, 265632485632, 263760802624, 261884067840, 260002281280, 258115442944, 256223552832, 254326610944, 252424617280,
  250517571840, 248605474624, 246688325632, 244766124864, 242838872320, 240906568000, 238969211904, 237026804032, 235079344384, 233126832960,
  231169269760, 229206654784, 227238988032, 225266269504, 223288499200, 221305677120, 219317803264, 217324877632, 215326900224, 213323871040,
  211315790080, 209302657344, 207284472832, 205261236544, 203232948480, 201199608640, 199161217024, 197117773632, 195069278464, 193015731520,
  190957132800, 188893482304, 186824780032, 184751025984, 182672220160, 180588362560, 178499453184, 176405492032, 174306479104, 172202414400,
  170093297920, 167979129664, 165859909632, 163735637824, 161606314240, 159471938880, 157332511744, 155188032832, 153038502144, 150883919680,
  148724285440, 146559599424, 144389861632, 142215072064, 140035230720, 137850337600, 135660392704, 133465396032, 131265347584, 129060247360,
  126850095360, 124634891584, 122414636032, 120189328704, 117958969600, 115723558720, 113483096064, 111237581632, 108987015424, 106731397440,
  104470727680, 102205006144, 99934232832, 97658407744, 95377530880, 93091602240, 90800621824, 88504589632, 86203505664, 83897369920,
  81586182400, 79269943104, 76948652032, 74622309184, 72290914560, 69954468160, 67612969984, 65266420032, 62914818304, 60558164800,
  58196459520, 55829702464, 53457893632, 51081033024, 48699120640, 46312156480, 43920140544, 41523072832, 39120953344, 36713782080,
  34301559040, 31884284224, 29461957632, 27034579264, 24602149120, 22164667200, 19722133504, 17274548032, 14821910784, 12364221760,
  9901480960, 7433688384, 4960844032, 2482947904, 0]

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
[0, 354216583, 707713661, 1060491234, 1412549302, 1763887865, 2114506923, 2464406476, 2813586524, 3162047067,
  3509788105, 3856809638, 4203111666, 4548694189, 4893557207, 5237700720, 5581124728, 5923829232, 6265814231, 6607079725,
  6947625714, 7287452198, 7626559177, 7964946651, 8302614620, 8639563084, 8975792043, 9311301497, 9646091447, 9980161892,
  10313512832, 10646144267, 10978056197, 11309248622, 11639721542, 11969474957, 12298508867, 12626823272, 12954418172, 13281293567,
  13607449457, 13932885842, 14257602721, 14581600095, 14904877964, 15227436328, 15549275187, 15870394541, 16190794390, 16510474733,
  16829435571, 17147676904, 17465198732, 17782001055, 18098083872, 18413447184, 18728090991, 19042015292, 19355220088, 19667705379,
  19979471164, 20290517444, 20600844218, 20910451487, 21219339251, 21527507509, 21834956262, 22141685509, 22447695251, 22752985487,
  23057556218, 23361407443, 23664539163, 23966951377, 24268644086, 24569617289, 24869870987, 25169405179, 25468219866, 25766315047,
  26063690723, 26360346893, 26656283558, 26951500717, 27245998371, 27539776520, 27832835163, 28125174301, 28416793933, 28707694060,
  28997874682, 29287335799, 29576077410, 29864099516, 30151402117, 30437985213, 30723848804, 31008992890, 31293417471, 31577122547,
  31860108118, 32142374184, 32423920745, 32704747801, 32984855353, 33264243400, 33542911942, 33820860980, 34098090513, 34374600542,
  34650391066, 34925462086, 35199813601, 35473445612, 35746358118, 36018551120, 36290024618, 36560778612, 36830813101, 37100128086,
  37368723567, 37636599544, 37903756017, 38170192986, 38435910451, 38700908412, 38965186869, 39228745821, 39491585269, 39753705213,
  40015105653, 40275786589, 40535748021, 40794989949, 41053512373, 41311315293, 41568398708, 41824762619, 42080407026, 42335331929,
  42589537327, 42843023221, 43095789610, 43347836495, 43599163875, 43849771750, 44099660121, 44348828987, 44597278348, 44845008204,
  45092018555, 45338309401, 45583880742, 45828732577, 46072864907, 46316277732, 46558971051, 46800944864, 47042199172, 47282733974,
  47522549270, 47761645060, 48000021344, 48237678121, 48474615392, 48710833156, 48946331414, 49181110165, 49415169410, 49648509148,
  49881129379, 50113030103, 50344211320, 50574673030, 50804415233, 51033437928, 51261741116, 51489324797, 51716188970, 51942333636,
  52167758794, 52392464445, 52616450588, 52839717224, 53062264352, 53284091973, 53505200086, 53725588692, 53945257790, 54164207381,
  54382437465, 54599948041, 54816739110, 55032810672, 55248162727, 55462795275, 55676708316, 55889901851, 56102375879, 56314130401,
  56525165417, 56735480927, 56945076931, 57153953429, 57362110422, 57569547910, 57776265893, 57982264371, 58187543344, 58392102813,
  58595942778, 58799063239, 59001464197, 59203145652, 59404107604, 59604350053, 59803872999, 60002676443, 60200760385, 60398124826,
  60594769765, 60790695203, 60985901140, 61180387576, 61374154512, 61567201948, 61759529884, 61951138320, 62142027256, 62332196692,
  62521646629, 62710377066, 62898388004, 63085679443, 63272251383, 63458103824, 63643236766, 63827650209, 64011344153, 64194318597,
  64376573542, 64558108988, 64738924934, 64919021381, 65098398328, 65277055775, 65454993722, 65632212168, 65808711114, 65984490559,
  66159550502, 66333890944, 66507511884, 66680413321, 66852595255, 67024057686, 67194800614, 67364824037, 67534127956, 67702712370,
  67870577278, 68037722680, 68204148576, 68369854965, 68534841846, 68699109219, 68862657083, 69025485438, 69187594283, 69348983618,
  69509653442, 69669603754, 69828834554, 69987345842, 70145137616, 70302209877, 70458562624, 70614195856, 70769109573, 70923303774,
  71076778459, 71229533628, 71381569280, 71532885415, 71683482033, 71833359133, 71982516715, 72130954779, 72278673324, 72425672351,
  72571951859, 72717511848, 72862352318, 73006473270, 73149874703, 73292556617, 73434519013, 73575761890, 73716285249, 73856089091,
  73995173415, 74133538222, 74271183513, 74408109288, 74544315548, 74679802293, 74814569524, 74948617242, 75081945447, 75214554141,
  75346443324, 75477612997, 75608063162, 75737793819, 75866804970, 75995096616, 76122668758, 76249521397, 76375654535, 76501068172,
  76625762311, 76749736953, 76872992099, 76995527751, 77117343910, 77238440578, 77358817756, 77478475446, 77597413649, 77715632367,
  77833131602, 77949911355, 78065971627, 78181312420, 78295933736, 78409835575, 78523017939, 78635480830, 78747224248, 78858248194,
  78968552670, 79078137676, 79187003212, 79295149279, 79402575878, 79509283009, 79615270671, 79720538865, 79825087591, 79928916848,
  80032026635, 80134416952, 80236087797, 80337039170, 80437271069, 80536783493, 80635576440, 80733649909, 80831003897, 80927638403,
  81023553424, 81118748958, 81213225003, 81306981556, 81400018615, 81492336176, 81583934237, 81674812795, 81764971847, 81854411390,
  81943131420, 82031131935, 82118412931, 82204974405, 82290816354, 82375938774, 82460341662, 82544025015, 82626988830, 82709233103,
  82790757831, 82871563011, 82951648640, 83031014715, 83109661233, 83187588192, 83264795588, 83341283420, 83417051684, 83492100379,
  83566429502, 83640039051, 83712929025, 83785099422, 83856550240, 83927281479, 83997293137, 84066585214, 84135157708, 84203010620,
  84270143950, 84336557697, 84402251862, 84467226446, 84531481450, 84595016874, 84657832721, 84719928992, 84781305689, 84841962814,
  84901900370, 84961118359, 85019616785, 85077395651, 85134454961, 85190794718, 85246414927, 85301315593, 85355496720, 85408958313,
  85461700378, 85513722920, 85565025945, 85615609459, 85665473468, 85714617979, 85763042998, 85810748532, 85857734589, 85904001175,
  85949548299, 85994375967, 86038484188, 86081872969, 86124542318, 86166492243, 86207722752, 86248233854, 86288025556, 86327097867,
  86365450794, 86403084346, 86439998530, 86476193354, 86511668826, 86546424953, 86580461742, 86613779200, 86646377333, 86678256148,
  86709415651, 86739855847, 86769576741, 86798578337, 86826860639, 86854423651, 86881267374, 86907391811, 86932796962, 86957482827,
  86981449405, 87004696694, 87027224691, 87049033391, 87070122789, 87090492877, 87110143647, 87129075089, 87147287190, 87164779937,
  87181553315, 87197607308, 87212941897, 87227557065, 87241452791, 87254629056, 87267085838, 87278823117, 87289840870, 87300139075,
  87309717710, 87318576752, 87326716179, 87334135968, 87340836097, 87346816545, 87352077289, 87356618309, 87360439584, 87363541094,
  87365922820, 87367584743, 87368526845, 87368749110, 87368251521, 87367034063, 87365096723, 87362439487, 87359062343, 87354965281,
  87350148291, 87344611365, 87338354496, 87331377679, 87323680908, 87315264181, 87306127496, 87296270853, 87285694253, 87274397698,
  87262381193, 87249644743, 87236188355, 87222012038, 87207115802, 87191499659, 87175163621, 87158107704, 87140331924, 87121836298,
  87102620845, 87082685586, 87062030543, 87040655739, 87018561199, 86995746948, 86972213014, 86947959425, 86922986210, 86897293400,
  86870881026, 86843749121, 86815897719, 86787326854, 86758036561, 86728026876, 86697297837, 86665849480, 86633681844, 86600794968,
  86567188890, 86532863650, 86497819287, 86462055842, 86425573354, 86388371863, 86350451409, 86311812031, 86272453769, 86232376662,
  86191580748, 86150066065, 86107832651, 86064880541, 86021209771, 85976820374, 85931712384, 85885885832, 85839340748, 85792077161,
  85744095097, 85695394580, 85645975633, 85595838276, 85544982527, 85493408401, 85441115910, 85388105063, 85334375866, 85279928322,
  85224762430, 85168878184, 85112275576, 85054954593, 84996915217, 84938157425, 84878681189, 84818486476, 84757573248, 84695941460,
  84633591060, 84570521991, 84506734188, 84442227579, 84377002084, 84311057614, 84244394073, 84177011354, 84108909342, 84040087910,
  83970546920, 83900286224, 83829305661, 83757605056, 83685184220, 83612042949, 83538181023, 83463598203, 83388294270, 83312269021,
  83235522272, 83158053854, 83079863615, 83000951418, 82921317148, 82840960698, 82759881978, 82678080912, 82595557438, 82512311507,
  82428343084, 82343652147, 82258238686, 82172102703, 82085244211, 81997663236, 81909359814, 81820333991, 81730585824, 81640115379,
  81548922733, 81457007970, 81364371184, 81271012477, 81176931959, 81082129747, 80986605967, 80890360749, 80793394233, 80695706563,
  80597297889, 80498168367, 80398318159, 80297747430, 80196456350, 80094445093, 79991713837, 79888262764, 79784092064, 79679201938,
  79573592590, 79467264224, 79360217046, 79252451262, 79143967079, 79034764702, 78924844336, 78814206191, 78702850475, 78590777394,
  78477987151, 78364479948, 78250255982, 78135315447, 78019658535, 77903285433, 77786196324, 77668391387, 77549870794, 77430634714,
  77310683309, 77190016736, 77068635144, 76946538679, 76823727480, 76700201678, 76575961396, 76451006747, 76325337835, 76198954756,
  76071857595, 75944046426, 75815521311, 75686282302, 75556329440, 75425662752, 75294282252, 75162187941, 75029379807, 74895857824,
  74761621949, 74626672125, 74491008278, 74354630315, 74217538129, 74079731591, 73941210557, 73801974860, 73662024315, 73521358714,
  73379977828, 73237881405, 73095069170, 72951540823, 72807296038, 72662334463, 72516655719, 72370259397, 72223145059, 72075312238,
  71926760433, 71777489111, 71627497702, 71476785600, 71325352160, 71173196698, 71020318486, 70866716754, 70712390684, 70557339411,
  70401562018, 70245057535, 70087824932, 69929863121, 69771170948, 69611747190, 69451590551, 69290699657, 69129073049, 68966709175,
  68803606384, 68639762916, 68475176888, 68309846284, 68143768934, 67976942495, 67809364411, 67641036805, 67471961845, 67302141579,
  67131577894, 66960272722, 66788227959, 66615446184, 66441928616, 66267677080, 66092693366, 65916979227, 65740536377, 65563366493,
  65385471215, 65206852146, 65027510806, 64847448723, 64666667386, 64485168249, 64302952726, 64120022194, 63936377943, 63752021275,
  63566953452, 63381175699, 63194689201, 63007495055, 62819594369, 62630988212, 62441677614, 62251663565, 62060947016, 61869528878,
  61677410020, 61484591220, 61291073267, 61096856909, 60901942854, 60706331768, 60510024275, 60313021632, 60115325612, 59916936579,
  59717854969, 59518081059, 59317615081, 59116457340, 58914607977, 58712067087, 58508835450, 58304913062, 58100299871, 57894995777,
  57689000632, 57482314238, 57274936347, 57066866793, 56858105225, 56648651240, 56438504381, 56227664276, 56016130359, 55803902009,
  55590978690, 55377359665, 55163044580, 54948032723, 54732323171, 54515914939, 54298806977, 54080998171, 53862487500, 53643273715,
  53423355495, 53202731450, 52981400117, 52759360130, 52536609873, 52313147650, 52088971685, 51864080384, 51638471939, 51412144054,
  51185094763, 50957321911, 50728823074, 50499596045, 50269638173, 50038947098, 49807519907, 49575353872, 49342446064, 49108793417,
  48874392767, 48639240786, 48403333977, 48166668724, 47929241257, 47691047646, 47452083809, 47212345448, 46971828265, 46730527572,
  46488438469, 46245555839, 46001874327, 45757388326, 45512091967, 45265979090, 45019043233, 44771277605, 44522675148, 44273228306,
  44022929104, 43771769115, 43519739410, 43266830508, 43013032321, 42758334081, 42502724290, 42246190530, 41988719394, 41730296332,
  41470905448, 41210529255, 40949148312, 40686740775, 40423281733, 40158741489, 39893725597, 39628241979, 39362277256, 39095812444,
  38828855484, 38561403495, 38293547173, 38025112217, 37756178914, 37486744251, 37216805176, 36946358593, 36675401365, 36403930309,
  36131942200, 35859427862, 35586389883, 35312824895, 35038729480, 34764100171, 34488933449, 34213219551, 33936961050, 33660154265,
  33382795470, 33104880857, 32826400103, 32547355768, 32267743888, 31987560408, 31706801219, 31425462146, 31143538945, 30861027300,
  30577915898, 30294207211, 30009896701, 29724979749, 29439451655, 29153307638, 28866630604, 28579488931, 28291701281, 28003277266,
  27714196607, 27424453803, 27134058642, 26842990036, 26551242192, 26258904226, 25965874946, 25672148171, 25377717625, 25082576870,
  24786719351, 24490138391, 24192844287, 23894812876, 23596037037, 23296509454, 22996240682, 22695205040, 22393394739, 22090820487,
  21787455346, 21483348509, 21178453117, 20872740914, 20566202895, 20258829782, 19950612079, 19641560896, 19331645322, 19020855075,
  18709179615, 18396608061, 18083151725, 17768776593, 17453470808, 17137222182, 16820052457, 16501932483, 16182796877, 15862686187,
  15541573941, 15219423024, 14896259295, 14572022594, 14246748345, 13920362153, 13592885219, 13264288751, 12934551926, 12603658834,
  12271585202, 11938305553, 11603800990, 11268047878, 10931021717, 10592698783, 10253046765, 9912061627, 9569688038, 9225894169,
  8880646462, 8533909183, 8185644137, 7835811544, 7484367849, 7131267627, 6776461539, 6419908139, 6061535563, 5701282013,
  5339080460, 4974857382, 4608532090, 4240016159, 3869211027, 3496011134, 3120285385, 2741892815, 2360671322, 1976431320,
  1588950288, 1197956566, 803118376, 404015251, 0]

private def eVec130 : List Nat :=
[0, 3931060, 7858587, 11782542, 15702887, 19619587, 23532602, 27441896, 31347432, 35249172,
  39147079, 43041117, 46931248, 50817435, 54699642, 58577832, 62451968, 66322014, 70187933, 74049689,
  77907245, 81760565, 85609613, 89454352, 93294748, 97130763, 100962362, 104789509, 108612168, 112430303,
  116243880, 120052862, 123857215, 127656902, 131451888, 135242139, 139027619, 142808293, 146584127, 150355084,
  154121131, 157882234, 161638356, 165389464, 169135523, 172876499, 176612358, 180343065, 184068587, 187788889,
  191503937, 195213697, 198918136, 202617220, 206310915, 209999189, 213682006, 217359335, 221031141, 224697392,
  228358054, 232013095, 235662482, 239306181, 242944160, 246576387, 250202828, 253823451, 257438225, 261047116,
  264650093, 268247123, 271838174, 275423214, 279002212, 282575136, 286141954, 289702634, 293257146, 296805457,
  300347536, 303883353, 307412875, 310936073, 314452915, 317963369, 321467407, 324964996, 328456107, 331940709,
  335418771, 338890263, 342355156, 345813418, 349265021, 352709933, 356148127, 359579570, 363004235, 366422092,
  369833110, 373237262, 376634517, 380024846, 383408222, 386784614, 390153993, 393516332, 396871601, 400219773,
  403560817, 406894707, 410221414, 413540910, 416853167, 420158157, 423455851, 426746223, 430029245, 433304889,
  436573128, 439833935, 443087282, 446333141, 449571487, 452802293, 456025530, 459241174, 462449196, 465649571,
  468842273, 472027274, 475204549, 478374071, 481535815, 484689755, 487835865, 490974119, 494104492, 497226959,
  500341493, 503448069, 506546664, 509637250, 512719804, 515794301, 518860716, 521919024, 524969201, 528011222,
  531045063, 534070700, 537088109, 540097266, 543098146, 546090727, 549074984, 552050894, 555018434, 557977579,
  560928308, 563870596, 566804421, 569729760, 572646590, 575554888, 578454632, 581345799, 584228367, 587102314,
  589967617, 592824255, 595672205, 598511446, 601341956, 604163713, 606976696, 609780884, 612576255, 615362788,
  618140462, 620909256, 623669149, 626420121, 629162151, 631895218, 634619303, 637334384, 640040442, 642737456,
  645425407, 648104275, 650774040, 653434682, 656086183, 658728522, 661361680, 663985639, 666600379, 669205881,
  671802126, 674389097, 676966773, 679535137, 682094170, 684643855, 687184172, 689715104, 692236633, 694748741,
  697251411, 699744625, 702228365, 704702614, 707167355, 709622571, 712068245, 714504359, 716930898, 719347844,
  721755181, 724152892, 726540962, 728919374, 731288111, 733647158, 735996500, 738336120, 740666002, 742986131,
  745296493, 747597070, 749887849, 752168815, 754439951, 756701244, 758952679, 761194241, 763425916, 765647689,
  767859546, 770061473, 772253456, 774435481, 776607535, 778769603, 780921672, 783063728, 785195759, 787317751,
  789429691, 791531566, 793623363, 795705069, 797776672, 799838159, 801889518, 803930737, 805961803, 807982705,
  809993430, 811993966, 813984303, 815964428, 817934329, 819893996, 821843418, 823782582, 825711479, 827630097,
  829538425, 831436454, 833324171, 835201568, 837068633, 838925356, 840771728, 842607738, 844433377, 846248634,
  848053501, 849847967, 851632024, 853405662, 855168872, 856921645, 858663971, 860395843, 862117252, 863828188,
  865528645, 867218612, 868898082, 870567048, 872225500, 873873431, 875510834, 877137701, 878754023, 880359795,
  881955008, 883539656, 885113731, 886677226, 888230135, 889772451, 891304167, 892825277, 894335775, 895835654,
  897324908, 898803531, 900271518, 901728862, 903175558, 904611601, 906036984, 907451703, 908855752, 910249127,
  911631822, 913003833, 914365155, 915715782, 917055712, 918384938, 919703458, 921011267, 922308360, 923594735,
  924870386, 926135311, 927389506, 928632967, 929865691, 931087675, 932298915, 933499409, 934689154, 935868147,
  937036385, 938193865, 939340586, 940476545, 941601739, 942716167, 943819827, 944912716, 945994833, 947066177,
  948126745, 949176536, 950215550, 951243784, 952261237, 953267910, 954263800, 955248907, 956223231, 957186770,
  958139525, 959081495, 960012680, 960933080, 961842694, 962741523, 963629568, 964506828, 965373305, 966228997,
  967073908, 967908036, 968731383, 969543950, 970345739, 971136750, 971916985, 972686445, 973445131, 974193047,
  974930193, 975656570, 976372183, 977077031, 977771119, 978454447, 979127019, 979788836, 980439903, 981080221,
  981709794, 982328624, 982936714, 983534069, 984120690, 984696582, 985261749, 985816193, 986359919, 986892931,
  987415232, 987926826, 988427719, 988917913, 989397415, 989866227, 990324356, 990771805, 991208579, 991634684,
  992050125, 992454906, 992849033, 993232511, 993605347, 993967545, 994319111, 994660051, 994990372, 995310078,
  995619177, 995917674, 996205576, 996482889, 996749620, 997005775, 997251362, 997486387, 997710857, 997924779,
  998128161, 998321009, 998503332, 998675136, 998836429, 998987219, 999127514, 999257321, 999376649, 999485505,
  999583899, 999671837, 999749329, 999816384, 999873008, 999919212, 999955005, 999980394, 999995390, 1000000000,
  999994235, 999978103, 999951614, 999914778, 999867604, 999810101, 999742280, 999664150, 999575721, 999477004,
  999368008, 999248743, 999119221, 998979451, 998829443, 998669209, 998498759, 998318104, 998127255, 997926222,
  997715018, 997493652, 997262136, 997020481, 996768700, 996506803, 996234801, 995952708, 995660534, 995358291,
  995045991, 994723647, 994391271, 994048874, 993696470, 993334070, 992961688, 992579335, 992187025, 991784771,
  991372585, 990950481, 990518472, 990076570, 989624790, 989163144, 988691646, 988210311, 987719151, 987218180,
  986707413, 986186863, 985656545, 985116472, 984566660, 984007121, 983437872, 982858926, 982270298, 981672003,
  981064056, 980446472, 979819265, 979182452, 978536046, 977880064, 977214522, 976539433, 975854815, 975160682,
  974457051, 973743937, 973021357, 972289326, 971547861, 970796977, 970036692, 969267021, 968487980, 967699588,
  966901859, 966094811, 965278461, 964452826, 963617922, 962773766, 961920377, 961057770, 960185963, 959304974,
  958414820, 957515519, 956607087, 955689544, 954762905, 953827191, 952882417, 951928603, 950965766, 949993924,
  949013096, 948023300, 947024554, 946016876, 945000285, 943974800, 942940439, 941897220, 940845163, 939784286,
  938714607, 937636147, 936548924, 935452956, 934348264, 933234866, 932112781, 930982028, 929842628, 928694598,
  927537960, 926372731, 925198932, 924016583, 922825702, 921626310, 920418426, 919202071, 917977263, 916744023,
  915502371, 914252327, 912993910, 911727142, 910452041, 909168628, 907876924, 906576949, 905268722, 903952264,
  902627596, 901294738, 899953710, 898604533, 897247227, 895881813, 894508312, 893126744, 891737130, 890339490,
  888933847, 887520221, 886098633, 884669105, 883231660, 881786317, 880333101, 878872031, 877403132, 875926425,
  874441932, 872949676, 871449681, 869941967, 868426559, 866903480, 865372752, 863834399, 862288444, 860734910,
  859173821, 857605201, 856029073, 854445460, 852854387, 851255878, 849649956, 848036646, 846415971, 844787956,
  843152625, 841510002, 839860111, 838202978, 836538626, 834867080, 833188365, 831502505, 829809525, 828109449,
  826402302, 824688110, 822966896, 821238686, 819503505, 817761377, 816012327, 814256381, 812493564, 810723900,
  808947414, 807164132, 805374078, 803577278, 801773757, 799963540, 798146652, 796323119, 794492964, 792656214,
  790812894, 788963029, 787106644, 785243764, 783374415, 781498621, 779616407, 777727800, 775832823, 773931503,
  772023864, 770109932, 768189730, 766263286, 764330623, 762391767, 760446743, 758495575, 756538289, 754574910,
  752605463, 750629973, 748648464, 746660961, 744667490, 742668075, 740662741, 738651513, 736634415, 734611472,
  732582710, 730548151, 728507822, 726461747, 724409950, 722352455, 720289288, 718220473, 716146033, 714065994,
  711980379, 709889213, 707792521, 705690325, 703582651, 701469523, 699350964, 697226998, 695097650, 692962944,
  690822902, 688677549, 686526910, 684371006, 682209863, 680043503, 677871950, 675695228, 673513360, 671326369,
  669134279, 666937113, 664734894, 662527646, 660315391, 658098153, 655875954, 653648832, 651416826, 649179973,
  646938311, 644691875, 642440704, 640184833, 637924299, 635659138, 633389384, 631115074, 628836242, 626552924,
  624265153, 621972964, 619676391, 617375468, 615070229, 612760705, 610446931, 608128939, 605806761, 603480430,
  601149978, 598815436, 596476835, 594134208, 591787585, 589436996, 587082473, 584724045, 582361743, 579995596,
  577625633, 575251886, 572874381, 570493149, 568108217, 565719615, 563327371, 560931512, 558532067, 556129063,
  553722527, 551312487, 548898969, 546482001, 544061608, 541637818, 539210656, 536780148, 534346320, 531909198,
  529468806, 527025171, 524578316, 522128267, 519675049, 517218685, 514759200, 512296618, 509830962, 507362257,
  504890526, 502415792, 499938078, 497457407, 494973802, 492487285, 489997879, 487505607, 485010489, 482512548,
  480011806, 477508285, 475002004, 472492987, 469981254, 467466825, 464949722, 462429965, 459907575, 457382571,
  454854974, 452324804, 449792081, 447256823, 444719052, 442178786, 439636044, 437090845, 434543208, 431993153,
  429440697, 426885859, 424328657, 421769110, 419207236, 416643052, 414076576, 411507826, 408936820, 406363574,
  403788106, 401210434, 398630573, 396048541, 393464355, 390878031, 388289585, 385699034, 383106395, 380511682,
  377914913, 375316102, 372715266, 370112421, 367507581, 364900762, 362291979, 359681247, 357068582, 354453998,
  351837510, 349219133, 346598880, 343976768, 341352809, 338727019, 336101229, 333475439, 330849649, 328223859,
  325598069, 322972279, 320346489, 317720699, 315094909, 312469119, 309843329, 307217539, 304591749, 301965959,
  299340169, 296714379, 294088589, 291462799, 288837009, 286211219, 283585428, 280959637, 278333846, 275708055,
  273082264, 270456473, 267830682, 265204891, 262579100, 259953309, 257327518, 254701727, 252075936, 249450145,
  246824354, 244198563, 241572772, 238946981, 236321190, 233695399, 231069608, 228443817, 225818026, 223192235,
  220566444, 217940653, 215314862, 212689071, 210063280, 207437489, 204811698, 202185907, 199560116, 196934325,
  194308534, 191682743, 189056952, 186431161, 183805370, 181179579, 178553788, 175927997, 173302206, 170676415,
  168050624, 165424833, 162799042, 160173251, 157547460, 154921669, 152295878, 149670087, 147044296, 144418505,
  141792714, 139166923, 136541132, 133915341, 131289550, 128663759, 126037968, 123412177, 120786386, 118160595,
  115534804, 112909013, 110283222, 107657431, 105031640, 102405849, 99780058, 97154267, 94528476, 91902685,
  89276894, 86651103, 84025312, 81399521, 78773730, 76147939, 73522148, 70896357, 68270566, 65644775,
  63018984, 60393193, 57767402, 55141611, 52515820, 49890029, 47264238, 44638447, 42012656, 39386865,
  36761074, 34135283, 31509492, 28883701, 26257910, 23632119, 21006328, 18380537, 15754746, 13128955,
  10503164, 7877373, 5251582, 2625791, 0]

private def u130 : List Nat :=
[0, 354216584, 707713662, 1060491235, 1412549303, 1763887866, 2114506924, 2464406477, 2813586525, 3162047068,
  3509788106, 3856809639, 4203111667, 4548694190, 4893557208, 5237700721, 5581124729, 5923829233, 6265814232, 6607079726,
  6947625715, 7287452199, 7626559178, 7964946652, 8302614621, 8639563085, 8975792044, 9311301498, 9646091448, 9980161893,
  10313512833, 10646144268, 10978056198, 11309248623, 11639721543, 11969474958, 12298508868, 12626823273, 12954418173, 13281293568,
  13607449458, 13932885843, 14257602722, 14581600096, 14904877965, 15227436329, 15549275188, 15870394542, 16190794391, 16510474734,
  16829435572, 17147676905, 17465198733, 17782001057, 18098083874, 18413447186, 18728090993, 19042015294, 19355220090, 19667705381,
  19979471166, 20290517446, 20600844220, 20910451489, 21219339253, 21527507511, 21834956264, 22141685511, 22447695253, 22752985489,
  23057556220, 23361407445, 23664539165, 23966951379, 24268644088, 24569617291, 24869870989, 25169405181, 25468219868, 25766315049,
  26063690725, 26360346895, 26656283560, 26951500719, 27245998373, 27539776522, 27832835165, 28125174303, 28416793935, 28707694062,
  28997874684, 29287335801, 29576077412, 29864099518, 30151402119, 30437985215, 30723848806, 31008992892, 31293417473, 31577122549,
  31860108120, 32142374186, 32423920747, 32704747803, 32984855355, 33264243402, 33542911944, 33820860982, 34098090515, 34374600545,
  34650391069, 34925462089, 35199813604, 35473445615, 35746358121, 36018551123, 36290024621, 36560778615, 36830813104, 37100128089,
  37368723570, 37636599547, 37903756020, 38170192989, 38435910454, 38700908415, 38965186872, 39228745824, 39491585272, 39753705216,
  40015105656, 40275786592, 40535748024, 40794989952, 41053512376, 41311315296, 41568398711, 41824762622, 42080407029, 42335331932,
  42589537330, 42843023224, 43095789613, 43347836498, 43599163878, 43849771753, 44099660124, 44348828990, 44597278351, 44845008207,
  45092018558, 45338309404, 45583880745, 45828732580, 46072864910, 46316277735, 46558971054, 46800944867, 47042199175, 47282733977,
  47522549273, 47761645063, 48000021347, 48237678124, 48474615395, 48710833159, 48946331417, 49181110168, 49415169413, 49648509151,
  49881129382, 50113030106, 50344211323, 50574673033, 50804415237, 51033437932, 51261741120, 51489324801, 51716188974, 51942333640,
  52167758798, 52392464449, 52616450592, 52839717228, 53062264356, 53284091977, 53505200090, 53725588696, 53945257794, 54164207385,
  54382437469, 54599948045, 54816739114, 55032810676, 55248162731, 55462795279, 55676708320, 55889901855, 56102375883, 56314130405,
  56525165421, 56735480931, 56945076935, 57153953433, 57362110426, 57569547914, 57776265897, 57982264375, 58187543348, 58392102817,
  58595942782, 58799063243, 59001464201, 59203145656, 59404107608, 59604350057, 59803873003, 60002676447, 60200760389, 60398124830,
  60594769769, 60790695207, 60985901144, 61180387580, 61374154516, 61567201952, 61759529888, 61951138324, 62142027260, 62332196696,
  62521646633, 62710377070, 62898388008, 63085679447, 63272251387, 63458103828, 63643236770, 63827650213, 64011344157, 64194318601,
  64376573546, 64558108992, 64738924938, 64919021385, 65098398332, 65277055779, 65454993726, 65632212172, 65808711118, 65984490563,
  66159550506, 66333890948, 66507511888, 66680413325, 66852595259, 67024057690, 67194800619, 67364824042, 67534127961, 67702712375,
  67870577283, 68037722685, 68204148581, 68369854970, 68534841851, 68699109224, 68862657088, 69025485443, 69187594288, 69348983623,
  69509653447, 69669603759, 69828834559, 69987345847, 70145137621, 70302209882, 70458562629, 70614195861, 70769109578, 70923303779,
  71076778464, 71229533633, 71381569285, 71532885420, 71683482038, 71833359138, 71982516720, 72130954784, 72278673329, 72425672356,
  72571951864, 72717511853, 72862352323, 73006473275, 73149874708, 73292556622, 73434519018, 73575761895, 73716285254, 73856089096,
  73995173420, 74133538227, 74271183518, 74408109293, 74544315553, 74679802298, 74814569529, 74948617247, 75081945452, 75214554146,
  75346443329, 75477613002, 75608063167, 75737793824, 75866804975, 75995096621, 76122668763, 76249521402, 76375654540, 76501068177,
  76625762316, 76749736958, 76872992104, 76995527756, 77117343915, 77238440583, 77358817761, 77478475451, 77597413654, 77715632372,
  77833131607, 77949911360, 78065971632, 78181312425, 78295933741, 78409835580, 78523017944, 78635480835, 78747224253, 78858248199,
  78968552675, 79078137681, 79187003217, 79295149284, 79402575883, 79509283014, 79615270676, 79720538870, 79825087596, 79928916853,
  80032026640, 80134416957, 80236087802, 80337039175, 80437271074, 80536783498, 80635576445, 80733649914, 80831003902, 80927638408,
  81023553429, 81118748963, 81213225008, 81306981561, 81400018620, 81492336181, 81583934242, 81674812800, 81764971852, 81854411395,
  81943131425, 82031131940, 82118412936, 82204974410, 82290816359, 82375938779, 82460341667, 82544025020, 82626988835, 82709233108,
  82790757836, 82871563016, 82951648645, 83031014720, 83109661238, 83187588197, 83264795593, 83341283425, 83417051689, 83492100384,
  83566429507, 83640039056, 83712929030, 83785099427, 83856550245, 83927281484, 83997293142, 84066585219, 84135157713, 84203010625,
  84270143955, 84336557702, 84402251867, 84467226451, 84531481455, 84595016879, 84657832726, 84719928997, 84781305694, 84841962819,
  84901900375, 84961118364, 85019616790, 85077395656, 85134454966, 85190794723, 85246414932, 85301315598, 85355496725, 85408958318,
  85461700383, 85513722925, 85565025950, 85615609464, 85665473473, 85714617984, 85763043003, 85810748537, 85857734594, 85904001180,
  85949548304, 85994375972, 86038484193, 86081872974, 86124542323, 86166492248, 86207722757, 86248233859, 86288025561, 86327097872,
  86365450799, 86403084351, 86439998535, 86476193359, 86511668831, 86546424958, 86580461747, 86613779205, 86646377338, 86678256153,
  86709415656, 86739855852, 86769576746, 86798578342, 86826860644, 86854423656, 86881267379, 86907391816, 86932796967, 86957482832,
  86981449410, 87004696699, 87027224696, 87049033396, 87070122794, 87090492882, 87110143652, 87129075094, 87147287195, 87164779942,
  87181553320, 87197607313, 87212941902, 87227557070, 87241452796, 87254629061, 87267085843, 87278823122, 87289840875, 87300139080,
  87309717715, 87318576757, 87326716184, 87334135973, 87340836102, 87346816550, 87352077294, 87356618314, 87360439589, 87363541099,
  87365922825, 87367584748, 87368526850, 87368749115, 87368251526, 87367034068, 87365096728, 87362439492, 87359062348, 87354965286,
  87350148296, 87344611370, 87338354501, 87331377684, 87323680913, 87315264186, 87306127501, 87296270858, 87285694258, 87274397703,
  87262381198, 87249644748, 87236188360, 87222012043, 87207115807, 87191499664, 87175163626, 87158107709, 87140331929, 87121836303,
  87102620850, 87082685591, 87062030548, 87040655744, 87018561204, 86995746953, 86972213019, 86947959430, 86922986215, 86897293405,
  86870881031, 86843749126, 86815897724, 86787326859, 86758036566, 86728026881, 86697297842, 86665849485, 86633681849, 86600794973,
  86567188895, 86532863655, 86497819292, 86462055847, 86425573359, 86388371868, 86350451414, 86311812036, 86272453774, 86232376667,
  86191580753, 86150066070, 86107832656, 86064880546, 86021209776, 85976820379, 85931712389, 85885885837, 85839340753, 85792077166,
  85744095102, 85695394585, 85645975638, 85595838281, 85544982532, 85493408406, 85441115915, 85388105068, 85334375871, 85279928327,
  85224762435, 85168878189, 85112275581, 85054954598, 84996915222, 84938157430, 84878681194, 84818486481, 84757573253, 84695941465,
  84633591065, 84570521996, 84506734193, 84442227584, 84377002089, 84311057619, 84244394078, 84177011359, 84108909347, 84040087915,
  83970546925, 83900286229, 83829305666, 83757605061, 83685184225, 83612042954, 83538181028, 83463598208, 83388294275, 83312269026,
  83235522277, 83158053859, 83079863620, 83000951423, 82921317153, 82840960703, 82759881983, 82678080917, 82595557443, 82512311512,
  82428343089, 82343652152, 82258238691, 82172102708, 82085244216, 81997663241, 81909359819, 81820333996, 81730585829, 81640115384,
  81548922738, 81457007975, 81364371189, 81271012482, 81176931964, 81082129752, 80986605972, 80890360754, 80793394238, 80695706568,
  80597297894, 80498168372, 80398318164, 80297747435, 80196456355, 80094445098, 79991713842, 79888262769, 79784092069, 79679201943,
  79573592595, 79467264229, 79360217051, 79252451267, 79143967084, 79034764707, 78924844341, 78814206196, 78702850480, 78590777399,
  78477987156, 78364479953, 78250255987, 78135315452, 78019658540, 77903285437, 77786196328, 77668391391, 77549870798, 77430634718,
  77310683313, 77190016740, 77068635148, 76946538683, 76823727484, 76700201682, 76575961400, 76451006751, 76325337839, 76198954760,
  76071857599, 75944046430, 75815521315, 75686282306, 75556329444, 75425662756, 75294282256, 75162187945, 75029379811, 74895857828,
  74761621953, 74626672129, 74491008282, 74354630319, 74217538133, 74079731595, 73941210561, 73801974864, 73662024319, 73521358718,
  73379977832, 73237881409, 73095069174, 72951540827, 72807296042, 72662334467, 72516655723, 72370259401, 72223145063, 72075312242,
  71926760437, 71777489115, 71627497706, 71476785604, 71325352164, 71173196702, 71020318490, 70866716758, 70712390688, 70557339415,
  70401562022, 70245057539, 70087824936, 69929863125, 69771170952, 69611747194, 69451590555, 69290699661, 69129073053, 68966709179,
  68803606388, 68639762920, 68475176892, 68309846288, 68143768938, 67976942499, 67809364415, 67641036809, 67471961849, 67302141583,
  67131577898, 66960272726, 66788227963, 66615446188, 66441928620, 66267677084, 66092693370, 65916979231, 65740536381, 65563366497,
  65385471219, 65206852150, 65027510810, 64847448727, 64666667390, 64485168253, 64302952730, 64120022198, 63936377947, 63752021279,
  63566953456, 63381175702, 63194689204, 63007495058, 62819594372, 62630988215, 62441677617, 62251663568, 62060947019, 61869528881,
  61677410023, 61484591223, 61291073270, 61096856912, 60901942857, 60706331771, 60510024278, 60313021635, 60115325615, 59916936582,
  59717854972, 59518081062, 59317615084, 59116457343, 58914607980, 58712067090, 58508835453, 58304913065, 58100299874, 57894995780,
  57689000635, 57482314241, 57274936350, 57066866796, 56858105228, 56648651243, 56438504384, 56227664279, 56016130362, 55803902012,
  55590978693, 55377359668, 55163044583, 54948032726, 54732323174, 54515914942, 54298806980, 54080998174, 53862487503, 53643273718,
  53423355498, 53202731453, 52981400120, 52759360133, 52536609876, 52313147653, 52088971688, 51864080387, 51638471942, 51412144057,
  51185094766, 50957321914, 50728823077, 50499596048, 50269638176, 50038947101, 49807519910, 49575353875, 49342446067, 49108793420,
  48874392770, 48639240789, 48403333980, 48166668727, 47929241260, 47691047649, 47452083812, 47212345451, 46971828268, 46730527575,
  46488438472, 46245555842, 46001874329, 45757388328, 45512091969, 45265979092, 45019043235, 44771277607, 44522675150, 44273228308,
  44022929106, 43771769117, 43519739412, 43266830510, 43013032323, 42758334083, 42502724292, 42246190532, 41988719396, 41730296334,
  41470905450, 41210529257, 40949148314, 40686740777, 40423281735, 40158741491, 39893725599, 39628241981, 39362277258, 39095812446,
  38828855486, 38561403497, 38293547175, 38025112219, 37756178916, 37486744253, 37216805178, 36946358595, 36675401367, 36403930311,
  36131942202, 35859427864, 35586389885, 35312824897, 35038729482, 34764100173, 34488933451, 34213219553, 33936961052, 33660154267,
  33382795472, 33104880859, 32826400105, 32547355770, 32267743890, 31987560410, 31706801221, 31425462148, 31143538947, 30861027302,
  30577915900, 30294207213, 30009896703, 29724979751, 29439451657, 29153307640, 28866630606, 28579488933, 28291701283, 28003277268,
  27714196609, 27424453805, 27134058644, 26842990038, 26551242194, 26258904228, 25965874948, 25672148173, 25377717626, 25082576871,
  24786719352, 24490138392, 24192844288, 23894812877, 23596037038, 23296509455, 22996240683, 22695205041, 22393394740, 22090820488,
  21787455347, 21483348510, 21178453118, 20872740915, 20566202896, 20258829783, 19950612080, 19641560897, 19331645323, 19020855076,
  18709179616, 18396608062, 18083151726, 17768776594, 17453470809, 17137222183, 16820052458, 16501932484, 16182796878, 15862686188,
  15541573942, 15219423025, 14896259296, 14572022595, 14246748346, 13920362154, 13592885220, 13264288752, 12934551927, 12603658835,
  12271585203, 11938305554, 11603800991, 11268047879, 10931021718, 10592698784, 10253046766, 9912061628, 9569688039, 9225894170,
  8880646463, 8533909184, 8185644138, 7835811545, 7484367850, 7131267628, 6776461540, 6419908140, 6061535564, 5701282014,
  5339080461, 4974857383, 4608532091, 4240016160, 3869211028, 3496011135, 3120285386, 2741892816, 2360671323, 1976431321,
  1588950289, 1197956567, 803118377, 404015252, 0]

private def c169_out : List Nat :=
[0, 332667357, 664698780, 996093986, 1326852694, 1656974623, 1986459493, 2315307024, 2643516938, 2971088957,
  3298022804, 3624318202, 3949974876, 4274992550, 4599370949, 4923109800, 5246208830, 5568667766, 5890486337, 6211664272,
  6532201300, 6852097151, 7171351557, 7489964249, 7807934960, 8125263423, 8441949372, 8757992541, 9073392665, 9388149480,
  9702262723, 10015732131, 10328557442, 10640738395, 10952274728, 11263166182, 11573412498, 11883013417, 12191968681, 12500278032,
  12807941214, 13114957972, 13421328049, 13727051192, 14032127147, 14336555660, 14640336479, 14943469352, 15245954028, 15547790257,
  15848977789, 16149516374, 16449405765, 16748645713, 17047235972, 17345176295, 17642466437, 17939106153, 18235095198, 18530433329,
  18825120303, 19119155877, 19412539810, 19705271861, 19997351790, 20288779357, 20579554323, 20869676450, 21159145500, 21447961237,
  21736123424, 22023631826, 22310486208, 22596686336, 22882231976, 23167122896, 23451358863, 23734939645, 24017865012, 24300134734,
  24581748581, 24862706324, 25143007735, 25422652587, 25701640653, 25979971706, 26257645521, 26534661873, 26811020538, 27086721292,
  27361763912, 27636148176, 27909873863, 28182940751, 28455348620, 28727097251, 28998186424, 29268615922, 29538385526, 29807495019,
  30075944185, 30343732809, 30610860675, 30877327568, 31143133275, 31408277582, 31672760277, 31936581148, 32199739983, 32462236572,
  32724070705, 32985242172, 33245750764, 33505596274, 33764778493, 34023297215, 34281152233, 34538343342, 34794870336, 35050733011,
  35305931163, 35560464589, 35814333086, 36067536452, 36320074485, 36571946985, 36823153751, 37073694584, 37323569285, 37572777655,
  37821319496, 38069194612, 38316402805, 38562943880, 38808817641, 39054023893, 39298562442, 39542433095, 39785635658, 40028169939,
  40270035746, 40511232887, 40751761172, 40991620411, 41230810414, 41469330993, 41707181959, 41944363124, 42180874301, 42416715304,
  42651885947, 42886386044, 43120215410, 43353373861, 43585861214, 43817677285, 44048821892, 44279294853, 44509095987, 44738225113,
  44966682051, 45194466621, 45421578645, 45648017944, 45873784340, 46098877656, 46323297715, 46547044341, 46770117359, 46992516594,
  47214241871, 47435293017, 47655669859, 47875372224, 48094399940, 48312752836, 48530430740, 48747433483, 48963760895, 49179412807,
  49394389050, 49608689456, 49822313858, 50035262089, 50247533983, 50459129374, 50670048098, 50880289989, 51089854884, 51298742620,
  51506953033, 51714485962, 51921341244, 52127518719, 52333018226, 52537839605, 52741982697, 52945447343, 53148233385, 53350340665,
  53551769026, 53752518311, 53952588364, 54151979029, 54350690152, 54548721578, 54746073153, 54942744724, 55138736138, 55334047242,
  55528677885, 55722627916, 55915897183, 56108485537, 56300392828, 56491618906, 56682163623, 56872026831, 57061208381, 57249708127,
  57437525922, 57624661619, 57811115072, 57996886136, 58181974666, 58366380518, 58550103547, 58733143610, 58915500563, 59097174263,
  59278164568, 59458471336, 59638094426, 59817033696, 59995289006, 60172860215, 60349747183, 60525949770, 60701467838, 60876301247,
  61050449860, 61223913538, 61396692144, 61568785540, 61740193590, 61910916158, 62080953108, 62250304304, 62418969611, 62586948895,
  62754242021, 62920848856, 63086769266, 63252003118, 63416550280, 63580410619, 63743584004, 63906070304, 64067869388, 64228981126,
  64389405387, 64549142043, 64708190964, 64866552022, 65024225089, 65181210038, 65337506741, 65493115072, 65648034905, 65802266114,
  65955808574, 66108662160, 66260826748, 66412302215, 66563088438, 66713185294, 66862592660, 67011310416, 67159338440, 67306676612,
  67453324811, 67599282918, 67744550815, 67889128383, 68033015504, 68176212060, 68318717935, 68460533013, 68601657178, 68742090314,
  68881832308, 69020883045, 69159242411, 69296910294, 69433886581, 69570171160, 69705763920, 69840664751, 69974873542, 70108390183,
  70241214565, 70373346579, 70504786118, 70635533074, 70765587340, 70894948809, 71023617375, 71151592933, 71278875378, 71405464606,
  71531360513, 71656562995, 71781071949, 71904887273, 72028008865, 72150436623, 72272170446, 72393210234, 72513555887, 72633207304,
  72752164387, 72870427036, 72987995153, 73104868640, 73221047399, 73336531332, 73451320343, 73565414334, 73678813209, 73791516872,
  73903525227, 74014838178, 74125455630, 74235377488, 74344603656, 74453134040, 74560968544, 74668107074, 74774549536, 74880295834,
  74985345874, 75089699562, 75193356803, 75296317502, 75398581565, 75500148896, 75601019400, 75701192982, 75800669545, 75899448994,
  75997531232, 76094916162, 76191603687, 76287593709, 76382886130, 76477480851, 76571377774, 76664576800, 76757077831, 76848880768,
  76939985512, 77030391965, 77120100028, 77209109604, 77297420594, 77385032900, 77471946426, 77558161074, 77643676747, 77728493350,
  77812610787, 77896028962, 77978747781, 78060767150, 78142086976, 78222707165, 78302627626, 78381848267, 78460368998, 78538189728,
  78615310368, 78691730831, 78767451028, 78842470873, 78916790280, 78990409163, 79063327439, 79135545025, 79207061838, 79277877797,
  79347992821, 79417406831, 79486119749, 79554131497, 79621441998, 79688051177, 79753958960, 79819165273, 79883670043, 79947473199,
  80010574671, 80072974390, 80134672287, 80195668294, 80255962345, 80315554375, 80374444320, 80432632115, 80490117698, 80546901008,
  80602981984, 80658360566, 80713036695, 80767010312, 80820281361, 80872849784, 80924715526, 80975878532, 81026338748, 81076096120,
  81125150594, 81173502119, 81221150643, 81268096115, 81314338484, 81359877700, 81404713713, 81448846474, 81492275934, 81535002044,
  81577024756, 81618344022, 81658959794, 81698872024, 81738080664, 81776585667, 81814386984, 81851484568, 81887878371, 81923568344,
  81958554439, 81992836607, 82026414798, 82059288963, 82091459051, 82122925011, 82153686791, 82183744338, 82213097599, 82241746519,
  82269691042, 82296931111, 82323466668, 82349297653, 82374424005, 82398845661, 82422562557, 82445574626, 82467881800, 82489484008,
  82510381177, 82530573232, 82550060095, 82568841685, 82586917919, 82604288710, 82620953968, 82636913600, 82652167508, 82666715592,
  82680557746, 82693693859, 82706123818, 82717847503, 82728864788, 82739175543, 82748779631, 82757676908, 82765867223, 82773350418,
  82780126325, 82786194791, 82791555676, 82796208858, 82800154226, 82803391681, 82805921136, 82807742516, 82808855758, 82809260809,
  82808957628, 82807946185, 82806226460, 82803798444, 82800662139, 82796817555, 82792264714, 82787003647, 82781034394, 82774357004,
  82766971537, 82758878060, 82750076650, 82740567392, 82730350379, 82719425715, 82707793510, 82695453883, 82682406961, 82668652877,
  82654191772, 82639023795, 82623149101, 82606567852, 82589280215, 82571286366, 82552586486, 82533180763, 82513069389, 82492252563,
  82470730490, 82448503381, 82425571451, 82401934921, 82377594016, 82352548966, 82326800009, 82300347384, 82273191335, 82245332110,
  82216769960, 82187505142, 82157537914, 82126868540, 82095497286, 82063424421, 82030650218, 81997174951, 81962998899, 81928122343,
  81892545565, 81856268850, 81819292485, 81781616758, 81743241961, 81704168385, 81664396324, 81623926073, 81582757927, 81540892182,
  81498329136, 81455069087, 81411112334, 81366459175, 81321109908, 81275064832, 81228324245, 81180888444, 81132757727, 81083932390,
  81034412731, 80984199054, 80933291660, 80881690848, 80829396915, 80776410157, 80722730866, 80668359332, 80613295842, 80557540683,
  80501094139, 80443956490, 80386128012, 80327608978, 80268399656, 80208500310, 80147911200, 80086632581, 80024664703, 79962007812,
  79898662148, 79834627946, 79769905434, 79704494837, 79638396371, 79571610250, 79504136680, 79435975861, 79367127986, 79297593239,
  79227371798, 79156463833, 79084869506, 79012588971, 78939622371, 78865969843, 78791631513, 78716607498, 78640897905, 78564502831,
  78487422364, 78409656581, 78331205546, 78252069313, 78172247924, 78091741407, 78010549780, 77928673047, 77846111198, 77762864209,
  77678932042, 77594314645, 77509011950, 77423023872, 77336350312, 77248991152, 77160946257, 77072215475, 76982798633, 76892695541,
  76801905987, 76710429739, 76618266543, 76525416124, 76431878181, 76337652390, 76242738400, 76147135835, 76050844289, 75953863329,
  75856192490, 75757831276, 75658779157, 75559035567, 75458599904, 75357471525, 75255649745, 75153133836, 75049923022, 74946016476,
  74841413317, 74736112604, 74630113335, 74523414435, 74416014755, 74307913060, 74199108018, 74089598189, 73979381998, 73868461320,
  73756838372, 73644515521, 73531494559, 73417777258, 73303365343, 73188260544, 73072464569, 72955979105, 72838805818, 72720946326,
  72602402253, 72483175201, 72363266751, 72242678462, 72121411847, 71999468369, 71876849526, 71753556847, 71629591731, 71504955528,
  71379649679, 71253675574, 71127034611, 70999728307, 70871757959, 70743124815, 70613830129, 70483875191, 70353261213, 70221989385,
  70090060874, 69957476826, 69824238366, 69690346628, 69555802722, 69420607708, 69284762622, 69148268510, 69011126396, 68873337345,
  68734902336, 68595822230, 68456097930, 68315730317, 68174720803, 68033069760, 67890778033, 67747846445, 67604275795, 67460066859,
  67315220390, 67169737118, 67023617750, 66876862933, 66729473326, 66581449565, 66432792262, 66283502004, 66133579354, 65983024814,
  65831838897, 65680022094, 65527574868, 65374497658, 65220790840, 65066454802, 64911489907, 64755896490, 64599674862, 64442825306,
  64285348078, 64127243408, 63968511457, 63809152400, 63649166384, 63488553527, 63327313920, 63165447623, 63002955189, 62839837569,
  62676094638, 62511726328, 62346732450, 62181112786, 62014867174, 61847995331, 61680496940, 61512372213, 61343620763, 61174242167,
  61004235969, 60833601677, 60662338762, 60490446660, 60317924871, 60144772755, 59970989632, 59796574785, 59621527562, 59445847164,
  59269532750, 59092583547, 58914998627, 58736777360, 58557918840, 58378422002, 58198285731, 58017508866, 57836090195, 57654028579,
  57471322704, 57287971202, 57103972651, 56919325572, 56734028562, 56548080026, 56361478307, 56174221686, 55986308583, 55797737254,
  55608505579, 55418611690, 55228053573, 55036829007, 54844935937, 54652371963, 54459134910, 54265222174, 54070631293, 53875359648,
  53679404513, 53482763084, 53285432428, 53087409481, 52888691083, 52689273953, 52489154685, 52288329751, 52086795454, 51884548094,
  51681583666, 51477897998, 51273486746, 51068345378, 50862469163, 50655853163, 50448492209, 50240380895, 50031513554, 49821884306,
  49611486880, 49400314676, 49188360735, 48975617702, 48762077788, 48547732724, 48332573706, 48116591355, 47899775568, 47682115465,
  47463599267, 47244214136, 47023945985, 46802779190, 46580696236, 46357677180, 46133697986, 45909329251, 45684630814, 45459629921,
  45234232151, 45008435701, 44782234482, 44555630919, 44328623153, 44101209304, 43873387471, 43645151347, 43416503383, 43187441618,
  42957964071, 42728068740, 42497749079, 42266998459, 42035823922, 41804232595, 41572203867, 41339730879, 41106830178, 40873494873,
  40639727503, 40405549758, 40170925861, 39935848669, 39700320674, 39464349303, 39227922351, 38991037389, 38753691947, 38515883548,
  38277609672, 38038872874, 37799670605, 37559995111, 37319843736, 37079219067, 36838118417, 36596549705, 36354499550, 36111948964,
  35868905887, 35625367434, 35381424299, 35136902178, 34891881354, 34646358813, 34400331498, 34153796311, 33906750112, 33659189715,
  33411111890, 33162507460, 32913379008, 32663723163, 32413536504, 32162815561, 31911556810, 31659750486, 31407399157, 31154499138,
  30901046700, 30647038030, 30392462803, 30137323574, 29881616374, 29625337144, 29368481771, 29111046075, 28853025808, 28594416650,
  28335207282, 28075400172, 27814990777, 27553974473, 27292346555, 27030102236, 26767324418, 26504081472, 26240192055, 25975665773,
  25710482342, 25444636255, 25178137293, 24910964362, 24643111662, 24374668303, 24105533085, 23835699822, 23565162229, 23293913862,
  23021948158, 22749258432, 22475854973, 22201713611, 21926827216, 21651188463, 21374807897, 21097659830, 20819736462, 20541048492,
  20261568972, 19981347084, 19700335959, 19418507330, 19135852181, 18852361222, 18568024944, 18282854445, 17996818801, 17709907717,
  17422110638, 17133416670, 16843837109, 16553337925, 16261907246, 15969532867, 15676236511, 15381989011, 15086724965, 14790484901,
  14493242325, 14194960101, 13895664066, 13595294036, 13293885410, 12991363766, 12687750278, 12383016125, 12077140454, 11770107323,
  11461892424, 11152470243, 10841821846, 10529923557, 10216750833, 9902279903, 9586478408, 9269342258, 8950816065, 8630867939,
  8309464256, 7986569210, 7662144529, 7336150348, 7008543019, 6679277014, 6348302881, 6015579048, 5681033511, 5344604314,
  5006224249, 4665819590, 4323309411, 3978605011, 3631607504, 3282210938, 2930283741, 2575684352, 2218249900, 1857789777,
  1494080029, 1126846847, 755754872, 380376474, 0]

private def c170_m0 : List Nat :=
[0, 299560213, 598517363, 896871401, 1194622277, 1491769942, 1788314346, 2084255441, 2379593177, 2674327506,
  2968458379, 3261985747, 3554909561, 3847229774, 4138946337, 4430059202, 4720568321, 5010473645, 5299775128, 5588472721,
  5876566377, 6164056048, 6450941688, 6737223248, 7022900682, 7307973943, 7592442984, 7876307759, 8159568220, 8442224322,
  8724276018, 9005723261, 9286566006, 9566804207, 9846437818, 10125466793, 10403891086, 10681710653, 10958925448, 11235535425,
  11511540540, 11786940748, 12061736004, 12335926263, 12609511481, 12882491614, 13154866617, 13426636446, 13697801057, 13968360407,
  14238314452, 14507663148, 14776406452, 15044544321, 15312076711, 15579003580, 15845324885, 16111040583, 16376150632, 16640654990,
  16904553614, 17167846462, 17430533493, 17692614665, 17954089936, 18214959265, 18475222610, 18734879931, 18993931186, 19252376335,
  19510215337, 19767448152, 20024074739, 20280095059, 20535509071, 20790316736, 21044518014, 21298112866, 21551101252, 21803483133,
  22055258471, 22306427226, 22556989360, 22806944835, 23056293613, 23305035655, 23553170923, 23800699380, 24047620989, 24293935712,
  24539643511, 24784744350, 25029238192, 25273125001, 25516404740, 25759077372, 26001142862, 26242601174, 26483452272, 26723696120,
  26963332684, 27202361927, 27440783815, 27678598314, 27915805388, 28152405003, 28388397125, 28623781720, 28858558754, 29092728193,
  29326290003, 29559244151, 29791590604, 30023329329, 30254460294, 30484983465, 30714898810, 30944206297, 31172905893, 31400997567,
  31628481286, 31855357019, 32081624735, 32307284402, 32532335989, 32756779465, 32980614799, 33203841961, 33426460920, 33648471645,
  33869874107, 34090668275, 34310854119, 34530431610, 34749400717, 34967761411, 35185513663, 35402657443, 35619192722, 35835119471,
  36050437661, 36265147263, 36479248249, 36692740589, 36905624255, 37117899218, 37329565450, 37540622923, 37751071608, 37960911477,
  38170142502, 38378764655, 38586777907, 38794182231, 39000977600, 39207163985, 39412741359, 39617709694, 39822068963, 40025819138,
  40228960192, 40431492097, 40633414827, 40834728354, 41035432651, 41235527692, 41435013450, 41633889897, 41832157008, 42029814756,
  42226863114, 42423302056, 42619131556, 42814351587, 43008962124, 43202963141, 43396354612, 43589136512, 43781308815, 43972871495,
  44163824528, 44354167888, 44543901551, 44733025491, 44921539684, 45109444106, 45296738732, 45483423538, 45669498500, 45854963594,
  46039818797, 46224064085, 46407699435, 46590724824, 46773140229, 46954945627, 47136140995, 47316726312, 47496701555, 47676066703,
  47854821733, 48032966625, 48210501357, 48387425908, 48563740257, 48739444384, 48914538269, 49089021891, 49262895231, 49436158269,
  49608810986, 49780853363, 49952285381, 50123107021, 50293318266, 50462919097, 50631909497, 50800289448, 50968058933, 51135217935,
  51301766438, 51467704425, 51633031880, 51797748788, 51961855133, 52125350900, 52288236074, 52450510641, 52612174586, 52773227895,
  52933670555, 53093502552, 53252723873, 53411334506, 53569334438, 53726723657, 53883502151, 54039669908, 54195226917, 54350173168,
  54504508649, 54658233351, 54811347263, 54963850376, 55115742680, 55267024166, 55417694825, 55567754649, 55717203630, 55866041759,
  56014269029, 56161885432, 56308890961, 56455285610, 56601069372, 56746242240, 56890804208, 57034755271, 57178095423, 57320824659,
  57462942973, 57604450361, 57745346818, 57885632340, 58025306922, 58164370560, 58302823251, 58440664991, 58577895777, 58714515605,
  58850524472, 58985922375, 59120709312, 59254885279, 59388450274, 59521404295, 59653747339, 59785479403, 59916600486, 60047110585,
  60177009698, 60306297823, 60434974958, 60563041101, 60690496249, 60817340400, 60943573552, 61069195702, 61194206849, 61318606989,
  61442396120, 61565574238, 61688141341, 61810097425, 61931442487, 62052176523, 62172299529, 62291811501, 62410712434, 62529002322,
  62646681160, 62763748942, 62880205662, 62996051313, 63111285887, 63225909376, 63339921771, 63453323063, 63566113241, 63678292295,
  63789860213, 63900816983, 64011162592, 64120897027, 64230020275, 64338532323, 64446433156, 64553722760, 64660401120, 64766468223,
  64871924053, 64976768596, 65081001837, 65184623761, 65287634354, 65390033601, 65491821488, 65592998001, 65693563126, 65793516850,
  65892859159, 65991590040, 66089709480, 66187217467, 66284113989, 66380399034, 66476072592, 66571134652, 66665585204, 66759424239,
  66852651748, 66945267723, 67037272157, 67128665042, 67219446372, 67309616141, 67399174344, 67488120977, 67576456037, 67664179521,
  67751291427, 67837791753, 67923680499, 68008957665, 68093623253, 68177677264, 68261119701, 68343950568, 68426169868, 68507777608,
  68588773793, 68669158430, 68748931527, 68828093093, 68906643137, 68984581669, 69061908701, 69138624245, 69214728313, 69290220920,
  69365102080, 69439371809, 69513030123, 69586077039, 69658512575, 69730336751, 69801549586, 69872151100, 69942141315, 70011520253,
  70080287936, 70148444389, 70215989636, 70282923702, 70349246613, 70414958396, 70480059078, 70544548688, 70608427254, 70671694805,
  70734351372, 70796396986, 70857831678, 70918655480, 70978868425, 71038470546, 71097461877, 71155842453, 71213612308, 71270771478,
  71327319998, 71383257905, 71438585236, 71493302027, 71547408316, 71600904141, 71653789539, 71706064549, 71757729209, 71808783558,
  71859227634, 71909061476, 71958285123, 72006898613, 72054901985, 72102295278, 72149078531, 72195251782, 72240815069, 72285768430,
  72330111902, 72373845523, 72416969330, 72459483359, 72501387646, 72542682227, 72583367136, 72623442407, 72662908074, 72701764169,
  72740010724, 72777647769, 72814675335, 72851093450, 72886902141, 72922101435, 72956691358, 72990671933, 73024043182, 73056805127,
  73088957786, 73120501178, 73151435319, 73181760222, 73211475900, 73240582363, 73269079620, 73296967676, 73324246535, 73350916198,
  73376976664, 73402427929, 73427269986, 73451502826, 73475126436, 73498140800, 73520545900, 73542341713, 73563528213, 73584105370,
  73604073151, 73623431518, 73642180430, 73660319840, 73677849697, 73694769945, 73711080523, 73726781365, 73741872399, 73756353547,
  73770224725, 73783485843, 73796136803, 73808177500, 73819607822, 73830427648, 73840636849, 73850235285, 73859222826, 73867599351,
  73875364751, 73882518928, 73889061793, 73894993266, 73900313274, 73905021752, 73909118644, 73912603901, 73915477482, 73917739353,
  73919389487, 73920427866, 73920854476, 73920669313, 73919872377, 73918463676, 73916443223, 73913811038, 73910567148, 73906711584,
  73902244384, 73897165591, 73891475254, 73885173428, 73878260174, 73870735557, 73862599647, 73853852519, 73844494252, 73834524930,
  73823944641, 73812753478, 73800951536, 73788538916, 73775515721, 73761882059, 73747638041, 73732783781, 73717319397, 73701245009,
  73684560743, 73667266724, 73649363082, 73630849948, 73611727459, 73591995752, 73571654965, 73550705239, 73529146717, 73506979544,
  73484203866, 73460819830, 73436827586, 73412227284, 73387019076, 73361203114, 73334779551, 73307748542, 73280110241, 73251864803,
  73223012383, 73193553137, 73163487220, 73132814788, 73101535996, 73069650998, 73037159949, 73004063002, 72970360309, 72936052023,
  72901138294, 72865619272, 72829495105, 72792765940, 72755431921, 72717493192, 72678949893, 72639802164, 72600050145, 72559693979,
  72518733806, 72477169763, 72435001984, 72392230599, 72348855735, 72304877515, 72260296058, 72215111482, 72169323900, 72122933422,
  72075940151, 72028344186, 71980145622, 71931344547, 71881941045, 71831935194, 71781327067, 71730116729, 71678304242, 71625889659,
  71572873028, 71519254391, 71465033781, 71410211228, 71354786755, 71298760375, 71242132096, 71184901915, 71127069823, 71068635802,
  71009599825, 70949961856, 70889721850, 70828879752, 70767435497, 70705389011, 70642740210, 70579488997, 70515635267, 70451178903,
  70386119776, 70320457745, 70254192657, 70187324346, 70119852633, 70051777325, 69983098216, 69913815086, 69843927700, 69773435807,
  69702339142, 69630637423, 69558330351, 69485417611, 69411898869, 69337773773, 69263041952, 69187703015, 69111756552, 69035202131,
  68958039299, 68880267580, 68801886474, 68722895456, 68643293976, 68563081458, 68482257296, 68400820857, 68318771476, 68236108457,
  68152831070, 68068938551, 67984430097, 67899304867, 67813561977, 67727200501, 67640219463, 67552617839, 67464394551, 67375548461,
  67286078369, 67195983006, 67105261027, 67013911003, 66921931408, 66829320610, 66736076843, 66642201550, 66547696154, 66452562421,
  66356802269, 66260417048, 66163408090, 66065776683, 65967524122, 65868651683, 65769160623, 65669052181, 65568327553, 65466987940,
  65365034525, 65262468474, 65159290932, 65055503001, 64951105736, 64846100227, 64740487601, 64634268857, 64527444946, 64420016912,
  64311985752, 64203352473, 64094118203, 63984283852, 63873850284, 63762818371, 63651189026, 63538963083, 63426141357, 63312724643,
  63198713719, 63084109342, 62968912279, 62853123279, 62736743041, 62619772242, 62502211573, 62384061704, 62265323347, 62145997132,
  62026083573, 61905583228, 61784496635, 61662824861, 61540567944, 61417726391, 61294300691, 61170291310, 61045698695, 60920523270,
  60794765439, 60668425583, 60541504029, 60414001117, 60285917163, 60157252464, 60028007292, 59898181898, 59767776475, 59636791228,
  59505226341, 59373081974, 59240358263, 59107055284, 58973173127, 58838711857, 58703671516, 58568052121, 58431853665, 58295076116,
  58157719416, 58019783441, 57881268082, 57742173204, 57602498647, 57462244223, 57321409716, 57179995401, 57038001952, 56895428974,
  56752276129, 56608542962, 56464228989, 56319333786, 56173856808, 56027797478, 55881155747, 55733930972, 55586122476, 55437729549,
  55288751448, 55139187396, 54989036581, 54838298256, 54686971536, 54535055500, 54382549188, 54229451710, 54075762028, 53921479065,
  53766601813, 53611129112, 53455060097, 53298393634, 53141128428, 52983263140, 52824796383, 52665726722, 52506052797, 52345773073,
  52184885964, 52023389831, 51861282981, 51698563797, 51535230471, 51371281136, 51206713865, 51041526870, 50875718201, 50709285535,
  50542226801, 50374539785, 50206222067, 50037271394, 49867685171, 49697461028, 49526596170, 49355087943, 49182933539, 49010130045,
  48836674470, 48662563698, 48487794482, 48312363482, 48136267239, 47959502169, 47782064570, 47603950571, 47425156300, 47245677582,
  47065510079, 46884649280, 46703090491, 46520828819, 46337859167, 46154176211, 45969774389, 45784647883, 45598790663, 45412196311,
  45224858083, 45036768879, 44847921207, 44658307143, 44467918288, 44276745711, 44084779910, 43892010665, 43698426983, 43504016979,
  43308767715, 43112665012, 42915693164, 42717834586, 42519069279, 42319373176, 42119289272, 41918815827, 41718012680, 41516907077,
  41315404597, 41113503437, 40911197508, 40708489235, 40505376759, 40301858200, 40097931657, 39893590823, 39688838149, 39483671674,
  39278089417, 39072089376, 38865665005, 38658809675, 38451530428, 38243834391, 38035700953, 37827123255, 37618117844, 37408677829,
  37198805749, 36988523294, 36777794687, 36566612785, 36354980080, 36142903999, 35930372337, 35717382665, 35503932513, 35290019404,
  35075640818, 34860799310, 34645492330, 34429712126, 34213456041, 33996726662, 33779521302, 33561847880, 33343693015, 33125037719,
  32905889932, 32686246769, 32466198924, 32245572093, 32024446559, 31802819308, 31580687283, 31358047386, 31134896476, 30911231369,
  30687048834, 30462339694, 30237106532, 30011345977, 29785054608, 29558228955, 29330865494, 29102954460, 28874498421, 28645493692,
  28415936544, 28185823164, 27955143227, 27723899288, 27492087378, 27259703438, 27026743355, 26793202949, 26559077972, 26324364104,
  26089050026, 25853138206, 25616624101, 25379503087, 25141770459, 24903421430, 24664538902, 24425191246, 24185197119, 23944566127,
  23703277986, 23461327189, 23218723517, 22975445876, 22731488466, 22486940397, 22241700469, 21995762495, 21749120192, 21501767115,
  21253696701, 21004902265, 20755394096, 20505148024, 20254156919, 20002413456, 19749928180, 19496675403, 19242647325, 18987854645,
  18732270415, 18475943817, 18218827982, 17960894643, 17702134784, 17442539115, 17182098127, 16920822918, 16658682564, 16395666770,
  16131764981, 15866966303, 15601282032, 15334678138, 15067142749, 14798663660, 14529262594, 14258910384, 13987541627, 13715196853,
  13441849567, 13167462633, 12892061888, 12615587148, 12338073812, 12059447458, 11779729260, 11498890397, 11216910016, 10933772175,
  10649452566, 10363925675, 10077172568, 9789169569, 9499892135, 9209316495, 8917410290, 8624169430, 8329538527, 8033485691,
  7735977298, 7436977542, 7136448151, 6834349260, 6530637221, 6225266505, 5918187662, 5609359119, 5298708872, 4986174965,
  4671690190, 4355180821, 4036565932, 3715756822, 3392654605, 3067153329, 2739121422, 2408417323, 2074878161, 1738313328,
  1398498870, 1055160978, 707964292, 356481184, 0]

private def c170_out : List Nat :=
[0, 298809382, 597016585, 894621566, 1191624283, 1488024693, 1783822753, 2079018422, 2373611657, 2667602416,
  2960990657, 3253776338, 3545959417, 3837539852, 4128517602, 4418892625, 4708664880, 4997834325, 5286400919, 5574364621,
  5861725390, 6148483185, 6434637966, 6720189691, 7005138320, 7289483812, 7573226127, 7856365225, 8138901066, 8420833609,
  8702162814, 8982888642, 9263011053, 9542530007, 9821445464, 10099757385, 10377465731, 10654570462, 10931071540, 11206968925,
  11482262579, 11756952463, 12031038538, 12304520765, 12577399107, 12849673524, 13121343979, 13392410434, 13662872851, 13932731192,
  14201985419, 14470635494, 14738681381, 15006123042, 15272960439, 15539193536, 15804822296, 16069846682, 16334266657, 16598082185,
  16861293229, 17123899753, 17385901721, 17647299097, 17908091845, 18168279930, 18427863316, 18686841967, 18945215848, 19202984924,
  19460149160, 19716708521, 19972662972, 20228012479, 20482757007, 20736896522, 20990430989, 21243360375, 21495684646, 21747403768,
  21998517708, 22249026432, 22498929907, 22748228100, 22996920978, 23245008509, 23492490659, 23739367396, 23985638688, 24231304503,
  24476364809, 24720819574, 24964668766, 25207912353, 25450550305, 25692582590, 25934009177, 26174830035, 26415045134, 26654654443,
  26893657931, 27132055568, 27369847325, 27607033171, 27843613076, 28079587011, 28314954947, 28549716854, 28783872703, 29017422465,
  29250366112, 29482703614, 29714434944, 29945560072, 30176078971, 30405991613, 30635297969, 30863998013, 31092091716, 31319579051,
  31546459991, 31772734508, 31998402576, 32223464168, 32447919257, 32671767816, 32895009819, 33117645240, 33339674052, 33561096230,
  33781911747, 34002120578, 34221722697, 34440718078, 34659106696, 34876888525, 35094063541, 35310631718, 35526593031, 35741947455,
  35956694965, 36170835536, 36384369143, 36597295762, 36809615368, 37021327937, 37232433444, 37442931865, 37652823175, 37862107350,
  38070784366, 38278854198, 38486316823, 38693172216, 38899420353, 39105061211, 39310094765, 39514520992, 39718339867, 39921551367,
  40124155469, 40326152148, 40527541382, 40728323146, 40928497417, 41128064172, 41327023388, 41525375041, 41723119108, 41920255566,
  42116784392, 42312705564, 42508019058, 42702724852, 42896822923, 43090313248, 43283195805, 43475470572, 43667137526, 43858196646,
  44048647909, 44238491293, 44427726777, 44616354339, 44804373957, 44991785611, 45178589278, 45364784938, 45550372570, 45735352153,
  45919723666, 46103487089, 46286642402, 46469189584, 46651128615, 46832459476, 47013182147, 47193296608, 47372802840, 47551700824,
  47729990541, 47907671972, 48084745099, 48261209904, 48437066368, 48612314474, 48786954204, 48960985540, 49134408466, 49307222964,
  49479429018, 49651026611, 49822015726, 49992396348, 50162168461, 50331332049, 50499887097, 50667833590, 50835171513, 51001900852,
  51168021592, 51333533719, 51498437219, 51662732079, 51826418286, 51989495827, 52151964689, 52313824860, 52475076327, 52635719079,
  52795753104, 52955178391, 53113994928, 53272202705, 53429801712, 53586791938, 53743173373, 53898946008, 54054109834, 54208664841,
  54362611021, 54515948365, 54668676865, 54820796512, 54972307300, 55123209221, 55273502267, 55423186432, 55572261709, 55720728092,
  55868585575, 56015834152, 56162473818, 56308504567, 56453926394, 56598739294, 56742943263, 56886538296, 57029524390, 57171901540,
  57313669743, 57454828995, 57595379293, 57735320633, 57874653013, 58013376430, 58151490882, 58288996366, 58425892880, 58562180422,
  58697858990, 58832928582, 58967389196, 59101240831, 59234483485, 59367117157, 59499141845, 59630557548, 59761364265, 59891561995,
  60021150736, 60150130487, 60278501247, 60406263015, 60533415789, 60659959568, 60785894351, 60911220135, 61035936920, 61160044703,
  61283543482, 61406433255, 61528714020, 61650385774, 61771448514, 61891902238, 62011746941, 62130982620, 62249609270, 62367626887,
  62485035466, 62601835002, 62718025488, 62833606918, 62948579285, 63062942581, 63176696798, 63289841927, 63402377957, 63514304879,
  63625622681, 63736331351, 63846430877, 63955921246, 64064802445, 64173074461, 64280737279, 64387790886, 64494235267, 64600070408,
  64705296295, 64809912913, 64913920247, 65017318283, 65120107006, 65222286401, 65323856454, 65424817152, 65525168480, 65624910424,
  65724042971, 65822566108, 65920479822, 66017784100, 66114478930, 66210564301, 66306040201, 66400906620, 66495163548, 66588810975,
  66681848891, 66774277288, 66866096159, 66957305495, 67047905291, 67137895539, 67227276235, 67316047374, 67404208952, 67491760965,
  67578703411, 67665036288, 67750759595, 67835873332, 67920377499, 68004272098, 68087557130, 68170232599, 68252298508, 68333754861,
  68414601664, 68494838923, 68574466645, 68653484838, 68731893510, 68809692671, 68886882331, 68963462502, 69039433195, 69114794424,
  69189546202, 69263688543, 69337221463, 69410144978, 69482459105, 69554163862, 69625259268, 69695745342, 69765622104, 69834889575,
  69903547777, 69971596732, 70039036463, 70105866995, 70172088352, 70237700560, 70302703645, 70367097634, 70430882554, 70494058433,
  70556625300, 70618583184, 70679932116, 70740672126, 70800803245, 70860325506, 70919238940, 70977543581, 71035239462, 71092326616,
  71148805078, 71204674883, 71259936066, 71314588662, 71368632707, 71422068237, 71474895289, 71527113898, 71578724102, 71629725937,
  71680119440, 71729904648, 71779081598, 71827650327, 71875610872, 71922963270, 71969707558, 72015843772, 72061371948, 72106292123,
  72150604332, 72194308610, 72237404993, 72279893515, 72321774209, 72363047110, 72403712250, 72443769660, 72483219373, 72522061418,
  72560295826, 72597922625, 72634941842, 72671353505, 72707157638, 72742354266, 72776943412, 72810925098, 72844299344, 72877066169,
  72909225589, 72940777621, 72971722278, 73002059571, 73031789511, 73060912106, 73089427362, 73117335282, 73144635868, 73171329118,
  73197415029, 73222893594, 73247764805, 73272028649, 73295685111, 73318734174, 73341175816, 73363010012, 73384236734, 73404855949,
  73424867621, 73444271711, 73463068174, 73481256961, 73498838018, 73515811287, 73532176705, 73547934202, 73563083705, 73577625132,
  73591558398, 73604883409, 73617600064, 73629708257, 73641207872, 73652098786, 73662380866, 73672053971, 73681117967, 73689572732,
  73697418153, 73704654129, 73711280569, 73717297389, 73722704513, 73727501874, 73731689413, 73735267078, 73738234825, 73740592616,
  73742340423, 73743478223, 73744006000, 73743923746, 73743231458, 73741929141, 73740016805, 73737494467, 73734362151, 73730619884,
  73726267701, 73721305641, 73715733751, 73709552082, 73702760691, 73695359640, 73687348996, 73678728830, 73669499219, 73659660242,
  73649211984, 73638154534, 73626487985, 73614212433, 73601327978, 73587834724, 73573732779, 73559022253, 73543703260, 73527775918,
  73511240348, 73494096672, 73476345015, 73457985506, 73439018278, 73419443463, 73399261197, 73378471616, 73357074860, 73335071070,
  73312460388, 73289242958, 73265418925, 73240988436, 73215951639, 73190308682, 73164059715, 73137204888, 73109744352, 73081678258,
  73053006757, 73023730001, 72993848141, 72963361329, 72932269716, 72900573453, 72868272690, 72835367576, 72801858260, 72767744891,
  72733027615, 72697706577, 72661781922, 72625253792, 72588122329, 72550387671, 72512049956, 72473109318, 72433565894, 72393419823,
  72352671240, 72311320279, 72269367070, 72226811739, 72183654409, 72139895198, 72095534222, 72050571595, 72005007426, 71958841819,
  71912074875, 71864706689, 71816737351, 71768166945, 71718995552, 71669223245, 71618850092, 71567876156, 71516301493, 71464126154,
  71411350182, 71357973614, 71303996481, 71249418807, 71194240611, 71138461903, 71082082686, 71025102954, 70967522693, 70909341881,
  70850560487, 70791178471, 70731195784, 70670612366, 70609428150, 70547643057, 70485256998, 70422269873, 70358681572, 70294491975,
  70229700948, 70164308346, 70098314012, 70031717776, 69964519455, 69896718852, 69828315758, 69759309948, 69689701182, 69619489207,
  69548673752, 69477254532, 69405231244, 69332603568, 69259371166, 69185533683, 69111090744, 69036041954, 68960386898, 68884125140,
  68807256224, 68729779669, 68651694972, 68573001603, 68493699009, 68413786609, 68333263794, 68252129926, 68170384336, 68088026325,
  68005055159, 67921470069, 67837270249, 67752454854, 67667022996, 67580973744, 67494306119, 67407019093, 67319111584, 67230582450,
  67141430487, 67051654423, 66961252908, 66870224508, 66778567696, 66686280834, 66593362153, 66499813088, 66405635056, 66310829817,
  66215399282, 66119344795, 66022667680, 65925369219, 65827450700, 65728913393, 65629758550, 65529987402, 65429601139, 65328600956,
  65226988030, 65124763519, 65021928564, 64918484260, 64814431655, 64709771835, 64604505920, 64498634901, 64392159726, 64285081431,
  64177401009, 64069119459, 63960237904, 63850757249, 63740678351, 63630002078, 63518729335, 63406860952, 63294397737, 63181340482,
  63067689957, 62953446914, 62838612115, 62723186303, 62607170171, 62490564393, 62373369652, 62255586614, 62137215985, 62018258390,
  61898714338, 61778584382, 61657869054, 61536569417, 61414685502, 61292217813, 61169166832, 61045533022, 60921316823, 60796518655,
  60671138917, 60545177986, 60418636183, 60291513843, 60163811278, 60035528779, 59906666614, 59777225030, 59647204214, 59516604367,
  59385425668, 59253668272, 59121332311, 58988417856, 58854924993, 58720853782, 58586204261, 58450976443, 58315170315, 58178785841,
  58041822959, 57904281541, 57766161473, 57627462617, 57488184807, 57348327851, 57207891530, 57066876113, 56925282272, 56783109605,
  56640357772, 56497026313, 56353114741, 56208622627, 56063549421, 55917894544, 55771657942, 55624838968, 55477436941, 55329451147,
  55180880840, 55031725238, 54881983525, 54731654951, 54580738627, 54429233628, 54277138991, 54124453820, 53971177075, 53817307675,
  53662844609, 53507786713, 53352133118, 53195882687, 53039034121, 52881586077, 52723537164, 52564885945, 52405631056, 52245770958,
  52085304062, 51924228725, 51762543251, 51600246019, 51437335219, 51273808980, 51109665371, 50944902601, 50779518716, 50613511391,
  50446878551, 50279617979, 50111727252, 49943204113, 49774045965, 49604250434, 49433814721, 49262736170, 49091011970, 48918639204,
  48745614879, 48571935876, 48397598944, 48222600741, 48046937804, 47870606546, 47693603262, 47515924079, 47337565121, 47158522211,
  46978791007, 46798366996, 46617245480, 46435421565, 46252890150, 46069645908, 45885683275, 45700996429, 45515579338, 45329425581,
  45142528412, 44954880727, 44766475032, 44577303401, 44387357432, 44196628191, 44005106173, 43812781156, 43619642144, 43425677249,
  43230873531, 43035216808, 42838691373, 42641279636, 42442961597, 42243713187, 42044076976, 41844051224, 41643695770, 41443037859,
  41241983071, 41040529603, 40838671366, 40636410786, 40433746003, 40230675136, 40027196285, 39823303143, 39618998161, 39414279379,
  39209144814, 39003592465, 38797615787, 38591208149, 38384376595, 38177128251, 37969442505, 37761312499, 37552754781, 37343762458,
  37134338070, 36924503307, 36714222393, 36503488184, 36292303171, 36080674783, 35868590814, 35656048834, 35443046374, 35229580957,
  35015650064, 34801256248, 34586396961, 34371064449, 34155256056, 33938974370, 33722216702, 33504990973, 33287283800, 33069076196,
  32850376101, 32631180631, 32411580478, 32191401339, 31970723497, 31749543938, 31527859605, 31305667401, 31082964184, 30859746769,
  30636011926, 30411750478, 30186965008, 29961652145, 29735808468, 29509430507, 29282514738, 29055051396, 28827043049, 28598486012,
  28369376556, 28139710869, 27909478624, 27678682377, 27447318159, 27215381911, 26982869520, 26749776806, 26516099522, 26281833346,
  26046966960, 25811502832, 25575436419, 25338763097, 25101478161, 24863576825, 24625141989, 24386242026, 24146695591, 23906512291,
  23665671842, 23424168737, 23182012757, 22939182808, 22695673090, 22451572713, 22206780478, 21961290197, 21715095586, 21468190202,
  21220567480, 20972220736, 20723160259, 20473361879, 20222818466, 19971522695, 19719485112, 19466680027, 19213099641, 18958754653,
  18703618115, 18447739209, 18191071066, 17933585419, 17675273252, 17416125275, 17156131980, 16895304464, 16633611802, 16371043700,
  16107589603, 15843238617, 15578002038, 15311845836, 15044758139, 14776726742, 14507773369, 14237868851, 13966947787, 13695050705,
  13422151111, 13148211870, 12873258817, 12597231769, 12320166125, 12041987463, 11762716957, 11482325786, 11200793097, 10918102948,
  10634231031, 10349151833, 10062846418, 9775291111, 9486461369, 9196333422, 8904874909, 8612081741, 8317898530, 8022293386,
  7725232685, 7426680621, 7126598922, 6824947723, 6521683376, 6216760353, 5910129202, 5601748351, 5291545797, 4979459582,
  4665422499, 4349360822, 4031193625, 3710832207, 3388177682, 3063124098, 2735539883, 2405283476, 2072192006, 1736074865,
  1396708099, 1053817900, 707068907, 356033492, 0]

private def c171_out : List Nat :=
[0, 294719654, 588843012, 882370058, 1175300775, 1467635147, 1759373157, 2050514789, 2341060027, 2631008855,
  2920361256, 3209117215, 3497276715, 3784839740, 4071806274, 4358176301, 4643949805, 4929126770, 5213707180, 5497691019,
  5781078271, 6063868920, 6346062951, 6627660347, 6908661093, 7189065173, 7468872572, 7748083273, 8026697261, 8304714521,
  8582135037, 8858958793, 9135185774, 9410815965, 9685849350, 9960285914, 10234125641, 10507368516, 10780014524, 11052063650,
  11323515878, 11594371193, 11864629581, 12134291026, 12403355513, 12671823028, 12939693555, 13206967080, 13473643588, 13739723064,
  14005205493, 14270090861, 14534379153, 14798070355, 15061164452, 15323661429, 15585561273, 15846863969, 16107569502, 16367677859,
  16627189025, 16886102987, 17144419730, 17402139240, 17659261504, 17915786507, 18171714236, 18427044677, 18681777817, 18935913642,
  19189452138, 19442393292, 19694737091, 19946483521, 20197632569, 20448184222, 20698138466, 20947495289, 21196254678, 21444416620,
  21691981102, 21938948111, 22185317635, 22431089661, 22676264177, 22920841170, 23164820628, 23408202538, 23650986888, 23893173667,
  24134762862, 24375754461, 24616148452, 24855944824, 25095143564, 25333744661, 25571748104, 25809153881, 26045961980, 26282172390,
  26517785100, 26752800099, 26987217375, 27221036917, 27454258715, 27686882757, 27918909033, 28150337532, 28381168243, 28611401156,
  28841036260, 29070073544, 29298512998, 29526354612, 29753598375, 29980244277, 30206292308, 30431742458, 30656594717, 30880849075,
  31104505522, 31327564048, 31550024643, 31771887297, 31993152000, 32213818743, 32433887516, 32653358309, 32872231113, 33090505918,
  33308182714, 33525261492, 33741742242, 33957624955, 34172909621, 34387596230, 34601684773, 34815175241, 35028067623, 35240361911,
  35452058094, 35663156163, 35873656108, 36083557920, 36292861588, 36501567103, 36709674456, 36917183636, 37124094634, 37330407440,
  37536122043, 37741238434, 37945756603, 38149676540, 38352998235, 38555721678, 38757846859, 38959373768, 39160302395, 39360632729,
  39560364761, 39759498480, 39958033876, 40155970939, 40353309658, 40550050024, 40746192026, 40941735654, 41136680898, 41331027748,
  41524776194, 41717926225, 41910477831, 42102431002, 42293785728, 42484541999, 42674699805, 42864259136, 43053219982, 43241582332,
  43429346177, 43616511507, 43803078313, 43989046584, 44174416311, 44359187484, 44543360094, 44726934131, 44909909586, 45092286449,
  45274064712, 45455244365, 45635825399, 45815807805, 45995191574, 46173976697, 46352163166, 46529750972, 46706740107, 46883130562,
  47058922330, 47234115402, 47408709770, 47582705426, 47756102363, 47928900574, 48101100050, 48272700785, 48443702772, 48614106003,
  48783910472, 48953116172, 49121723097, 49289731240, 49457140595, 49623951157, 49790162919, 49955775876, 50120790023, 50285205354,
  50449021864, 50612239548, 50774858401, 50936878419, 51098299598, 51259121933, 51419345420, 51578970056, 51737995837, 51896422760,
  52054250821, 52211480017, 52368110346, 52524141805, 52679574391, 52834408102, 52988642936, 53142278891, 53295315966, 53447754159,
  53599593468, 53750833893, 53901475432, 54051518085, 54200961851, 54349806730, 54498052722, 54645699826, 54792748043, 54939197372,
  55085047815, 55230299371, 55374952042, 55519005828, 55662460730, 55805316749, 55947573887, 56089232145, 56230291524, 56370752026,
  56510613653, 56649876406, 56788540287, 56926605299, 57064071443, 57200938721, 57337207135, 57472876688, 57607947381, 57742419217,
  57876292198, 58009566326, 58142241604, 58274318033, 58405795616, 58536674355, 58666954251, 58796635307, 58925717524, 59054200904,
  59182085449, 59309371160, 59436058038, 59562146085, 59687635301, 59812525687, 59936817243, 60060509969, 60183603865, 60306098931,
  60427995166, 60549292569, 60669991138, 60790090871, 60909591766, 61028493820, 61146797030, 61264501391, 61381606900, 61498113551,
  61614021338, 61729330255, 61844040295, 61958151450, 62071663711, 62184577068, 62296891512, 62408607031, 62519723614, 62630241248,
  62740159922, 62849479622, 62958200335, 63066322047, 63173844745, 63280768414, 63387093040, 63492818609, 63597945105, 63702472515,
  63806400823, 63909730015, 64012460076, 64114590991, 64216122746, 64317055327, 64417388719, 64517122909, 64616257883, 64714793627,
  64812730129, 64910067375, 65006805354, 65102944053, 65198483460, 65293423565, 65387764356, 65481505824, 65574647958, 65667190750,
  65759134191, 65850478272, 65941222986, 66031368326, 66120914286, 66209860860, 66298208043, 66385955830, 66473104218, 66559653204,
  66645602785, 66730952959, 66815703726, 66899855085, 66983407036, 67066359581, 67148712721, 67230466459, 67311620799, 67392175744,
  67472131300, 67551487472, 67630244266, 67708401689, 67785959749, 67862918455, 67939277816, 68015037842, 68090198544, 68164759934,
  68238722024, 68312084827, 68384848357, 68457012628, 68528577655, 68599543454, 68669910042, 68739677436, 68808845653, 68877414713,
  68945384634, 69012755437, 69079527141, 69145699768, 69211273340, 69276247878, 69340623406, 69404399946, 69467577523, 69530156161,
  69592135885, 69653516721, 69714298694, 69774481831, 69834066159, 69893051705, 69951438497, 70009226562, 70066415929, 70123006627,
  70178998684, 70234392129, 70289186992, 70343383302, 70396981089, 70449980382, 70502381211, 70554183606, 70605387597, 70655993213,
  70706000484, 70755409439, 70804220108, 70852432519, 70900046702, 70947062685, 70993480496, 71039300164, 71084521715, 71129145176,
  71173170574, 71216597935, 71259427283, 71301658643, 71343292039, 71384327494, 71424765029, 71464604666, 71503846424, 71542490323,
  71580536380, 71617984612, 71654835035, 71691087663, 71726742508, 71761799582, 71796258894, 71830120453, 71863384264, 71896050333,
  71928118662, 71959589251, 71990462100, 72020737205, 72050414560, 72079494157, 72107975985, 72135860031, 72163146280, 72189834713,
  72215925308, 72241418041, 72266312884, 72290609806, 72314308773, 72337409747, 72359912686, 72381817544, 72403124272, 72423832815,
  72443943115, 72463455109, 72482368728, 72500683900, 72518400546, 72535518583, 72552037920, 72567958461, 72583280104, 72598002739,
  72612126249, 72625650510, 72638575389, 72650900745, 72662626427, 72673752292, 72684278208, 72694204050, 72703529705, 72712255071,
  72720380054, 72727904568, 72734828535, 72741151884, 72746874552, 72751996483, 72756517629, 72760437949, 72763757408, 72766475978,
  72768593639, 72770110376, 72771026180, 72771341049, 72771054987, 72770168004, 72768680115, 72766591341, 72763901708, 72760611247,
  72756719996, 72752227998, 72747135300, 72741441955, 72735148020, 72728253557, 72720758631, 72712663312, 72703967675, 72694671797,
  72684775759, 72674279647, 72663183549, 72651487558, 72639191769, 72626296280, 72612801193, 72598706613, 72584012647, 72568719406,
  72552827001, 72536335547, 72519245164, 72501555971, 72483268089, 72464381641, 72444896751, 72424813546, 72404132154, 72382852705,
  72360975328, 72338500156, 72315427320, 72291756954, 72267489192, 72242624169, 72217162020, 72191102880, 72164446884, 72137194168,
  72109344867, 72080899117, 72051857052, 72022218806, 71991984513, 71961154306, 71929728317, 71897706676, 71865089514, 71831876959,
  71798069138, 71763666176, 71728668197, 71693075323, 71656887673, 71620105365, 71582728518, 71544757252, 71506191686, 71467031936,
  71427278113, 71386930325, 71345988678, 71304453272, 71262324204, 71219601570, 71176285462, 71132375966, 71087873164, 71042777133,
  70997087944, 70950805665, 70903930356, 70856462074, 70808400869, 70759746785, 70710499860, 70660660126, 70610227608, 70559202326,
  70507584292, 70455373513, 70402569989, 70349173712, 70295184667, 70240602831, 70185428171, 70129660647, 70073300211, 70016346805,
  69958800362, 69900660805, 69841928048, 69782601996, 69722682542, 69662169568, 69601062948, 69539362543, 69477068204, 69414179768,
  69350697061, 69286619896, 69221948073, 69156681379, 69090819588, 69024362458, 68957309734, 68889661146, 68821416408, 68752575218,
  68683137258, 68613102193, 68542469669, 68471239315, 68399410741, 68326983538, 68253957276, 68180331506, 68106105755, 68031279530,
  67955852313, 67879823562, 67803192709, 67725959160, 67648122293, 67569681459, 67490635976, 67410985133, 67330728184, 67249864350,
  67168392813, 67086312717, 67003623165, 66920323217, 66836411885, 66751888131, 66666750866, 66580998940, 66494631143, 66407646196,
  66320042745, 66231819352, 66142974485, 66053506505, 65963413642, 65872697293, 65781358836, 65689399631, 65596821380, 65503625935,
  65409814584, 65315388597, 65220349202, 65124697632, 65028435104, 64931562817, 64834081950, 64735993639, 64637299028, 64537999243,
  64438095392, 64337588563, 64236479802, 64134770108, 64032460517, 63929552099, 63826045799, 63721942514, 63617243235, 63511948906,
  63406060479, 63299579029, 63192505415, 63084840449, 62976584953, 62867739787, 62758305736, 62648283565, 62537674020, 62426477829,
  62314695701, 62202328355, 62089376491, 61975840760, 61861721794, 61747020235, 61631736707, 61515871876, 61399426326, 61282400527,
  61164794992, 61046610214, 60927847214, 60808505987, 60688586999, 60568090694, 60447017496, 60325367809, 60203142016, 60080340479,
  59956963539, 59833011482, 59708484606, 59583383189, 59457707486, 59331457731, 59204634136, 59077236855, 58949266056, 58820721883,
  58691604459, 58561913884, 58431650197, 58300813450, 58169403673, 58037420873, 57904865031, 57771736104, 57638034025, 57503758702,
  57368909978, 57233487710, 57097491730, 56960921844, 56823777831, 56686059445, 56547766924, 56408900905, 56269460962, 56129446727,
  55988857716, 55847693414, 55705953368, 55563637003, 55420743714, 55277273421, 55133225453, 54988599105, 54843393641, 54697608291,
  54551242251, 54404294683, 54256764814, 54108651733, 53959954495, 53810672116, 53660803679, 53510348124, 53359304350, 53207671326,
  53055447868, 52902633088, 52749225829, 52595224775, 52440628565, 52285435791, 52129644999, 51973254807, 51816263662, 51658669958,
  51500472038, 51341668190, 51182256778, 51022235978, 50861603906, 50700358618, 50538498309, 50376021013, 50212924393, 50049206363,
  49884864695, 49719896956, 49554300878, 49388073855, 49221213503, 49053717017, 48885581732, 48716804830, 48547383388, 48377314406,
  48206594760, 48035221195, 47863190365, 47690498803, 47517142921, 47343119012, 47168423201, 46993051612, 46817000069, 46640264232,
  46462839591, 46284721453, 46105904928, 45926384922, 45746156115, 45565212953, 45383549624, 45201160107, 45018037995, 44834176558,
  44649568710, 44464206976, 44278083452, 44091189762, 43903516999, 43715055690, 43525795647, 43335725914, 43144834647, 42953108956,
  42760534717, 42567096288, 42372776156, 42177554411, 41981407097, 41784873713, 41587952528, 41390641802, 41193001374, 40995058490,
  40796718729, 40597980287, 40398837077, 40199291523, 39999341766, 39798985925, 39598222101, 39397043986, 39195454031, 38993450275,
  38791030737, 38588193415, 38384931763, 38181239152, 37977122624, 37772589306, 37567618587, 37362203608, 37156360916, 36950083620,
  36743374259, 36536254522, 36328688634, 36120669451, 35912199465, 35703286103, 35493917160, 35284090206, 35073802773, 34863052383,
  34651836516, 34440157727, 34228013466, 34015395980, 33802302613, 33588735953, 33374693311, 33160182608, 32945190461, 32729697884,
  32513712815, 32297232371, 32080347245, 31862883133, 31644920318, 31426455785, 31207486479, 30988009301, 30768021110, 30547518721,
  30326498905, 30104952483, 29882882040, 29660284204, 29437155554, 29213492619, 28989291877, 28764543561, 28539250241, 28313408231,
  28087013802, 27860063141, 27632545923, 27404464703, 27175815512, 26946594290, 26716796925, 26486419238, 26255456980, 26023905831,
  25791754472, 25559005371, 25325653985, 25091695690, 24857125781, 24621939471, 24386219661, 24150034724, 23913203315, 23675735042,
  23437609619, 23198821540, 22959380587, 22719265664, 22478470972, 22237085621, 21995008412, 21752233157, 21508753573, 21264563215,
  21019655520, 20774023803, 20527678353, 20280595000, 20032766613, 19784185868, 19534863311, 19284773253, 19033907894, 18782277933,
  18529856421, 18276692542, 18022739426, 17767968806, 17512371665, 17255938714, 16998660445, 16740547955, 16481570320, 16221717245,
  15960978175, 15699342216, 15436820663, 15173379488, 14909006818, 14643690447, 14377452100, 14110262608, 13842056570, 13572874514,
  13302689947, 13031465732, 12759227706, 12485915685, 12211565068, 11936101433, 11659545954, 11381869810, 11103052148, 10823077025,
  10541920134, 10259555962, 9975965573, 9691125292, 9405010577, 9117597656, 8828854169, 8538776027, 8247307843, 7954417726,
  7660072051, 7364235014, 7066868341, 6767932168, 6467382847, 6165174850, 5861258726, 5555592902, 5248105374, 4938734186,
  4627412130, 4314065480, 3998613310, 3680966919, 3361027420, 3038688862, 2713819674, 2386278293, 2055901849, 1722499734,
  1385847995, 1045672822, 701638855, 353318466, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 984 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 854 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118351953 119269410 1000000 tailC_130_1024 854 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 791735767623 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    791735767623 * 917457 ^ 300 ≤ 5 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 984, (runPrimalTours 984 130 1024 300 (gsInitList180 984)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 984) (b := 130) (epsP := 1024) (s_sub_b := 854) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118351953) (bp := 119269410) (p := 917457) (q := 1000000)
    (D := 1000000000) (A := 791735767623) (B := 5) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 984 169 44000 3 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 815) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 984 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 814) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 984 170 44000 1 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 814) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 984 170 44000 15 c169_out = c170_out := by
  have ha0 : runPrimalTours 984 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 984 170 44000 15 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 984 170 44000 t c169_out) (show (15 : Nat) = 14 + 1 from rfl)).trans
      ((runPrimalTours_add 984 170 44000 14 1 c169_out).trans
        ((congrArg (runPrimalTours 984 170 44000 1) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 984 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 813) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 984 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 984 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 293149659 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 984 W14_D_FIN W14_EPS_172 (runCone 984 w14OuterCone c171_out) = 293149659 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 293149659 D24 (62263213 * 62263213) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 984 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 984 984 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 984 984 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 984, (gsSchedUQ24_180 984 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 984 w14OuterStages = (runPrimalTours 984 171 W14_EPS_172 8 (runPrimalTours 984 170 W14_EPS_172 15 (runPrimalTours 984 169 W14_EPS_172 3 (runPrimalTours 984 130 W14_EPS_PRE 300 (gsInitList180 984))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 984 w14OuterStages = (runPrimalTours 984 171 44000 8 (runPrimalTours 984 170 44000 15 (runPrimalTours 984 169 44000 3 (runPrimalTours 984 130 1024 300 (gsInitList180 984))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 984, (runPrimalTours 984 169 44000 3 (runPrimalTours 984 130 1024 300 (gsInitList180 984))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h_stage0_le r hr
  have h2 : ∀ r ≤ 984, (runPrimalTours 984 170 44000 15 (runPrimalTours 984 169 44000 3 (runPrimalTours 984 130 1024 300 (gsInitList180 984)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 15 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 984 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 984) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 984) (le_refl 984)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 984) (le_refl 984)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 293149659 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 984 W14_D_FIN W14_EPS_172
            (runCone 984 w14OuterCone (gsSchedUQ24_180 984 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 984 W14_D_FIN W14_EPS_172 (runCone 984 w14OuterCone c171_out) := hmono_n
      _ = 293149659 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((293149659 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((62263213 * 62263213 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
