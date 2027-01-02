import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 991` Hermite Multiplier (`gamma = 66347189 / 10000 = 6634.718900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x22 -> 171x5` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `295281356` (`gamma_exact = 6634.709525 <= 6634.718900`).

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
def W14_GAMMA_NUM : Nat := 66347189
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 22 W14_EPS_172
  , .primal 171 5 W14_EPS_172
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
[0, 2500629120, 4996206464, 7486732032, 9972205824, 12452627840, 14927998080, 17398316544, 19863583232, 22323798144,
  24778961280, 27229072640, 29674132224, 32114140032, 34549096064, 36979000320, 39403852800, 41823653504, 44238402432, 46648099584,
  49052744960, 51452338560, 53846880384, 56236370432, 58620808704, 61000195200, 63374529920, 65743812864, 68108044032, 70467223424,
  72821351040, 75170426880, 77514450944, 79853423232, 82187343744, 84516212480, 86840029440, 89158794624, 91472508032, 93781169664,
  96084779520, 98383337600, 100676843904, 102965298432, 105248701184, 107527052160, 109800351360, 112068598784, 114331794432, 116589938304,
  118843030400, 121091070720, 123334059264, 125571996032, 127804881024, 130032714240, 132255495680, 134473225344, 136685903232, 138893529344,
  141096103680, 143293626240, 145486097024, 147673516032, 149855883264, 152033198720, 154205462400, 156372674304, 158534834432, 160691942784,
  162843999360, 164991004160, 167132957184, 169269858432, 171401707904, 173528505600, 175650251520, 177766945664, 179878588032, 181985178624,
  184086717440, 186183204480, 188274639744, 190361023232, 192442354944, 194518634880, 196589863040, 198656039424, 200717164032, 202773236864,
  204824257920, 206870227200, 208911144704, 210947010432, 212977824384, 215003586560, 217024296960, 219039955584, 221050562432, 223056117504,
  225056620800, 227052072320, 229042472064, 231027820032, 233008116224, 234983360640, 236953553280, 238918694144, 240878783232, 242833820544,
  244783806080, 246728739840, 248668621824, 250603452032, 252533230464, 254457957120, 256377632000, 258292255104, 260201826432, 262106345984,
  264005813760, 265900229760, 267789593984, 269673906432, 271553167104, 273427376000, 275296533120, 277160638464, 279019692032, 280873693824,
  282722643840, 284566542080, 286405388544, 288239183232, 290067926144, 291891617280, 293710256640, 295523844224, 297332380032, 299135864064,
  300934296320, 302727676800, 304516005504, 306299282432, 308077507584, 309850680960, 311618802560, 313381872384, 315139890432, 316892856704,
  318640771200, 320383633920, 322121444864, 323854204032, 325581911424, 327304567040, 329022170880, 330734722944, 332442223232, 334144671744,
  335842068480, 337534413440, 339221706624, 340903948032, 342581137664, 344253275520, 345920361600, 347582395904, 349239378432, 350891309184,
  352538188160, 354180015360, 355816790784, 357448514432, 359075186304, 360696806400, 362313374720, 363924891264, 365531356032, 367132769024,
  368729130240, 370320439680, 371906697344, 373487903232, 375064057344, 376635159680, 378201210240, 379762209024, 381318156032, 382869051264,
  384414894720, 385955686400, 387491426304, 389022114432, 390547750784, 392068335360, 393583868160, 395094349184, 396599778432, 398100155904,
  399595481600, 401085755520, 402570977664, 404051148032, 405526266624, 406996333440, 408461348480, 409921311744, 411376223232, 412826082944,
  414270890880, 415710647040, 417145351424, 418575004032, 419999604864, 421419153920, 422833651200, 424243096704, 425647490432, 427046832384,
  428441122560, 429830360960, 431214547584, 432593682432, 433967765504, 435336796800, 436700776320, 438059704064, 439413580032, 440762404224,
  442106176640, 443444897280, 444778566144, 446107183232, 447430748544, 448749262080, 450062723840, 451371133824, 452674492032, 453972798464,
  455266053120, 456554256000, 457837407104, 459115506432, 460388553984, 461656549760, 462919493760, 464177385984, 465430226432, 466678015104,
  467920752000, 469158437120, 470391070464, 471618652032, 472841181824, 474058659840, 475271086080, 476478460544, 477680783232, 478878054144,
  480070273280, 481257440640, 482439556224, 483616620032, 484788632064, 485955592320, 487117500800, 488274357504, 489426162432, 490572915584,
  491714616960, 492851266560, 493982864384, 495109410432, 496230904704, 497347347200, 498458737920, 499565076864, 500666364032, 501762599424,
  502853783040, 503939914880, 505020994944, 506097023232, 507167999744, 508233924480, 509294797440, 510350618624, 511401388032, 512447105664,
  513487771520, 514523385600, 515553947904, 516579458432, 517599917184, 518615324160, 519625679360, 520630982784, 521631234432, 522626434304,
  523616582400, 524601678720, 525581723264, 526556716032, 527526657024, 528491546240, 529451383680, 530406169344, 531355903232, 532300585344,
  533240215680, 534174794240, 535104321024, 536028796032, 536948219264, 537862590720, 538771910400, 539676178304, 540575394432, 541469558784,
  542358671360, 543242732160, 544121741184, 544995698432, 545864603904, 546728457600, 547587259520, 548441009664, 549289708032, 550133354624,
  550971949440, 551805492480, 552633983744, 553457423232, 554275810944, 555089146880, 555897431040, 556700663424, 557498844032, 558291972864,
  559080049920, 559863075200, 560641048704, 561413970432, 562181840384, 562944658560, 563702424960, 564455139584, 565202802432, 565945413504,
  566682972800, 567415480320, 568142936064, 568865340032, 569582692224, 570294992640, 571002241280, 571704438144, 572401583232, 573093676544,
  573780718080, 574462707840, 575139645824, 575811532032, 576478366464, 577140149120, 577796880000, 578448559104, 579095186432, 579736761984,
  580373285760, 581004757760, 581631177984, 582252546432, 582868863104, 583480128000, 584086341120, 584687502464, 585283612032, 585874669824,
  586460675840, 587041630080, 587617532544, 588188383232, 588754182144, 589314929280, 589870624640, 590421268224, 590966860032, 591507400064,
  592042888320, 592573324800, 593098709504, 593619042432, 594134323584, 594644552960, 595149730560, 595649856384, 596144930432, 596634952704,
  597119923200, 597599841920, 598074708864, 598544524032, 599009287424, 599468999040, 599923658880, 600373266944, 600817823232, 601257327744,
  601691780480, 602121181440, 602545530624, 602964828032, 603379073664, 603788267520, 604192409600, 604591499904, 604985538432, 605374525184,
  605758460160, 606137343360, 606511174784, 606879954432, 607243682304, 607602358400, 607955982720, 608304555264, 608648076032, 608986545024,
  609319962240, 609648327680, 609971641344, 610289903232, 610603113344, 610911271680, 611214378240, 611512433024, 611805436032, 612093387264,
  612376286720, 612654134400, 612926930304, 613194674432, 613457366784, 613715007360, 613967596160, 614215133184, 614457618432, 614695051904,
  614927433600, 615154763520, 615377041664, 615594268032, 615806442624, 616013565440, 616215636480, 616412655744, 616604623232, 616791538944,
  616973402880, 617150215040, 617321975424, 617488684032, 617650340864, 617806945920, 617958499200, 618105000704, 618246450432, 618382848384,
  618514194560, 618640488960, 618761731584, 618877922432, 618989061504, 619095148800, 619196184320, 619292168064, 619383100032, 619468980224,
  619549808640, 619625585280, 619696310144, 619761983232, 619822604544, 619878174080, 619928691840, 619974157824, 620014572032, 620049934464,
  620080245120, 620105504000, 620125711104, 620140866432, 620150969984, 620156021760, 620156021760, 620150969984, 620140866432, 620125711104,
  620105504000, 620080245120, 620049934464, 620014572032, 619974157824, 619928691840, 619878174080, 619822604544, 619761983232, 619696310144,
  619625585280, 619549808640, 619468980224, 619383100032, 619292168064, 619196184320, 619095148800, 618989061504, 618877922432, 618761731584,
  618640488960, 618514194560, 618382848384, 618246450432, 618105000704, 617958499200, 617806945920, 617650340864, 617488684032, 617321975424,
  617150215040, 616973402880, 616791538944, 616604623232, 616412655744, 616215636480, 616013565440, 615806442624, 615594268032, 615377041664,
  615154763520, 614927433600, 614695051904, 614457618432, 614215133184, 613967596160, 613715007360, 613457366784, 613194674432, 612926930304,
  612654134400, 612376286720, 612093387264, 611805436032, 611512433024, 611214378240, 610911271680, 610603113344, 610289903232, 609971641344,
  609648327680, 609319962240, 608986545024, 608648076032, 608304555264, 607955982720, 607602358400, 607243682304, 606879954432, 606511174784,
  606137343360, 605758460160, 605374525184, 604985538432, 604591499904, 604192409600, 603788267520, 603379073664, 602964828032, 602545530624,
  602121181440, 601691780480, 601257327744, 600817823232, 600373266944, 599923658880, 599468999040, 599009287424, 598544524032, 598074708864,
  597599841920, 597119923200, 596634952704, 596144930432, 595649856384, 595149730560, 594644552960, 594134323584, 593619042432, 593098709504,
  592573324800, 592042888320, 591507400064, 590966860032, 590421268224, 589870624640, 589314929280, 588754182144, 588188383232, 587617532544,
  587041630080, 586460675840, 585874669824, 585283612032, 584687502464, 584086341120, 583480128000, 582868863104, 582252546432, 581631177984,
  581004757760, 580373285760, 579736761984, 579095186432, 578448559104, 577796880000, 577140149120, 576478366464, 575811532032, 575139645824,
  574462707840, 573780718080, 573093676544, 572401583232, 571704438144, 571002241280, 570294992640, 569582692224, 568865340032, 568142936064,
  567415480320, 566682972800, 565945413504, 565202802432, 564455139584, 563702424960, 562944658560, 562181840384, 561413970432, 560641048704,
  559863075200, 559080049920, 558291972864, 557498844032, 556700663424, 555897431040, 555089146880, 554275810944, 553457423232, 552633983744,
  551805492480, 550971949440, 550133354624, 549289708032, 548441009664, 547587259520, 546728457600, 545864603904, 544995698432, 544121741184,
  543242732160, 542358671360, 541469558784, 540575394432, 539676178304, 538771910400, 537862590720, 536948219264, 536028796032, 535104321024,
  534174794240, 533240215680, 532300585344, 531355903232, 530406169344, 529451383680, 528491546240, 527526657024, 526556716032, 525581723264,
  524601678720, 523616582400, 522626434304, 521631234432, 520630982784, 519625679360, 518615324160, 517599917184, 516579458432, 515553947904,
  514523385600, 513487771520, 512447105664, 511401388032, 510350618624, 509294797440, 508233924480, 507167999744, 506097023232, 505020994944,
  503939914880, 502853783040, 501762599424, 500666364032, 499565076864, 498458737920, 497347347200, 496230904704, 495109410432, 493982864384,
  492851266560, 491714616960, 490572915584, 489426162432, 488274357504, 487117500800, 485955592320, 484788632064, 483616620032, 482439556224,
  481257440640, 480070273280, 478878054144, 477680783232, 476478460544, 475271086080, 474058659840, 472841181824, 471618652032, 470391070464,
  469158437120, 467920752000, 466678015104, 465430226432, 464177385984, 462919493760, 461656549760, 460388553984, 459115506432, 457837407104,
  456554256000, 455266053120, 453972798464, 452674492032, 451371133824, 450062723840, 448749262080, 447430748544, 446107183232, 444778566144,
  443444897280, 442106176640, 440762404224, 439413580032, 438059704064, 436700776320, 435336796800, 433967765504, 432593682432, 431214547584,
  429830360960, 428441122560, 427046832384, 425647490432, 424243096704, 422833651200, 421419153920, 419999604864, 418575004032, 417145351424,
  415710647040, 414270890880, 412826082944, 411376223232, 409921311744, 408461348480, 406996333440, 405526266624, 404051148032, 402570977664,
  401085755520, 399595481600, 398100155904, 396599778432, 395094349184, 393583868160, 392068335360, 390547750784, 389022114432, 387491426304,
  385955686400, 384414894720, 382869051264, 381318156032, 379762209024, 378201210240, 376635159680, 375064057344, 373487903232, 371906697344,
  370320439680, 368729130240, 367132769024, 365531356032, 363924891264, 362313374720, 360696806400, 359075186304, 357448514432, 355816790784,
  354180015360, 352538188160, 350891309184, 349239378432, 347582395904, 345920361600, 344253275520, 342581137664, 340903948032, 339221706624,
  337534413440, 335842068480, 334144671744, 332442223232, 330734722944, 329022170880, 327304567040, 325581911424, 323854204032, 322121444864,
  320383633920, 318640771200, 316892856704, 315139890432, 313381872384, 311618802560, 309850680960, 308077507584, 306299282432, 304516005504,
  302727676800, 300934296320, 299135864064, 297332380032, 295523844224, 293710256640, 291891617280, 290067926144, 288239183232, 286405388544,
  284566542080, 282722643840, 280873693824, 279019692032, 277160638464, 275296533120, 273427376000, 271553167104, 269673906432, 267789593984,
  265900229760, 264005813760, 262106345984, 260201826432, 258292255104, 256377632000, 254457957120, 252533230464, 250603452032, 248668621824,
  246728739840, 244783806080, 242833820544, 240878783232, 238918694144, 236953553280, 234983360640, 233008116224, 231027820032, 229042472064,
  227052072320, 225056620800, 223056117504, 221050562432, 219039955584, 217024296960, 215003586560, 212977824384, 210947010432, 208911144704,
  206870227200, 204824257920, 202773236864, 200717164032, 198656039424, 196589863040, 194518634880, 192442354944, 190361023232, 188274639744,
  186183204480, 184086717440, 181985178624, 179878588032, 177766945664, 175650251520, 173528505600, 171401707904, 169269858432, 167132957184,
  164991004160, 162843999360, 160691942784, 158534834432, 156372674304, 154205462400, 152033198720, 149855883264, 147673516032, 145486097024,
  143293626240, 141096103680, 138893529344, 136685903232, 134473225344, 132255495680, 130032714240, 127804881024, 125571996032, 123334059264,
  121091070720, 118843030400, 116589938304, 114331794432, 112068598784, 109800351360, 107527052160, 105248701184, 102965298432, 100676843904,
  98383337600, 96084779520, 93781169664, 91472508032, 89158794624, 86840029440, 84516212480, 82187343744, 79853423232, 77514450944,
  75170426880, 72821351040, 70467223424, 68108044032, 65743812864, 63374529920, 61000195200, 58620808704, 56236370432, 53846880384,
  51452338560, 49052744960, 46648099584, 44238402432, 41823653504, 39403852800, 36979000320, 34549096064, 32114140032, 29674132224,
  27229072640, 24778961280, 22323798144, 19863583232, 17398316544, 14927998080, 12452627840, 9972205824, 7486732032, 4996206464,
  2500629120, 0]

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
[0, 356730754, 712742003, 1068033747, 1422605986, 1776458720, 2129591949, 2482005673, 2833699892, 3184674606,
  3534929815, 3884465519, 4233281718, 4581378412, 4928755601, 5275413285, 5621351464, 5966570138, 6311069307, 6654848972,
  6997909132, 7340249787, 7681870937, 8022772582, 8362954722, 8702417357, 9041160487, 9379184112, 9716488232, 10053072847,
  10388937958, 10724083564, 11058509665, 11392216261, 11725203352, 12057470938, 12389019019, 12719847595, 13049956666, 13379346232,
  13708016293, 14035966849, 14363197900, 14689709446, 15015501487, 15340574023, 15664927054, 15988560580, 16311474601, 16633669117,
  16955144128, 17275899634, 17595935635, 17915252130, 18233849120, 18551726605, 18868884585, 19185323060, 19501042029, 19816041493,
  20130321452, 20443881906, 20756722854, 21068844297, 21380246235, 21690928667, 22000891594, 22310135016, 22618658932, 22926463343,
  23233548248, 23539913648, 23845559542, 24150485931, 24454692815, 24758180193, 25060948066, 25362996433, 25664325295, 25964934651,
  26264824502, 26563994847, 26862445687, 27160177021, 27457188850, 27753481173, 28049053991, 28343907303, 28638041110, 28931455411,
  29224150207, 29516125497, 29807381282, 30097917561, 30387734335, 30676831604, 30965209367, 31252867625, 31539806378, 31826025626,
  32111525369, 32396305606, 32680366338, 32963707565, 33246329287, 33528231504, 33809414216, 34089877423, 34369621125, 34648645323,
  34926950016, 35204535204, 35481400887, 35757547066, 36032973740, 36307680909, 36581668574, 36854936734, 37127485390, 37399314542,
  37670424189, 37940814332, 38210484971, 38479436105, 38747667735, 39015179861, 39281972483, 39548045601, 39813399214, 40078033323,
  40341947928, 40605143029, 40867618626, 41129374719, 41390411308, 41650728393, 41910325974, 42169204051, 42427362624, 42684801692,
  42941521256, 43197521316, 43452801872, 43707362924, 43961204472, 44214326515, 44466729054, 44718412089, 44969375619, 45219619645,
  45469144166, 45717949183, 45966034695, 46213400702, 46460047204, 46705974201, 46951181694, 47195669682, 47439438164, 47682487141,
  47924816613, 48166426580, 48407317041, 48647487996, 48886939446, 49125671390, 49363683828, 49600976760, 49837550186, 50073404106,
  50308538520, 50542953427, 50776648828, 51009624722, 51241881110, 51473417991, 51704235365, 51934333232, 52163711592, 52392370445,
  52620309791, 52847529630, 53074029962, 53299810786, 53524872103, 53749213913, 53972836215, 54195739010, 54417922297, 54639386077,
  54860130349, 55080155114, 55299460371, 55518046121, 55735912363, 55953059098, 56169486325, 56385194045, 56600182258, 56814450964,
  57028000162, 57240829853, 57452940038, 57664330716, 57875001887, 58084953552, 58294185710, 58502698362, 58710491508, 58917565148,
  59123919283, 59329553912, 59534469036, 59738664655, 59942140769, 60144897379, 60346934485, 60548252086, 60748850184, 60948728778,
  61147887869, 61346327457, 61544047542, 61741048125, 61937329206, 62132890785, 62327732862, 62521855438, 62715258512, 62907942086,
  63099906159, 63291150731, 63481675803, 63671481375, 63860567447, 64048934019, 64236581092, 64423508665, 64609716739, 64795205314,
  64979974389, 65164023965, 65347354042, 65529964620, 65711855699, 65893027279, 66073479360, 66253211942, 66432225024, 66610518607,
  66788092690, 66964947273, 67141082356, 67316497939, 67491194022, 67665170604, 67838427685, 68010965265, 68182783343, 68353881919,
  68524260993, 68693920564, 68862860632, 69031081196, 69198582256, 69365363811, 69531425861, 69696768406, 69861391445, 70025294977,
  70188479002, 70350943520, 70512688529, 70673714030, 70834020021, 70993606503, 71152473474, 71310620934, 71468048883, 71624757320,
  71780746244, 71936015655, 72090565552, 72244395935, 72397506804, 72549898158, 72701569996, 72852522318, 73002755124, 73152268413,
  73301062185, 73449136439, 73596491176, 73743126395, 73889042095, 74034238277, 74178714940, 74322472085, 74465509711, 74607827818,
  74749426406, 74890305475, 75030465026, 75169905058, 75308625572, 75446626568, 75583908046, 75720470007, 75856312451, 75991435378,
  76125838789, 76259522685, 76392487066, 76524731933, 76656257287, 76787063129, 76917149459, 77046516279, 77175163589, 77303091390,
  77430299684, 77556788471, 77682557753, 77807607531, 77931937806, 78055548580, 78178439854, 78300611629, 78422063907, 78542796689,
  78662809977, 78782103772, 78900678076, 79018532891, 79135668218, 79252084058, 79367780413, 79482757284, 79597014673, 79710552582,
  79823371012, 79935469964, 80046849440, 80157509441, 80267449968, 80376671023, 80485172606, 80592954718, 80700017360, 80806360533,
  80911984237, 81016888472, 81121073239, 81224538538, 81327284369, 81429310731, 81530617624, 81631205047, 81731073000, 81830221482,
  81928650491, 82026360027, 82123350087, 82219620671, 82315171776, 82410003401, 82504115543, 82597508201, 82690181372, 82782135054,
  82873369244, 82963883939, 83053679137, 83142754835, 83231111030, 83318747719, 83405664898, 83491862565, 83577340717, 83662099350,
  83746138461, 83829458046, 83912058103, 83993938628, 84075099618, 84155541069, 84235262979, 84314265344, 84392548161, 84470111427,
  84546955139, 84623079294, 84698483889, 84773168922, 84847134390, 84920380291, 84992906622, 85064713382, 85135800568, 85206168178,
  85275816211, 85344744666, 85412953541, 85480442836, 85547212549, 85613262680, 85678593229, 85743204195, 85807095579, 85870267381,
  85932719602, 85994452242, 86055465303, 86115758786, 86175332693, 86234187026, 86292321787, 86349736979, 86406432605, 86462408667,
  86517665170, 86572202116, 86626019510, 86679117356, 86731495658, 86783154422, 86834093652, 86884313353, 86933813531, 86982594192,
  87030655342, 87077996987, 87124619134, 87170521790, 87215704961, 87260168654, 87303912877, 87346937637, 87389242942, 87430828799,
  87471695216, 87511842202, 87551269764, 87589977910, 87627966648, 87665235987, 87701785934, 87737616498, 87772727686, 87807119506,
  87840791967, 87873745075, 87905978838, 87937493263, 87968288357, 87998364127, 88027720579, 88056357719, 88084275552, 88111474083,
  88137953316, 88163713255, 88188753903, 88213075263, 88236677336, 88259560123, 88281723625, 88303167840, 88323892766, 88343898399,
  88363184736, 88381751771, 88399599496, 88416727903, 88433136981, 88448826719, 88463797103, 88478048118, 88491579747, 88504391973,
  88516484777, 88527858140, 88538512041, 88548446460, 88557661375, 88566156764, 88573932605, 88580988876, 88587325554, 88592942617,
  88597840043, 88602017809, 88605475893, 88608214274, 88610232931, 88611531843, 88612110990, 88611970352, 88611109912, 88609529651,
  88607229552, 88604209600, 88600469779, 88596010075, 88590830476, 88584930969, 88578311544, 88570972191, 88562912902, 88554133670,
  88544634489, 88534415355, 88523476265, 88511817217, 88499438211, 88486339247, 88472520329, 88457981460, 88442722646, 88426743894,
  88410045213, 88392626613, 88374488106, 88355629705, 88336051425, 88315753281, 88294735292, 88272997476, 88250539854, 88227362448,
  88203465281, 88178848377, 88153511763, 88127455465, 88100679512, 88073183933, 88044968759, 88016034022, 87986379754, 87956005988,
  87924912759, 87893100102, 87860568054, 87827316651, 87793345931, 87758655932, 87723246692, 87687118251, 87650270647, 87612703921,
  87574418112, 87535413260, 87495689405, 87455246587, 87414084846, 87372204221, 87329604751, 87286286474, 87242249428, 87197493650,
  87152019177, 87105826043, 87058914283, 87011283929, 86962935014, 86913867567, 86864081616, 86813577188, 86762354308, 86710412998,
  86657753278, 86604375165, 86550278675, 86495463820, 86439930610, 86383679050, 86326709142, 86269020886, 86210614277, 86151489306,
  86091645959, 86031084219, 85969804063, 85907805464, 85845088388, 85781652796, 85717498644, 85652625881, 85587034449, 85520724283,
  85453695310, 85385947451, 85317480618, 85248294713, 85178389631, 85107765255, 85036421459, 84964358106, 84891575047, 84818072120,
  84743849151, 84668905951, 84593242317, 84516858028, 84439752845, 84361926548, 84283378936, 84204109824, 84124119043, 84043406441,
  83961971881, 83879815247, 83796936434, 83713335351, 83629011922, 83543966085, 83458197791, 83371707005, 83284493705, 83196557881,
  83107899534, 83018518679, 82928415341, 82837589555, 82746041368, 82653770837, 82560778029, 82467063019, 82372625892, 82277466742,
  82181585672, 82084982790, 81987658215, 81889612071, 81790844490, 81691355610, 81591145576, 81490214539, 81388562654, 81286190082,
  81183096989, 81079283545, 80974749924, 80869496305, 80763522869, 80656829805, 80549417316, 80441285604, 80332434875, 80222865334,
  80112577187, 80001570640, 79889845899, 79777403170, 79664242662, 79550364583, 79435769139, 79320456533, 79204426966, 79087680636,
  78970217738, 78852038462, 78733142997, 78613531525, 78493204224, 78372161268, 78250402825, 78127929057, 78004740120, 77880836164,
  77756217335, 77630883772, 77504835607, 77378072962, 77250595950, 77122404675, 76993499233, 76863879708, 76733546175, 76602498697,
  76470737325, 76338262099, 76205073047, 76071170183, 75936553508, 75801223010, 75665178664, 75528420426, 75390948239, 75252762028,
  75113861702, 74974247152, 74833918251, 74692874854, 74551116794, 74408643885, 74265455920, 74121552670, 73976933884, 73831599286,
  73685548576, 73538781428, 73391297490, 73243096382, 73094177697, 72944540996, 72794185812, 72643111644, 72491317958, 72338804185,
  72185569719, 72031613916, 71876936090, 71721535515, 71565411419, 71408562986, 71250989350, 71092689594, 70933662747, 70773907781,
  70613423606, 70452209069, 70290262947, 70127583945, 69964170688, 69800021716, 69635135479, 69469510325, 69303144493, 69136036102,
  68968183135, 68799583422, 68630234619, 68460134171, 68289284202, 68117686879, 67945344250, 67772258201, 67598430666, 67423863540,
  67248559402, 67072519470, 66895745571, 66718239494, 66540002991, 66361037777, 66181345529, 66000927888, 65819786456, 65637922753,
  65455338306, 65272034606, 65088013105, 64903275218, 64717822322, 64531655708, 64344776677, 64157186491, 63968886374, 63779877512,
  63590161002, 63399737952, 63208609432, 63016776471, 62824240059, 62631001147, 62437060645, 62242419424, 62047078260, 61851037943,
  61654299222, 61456862804, 61258729355, 61059899499, 60860374493, 60660156109, 60459244713, 60257640740, 60055344467, 59852356125,
  59648676020, 59444304293, 59239241039, 59033487039, 58827042288, 58619906734, 58412080277, 58203562769, 57994354012, 57784453758,
  57573861841, 57362577910, 57150601561, 56937932338, 56724569870, 56510513590, 56295762876, 56080317194, 55864175805, 55647338356,
  55429804136, 55211572221, 54992641625, 54773011299, 54552680129, 54331647095, 54109910946, 53887470363, 53664323955, 53440470258,
  53215907908, 52990635287, 52764650701, 52537952373, 52310538708, 52082407900, 51853557652, 51623985998, 51393690783, 51162669583,
  50930920191, 50698439955, 50465226517, 50231276962, 49996588563, 49761158392, 49524983382, 49288060368, 49050386024, 48811956852,
  48572769235, 48332819404, 48092103429, 47850617229, 47608356504, 47365316958, 47121493901, 46876882435, 46631477441, 46385273565,
  46138265201, 45890446478, 45641811237, 45392353017, 45142065026, 44890940206, 44638971000, 44386149435, 44132467083, 43877915015,
  43622483750, 43366163200, 43108942596, 42850810441, 42591754317, 42331760818, 42070815393, 41808902145, 41546003589, 41282100282,
  41017170381, 40751188976, 40484126369, 40216588114, 39948582133, 39680095047, 39411107871, 39141628548, 38871654196, 38601275511,
  38330318192, 38058862525, 37786905499, 37514444060, 37241475114, 36967995522, 36694002103, 36419491630, 36144454929, 35868894586,
  35592807234, 35316189455, 35039037783, 34761348697, 34483112436, 34204331572, 33925002423, 33645121264, 33364684287, 33083681170,
  32802114472, 32519980229, 32237274385, 31953992832, 31670131395, 31385685831, 31100651823, 30815018057, 30528787006, 30241954133,
  29954514818, 29666464361, 29377797981, 29088598584, 28798934548, 28508624534, 28217678155, 27926075132, 27633809965, 27340892441,
  27047301472, 26753031264, 26458170935, 26162619291, 25866370152, 25569417242, 25271754124, 24973374242, 24674270918, 24374454450,
  24073900676, 23772602474, 23470552528, 23167761392, 22864203387, 22559870723, 22254774107, 21948886602, 21642257401, 21334839645,
  21026605079, 20717544697, 20407649221, 20096909155, 19785335609, 19472897671, 19159585061, 18845387237, 18530293320, 18214314621,
  17897417125, 17579588977, 17260817988, 16941125900, 16620483563, 16298825594, 15976192541, 15652557932, 15327884651, 15002198559,
  14675439495, 14347642883, 14018734327, 13688735029, 13357616197, 13025357008, 12691941553, 12357345558, 12021543546, 11684516619,
  11346241143, 11006692619, 10665847321, 10323672940, 9980165438, 9635269485, 9288953253, 8941183182, 8591923539, 8241136129,
  7888781173, 7534815115, 7179192530, 6821864079, 6462788316, 6101893377, 5739117463, 5374393547, 5007648106, 4638800451,
  4267762156, 3894434661, 3518712404, 3140464291, 2759549358, 2375805501, 1989043136, 1599039741, 1205523656, 808163102,
  406537614, 0]

private def eVec130 : List Nat :=
[0, 3897762, 7792069, 11682885, 15570174, 19453898, 23334022, 27210508, 31083319, 34952421,
  38817776, 42679348, 46537101, 50390999, 54241006, 58087086, 61929203, 65767321, 69601404, 73431417,
  77257325, 81079091, 84896681, 88710058, 92519188, 96324035, 100124565, 103920741, 107712530, 111499896,
  115282804, 119061220, 122835109, 126604436, 130369167, 134129267, 137884702, 141635437, 145381439, 149122673,
  152859105, 156590702, 160317428, 164039251, 167756136, 171468051, 175174961, 178876832, 182573632, 186265327,
  189951884, 193633269, 197309450, 200980393, 204646066, 208306435, 211961469, 215611133, 219255396, 222894225,
  226527587, 230155451, 233777784, 237394553, 241005727, 244611274, 248211162, 251805358, 255393831, 258976550,
  262553483, 266124598, 269689863, 273249249, 276802723, 280350253, 283891811, 287427363, 290956879, 294480329,
  297997682, 301508907, 305013973, 308512851, 312005509, 315491918, 318972047, 322445867, 325913347, 329374457,
  332829168, 336277450, 339719273, 343154607, 346583425, 350005695, 353421388, 356830477, 360232930, 363628720,
  367017818, 370400195, 373775822, 377144670, 380506711, 383861917, 387210259, 390551710, 393886240, 397213822,
  400534428, 403848030, 407154601, 410454113, 413746537, 417031848, 420310016, 423581016, 426844820, 430101401,
  433350732, 436592786, 439827536, 443054955, 446275018, 449487698, 452692967, 455890801, 459081172, 462264055,
  465439423, 468607251, 471767514, 474920184, 478065238, 481202648, 484332391, 487454440, 490568770, 493675357,
  496774175, 499865200, 502948406, 506023769, 509091265, 512150869, 515202556, 518246303, 521282085, 524309878,
  527329658, 530341401, 533345084, 536340683, 539328174, 542307535, 545278740, 548241768, 551196596, 554143199,
  557081556, 560011643, 562933438, 565846918, 568752061, 571648844, 574537244, 577417241, 580288811, 583151933,
  586006584, 588852744, 591690390, 594519501, 597340055, 600152031, 602955408, 605750165, 608536280, 611313733,
  614082503, 616842570, 619593911, 622336508, 625070340, 627795386, 630511626, 633219041, 635917610, 638607314,
  641288132, 643960045, 646623034, 649277079, 651922161, 654558261, 657185359, 659803437, 662412476, 665012456,
  667603360, 670185169, 672757864, 675321428, 677875841, 680421086, 682957145, 685483999, 688001632, 690510025,
  693009162, 695499023, 697979593, 700450854, 702912788, 705365380, 707808611, 710242465, 712666926, 715081977,
  717487601, 719883783, 722270505, 724647752, 727015508, 729373757, 731722483, 734061670, 736391304, 738711367,
  741021846, 743322725, 745613988, 747895622, 750167610, 752429938, 754682591, 756925556, 759158817, 761382360,
  763596171, 765800235, 767994539, 770179070, 772353812, 774518753, 776673878, 778819175, 780954631, 783080231,
  785195963, 787301813, 789397770, 791483820, 793559950, 795626149, 797682403, 799728700, 801765028, 803791376,
  805807730, 807814079, 809810412, 811796716, 813772981, 815739194, 817695345, 819641422, 821577415, 823503311,
  825419102, 827324774, 829220319, 831105726, 832980983, 834846082, 836701011, 838545760, 840380321, 842204682,
  844018834, 845822768, 847616474, 849399943, 851173165, 852936131, 854688832, 856431260, 858163405, 859885259,
  861596813, 863298059, 864988988, 866669592, 868339863, 869999792, 871649373, 873288597, 874917457, 876535944,
  878144052, 879741773, 881329100, 882906026, 884472543, 886028646, 887574326, 889109578, 890634394, 892148769,
  893652697, 895146170, 896629182, 898101729, 899563803, 901015400, 902456513, 903887136, 905307266, 906716895,
  908116020, 909504634, 910882733, 912250312, 913607366, 914953891, 916289882, 917615335, 918930244, 920234607,
  921528419, 922811676, 924084374, 925346510, 926598079, 927839079, 929069505, 930289355, 931498625, 932697312,
  933885414, 935062927, 936229848, 937386176, 938531906, 939667038, 940791569, 941905495, 943008816, 944101530,
  945183634, 946255127, 947316006, 948366271, 949405920, 950434952, 951453366, 952461159, 953458332, 954444883,
  955420813, 956386118, 957340801, 958284859, 959218293, 960141102, 961053286, 961954846, 962845780, 963726090,
  964595776, 965454838, 966303276, 967141092, 967968285, 968784858, 969590810, 970386142, 971170857, 971944955,
  972708437, 973461306, 974203562, 974935207, 975656243, 976366673, 977066497, 977755719, 978434340, 979102363,
  979759790, 980406623, 981042867, 981668522, 982283592, 982888080, 983481990, 984065323, 984638084, 985200276,
  985751903, 986292968, 986823475, 987343427, 987852829, 988351684, 988839998, 989317773, 989785015, 990241727,
  990687915, 991123584, 991548737, 991963379, 992367517, 992761154, 993144297, 993516949, 993879118, 994230808,
  994572024, 994902773, 995223060, 995532892, 995832274, 996121212, 996399713, 996667783, 996925429, 997172656,
  997409472, 997635883, 997851896, 998057518, 998252756, 998437617, 998612109, 998776239, 998930014, 999073441,
  999206529, 999329285, 999441717, 999543832, 999635640, 999717147, 999788363, 999849295, 999899952, 999940342,
  999970475, 999990358, 1000000000, 999999411, 999988599, 999967574, 999936344, 999894919, 999843308, 999781521,
  999709567, 999627456, 999535197, 999432801, 999320277, 999197635, 999064886, 998922039, 998769105, 998606094,
  998433016, 998249883, 998056705, 997853492, 997640255, 997417005, 997183754, 996940511, 996687289, 996424099,
  996150951, 995867858, 995574830, 995271880, 994959019, 994636259, 994303612, 993961089, 993608703, 993246466,
  992874390, 992492488, 992100772, 991699254, 991287947, 990866865, 990436018, 989995422, 989545087, 989085029,
  988615259, 988135791, 987646639, 987147816, 986639335, 986121210, 985593455, 985056084, 984509110, 983952548,
  983386412, 982810716, 982225474, 981630701, 981026411, 980412619, 979789339, 979156586, 978514375, 977862721,
  977201639, 976531145, 975851252, 975161977, 974463335, 973755341, 973038012, 972311362, 971575407, 970830163,
  970075646, 969311873, 968538858, 967756618, 966965170, 966164530, 965354713, 964535738, 963707619, 962870374,
  962024019, 961168572, 960304049, 959430467, 958547843, 957656194, 956755537, 955845890, 954927270, 953999694,
  953063179, 952117744, 951163406, 950200182, 949228091, 948247149, 947257376, 946258788, 945251405, 944235243,
  943210321, 942176658, 941134272, 940083180, 939023402, 937954956, 936877860, 935792133, 934697794, 933594861,
  932483353, 931363289, 930234687, 929097568, 927951949, 926797850, 925635289, 924464287, 923284862, 922097033,
  920900820, 919696242, 918483319, 917262070, 916032514, 914794671, 913548560, 912294202, 911031616, 909760821,
  908481838, 907194686, 905899385, 904595955, 903284416, 901964788, 900637091, 899301344, 897957569, 896605785,
  895246012, 893878271, 892502581, 891118964, 889727438, 888328026, 886920747, 885505622, 884082672, 882651918,
  881213381, 879767083, 878313045, 876851288, 875381835, 873904707, 872419926, 870927514, 869427494, 867919887,
  866404716, 864882004, 863351773, 861814045, 860268844, 858716193, 857156114, 855588631, 854013767, 852431544,
  850841987, 849245118, 847640962, 846029541, 844410879, 842785000, 841151928, 839511687, 837864299, 836209790,
  834548183, 832879503, 831203772, 829521016, 827831259, 826134524, 824430837, 822720221, 821002700, 819278300,
  817547044, 815808956, 814064062, 812312386, 810553952, 808788786, 807016910, 805238350, 803453132, 801661278,
  799862814, 798057765, 796246155, 794428008, 792603350, 790772206, 788934599, 787090555, 785240098, 783383253,
  781520044, 779650497, 777774637, 775892486, 774004072, 772109417, 770208547, 768301487, 766388260, 764468892,
  762543408, 760611831, 758674187, 756730500, 754780795, 752825095, 750863427, 748895813, 746922279, 744942849,
  742957547, 740966398, 738969427, 736966656, 734958112, 732943818, 730923797, 728898076, 726866677, 724829625,
  722786943, 720738657, 718684789, 716625365, 714560407, 712489941, 710413989, 708332575, 706245724, 704153458,
  702055803, 699952781, 697844416, 695730731, 693611751, 691487498, 689357996, 687223268, 685083338, 682938229,
  680787964, 678632567, 676472060, 674306467, 672135810, 669960112, 667779397, 665593688, 663403006, 661207376,
  659006819, 656801358, 654591016, 652375815, 650155792, 647930986, 645701432, 643467167, 641228228, 638984649,
  636736468, 634483719, 632226437, 629964658, 627698416, 625427745, 623152679, 620873253, 618589499, 616301451,
  614009142, 611712605, 609411873, 607106977, 604797949, 602484822, 600167627, 597846395, 595521157, 593191945,
  590858788, 588521717, 586180762, 583835954, 581487320, 579134892, 576778698, 574418768, 572055129, 569687811,
  567316842, 564942249, 562564061, 560182306, 557797010, 555408202, 553015908, 550620154, 548220968, 545818376,
  543412404, 541003078, 538590425, 536174468, 533755235, 531332750, 528907038, 526478123, 524046032, 521610787,
  519172414, 516730936, 514286378, 511838762, 509388113, 506934453, 504477807, 502018196, 499555645, 497090174,
  494621808, 492150567, 489676475, 487199552, 484719822, 482237305, 479752023, 477263997, 474773249, 472279799,
  469783668, 467284876, 464783445, 462279394, 459772744, 457263514, 454751724, 452237395, 449720546, 447201195,
  444679363, 442155068, 439628329, 437099165, 434567596, 432033638, 429497311, 426958633, 424417622, 421874295,
  419328672, 416780769, 414230603, 411678193, 409123556, 406566708, 404007667, 401446450, 398883073, 396317552,
  393749906, 391180149, 388608298, 386034369, 383458378, 380880341, 378300274, 375718192, 373134111, 370548046,
  367960013, 365370026, 362778101, 360184253, 357588495, 354990844, 352391313, 349789918, 347186672, 344581589,
  341974684, 339365971, 336755464, 334144957, 331534450, 328923943, 326313436, 323702929, 321092422, 318481915,
  315871408, 313260901, 310650394, 308039887, 305429380, 302818873, 300208366, 297597859, 294987352, 292376845,
  289766338, 287155831, 284545324, 281934817, 279324310, 276713803, 274103296, 271492789, 268882282, 266271775,
  263661268, 261050761, 258440254, 255829747, 253219240, 250608733, 247998226, 245387719, 242777212, 240166705,
  237556198, 234945691, 232335184, 229724677, 227114170, 224503663, 221893156, 219282649, 216672142, 214061635,
  211451128, 208840621, 206230114, 203619607, 201009100, 198398593, 195788086, 193177579, 190567072, 187956565,
  185346058, 182735551, 180125044, 177514537, 174904030, 172293523, 169683016, 167072509, 164462002, 161851495,
  159240988, 156630480, 154019972, 151409464, 148798956, 146188448, 143577940, 140967432, 138356924, 135746416,
  133135908, 130525400, 127914892, 125304384, 122693876, 120083368, 117472860, 114862352, 112251844, 109641336,
  107030828, 104420320, 101809812, 99199304, 96588796, 93978288, 91367780, 88757272, 86146764, 83536256,
  80925748, 78315240, 75704732, 73094224, 70483716, 67873208, 65262700, 62652192, 60041684, 57431176,
  54820668, 52210160, 49599652, 46989144, 44378636, 41768128, 39157620, 36547112, 33936604, 31326096,
  28715588, 26105080, 23494572, 20884064, 18273556, 15663048, 13052540, 10442032, 7831524, 5221016,
  2610508, 0]

private def u130 : List Nat :=
[0, 356730755, 712742004, 1068033748, 1422605987, 1776458721, 2129591950, 2482005674, 2833699893, 3184674607,
  3534929816, 3884465520, 4233281719, 4581378413, 4928755602, 5275413286, 5621351465, 5966570139, 6311069308, 6654848973,
  6997909133, 7340249788, 7681870938, 8022772583, 8362954723, 8702417358, 9041160488, 9379184113, 9716488233, 10053072848,
  10388937959, 10724083565, 11058509666, 11392216262, 11725203353, 12057470939, 12389019020, 12719847596, 13049956668, 13379346234,
  13708016295, 14035966851, 14363197902, 14689709448, 15015501489, 15340574025, 15664927056, 15988560582, 16311474603, 16633669119,
  16955144130, 17275899636, 17595935637, 17915252132, 18233849122, 18551726607, 18868884587, 19185323062, 19501042031, 19816041495,
  20130321454, 20443881908, 20756722856, 21068844299, 21380246237, 21690928669, 22000891596, 22310135018, 22618658934, 22926463345,
  23233548250, 23539913650, 23845559544, 24150485933, 24454692817, 24758180195, 25060948068, 25362996436, 25664325298, 25964934654,
  26264824505, 26563994850, 26862445690, 27160177024, 27457188853, 27753481176, 28049053994, 28343907306, 28638041113, 28931455414,
  29224150210, 29516125500, 29807381285, 30097917564, 30387734338, 30676831607, 30965209370, 31252867628, 31539806381, 31826025629,
  32111525372, 32396305609, 32680366341, 32963707568, 33246329290, 33528231507, 33809414219, 34089877426, 34369621128, 34648645326,
  34926950019, 35204535207, 35481400890, 35757547069, 36032973743, 36307680912, 36581668577, 36854936737, 37127485393, 37399314546,
  37670424193, 37940814336, 38210484975, 38479436109, 38747667739, 39015179865, 39281972487, 39548045605, 39813399218, 40078033327,
  40341947932, 40605143033, 40867618630, 41129374723, 41390411312, 41650728397, 41910325978, 42169204055, 42427362628, 42684801696,
  42941521260, 43197521320, 43452801876, 43707362928, 43961204476, 44214326519, 44466729058, 44718412093, 44969375623, 45219619649,
  45469144170, 45717949187, 45966034699, 46213400706, 46460047208, 46705974205, 46951181698, 47195669686, 47439438168, 47682487145,
  47924816617, 48166426584, 48407317045, 48647488000, 48886939450, 49125671395, 49363683833, 49600976765, 49837550191, 50073404111,
  50308538525, 50542953432, 50776648833, 51009624727, 51241881115, 51473417996, 51704235370, 51934333237, 52163711597, 52392370450,
  52620309796, 52847529635, 53074029967, 53299810791, 53524872108, 53749213918, 53972836220, 54195739015, 54417922302, 54639386082,
  54860130354, 55080155119, 55299460376, 55518046126, 55735912368, 55953059103, 56169486330, 56385194050, 56600182263, 56814450969,
  57028000167, 57240829858, 57452940043, 57664330721, 57875001892, 58084953557, 58294185715, 58502698367, 58710491513, 58917565153,
  59123919288, 59329553917, 59534469041, 59738664660, 59942140774, 60144897384, 60346934490, 60548252091, 60748850189, 60948728784,
  61147887875, 61346327463, 61544047548, 61741048131, 61937329212, 62132890791, 62327732868, 62521855444, 62715258518, 62907942092,
  63099906165, 63291150737, 63481675809, 63671481381, 63860567453, 64048934025, 64236581098, 64423508671, 64609716745, 64795205320,
  64979974395, 65164023971, 65347354048, 65529964626, 65711855705, 65893027285, 66073479366, 66253211948, 66432225030, 66610518613,
  66788092696, 66964947279, 67141082362, 67316497945, 67491194028, 67665170610, 67838427691, 68010965271, 68182783349, 68353881925,
  68524260999, 68693920570, 68862860638, 69031081202, 69198582262, 69365363817, 69531425867, 69696768412, 69861391451, 70025294983,
  70188479008, 70350943526, 70512688535, 70673714036, 70834020027, 70993606509, 71152473480, 71310620940, 71468048889, 71624757326,
  71780746250, 71936015661, 72090565558, 72244395941, 72397506810, 72549898164, 72701570002, 72852522324, 73002755131, 73152268420,
  73301062192, 73449136446, 73596491183, 73743126402, 73889042102, 74034238284, 74178714947, 74322472092, 74465509718, 74607827825,
  74749426413, 74890305482, 75030465033, 75169905065, 75308625579, 75446626575, 75583908053, 75720470014, 75856312458, 75991435385,
  76125838796, 76259522692, 76392487073, 76524731940, 76656257294, 76787063136, 76917149466, 77046516286, 77175163596, 77303091397,
  77430299691, 77556788478, 77682557760, 77807607538, 77931937813, 78055548587, 78178439861, 78300611636, 78422063914, 78542796696,
  78662809984, 78782103779, 78900678083, 79018532898, 79135668225, 79252084065, 79367780420, 79482757291, 79597014680, 79710552589,
  79823371019, 79935469971, 80046849447, 80157509448, 80267449975, 80376671030, 80485172613, 80592954725, 80700017367, 80806360540,
  80911984244, 81016888479, 81121073246, 81224538545, 81327284376, 81429310738, 81530617631, 81631205054, 81731073007, 81830221489,
  81928650498, 82026360034, 82123350094, 82219620678, 82315171783, 82410003408, 82504115550, 82597508208, 82690181379, 82782135061,
  82873369251, 82963883946, 83053679144, 83142754842, 83231111037, 83318747726, 83405664905, 83491862572, 83577340724, 83662099357,
  83746138468, 83829458053, 83912058110, 83993938635, 84075099625, 84155541076, 84235262986, 84314265351, 84392548168, 84470111434,
  84546955146, 84623079301, 84698483896, 84773168929, 84847134397, 84920380298, 84992906629, 85064713389, 85135800575, 85206168185,
  85275816218, 85344744673, 85412953548, 85480442843, 85547212556, 85613262687, 85678593236, 85743204202, 85807095586, 85870267388,
  85932719609, 85994452249, 86055465310, 86115758793, 86175332700, 86234187033, 86292321794, 86349736986, 86406432612, 86462408674,
  86517665177, 86572202123, 86626019517, 86679117363, 86731495665, 86783154429, 86834093659, 86884313360, 86933813538, 86982594199,
  87030655349, 87077996994, 87124619141, 87170521797, 87215704968, 87260168661, 87303912884, 87346937644, 87389242949, 87430828806,
  87471695223, 87511842209, 87551269771, 87589977917, 87627966655, 87665235994, 87701785941, 87737616505, 87772727693, 87807119513,
  87840791974, 87873745082, 87905978845, 87937493270, 87968288364, 87998364134, 88027720586, 88056357726, 88084275559, 88111474090,
  88137953323, 88163713262, 88188753910, 88213075270, 88236677343, 88259560130, 88281723632, 88303167847, 88323892773, 88343898406,
  88363184743, 88381751778, 88399599503, 88416727910, 88433136988, 88448826726, 88463797110, 88478048125, 88491579754, 88504391980,
  88516484784, 88527858147, 88538512048, 88548446467, 88557661382, 88566156771, 88573932612, 88580988883, 88587325561, 88592942624,
  88597840050, 88602017816, 88605475900, 88608214281, 88610232938, 88611531850, 88612110997, 88611970359, 88611109919, 88609529658,
  88607229559, 88604209607, 88600469786, 88596010082, 88590830483, 88584930976, 88578311551, 88570972198, 88562912909, 88554133677,
  88544634496, 88534415362, 88523476272, 88511817224, 88499438218, 88486339254, 88472520336, 88457981467, 88442722653, 88426743901,
  88410045220, 88392626620, 88374488113, 88355629712, 88336051432, 88315753288, 88294735299, 88272997483, 88250539861, 88227362455,
  88203465288, 88178848384, 88153511770, 88127455472, 88100679519, 88073183940, 88044968766, 88016034029, 87986379761, 87956005995,
  87924912766, 87893100109, 87860568061, 87827316658, 87793345938, 87758655939, 87723246699, 87687118258, 87650270654, 87612703928,
  87574418119, 87535413267, 87495689412, 87455246594, 87414084853, 87372204228, 87329604758, 87286286481, 87242249435, 87197493657,
  87152019184, 87105826050, 87058914290, 87011283936, 86962935021, 86913867574, 86864081623, 86813577195, 86762354315, 86710413005,
  86657753285, 86604375172, 86550278682, 86495463827, 86439930617, 86383679057, 86326709149, 86269020893, 86210614284, 86151489313,
  86091645966, 86031084226, 85969804070, 85907805471, 85845088395, 85781652803, 85717498651, 85652625888, 85587034456, 85520724290,
  85453695317, 85385947458, 85317480625, 85248294720, 85178389638, 85107765262, 85036421466, 84964358113, 84891575054, 84818072127,
  84743849158, 84668905958, 84593242324, 84516858035, 84439752852, 84361926555, 84283378943, 84204109831, 84124119050, 84043406448,
  83961971888, 83879815254, 83796936441, 83713335358, 83629011929, 83543966092, 83458197798, 83371707012, 83284493712, 83196557888,
  83107899541, 83018518686, 82928415348, 82837589562, 82746041375, 82653770844, 82560778036, 82467063025, 82372625898, 82277466748,
  82181585678, 82084982796, 81987658221, 81889612077, 81790844496, 81691355616, 81591145582, 81490214545, 81388562660, 81286190088,
  81183096995, 81079283551, 80974749930, 80869496311, 80763522875, 80656829811, 80549417322, 80441285610, 80332434881, 80222865340,
  80112577193, 80001570646, 79889845905, 79777403176, 79664242668, 79550364589, 79435769145, 79320456539, 79204426972, 79087680642,
  78970217744, 78852038468, 78733143003, 78613531531, 78493204230, 78372161274, 78250402831, 78127929063, 78004740126, 77880836170,
  77756217341, 77630883778, 77504835613, 77378072968, 77250595956, 77122404681, 76993499239, 76863879714, 76733546181, 76602498703,
  76470737331, 76338262105, 76205073053, 76071170189, 75936553514, 75801223016, 75665178670, 75528420432, 75390948245, 75252762034,
  75113861708, 74974247158, 74833918257, 74692874860, 74551116800, 74408643891, 74265455926, 74121552676, 73976933890, 73831599292,
  73685548582, 73538781434, 73391297496, 73243096388, 73094177703, 72944541001, 72794185817, 72643111649, 72491317963, 72338804190,
  72185569724, 72031613921, 71876936095, 71721535520, 71565411424, 71408562991, 71250989355, 71092689599, 70933662752, 70773907786,
  70613423611, 70452209074, 70290262952, 70127583950, 69964170693, 69800021721, 69635135484, 69469510330, 69303144498, 69136036107,
  68968183140, 68799583427, 68630234624, 68460134176, 68289284207, 68117686884, 67945344255, 67772258206, 67598430671, 67423863545,
  67248559407, 67072519475, 66895745576, 66718239499, 66540002996, 66361037782, 66181345534, 66000927893, 65819786461, 65637922758,
  65455338311, 65272034611, 65088013110, 64903275223, 64717822327, 64531655713, 64344776682, 64157186496, 63968886379, 63779877517,
  63590161007, 63399737957, 63208609437, 63016776476, 62824240064, 62631001152, 62437060650, 62242419429, 62047078265, 61851037947,
  61654299226, 61456862808, 61258729359, 61059899503, 60860374497, 60660156113, 60459244717, 60257640744, 60055344471, 59852356129,
  59648676024, 59444304297, 59239241043, 59033487043, 58827042292, 58619906738, 58412080281, 58203562773, 57994354016, 57784453762,
  57573861845, 57362577914, 57150601565, 56937932342, 56724569874, 56510513594, 56295762880, 56080317198, 55864175809, 55647338360,
  55429804140, 55211572225, 54992641629, 54773011303, 54552680133, 54331647099, 54109910950, 53887470367, 53664323959, 53440470262,
  53215907912, 52990635291, 52764650705, 52537952377, 52310538712, 52082407904, 51853557656, 51623986002, 51393690787, 51162669587,
  50930920195, 50698439959, 50465226521, 50231276966, 49996588567, 49761158396, 49524983386, 49288060371, 49050386027, 48811956855,
  48572769238, 48332819407, 48092103432, 47850617232, 47608356507, 47365316961, 47121493904, 46876882438, 46631477444, 46385273568,
  46138265204, 45890446481, 45641811240, 45392353020, 45142065029, 44890940209, 44638971003, 44386149438, 44132467086, 43877915018,
  43622483753, 43366163203, 43108942599, 42850810444, 42591754320, 42331760821, 42070815396, 41808902148, 41546003592, 41282100285,
  41017170384, 40751188979, 40484126372, 40216588117, 39948582136, 39680095050, 39411107874, 39141628551, 38871654199, 38601275514,
  38330318195, 38058862528, 37786905502, 37514444063, 37241475117, 36967995525, 36694002106, 36419491633, 36144454932, 35868894589,
  35592807237, 35316189458, 35039037785, 34761348699, 34483112438, 34204331574, 33925002425, 33645121266, 33364684289, 33083681172,
  32802114474, 32519980231, 32237274387, 31953992834, 31670131397, 31385685833, 31100651825, 30815018059, 30528787008, 30241954135,
  29954514820, 29666464363, 29377797983, 29088598586, 28798934550, 28508624536, 28217678157, 27926075134, 27633809967, 27340892443,
  27047301474, 26753031266, 26458170937, 26162619293, 25866370154, 25569417244, 25271754126, 24973374244, 24674270920, 24374454452,
  24073900678, 23772602476, 23470552530, 23167761394, 22864203389, 22559870725, 22254774109, 21948886604, 21642257403, 21334839647,
  21026605081, 20717544699, 20407649223, 20096909157, 19785335611, 19472897673, 19159585063, 18845387238, 18530293321, 18214314622,
  17897417126, 17579588978, 17260817989, 16941125901, 16620483564, 16298825595, 15976192542, 15652557933, 15327884652, 15002198560,
  14675439496, 14347642884, 14018734328, 13688735030, 13357616198, 13025357009, 12691941554, 12357345559, 12021543547, 11684516620,
  11346241144, 11006692620, 10665847322, 10323672941, 9980165439, 9635269486, 9288953254, 8941183183, 8591923540, 8241136130,
  7888781174, 7534815116, 7179192531, 6821864080, 6462788317, 6101893378, 5739117464, 5374393548, 5007648107, 4638800452,
  4267762157, 3894434662, 3518712405, 3140464292, 2759549359, 2375805502, 1989043137, 1599039742, 1205523657, 808163103,
  406537615, 0]

private def c170_m0 : List Nat :=
[0, 304845193, 609083719, 912715500, 1215740459, 1518158518, 1819969601, 2121173631, 2421770531, 2721760224,
  3021142635, 3319917687, 3618085304, 3915645411, 4212597932, 4508942792, 4804679915, 5099809227, 5394330653, 5688244118,
  5981549548, 6274246868, 6566336005, 6857816885, 7148689434, 7438953578, 7728609245, 8017656361, 8306094854, 8593924650,
  8881145678, 9167757865, 9453761138, 9739155426, 10023940658, 10308116761, 10591683665, 10874641298, 11156989590, 11438728469,
  11719857866, 12000377710, 12280287930, 12559588457, 12838279222, 13116360154, 13393831185, 13670692246, 13946943267, 14222584180,
  14497614917, 14772035409, 15045845589, 15319045388, 15591634740, 15863613576, 16134981830, 16405739435, 16675886324, 16945422430,
  17214347688, 17482662031, 17750365394, 18017457711, 18283938917, 18549808946, 18815067734, 19079715216, 19343751328, 19607176006,
  19869989186, 20132190804, 20393780796, 20654759100, 20915125652, 21174880390, 21434023251, 21692554173, 21950473094, 22207779952,
  22464474686, 22720557234, 22976027535, 23230885529, 23485131155, 23738764353, 23991785063, 24244193225, 24495988780, 24747171668,
  24997741831, 25247699210, 25497043746, 25745775381, 25993894057, 26241399717, 26488292303, 26734571757, 26980238023, 27225291045,
  27469730766, 27713557130, 27956770081, 28199369563, 28441355521, 28682727901, 28923486647, 29163631705, 29403163020, 29642080539,
  29880384208, 30118073973, 30355149782, 30591611581, 30827459318, 31062692940, 31297312395, 31531317632, 31764708599, 31997485244,
  32229647517, 32461195366, 32692128741, 32922447592, 33152151869, 33381241522, 33609716501, 33837576757, 34064822242, 34291452906,
  34517468701, 34742869579, 34967655491, 35191826390, 35415382229, 35638322960, 35860648536, 36082358910, 36303454036, 36523933867,
  36743798357, 36963047460, 37181681131, 37399699324, 37617101993, 37833889094, 38050060581, 38265616410, 38480556537, 38694880917,
  38908589506, 39121682260, 39334159135, 39546020087, 39757265073, 39967894050, 40177906975, 40387303804, 40596084495, 40804249006,
  41011797293, 41218729315, 41425045029, 41630744394, 41835827368, 42040293909, 42244143975, 42447377526, 42649994520, 42851994916,
  43053378674, 43254145753, 43454296112, 43653829712, 43852746512, 44051046473, 44248729554, 44445795717, 44642244922, 44838077130,
  45033292302, 45227890399, 45421871384, 45615235217, 45807981861, 46000111278, 46191623430, 46382518280, 46572795791, 46762455926,
  46951498648, 47139923921, 47327731709, 47514921976, 47701494686, 47887449804, 48072787294, 48257507122, 48441609253, 48625093653,
  48807960288, 48990209123, 49171840126, 49352853263, 49533248502, 49713025809, 49892185153, 50070726501, 50248649822, 50425955084,
  50602642257, 50778711309, 50954162211, 51128994932, 51303209442, 51476805713, 51649783715, 51822143419, 51993884797, 52165007821,
  52335512463, 52505398696, 52674666493, 52843315828, 53011346674, 53178759006, 53345552798, 53511728025, 53677284662, 53842222685,
  54006542070, 54170242793, 54333324831, 54495788162, 54657632762, 54818858610, 54979465685, 55139453965, 55298823429, 55457574056,
  55615705827, 55773218722, 55930112722, 56086387807, 56242043960, 56397081162, 56551499395, 56705298643, 56858478888, 57011040114,
  57162982304, 57314305443, 57465009516, 57615094507, 57764560402, 57913407187, 58061634848, 58209243372, 58356232745, 58502602955,
  58648353989, 58793485835, 58937998482, 59081891918, 59225166133, 59367821116, 59509856856, 59651273344, 59792070569, 59932248523,
  60071807196, 60210746580, 60349066667, 60486767448, 60623848915, 60760311061, 60896153878, 61031377360, 61165981499, 61299966289,
  61433331723, 61566077795, 61698204499, 61829711829, 61960599779, 62090868344, 62220517519, 62349547298, 62477957676, 62605748648,
  62732920209, 62859472354, 62985405078, 63110718376, 63235412243, 63359486674, 63482941665, 63605777210, 63727993305, 63849589944,
  63970567122, 64090924833, 64210663072, 64329781833, 64448281110, 64566160896, 64683421185, 64800061970, 64916083244, 65031484999,
  65146267227, 65260429919, 65373973066, 65486896659, 65599200687, 65710885139, 65821950004, 65932395269, 66042220922, 66151426950,
  66260013340, 66367980077, 66475327149, 66582054541, 66688162238, 66793650227, 66898518493, 67002767022, 67106395799, 67209404811,
  67311794043, 67413563481, 67514713111, 67615242920, 67715152895, 67814443022, 67913113289, 68011163684, 68108594195, 68205404811,
  68301595521, 68397166314, 68492117180, 68586448110, 68680159096, 68773250129, 68865721202, 68957572308, 69048803441, 69139414596,
  69229405767, 69318776951, 69407528145, 69495659346, 69583170553, 69670061765, 69756332981, 69841984203, 69927015432, 70011426671,
  70095217923, 70178389193, 70260940486, 70342871808, 70424183166, 70504874568, 70584946023, 70664397541, 70743229132, 70821440808,
  70899032582, 70976004467, 71052356478, 71128088631, 71203200941, 71277693426, 71351566105, 71424818996, 71497452120, 71569465498,
  71640859152, 71711633105, 71781787381, 71851322005, 71920237002, 71988532399, 72056208223, 72123264503, 72189701268, 72255518548,
  72320716373, 72385294776, 72449253789, 72512593445, 72575313778, 72637414823, 72698896616, 72759759193, 72820002591, 72879626848,
  72938632002, 72997018093, 73054785160, 73111933244, 73168462386, 73224372628, 73279664012, 73334336581, 73388390379, 73441825449,
  73494641835, 73546839582, 73598418734, 73649379338, 73699721438, 73749445081, 73798550313, 73847037180, 73894905728, 73942156005,
  73988788056, 74034801929, 74080197670, 74124975326, 74169134943, 74212676568, 74255600247, 74297906026, 74339593951, 74380664067,
  74421116419, 74460951051, 74500168008, 74538767333, 74576749069, 74614113258, 74650859941, 74686989160, 74722500954, 74757395362,
  74791672422, 74825332170, 74858374643, 74890799875, 74922607899, 74953798747, 74984372450, 75014329037, 75043668535, 75072390969,
  75100496364, 75127984742, 75154856122, 75181110523, 75206747961, 75231768450, 75256172001, 75279958623, 75303128322, 75325681101,
  75347616962, 75368935902, 75389637916, 75409722995, 75429191128, 75448042299, 75466276489, 75483893676, 75500893832, 75517276926,
  75533042923, 75548191783, 75562723460, 75576637905, 75589935063, 75602614872, 75614677266, 75626122172, 75636949511, 75647159196,
  75656751134, 75665725224, 75674081356, 75681819412, 75688939265, 75695440796, 75701323895, 75706588466, 75711234422, 75715261686,
  75718670190, 75721459874, 75723630685, 75725182580, 75726115522, 75726429483, 75726124442, 75725200385, 75723657306, 75721495205,
  75718714091, 75715313977, 75711294885, 75706656841, 75701399880, 75695524041, 75689029370, 75681915918, 75674183742, 75665832905,
  75656863476, 75647275530, 75637069147, 75626244411, 75614801411, 75602740241, 75590061000, 75576763790, 75562848718, 75548315895,
  75533165436, 75517397460, 75501012089, 75484009449, 75466389670, 75448152884, 75429299228, 75409828841, 75389741865, 75369038445,
  75347718727, 75325782864, 75303231008, 75280063313, 75256279936, 75231881036, 75206866772, 75181237307, 75154992804, 75128133429,
  75100659348, 75072570728, 75043867738, 75014550547, 74984619325, 74954074243, 74922915472, 74891143184, 74858757551, 74825758744,
  74792146935, 74757922295, 74723084995, 74687635206, 74651573098, 74614898840, 74577612601, 74539714547, 74501204845, 74462083660,
  74422351155, 74382007491, 74341052828, 74299487324, 74257311134, 74214524416, 74171127329, 74127120030, 74082502673, 74037275409,
  73991438384, 73944991743, 73897935625, 73850270166, 73801995501, 73753111760, 73703619069, 73653517549, 73602807316, 73551488481,
  73499561149, 73447025422, 73393881394, 73340129155, 73285768788, 73230800370, 73175223973, 73119039661, 73062247493, 73004847520,
  72946839788, 72888224336, 72829001196, 72769170391, 72708731937, 72647685841, 72586032102, 72523770710, 72460901647, 72397424884,
  72333340382, 72268648095, 72203347965, 72137439925, 72070923895, 72003799787, 71936067501, 71867726925, 71798777934, 71729220393,
  71659054152, 71588279050, 71516894911, 71444901545, 71372298750, 71299086306, 71225263981, 71150831525, 71075788674, 71000135146,
  70923870642, 70846994845, 70769507420, 70691408012, 70612696248, 70533371734, 70453434055, 70372882775, 70291717434, 70209937549,
  70127542612, 70044532089, 69960905420, 69876662017, 69791801263, 69706322510, 69620225078, 69533508254, 69446171290, 69358213400,
  69269633759, 69180431500, 69090605712, 69000155437, 68909079667, 68817377340, 68725047335, 68632088468, 68538499486, 68444279061,
  68349425779, 68253938131, 68157814501, 68061053139, 67963655516, 67865623083, 67766957635, 67667661116, 67567734904, 67467180357,
  67365998791, 67264191528, 67161759870, 67058705101, 66955028487, 66850731249, 66745814615, 66640279795, 66534127979, 66427360339,
  66319978001, 66211982046, 66103373590, 65994153784, 65884323652, 65773884170, 65662836407, 65551181384, 65438920132, 65326053803,
  65212583332, 65098509606, 64983833522, 64868556015, 64752677943, 64636200145, 64519123440, 64401448627, 64283176487, 64164307810,
  64044843367, 63924783879, 63804130047, 63682882583, 63561042180, 63438609571, 63315585408, 63191970228, 63067764610, 62942969113,
  62817584826, 62691611807, 62565050586, 62437901671, 62310165550, 62181842690, 62052933536, 61923438513, 61793358023, 61662692412,
  61531442040, 61399607244, 61267188339, 61134185619, 61000599354, 60866429756, 60731677050, 60596341439, 60460423102, 60323922194,
  60186838810, 60049173059, 59910925026, 59772094770, 59632682328, 59492687710, 59352110903, 59210951866, 59069210495, 58926886698,
  58783980359, 58640491334, 58496419453, 58351764519, 58206526824, 58060707059, 57914304846, 57767319864, 57619751676, 57471599814,
  57322863872, 57173543321, 57023637600, 56873146678, 56722069927, 56570406687, 56418156265, 56265317934, 56111890933, 55957874465,
  55803267800, 55648070069, 55492280365, 55335897746, 55178921335, 55021350111, 54863183012, 54704419046, 54545057067, 54385096227,
  54224535405, 54063373322, 53901608653, 53739240025, 53576266019, 53412685289, 53248496315, 53083697525, 52918287295, 52752263945,
  52585625873, 52418371285, 52250498328, 52082005089, 51912889793, 51743150504, 51572784913, 51401790963, 51230166453, 51057908976,
  50885016292, 50711485820, 50537315203, 50362501659, 50187042547, 50010935072, 49834176334, 49656763355, 49478693032, 49299962129,
  49120567320, 48940505158, 48759772071, 48578364370, 48396278196, 48213509689, 48030054687, 47845908863, 47661067718, 47475526570,
  47289280539, 47102324539, 46914653257, 46726261144, 46537142392, 46347290983, 46156700511, 45965364243, 45773275091, 45580425573,
  45386807777, 45192413316, 44997233268, 44801258143, 44604477732, 44406881053, 44208456231, 44009190339, 43809069209, 43608077146,
  43406196574, 43203407505, 42999685883, 42795576460, 42591077496, 42386248830, 42181117708, 41975589709, 41769663030, 41563331582,
  41356597790, 41149459795, 40941915717, 40733963655, 40525597302, 40316819109, 40107627115, 39898019339, 39687993779, 39477543889,
  39266663040, 39055358274, 38843636718, 38631477761, 38418874544, 38205843614, 37992378080, 37778480481, 37564172507, 37349418381,
  37134210960, 36918552736, 36702451136, 36485893955, 36268878764, 36051403093, 35833464465, 35615060360, 35396193333, 35176860835,
  34957055112, 34736773508, 34516018610, 34294787731, 34073088790, 33850908406, 33628227591, 33405054285, 33181385603, 32957312239,
  32732659889, 32507508836, 32281856066, 32055698522, 31829033106, 31601856677, 31374166051, 31145957997, 30917223338, 30687964657,
  30458178583, 30227861695, 29997010523, 29765621543, 29533684990, 29301203432, 29068173184, 28834590517, 28600451618, 28365746162,
  28130476704, 27894639275, 27658229816, 27421244214, 27183678289, 26945527793, 26706788406, 26467448809, 26227511470, 25986971846,
  25745825313, 25504067166, 25261692618, 25018784571, 24775411396, 24531391750, 24286735239, 24041421579, 23795445263, 23548816072,
  23301512912, 23053529983, 22804956395, 22555690948, 22305727456, 22055059634, 21803681038, 21551585105, 21298765150, 21045231462,
  20790959871, 20535943247, 20280174265, 20023663470, 19766385174, 19508331577, 19249513378, 18989903629, 18729551512, 18468410158,
  18206451300, 17943665922, 17680044734, 17415578227, 17150277499, 16884111626, 16617070313, 16349143005, 16080318808, 15810609018,
  15539979605, 15268418697, 14995914089, 14722487504, 14448109775, 14172715500, 13896345207, 13618972402, 13340559949, 13061133685,
  12780633426, 12499094571, 12216442698, 11932698981, 11647834599, 11361828699, 11074665339, 10786320211, 10496767801, 10205989175,
  9913960657, 9620657704, 9326056545, 9030124821, 8732858442, 8434202020, 8134123665, 7832589753, 7529564478, 7225009568,
  6918885158, 6611147600, 6301751365, 5990647003, 5677792941, 5363117175, 5046557749, 4728047455, 4407512567, 4084872159,
  3760037530, 3432909794, 3103382999, 2771325573, 2436595955, 2099031274, 1758440922, 1414600945, 1067237534, 716015330,
  360506703, 0]

private def c170_out : List Nat :=
[0, 298881638, 597163513, 894845600, 1191927876, 1488410317, 1784292898, 2079575596, 2374258387, 2668341247,
  2961824153, 3254707081, 3546990007, 3838672908, 4129755760, 4420238540, 4710121224, 4999403789, 5288086212, 5576168469,
  5863650538, 6150532395, 6436814017, 6722495381, 7007576464, 7292057243, 7575937695, 7859217798, 8141897528, 8423976863,
  8705455780, 8986334257, 9266612271, 9546289800, 9825366821, 10103843311, 10381719249, 10658994612, 10935669378, 11211743524,
  11487217029, 11762089870, 12036362026, 12310033474, 12583104193, 12855574161, 13127443356, 13398711757, 13669379342, 13939446089,
  14208911977, 14477776984, 14746041089, 15013704271, 15280766509, 15547227781, 15813088066, 16078347343, 16343005592, 16607062791,
  16870518920, 17133373958, 17395627884, 17657280678, 17918332319, 18178782787, 18438632061, 18697880122, 18956526949, 19214572521,
  19472016819, 19728859823, 19985101513, 20240741870, 20495780873, 20750218503, 21004054741, 21257289567, 21509922962, 21761954906,
  22013385380, 22264214366, 22514441844, 22764067795, 23013092201, 23261515043, 23509336302, 23756555960, 24003173998, 24249190398,
  24494605142, 24739418211, 24983629588, 25227239255, 25470247194, 25712653387, 25954457816, 26195660464, 26436261314, 26676260348,
  26915657549, 27154452900, 27392646384, 27630237984, 27867227683, 28103615464, 28339401311, 28574585208, 28809167138, 29043147084,
  29276525031, 29509300962, 29741474861, 29973046713, 30204016501, 30434384210, 30664149825, 30893313330, 31121874709, 31349833947,
  31577191029, 31803945940, 32030098665, 32255649189, 32480597497, 32704943574, 32928687406, 33151828978, 33374368276, 33596305285,
  33817639991, 34038372380, 34258502437, 34478030149, 34696955501, 34915278480, 35132999071, 35350117261, 35566633036, 35782546383,
  35997857287, 36212565735, 36426671714, 36640175210, 36853076210, 37065374700, 37277070667, 37488164097, 37698654977, 37908543294,
  38117829034, 38326512184, 38534592731, 38742070661, 38948945961, 39155218618, 39360888618, 39565955948, 39770420595, 39974282545,
  40177541785, 40380198302, 40582252082, 40783703112, 40984551378, 41184796868, 41384439567, 41583479463, 41781916542, 41979750791,
  42176982196, 42373610744, 42569636422, 42765059216, 42959879113, 43154096100, 43347710163, 43540721289, 43733129465, 43924934677,
  44116136913, 44306736159, 44496732402, 44686125629, 44874915827, 45063102982, 45250687082, 45437668114, 45624046065, 45809820922,
  45994992673, 46179561305, 46363526805, 46546889161, 46729648360, 46911804390, 47093357238, 47274306892, 47454653341, 47634396572,
  47813536573, 47992073333, 48170006840, 48347337082, 48524064048, 48700187726, 48875708106, 49050625176, 49224938925, 49398649343,
  49571756419, 49744260142, 49916160502, 50087457489, 50258151093, 50428241303, 50597728111, 50766611506, 50934891479, 51102568022,
  51269641124, 51436110778, 51601976974, 51767239704, 51931898960, 52095954733, 52259407016, 52422255801, 52584501080, 52746142846,
  52907181092, 53067615812, 53227446998, 53386674644, 53545298744, 53703319291, 53860736280, 54017549705, 54173759560, 54329365841,
  54484368542, 54638767659, 54792563187, 54945755122, 55098343460, 55250328196, 55401709328, 55552486851, 55702660763, 55852231060,
  56001197740, 56149560799, 56297320236, 56444476048, 56591028234, 56736976791, 56882321719, 57027063015, 57171200679, 57314734709,
  57457665105, 57599991866, 57741714992, 57882834482, 58023350337, 58163262556, 58302571140, 58441276089, 58579377403, 58716875083,
  58853769130, 58990059545, 59125746329, 59260829484, 59395309010, 59529184909, 59662457182, 59795125831, 59927190857, 60058652262,
  60189510047, 60319764215, 60449414767, 60578461705, 60706905030, 60834744744, 60961980849, 61088613347, 61214642239, 61340067526,
  61464889210, 61589107293, 61712721775, 61835732658, 61958139942, 62079943628, 62201143717, 62321740208, 62441733102, 62561122399,
  62679908098, 62798090198, 62915668698, 63032643597, 63149014892, 63264782581, 63379946661, 63494507129, 63608463981, 63721817213,
  63834566819, 63946712794, 64058255132, 64169193826, 64279528868, 64389260249, 64498387959, 64606911989, 64714832328, 64822148965,
  64928861887, 65034971083, 65140476540, 65245378245, 65349676184, 65453370344, 65556460711, 65658947271, 65760830010, 65862108913,
  65962783967, 66062855157, 66162322469, 66261185889, 66359445402, 66457100995, 66554152654, 66650600365, 66746444116, 66841683893,
  66936319683, 67030351474, 67123779254, 67216603011, 67308822735, 67400438414, 67491450038, 67581857597, 67671661082, 67760860485,
  67849455797, 67937447010, 68024834117, 68111617112, 68197795989, 68283370743, 68368341369, 68452707864, 68536470224, 68619628447,
  68702182531, 68784132475, 68865478279, 68946219943, 69026357468, 69105890857, 69184820112, 69263145236, 69340866234, 69417983110,
  69494495871, 69570404523, 69645709073, 69720409530, 69794505902, 69867998199, 69940886431, 70013170610, 70084850748, 70155926858,
  70226398953, 70296267047, 70365531156, 70434191295, 70502247481, 70569699731, 70636548064, 70702792498, 70768433052, 70833469747,
  70897902603, 70961731642, 71024956886, 71087578358, 71149596081, 71211010080, 71271820378, 71332027002, 71391629976, 71450629328,
  71509025084, 71566817272, 71624005920, 71680591056, 71736572709, 71791950909, 71846725685, 71900897068, 71954465088, 72007429777,
  72059791165, 72111549284, 72162704165, 72213255841, 72263204343, 72312549704, 72361291956, 72409431131, 72456967262, 72503900381,
  72550230520, 72595957711, 72641081987, 72685603379, 72729521919, 72772837638, 72815550567, 72857660737, 72899168178, 72940072920,
  72980374993, 73020074425, 73059171244, 73097665477, 73135557151, 73172846292, 73209532925, 73245617074, 73281098763, 73315978013,
  73350254845, 73383929279, 73417001334, 73449471027, 73481338374, 73512603389, 73543266085, 73573326474, 73602784564, 73631640364,
  73659893879, 73687545114, 73714594070, 73741040747, 73766885142, 73792127251, 73816767066, 73840804577, 73864239771, 73887072633,
  73909303144, 73930931284, 73951957027, 73972380346, 73992201209, 74011419581, 74030035424, 74048048694, 74065459345, 74082267326,
  74098472581, 74114075049, 74129074666, 74143471361, 74157265058, 74170455676, 74183043128, 74195027320, 74206408151, 74217185515,
  74227359297, 74236929375, 74245895618, 74254257886, 74262016031, 74269169912, 74275719398, 74281664370, 74287004720, 74291740348,
  74295871163, 74299397082, 74302318029, 74304633937, 74306344747, 74307450406, 74307950869, 74307846098, 74307136063, 74305820739,
  74303900110, 74301374165, 74298242900, 74294506317, 74290164424, 74285217235, 74279664770, 74273507054, 74266744118, 74259375999,
  74251402740, 74242824389, 74233640998, 74223852625, 74213459333, 74202461188, 74190858261, 74178650627, 74165838365, 74152421559,
  74138400296, 74123774666, 74108544764, 74092710687, 74076272537, 74059230418, 74041584437, 74023334705, 74004481335, 73985024443,
  73964964147, 73944300570, 73923033835, 73901164066, 73878691391, 73855615939, 73831937840, 73807657227, 73782774233, 73757288994,
  73731201646, 73704512326, 73677221173, 73649328326, 73620833924, 73591738108, 73562041019, 73531742797, 73500843584, 73469343520,
  73437242747, 73404541405, 73371239634, 73337337574, 73302835364, 73267733142, 73232031045, 73195729210, 73158827771, 73121326861,
  73083226613, 73044527156, 73005228619, 72965331129, 72924834809, 72883739785, 72842046185, 72799754135, 72756863756, 72713375168,
  72669288485, 72624603820, 72579321281, 72533440971, 72486962994, 72439887448, 72392214427, 72343944021, 72295076313, 72245611382,
  72195549302, 72144890142, 72093633964, 72041780826, 71989330779, 71936283869, 71882640135, 71828399609, 71773562318, 71718128280,
  71662097510, 71605470015, 71548245794, 71490424839, 71432007133, 71372992652, 71313381362, 71253173221, 71192368178, 71130966173,
  71068967135, 71006370985, 70943177634, 70879386982, 70814998917, 70750013320, 70684430058, 70618248987, 70551469951, 70484092782,
  70416117298, 70347543306, 70278370598, 70208598953, 70138228135, 70067257895, 69995687967, 69923518070, 69850747907, 69777377165,
  69703405513, 69628832603, 69553658068, 69477881521, 69401502558, 69324520752, 69246935657, 69168746805, 69089953705, 69010555843,
  68930552678, 68849943646, 68768728155, 68686905586, 68604475290, 68521436587, 68437788767, 68353531085, 68268662762, 68183182981,
  68097090885, 68010385577, 67923066115, 67835131509, 67746580720, 67657412655, 67567626163, 67477220029, 67386192969, 67294543623,
  67202270547, 67109372202, 67015846941, 66921692984, 66826911747, 66731504630, 66635473374, 66538819872, 66441545450, 66343651414,
  66245139029, 66146009565, 66046264274, 65945904391, 65844931130, 65743345663, 65641149168, 65538342805, 65434927717, 65330905026,
  65226275810, 65121041102, 65015201970, 64908759518, 64801714722, 64694068512, 64585821910, 64476975890, 64367531438, 64257489659,
  64146851443, 64035617632, 63923789077, 63811366669, 63698351221, 63584743528, 63470544364, 63355754486, 63240374630, 63124405544,
  63007847955, 62890702542, 62772969963, 62654650888, 62535745967, 62416255893, 62296181276, 62175522611, 62054280437, 61932455272,
  61810048164, 61687059131, 61563488663, 61439337229, 61314605276, 61189293232, 61063401504, 60936930477, 60809880514, 60682251924,
  60554045027, 60425260123, 60295897490, 60165957383, 60035440036, 59904345623, 59772674333, 59640426331, 59507601761, 59374200742,
  59240223332, 59105669604, 58970539607, 58834833367, 58698550883, 58561692132, 58424257065, 58286245608, 58147657621, 58008492979,
  57868751531, 57728433100, 57587537483, 57446064449, 57304014256, 57161387563, 57018183958, 56874403089, 56730044486, 56585107650,
  56439592141, 56293497399, 56146822832, 55999568377, 55851733375, 55703317135, 55554318933, 55404738011, 55254573577, 55103824805,
  54952490933, 54800571063, 54648064259, 54494969548, 54341286025, 54187012639, 54032148299, 53876691983, 53720642518, 53563999025,
  53406760357, 53248925205, 53090492217, 52931459992, 52771827083, 52611592117, 52450753545, 52289309769, 52127259137, 51964599943,
  51801330557, 51637449159, 51472953870, 51307842750, 51142113998, 50975765652, 50808795377, 50641201090, 50472980565, 50304131370,
  50134651239, 49964537566, 49793787969, 49622399641, 49450369916, 49277695976, 49104374895, 48930403671, 48755779177, 48580498154,
  48404557251, 48227952998, 48050681799, 47872739942, 47694123545, 47514828724, 47334851294, 47154186906, 46972831038, 46790778985,
  46608025845, 46424566509, 46240395643, 46055507675, 45869896775, 45683556903, 45496481632, 45308664207, 45120097518, 44930774064,
  44740685910, 44549824647, 44358181334, 44165746460, 43972509794, 43778460335, 43583586186, 43387874401, 43191310791, 42993879641,
  42795563356, 42596341927, 42396191279, 42195652830, 41994724840, 41793467148, 41591907000, 41389949975, 41187594270, 40984833796,
  40781670978, 40578103957, 40374130853, 40169749765, 39964954386, 39759747167, 39554126147, 39348089345, 39141634759, 38934755843,
  38727445968, 38519712176, 38311561594, 38102973611, 37893941368, 37684481412, 37474586852, 37264260227, 37053523227, 36842340075,
  36630703628, 36418616378, 36206085752, 35993099545, 35779655328, 35565750631, 35351382977, 35136549846, 34921253793, 34705492269,
  34489257520, 34272546890, 34055362966, 33837703061, 33619575094, 33400965684, 33181855843, 32962253511, 32742155803, 32521653413,
  32300572037, 32078991958, 31856910162, 31634323592, 31411229150, 31187623695, 30963504043, 30738866963, 30513703278, 30288015571,
  30061800471, 29835054557, 29607774359, 29379956353, 29151590774, 28922680190, 28693220916, 28463209223, 28232641298, 28001506816,
  27769808332, 27537541877, 27304703392, 27071288764, 26837293813, 26602714291, 26367545878, 26131777255, 25895410890, 25658442240,
  25420866681, 25182679508, 24943875934, 24704538861, 24464736660, 24224287988, 23983202451, 23741459765, 23499054423, 23255996206,
  23012264020, 22767852065, 22522849451, 22277154978, 22030762459, 21783665611, 21535857989, 21287333030, 21038084049, 20788121335,
  20537420718, 20285975068, 20033777060, 19780837239, 19527129917, 19272647294, 19017400069, 18761361294, 18504580151, 18247009771,
  17988621887, 17729407483, 17469357269, 17208461736, 16946731982, 16684137083, 16420666744, 16156310410, 15891057187, 15624918371,
  15357859932, 15089869998, 14820936364, 14551080753, 14280273998, 14008450697, 13735651378, 13461849547, 13187008068, 12911152778,
  12634223493, 12356255612, 12077174713, 11797001970, 11515708562, 11233273636, 10949681250, 10664907096, 10378925660, 10091718008,
  9803260464, 9513528485, 9222498300, 8930137550, 8636442145, 8341356697, 8044849316, 7746886378, 7447432077, 7146448141,
  6843894705, 6539728121, 6233902860, 5926369472, 5617086384, 5305981592, 4992993140, 4678053820, 4361089906, 4042020472,
  3720756817, 3397200055, 3071244234, 2742757782, 2411599138, 2077605431, 1740586053, 1400317050, 1056524613, 708873382,
  356935729, 0]

private def c171_out : List Nat :=
[0, 296865376, 593134491, 888807328, 1183883871, 1478364104, 1772248010, 2065535574, 2358226780, 2650321611,
  2941820052, 3232722086, 3523027698, 3812736871, 4101849590, 4390365839, 4678285602, 4965608864, 5252335608, 5538465819,
  5823999481, 6108936578, 6393277094, 6677021014, 6960168322, 7242719003, 7524673041, 7806030421, 8086791126, 8366955142,
  8646522453, 8925493043, 9203866898, 9481644001, 9758824338, 10035407893, 10311394651, 10586784596, 10861577713, 11135773988,
  11409373405, 11682375948, 11954781603, 12226590355, 12497802189, 12768417089, 13038435041, 13307856030, 13576680041, 13844907059,
  14112537070, 14379570058, 14646006009, 14911844908, 15177086741, 15441731493, 15705779150, 15969229697, 16232083120, 16494339404,
  16755998535, 17017060498, 17277525280, 17537392866, 17796663242, 18055336394, 18313412308, 18570890970, 18827772366, 19084056482,
  19339743304, 19594832818, 19849325011, 20103219869, 20356517379, 20609217527, 20861320299, 21112825682, 21363733663, 21614044229,
  21863757366, 22112873061, 22361391301, 22609312073, 22856635364, 23103361161, 23349489451, 23595020221, 23839953459, 24084289152,
  24328027288, 24571167854, 24813710837, 25055656226, 25297004007, 25537754169, 25777906700, 26017461587, 26256418819, 26494778383,
  26732540268, 26969704462, 27206270953, 27442239729, 27677610779, 27912384091, 28146559654, 28380137457, 28613117488, 28845499736,
  29077284190, 29308470838, 29539059670, 29769050675, 29998443841, 30227239158, 30455436615, 30683036202, 30910037907, 31136441720,
  31362247631, 31587455629, 31812065704, 32036077845, 32259492042, 32482308284, 32704526562, 32926146865, 33147169183, 33367593506,
  33587419824, 33806648127, 34025278404, 34243310646, 34460744843, 34677580985, 34893819062, 35109459064, 35324500981, 35538944804,
  35752790522, 35966038126, 36178687605, 36390738950, 36602192151, 36813047198, 37023304081, 37232962790, 37442023315, 37650485646,
  37858349772, 38065615684, 38272283372, 38478352825, 38683824033, 38888696986, 39092971674, 39296648086, 39499726212, 39702206041,
  39904087563, 40105370768, 40306055645, 40506142184, 40705630374, 40904520204, 41102811664, 41300504744, 41497599432, 41694095718,
  41889993591, 42085293041, 42279994057, 42474096628, 42667600743, 42860506392, 43052813564, 43244522248, 43435632434, 43626144110,
  43816057266, 44005371892, 44194087977, 44382205510, 44569724480, 44756644877, 44942966690, 45128689909, 45313814524, 45498340524,
  45682267898, 45865596637, 46048326730, 46230458167, 46411990937, 46592925031, 46773260439, 46952997151, 47132135157, 47310674447,
  47488615012, 47665956842, 47842699928, 48018844260, 48194389830, 48369336628, 48543684645, 48717433872, 48890584301, 49063135923,
  49235088729, 49406442711, 49577197861, 49747354170, 49916911631, 50085870236, 50254229977, 50421990847, 50589152838, 50755715944,
  50921680157, 51087045470, 51251811877, 51415979371, 51579547945, 51742517594, 51904888311, 52066660091, 52227832928, 52388406816,
  52548381751, 52707757727, 52866534739, 53024712782, 53182291852, 53339271944, 53495653054, 53651435179, 53806618314, 53961202456,
  54115187601, 54268573746, 54421360888, 54573549025, 54725138153, 54876128270, 55026519374, 55176311463, 55325504535, 55474098588,
  55622093620, 55769489630, 55916286617, 56062484579, 56208083516, 56353083427, 56497484312, 56641286170, 56784489001, 56927092805,
  57069097581, 57210503330, 57351310052, 57491517748, 57631126418, 57770136063, 57908546684, 58046358281, 58183570855, 58320184408,
  58456198940, 58591614453, 58726430948, 58860648426, 58994266889, 59127286338, 59259706774, 59391528199, 59522750614, 59653374020,
  59783398419, 59912823812, 60041650200, 60169877584, 60297505966, 60424535346, 60550965725, 60676797104, 60802029484, 60926662865,
  61050697247, 61174132631, 61296969016, 61419206402, 61540844788, 61661884173, 61782324556, 61902165935, 62021408308, 62140051673,
  62258096027, 62375541367, 62492387689, 62608634989, 62724283262, 62839332503, 62953782706, 63067633865, 63180885972, 63293539020,
  63405592999, 63517047900, 63627903713, 63738160427, 63847818030, 63956876509, 64065335852, 64173196046, 64280457076, 64387118929,
  64493181590, 64598645045, 64703509279, 64807774276, 64911440021, 65014506499, 65116973695, 65218841593, 65320110177, 65420779432,
  65520849343, 65620319894, 65719191071, 65817462858, 65915135241, 66012208206, 66108681738, 66204555823, 66299830448, 66394505600,
  66488581266, 66582057434, 66674934092, 66767211228, 66858888832, 66949966893, 67040445401, 67130324346, 67219603720, 67308283515,
  67396363723, 67483844337, 67570725350, 67657006757, 67742688553, 67827770733, 67912253293, 67996136231, 68079419544, 68162103230,
  68244187288, 68325671718, 68406556521, 68486841698, 68566527251, 68645613182, 68724099495, 68801986195, 68879273286, 68955960774,
  69032048665, 69107536967, 69182425688, 69256714836, 69330404421, 69403494454, 69475984945, 69547875906, 69619167349, 69689859288,
  69759951736, 69829444709, 69898338221, 69966632289, 70034326929, 70101422158, 70167917995, 70233814458, 70299111567, 70363809341,
  70427907801, 70491406969, 70554306866, 70616607514, 70678308936, 70739411155, 70799914196, 70859818083, 70919122841, 70977828495,
  71035935072, 71093442598, 71150351099, 71206660603, 71262371138, 71317482731, 71371995410, 71425909204, 71479224142, 71531940252,
  71584057564, 71635576106, 71686495908, 71736816999, 71786539409, 71835663167, 71884188303, 71932114845, 71979442823, 72026172265,
  72072303201, 72117835659, 72162769667, 72207105253, 72250842444, 72293981268, 72336521751, 72378463919, 72419807798, 72460553412,
  72500700786, 72540249943, 72579200905, 72617553695, 72655308332, 72692464837, 72729023229, 72764983525, 72800345741, 72835109893,
  72869275995, 72902844059, 72935814096, 72968186115, 72999960125, 73031136131, 73061714138, 73091694148, 73121076162, 73149860178,
  73178046193, 73205634201, 73232624193, 73259016158, 73284810084, 73310005954, 73334603750, 73358603449, 73382005028, 73404808458,
  73427013708, 73448620744, 73469629527, 73490040016, 73509852165, 73529065924, 73547681238, 73565698049, 73583116294, 73599935905,
  73616156808, 73631778925, 73646802172, 73661226459, 73675051690, 73688277762, 73700904565, 73712931983, 73724359891, 73735188156,
  73745416637, 73755045183, 73764073651, 73772501909, 73780329832, 73787557307, 73794184232, 73800210513, 73805636063, 73810460805,
  73814684668, 73818307589, 73821329513, 73823750391, 73825570182, 73826788851, 73827406371, 73827422721, 73826837886, 73825651858,
  73823864635, 73821476221, 73818486625, 73814895864, 73810703958, 73805910933, 73800516821, 73794521659, 73787925491, 73780728365,
  73772930333, 73764531452, 73755531785, 73745931397, 73735730358, 73724928743, 73713526629, 73701524098, 73688921236, 73675718132,
  73661914878, 73647511569, 73632508305, 73616905187, 73600702320, 73583899812, 73566497774, 73548496318, 73529895558, 73510695615,
  73490896608, 73470498659, 73449501890, 73427906427, 73405712397, 73382919927, 73359529148, 73335540190, 73310953185, 73285768266,
  73259985567, 73233605221, 73206627364, 73179052132, 73150879660, 73122110083, 73092743538, 73062780160, 73032220085, 73001063448,
  72969310384, 72936961026, 72904015508, 72870473962, 72836336520, 72801603312, 72766274467, 72730350112, 72693830373, 72656715373,
  72619005235, 72580700080, 72541800025, 72502305189, 72462215694, 72421531659, 72380253199, 72338380427, 72295913451, 72252852377,
  72209197306, 72164948336, 72120105562, 72074669077, 72028638968, 71982015317, 71934798202, 71886987695, 71838583862, 71789586766,
  71739996464, 71689813005, 71639036435, 71587666792, 71535704109, 71483148411, 71429999719, 71376258045, 71321923396, 71266995773,
  71211475169, 71155361569, 71098654950, 71041355280, 70983462520, 70924976622, 70865897529, 70806225174, 70745959481, 70685100364,
  70623647728, 70561601468, 70498961466, 70435727596, 70371899720, 70307477689, 70242461341, 70176850502, 70110644986, 70043844594,
  69976449113, 69908458317, 69839871966, 69770689805, 69700911564, 69630536958, 69559565685, 69487997428, 69415831852, 69343068604,
  69269707314, 69195747592, 69121189029, 69046031197, 68970273646, 68893915905, 68816957480, 68739397854, 68661236486, 68582472808,
  68503106228, 68423136124, 68342561846, 68261382714, 68179598017, 68097207010, 68014208914, 67930602912, 67846388149, 67761563728,
  67676128709, 67590082105, 67503422880, 67416149943, 67328262147, 67239758281, 67150637067, 67060897152, 66970537098, 66879555373,
  66787950340, 66695720229, 66602866437, 66509390344, 66415293312, 66320577043, 66225243390, 66129293642, 66032729071, 65935550905,
  65837760380, 65739358713, 65640347103, 65540726731, 65440498735, 65339664259, 65238224430, 65136180357, 65033533130, 64930283795,
  64826433353, 64721982840, 64616933327, 64511285760, 64405041038, 64298200152, 64190764047, 64082733677, 63974110118, 63864894229,
  63755086823, 63644688723, 63533700791, 63422123812, 63309958552, 63197205758, 63083866159, 62969940465, 62855429396, 62740333653,
  62624653887, 62508390732, 62391544831, 62274116808, 62156107330, 62037516983, 61918346236, 61798595604, 61678265581, 61557357188,
  61435870422, 61313805749, 61191163615, 61067944444, 60944148641, 60819776590, 60694828654, 60569305174, 60443206437, 60316532742,
  60189284368, 60061461571, 59933064585, 59804093624, 59674548842, 59544430407, 59413738465, 59282473140, 59150634532, 59018222680,
  58885237639, 58751679438, 58617548085, 58482843562, 58347565827, 58211714814, 58075290431, 57938292522, 57800720945, 57662575532,
  57523856090, 57384562399, 57244694213, 57104251772, 56963235713, 56821645611, 56679481098, 56536741691, 56393426876, 56249536200,
  56105069090, 55960024941, 55814403673, 55668204616, 55521427066, 55374070287, 55226133510, 55077615932, 54928516716, 54778835089,
  54628570141, 54477720927, 54326286464, 54174265837, 54021657984, 53868461806, 53714676273, 53560300201, 53405332703, 53249772622,
  53093618643, 52936869405, 52779523502, 52621579480, 52463035957, 52303891381, 52144144147, 51983792597, 51822835021, 51661269784,
  51499095062, 51336308971, 51172909568, 51008895048, 50844263446, 50679012426, 50513139903, 50346643648, 50179521229, 50011770379,
  49843388493, 49674373187, 49504721657, 49334431238, 49163499112, 48991922357, 48819697974, 48646822839, 48473293698, 48299107204,
  48124259892, 47948748174, 47772568343, 47595716525, 47418188846, 47239981128, 47061089033, 46881508051, 46701233490, 46520260460,
  46338583867, 46156198392, 45973098481, 45789278323, 45604731898, 45419452799, 45233434296, 45046669304, 44859150349, 44670869526,
  44481818460, 44291988245, 44101369408, 43909951761, 43717724349, 43524675329, 43330791811, 43136059671, 42940463267, 42743985088,
  42546605223, 42348299717, 42149608141, 41950528764, 41751059846, 41551261226, 41351160150, 41150662197, 40949765564, 40748464162,
  40546760416, 40344652467, 40142138435, 39939216419, 39735880112, 39532131965, 39327970017, 39123392287, 38918396773, 38712976929,
  38507126126, 38300851406, 38094159896, 37887030985, 37679457814, 37471456930, 37263021442, 37054153889, 36844875960, 36635151880,
  36424974505, 36214346327, 36003274773, 35791747638, 35579762492, 35367316867, 35154408285, 34941034226, 34727197245, 34512894792,
  34298119114, 34082867555, 33867142703, 33650941870, 33434272975, 33217122637, 32999471868, 32781328608, 32562689972, 32343646654,
  32124024350, 31903903343, 31683280618, 31462153120, 31240517750, 31018371367, 30795710786, 30572532778, 30348828164, 30124599529,
  29899843501, 29674556659, 29448735533, 29222376599, 28995470091, 28768018579, 28540018377, 28311465756, 28082356903, 27852681493,
  27622442081, 27391634698, 27160255285, 26928299729, 26695763850, 26462643400, 26228934059, 25994624508, 25759717215, 25524207637,
  25288091150, 25051363049, 24814018547, 24576140545, 24337797416, 24098807816, 23859181351, 23618897736, 23377951465, 23136352320,
  22894079205, 22651126321, 22407582778, 22163347377, 21918413930, 21672776154, 21426427604, 21179361717, 20931571808, 20683068166,
  20433826621, 20183840043, 19933101106, 19681620357, 19429372107, 19176348556, 18922560403, 18667980700, 18412658629, 18156547321,
  17899618509, 17641863176, 17383272034, 17123835573, 16863564891, 16602429064, 16340417797, 16077520535, 15813726384, 15549046640,
  15283447273, 15016916411, 14749441848, 14481045309, 14211697626, 13941333396, 13669993148, 13397650389, 13124267982, 12849871764,
  12574401551, 12297892742, 12020270915, 11741557244, 11461722908, 11180747054, 10898613739, 10615298657, 10330776293, 10045027712,
  9758029239, 9469756332, 9180185219, 8889283540, 8597047206, 8303420830, 8008372521, 7711868655, 7413873426, 7114348562,
  6813254197, 6510546684, 6206180495, 5900106179, 5592282163, 5282636443, 4971107063, 4657626815, 4342121973, 4024511611,
  3704707028, 3382609337, 3058112588, 2731085208, 2401385635, 2068851000, 1733290693, 1394480762, 1052147397, 705955238,
  355476657, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 991 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 861 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118496691 119415270 1000000 tailC_130_1024 861 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 802177777659 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    802177777659 * 918579 ^ 300 ≤ 7 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 7 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 991, (runPrimalTours 991 130 1024 300 (gsInitList180 991)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 991) (b := 130) (epsP := 1024) (s_sub_b := 861) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118496691) (bp := 119415270) (p := 918579) (q := 1000000)
    (D := 1000000000) (A := 802177777659) (B := 7) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 991 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 821) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 991 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 821) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 991 170 44000 22 u130 = c170_out := by
  have ha0 : runPrimalTours 991 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 991 170 44000 22 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 991 170 44000 t u130) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 991 170 44000 14 8 u130).trans
        ((congrArg (runPrimalTours 991 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 991 171 44000 5 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 820) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 991 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 991 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 295281356 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 991 W14_D_FIN W14_EPS_172 (runCone 991 w14OuterCone c171_out) = 295281356 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 295281356 D24 (66347189 * 66347189) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 991 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 991 991 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 991 991 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 991, (gsSchedUQ24_180 991 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 991 w14OuterStages = (runPrimalTours 991 171 W14_EPS_172 5 (runPrimalTours 991 170 W14_EPS_172 22 (runPrimalTours 991 130 W14_EPS_PRE 300 (gsInitList180 991)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 991 w14OuterStages = (runPrimalTours 991 171 44000 5 (runPrimalTours 991 170 44000 22 (runPrimalTours 991 130 1024 300 (gsInitList180 991)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 991, (runPrimalTours 991 170 44000 22 (runPrimalTours 991 130 1024 300 (gsInitList180 991))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 991 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 991) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 991) (le_refl 991)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 991) (le_refl 991)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 295281356 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 991 W14_D_FIN W14_EPS_172
            (runCone 991 w14OuterCone (gsSchedUQ24_180 991 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 991 W14_D_FIN W14_EPS_172 (runCone 991 w14OuterCone c171_out) := hmono_n
      _ = 295281356 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((295281356 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((66347189 * 66347189 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
