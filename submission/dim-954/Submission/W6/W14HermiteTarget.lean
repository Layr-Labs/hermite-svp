import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 954` Hermite Multiplier (`gamma = 47376119 / 10000 = 4737.611900`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 170x19 -> 171x8` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `283980164` (`gamma_exact = 4737.516817 <= 4737.611900`).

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
def W14_GAMMA_NUM : Nat := 47376119
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 170 19 W14_EPS_172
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
[0, 2407171264, 4809290752, 7206358464, 9598374400, 11985338560, 14367250944, 16744111552, 19115920384, 21482677440,
  23844382720, 26201036224, 28552637952, 30899187904, 33240686080, 35577132480, 37908527104, 40234869952, 42556161024, 44872400320,
  47183587840, 49489723584, 51790807552, 54086839744, 56377820160, 58663748800, 60944625664, 63220450752, 65491224064, 67756945600,
  70017615360, 72273233344, 74523799552, 76769313984, 79009776640, 81245187520, 83475546624, 85700853952, 87921109504, 90136313280,
  92346465280, 94551565504, 96751613952, 98946610624, 101136555520, 103321448640, 105501289984, 107676079552, 109845817344, 112010503360,
  114170137600, 116324720064, 118474250752, 120618729664, 122758156800, 124892532160, 127021855744, 129146127552, 131265347584, 133379515840,
  135488632320, 137592697024, 139691709952, 141785671104, 143874580480, 145958438080, 148037243904, 150110997952, 152179700224, 154243350720,
  156301949440, 158355496384, 160403991552, 162447434944, 164485826560, 166519166400, 168547454464, 170570690752, 172588875264, 174602008000,
  176610088960, 178613118144, 180611095552, 182604021184, 184591895040, 186574717120, 188552487424, 190525205952, 192492872704, 194455487680,
  196413050880, 198365562304, 200313021952, 202255429824, 204192785920, 206125090240, 208052342784, 209974543552, 211891692544, 213803789760,
  215710835200, 217612828864, 219509770752, 221401660864, 223288499200, 225170285760, 227047020544, 228918703552, 230785334784, 232646914240,
  234503441920, 236354917824, 238201341952, 240042714304, 241879034880, 243710303680, 245536520704, 247357685952, 249173799424, 250984861120,
  252790871040, 254591829184, 256387735552, 258178590144, 259964392960, 261745144000, 263520843264, 265291490752, 267057086464, 268817630400,
  270573122560, 272323562944, 274068951552, 275809288384, 277544573440, 279274806720, 280999988224, 282720117952, 284435195904, 286145222080,
  287850196480, 289550119104, 291244989952, 292934809024, 294619576320, 296299291840, 297973955584, 299643567552, 301308127744, 302967636160,
  304622092800, 306271497664, 307915850752, 309555152064, 311189401600, 312818599360, 314442745344, 316061839552, 317675881984, 319284872640,
  320888811520, 322487698624, 324081533952, 325670317504, 327254049280, 328832729280, 330406357504, 331974933952, 333538458624, 335096931520,
  336650352640, 338198721984, 339742039552, 341280305344, 342813519360, 344341681600, 345864792064, 347382850752, 348895857664, 350403812800,
  351906716160, 353404567744, 354897367552, 356385115584, 357867811840, 359345456320, 360818049024, 362285589952, 363748079104, 365205516480,
  366657902080, 368105235904, 369547517952, 370984748224, 372416926720, 373844053440, 375266128384, 376683151552, 378095122944, 379502042560,
  380903910400, 382300726464, 383692490752, 385079203264, 386460864000, 387837472960, 389209030144, 390575535552, 391936989184, 393293391040,
  394644741120, 395991039424, 397332285952, 398668480704, 399999623680, 401325714880, 402646754304, 403962741952, 405273677824, 406579561920,
  407880394240, 409176174784, 410466903552, 411752580544, 413033205760, 414308779200, 415579300864, 416844770752, 418105188864, 419360555200,
  420610869760, 421856132544, 423096343552, 424331502784, 425561610240, 426786665920, 428006669824, 429221621952, 430431522304, 431636370880,
  432836167680, 434030912704, 435220605952, 436405247424, 437584837120, 438759375040, 439928861184, 441093295552, 442252678144, 443407008960,
  444556288000, 445700515264, 446839690752, 447973814464, 449102886400, 450226906560, 451345874944, 452459791552, 453568656384, 454672469440,
  455771230720, 456864940224, 457953597952, 459037203904, 460115758080, 461189260480, 462257711104, 463321109952, 464379457024, 465432752320,
  466480995840, 467524187584, 468562327552, 469595415744, 470623452160, 471646436800, 472664369664, 473677250752, 474685080064, 475687857600,
  476685583360, 477678257344, 478665879552, 479648449984, 480625968640, 481598435520, 482565850624, 483528213952, 484485525504, 485437785280,
  486384993280, 487327149504, 488264253952, 489196306624, 490123307520, 491045256640, 491962153984, 492873999552, 493780793344, 494682535360,
  495579225600, 496470864064, 497357450752, 498238985664, 499115468800, 499986900160, 500853279744, 501714607552, 502570883584, 503422107840,
  504268280320, 505109401024, 505945469952, 506776487104, 507602452480, 508423366080, 509239227904, 510050037952, 510855796224, 511656502720,
  512452157440, 513242760384, 514028311552, 514808810944, 515584258560, 516354654400, 517119998464, 517880290752, 518635531264, 519385720000,
  520130856960, 520870942144, 521605975552, 522335957184, 523060887040, 523780765120, 524495591424, 525205365952, 525910088704, 526609759680,
  527304378880, 527993946304, 528678461952, 529357925824, 530032337920, 530701698240, 531366006784, 532025263552, 532679468544, 533328621760,
  533972723200, 534611772864, 535245770752, 535874716864, 536498611200, 537117453760, 537731244544, 538339983552, 538943670784, 539542306240,
  540135889920, 540724421824, 541307901952, 541886330304, 542459706880, 543028031680, 543591304704, 544149525952, 544702695424, 545250813120,
  545793879040, 546331893184, 546864855552, 547392766144, 547915624960, 548433432000, 548946187264, 549453890752, 549956542464, 550454142400,
  550946690560, 551434186944, 551916631552, 552394024384, 552866365440, 553333654720, 553795892224, 554253077952, 554705211904, 555152294080,
  555594324480, 556031303104, 556463229952, 556890105024, 557311928320, 557728699840, 558140419584, 558547087552, 558948703744, 559345268160,
  559736780800, 560123241664, 560504650752, 560881008064, 561252313600, 561618567360, 561979769344, 562335919552, 562687017984, 563033064640,
  563374059520, 563710002624, 564040893952, 564366733504, 564687521280, 565003257280, 565313941504, 565619573952, 565920154624, 566215683520,
  566506160640, 566791585984, 567071959552, 567347281344, 567617551360, 567882769600, 568142936064, 568398050752, 568648113664, 568893124800,
  569133084160, 569367991744, 569597847552, 569822651584, 570042403840, 570257104320, 570466753024, 570671349952, 570870895104, 571065388480,
  571254830080, 571439219904, 571618557952, 571792844224, 571962078720, 572126261440, 572285392384, 572439471552, 572588498944, 572732474560,
  572871398400, 573005270464, 573134090752, 573257859264, 573376576000, 573490240960, 573598854144, 573702415552, 573800925184, 573894383040,
  573982789120, 574066143424, 574144445952, 574217696704, 574285895680, 574349042880, 574407138304, 574460181952, 574508173824, 574551113920,
  574589002240, 574621838784, 574649623552, 574672356544, 574690037760, 574702667200, 574710244864, 574712770752, 574710244864, 574702667200,
  574690037760, 574672356544, 574649623552, 574621838784, 574589002240, 574551113920, 574508173824, 574460181952, 574407138304, 574349042880,
  574285895680, 574217696704, 574144445952, 574066143424, 573982789120, 573894383040, 573800925184, 573702415552, 573598854144, 573490240960,
  573376576000, 573257859264, 573134090752, 573005270464, 572871398400, 572732474560, 572588498944, 572439471552, 572285392384, 572126261440,
  571962078720, 571792844224, 571618557952, 571439219904, 571254830080, 571065388480, 570870895104, 570671349952, 570466753024, 570257104320,
  570042403840, 569822651584, 569597847552, 569367991744, 569133084160, 568893124800, 568648113664, 568398050752, 568142936064, 567882769600,
  567617551360, 567347281344, 567071959552, 566791585984, 566506160640, 566215683520, 565920154624, 565619573952, 565313941504, 565003257280,
  564687521280, 564366733504, 564040893952, 563710002624, 563374059520, 563033064640, 562687017984, 562335919552, 561979769344, 561618567360,
  561252313600, 560881008064, 560504650752, 560123241664, 559736780800, 559345268160, 558948703744, 558547087552, 558140419584, 557728699840,
  557311928320, 556890105024, 556463229952, 556031303104, 555594324480, 555152294080, 554705211904, 554253077952, 553795892224, 553333654720,
  552866365440, 552394024384, 551916631552, 551434186944, 550946690560, 550454142400, 549956542464, 549453890752, 548946187264, 548433432000,
  547915624960, 547392766144, 546864855552, 546331893184, 545793879040, 545250813120, 544702695424, 544149525952, 543591304704, 543028031680,
  542459706880, 541886330304, 541307901952, 540724421824, 540135889920, 539542306240, 538943670784, 538339983552, 537731244544, 537117453760,
  536498611200, 535874716864, 535245770752, 534611772864, 533972723200, 533328621760, 532679468544, 532025263552, 531366006784, 530701698240,
  530032337920, 529357925824, 528678461952, 527993946304, 527304378880, 526609759680, 525910088704, 525205365952, 524495591424, 523780765120,
  523060887040, 522335957184, 521605975552, 520870942144, 520130856960, 519385720000, 518635531264, 517880290752, 517119998464, 516354654400,
  515584258560, 514808810944, 514028311552, 513242760384, 512452157440, 511656502720, 510855796224, 510050037952, 509239227904, 508423366080,
  507602452480, 506776487104, 505945469952, 505109401024, 504268280320, 503422107840, 502570883584, 501714607552, 500853279744, 499986900160,
  499115468800, 498238985664, 497357450752, 496470864064, 495579225600, 494682535360, 493780793344, 492873999552, 491962153984, 491045256640,
  490123307520, 489196306624, 488264253952, 487327149504, 486384993280, 485437785280, 484485525504, 483528213952, 482565850624, 481598435520,
  480625968640, 479648449984, 478665879552, 477678257344, 476685583360, 475687857600, 474685080064, 473677250752, 472664369664, 471646436800,
  470623452160, 469595415744, 468562327552, 467524187584, 466480995840, 465432752320, 464379457024, 463321109952, 462257711104, 461189260480,
  460115758080, 459037203904, 457953597952, 456864940224, 455771230720, 454672469440, 453568656384, 452459791552, 451345874944, 450226906560,
  449102886400, 447973814464, 446839690752, 445700515264, 444556288000, 443407008960, 442252678144, 441093295552, 439928861184, 438759375040,
  437584837120, 436405247424, 435220605952, 434030912704, 432836167680, 431636370880, 430431522304, 429221621952, 428006669824, 426786665920,
  425561610240, 424331502784, 423096343552, 421856132544, 420610869760, 419360555200, 418105188864, 416844770752, 415579300864, 414308779200,
  413033205760, 411752580544, 410466903552, 409176174784, 407880394240, 406579561920, 405273677824, 403962741952, 402646754304, 401325714880,
  399999623680, 398668480704, 397332285952, 395991039424, 394644741120, 393293391040, 391936989184, 390575535552, 389209030144, 387837472960,
  386460864000, 385079203264, 383692490752, 382300726464, 380903910400, 379502042560, 378095122944, 376683151552, 375266128384, 373844053440,
  372416926720, 370984748224, 369547517952, 368105235904, 366657902080, 365205516480, 363748079104, 362285589952, 360818049024, 359345456320,
  357867811840, 356385115584, 354897367552, 353404567744, 351906716160, 350403812800, 348895857664, 347382850752, 345864792064, 344341681600,
  342813519360, 341280305344, 339742039552, 338198721984, 336650352640, 335096931520, 333538458624, 331974933952, 330406357504, 328832729280,
  327254049280, 325670317504, 324081533952, 322487698624, 320888811520, 319284872640, 317675881984, 316061839552, 314442745344, 312818599360,
  311189401600, 309555152064, 307915850752, 306271497664, 304622092800, 302967636160, 301308127744, 299643567552, 297973955584, 296299291840,
  294619576320, 292934809024, 291244989952, 289550119104, 287850196480, 286145222080, 284435195904, 282720117952, 280999988224, 279274806720,
  277544573440, 275809288384, 274068951552, 272323562944, 270573122560, 268817630400, 267057086464, 265291490752, 263520843264, 261745144000,
  259964392960, 258178590144, 256387735552, 254591829184, 252790871040, 250984861120, 249173799424, 247357685952, 245536520704, 243710303680,
  241879034880, 240042714304, 238201341952, 236354917824, 234503441920, 232646914240, 230785334784, 228918703552, 227047020544, 225170285760,
  223288499200, 221401660864, 219509770752, 217612828864, 215710835200, 213803789760, 211891692544, 209974543552, 208052342784, 206125090240,
  204192785920, 202255429824, 200313021952, 198365562304, 196413050880, 194455487680, 192492872704, 190525205952, 188552487424, 186574717120,
  184591895040, 182604021184, 180611095552, 178613118144, 176610088960, 174602008000, 172588875264, 170570690752, 168547454464, 166519166400,
  164485826560, 162447434944, 160403991552, 158355496384, 156301949440, 154243350720, 152179700224, 150110997952, 148037243904, 145958438080,
  143874580480, 141785671104, 139691709952, 137592697024, 135488632320, 133379515840, 131265347584, 129146127552, 127021855744, 124892532160,
  122758156800, 120618729664, 118474250752, 116324720064, 114170137600, 112010503360, 109845817344, 107676079552, 105501289984, 103321448640,
  101136555520, 98946610624, 96751613952, 94551565504, 92346465280, 90136313280, 87921109504, 85700853952, 83475546624, 81245187520,
  79009776640, 76769313984, 74523799552, 72273233344, 70017615360, 67756945600, 65491224064, 63220450752, 60944625664, 58663748800,
  56377820160, 54086839744, 51790807552, 49489723584, 47183587840, 44872400320, 42556161024, 40234869952, 37908527104, 35577132480,
  33240686080, 30899187904, 28552637952, 26201036224, 23844382720, 21482677440, 19115920384, 16744111552, 14367250944, 11985338560,
  9598374400, 7206358464, 4809290752, 2407171264, 0]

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
[0, 343442245, 686164985, 1028168220, 1369451950, 1710016175, 2049860895, 2388986110, 2727391820, 3065078025,
  3402044725, 3738291920, 4073819610, 4408627794, 4742716473, 5076085647, 5408735316, 5740665480, 6071876139, 6402367293,
  6732138941, 7061191084, 7389523722, 7717136855, 8044030482, 8370204604, 8695659221, 9020394332, 9344409938, 9667706039,
  9990282634, 10312139724, 10633277308, 10953695387, 11273393961, 11592373029, 11910632592, 12228172649, 12544993201, 12861094247,
  13176475788, 13491137823, 13805080353, 14118303377, 14430806896, 14742590909, 15053655417, 15364000419, 15673625916, 15982531907,
  16290718393, 16598185373, 16904932848, 17210960817, 17516269281, 17820858240, 18124727693, 18427877641, 18730308083, 19032019020,
  19333010452, 19633282379, 19932834800, 20231667716, 20529781127, 20827175033, 21123849434, 21419804330, 21715039721, 22009555607,
  22303351988, 22596428864, 22888786235, 23180424101, 23471342463, 23761541320, 24051020672, 24339780520, 24627820863, 24915141702,
  25201743036, 25487624866, 25772787191, 26057230012, 26340953329, 26623957141, 26906241449, 27187806253, 27468651552, 27748777347,
  28028183638, 28306870425, 28584837708, 28862085487, 29138613762, 29414422533, 29689511800, 29963881562, 30237531820, 30510462574,
  30782673824, 31054165570, 31324937812, 31594990550, 31864323784, 32132937514, 32400831739, 32668006460, 32934461677, 33200197390,
  33465213598, 33729510302, 33993087501, 34255945196, 34518083386, 34779502072, 35040201253, 35300180929, 35559441100, 35817981766,
  36075802927, 36332904583, 36589286734, 36844949380, 37099892520, 37354116155, 37607620284, 37860404907, 38112470025, 38363815637,
  38614441743, 38864348343, 39113535437, 39362003024, 39609751105, 39856779680, 40103088748, 40348678309, 40593548364, 40837698912,
  41081129953, 41323841487, 41565833514, 41807106034, 42047659047, 42287492552, 42526606550, 42765001041, 43002676024, 43239631500,
  43475867468, 43711383929, 43946180882, 44180258328, 44413616266, 44646254697, 44878173620, 45109373036, 45339852944, 45569613345,
  45798654239, 46026975625, 46254577504, 46481459876, 46707622741, 46933066099, 47157789950, 47381794295, 47605079133, 47827644465,
  48049490291, 48270616611, 48491023425, 48710710733, 48929678536, 49147926834, 49365455627, 49582264915, 49798354698, 50013724977,
  50228375752, 50442307023, 50655518791, 50868011056, 51079783818, 51290837077, 51501170833, 51710785087, 51919679839, 52127855090,
  52335310839, 52542047087, 52748063834, 52953361080, 53157938826, 53361797072, 53564935818, 53767355064, 53969054810, 54170035056,
  54370295803, 54569837051, 54768658799, 54966761048, 55164143798, 55360807049, 55556750801, 55751975054, 55946479808, 56140265062,
  56333330817, 56525677073, 56717303829, 56908211086, 57098398843, 57287867100, 57476615857, 57664645113, 57851954869, 58038545124,
  58224415877, 58409567129, 58593998879, 58777711126, 58960703870, 59142977111, 59324530849, 59505365083, 59685479812, 59864875036,
  60043550754, 60221506966, 60398743672, 60575260871, 60751058562, 60926136745, 61100495419, 61274134584, 61447054239, 61619254384,
  61790735018, 61961496140, 62131537750, 62300859848, 62469462433, 62637345504, 62804509061, 62970953103, 63136677630, 63301682642,
  63465968138, 63629534117, 63792380579, 63954507524, 64115914952, 64276602862, 64436571254, 64595820128, 64754349483, 64912159320,
  65069249638, 65225620437, 65381271717, 65536203479, 65690415722, 65843908446, 65996681652, 66148735340, 66300069509, 66450684161,
  66600579295, 66749754912, 66898211013, 67045947598, 67192964668, 67339262223, 67484840264, 67629698792, 67773837807, 67917257311,
  68059957304, 68201937788, 68343198763, 68483740230, 68623562191, 68762664647, 68901047599, 69038711048, 69175654996, 69311879444,
  69447384393, 69582169845, 69716235801, 69849582263, 69982209232, 70114116710, 70245304698, 70375773198, 70505522212, 70634551740,
  70762861785, 70890452348, 71017323431, 71143475034, 71268907160, 71393619810, 71517612985, 71640886686, 71763440914, 71885275670,
  72006390956, 72126786772, 72246463118, 72365419995, 72483657404, 72601175345, 72717973818, 72834052822, 72949412358, 73064052425,
  73177973022, 73291174149, 73403655804, 73515417987, 73626460696, 73736783930, 73846387687, 73955271966, 74063436764, 74170882080,
  74277607911, 74383614256, 74488901111, 74593468474, 74697316343, 74800444714, 74902853585, 75004542953, 75105512815, 75205763168,
  75305294009, 75404105334, 75502197140, 75599569424, 75696222183, 75792155413, 75887369111, 75981863274, 76075637899, 76168692982,
  76261028520, 76352644510, 76443540949, 76533717834, 76623175163, 76711912932, 76799931139, 76887229781, 76973808855, 77059668360,
  77144808293, 77229228653, 77312929437, 77395910644, 77478172273, 77559714322, 77640536790, 77720639677, 77800022982, 77878686704,
  77956630844, 78033855401, 78110360376, 78186145770, 78261211584, 78335557819, 78409184476, 78482091557, 78554279064, 78625746999,
  78696495365, 78766524164, 78835833400, 78904423076, 78972293196, 79039443764, 79105874783, 79171586259, 79236578196, 79300850599,
  79364403474, 79427236826, 79489350661, 79550744985, 79611419804, 79671375125, 79730610954, 79789127298, 79846924165, 79904001562,
  79960359496, 80015997974, 80070917005, 80125116596, 80178596755, 80231357490, 80283398810, 80334720722, 80385323234, 80435206355,
  80484370092, 80532814454, 80580539448, 80627545082, 80673831364, 80719398301, 80764245900, 80808374168, 80851783112, 80894472737,
  80936443050, 80977694056, 81018225760, 81058038166, 81097131279, 81135505101, 81173159634, 81210094881, 81246310842, 81281807517,
  81316584905, 81350643004, 81383981811, 81416601321, 81448501529, 81479682428, 81510144008, 81539886260, 81568909172, 81597212729,
  81624796917, 81651661720, 81677807119, 81703233097, 81727939633, 81751926708, 81775194301, 81797742390, 81819570953, 81840679968,
  81861069413, 81880739265, 81899689502, 81917920101, 81935431040, 81952222298, 81968293852, 81983645682, 81998277767, 82012190087,
  82025382623, 82037855356, 82049608268, 82060641343, 82070954564, 82080547917, 82089421387, 82097574961, 82105008628, 82111722376,
  82117716197, 82122990082, 82127544023, 82131378016, 82134492056, 82136886139, 82138560264, 82139514431, 82139748641, 82139262896,
  82138057201, 82136131561, 82133485983, 82130120476, 82126035050, 82121229717, 82115704490, 82109459383, 82102494413, 82094809597,
  82086404955, 82077280507, 82067436274, 82056872280, 82045588550, 82033585109, 82020861985, 82007419206, 81993256801, 81978374801,
  81962773237, 81946452142, 81929411550, 81911651495, 81893172012, 81873973137, 81854054908, 81833417361, 81812060535, 81789984469,
  81767189201, 81743674771, 81719441218, 81694488583, 81668816905, 81642426224, 81615316580, 81587488013, 81558940561, 81529674264,
  81499689161, 81468985289, 81437562685, 81405421385, 81372561425, 81338982838, 81304685658, 81269669916, 81233935642, 81197482865,
  81160311611, 81122421904, 81083813767, 81044487220, 81004442281, 80963678965, 80922197284, 80879997247, 80837078860, 80793442126,
  80749087044, 80704013609, 80658221811, 80611711638, 80564483072, 80516536090, 80467870664, 80418486762, 80368384344, 80317563366,
  80266023776, 80213765517, 80160788524, 80107092725, 80052678040, 79997544380, 79941691649, 79885119740, 79827828538, 79769817916,
  79711087736, 79651637850, 79591468097, 79530578302, 79468968276, 79406637815, 79343586699, 79279814690, 79215321567, 79150107128,
  79084171189, 79017513581, 78950134152, 78882032765, 78813209305, 78743663666, 78673395757, 78602405502, 78530692838, 78458257718,
  78385100106, 78311219979, 78236617328, 78161292155, 78085244474, 78008474309, 77930981697, 77852766684, 77773829327, 77694169692,
  77613787856, 77532683903, 77450857927, 77368310030, 77285040322, 77201048921, 77116335951, 77030901544, 76944745838, 76857868978,
  76770271114, 76681952403, 76592913005, 76503153086, 76412672816, 76321472369, 76229551923, 76136911660, 76043551770, 75949472454,
  75854673916, 75759156360, 75662919993, 75565965019, 75468291646, 75369900079, 75270790523, 75170963188, 75070418282, 74969156011,
  74867176579, 74764480186, 74661067030, 74556937305, 74452091203, 74346528911, 74240250613, 74133256486, 74025546704, 73917121434,
  73807980839, 73698125076, 73587554294, 73476268639, 73364268250, 73251553258, 73138123786, 73023979947, 72909121846, 72793549577,
  72677263226, 72560262867, 72442548562, 72324120364, 72204978312, 72085122434, 71964552744, 71843269243, 71721271919, 71598560746,
  71475135682, 71350996668, 71226143631, 71100576479, 70974295103, 70847299376, 70719589152, 70591164265, 70462024530, 70332169739,
  70201599663, 70070314050, 69938312625, 69805595088, 69672161113, 69538010348, 69403142414, 69267556902, 69131253375, 68994231364,
  68856490370, 68718029858, 68578849259, 68438947967, 68298325337, 68156980685, 68014913283, 67872122361, 67728607101, 67584366638,
  67439400056, 67293706383, 67147284590, 67000133589, 66852252226, 66703639278, 66554293449, 66404213365, 66253397567, 66101844503,
  65949552523, 65796519865, 65642744648, 65488224854, 65332958315, 65176942686, 65020175412, 64862658616, 64704394466, 64545385011,
  64385632136, 64225137774, 64063903821, 63901932856, 63739226098, 63575785372, 63411612469, 63246709140, 63081077100, 62914718026,
  62747633558, 62579825299, 62411294769, 62242043496, 62072072970, 61901384643, 61729979930, 61557860208, 61385026768, 61211480910,
  61037223897, 60862256954, 60686581266, 60510197930, 60333108054, 60155312707, 59976812919, 59797609680, 59617703941, 59437096613,
  59255788565, 59073780575, 58891073432, 58707667884, 58523564640, 58338764364, 58153267681, 57967075848, 57780190638, 57592612415,
  57404341616, 57215378516, 57025723348, 56835376417, 56644337864, 56452607784, 56260186957, 56067075379, 55873272998, 55678779714,
  55483595379, 55287719795, 55091152715, 54893893971, 54695943213, 54497300038, 54297963989, 54097934694, 53897211587, 53695794047,
  53493681538, 53290873323, 53087369048, 52883168001, 52678269259, 52472671837, 52266374685, 52059376689, 51851676828, 51643273853,
  51434166443, 51224353208, 51013832685, 50802603508, 50590664061, 50378012648, 50164647493, 49950567002, 49735769367, 49520252293,
  49304013812, 49087051770, 48869363743, 48650947525, 48431800463, 48211920198, 47991303817, 47769948592, 47547851594, 47325009757,
  47101419917, 46877078746, 46651982747, 46426128304, 46199511647, 45972128846, 45743975819, 45515048268, 45285341895, 45054852012,
  44823573720, 44591501900, 44358631198, 44124956007, 43890470458, 43655168391, 43419043344, 43182088526, 42944296879, 42705660847,
  42466172455, 42225823276, 41984604381, 41742506289, 41499518912, 41255631482, 41010832501, 40765109551, 40518449225, 40270836974,
  40022256900, 39772691517, 39522121384, 39270524657, 39017876425, 38764146992, 38509941910, 38255269102, 38000115189, 37744461187,
  37488315037, 37231673858, 36974628346, 36717004200, 36458881707, 36200257854, 35941129589, 35681493817, 35421347399, 35160687153,
  34899509854, 34637806326, 34375579157, 34112824979, 33849540374, 33585721875, 33321365963, 33056462875, 32791015184, 32525019209,
  32258471224, 31991367421, 31723697477, 31455463953, 31186662883, 30917290213, 30647341834, 30376813571, 30105701180, 29834000346,
  29561699754, 29288801877, 29015302177, 28741196035, 28466478751, 28191145544, 27915279320, 27638948457, 27361971617, 27084358412,
  26806088563, 26527156570, 26247572219, 25967314423, 25686377389, 25404850233, 25122631763, 24839715798, 24556096062, 24271766117,
  23986719408, 23700949258, 23414465964, 23127245363, 22839280334, 22550563561, 22261105599, 21970880767, 21679881276, 21388117834,
  21095563503, 20802267476, 20508182894, 20213281501, 19917554292, 19620991989, 19323585096, 19025344723, 18726239959, 18426260522,
  18125395872, 17823635128, 17520989602, 17217425280, 16912930305, 16607492489, 16301133574, 15993824410, 15685499614, 15376199734,
  15065898298, 14754558191, 14442205272, 14128779381, 13814315942, 13498740560, 13182074436, 12864288778, 12545362763, 12225280481,
  11904017659, 11581548820, 11257855067, 10932912765, 10606697414, 10279185290, 9950344082, 9620169754, 9288606975, 8955623916,
  8621187019, 8285260550, 7947806314, 7608784531, 7268151647, 6925862235, 6581866957, 6236124367, 5888562601, 5539119861,
  5187729118, 4834316851, 4478802369, 4121097248, 3761102926, 3398713843, 3033798904, 2666217144, 2295806461, 1922377269,
  1545707047, 1165524135, 781496755, 393204440, 0]

private def eVec130 : List Nat :=
[0, 4080345, 8156785, 12229279, 16297786, 20362264, 24422672, 28478970, 32531117, 36579071,
  40622792, 44662239, 48697371, 52728149, 56754532, 60776479, 64793950, 68806905, 72815304, 76819107,
  80818274, 84812766, 88802542, 92787563, 96767789, 100743182, 104713701, 108679308, 112639963, 116595627,
  120546261, 124491827, 128432285, 132367597, 136297725, 140222629, 144142271, 148056613, 151965617, 155869245,
  159767458, 163660219, 167547490, 171429233, 175305410, 179175984, 183040918, 186900173, 190753713, 194601501,
  198443499, 202279671, 206109980, 209934388, 213752860, 217565358, 221371847, 225172290, 228966650, 232754891,
  236536978, 240312875, 244082545, 247845953, 251603062, 255353839, 259098247, 262836250, 266567814, 270292904,
  274011484, 277723519, 281428976, 285127818, 288820011, 292505522, 296184315, 299856356, 303521611, 307180046,
  310831627, 314476320, 318114092, 321744908, 325368736, 328985541, 332595291, 336197952, 339793492, 343381876,
  346963073, 350537049, 354103773, 357663211, 361215330, 364760099, 368297486, 371827458, 375349984, 378865030,
  382372567, 385872562, 389364983, 392849799, 396326979, 399796492, 403258306, 406712391, 410158716, 413597250,
  417027962, 420450822, 423865799, 427272864, 430671986, 434063134, 437446280, 440821394, 444188445, 447547404,
  450898241, 454240928, 457575435, 460901733, 464219793, 467529586, 470831084, 474124257, 477409077, 480685517,
  483953547, 487213139, 490464266, 493706899, 496941011, 500166574, 503383560, 506591943, 509791694, 512982787,
  516165195, 519338890, 522503846, 525660036, 528807433, 531946012, 535075745, 538196606, 541308571, 544411611,
  547505702, 550590818, 553666934, 556734023, 559792061, 562841022, 565880881, 568911614, 571933194, 574945599,
  577948802, 580942781, 583927509, 586902963, 589869120, 592825954, 595773442, 598711561, 601640286, 604559595,
  607469464, 610369869, 613260788, 616142198, 619014076, 621876399, 624729145, 627572290, 630405814, 633229693,
  636043906, 638848430, 641643244, 644428326, 647203655, 649969208, 652724966, 655470906, 658207008, 660933250,
  663649612, 666356074, 669052614, 671739212, 674415849, 677082503, 679739155, 682385785, 685022373, 687648900,
  690265346, 692871691, 695467917, 698054005, 700629934, 703195688, 705751246, 708296590, 710831702, 713356563,
  715871156, 718375462, 720869463, 723353142, 725826480, 728289460, 730742065, 733184278, 735616081, 738037458,
  740448391, 742848863, 745238859, 747618361, 749987353, 752345820, 754693744, 757031110, 759357902, 761674105,
  763979702, 766274679, 768559020, 770832709, 773095733, 775348075, 777589722, 779820657, 782040868, 784250340,
  786449058, 788637008, 790814176, 792980548, 795136111, 797280852, 799414756, 801537810, 803650001, 805751316,
  807841742, 809921267, 811989877, 814047560, 816094304, 818130097, 820154925, 822168778, 824171644, 826163510,
  828144365, 830114198, 832072998, 834020752, 835957451, 837883082, 839797636, 841701102, 843593469, 845474726,
  847344864, 849203872, 851051741, 852888460, 854714020, 856528410, 858331623, 860123647, 861904475, 863674097,
  865432504, 867179687, 868915637, 870640347, 872353807, 874056010, 875746946, 877426609, 879094990, 880752082,
  882397877, 884032367, 885655545, 887267404, 888867936, 890457136, 892034995, 893601508, 895156667, 896700467,
  898232900, 899753962, 901263645, 902761944, 904248853, 905724366, 907188479, 908641185, 910082479, 911512356,
  912930811, 914337840, 915733437, 917117598, 918490318, 919851594, 921201420, 922539793, 923866709, 925182164,
  926486155, 927778677, 929059727, 930329302, 931587399, 932834015, 934069147, 935292791, 936504946, 937705609,
  938894778, 940072449, 941238621, 942393293, 943536461, 944668125, 945788282, 946896931, 947994071, 949079701,
  950153819, 951216425, 952267517, 953307095, 954335158, 955351706, 956356738, 957350254, 958332255, 959302739,
  960261708, 961209161, 962145099, 963069523, 963982432, 964883829, 965773713, 966652087, 967518951, 968374306,
  969218153, 970050496, 970871334, 971680670, 972478506, 973264844, 974039687, 974803035, 975554893, 976295262,
  977024145, 977741545, 978447465, 979141908, 979824877, 980496376, 981156408, 981804976, 982442085, 983067737,
  983681938, 984284691, 984876000, 985455870, 986024304, 986581309, 987126888, 987661045, 988183787, 988695118,
  989195044, 989683569, 990160699, 990626439, 991080796, 991523775, 991955381, 992375622, 992784503, 993182030,
  993568209, 993943048, 994306553, 994658731, 994999588, 995329131, 995647368, 995954306, 996249951, 996534313,
  996807397, 997069212, 997319766, 997559066, 997787120, 998003937, 998209525, 998403892, 998587047, 998758998,
  998919754, 999069324, 999207717, 999334941, 999451006, 999555922, 999649697, 999732341, 999803863, 999864274,
  999913583, 999951800, 999978935, 999994998, 1000000000, 999993950, 999976860, 999948739, 999909599, 999859449,
  999798302, 999726168, 999643058, 999548983, 999443955, 999327985, 999201084, 999063264, 998914537, 998754915,
  998584410, 998403033, 998210798, 998007715, 997793798, 997569060, 997333512, 997087168, 996830040, 996562141,
  996283485, 995994085, 995693953, 995383104, 995061551, 994729307, 994386387, 994032804, 993668572, 993293706,
  992908219, 992512125, 992105440, 991688178, 991260353, 990821980, 990373075, 989913651, 989443725, 988963311,
  988472425, 987971081, 987459297, 986937086, 986404466, 985861451, 985308058, 984744303, 984170201, 983585770,
  982991026, 982385985, 981770663, 981145078, 980509246, 979863183, 979206908, 978540437, 977863787, 977176975,
  976480019, 975772937, 975055745, 974328462, 973591106, 972843693, 972086242, 971318772, 970541300, 969753844,
  968956423, 968149055, 967331759, 966504553, 965667455, 964820486, 963963663, 963097005, 962220531, 961334261,
  960438214, 959532408, 958616864, 957691600, 956756636, 955811991, 954857686, 953893740, 952920173, 951937004,
  950944254, 949941943, 948930090, 947908716, 946877841, 945837485, 944787669, 943728413, 942659738, 941581664,
  940494212, 939397403, 938291257, 937175794, 936051037, 934917006, 933773722, 932621206, 931459479, 930288563,
  929108478, 927919246, 926720888, 925513425, 924296880, 923071274, 921836627, 920592962, 919340301, 918078665,
  916808076, 915528555, 914240125, 912942807, 911636624, 910321597, 908997749, 907665100, 906323675, 904973495,
  903614582, 902246960, 900870651, 899485679, 898092067, 896689837, 895279015, 893859623, 892431685, 890995226,
  889550269, 888096839, 886634960, 885164657, 883685954, 882198876, 880703448, 879199695, 877687642, 876167314,
  874638737, 873101935, 871556935, 870003763, 868442443, 866873001, 865295464, 863709857, 862116207, 860514539,
  858904880, 857287256, 855661693, 854028218, 852386857, 850737637, 849080583, 847415724, 845743085, 844062693,
  842374576, 840678759, 838975270, 837264135, 835545382, 833819038, 832085129, 830343683, 828594727, 826838288,
  825074393, 823303069, 821524343, 819738243, 817944796, 816144029, 814335970, 812520645, 810698082, 808868309,
  807031352, 805187239, 803335997, 801477654, 799612237, 797739773, 795860289, 793973814, 792080374, 790179996,
  788272708, 786358537, 784437511, 782509657, 780575001, 778633571, 776685395, 774730500, 772768912, 770800660,
  768825769, 766844268, 764856183, 762861542, 760860371, 758852698, 756838549, 754817951, 752790932, 750757518,
  748717736, 746671613, 744619176, 742560451, 740495466, 738424246, 736346819, 734263211, 732173449, 730077559,
  727975567, 725867501, 723753386, 721633248, 719507115, 717375012, 715236965, 713093002, 710943146, 708787426,
  706625866, 704458493, 702285332, 700106409, 697921751, 695731383, 693535330, 691333618, 689126272, 686913319,
  684694783, 682470690, 680241065, 678005934, 675765321, 673519252, 671267752, 669010863, 666748625, 664481081,
  662208270, 659930234, 657647013, 655358646, 653065174, 650766635, 648463068, 646154513, 643841007, 641522588,
  639199295, 636871164, 634538234, 632200541, 629858121, 627511011, 625159247, 622802865, 620441901, 618076389,
  615706364, 613331862, 610952916, 608569562, 606181832, 603789761, 601393382, 598992728, 596587831, 594178726,
  591765443, 589348015, 586926474, 584500852, 582071179, 579637488, 577199809, 574758173, 572312609, 569863149,
  567409823, 564952659, 562491688, 560026939, 557558441, 555086223, 552610313, 550130740, 547647532, 545160717,
  542670322, 540176376, 537678905, 535177937, 532673499, 530165617, 527654317, 525139627, 522621571, 520100177,
  517575469, 515047474, 512516216, 509981720, 507444012, 504903116, 502359057, 499811859, 497261546, 494708142,
  492151671, 489592157, 487029622, 484464091, 481895586, 479324129, 476749745, 474172455, 471592282, 469009247,
  466423373, 463834682, 461243196, 458648935, 456051921, 453452176, 450849720, 448244574, 445636759, 443026296,
  440413205, 437797505, 435179218, 432558363, 429934959, 427309027, 424680585, 422049654, 419416252, 416780398,
  414142112, 411501411, 408858315, 406212841, 403565009, 400914836, 398262340, 395607540, 392950452, 390291095,
  387629486, 384965642, 382299580, 379631318, 376960872, 374288260, 371613497, 368936601, 366257588, 363576474,
  360893275, 358208008, 355520687, 352831330, 350139952, 347446568, 344753184, 342059800, 339366416, 336673032,
  333979648, 331286264, 328592880, 325899496, 323206112, 320512728, 317819344, 315125960, 312432576, 309739192,
  307045808, 304352424, 301659040, 298965656, 296272272, 293578888, 290885504, 288192120, 285498736, 282805352,
  280111968, 277418584, 274725200, 272031816, 269338432, 266645048, 263951664, 261258280, 258564896, 255871512,
  253178128, 250484744, 247791360, 245097976, 242404592, 239711208, 237017824, 234324440, 231631056, 228937672,
  226244288, 223550904, 220857520, 218164136, 215470752, 212777368, 210083984, 207390600, 204697216, 202003832,
  199310448, 196617064, 193923680, 191230296, 188536912, 185843528, 183150144, 180456760, 177763376, 175069992,
  172376608, 169683224, 166989840, 164296456, 161603072, 158909688, 156216304, 153522920, 150829536, 148136152,
  145442768, 142749384, 140056000, 137362616, 134669232, 131975848, 129282464, 126589080, 123895696, 121202312,
  118508928, 115815544, 113122160, 110428776, 107735392, 105042008, 102348624, 99655240, 96961856, 94268472,
  91575088, 88881704, 86188320, 83494935, 80801550, 78108165, 75414780, 72721395, 70028010, 67334625,
  64641240, 61947855, 59254470, 56561085, 53867700, 51174315, 48480930, 45787545, 43094160, 40400775,
  37707390, 35014005, 32320620, 29627235, 26933850, 24240465, 21547080, 18853695, 16160310, 13466925,
  10773540, 8080155, 5386770, 2693385, 0]

private def u130 : List Nat :=
[0, 343442246, 686164986, 1028168221, 1369451951, 1710016176, 2049860896, 2388986111, 2727391821, 3065078026,
  3402044726, 3738291921, 4073819611, 4408627795, 4742716474, 5076085648, 5408735317, 5740665481, 6071876140, 6402367294,
  6732138942, 7061191085, 7389523723, 7717136856, 8044030483, 8370204605, 8695659222, 9020394333, 9344409939, 9667706040,
  9990282635, 10312139725, 10633277309, 10953695388, 11273393962, 11592373030, 11910632593, 12228172650, 12544993202, 12861094248,
  13176475789, 13491137824, 13805080354, 14118303378, 14430806897, 14742590910, 15053655418, 15364000420, 15673625917, 15982531908,
  16290718394, 16598185374, 16904932849, 17210960818, 17516269282, 17820858241, 18124727694, 18427877642, 18730308084, 19032019021,
  19333010453, 19633282380, 19932834801, 20231667717, 20529781128, 20827175034, 21123849435, 21419804331, 21715039722, 22009555608,
  22303351989, 22596428865, 22888786236, 23180424102, 23471342464, 23761541321, 24051020673, 24339780521, 24627820864, 24915141703,
  25201743037, 25487624867, 25772787192, 26057230013, 26340953330, 26623957142, 26906241450, 27187806254, 27468651553, 27748777348,
  28028183639, 28306870426, 28584837709, 28862085488, 29138613763, 29414422534, 29689511801, 29963881563, 30237531821, 30510462575,
  30782673825, 31054165571, 31324937813, 31594990551, 31864323785, 32132937515, 32400831740, 32668006461, 32934461678, 33200197391,
  33465213599, 33729510303, 33993087502, 34255945197, 34518083387, 34779502073, 35040201254, 35300180930, 35559441101, 35817981767,
  36075802928, 36332904584, 36589286735, 36844949381, 37099892521, 37354116156, 37607620285, 37860404908, 38112470026, 38363815638,
  38614441744, 38864348344, 39113535438, 39362003025, 39609751106, 39856779681, 40103088749, 40348678310, 40593548365, 40837698913,
  41081129954, 41323841488, 41565833515, 41807106035, 42047659048, 42287492553, 42526606551, 42765001042, 43002676025, 43239631501,
  43475867469, 43711383930, 43946180883, 44180258329, 44413616267, 44646254698, 44878173621, 45109373037, 45339852945, 45569613346,
  45798654240, 46026975626, 46254577505, 46481459877, 46707622742, 46933066100, 47157789951, 47381794296, 47605079134, 47827644466,
  48049490292, 48270616612, 48491023426, 48710710734, 48929678537, 49147926835, 49365455628, 49582264916, 49798354699, 50013724978,
  50228375753, 50442307024, 50655518792, 50868011057, 51079783819, 51290837078, 51501170834, 51710785088, 51919679840, 52127855091,
  52335310840, 52542047088, 52748063835, 52953361081, 53157938827, 53361797073, 53564935819, 53767355065, 53969054811, 54170035057,
  54370295804, 54569837052, 54768658800, 54966761049, 55164143799, 55360807050, 55556750802, 55751975055, 55946479809, 56140265063,
  56333330818, 56525677074, 56717303830, 56908211087, 57098398844, 57287867101, 57476615858, 57664645114, 57851954870, 58038545125,
  58224415878, 58409567130, 58593998880, 58777711127, 58960703871, 59142977112, 59324530850, 59505365084, 59685479813, 59864875037,
  60043550755, 60221506967, 60398743673, 60575260872, 60751058563, 60926136746, 61100495420, 61274134585, 61447054240, 61619254385,
  61790735019, 61961496141, 62131537751, 62300859849, 62469462434, 62637345505, 62804509062, 62970953104, 63136677631, 63301682643,
  63465968139, 63629534118, 63792380580, 63954507525, 64115914953, 64276602863, 64436571255, 64595820129, 64754349484, 64912159321,
  65069249639, 65225620438, 65381271718, 65536203480, 65690415723, 65843908447, 65996681653, 66148735341, 66300069510, 66450684162,
  66600579296, 66749754913, 66898211014, 67045947599, 67192964669, 67339262224, 67484840265, 67629698793, 67773837808, 67917257312,
  68059957305, 68201937789, 68343198764, 68483740231, 68623562192, 68762664648, 68901047600, 69038711049, 69175654997, 69311879445,
  69447384394, 69582169846, 69716235802, 69849582264, 69982209233, 70114116711, 70245304699, 70375773199, 70505522213, 70634551741,
  70762861786, 70890452349, 71017323432, 71143475035, 71268907161, 71393619811, 71517612986, 71640886687, 71763440915, 71885275671,
  72006390957, 72126786773, 72246463119, 72365419996, 72483657405, 72601175346, 72717973819, 72834052823, 72949412359, 73064052426,
  73177973023, 73291174150, 73403655805, 73515417988, 73626460697, 73736783931, 73846387688, 73955271967, 74063436765, 74170882081,
  74277607912, 74383614257, 74488901112, 74593468475, 74697316344, 74800444715, 74902853586, 75004542954, 75105512816, 75205763169,
  75305294010, 75404105335, 75502197141, 75599569425, 75696222184, 75792155414, 75887369112, 75981863275, 76075637900, 76168692983,
  76261028521, 76352644511, 76443540950, 76533717835, 76623175164, 76711912933, 76799931140, 76887229782, 76973808856, 77059668361,
  77144808294, 77229228654, 77312929438, 77395910645, 77478172274, 77559714323, 77640536791, 77720639678, 77800022983, 77878686705,
  77956630845, 78033855402, 78110360377, 78186145771, 78261211585, 78335557820, 78409184477, 78482091558, 78554279065, 78625747000,
  78696495366, 78766524165, 78835833401, 78904423077, 78972293197, 79039443765, 79105874784, 79171586260, 79236578197, 79300850600,
  79364403475, 79427236827, 79489350662, 79550744986, 79611419805, 79671375126, 79730610955, 79789127299, 79846924166, 79904001563,
  79960359497, 80015997975, 80070917006, 80125116597, 80178596756, 80231357491, 80283398811, 80334720723, 80385323235, 80435206356,
  80484370093, 80532814455, 80580539449, 80627545083, 80673831365, 80719398302, 80764245901, 80808374169, 80851783113, 80894472738,
  80936443051, 80977694057, 81018225761, 81058038167, 81097131280, 81135505102, 81173159635, 81210094882, 81246310843, 81281807518,
  81316584906, 81350643005, 81383981812, 81416601322, 81448501530, 81479682429, 81510144009, 81539886261, 81568909173, 81597212730,
  81624796918, 81651661721, 81677807120, 81703233098, 81727939634, 81751926709, 81775194302, 81797742391, 81819570954, 81840679969,
  81861069414, 81880739266, 81899689503, 81917920102, 81935431041, 81952222299, 81968293853, 81983645683, 81998277768, 82012190088,
  82025382624, 82037855357, 82049608269, 82060641344, 82070954565, 82080547918, 82089421388, 82097574962, 82105008629, 82111722377,
  82117716198, 82122990083, 82127544024, 82131378017, 82134492057, 82136886140, 82138560265, 82139514432, 82139748642, 82139262897,
  82138057202, 82136131562, 82133485984, 82130120477, 82126035051, 82121229718, 82115704491, 82109459384, 82102494414, 82094809598,
  82086404956, 82077280508, 82067436275, 82056872281, 82045588551, 82033585110, 82020861986, 82007419207, 81993256802, 81978374802,
  81962773238, 81946452143, 81929411551, 81911651496, 81893172013, 81873973138, 81854054909, 81833417362, 81812060536, 81789984470,
  81767189202, 81743674772, 81719441219, 81694488584, 81668816906, 81642426225, 81615316581, 81587488014, 81558940562, 81529674265,
  81499689162, 81468985290, 81437562686, 81405421386, 81372561426, 81338982839, 81304685659, 81269669917, 81233935643, 81197482866,
  81160311612, 81122421905, 81083813768, 81044487221, 81004442282, 80963678966, 80922197285, 80879997248, 80837078861, 80793442127,
  80749087045, 80704013610, 80658221812, 80611711639, 80564483073, 80516536091, 80467870665, 80418486763, 80368384345, 80317563367,
  80266023777, 80213765518, 80160788525, 80107092726, 80052678041, 79997544381, 79941691650, 79885119741, 79827828539, 79769817917,
  79711087737, 79651637851, 79591468098, 79530578303, 79468968277, 79406637816, 79343586700, 79279814691, 79215321568, 79150107129,
  79084171190, 79017513582, 78950134153, 78882032766, 78813209306, 78743663667, 78673395758, 78602405503, 78530692839, 78458257719,
  78385100107, 78311219980, 78236617329, 78161292156, 78085244475, 78008474310, 77930981698, 77852766685, 77773829328, 77694169693,
  77613787857, 77532683904, 77450857928, 77368310031, 77285040323, 77201048922, 77116335952, 77030901545, 76944745839, 76857868979,
  76770271115, 76681952404, 76592913006, 76503153087, 76412672817, 76321472370, 76229551924, 76136911661, 76043551771, 75949472455,
  75854673917, 75759156361, 75662919994, 75565965020, 75468291647, 75369900080, 75270790524, 75170963189, 75070418283, 74969156012,
  74867176580, 74764480187, 74661067031, 74556937306, 74452091204, 74346528912, 74240250614, 74133256487, 74025546705, 73917121435,
  73807980840, 73698125077, 73587554295, 73476268640, 73364268251, 73251553259, 73138123787, 73023979948, 72909121847, 72793549578,
  72677263227, 72560262868, 72442548563, 72324120365, 72204978313, 72085122435, 71964552745, 71843269244, 71721271920, 71598560747,
  71475135683, 71350996669, 71226143632, 71100576480, 70974295104, 70847299377, 70719589153, 70591164266, 70462024531, 70332169740,
  70201599664, 70070314051, 69938312626, 69805595089, 69672161114, 69538010349, 69403142415, 69267556903, 69131253376, 68994231365,
  68856490371, 68718029859, 68578849260, 68438947968, 68298325338, 68156980686, 68014913284, 67872122362, 67728607102, 67584366639,
  67439400057, 67293706384, 67147284591, 67000133590, 66852252227, 66703639279, 66554293450, 66404213366, 66253397568, 66101844504,
  65949552524, 65796519866, 65642744649, 65488224855, 65332958316, 65176942687, 65020175413, 64862658617, 64704394467, 64545385012,
  64385632137, 64225137775, 64063903822, 63901932857, 63739226099, 63575785373, 63411612470, 63246709141, 63081077101, 62914718027,
  62747633559, 62579825300, 62411294770, 62242043497, 62072072971, 61901384644, 61729979931, 61557860209, 61385026769, 61211480911,
  61037223898, 60862256955, 60686581267, 60510197931, 60333108055, 60155312708, 59976812920, 59797609681, 59617703942, 59437096614,
  59255788566, 59073780576, 58891073433, 58707667885, 58523564641, 58338764365, 58153267682, 57967075849, 57780190639, 57592612416,
  57404341617, 57215378517, 57025723349, 56835376418, 56644337865, 56452607785, 56260186958, 56067075380, 55873272999, 55678779715,
  55483595380, 55287719796, 55091152716, 54893893972, 54695943214, 54497300039, 54297963990, 54097934695, 53897211588, 53695794048,
  53493681539, 53290873324, 53087369049, 52883168002, 52678269260, 52472671838, 52266374686, 52059376690, 51851676829, 51643273854,
  51434166444, 51224353209, 51013832686, 50802603509, 50590664062, 50378012649, 50164647494, 49950567003, 49735769368, 49520252294,
  49304013813, 49087051771, 48869363744, 48650947526, 48431800464, 48211920199, 47991303818, 47769948593, 47547851595, 47325009758,
  47101419918, 46877078747, 46651982748, 46426128305, 46199511648, 45972128847, 45743975820, 45515048269, 45285341896, 45054852013,
  44823573721, 44591501901, 44358631199, 44124956008, 43890470459, 43655168392, 43419043345, 43182088527, 42944296880, 42705660848,
  42466172456, 42225823277, 41984604382, 41742506290, 41499518913, 41255631483, 41010832502, 40765109552, 40518449226, 40270836975,
  40022256901, 39772691518, 39522121385, 39270524658, 39017876426, 38764146993, 38509941911, 38255269103, 38000115190, 37744461188,
  37488315038, 37231673859, 36974628347, 36717004201, 36458881708, 36200257855, 35941129590, 35681493818, 35421347400, 35160687154,
  34899509855, 34637806327, 34375579158, 34112824980, 33849540375, 33585721876, 33321365964, 33056462876, 32791015185, 32525019210,
  32258471225, 31991367422, 31723697478, 31455463954, 31186662884, 30917290214, 30647341835, 30376813572, 30105701181, 29834000347,
  29561699755, 29288801878, 29015302178, 28741196036, 28466478752, 28191145545, 27915279321, 27638948458, 27361971618, 27084358413,
  26806088564, 26527156571, 26247572220, 25967314424, 25686377390, 25404850234, 25122631764, 24839715799, 24556096063, 24271766118,
  23986719409, 23700949259, 23414465965, 23127245364, 22839280335, 22550563562, 22261105600, 21970880768, 21679881277, 21388117835,
  21095563504, 20802267477, 20508182895, 20213281502, 19917554293, 19620991990, 19323585097, 19025344724, 18726239960, 18426260523,
  18125395873, 17823635129, 17520989603, 17217425281, 16912930306, 16607492490, 16301133575, 15993824411, 15685499615, 15376199735,
  15065898299, 14754558192, 14442205273, 14128779382, 13814315943, 13498740561, 13182074437, 12864288779, 12545362764, 12225280482,
  11904017660, 11581548821, 11257855068, 10932912766, 10606697415, 10279185291, 9950344083, 9620169755, 9288606976, 8955623917,
  8621187020, 8285260551, 7947806315, 7608784532, 7268151648, 6925862236, 6581866958, 6236124368, 5888562602, 5539119862,
  5187729119, 4834316852, 4478802370, 4121097249, 3761102927, 3398713844, 3033798905, 2666217145, 2295806462, 1922377270,
  1545707048, 1165524136, 781496756, 393204441, 0]

private def c170_m0 : List Nat :=
[0, 292353051, 584100476, 875242205, 1165778171, 1455708304, 1745032536, 2033750798, 2321863022, 2609369141,
  2896269086, 3182562790, 3468250186, 3753331206, 4037805783, 4321673850, 4604935341, 4887590189, 5169638328, 5451079692,
  5731914215, 6012141831, 6291762475, 6570776081, 6849182585, 7126981921, 7404174025, 7680758832, 7956736278, 8232106299,
  8506868831, 8781023810, 9054571173, 9327510857, 9599842798, 9871566934, 10142683202, 10413191540, 10683091886, 10952384177,
  11221068352, 11489144350, 11756612109, 12023471568, 12289722666, 12555365343, 12820399538, 13084825191, 13348642242, 13611850631,
  13874450299, 14136441187, 14397823236, 14658596386, 14918760580, 15178315759, 15437261865, 15695598840, 15953326626, 16210445167,
  16466954405, 16722854283, 16978144744, 17232825732, 17486897191, 17740359065, 17993211299, 18245453837, 18497086623, 18748109603,
  18998522722, 19248325926, 19497519160, 19746102371, 19994075505, 20241438508, 20488191327, 20734333909, 20979866201, 21224788151,
  21469099706, 21712800815, 21955891425, 22198371485, 22440240944, 22681499751, 22922147855, 23162185205, 23401611751, 23640427443,
  23878632231, 24116226065, 24353208896, 24589580674, 24825341351, 25060490878, 25295029206, 25528956287, 25762272073, 25994976516,
  26227069568, 26458551182, 26689421311, 26919679908, 27149326925, 27378362316, 27606786035, 27834598035, 28061798270, 28288386694,
  28514363262, 28739727928, 28964480646, 29188621371, 29412150058, 29635066662, 29857371138, 30079063442, 30300143529, 30520611355,
  30740466875, 30959710046, 31178340823, 31396359163, 31613765022, 31830558357, 32046739124, 32262307280, 32477262782, 32691605587,
  32905335653, 33118452937, 33330957396, 33542848988, 33754127672, 33964793405, 34174846145, 34384285851, 34593112481, 34801325994,
  35008926349, 35215913504, 35422287420, 35628048055, 35833195369, 36037729322, 36241649874, 36444956985, 36647650616, 36849730727,
  37051197279, 37252050233, 37452289550, 37651915191, 37850927118, 38049325294, 38247109680, 38444280238, 38640836932, 38836779724,
  39032108577, 39226823454, 39420924319, 39614411136, 39807283869, 39999542483, 40191186942, 40382217211, 40572633255, 40762435040,
  40951622532, 41140195697, 41328154501, 41515498911, 41702228893, 41888344415, 42073845445, 42258731951, 42443003901, 42626661263,
  42809704007, 42992132101, 43173945516, 43355144221, 43535728186, 43715697382, 43895051780, 44073791351, 44251916067, 44429425900,
  44606320822, 44782600806, 44958265825, 45133315853, 45307750863, 45481570829, 45654775726, 45827365529, 45999340213, 46170699753,
  46341444126, 46511573308, 46681087276, 46849986007, 47018269479, 47185937669, 47352990556, 47519428118, 47685250335, 47850457186,
  48015048650, 48179024708, 48342385341, 48505130529, 48667260254, 48828774497, 48989673241, 49149956467, 49309624159, 49468676300,
  49627112873, 49784933862, 49942139251, 50098729025, 50254703168, 50410061666, 50564804505, 50718931670, 50872443147, 51025338923,
  51177618985, 51329283320, 51480331916, 51630764760, 51780581840, 51929783144, 52078368661, 52226338380, 52373692290, 52520430380,
  52666552639, 52812059058, 52956949626, 53101224334, 53244883171, 53387926129, 53530353198, 53672164369, 53813359633, 53953938981,
  54093902404, 54233249893, 54371981440, 54510097037, 54647596674, 54784480344, 54920748038, 55056399747, 55191435463, 55325855177,
  55459658881, 55592846566, 55725418223, 55857373843, 55988713417, 56119436936, 56249544390, 56379035769, 56507911063, 56636170262,
  56763813355, 56890840331, 57017251179, 57143045887, 57268224442, 57392786831, 57516733041, 57640063057, 57762776865, 57884874449,
  58006355793, 58127220881, 58247469696, 58367102221, 58486118438, 58604518329, 58722301876, 58839469061, 58956019866, 59071954272,
  59187272261, 59301973814, 59416058914, 59529527542, 59642379680, 59754615310, 59866234414, 59977236976, 60087622978, 60197392403,
  60306545235, 60415081458, 60523001056, 60630304015, 60736990319, 60843059955, 60948512909, 61053349168, 61157568720, 61261171553,
  61364157656, 61466527018, 61568279630, 61669415483, 61769934568, 61869836878, 61969122406, 62067791146, 62165843093, 62263278243,
  62360096592, 62456298137, 62551882876, 62646850809, 62741201935, 62834936255, 62928053770, 63020554483, 63112438398, 63203705519,
  63294355851, 63384389400, 63473806173, 63562606179, 63650789426, 63738355925, 63825305686, 63911638721, 63997355043, 64082454665,
  64166937602, 64250803870, 64334053485, 64416686464, 64498702825, 64580102588, 64660885773, 64741052400, 64820602492, 64899536071,
  64977853160, 65055553784, 65132637969, 65209105740, 65284957124, 65360192149, 65434810843, 65508813236, 65582199357, 65654969237,
  65727122908, 65798660402, 65869581751, 65939886990, 66009576152, 66078649273, 66147106388, 66214947533, 66282172745, 66348782061,
  66414775519, 66480153158, 66544915016, 66609061132, 66672591546, 66735506298, 66797805428, 66859488976, 66920556984, 66981009492,
  67040846542, 67100068175, 67158674433, 67216665357, 67274040989, 67330801370, 67386946542, 67442476546, 67497391423, 67551691215,
  67605375962, 67658445705, 67710900484, 67762740339, 67813965309, 67864575433, 67914570749, 67963951295, 68012717108, 68060868224,
  68108404679, 68155326507, 68201633741, 68247326415, 68292404560, 68336868206, 68380717383, 68423952118, 68466572439, 68508578370,
  68549969935, 68590747156, 68630910054, 68670458647, 68709392952, 68747712984, 68785418755, 68822510276, 68858987555, 68894850599,
  68930099410, 68964733990, 68998754337, 69032160447, 69064952311, 69097129919, 69128693258, 69159642310, 69189977054, 69219697466,
  69248803517, 69277295175, 69305172404, 69332435163, 69359083406, 69385117082, 69410536137, 69435340509, 69459530133, 69483104936,
  69506064840, 69528409760, 69550139604, 69571254274, 69591753663, 69611637656, 69630906129, 69649558949, 69667595992, 69685017143,
  69701822300, 69718011371, 69733584273, 69748540932, 69762881283, 69776605267, 69789712835, 69802203945, 69814078563, 69825336662,
  69835978223, 69846003234, 69855411689, 69864203591, 69872378948, 69879937775, 69886880093, 69893205931, 69898915322, 69904008305,
  69908484926, 69912345237, 69915589294, 69918217161, 69920228907, 69921624605, 69922404333, 69922568175, 69922116219, 69921048557,
  69919365285, 69917066505, 69914152321, 69910622842, 69906478181, 69901718454, 69896343781, 69890354286, 69883750095, 69876531338,
  69868698148, 69860250662, 69851189017, 69841513355, 69831223822, 69820320563, 69808803727, 69796673465, 69783929928, 69770573271,
  69756603649, 69742021220, 69726826143, 69711018578, 69694598686, 69677566630, 69659922572, 69641666677, 69622799109, 69603320033,
  69583229615, 69562528019, 69541215412, 69519291959, 69496757825, 69473613174, 69449858172, 69425492981, 69400517765, 69374932686,
  69348737905, 69321933582, 69294519876, 69266496943, 69237864938, 69208624015, 69178774326, 69148316020, 69117249248, 69085574163,
  69053290916, 69020399655, 68986900524, 68952793664, 68918079212, 68882757302, 68846828064, 68810291626, 68773148112, 68735397642,
  68697040331, 68658076288, 68618505619, 68578328423, 68537544794, 68496154821, 68454158587, 68411556170, 68368347641, 68324533064,
  68280112499, 68235085997, 68189453604, 68143215359, 68096371296, 68048921440, 68000865809, 67952204412, 67902937250, 67853064316,
  67802585594, 67751501058, 67699810675, 67647514400, 67594612181, 67541103953, 67486989643, 67432269166, 67376942427, 67321009320,
  67264469727, 67207323518, 67149570551, 67091210671, 67032243709, 66972669484, 66912487802, 66851698452, 66790301210, 66728295837,
  66665682079, 66602459664, 66538628304, 66474187695, 66409137514, 66343477420, 66277207053, 66210326033, 66142833960, 66074730414,
  66006014952, 65936687109, 65866746396, 65796192300, 65725024281, 65653241773, 65580844182, 65507830885, 65434201228, 65359954526,
  65285090060, 65209607076, 65133504783, 65056782350, 64979438904, 64901473529, 64822885261, 64743673086, 64663835936, 64583372685,
  64502282143, 64420563052, 64338214078, 64255233801, 64171620708, 64087373176, 64002489450, 63916970992, 63830819243, 63744035990,
  63656623168, 63568582146, 63479914274, 63390620859, 63300703213, 63210162631, 63119000388, 63027217741, 62934815903, 62841796093,
  62748159512, 62653907343, 62559040749, 62463560849, 62367468715, 62270765454, 62173452210, 62075529998, 61976999787, 61877862638,
  61778119564, 61677771588, 61576819854, 61475265290, 61373108774, 61270351196, 61166993484, 61063036488, 60958481039, 60853327948,
  60747578008, 60641231992, 60534290683, 60426754844, 60318625189, 60209902412, 60100587217, 59990680290, 59880182358, 59769094066,
  59657415942, 59545148559, 59432292470, 59318848756, 59204817469, 59090199132, 58974994246, 58859203292, 58742826731, 58625865001,
  58508318520, 58390187683, 58271472831, 58152174316, 58032292469, 57911827600, 57790779995, 57669149918, 57546937574, 57424143183,
  57300766941, 57176809021, 57052269573, 56927148684, 56801446458, 56675162973, 56548298283, 56420852418, 56292825383, 56164217158,
  56035027698, 55905256891, 55774904641, 55643970825, 55512455294, 55380357872, 55247678356, 55114417032, 54980574587, 54846150636,
  54711144853, 54575556795, 54439385990, 54302632024, 54165294364, 54027372445, 53888866229, 53749775083, 53610098342, 53469835307,
  53328985246, 53187547393, 53045520946, 52902905170, 52759699190, 52615902095, 52471512937, 52326530835, 52180954763, 52034783653,
  51888016508, 51740652178, 51592689810, 51444128278, 51294966298, 51145202540, 50994835628, 50843864137, 50692286716, 50540101840,
  50387307933, 50233903366, 50079886455, 49925255593, 49770008982, 49614144764, 49457661021, 49300555974, 49142827683, 48984473835,
  48825492367, 48665881075, 48505637548, 48344759541, 48183244469, 48021089969, 47858293256, 47694851686, 47530762459, 47366022670,
  47200629338, 47034579355, 46867869482, 46700496388, 46532456622, 46363746609, 46194362655, 46024300897, 45853557472, 45682128213,
  45510008789, 45337194699, 45163681256, 44989463576, 44814536569, 44638894919, 44462533072, 44285445217, 44107625332, 43929067008,
  43749763508, 43569707740, 43388892219, 43207309029, 43024949779, 42841805544, 42657866831, 42473123426, 42287564344, 42101177707,
  41913950584, 41725868805, 41536916670, 41347076600, 41156328604, 40964648623, 40772580841, 40580123518, 40387336493, 40194247012,
  40000760653, 39806875614, 39612585807, 39417893656, 39222797302, 39027294864, 38831384443, 38635059731, 38438323178, 38241172825,
  38043606689, 37845622769, 37647214520, 37448375312, 37249112187, 37049432272, 36849314956, 36648753380, 36447764091, 36246340198,
  36044484240, 35842217906, 35639505421, 35436339641, 35232723058, 35028663099, 34824147559, 34619174008, 34413739978, 34207842991,
  34001480527, 33794655141, 33587364283, 33379600200, 33171360236, 32962646979, 32753457740, 32543800440, 32333661696, 32123022522,
  31911890856, 31700263815, 31488232091, 31275621381, 31062511969, 30848900839, 30634784936, 30420161161, 30205026373, 29989377387,
  29773210974, 29556517955, 29339300915, 29121556482, 28903281235, 28684471703, 28465124364, 28245229451, 28024789533, 27803800926,
  27582259899, 27360162641, 27137498825, 26914271007, 26690475219, 26466107400, 26241163438, 26015639154, 25789530299, 25562832553,
  25335534597, 25107638899, 24879140916, 24650036024, 24420319518, 24189986611, 23959120204, 23727788670, 23495810664, 23263195794,
  23029923774, 22795989098, 22561401547, 22326140027, 22090198738, 21853666790, 21616442984, 21378521132, 21139894951, 20900557996,
  20660503704, 20419725389, 20178233342, 19936003392, 19693028408, 19449301066, 19204831912, 18959595257, 18713583301, 18466806743,
  18219238634, 17970928158, 17721828445, 17471911228, 17221167490, 16969587942, 16717163076, 16463903989, 16209779757, 15954780085,
  15698894418, 15442111861, 15184443711, 14925855939, 14666336672, 14405873704, 14144488760, 13882152671, 13618800036, 13354471383,
  13089140219, 12822769407, 12555384784, 12286926166, 12017428951, 11746818719, 11475116643, 11202293902, 10928329642, 10653207922,
  10376904434, 10099393665, 9820656679, 9540669801, 9259408489, 8976848971, 8692958887, 8407734148, 8121119366, 7833082652,
  7543590380, 7252606746, 6960093476, 6666010706, 6370314788, 6072960194, 5773897473, 5473085052, 5170450927, 4865933142,
  4559464489, 4250971242, 3940372475, 3627579487, 3312493391, 2995008236, 2674992451, 2352304473, 2026781432, 1698232720,
  1366434383, 1031112613, 691932049, 348465063, 0]

private def c170_out : List Nat :=
[0, 288443076, 576285422, 863527007, 1150167800, 1436207769, 1721646882, 2006485109, 2290722418, 2574358778,
  2857394158, 3139828528, 3421661856, 3702894112, 3983525265, 4263555284, 4542984139, 4821811800, 5100038236, 5377663417,
  5654687313, 5931109894, 6206931130, 6482150991, 6756769448, 7030786470, 7304202028, 7577016093, 7849228635, 8120839625,
  8391849034, 8662256833, 8932062992, 9201267483, 9469870277, 9737871346, 10005270661, 10272068193, 10538263914, 10803857796,
  11068849811, 11333239930, 11597028126, 11860214371, 12122798637, 12384780897, 12646161123, 12906939288, 13167115365, 13426689327,
  13685661146, 13944030796, 14201798250, 14458963481, 14715526463, 14971487169, 15226845574, 15481601651, 15735755374, 15989306717,
  16242255654, 16494602160, 16746346209, 16997487776, 17248026835, 17497963361, 17747297330, 17996028716, 18244157495, 18491683642,
  18738607132, 18984927941, 19230646045, 19475761420, 19720274041, 19964183885, 20207490928, 20450195146, 20692296516, 20933795014,
  21174690618, 21414983304, 21654673049, 21893759830, 22132243624, 22370124409, 22607402162, 22844076861, 23080148483, 23315617006,
  23550482408, 23784744667, 24018403762, 24251459670, 24483912370, 24715761840, 24947008059, 25177651005, 25407690658, 25637126996,
  25865959997, 26094189641, 26321815907, 26548838775, 26775258223, 27001074231, 27226286778, 27450895843, 27674901406, 27898303447,
  28121101945, 28343296880, 28564888232, 28785875980, 29006260104, 29226040584, 29445217399, 29663790530, 29881759956, 30099125658,
  30315887615, 30532045807, 30747600214, 30962550816, 31176897593, 31390640525, 31603779592, 31816314775, 32028246053, 32239573407,
  32450296816, 32660416261, 32869931722, 33078843179, 33287150613, 33494854004, 33701953332, 33908448577, 34114339720, 34319626742,
  34524309623, 34728388343, 34931862883, 35134733224, 35336999347, 35538661232, 35739718860, 35940172212, 36140021269, 36339266012,
  36537906422, 36735942481, 36933374169, 37130201469, 37326424361, 37522042828, 37717056851, 37911466411, 38105271491, 38298472073,
  38491068139, 38683059671, 38874446652, 39065229064, 39255406890, 39444980112, 39633948714, 39822312678, 40010071988, 40197226628,
  40383776581, 40569721830, 40755062360, 40939798155, 41123929198, 41307455475, 41490376970, 41672693667, 41854405552, 42035512610,
  42216014826, 42395912186, 42575204676, 42753892281, 42931974988, 43109452783, 43286325653, 43462593584, 43638256564, 43813314580,
  43987767619, 44161615670, 44334858720, 44507496757, 44679529770, 44850957747, 45021780677, 45191998550, 45361611355, 45530619081,
  45699021719, 45866819258, 46034011689, 46200599002, 46366581188, 46531958239, 46696730146, 46860896900, 47024458493, 47187414917,
  47349766165, 47511512229, 47672653102, 47833188777, 47993119248, 48152444508, 48311164551, 48469279370, 48626788961, 48783693317,
  48939992433, 49095686305, 49250774927, 49405258295, 49559136404, 49712409251, 49865076831, 50017139140, 50168596175, 50319447933,
  50469694410, 50619335603, 50768371509, 50916802126, 51064627451, 51211847481, 51358462215, 51504471650, 51649875784, 51794674615,
  51938868142, 52082456362, 52225439274, 52367816877, 52509589169, 52650756148, 52791317814, 52931274164, 53070625198, 53209370914,
  53347511310, 53485046386, 53621976139, 53758300568, 53894019672, 54029133449, 54163641897, 54297545014, 54430842798, 54563535247,
  54695622358, 54827104128, 54957980555, 55088251635, 55217917365, 55346977741, 55475432759, 55603282414, 55730526702, 55857165617,
  55983199153, 56108627304, 56233450064, 56357667425, 56481279378, 56604285916, 56726687029, 56848482706, 56969672937, 57090257711,
  57210237015, 57329610836, 57448379161, 57566541975, 57684099265, 57801051016, 57917397212, 58033137839, 58148272880, 58262802320,
  58376726144, 58490044335, 58602756877, 58714863754, 58826364950, 58937260449, 59047550235, 59157234292, 59266312605, 59374785158,
  59482651936, 59589912924, 59696568108, 59802617473, 59908061006, 60012898693, 60117130521, 60220756477, 60323776550, 60426190727,
  60527998998, 60629201352, 60729797778, 60829788268, 60929172812, 61027951403, 61126124033, 61223690694, 61320651381, 61417006088,
  61512754810, 61607897543, 61702434284, 61796365029, 61889689777, 61982408527, 62074521278, 62166028031, 62256928786, 62347223546,
  62436912314, 62525995092, 62614471886, 62702342700, 62789607540, 62876266413, 62962319327, 63047766290, 63132607311, 63216842400,
  63300471568, 63383494827, 63465912189, 63547723667, 63628929275, 63709529028, 63789522942, 63868911032, 63947693316, 64025869812,
  64103440538, 64180405514, 64256764759, 64332518294, 64407666141, 64482208322, 64556144860, 64629475778, 64702201100, 64774320850,
  64845835054, 64916743738, 64987046929, 65056744654, 65125836940, 65194323816, 65262205310, 65329481452, 65396152271, 65462217798,
  65527678063, 65592533097, 65656782931, 65720427597, 65783467127, 65845901553, 65907730908, 65968955224, 66029574533, 66089588869,
  66148998265, 66207802753, 66266002367, 66323597139, 66380587103, 66436972291, 66492752735, 66547928468, 66602499523, 66656465931,
  66709827723, 66762584931, 66814737586, 66866285717, 66917229354, 66967568527, 67017303263, 67066433591, 67114959537, 67162881127,
  67210198387, 67256911341, 67303020012, 67348524422, 67393424592, 67437720541, 67481412289, 67524499852, 67566983246, 67608862485,
  67650137582, 67690808547, 67730875390, 67770338118, 67809196736, 67847451247, 67885101652, 67922147950, 67958590138, 67994428210,
  68029662157, 68064291968, 68098317629, 68131739124, 68164556432, 68196769531, 68228378394, 68259382992, 68289783291, 68319579254,
  68348770839, 68377358002, 68405340693, 68432718859, 68459492441, 68485661375, 68511225593, 68536185020, 68560539578, 68584289180,
  68607433735, 68629973144, 68651907303, 68673236098, 68693959409, 68714077108, 68733589057, 68752495109, 68770795125, 68788488977,
  68805576548, 68822057731, 68837932429, 68853200553, 68867862022, 68881916763, 68895364710, 68908205807, 68920440003, 68932067256,
  68943087531, 68953500799, 68963307039, 68972506237, 68981098384, 68989083479, 68996461526, 69003232536, 69009396526, 69014953518,
  69019903541, 69024246628, 69027982819, 69031112159, 69033634699, 69035550495, 69036859607, 69037562100, 69037658044, 69037147513,
  69036030586, 69034307344, 69031977874, 69029042265, 69025500612, 69021353012, 69016599566, 69011240377, 69005275554, 68998705207,
  68991529450, 68983748400, 68975362175, 68966370896, 68956774690, 68946573683, 68935768004, 68924357782, 68912343150, 68899724242,
  68886501194, 68872674143, 68858243227, 68843208587, 68827570363, 68811328696, 68794483730, 68777035607, 68758984472, 68740330469,
  68721073742, 68701214436, 68680752695, 68659688664, 68638022487, 68615754308, 68592884270, 68569412516, 68545339188, 68520664426,
  68495388370, 68469511159, 68443032929, 68415953817, 68388273956, 68359993478, 68331112513, 68301631190, 68271549637, 68240867986,
  68209586366, 68177704904, 68145223722, 68112142939, 68078462670, 68044183028, 68009304120, 67973826053, 67937748930, 67901072848,
  67863797900, 67825924174, 67787451753, 67748380714, 67708711130, 67668443068, 67627576589, 67586111748, 67544048595, 67501387172,
  67458127516, 67414269657, 67369813618, 67324759417, 67279107066, 67232856567, 67186007916, 67138561100, 67090516098, 67041872881,
  66992631410, 66942791639, 66892353511, 66841316960, 66789681911, 66737448278, 66684615964, 66631184863, 66577154859, 66522525823,
  66467297615, 66411470083, 66355043062, 66298016376, 66240389834, 66182163233, 66123336355, 66063908969, 66003880829, 65943251674,
  65882021226, 65820189193, 65757755265, 65694719116, 65631080400, 65566838755, 65501993799, 65436545130, 65370492326, 65303834945,
  65236572523, 65168704573, 65100230583, 65031150019, 64961462319, 64891166896, 64820263133, 64748750386, 64676627980, 64603895208,
  64530551329, 64456595568, 64382027111, 64306845106, 64231048660, 64154636834, 64077608643, 63999963051, 63921698969, 63842815250,
  63763310682, 63683183986, 63602433806, 63521058702, 63439057138, 63356427471, 63273167925, 63189279924, 63104764873, 63019624521,
  62933860768, 62847474946, 62760468369, 62672842307, 62584598038, 62495736821, 62406259896, 62316168484, 62225463764, 62134146921,
  62042219121, 61949681512, 61856535224, 61762781341, 61668420903, 61573454983, 61477884692, 61381711012, 61284934879, 61187557320,
  61089579318, 60991001862, 60891826065, 60792052822, 60691682981, 60590717399, 60489156973, 60387002522, 60284254846, 60180914726,
  60076982924, 59972460182, 59867347253, 59761644870, 59655353718, 59548474460, 59441007772, 59332954309, 59224314770, 59115089770,
  59005279809, 58894885432, 58783907162, 58672346053, 58560202128, 58447475882, 58334167788, 58220278301, 58105807852, 57990756853,
  57875125695, 57758914746, 57642124320, 57524754742, 57406806317, 57288279328, 57169174035, 57049490676, 56929229431, 56808390493,
  56686974032, 56564980196, 56442409110, 56319260837, 56195535454, 56071233015, 55946353549, 55820897062, 55694863534, 55568252921,
  55441065153, 55313300095, 55184957627, 55056037602, 54926539847, 54796464164, 54665810326, 54534578595, 54402769635, 54270383039,
  54137418458, 54003875427, 53869753450, 53735052092, 53599770797, 53463908978, 53327466575, 53190442933, 53052837366, 52914649153,
  52775877541, 52636521742, 52496580933, 52356054357, 52214941119, 52073240288, 51930950894, 51788072036, 51644602667, 51500541699,
  51355888115, 51210640745, 51064798715, 50918360880, 50771325936, 50623692534, 50475459277, 50326624722, 50177187498, 50027146061,
  49876498816, 49725244115, 49573380255, 49420905610, 49267818364, 49114116640, 48959798502, 48804862153, 48649305634, 48493126614,
  48336323013, 48178892607, 48020832969, 47862141836, 47702816605, 47542854897, 47382253909, 47221010978, 47059123289, 46896587919,
  46733401870, 46569562017, 46405065105, 46239907786, 46074086592, 45907597932, 45740438096, 45572603205, 45404089378, 45234892433,
  45065008024, 44894431633, 44723158557, 44551183897, 44378502547, 44205109175, 44030998213, 43856163834, 43680600001, 43504300289,
  43327257946, 43149465865, 42970916547, 42791602061, 42611514001, 42430643428, 42248980833, 42066515989, 41883237896, 41699134662,
  41514193342, 41328399750, 41141738174, 40954191021, 40765738286, 40576355895, 40386585703, 40196425970, 40005936535, 39815144644,
  39623955876, 39432368427, 39240376210, 39047981649, 38855182885, 38661978037, 38468365206, 38274338084, 38079899122, 37885046359,
  37689777814, 37494091485, 37297980826, 37101439208, 36904473673, 36707091348, 36509271622, 36311007636, 36112315937, 35913189634,
  35713631266, 35513662522, 35313247627, 35112379437, 34911060444, 34709298075, 34507080125, 34304404164, 34101267724, 33897668327,
  33693603453, 33489075657, 33284082389, 33078615896, 32872673522, 32666257855, 32459366206, 32252006496, 32044165342, 31835823758,
  31626989682, 31417660231, 31207926098, 30997612979, 30786801157, 30575487617, 30363669304, 30151343119, 29938505921, 29725154525,
  29511285702, 29296890273, 29081970823, 28866523980, 28650546323, 28434034381, 28216984632, 27999387309, 27781244982, 27562553965,
  27343310529, 27123510861, 26903144636, 26682214409, 26460716211, 26238645982, 26015999610, 25792772916, 25568961651, 25344561495,
  25119561129, 24893963021, 24667762628, 24440955326, 24213536410, 23985501093, 23756932276, 23527898332, 23298217916, 23067900636,
  22836926206, 22605289120, 22372999160, 22140035230, 21906391531, 21672157173, 21437230957, 21201606695, 20965278104, 20728238739,
  20490482037, 20252001313, 20012806856, 19772874496, 19532197102, 19290767350, 19048595786, 18805656721, 18561942355, 18317463387,
  18072192868, 17826179982, 17579377859, 17331758232, 17083312084, 16834030126, 16583902850, 16332941353, 16081114711, 15828412629,
  15574824552, 15320339586, 15064969026, 14808678844, 14551457167, 14293291789, 14034204435, 13774165936, 13513110891, 13251079828,
  12988046254, 12723973032, 12458885999, 12192724971, 11925525347, 11657212705, 11387808219, 11117283068, 10845616399, 10572792269,
  10298786371, 10023573192, 9747133796, 9469444508, 9190480786, 8910218858, 8628626364, 8345699215, 8061382024, 7775642900,
  7488448218, 7199762174, 6909546494, 6617761314, 6324362986, 6029305982, 5732540851, 5434026020, 5133689485, 4831469290,
  4527298227, 4221102570, 3912801393, 3602305995, 3289517489, 2974329925, 2656611730, 2336221342, 2012995891, 1686744769,
  1357244023, 1024219843, 687336869, 346167473, 0]

private def c171_out : List Nat :=
[0, 285290072, 569984386, 854082929, 1137585690, 1420492656, 1702803814, 1984519153, 2265638660, 2546162322,
  2826090128, 3105422065, 3384158122, 3662298286, 3939842545, 4216790887, 4493143300, 4768899772, 5044060291, 5318624845,
  5592593422, 5865966011, 6138742599, 6410923175, 6682507728, 6953496245, 7223888715, 7493685126, 7762885467, 8031489727,
  8299497893, 8566909955, 8833725901, 9099945720, 9365569401, 9630596932, 9895028302, 10158863501, 10422102517, 10684745339,
  10946791956, 11208242358, 11469096533, 11729354471, 11989016161, 12248081592, 12506550754, 12764423637, 13021700229, 13278380521,
  13534464502, 13789952162, 14044843490, 14299138476, 14552837111, 14805939384, 15058445285, 15310354804, 15561667932, 15812384658,
  16062504973, 16312028868, 16560956332, 16809287356, 17057021931, 17304160047, 17550701695, 17796646866, 18041995550, 18286747739,
  18530903423, 18774462593, 19017425240, 19259791356, 19501560931, 19742733957, 19983310425, 20223290326, 20462673652, 20701460394,
  20939650544, 21177244093, 21414241033, 21650641355, 21886445051, 22121652113, 22356262533, 22590276303, 22823693415, 23056513860,
  23288737631, 23520364719, 23751395117, 23981828816, 24211665809, 24440906088, 24669549645, 24897596472, 25125046562, 25351899906,
  25578156497, 25803816327, 26028879388, 26253345673, 26477215174, 26700487882, 26923163791, 27145242892, 27366725177, 27587610638,
  27807899268, 28027591058, 28246686001, 28465184088, 28683085312, 28900389664, 29117097136, 29333207720, 29548721407, 29763638189,
  29977958058, 30191681006, 30404807024, 30617336104, 30829268237, 31040603415, 31251341629, 31461482870, 31671027130, 31879974400,
  32088324672, 32296077937, 32503234185, 32709793409, 32915755599, 33121120747, 33325888843, 33530059879, 33733633846, 33936610735,
  34138990537, 34340773244, 34541958846, 34742547335, 34942538701, 35141932936, 35340730031, 35538929977, 35736532766, 35933538389,
  36129946837, 36325758101, 36520972172, 36715589042, 36909608703, 37103031146, 37295856362, 37488084343, 37679715081, 37870748568,
  38061184795, 38251023754, 38440265437, 38628909836, 38816956944, 39004406752, 39191259253, 39377514439, 39563172303, 39748232837,
  39932696035, 40116561889, 40299830391, 40482501535, 40664575315, 40846051723, 41026930753, 41207212399, 41386896654, 41565983512,
  41744472967, 41922365014, 42099659646, 42276356858, 42452456645, 42627959002, 42802863923, 42977171403, 43150881438, 43323994023,
  43496509154, 43668426826, 43839747036, 44010469779, 44180595052, 44350122851, 44519053172, 44687386013, 44855121370, 45022259241,
  45188799623, 45354742513, 45520087909, 45684835809, 45848986211, 46012539113, 46175494514, 46337852412, 46499612806, 46660775695,
  46821341078, 46981308954, 47140679323, 47299452184, 47457627537, 47615205382, 47772185719, 47928568548, 48084353870, 48239541685,
  48394131994, 48548124797, 48701520096, 48854317892, 49006518186, 49158120979, 49309126273, 49459534069, 49609344369, 49758557175,
  49907172488, 50055190311, 50202610645, 50349433493, 50495658856, 50641286737, 50786317138, 50930750061, 51074585509, 51217823483,
  51360463986, 51502507021, 51643952589, 51784800692, 51925051333, 52064704514, 52203760236, 52342218502, 52480079313, 52617342671,
  52754008577, 52890077033, 53025548040, 53160421599, 53294697710, 53428376374, 53561457592, 53693941363, 53825827687, 53957116563,
  54087807990, 54217901967, 54347398493, 54476297565, 54604599180, 54732303335, 54859410027, 54985919251, 55111831003, 55237145277,
  55361862068, 55485981368, 55609503170, 55732427466, 55854754247, 55976483502, 56097615221, 56218149393, 56338086006, 56457425048,
  56576166505, 56694310364, 56811856612, 56928805234, 57045156216, 57160909543, 57276065201, 57390623174, 57504583448, 57617946007,
  57730710836, 57842877920, 57954447243, 58065418790, 58175792547, 58285568498, 58394746629, 58503326925, 58611309372, 58718693955,
  58825480661, 58931669477, 59037260389, 59142253385, 59246648453, 59350445580, 59453644755, 59556245968, 59658249207, 59759654463,
  59860461726, 59960670988, 60060282240, 60159295474, 60257710683, 60355527861, 60452747001, 60549368099, 60645391149, 60740816148,
  60835643093, 60929871980, 61023502808, 61116535576, 61208970283, 61300806929, 61392045516, 61482686045, 61572728518, 61662172938,
  61751019310, 61839267637, 61926917926, 62013970182, 62100424412, 62186280623, 62271538824, 62356199024, 62440261233, 62523725461,
  62606591719, 62688860019, 62770530374, 62851602797, 62932077302, 63011953904, 63091232618, 63169913460, 63247996447, 63325481597,
  63402368927, 63478658456, 63554350203, 63629444188, 63703940431, 63777838953, 63851139776, 63923842922, 63995948413, 64067456273,
  64138366525, 64208679193, 64278394302, 64347511878, 64416031945, 64483954529, 64551279657, 64618007355, 64684137650, 64749670570,
  64814606142, 64878944393, 64942685351, 65005829045, 65068375502, 65130324751, 65191676819, 65252431736, 65312589529, 65372150227,
  65431113857, 65489480448, 65547250027, 65604422622, 65660998261, 65716976970, 65772358776, 65827143705, 65881331783, 65934923035,
  65987917487, 66040315162, 66092116083, 66143320274, 66193927757, 66243938552, 66293352680, 66342170161, 66390391013, 66438015253,
  66485042898, 66531473962, 66577308459, 66622546402, 66667187802, 66711232668, 66754681008, 66797532828, 66839788133, 66881446926,
  66922509208, 66962974978, 67002844233, 67042116967, 67080793173, 67118872841, 67156355958, 67193242510, 67229532479, 67265225845,
  67300322584, 67334822670, 67368726074, 67402032763, 67434742700, 67466855846, 67498372156, 67529291584, 67559614077, 67589339580,
  67618468033, 67646999370, 67674933522, 67702270413, 67729009963, 67755152086, 67780696691, 67805643679, 67829992946, 67853744380,
  67876897863, 67899453268, 67921410461, 67942769298, 67963529626, 67983691301, 68003254189, 68022218163, 68040583107, 68058348917,
  68075515498, 68092082761, 68108050626, 68123419020, 68138187878, 68152357143, 68165926764, 68178896697, 68191266905, 68203037359,
  68214208036, 68224778918, 68234749995, 68244121263, 68252892723, 68261064382, 68268636254, 68275608357, 68281980715, 68287753357,
  68292926318, 68297499639, 68301473365, 68304847547, 68307622239, 68309797500, 68311373393, 68312349986, 68312727351, 68312505563,
  68311684701, 68310264848, 68308246090, 68305628517, 68302412222, 68298597301, 68294183852, 68289171979, 68283561786, 68277353381,
  68270546873, 68263142375, 68255140004, 68246539876, 68237342109, 68227546825, 68217154145, 68206164193, 68194577095, 68182392977,
  68169611968, 68156234196, 68142259791, 68127688884, 68112521606, 68096758089, 68080398466, 68063442869, 68045891431, 68027744286,
  68009001565, 67989663402, 67969729928, 67949201275, 67928077574, 67906358956, 67884045549, 67861137482, 67837634882, 67813537875,
  67788846586, 67763561137, 67737681648, 67711208239, 67684141027, 67656480127, 67628225655, 67599377730, 67569936467, 67539901978,
  67509274373, 67478053758, 67446240234, 67413833900, 67380834850, 67347243178, 67313058972, 67278282316, 67242913289, 67206951966,
  67170398415, 67133252701, 67095514882, 67057185011, 67018263136, 66978749299, 66938643534, 66897945872, 66856656335, 66814774939,
  66772301694, 66729236604, 66685579667, 66641330872, 66596490202, 66551057630, 66505033121, 66458416633, 66411208114, 66363407504,
  66315014733, 66266029722, 66216452382, 66166282615, 66115520311, 66064165351, 66012217604, 65959676931, 65906543178, 65852816180,
  65798495761, 65743581731, 65688073887, 65631972014, 65575275883, 65517985250, 65460099856, 65401619429, 65342543681, 65282872306,
  65222604984, 65161741377, 65100281130, 65038223868, 64975569199, 64912316711, 64848465971, 64784016528, 64718967906, 64653319609,
  64587071117, 64520221885, 64452771343, 64384718894, 64316063915, 64246805752, 64176943721, 64106477109, 64035405168, 63963727114,
  63891442129, 63818549354, 63745047889, 63670936790, 63596215068, 63520881683, 63444935542, 63368375494, 63291200325, 63213408754,
  63134999425, 63055970897, 62976321635, 62896049998, 62815154214, 62733635674, 62651495753, 62568735807, 62485357533, 62401362779,
  62316752829, 62231528949, 62145692362, 62059244299, 61972185971, 61884518573, 61796243280, 61707361225, 61617873548, 61527781370,
  61437085795, 61345787908, 61253888751, 61161389319, 61068290643, 60974593791, 60880299703, 60785409273, 60689923488, 60593843287,
  60497169620, 60399903558, 60302045956, 60203597622, 60104559375, 60004932071, 59904716491, 59803913397, 59702523532, 59600547620,
  59497986366, 59394840486, 59291110677, 59186797586, 59081901841, 58976424082, 58870364928, 58763725043, 58656505007, 58548705286,
  58440326391, 58331368811, 58221833564, 58111720642, 58001030507, 57889763601, 57777920344, 57665501137, 57552506360, 57438936372,
  57324791510, 57210072057, 57094778308, 56978910538, 56862469000, 56745453924, 56627865520, 56509703938, 56390969342, 56271661875,
  56151781657, 56031328784, 55910303292, 55788705231, 55666534628, 55543791486, 55420475784, 55296587477, 55172126495, 55047092743,
  54921486060, 54795306301, 54668553296, 54541226847, 54413326732, 54284852700, 54155804988, 54026184231, 53895989999, 53765221921,
  53633879511, 53501962252, 53369469687, 53236401240, 53102756303, 52968534793, 52833736036, 52698359326, 52562403924, 52425869057,
  52288753919, 52151057669, 52012779532, 51873918595, 51734473909, 51594444489, 51453829416, 51312627627, 51170838018, 51028459556,
  50885491056, 50741931626, 50597780107, 50453035181, 50307695485, 50161759609, 50015226096, 49868093562, 49720360451, 49572025156,
  49423086017, 49273541321, 49123389429, 48972628515, 48821256693, 48669272017, 48516672679, 48363456711, 48209621775, 48055165782,
  47900086502, 47744381500, 47588048506, 47431084913, 47273488334, 47115255962, 46956385130, 46796873018, 46636716701, 46475913178,
  46314459322, 46152351876, 45989587492, 45826162702, 45662073915, 45497317422, 45331889347, 45165785813, 44999002640, 44831535488,
  44663379844, 44494531014, 44324984105, 44154734022, 43983775443, 43812102812, 43639710315, 43466591930, 43292741249, 43118151539,
  42942815712, 42766726293, 42589875375, 42412254580, 42233855000, 42054667159, 41874680869, 41693885172, 41512268222, 41329817127,
  41146517762, 40962354483, 40777309776, 40591363728, 40404492382, 40217234967, 40029589751, 39841554994, 39653190535, 39464523620,
  39275459827, 39085997354, 38896130113, 38705860528, 38515186740, 38324106868, 38132619013, 37940716867, 37748402881, 37555675094,
  37362531524, 37168970170, 36974984487, 36780567845, 36585727286, 36390469937, 36194775187, 35998636177, 35802069454, 35605068127,
  35407634735, 35209790967, 35011501048, 34812757834, 34613563817, 34413926424, 34213833450, 34013282465, 33812271001, 33610796580,
  33408856682, 33206453862, 33003585570, 32800244053, 32596426655, 32392135964, 32187369291, 31982134557, 31776418379, 31570201771,
  31363492671, 31156288196, 30948679038, 30740490894, 30531804048, 30322615484, 30112922147, 29902720938, 29692008716, 29480782296,
  29269038449, 29056767996, 28843973522, 28630651655, 28416798974, 28202412008, 27987487235, 27772014888, 27555997536, 27339431495,
  27122313034, 26904638342, 26686397093, 26467591841, 26248218619, 26028273366, 25807751970, 25586650252, 25364963963, 25142688783,
  24919813393, 24696340261, 24472264844, 24247582518, 24022288578, 23796378237, 23569934396, 23343025428, 23115469988, 22887277684,
  22658428230, 22428916120, 22198751135, 21967912181, 21736393458, 21504284076, 21271482836, 21037983550, 20803779935, 20568865546,
  20333233820, 20096878071, 19859808590, 19622001206, 19383448788, 19144144012, 18904097424, 18663283335, 18421693945, 18179339953,
  17936194410, 17692306500, 17447629353, 17202134702, 16955813530, 16708656548, 16460654248, 16211817727, 15962116061, 15711538955,
  15460075854, 15207715863, 14954470279, 14700305073, 14445208372, 14189167970, 13932205592, 13674292069, 13415362000, 13155455913,
  12894547315, 12632599069, 12369637012, 12105600960, 11840526311, 11574338645, 11307059135, 11038658960, 10769117266, 10498418112,
  10226537190, 9953448987, 9679134567, 9403570255, 9126731509, 8848594557, 8569127039, 8288324866, 8006132650, 7722518502,
  7437448796, 7150887728, 6862797024, 6573136820, 6281863468, 5988931440, 5694291285, 5397901430, 5099689871, 4799594652,
  4497548565, 4193477884, 3887301683, 3578931261, 3268267731, 2955205142, 2639611923, 2321346511, 2000246036, 1676119890,
  1348744119, 1017844915, 683086917, 344042497, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 954 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 824 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 117697020 118609400 1000000 tailC_130_1024 824 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 747745615276 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    747745615276 * 912380 ^ 300 ≤ 1 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 954, (runPrimalTours 954 130 1024 300 (gsInitList180 954)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 954) (b := 130) (epsP := 1024) (s_sub_b := 824) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 117697020) (bp := 118609400) (p := 912380) (q := 1000000)
    (D := 1000000000) (A := 747745615276) (B := 1) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_ch0 : runPrimalTours 954 170 44000 14 u130 = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 784) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 954 170 44000 5 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 784) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 954 170 44000 19 u130 = c170_out := by
  have ha0 : runPrimalTours 954 170 44000 14 u130 = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 954 170 44000 19 u130 = c170_out :=
    (congrArg (fun t => runPrimalTours 954 170 44000 t u130) (show (19 : Nat) = 14 + 5 from rfl)).trans
      ((runPrimalTours_add 954 170 44000 14 5 u130).trans
        ((congrArg (runPrimalTours 954 170 44000 5) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 954 171 44000 8 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 783) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 954 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 954 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 283980164 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 954 W14_D_FIN W14_EPS_172 (runCone 954 w14OuterCone c171_out) = 283980164 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 283980164 D24 (47376119 * 47376119) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 954 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 954 954 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 954 954 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 954, (gsSchedUQ24_180 954 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 954 w14OuterStages = (runPrimalTours 954 171 W14_EPS_172 8 (runPrimalTours 954 170 W14_EPS_172 19 (runPrimalTours 954 130 W14_EPS_PRE 300 (gsInitList180 954)))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 954 w14OuterStages = (runPrimalTours 954 171 44000 8 (runPrimalTours 954 170 44000 19 (runPrimalTours 954 130 1024 300 (gsInitList180 954)))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 954, (runPrimalTours 954 170 44000 19 (runPrimalTours 954 130 1024 300 (gsInitList180 954))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 19 h_stage0_le r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 8 h1 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 954 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 954) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 954) (le_refl 954)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 954) (le_refl 954)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 283980164 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 954 W14_D_FIN W14_EPS_172
            (runCone 954 w14OuterCone (gsSchedUQ24_180 954 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 954 W14_D_FIN W14_EPS_172 (runCone 954 w14OuterCone c171_out) := hmono_n
      _ = 283980164 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((283980164 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((47376119 * 47376119 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
