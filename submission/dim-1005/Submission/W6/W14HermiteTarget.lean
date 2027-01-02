import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 1005` Hermite Multiplier (`gamma = 75434276 / 10000 = 7543.427600`)

Certifies the complete Wave-16 outer schedule (`130x300 -> 169x1 -> 170x22 -> 171x4` + 4-sweep `172`-cone [685, 514, 343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `299588040` (`gamma_exact = 7543.332591 <= 7543.427600`).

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
def W14_GAMMA_NUM : Nat := 75434276
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 300 W14_EPS_PRE
  , .primal 169 1 W14_EPS_172
  , .primal 170 22 W14_EPS_172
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
[0, 2535991552, 5066931328, 7592819328, 10113655552, 12629440000, 15140172672, 17645853568, 20146482688, 22642060032,
  25132585600, 27618059392, 30098481408, 32573851648, 35044170112, 37509436800, 39969651712, 42424814848, 44874926208, 47319985792,
  49759993600, 52194949632, 54624853888, 57049706368, 59469507072, 61884256000, 64293953152, 66698598528, 69098192128, 71492733952,
  73882224000, 76266662272, 78646048768, 81020383488, 83389666432, 85753897600, 88113076992, 90467204608, 92816280448, 95160304512,
  97499276800, 99833197312, 102162066048, 104485883008, 106804648192, 109118361600, 111427023232, 113730633088, 116029191168, 118322697472,
  120611152000, 122894554752, 125172905728, 127446204928, 129714452352, 131977648000, 134235791872, 136488883968, 138736924288, 140979912832,
  143217849600, 145450734592, 147678567808, 149901349248, 152119078912, 154331756800, 156539382912, 158741957248, 160939479808, 163131950592,
  165319369600, 167501736832, 169679052288, 171851315968, 174018527872, 176180688000, 178337796352, 180489852928, 182636857728, 184778810752,
  186915712000, 189047561472, 191174359168, 193296105088, 195412799232, 197524441600, 199631032192, 201732571008, 203829058048, 205920493312,
  208006876800, 210088208512, 212164488448, 214235716608, 216301892992, 218363017600, 220419090432, 222470111488, 224516080768, 226556998272,
  228592864000, 230623677952, 232649440128, 234670150528, 236685809152, 238696416000, 240701971072, 242702474368, 244697925888, 246688325632,
  248673673600, 250653969792, 252629214208, 254599406848, 256564547712, 258524636800, 260479674112, 262429659648, 264374593408, 266314475392,
  268249305600, 270179084032, 272103810688, 274023485568, 275938108672, 277847680000, 279752199552, 281651667328, 283546083328, 285435447552,
  287319760000, 289199020672, 291073229568, 292942386688, 294806492032, 296665545600, 298519547392, 300368497408, 302212395648, 304051242112,
  305885036800, 307713779712, 309537470848, 311356110208, 313169697792, 314978233600, 316781717632, 318580149888, 320373530368, 322161859072,
  323945136000, 325723361152, 327496534528, 329264656128, 331027725952, 332785744000, 334538710272, 336286624768, 338029487488, 339767298432,
  341500057600, 343227764992, 344950420608, 346668024448, 348380576512, 350088076800, 351790525312, 353487922048, 355180267008, 356867560192,
  358549801600, 360226991232, 361899129088, 363566215168, 365228249472, 366885232000, 368537162752, 370184041728, 371825868928, 373462644352,
  375094368000, 376721039872, 378342659968, 379959228288, 381570744832, 383177209600, 384778622592, 386374983808, 387966293248, 389552550912,
  391133756800, 392709910912, 394281013248, 395847063808, 397408062592, 398964009600, 400514904832, 402060748288, 403601539968, 405137279872,
  406667968000, 408193604352, 409714188928, 411229721728, 412740202752, 414245632000, 415746009472, 417241335168, 418731609088, 420216831232,
  421697001600, 423172120192, 424642187008, 426107202048, 427567165312, 429022076800, 430471936512, 431916744448, 433356500608, 434791204992,
  436220857600, 437645458432, 439065007488, 440479504768, 441888950272, 443293344000, 444692685952, 446086976128, 447476214528, 448860401152,
  450239536000, 451613619072, 452982650368, 454346629888, 455705557632, 457059433600, 458408257792, 459752030208, 461090750848, 462424419712,
  463753036800, 465076602112, 466395115648, 467708577408, 469016987392, 470320345600, 471618652032, 472911906688, 474200109568, 475483260672,
  476761360000, 478034407552, 479302403328, 480565347328, 481823239552, 483076080000, 484323868672, 485566605568, 486804290688, 488036924032,
  489264505600, 490487035392, 491704513408, 492916939648, 494124314112, 495326636800, 496523907712, 497716126848, 498903294208, 500085409792,
  501262473600, 502434485632, 503601445888, 504763354368, 505920211072, 507072016000, 508218769152, 509360470528, 510497120128, 511628717952,
  512755264000, 513876758272, 514993200768, 516104591488, 517210930432, 518312217600, 519408452992, 520499636608, 521585768448, 522666848512,
  523742876800, 524813853312, 525879778048, 526940651008, 527996472192, 529047241600, 530092959232, 531133625088, 532169239168, 533199801472,
  534225312000, 535245770752, 536261177728, 537271532928, 538276836352, 539277088000, 540272287872, 541262435968, 542247532288, 543227576832,
  544202569600, 545172510592, 546137399808, 547097237248, 548052022912, 549001756800, 549946438912, 550886069248, 551820647808, 552750174592,
  553674649600, 554594072832, 555508444288, 556417763968, 557322031872, 558221248000, 559115412352, 560004524928, 560888585728, 561767594752,
  562641552000, 563510457472, 564374311168, 565233113088, 566086863232, 566935561600, 567779208192, 568617803008, 569451346048, 570279837312,
  571103276800, 571921664512, 572735000448, 573543284608, 574346516992, 575144697600, 575937826432, 576725903488, 577508928768, 578286902272,
  579059824000, 579827693952, 580590512128, 581348278528, 582100993152, 582848656000, 583591267072, 584328826368, 585061333888, 585788789632,
  586511193600, 587228545792, 587940846208, 588648094848, 589350291712, 590047436800, 590739530112, 591426571648, 592108561408, 592785499392,
  593457385600, 594124220032, 594786002688, 595442733568, 596094412672, 596741040000, 597382615552, 598019139328, 598650611328, 599277031552,
  599898400000, 600514716672, 601125981568, 601732194688, 602333356032, 602929465600, 603520523392, 604106529408, 604687483648, 605263386112,
  605834236800, 606400035712, 606960782848, 607516478208, 608067121792, 608612713600, 609153253632, 609688741888, 610219178368, 610744563072,
  611264896000, 611780177152, 612290406528, 612795584128, 613295709952, 613790784000, 614280806272, 614765776768, 615245695488, 615720562432,
  616190377600, 616655140992, 617114852608, 617569512448, 618019120512, 618463676800, 618903181312, 619337634048, 619767035008, 620191384192,
  620610681600, 621024927232, 621434121088, 621838263168, 622237353472, 622631392000, 623020378752, 623404313728, 623783196928, 624157028352,
  624525808000, 624889535872, 625248211968, 625601836288, 625950408832, 626293929600, 626632398592, 626965815808, 627294181248, 627617494912,
  627935756800, 628248966912, 628557125248, 628860231808, 629158286592, 629451289600, 629739240832, 630022140288, 630299987968, 630572783872,
  630840528000, 631103220352, 631360860928, 631613449728, 631860986752, 632103472000, 632340905472, 632573287168, 632800617088, 633022895232,
  633240121600, 633452296192, 633659419008, 633861490048, 634058509312, 634250476800, 634437392512, 634619256448, 634796068608, 634967828992,
  635134537600, 635296194432, 635452799488, 635604352768, 635750854272, 635892304000, 636028701952, 636160048128, 636286342528, 636407585152,
  636523776000, 636634915072, 636741002368, 636842037888, 636938021632, 637028953600, 637114833792, 637195662208, 637271438848, 637342163712,
  637407836800, 637468458112, 637524027648, 637574545408, 637620011392, 637660425600, 637695788032, 637726098688, 637751357568, 637771564672,
  637786720000, 637796823552, 637801875328, 637801875328, 637796823552, 637786720000, 637771564672, 637751357568, 637726098688, 637695788032,
  637660425600, 637620011392, 637574545408, 637524027648, 637468458112, 637407836800, 637342163712, 637271438848, 637195662208, 637114833792,
  637028953600, 636938021632, 636842037888, 636741002368, 636634915072, 636523776000, 636407585152, 636286342528, 636160048128, 636028701952,
  635892304000, 635750854272, 635604352768, 635452799488, 635296194432, 635134537600, 634967828992, 634796068608, 634619256448, 634437392512,
  634250476800, 634058509312, 633861490048, 633659419008, 633452296192, 633240121600, 633022895232, 632800617088, 632573287168, 632340905472,
  632103472000, 631860986752, 631613449728, 631360860928, 631103220352, 630840528000, 630572783872, 630299987968, 630022140288, 629739240832,
  629451289600, 629158286592, 628860231808, 628557125248, 628248966912, 627935756800, 627617494912, 627294181248, 626965815808, 626632398592,
  626293929600, 625950408832, 625601836288, 625248211968, 624889535872, 624525808000, 624157028352, 623783196928, 623404313728, 623020378752,
  622631392000, 622237353472, 621838263168, 621434121088, 621024927232, 620610681600, 620191384192, 619767035008, 619337634048, 618903181312,
  618463676800, 618019120512, 617569512448, 617114852608, 616655140992, 616190377600, 615720562432, 615245695488, 614765776768, 614280806272,
  613790784000, 613295709952, 612795584128, 612290406528, 611780177152, 611264896000, 610744563072, 610219178368, 609688741888, 609153253632,
  608612713600, 608067121792, 607516478208, 606960782848, 606400035712, 605834236800, 605263386112, 604687483648, 604106529408, 603520523392,
  602929465600, 602333356032, 601732194688, 601125981568, 600514716672, 599898400000, 599277031552, 598650611328, 598019139328, 597382615552,
  596741040000, 596094412672, 595442733568, 594786002688, 594124220032, 593457385600, 592785499392, 592108561408, 591426571648, 590739530112,
  590047436800, 589350291712, 588648094848, 587940846208, 587228545792, 586511193600, 585788789632, 585061333888, 584328826368, 583591267072,
  582848656000, 582100993152, 581348278528, 580590512128, 579827693952, 579059824000, 578286902272, 577508928768, 576725903488, 575937826432,
  575144697600, 574346516992, 573543284608, 572735000448, 571921664512, 571103276800, 570279837312, 569451346048, 568617803008, 567779208192,
  566935561600, 566086863232, 565233113088, 564374311168, 563510457472, 562641552000, 561767594752, 560888585728, 560004524928, 559115412352,
  558221248000, 557322031872, 556417763968, 555508444288, 554594072832, 553674649600, 552750174592, 551820647808, 550886069248, 549946438912,
  549001756800, 548052022912, 547097237248, 546137399808, 545172510592, 544202569600, 543227576832, 542247532288, 541262435968, 540272287872,
  539277088000, 538276836352, 537271532928, 536261177728, 535245770752, 534225312000, 533199801472, 532169239168, 531133625088, 530092959232,
  529047241600, 527996472192, 526940651008, 525879778048, 524813853312, 523742876800, 522666848512, 521585768448, 520499636608, 519408452992,
  518312217600, 517210930432, 516104591488, 514993200768, 513876758272, 512755264000, 511628717952, 510497120128, 509360470528, 508218769152,
  507072016000, 505920211072, 504763354368, 503601445888, 502434485632, 501262473600, 500085409792, 498903294208, 497716126848, 496523907712,
  495326636800, 494124314112, 492916939648, 491704513408, 490487035392, 489264505600, 488036924032, 486804290688, 485566605568, 484323868672,
  483076080000, 481823239552, 480565347328, 479302403328, 478034407552, 476761360000, 475483260672, 474200109568, 472911906688, 471618652032,
  470320345600, 469016987392, 467708577408, 466395115648, 465076602112, 463753036800, 462424419712, 461090750848, 459752030208, 458408257792,
  457059433600, 455705557632, 454346629888, 452982650368, 451613619072, 450239536000, 448860401152, 447476214528, 446086976128, 444692685952,
  443293344000, 441888950272, 440479504768, 439065007488, 437645458432, 436220857600, 434791204992, 433356500608, 431916744448, 430471936512,
  429022076800, 427567165312, 426107202048, 424642187008, 423172120192, 421697001600, 420216831232, 418731609088, 417241335168, 415746009472,
  414245632000, 412740202752, 411229721728, 409714188928, 408193604352, 406667968000, 405137279872, 403601539968, 402060748288, 400514904832,
  398964009600, 397408062592, 395847063808, 394281013248, 392709910912, 391133756800, 389552550912, 387966293248, 386374983808, 384778622592,
  383177209600, 381570744832, 379959228288, 378342659968, 376721039872, 375094368000, 373462644352, 371825868928, 370184041728, 368537162752,
  366885232000, 365228249472, 363566215168, 361899129088, 360226991232, 358549801600, 356867560192, 355180267008, 353487922048, 351790525312,
  350088076800, 348380576512, 346668024448, 344950420608, 343227764992, 341500057600, 339767298432, 338029487488, 336286624768, 334538710272,
  332785744000, 331027725952, 329264656128, 327496534528, 325723361152, 323945136000, 322161859072, 320373530368, 318580149888, 316781717632,
  314978233600, 313169697792, 311356110208, 309537470848, 307713779712, 305885036800, 304051242112, 302212395648, 300368497408, 298519547392,
  296665545600, 294806492032, 292942386688, 291073229568, 289199020672, 287319760000, 285435447552, 283546083328, 281651667328, 279752199552,
  277847680000, 275938108672, 274023485568, 272103810688, 270179084032, 268249305600, 266314475392, 264374593408, 262429659648, 260479674112,
  258524636800, 256564547712, 254599406848, 252629214208, 250653969792, 248673673600, 246688325632, 244697925888, 242702474368, 240701971072,
  238696416000, 236685809152, 234670150528, 232649440128, 230623677952, 228592864000, 226556998272, 224516080768, 222470111488, 220419090432,
  218363017600, 216301892992, 214235716608, 212164488448, 210088208512, 208006876800, 205920493312, 203829058048, 201732571008, 199631032192,
  197524441600, 195412799232, 193296105088, 191174359168, 189047561472, 186915712000, 184778810752, 182636857728, 180489852928, 178337796352,
  176180688000, 174018527872, 171851315968, 169679052288, 167501736832, 165319369600, 163131950592, 160939479808, 158741957248, 156539382912,
  154331756800, 152119078912, 149901349248, 147678567808, 145450734592, 143217849600, 140979912832, 138736924288, 136488883968, 134235791872,
  131977648000, 129714452352, 127446204928, 125172905728, 122894554752, 120611152000, 118322697472, 116029191168, 113730633088, 111427023232,
  109118361600, 106804648192, 104485883008, 102162066048, 99833197312, 97499276800, 95160304512, 92816280448, 90467204608, 88113076992,
  85753897600, 83389666432, 81020383488, 78646048768, 76266662272, 73882224000, 71492733952, 69098192128, 66698598528, 64293953152,
  61884256000, 59469507072, 57049706368, 54624853888, 52194949632, 49759993600, 47319985792, 44874926208, 42424814848, 39969651712,
  37509436800, 35044170112, 32573851648, 30098481408, 27618059392, 25132585600, 22642060032, 20146482688, 17645853568, 15140172672,
  12629440000, 10113655552, 7592819328, 5066931328, 2535991552, 0]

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
[0, 361759269, 722799033, 1083119292, 1442720046, 1801601295, 2159763038, 2517205276, 2873928009, 3229931237,
  3585214960, 3939779178, 4293623891, 4646749099, 4999154802, 5350841000, 5701807693, 6052054881, 6401582564, 6750390742,
  7098479415, 7445848583, 7792498246, 8138428404, 8483639057, 8828130205, 9171901848, 9514953986, 9857286619, 10198899747,
  10539793370, 10879967488, 11219422102, 11558157211, 11896172815, 12233468914, 12570045508, 12905902597, 13241040181, 13575458260,
  13909156834, 14242135903, 14574395467, 14905935527, 15236756082, 15566857132, 15896238677, 16224900717, 16552843252, 16880066282,
  17206569807, 17532353827, 17857418342, 18181763352, 18505388857, 18828294857, 19150481352, 19471948342, 19792695827, 20112723807,
  20432032282, 20750621252, 21068490717, 21385640677, 21702071132, 22017782082, 22332773527, 22647045467, 22960597901, 23273430830,
  23585544254, 23896938173, 24207612587, 24517567495, 24826802898, 25135318796, 25443115188, 25750192075, 26056549457, 26362187333,
  26667105704, 26971304570, 27274783930, 27577543785, 27879584134, 28180904978, 28481506317, 28781388150, 29080550478, 29378993300,
  29676716617, 29973720428, 30270004734, 30565569534, 30860414829, 31154540618, 31447946902, 31740633680, 32032600953, 32323848720,
  32614376982, 32904185738, 33193274989, 33481644734, 33769294974, 34056225708, 34342436937, 34627928661, 34912700879, 35196753592,
  35480086800, 35762700502, 36044594699, 36325769391, 36606224578, 36885960260, 37164976436, 37443273107, 37720850273, 37997707934,
  38273846090, 38549264741, 38823963888, 39097943530, 39371203667, 39643744299, 39915565427, 40186667050, 40457049168, 40726711782,
  40995654891, 41263878496, 41531382596, 41798167192, 42064232283, 42329577870, 42594203953, 42858110531, 43121297605, 43383765175,
  43645513241, 43906541803, 44166850861, 44426440414, 44685310463, 44943461008, 45200892049, 45457603586, 45713595619, 45968868148,
  46223421173, 46477254694, 46730368711, 46982763224, 47234438232, 47485393736, 47735629736, 47985146232, 48233943224, 48482020711,
  48729378694, 48976017173, 49221936147, 49467135617, 49711615582, 49955376043, 50198416999, 50440738450, 50682340397, 50923222839,
  51163385776, 51402829208, 51641553135, 51879557556, 52116842472, 52353407883, 52589253788, 52824380188, 53058787082, 53292474470,
  53525442352, 53757690728, 53989219598, 54220028962, 54450118820, 54679489172, 54908140017, 55136071356, 55363283188, 55589775513,
  55815548331, 56040601643, 56264935448, 56488549745, 56711444535, 56933619818, 57155075594, 57375811863, 57595828624, 57815125878,
  58033703624, 58251561863, 58468700594, 58685119818, 58900819534, 59115799743, 59330060444, 59543601638, 59756423324, 59968525503,
  60179908175, 60390571339, 60600514996, 60809739146, 61018243789, 61226028925, 61433094554, 61639440676, 61845067291, 62049974400,
  62254162003, 62457630099, 62660378689, 62862407774, 63063717353, 63264307426, 63464177994, 63663329057, 63861760616, 64059472670,
  64256465220, 64452738266, 64648291808, 64843125846, 65037240381, 65230635413, 65423310942, 65615266969, 65806503494, 65997020517,
  66186818038, 66375896058, 66564254577, 66751893595, 66938813112, 67125013129, 67310493645, 67495254661, 67679296177, 67862618194,
  68045220711, 68227103728, 68408267246, 68588711265, 68768435785, 68947440806, 69125726327, 69303292349, 69480138872, 69656265896,
  69831673421, 70006361447, 70180329973, 70353579000, 70526108527, 70697918555, 70869009083, 71039380110, 71209031637, 71377963663,
  71546176188, 71713669212, 71880442734, 72046496754, 72211831272, 72376446287, 72540341799, 72703517807, 72865974311, 73027711311,
  73188728806, 73349026795, 73508605278, 73667464254, 73825603723, 73983023685, 74139724139, 74295705084, 74450966520, 74605508446,
  74759330861, 74912433765, 75064817158, 75216481039, 75367425407, 75517650262, 75667155604, 75815941431, 75964007744, 76111354542,
  76257981824, 76403889590, 76549077840, 76693546573, 76837295789, 76980325487, 77122635668, 77264226331, 77405097475, 77545249101,
  77684681208, 77823393797, 77961386867, 78098660418, 78235214450, 78371048964, 78506163959, 78640559435, 78774235393, 78907191833,
  79039428755, 79170946160, 79301744048, 79431822420, 79561181276, 79689820616, 79817740442, 79944940754, 80071421552, 80197182838,
  80322224612, 80446546876, 80570149630, 80693032876, 80815196614, 80936640846, 81057365572, 81177370794, 81296656514, 81415222732,
  81533069450, 81650196670, 81766604392, 81882292619, 81997261351, 82111510591, 82225040339, 82337850598, 82449941369, 82561312653,
  82671964452, 82781896768, 82891109602, 82999602955, 83107376829, 83214431225, 83320766145, 83426381590, 83531277561, 83635454060,
  83738911087, 83841648643, 83943666729, 84044965346, 84145544494, 84245404174, 84344544385, 84442965128, 84540666403, 84637648209,
  84733910546, 84829453414, 84924276811, 85018380737, 85111765190, 85204430170, 85296375675, 85387601703, 85478108252, 85567895321,
  85656962908, 85745311010, 85832939625, 85919848751, 86006038385, 86091508524, 86176259166, 86260290308, 86343601947, 86426194080,
  86508066704, 86589219815, 86669653411, 86749367488, 86828362043, 86906637073, 86984192574, 87061028543, 87137144977, 87212541872,
  87287219226, 87361177035, 87434415296, 87506934006, 87578733162, 87649812761, 87720172801, 87789813278, 87858734190, 87926935535,
  87994417310, 88061179514, 88127222144, 88192545199, 88257148677, 88321032576, 88384196895, 88446641634, 88508366791, 88569372366,
  88629658359, 88689224769, 88748071597, 88806198843, 88863606508, 88920294592, 88976263097, 89031512024, 89086041375, 89139851152,
  89192941358, 89245311994, 89296963064, 89347894571, 89398106518, 89447598908, 89496371746, 89544425036, 89591758783, 89638372991,
  89684267665, 89729442811, 89773898434, 89817634540, 89860651134, 89902948224, 89944525815, 89985383915, 90025522530, 90064941667,
  90103641334, 90141621538, 90178882287, 90215423588, 90251245450, 90286347880, 90320730886, 90354394476, 90387338659, 90419563442,
  90451068833, 90481854841, 90511921473, 90541268738, 90569896643, 90597805195, 90624994402, 90651464272, 90677214811, 90702246025,
  90726557921, 90750150505, 90773023782, 90795177757, 90816612434, 90837327817, 90857323909, 90876600713, 90895158230, 90912996462,
  90930115408, 90946515067, 90962195437, 90977156515, 90991398296, 91004920775, 91017723944, 91029807795, 91041172318, 91051817500,
  91061743328, 91070949787, 91079436860, 91087204530, 91094252778, 91100581585, 91106190931, 91111080794, 91115251153, 91118701987,
  91121433273, 91123444988, 91124737111, 91125309618, 91125162488, 91124295698, 91122709226, 91120403051, 91117377152, 91113631508,
  91109166099, 91103980906, 91098075910, 91091451093, 91084106438, 91076041930, 91067257553, 91057753293, 91047529138, 91036585075,
  91024921094, 91012537185, 90999433340, 90985609552, 90971065815, 90955802125, 90939818479, 90923114875, 90905691313, 90887547794,
  90868684320, 90849100895, 90828797526, 90807774219, 90786030983, 90763567828, 90740384765, 90716481808, 90691858972, 90666516272,
  90640453727, 90613671355, 90586169177, 90557947215, 90529005492, 90499344033, 90468962863, 90437862010, 90406041501, 90373501367,
  90340241637, 90306262344, 90271563520, 90236145198, 90200007413, 90163150201, 90125573597, 90087277638, 90048262362, 90008527807,
  89968074011, 89926901014, 89885008855, 89842397573, 89799067208, 89755017801, 89710249391, 89664762018, 89618555721, 89571630540,
  89523986514, 89475623681, 89426542079, 89376741745, 89326222716, 89274985026, 89223028710, 89170353801, 89116960330, 89062848327,
  89008017820, 88952468836, 88896201400, 88839215534, 88781511258, 88723088590, 88663947544, 88604088134, 88543510368, 88482214252,
  88420199789, 88357466977, 88294015812, 88229846285, 88164958383, 88099352087, 88033027376, 87965984221, 87898222589, 87829742442,
  87760543734, 87690626415, 87619990427, 87548635705, 87476562177, 87403769763, 87330258374, 87256027914, 87181078276, 87105409344,
  87029020992, 86951913083, 86874085468, 86795537985, 86716270460, 86636282705, 86555574515, 86474145670, 86391995931, 86309125079,
  86225532911, 86141219243, 86056183906, 85970426748, 85883947632, 85796746442, 85708823073, 85620177434, 85530809449, 85440719056,
  85349906206, 85258370864, 85166113008, 85073132628, 84979429726, 84885004315, 84789856421, 84693986079, 84597393337, 84500078251,
  84402040887, 84303281321, 84203799639, 84103595934, 84002670308, 83901022871, 83798653740, 83695563040, 83591750903, 83487217468,
  83381962878, 83275987285, 83169290844, 83061873717, 82953736068, 82844878068, 82735299892, 82625001717, 82513983725, 82402246105,
  82289789060, 82176612792, 82062717507, 81948103410, 81832770707, 81716719604, 81599950308, 81482463023, 81364257959, 81245335324,
  81125695324, 81005338162, 80884264039, 80762473153, 80639965699, 80516741868, 80392801847, 80268145819, 80142773962, 80016686450,
  79889883451, 79762365127, 79634131634, 79505183123, 79375519738, 79245141620, 79114048899, 78982241698, 78849720130, 78716484299,
  78582534301, 78447870221, 78312492132, 78176400098, 78039594170, 77902074389, 77763840781, 77624893362, 77485232131, 77344857077,
  77203768175, 77061965381, 76919448638, 76776217872, 76632272990, 76487613885, 76342240428, 76196152475, 76049349859, 75901832394,
  75753599873, 75604652067, 75454988725, 75304609571, 75153514305, 75001702601, 74849174107, 74695928444, 74541965203, 74387283946,
  74231884206, 74075765482, 73918927241, 73761368913, 73603089891, 73444089532, 73284367150, 73123922019, 72962753368, 72800860379,
  72638242187, 72474897875, 72310826472, 72146026950, 71980498220, 71814239127, 71647248450, 71479524892, 71311067079, 71141873552,
  70971942759, 70801273049, 70629862662, 70457709715, 70284812192, 70111167923, 69936774564, 69761629561, 69585735036, 69409093157,
  69231705972, 69053575368, 68874703277, 68695091595, 68514742901, 68333658413, 68151839958, 67969289325, 67786008266, 67601998496,
  67417261693, 67231799496, 67045613508, 66858705249, 66671076246, 66482727990, 66293661934, 66103879492, 65913382041, 65722170871,
  65530247284, 65337612542, 65144267870, 64950214453, 64755453387, 64559985782, 64363812706, 64166935189, 63969354221, 63771070753,
  63572085695, 63372399918, 63172014198, 62970929325, 62769146048, 62566665074, 62363487069, 62159612657, 61955043095, 61749780156,
  61543824204, 61337175675, 61129834846, 60921801948, 60713077288, 60503661006, 60293553197, 60082754641, 59871265334, 59659085224,
  59446214211, 59232652147, 59018398834, 58803454024, 58587817551, 58371489064, 58154468159, 57936754380, 57718347356, 57499246520,
  57279451250, 57058961012, 56837775068, 56615893064, 56393314288, 56170037817, 55946062665, 55721387784, 55496012058, 55269934468,
  55043153763, 54815668624, 54587477660, 54358579408, 54128972502, 53898655325, 53667626183, 53435883299, 53203425079, 52970249715,
  52736354911, 52501738701, 52266398930, 52030333174, 51793539226, 51556014435, 51317756441, 51078762331, 50839029376, 50598554649,
  50357335083, 50115367514, 49872648614, 49629174886, 49384942714, 49139948327, 48894187797, 48647657041, 48400351761, 48152267659,
  47903400046, 47653744024, 47403294475, 47152046044, 46899993124, 46647129846, 46393450050, 46138947274, 45883614727, 45627445351,
  45370431589, 45112565468, 44853838560, 44594241936, 44333766115, 44072401009, 43810135850, 43546959139, 43282858460, 43017820405,
  42751830424, 42484872621, 42216929509, 41947981647, 41678007190, 41406981229, 41134874066, 40862291255, 40589240718, 40315709076,
  40041677344, 39767153465, 39492134557, 39216711316, 38940709441, 38664209219, 38387207637, 38109701643, 37831688141, 37553163994,
  37274126019, 36994570991, 36714489734, 36433884836, 36152752928, 35871090594, 35588894366, 35306160724, 35022879907, 34739054487,
  34454680782, 34169755068, 33884273535, 33598225862, 33311614608, 33024435809, 32736685409, 32448359300, 32159453307, 31869963187,
  31579884623, 31289206301, 30997930695, 30706053266, 30413569395, 30120474382, 29826763446, 29532519493, 29237810901, 28942456332,
  28646465398, 28349817820, 28052508097, 27754546017, 27455910492, 27156595729, 26856690844, 26556094645, 26254800951, 25952803486,
  25650095812, 25346671374, 25042523494, 24737662470, 24432064140, 24125721382, 23818626880, 23510791188, 23202188627, 22892811407,
  22582670236, 22271738176, 21960064419, 21647602107, 21334322985, 21020218047, 20705278015, 20389493393, 20072875291, 19755392798,
  19437035632, 19117793253, 18797654780, 18476631525, 18154689473, 17831816769, 17508001224, 17183264580, 16857577687, 16530875162,
  16203197553, 15874518388, 15544800552, 15214069904, 14882266284, 14549425116, 14215472005, 13880428151, 13544264763, 13206961019,
  12868501008, 12528860457, 12188013889, 11845942406, 11502622374, 11158029294, 10812139441, 10464920504, 10116368447, 9766427939,
  9415067151, 9062252524, 8707948325, 8352116360, 7994716848, 7635706234, 7275039093, 6912666086, 6548545767, 6182606272,
  5814785802, 5445017330, 5073227333, 4699335122, 4323252271, 3944880220, 3564113407, 3180820739, 2794861250, 2406072837,
  2014265916, 1619217965, 1220657324, 818252214, 411582170, 0]

private def eVec130 : List Nat :=
[0, 3832792, 7662281, 11488434, 15311215, 19130588, 22946518, 26758972, 30567913, 34373306,
  38175118, 41973313, 45767857, 49558715, 53345852, 57129235, 60908828, 64684597, 68456508, 72224528,
  75988621, 79748753, 83504892, 87257002, 91005050, 94749002, 98488825, 102224485, 105955947, 109683180,
  113406148, 117124820, 120839161, 124549138, 128254719, 131955870, 135652558, 139344751, 143032414, 146715517,
  150394025, 154067906, 157737128, 161401658, 165061464, 168716514, 172366774, 176012214, 179652800, 183288501,
  186919285, 190545120, 194165974, 197781816, 201392613, 204998334, 208598948, 212194423, 215784728, 219369831,
  222949702, 226524309, 230093622, 233657609, 237216239, 240769481, 244317306, 247859682, 251396578, 254927965,
  258453812, 261974087, 265488763, 268997807, 272501190, 275998883, 279490854, 282977075, 286457515, 289932146,
  293400936, 296863858, 300320880, 303771975, 307217113, 310656264, 314089400, 317516492, 320937510, 324352426,
  327761212, 331163837, 334560275, 337950496, 341334472, 344712175, 348083577, 351448649, 354807363, 358159691,
  361505607, 364845080, 368178085, 371504593, 374824578, 378138010, 381444864, 384745112, 388038726, 391325680,
  394605946, 397879499, 401146310, 404406353, 407659602, 410906030, 414145611, 417378317, 420604124, 423823005,
  427034933, 430239883, 433437828, 436628744, 439812604, 442989382, 446159054, 449321593, 452476975, 455625173,
  458766164, 461899921, 465026420, 468145636, 471257544, 474362119, 477459338, 480549175, 483631605, 486706605,
  489774151, 492834218, 495886782, 498931819, 501969306, 504999218, 508021532, 511036225, 514043272, 517042652,
  520034339, 523018312, 525994547, 528963021, 531923711, 534876594, 537821648, 540758850, 543688178, 546609609,
  549523121, 552428692, 555326299, 558215921, 561097535, 563971120, 566836655, 569694117, 572543485, 575384737,
  578217853, 581042810, 583859589, 586668167, 589468525, 592260640, 595044493, 597820063, 600587329, 603346271,
  606096868, 608839101, 611572948, 614298391, 617015409, 619723982, 622424091, 625115716, 627798837, 630473436,
  633139492, 635796987, 638445901, 641086216, 643717912, 646340971, 648955374, 651561102, 654158137, 656746460,
  659326054, 661896900, 664458979, 667012274, 669556768, 672092441, 674619277, 677137258, 679646367, 682146585,
  684637896, 687120283, 689593729, 692058216, 694513727, 696960247, 699397758, 701826244, 704245688, 706656074,
  709057386, 711449608, 713832723, 716206716, 718571571, 720927272, 723273803, 725611149, 727939295, 730258226,
  732567925, 734868379, 737159571, 739441488, 741714114, 743977435, 746231436, 748476103, 750711421, 752937376,
  755153954, 757361141, 759558923, 761747286, 763926217, 766095701, 768255726, 770406277, 772547343, 774678908,
  776800961, 778913488, 781016477, 783109914, 785193788, 787268084, 789332792, 791387898, 793433391, 795469258,
  797495487, 799512066, 801518984, 803516229, 805503788, 807481652, 809449807, 811408244, 813356950, 815295915,
  817225128, 819144577, 821054252, 822954143, 824844239, 826724529, 828595003, 830455652, 832306463, 834147429,
  835978538, 837799782, 839611149, 841412632, 843204219, 844985902, 846757672, 848519520, 850271436, 852013411,
  853745436, 855467504, 857179604, 858881730, 860573871, 862256020, 863928169, 865590310, 867242434, 868884534,
  870516602, 872138631, 873750611, 875352538, 876944402, 878526196, 880097914, 881659549, 883211093, 884752540,
  886283882, 887805114, 889316229, 890817221, 892308082, 893788808, 895259391, 896719826, 898170108, 899610229,
  901040186, 902459971, 903869580, 905269008, 906658248, 908037297, 909406148, 910764797, 912113240, 913451471,
  914779486, 916097280, 917404850, 918702190, 919989297, 921266166, 922532794, 923789177, 925035310, 926271191,
  927496815, 928712180, 929917282, 931112117, 932296684, 933470977, 934634996, 935788736, 936932195, 938065372,
  939188262, 940300863, 941403174, 942495193, 943576916, 944648343, 945709471, 946760298, 947800823, 948831044,
  949850961, 950860570, 951859872, 952848865, 953827548, 954795919, 955753979, 956701727, 957639161, 958566281,
  959483087, 960389579, 961285756, 962171618, 963047165, 963912398, 964767315, 965611919, 966446208, 967270184,
  968083847, 968887197, 969680236, 970462965, 971235384, 971997494, 972749297, 973490794, 974221987, 974942876,
  975653464, 976353752, 977043741, 977723435, 978392835, 979051942, 979700760, 980339290, 980967535, 981585498,
  982193180, 982790585, 983377716, 983954574, 984521165, 985077490, 985623552, 986159356, 986684904, 987200200,
  987705247, 988200050, 988684611, 989158936, 989623028, 990076891, 990520529, 990953946, 991377148, 991790138,
  992192921, 992585502, 992967885, 993340076, 993702079, 994053900, 994395544, 994727016, 995048321, 995359465,
  995660453, 995951292, 996231986, 996502543, 996762967, 997013265, 997253442, 997483507, 997703463, 997913319,
  998113080, 998302754, 998482346, 998651865, 998811316, 998960706, 999100044, 999229336, 999348588, 999457810,
  999557008, 999646190, 999725363, 999794535, 999853715, 999902909, 999942127, 999971376, 999990664, 1000000000,
  999999392, 999988849, 999968379, 999937991, 999897694, 999847496, 999787407, 999717435, 999637590, 999547881,
  999448317, 999338907, 999219661, 999090589, 998951701, 998803005, 998644511, 998476231, 998298173, 998110348,
  997912766, 997705436, 997488370, 997261579, 997025071, 996778858, 996522951, 996257360, 995982096, 995697170,
  995402593, 995098377, 994784531, 994461068, 994127998, 993785334, 993433086, 993071266, 992699887, 992318958,
  991928494, 991528504, 991119002, 990699999, 990271508, 989833540, 989386109, 988929226, 988462904, 987987157,
  987501995, 987007433, 986503482, 985990157, 985467470, 984935434, 984394062, 983843369, 983283366, 982714068,
  982135488, 981547640, 980950538, 980344195, 979728625, 979103843, 978469863, 977826697, 977174362, 976512871,
  975842239, 975162480, 974473609, 973775640, 973068588, 972352468, 971627296, 970893086, 970149852, 969397611,
  968636378, 967866167, 967086995, 966298876, 965501828, 964695864, 963881000, 963057254, 962224640, 961383174,
  960532873, 959673753, 958805829, 957929119, 957043637, 956149402, 955246429, 954334735, 953414336, 952485250,
  951547492, 950601080, 949646031, 948682362, 947710089, 946729230, 945739803, 944741823, 943735309, 942720278,
  941696747, 940664734, 939624257, 938575332, 937517978, 936452213, 935378054, 934295519, 933204626, 932105393,
  930997838, 929881979, 928757835, 927625423, 926484761, 925335869, 924178764, 923013465, 921839990, 920658358,
  919468587, 918270696, 917064704, 915850629, 914628490, 913398306, 912160096, 910913878, 909659672, 908397496,
  907127370, 905849313, 904563343, 903269480, 901967743, 900658151, 899340724, 898015481, 896682440, 895341623,
  893993047, 892636732, 891272699, 889900965, 888521552, 887134478, 885739763, 884337427, 882927489, 881509969,
  880084888, 878652264, 877212119, 875764473, 874309347, 872846760, 871376734, 869899290, 868414448, 866922230,
  865422657, 863915751, 862401532, 860880022, 859351244, 857815218, 856271966, 854721511, 853163875, 851599079,
  850027146, 848448098, 846861958, 845268747, 843668489, 842061206, 840446921, 838825656, 837197434, 835562278,
  833920211, 832271256, 830615435, 828952773, 827283292, 825607015, 823923966, 822234167, 820537642, 818834415,
  817124509, 815407947, 813684753, 811954949, 810218561, 808475611, 806726122, 804970120, 803207626, 801438665,
  799663260, 797881436, 796093215, 794298622, 792497680, 790690413, 788876845, 787057000, 785230901, 783398571,
  781560036, 779715319, 777864443, 776007432, 774144310, 772275101, 770399829, 768518517, 766631190, 764737870,
  762838581, 760933349, 759022195, 757105144, 755182220, 753253446, 751318846, 749378443, 747432261, 745480325,
  743522656, 741559280, 739590219, 737615497, 735635137, 733649163, 731657599, 729660468, 727657792, 725649596,
  723635903, 721616737, 719592119, 717562074, 715526625, 713485795, 711439607, 709388084, 707331249, 705269125,
  703201735, 701129103, 699051250, 696968200, 694879976, 692786600, 690688095, 688584483, 686475788, 684362032,
  682243237, 680119426, 677990621, 675856845, 673718120, 671574469, 669425912, 667272474, 665114175, 662951038,
  660783086, 658610339, 656432820, 654250550, 652063553, 649871848, 647675459, 645474406, 643268726, 641058453,
  638843625, 636624274, 634400437, 632172148, 629939441, 627702350, 625460909, 623215150, 620965109, 618710816,
  616452306, 614189610, 611922761, 609651790, 607376730, 605097612, 602814467, 600527325, 598236219, 595941177,
  593642232, 591339411, 589032746, 586722266, 584408001, 582089978, 579768228, 577442779, 575113660, 572780898,
  570444521, 568104558, 565761037, 563413983, 561063426, 558709390, 556351904, 553990994, 551626687, 549259007,
  546887982, 544513637, 542135997, 539755088, 537370935, 534983564, 532592998, 530199262, 527802381, 525402379,
  522999280, 520593107, 518183885, 515771637, 513356385, 510938154, 508516967, 506092845, 503665811, 501235888,
  498803099, 496367464, 493929007, 491487748, 489043709, 486596912, 484147378, 481695128, 479240183, 476782563,
  474322289, 471859382, 469393862, 466925748, 464455062, 461981822, 459506048, 457027760, 454546977, 452063719,
  449578003, 447089850, 444599278, 442106306, 439610951, 437113234, 434613170, 432110779, 429606079, 427099087,
  424589821, 422078298, 419564536, 417048552, 414530363, 412009986, 409487438, 406962736, 404435895, 401906934,
  399375867, 396842711, 394307483, 391770197, 389230870, 386689519, 384146157, 381600801, 379053466, 376504167,
  373952919, 371399738, 368844638, 366287634, 363728741, 361167973, 358605344, 356040869, 353474563, 350906438,
  348336510, 345764791, 343191297, 340616040, 338039034, 335460292, 332879829, 330299366, 327718903, 325138440,
  322557977, 319977514, 317397051, 314816588, 312236125, 309655662, 307075199, 304494736, 301914273, 299333810,
  296753347, 294172884, 291592421, 289011958, 286431495, 283851032, 281270569, 278690106, 276109643, 273529180,
  270948717, 268368254, 265787791, 263207328, 260626864, 258046400, 255465936, 252885472, 250305008, 247724544,
  245144080, 242563616, 239983152, 237402688, 234822224, 232241760, 229661296, 227080832, 224500368, 221919904,
  219339440, 216758976, 214178512, 211598048, 209017584, 206437120, 203856656, 201276192, 198695728, 196115264,
  193534800, 190954336, 188373872, 185793408, 183212944, 180632480, 178052016, 175471552, 172891088, 170310624,
  167730160, 165149696, 162569232, 159988768, 157408304, 154827840, 152247376, 149666912, 147086448, 144505984,
  141925520, 139345056, 136764592, 134184128, 131603664, 129023200, 126442736, 123862272, 121281808, 118701344,
  116120880, 113540416, 110959952, 108379488, 105799024, 103218560, 100638096, 98057632, 95477168, 92896704,
  90316240, 87735776, 85155312, 82574848, 79994384, 77413920, 74833456, 72252992, 69672528, 67092064,
  64511600, 61931136, 59350672, 56770208, 54189744, 51609280, 49028816, 46448352, 43867888, 41287424,
  38706960, 36126496, 33546032, 30965568, 28385104, 25804640, 23224176, 20643712, 18063248, 15482784,
  12902320, 10321856, 7741392, 5160928, 2580464, 0]

private def u130 : List Nat :=
[0, 361759270, 722799034, 1083119293, 1442720047, 1801601296, 2159763039, 2517205277, 2873928010, 3229931238,
  3585214961, 3939779179, 4293623892, 4646749100, 4999154803, 5350841001, 5701807694, 6052054882, 6401582566, 6750390744,
  7098479417, 7445848585, 7792498248, 8138428406, 8483639059, 8828130207, 9171901850, 9514953988, 9857286621, 10198899749,
  10539793372, 10879967490, 11219422104, 11558157213, 11896172817, 12233468916, 12570045511, 12905902600, 13241040184, 13575458263,
  13909156837, 14242135906, 14574395470, 14905935530, 15236756085, 15566857135, 15896238680, 16224900720, 16552843255, 16880066285,
  17206569810, 17532353830, 17857418345, 18181763355, 18505388861, 18828294861, 19150481356, 19471948346, 19792695831, 20112723811,
  20432032286, 20750621256, 21068490721, 21385640681, 21702071136, 22017782086, 22332773531, 22647045471, 22960597905, 23273430834,
  23585544258, 23896938177, 24207612591, 24517567500, 24826802903, 25135318801, 25443115193, 25750192080, 26056549462, 26362187338,
  26667105709, 26971304575, 27274783935, 27577543790, 27879584139, 28180904983, 28481506322, 28781388155, 29080550483, 29378993305,
  29676716622, 29973720433, 30270004740, 30565569540, 30860414835, 31154540624, 31447946908, 31740633686, 32032600959, 32323848726,
  32614376988, 32904185744, 33193274995, 33481644740, 33769294980, 34056225714, 34342436943, 34627928667, 34912700885, 35196753598,
  35480086806, 35762700508, 36044594706, 36325769398, 36606224585, 36885960267, 37164976443, 37443273114, 37720850280, 37997707941,
  38273846097, 38549264748, 38823963895, 39097943537, 39371203674, 39643744306, 39915565434, 40186667057, 40457049175, 40726711789,
  40995654898, 41263878503, 41531382603, 41798167200, 42064232291, 42329577878, 42594203961, 42858110539, 43121297613, 43383765183,
  43645513249, 43906541811, 44166850869, 44426440422, 44685310471, 44943461016, 45200892057, 45457603594, 45713595627, 45968868156,
  46223421181, 46477254702, 46730368719, 46982763232, 47234438240, 47485393745, 47735629745, 47985146241, 48233943233, 48482020720,
  48729378703, 48976017182, 49221936156, 49467135626, 49711615591, 49955376052, 50198417008, 50440738459, 50682340406, 50923222848,
  51163385785, 51402829217, 51641553144, 51879557565, 52116842481, 52353407892, 52589253797, 52824380197, 53058787092, 53292474480,
  53525442362, 53757690738, 53989219608, 54220028972, 54450118830, 54679489182, 54908140027, 55136071366, 55363283198, 55589775523,
  55815548341, 56040601653, 56264935458, 56488549755, 56711444545, 56933619828, 57155075604, 57375811873, 57595828634, 57815125888,
  58033703634, 58251561873, 58468700604, 58685119829, 58900819545, 59115799754, 59330060455, 59543601649, 59756423335, 59968525514,
  60179908186, 60390571350, 60600515007, 60809739157, 61018243800, 61226028936, 61433094565, 61639440687, 61845067302, 62049974411,
  62254162014, 62457630110, 62660378700, 62862407785, 63063717364, 63264307437, 63464178005, 63663329068, 63861760627, 64059472681,
  64256465231, 64452738278, 64648291820, 64843125858, 65037240393, 65230635425, 65423310954, 65615266981, 65806503506, 65997020529,
  66186818050, 66375896070, 66564254589, 66751893607, 66938813124, 67125013141, 67310493657, 67495254673, 67679296189, 67862618206,
  68045220723, 68227103740, 68408267258, 68588711277, 68768435797, 68947440818, 69125726339, 69303292361, 69480138884, 69656265908,
  69831673433, 70006361459, 70180329986, 70353579013, 70526108540, 70697918568, 70869009096, 71039380123, 71209031650, 71377963676,
  71546176201, 71713669225, 71880442747, 72046496767, 72211831285, 72376446300, 72540341812, 72703517820, 72865974324, 73027711324,
  73188728819, 73349026808, 73508605291, 73667464267, 73825603736, 73983023698, 74139724152, 74295705097, 74450966533, 74605508459,
  74759330874, 74912433778, 75064817171, 75216481052, 75367425420, 75517650275, 75667155617, 75815941444, 75964007758, 76111354556,
  76257981838, 76403889604, 76549077854, 76693546587, 76837295803, 76980325501, 77122635682, 77264226345, 77405097489, 77545249115,
  77684681222, 77823393811, 77961386881, 78098660432, 78235214464, 78371048978, 78506163973, 78640559449, 78774235407, 78907191847,
  79039428769, 79170946174, 79301744062, 79431822434, 79561181290, 79689820630, 79817740456, 79944940768, 80071421566, 80197182852,
  80322224626, 80446546890, 80570149644, 80693032890, 80815196628, 80936640860, 81057365586, 81177370808, 81296656528, 81415222746,
  81533069464, 81650196684, 81766604406, 81882292633, 81997261365, 82111510606, 82225040354, 82337850613, 82449941384, 82561312668,
  82671964467, 82781896783, 82891109617, 82999602970, 83107376844, 83214431240, 83320766160, 83426381605, 83531277576, 83635454075,
  83738911102, 83841648658, 83943666744, 84044965361, 84145544509, 84245404189, 84344544400, 84442965143, 84540666418, 84637648224,
  84733910561, 84829453429, 84924276826, 85018380752, 85111765205, 85204430185, 85296375690, 85387601718, 85478108267, 85567895336,
  85656962923, 85745311025, 85832939640, 85919848766, 86006038400, 86091508539, 86176259181, 86260290323, 86343601962, 86426194095,
  86508066719, 86589219830, 86669653426, 86749367503, 86828362058, 86906637088, 86984192589, 87061028558, 87137144992, 87212541887,
  87287219241, 87361177050, 87434415311, 87506934021, 87578733177, 87649812776, 87720172816, 87789813293, 87858734205, 87926935550,
  87994417325, 88061179529, 88127222159, 88192545214, 88257148692, 88321032591, 88384196910, 88446641649, 88508366806, 88569372381,
  88629658374, 88689224784, 88748071612, 88806198858, 88863606523, 88920294607, 88976263112, 89031512039, 89086041390, 89139851167,
  89192941373, 89245312009, 89296963079, 89347894586, 89398106533, 89447598923, 89496371761, 89544425051, 89591758798, 89638373006,
  89684267680, 89729442826, 89773898449, 89817634555, 89860651149, 89902948239, 89944525830, 89985383930, 90025522545, 90064941682,
  90103641349, 90141621553, 90178882302, 90215423603, 90251245465, 90286347895, 90320730901, 90354394491, 90387338674, 90419563457,
  90451068848, 90481854856, 90511921488, 90541268753, 90569896658, 90597805210, 90624994417, 90651464287, 90677214826, 90702246040,
  90726557936, 90750150520, 90773023797, 90795177772, 90816612449, 90837327832, 90857323924, 90876600728, 90895158245, 90912996477,
  90930115423, 90946515082, 90962195452, 90977156530, 90991398311, 91004920790, 91017723959, 91029807810, 91041172333, 91051817515,
  91061743343, 91070949802, 91079436875, 91087204545, 91094252793, 91100581600, 91106190946, 91111080809, 91115251168, 91118702002,
  91121433288, 91123445003, 91124737126, 91125309633, 91125162503, 91124295713, 91122709241, 91120403066, 91117377167, 91113631523,
  91109166114, 91103980921, 91098075925, 91091451108, 91084106453, 91076041945, 91067257568, 91057753308, 91047529153, 91036585090,
  91024921109, 91012537200, 90999433355, 90985609567, 90971065830, 90955802140, 90939818494, 90923114890, 90905691328, 90887547809,
  90868684335, 90849100910, 90828797541, 90807774234, 90786030998, 90763567843, 90740384780, 90716481823, 90691858987, 90666516287,
  90640453742, 90613671370, 90586169192, 90557947230, 90529005507, 90499344048, 90468962878, 90437862025, 90406041516, 90373501382,
  90340241652, 90306262359, 90271563535, 90236145213, 90200007428, 90163150216, 90125573612, 90087277653, 90048262377, 90008527822,
  89968074026, 89926901029, 89885008870, 89842397588, 89799067223, 89755017816, 89710249406, 89664762033, 89618555736, 89571630555,
  89523986529, 89475623696, 89426542094, 89376741760, 89326222731, 89274985041, 89223028725, 89170353816, 89116960344, 89062848341,
  89008017834, 88952468850, 88896201414, 88839215548, 88781511272, 88723088604, 88663947558, 88604088148, 88543510382, 88482214266,
  88420199803, 88357466991, 88294015826, 88229846299, 88164958397, 88099352101, 88033027390, 87965984235, 87898222603, 87829742456,
  87760543748, 87690626429, 87619990441, 87548635719, 87476562191, 87403769777, 87330258388, 87256027928, 87181078290, 87105409358,
  87029021006, 86951913097, 86874085482, 86795537999, 86716270474, 86636282719, 86555574529, 86474145684, 86391995945, 86309125093,
  86225532925, 86141219257, 86056183920, 85970426762, 85883947646, 85796746456, 85708823087, 85620177448, 85530809463, 85440719070,
  85349906219, 85258370877, 85166113021, 85073132641, 84979429739, 84885004328, 84789856434, 84693986092, 84597393350, 84500078264,
  84402040900, 84303281334, 84203799652, 84103595947, 84002670321, 83901022884, 83798653753, 83695563053, 83591750916, 83487217481,
  83381962891, 83275987298, 83169290857, 83061873730, 82953736081, 82844878081, 82735299905, 82625001730, 82513983738, 82402246118,
  82289789073, 82176612805, 82062717520, 81948103423, 81832770720, 81716719617, 81599950321, 81482463036, 81364257972, 81245335337,
  81125695336, 81005338174, 80884264051, 80762473165, 80639965711, 80516741880, 80392801859, 80268145831, 80142773974, 80016686462,
  79889883463, 79762365139, 79634131646, 79505183135, 79375519750, 79245141632, 79114048911, 78982241710, 78849720142, 78716484311,
  78582534313, 78447870233, 78312492144, 78176400110, 78039594182, 77902074401, 77763840793, 77624893374, 77485232143, 77344857089,
  77203768187, 77061965393, 76919448650, 76776217884, 76632273002, 76487613897, 76342240439, 76196152486, 76049349870, 75901832405,
  75753599884, 75604652078, 75454988736, 75304609582, 75153514316, 75001702612, 74849174118, 74695928455, 74541965214, 74387283957,
  74231884217, 74075765493, 73918927252, 73761368924, 73603089902, 73444089543, 73284367161, 73123922030, 72962753379, 72800860390,
  72638242198, 72474897886, 72310826483, 72146026961, 71980498231, 71814239138, 71647248461, 71479524903, 71311067089, 71141873562,
  70971942769, 70801273059, 70629862672, 70457709725, 70284812202, 70111167933, 69936774574, 69761629571, 69585735046, 69409093167,
  69231705982, 69053575378, 68874703287, 68695091605, 68514742911, 68333658423, 68151839968, 67969289335, 67786008276, 67601998506,
  67417261703, 67231799506, 67045613518, 66858705259, 66671076256, 66482728000, 66293661944, 66103879502, 65913382050, 65722170880,
  65530247293, 65337612551, 65144267879, 64950214462, 64755453396, 64559985791, 64363812715, 64166935198, 63969354230, 63771070762,
  63572085704, 63372399927, 63172014207, 62970929334, 62769146057, 62566665083, 62363487078, 62159612666, 61955043104, 61749780165,
  61543824213, 61337175684, 61129834855, 60921801957, 60713077297, 60503661015, 60293553205, 60082754649, 59871265342, 59659085232,
  59446214219, 59232652155, 59018398842, 58803454032, 58587817559, 58371489072, 58154468167, 57936754388, 57718347364, 57499246528,
  57279451258, 57058961020, 56837775076, 56615893072, 56393314296, 56170037825, 55946062673, 55721387792, 55496012066, 55269934476,
  55043153771, 54815668632, 54587477668, 54358579416, 54128972509, 53898655332, 53667626190, 53435883306, 53203425086, 52970249722,
  52736354918, 52501738708, 52266398937, 52030333181, 51793539233, 51556014442, 51317756448, 51078762338, 50839029383, 50598554656,
  50357335090, 50115367521, 49872648621, 49629174893, 49384942721, 49139948334, 48894187804, 48647657048, 48400351768, 48152267666,
  47903400052, 47653744030, 47403294481, 47152046050, 46899993130, 46647129852, 46393450056, 46138947280, 45883614733, 45627445357,
  45370431595, 45112565474, 44853838566, 44594241942, 44333766121, 44072401015, 43810135856, 43546959145, 43282858466, 43017820411,
  42751830430, 42484872627, 42216929515, 41947981653, 41678007196, 41406981235, 41134874071, 40862291260, 40589240723, 40315709081,
  40041677349, 39767153470, 39492134562, 39216711321, 38940709446, 38664209224, 38387207642, 38109701648, 37831688146, 37553163999,
  37274126024, 36994570996, 36714489739, 36433884841, 36152752933, 35871090599, 35588894371, 35306160729, 35022879912, 34739054492,
  34454680787, 34169755073, 33884273539, 33598225866, 33311614612, 33024435813, 32736685413, 32448359304, 32159453311, 31869963191,
  31579884627, 31289206305, 30997930699, 30706053270, 30413569399, 30120474386, 29826763450, 29532519497, 29237810905, 28942456336,
  28646465402, 28349817824, 28052508101, 27754546021, 27455910496, 27156595733, 26856690848, 26556094649, 26254800954, 25952803489,
  25650095815, 25346671377, 25042523497, 24737662473, 24432064143, 24125721385, 23818626883, 23510791191, 23202188630, 22892811410,
  22582670239, 22271738179, 21960064422, 21647602110, 21334322988, 21020218050, 20705278018, 20389493396, 20072875294, 19755392801,
  19437035635, 19117793256, 18797654783, 18476631528, 18154689475, 17831816771, 17508001226, 17183264582, 16857577689, 16530875164,
  16203197555, 15874518390, 15544800554, 15214069906, 14882266286, 14549425118, 14215472007, 13880428153, 13544264765, 13206961021,
  12868501010, 12528860459, 12188013891, 11845942408, 11502622376, 11158029296, 10812139443, 10464920506, 10116368449, 9766427941,
  9415067152, 9062252525, 8707948326, 8352116361, 7994716849, 7635706235, 7275039094, 6912666087, 6548545768, 6182606273,
  5814785803, 5445017331, 5073227334, 4699335123, 4323252272, 3944880221, 3564113408, 3180820740, 2794861251, 2406072838,
  2014265917, 1619217966, 1220657325, 818252215, 411582171, 0]

private def c169_out : List Nat :=
[0, 351647434, 702635196, 1052962933, 1402630292, 1751636924, 2099982480, 2447666615, 2794688986, 3141049250,
  3486747068, 3831782103, 4176154018, 4519862481, 4862907159, 5205287723, 5547003845, 5888055199, 6228441461, 6568162309,
  6907217423, 7245606485, 7583329179, 7920385190, 8256774206, 8592495916, 8927550011, 9261936184, 9595654130, 9928703545,
  10261084128, 10592795579, 10923837600, 11254209894, 11583912167, 11912944126, 12241305480, 12568995940, 12896015218, 13222363028,
  13548039086, 13873043109, 14197374816, 14521033928, 14844020168, 15166333259, 15487972928, 15808938901, 16129230908, 16448848679,
  16767791946, 17086060443, 17403653905, 17720572069, 18036814673, 18352381457, 18667272163, 18981486534, 19295024315, 19607885251,
  19920069090, 20231575581, 20542404475, 20852555524, 21162028481, 21470823101, 21778939141, 22086376358, 22393134512, 22699213364,
  23004612675, 23309332209, 23613371731, 23916731008, 24219409807, 24521407897, 24822725049, 25123361034, 25423315626, 25722588599,
  26021179729, 26319088794, 26616315571, 26912859841, 27208721385, 27503899985, 27798395424, 28092207488, 28385335963, 28677780637,
  28969541298, 29260617736, 29551009743, 29840717111, 30129739634, 30418077106, 30705729324, 30992696086, 31278977189, 31564572434,
  31849481621, 32133704553, 32417241033, 32700090865, 32982253855, 33263729810, 33544518537, 33824619846, 34104033547, 34382759451,
  34660797370, 34938147118, 35214808509, 35490781360, 35766065487, 36040660707, 36314566840, 36587783706, 36860311126, 37132148921,
  37403296915, 37673754933, 37943522799, 38212600340, 38480987383, 38748683757, 39015689290, 39282003813, 39547627158, 39812559156,
  40076799642, 40340348449, 40603205413, 40865370369, 41126843156, 41387623611, 41647711573, 41907106883, 42165809382, 42423818911,
  42681135314, 42937758434, 43193688116, 43448924206, 43703466550, 43957314996, 44210469392, 44462929588, 44714695433, 44965766779,
  45216143478, 45465825382, 45714812346, 45963104223, 46210700870, 46457602142, 46703807897, 46949317993, 47194132288, 47438250643,
  47681672917, 47924398973, 48166428672, 48407761877, 48648398452, 48888338262, 49127581172, 49366127049, 49603975759, 49841127170,
  50077581151, 50313337571, 50548396301, 50782757211, 51016420173, 51249385060, 51481651745, 51713220102, 51944090006, 52174261332,
  52403733956, 52632507756, 52860582609, 53087958394, 53314634990, 53540612277, 53765890135, 53990468446, 54214347092, 54437525956,
  54660004921, 54881783871, 55102862692, 55323241268, 55542919487, 55761897235, 55980174399, 56197750868, 56414626531, 56630801277,
  56846274997, 57061047581, 57275118921, 57488488909, 57701157438, 57913124401, 58124389692, 58334953206, 58544814839, 58753974486,
  58962432044, 59170187409, 59377240480, 59583591155, 59789239332, 59994184911, 60198427792, 60401967876, 60604805064, 60806939258,
  61008370360, 61209098272, 61409122899, 61608444144, 61807061912, 62004976108, 62202186637, 62398693406, 62594496321, 62789595290,
  62983990220, 63177681020, 63370667598, 63562949864, 63754527727, 63945401098, 64135569888, 64325034008, 64513793371, 64701847888,
  64889197472, 65075842037, 65261781497, 65447015766, 65631544759, 65815368392, 65998486580, 66180899240, 66362606288, 66543607642,
  66723903220, 66903492940, 67082376720, 67260554480, 67438026140, 67614791620, 67790850841, 67966203724, 68140850191, 68314790163,
  68488023563, 68660550315, 68832370342, 69003483568, 69173889917, 69343589314, 69512581685, 69680866955, 69848445051, 70015315900,
  70181479429, 70346935565, 70511684237, 70675725373, 70839058903, 71001684756, 71163602862, 71324813151, 71485315554, 71645110003,
  71804196429, 71962574765, 72120244943, 72277206896, 72433460558, 72589005863, 72743842745, 72897971139, 73051390981, 73204102206,
  73356104750, 73507398550, 73657983543, 73807859666, 73957026857, 74105485054, 74253234196, 74400274222, 74546605072, 74692226685,
  74837139002, 74981341964, 75124835511, 75267619585, 75409694127, 75551059080, 75691714387, 75831659990, 75970895833, 76109421859,
  76247238012, 76384344236, 76520740476, 76656426678, 76791402786, 76925668746, 77059224504, 77192070005, 77324205197, 77455630026,
  77586344439, 77716348383, 77845641806, 77974224655, 78102096878, 78229258423, 78355709239, 78481449273, 78606478475, 78730796793,
  78854404177, 78977300575, 79099485937, 79220960212, 79341723350, 79461775301, 79581116015, 79699745442, 79817663532, 79934870236,
  80051365505, 80167149289, 80282221539, 80396582207, 80510231244, 80623168601, 80735394230, 80846908083, 80957710112, 81067800270,
  81177178509, 81285844781, 81393799040, 81501041239, 81607571331, 81713389270, 81818495010, 81922888505, 82026569709, 82129538577,
  82231795063, 82333339123, 82434170713, 82534289788, 82633696304, 82732390218, 82830371486, 82927640065, 83024195912, 83120038985,
  83215169242, 83309586641, 83403291141, 83496282701, 83588561281, 83680126840, 83770979338, 83861118735, 83950544993, 84039258073,
  84127257936, 84214544545, 84301117862, 84386977850, 84472124472, 84556557692, 84640277474, 84723283783, 84805576584, 84887155842,
  84968021522, 85048173592, 85127612017, 85206336765, 85284347804, 85361645101, 85438228625, 85514098345, 85589254230, 85663696249,
  85737424373, 85810438572, 85882738817, 85954325079, 86025197330, 86095355542, 86164799688, 86233529740, 86301545672, 86368847457,
  86435435068, 86501308481, 86566467669, 86630912608, 86694643272, 86757659637, 86819961679, 86881549374, 86942422697, 87002581625,
  87062026135, 87120756204, 87178771808, 87236072924, 87292659530, 87348531602, 87403689118, 87458132056, 87511860392, 87564874104,
  87617173169, 87668757564, 87719627266, 87769782252, 87819222498, 87867947981, 87915958677, 87963254562, 88009835611, 88055701799,
  88100853100, 88145289489, 88189010939, 88232017422, 88274308910, 88315885375, 88356746787, 88396893115, 88436324327, 88475040391,
  88513041273, 88550326937, 88586897348, 88622752469, 88657892261, 88692316687, 88726025707, 88759019282, 88791297372, 88822859937,
  88853706937, 88883838331, 88913254079, 88941954140, 88969938473, 88997207039, 89023759797, 89049596708, 89074717733, 89099122832,
  89122811968, 89145785103, 89168042199, 89189583220, 89210408131, 89230516896, 89249909481, 89268585853, 89286545979, 89303789828,
  89320317370, 89336128575, 89351223414, 89365601860, 89379263886, 89392209468, 89404438581, 89415951202, 89426747309, 89436826882,
  89446189902, 89454836350, 89462766209, 89469979464, 89476476100, 89482256105, 89487319466, 89491666174, 89495296219, 89498209593,
  89500406290, 89501886305, 89502649633, 89502696272, 89502026220, 89500639477, 89498536043, 89495715920, 89492179112, 89487925622,
  89482955455, 89477268618, 89470865117, 89463744960, 89455908156, 89447354715, 89438084647, 89428097963, 89417394675, 89405974796,
  89393838339, 89380985318, 89367415747, 89353129640, 89338127013, 89322407880, 89305972257, 89288820160, 89270951604, 89252366605,
  89233065179, 89213047341, 89192313106, 89170862489, 89148695504, 89125812166, 89102212487, 89077896480, 89052864157, 89027115529,
  89000650605, 88973469393, 88945571902, 88916958137, 88887628102, 88857581800, 88826819232, 88795340397, 88763145292, 88730233911,
  88696606247, 88662262289, 88627202025, 88591425439, 88554932512, 88517723221, 88479797541, 88441155443, 88401796894, 88361721856,
  88320930288, 88279422143, 88237197371, 88194255915, 88150597714, 88106222700, 88061130801, 88015321936, 87968796019, 87921552956,
  87873592646, 87824914980, 87775519839, 87725407097, 87674576618, 87623028254, 87570761848, 87517777230, 87464074217, 87409652612,
  87354512233, 87298652910, 87242074487, 87184776820, 87126759778, 87068023241, 87008567106, 86948391276, 86887495667, 86825880206,
  86763544830, 86700489488, 86636714137, 86572218745, 86507003291, 86441067761, 86374412151, 86307036466, 86238940720, 86170124934,
  86100589139, 86030333371, 85959357675, 85887662103, 85815246714, 85742111573, 85668256752, 85593682329, 85518388387, 85442375016,
  85365642310, 85288190369, 85210019297, 85131129203, 85051520200, 84971192405, 84890145938, 84808380924, 84725897490, 84642695766,
  84558775889, 84474138006, 84388782264, 84302708814, 84215917805, 84128409388, 84040183716, 83951240939, 83861581210, 83771204683,
  83680111512, 83588301850, 83495775849, 83402533658, 83308575425, 83213901295, 83118511412, 83022405916, 82925584944, 82828048630,
  82729797104, 82630830494, 82531148921, 82430752504, 82329641356, 82227815588, 82125275305, 82022020607, 81918051586, 81813368330,
  81707970917, 81601859420, 81495033904, 81387494426, 81279241034, 81170273767, 81060592656, 80950197722, 80839088976, 80727266419,
  80614730041, 80501479823, 80387515732, 80272837723, 80157445739, 80041339709, 79924519549, 79806985161, 79688736432, 79569773233,
  79450095420, 79329702832, 79208595292, 79086772604, 78964234554, 78840980908, 78717011413, 78592325794, 78466923755, 78340804978,
  78213969121, 78086415819, 77958144681, 77829155289, 77699447198, 77569019934, 77437872991, 77306005833, 77173417890, 77040108558,
  76906077195, 76771323122, 76635845619, 76499643923, 76362717225, 76225064670, 76086685350, 75947578303, 75807742510, 75667176889,
  75525880292, 75383851497, 75241089203, 75097592025, 74953358480, 74808386981, 74662675819, 74516223150, 74369026963, 74221088843,
  74072410413, 73922993207, 73772838637, 73621948154, 73470323183, 73317965678, 73164876549, 73011057177, 72856508916, 72701233095,
  72545231015, 72388503953, 72231053157, 72072879851, 71913985196, 71754370362, 71594036492, 71432984702, 71271216081, 71108731691,
  70945532529, 70781619602, 70616993890, 70451656343, 70285607885, 70118849373, 69951381673, 69783205623, 69614322033, 69444731682,
  69274435322, 69103433673, 68931727427, 68759317204, 68586203636, 68412387323, 68237868835, 68062648711, 67886727458, 67710106070,
  67532785942, 67354767385, 67176050766, 66996636331, 66816524291, 66635714913, 66454208339, 66272004675, 66089104554, 65905508007,
  65721215027, 65536225571, 65350539557, 65164156866, 64977077340, 64789300882, 64600827253, 64411656174, 64221787323, 64031220443,
  63839955127, 63647990924, 63455327449, 63261964160, 63067900809, 62873136873, 62677671663, 62481504443, 62284634425, 62087060771,
  61888782712, 61689799301, 61490109536, 61289712360, 61088606655, 60886791379, 60684265294, 60481027098, 60277075427, 60072409052,
  59867026579, 59660926236, 59454106501, 59246565704, 59038301966, 58829313572, 58619598461, 58409154793, 58197980300, 57986072852,
  57773430162, 57560049833, 57345929387, 57131066219, 56915457587, 56699100654, 56481992460, 56264129917, 56045509816, 55826128775,
  55605983409, 55385070024, 55163384761, 54940923585, 54717682273, 54493656400, 54268841334, 54043232212, 53816823930, 53589611123,
  53361588212, 53132749227, 52903087866, 52672597469, 52441270980, 52209100907, 51976079279, 51742197589, 51507446756, 51271816978,
  51035297675, 50797877371, 50559543537, 50320282400, 50080078663, 49838915154, 49596772317, 49353626880, 49110091902, 48866227222,
  48622060086, 48377496072, 48132533378, 47887165916, 47641396110, 47395222101, 47148642008, 46901653932, 46654251565, 46406437358,
  46158209350, 45909565559, 45660503984, 45411018080, 45161101217, 44910760437, 44660002867, 44408807896, 44157168665, 43905101721,
  43652600173, 43399666560, 43146322571, 42892532431, 42638288996, 42383594758, 42128457144, 41872863949, 41616812743, 41360301058,
  41103326416, 40845886297, 40587983256, 40329614743, 40070773005, 39811455386, 39551664474, 39291397580, 39030662625, 38769446226,
  38507729397, 38245520076, 37982815380, 37719706001, 37456017636, 37191830569, 36927141784, 36661948226, 36396246796, 36130034353,
  35863307712, 35596063644, 35328292970, 35059998275, 34791176187, 34521823285, 34251936098, 33981511104, 33710538536, 33439020963,
  33166954701, 32894336019, 32621161106, 32347419635, 32073114162, 31798240719, 31522795245, 31246773628, 30970171689, 30692985179,
  30415209778, 30136834167, 29857860814, 29578285176, 29298102629, 29017308468, 28735897906, 28453953844, 28171544655, 27888488994,
  27604796469, 27320446794, 27035434463, 26749769257, 26463430082, 26176411138, 25888801535, 25600500074, 25311500567, 25021796731,
  24731382121, 24440250174, 24148394204, 23855824502, 23562516897, 23268464258, 22973659261, 22678112452, 22381798142, 22084708531,
  21786854318, 21488208554, 21188820423, 20888643055, 20587648183, 20285826790, 19983169587, 19679667066, 19375330324, 19070128437,
  18764051110, 18457087788, 18149227576, 17840481771, 17530816344, 17220219422, 16908678799, 16596216200, 16282802456, 15968372166,
  15652965858, 15336557039, 15019108572, 14700646294, 14381110021, 14060535151, 13738847264, 13416067533, 13092167137, 12767125222,
  12440925847, 12113544704, 11784956280, 11455141639, 11124077106, 10791738139, 10458100966, 10123133227, 9786830833, 9449138396,
  9110024027, 8769454100, 8427392811, 8083801886, 7738641461, 7391867888, 7043435639, 6693295263, 6341405187, 5987693407,
  5632097967, 5274551659, 4914980757, 4553304335, 4189433692, 3823269941, 3454707131, 3083613691, 2709848058, 2333247362,
  1953620995, 1570745003, 1184345578, 794087359, 399542718, 0]

private def c170_m0 : List Nat :=
[0, 308420664, 616235596, 923444725, 1230047981, 1536045293, 1841436592, 2146221808, 2450400871, 2753973712,
  3056940262, 3359300451, 3661054211, 3962201473, 4262742168, 4562676227, 4862003583, 5160724167, 5458837911, 5756344748,
  6053244610, 6349537429, 6645223139, 6940301672, 7234772961, 7528636940, 7821893541, 8114542699, 8406584347, 8698018419,
  8988844849, 9279063572, 9568674521, 9857677632, 10146072839, 10433860077, 10721039282, 11007610388, 11293573331, 11578928047,
  11863674471, 12147812540, 12431342190, 12714263357, 12996575977, 13278279987, 13559375324, 13839861926, 14119739729, 14399008671,
  14677668689, 14955719721, 15233161706, 15509994581, 15786218285, 16061832756, 16336837933, 16611233755, 16885020160, 17158197089,
  17430764480, 17702722273, 17974070409, 18244808827, 18514937467, 18784456270, 19053365176, 19321664127, 19589353063, 19856431925,
  20122900655, 20388759195, 20654007486, 20918645470, 21182673090, 21446090288, 21708897007, 21971093189, 22232678778, 22493653717,
  22754017949, 23013771418, 23272914068, 23531445843, 23789366687, 24046676545, 24303375361, 24559463081, 24814939650, 25069805013,
  25324059116, 25577701905, 25830733325, 26083153324, 26334961847, 26586158842, 26836744255, 27086718034, 27336080126, 27584830479,
  27832969040, 28080495758, 28327410581, 28573713458, 28819404338, 29064483170, 29308949903, 29552804486, 29796046870, 30038677004,
  30280694839, 30522100325, 30762893413, 31003074054, 31242642199, 31481597800, 31719940809, 31957671177, 32194788857, 32431293801,
  32667185961, 32902465291, 33137131744, 33371185273, 33604625832, 33837453375, 34069667856, 34301269229, 34532257449, 34762632471,
  34992394250, 35221542741, 35450077900, 35677999683, 35905308045, 36132002944, 36358084335, 36583552176, 36808406423, 37032647034,
  37256273966, 37479287177, 37701686625, 37923472268, 38144644064, 38365201972, 38585145951, 38804475960, 39023191958, 39241293905,
  39458781760, 39675655483, 39891915034, 40107560374, 40322591463, 40537008262, 40750810731, 40963998832, 41176572526, 41388531775,
  41599876540, 41810606782, 42020722464, 42230223548, 42439109996, 42647381770, 42855038833, 43062081148, 43268508677, 43474321384,
  43679519232, 43884102183, 44088070202, 44291423252, 44494161296, 44696284298, 44897792223, 45098685034, 45298962696, 45498625173,
  45697672430, 45896104431, 46093921141, 46291122526, 46487708550, 46683679178, 46879034376, 47073774110, 47267898345, 47461407048,
  47654300184, 47846577719, 48038239620, 48229285854, 48419716387, 48609531186, 48798730219, 48987313452, 49175280853, 49362632390,
  49549368031, 49735487744, 49920991497, 50105879258, 50290150996, 50473806680, 50656846280, 50839269764, 51021077102, 51202268264,
  51382843220, 51562801941, 51742144396, 51920870557, 52098980395, 52276473881, 52453350986, 52629611682, 52805255942, 52980283737,
  53154695041, 53328489826, 53501668065, 53674229732, 53846174801, 54017503246, 54188215041, 54358310161, 54527788580, 54696650274,
  54864895219, 55032523391, 55199534765, 55365929319, 55531707029, 55696867872, 55861411826, 56025338869, 56188648979, 56351342135,
  56513418315, 56674877499, 56835719666, 56995944796, 57155552870, 57314543868, 57472917771, 57630674561, 57787814219, 57944336727,
  58100242068, 58255530225, 58410201181, 58564254919, 58717691423, 58870510678, 59022712668, 59174297378, 59325264794, 59475614901,
  59625347685, 59774463133, 59922961232, 60070841969, 60218105331, 60364751307, 60510779884, 60656191052, 60800984799, 60945161115,
  61088719989, 61231661411, 61373985372, 61515691863, 61656780874, 61797252397, 61937106424, 62076342946, 62214961956, 62352963447,
  62490347411, 62627113842, 62763262734, 62898794080, 63033707874, 63168004111, 63301682785, 63434743891, 63567187425, 63699013381,
  63830221756, 63960812545, 64090785744, 64220141349, 64348879357, 64476999765, 64604502569, 64731387766, 64857655353, 64983305327,
  65108337686, 65232752427, 65356549547, 65479729044, 65602290916, 65724235160, 65845561773, 65966270754, 66086362099, 66205835807,
  66324691875, 66442930300, 66560551080, 66677554211, 66793939691, 66909707517, 67024857685, 67139390191, 67253305032, 67366602204,
  67479281702, 67591343521, 67702787656, 67813614101, 67923822851, 68033413898, 68142387236, 68250742857, 68358480752, 68465600913,
  68572103329, 68677987991, 68783254887, 68887904007, 68991935339, 69095348871, 69198144591, 69300322486, 69401882544, 69502824753,
  69603149099, 69702855570, 69801944153, 69900414836, 69998267605, 70095502448, 70192119353, 70288118308, 70383499301, 70478262320,
  70572407354, 70665934392, 70758843424, 70851134439, 70942807428, 71033862381, 71124299290, 71214118147, 71303318944, 71391901674,
  71479866330, 71567212907, 71653941400, 71740051804, 71825544116, 71910418332, 71994674450, 72078312469, 72161332387, 72243734205,
  72325517924, 72406683545, 72487231070, 72567160503, 72646471848, 72725165110, 72803240294, 72880697407, 72957536457, 73033757453,
  73109360404, 73184345320, 73258712212, 73332461092, 73405591974, 73478104871, 73549999798, 73621276771, 73691935806, 73761976922,
  73831400136, 73900205469, 73968392940, 74035962571, 74102914384, 74169248402, 74234964649, 74300063149, 74364543929, 74428407015,
  74491652434, 74554280215, 74616290387, 74677682979, 74738458022, 74798615548, 74858155589, 74917078179, 74975383351, 75033071139,
  75090141579, 75146594707, 75202430559, 75257649173, 75312250587, 75366234840, 75419601972, 75472352022, 75524485031, 75576001040,
  75626900091, 75677182226, 75726847488, 75775895920, 75824327565, 75872142468, 75919340672, 75965922223, 76011887165, 76057235543,
  76101967403, 76146082790, 76189581750, 76232464328, 76274730570, 76316380522, 76357414230, 76397831739, 76437633095, 76476818344,
  76515387531, 76553340700, 76590677896, 76627399164, 76663504547, 76698994089, 76733867832, 76768125819, 76801768092, 76834794691,
  76867205657, 76899001029, 76930180846, 76960745146, 76990693964, 77020027337, 77048745299, 77076847883, 77104335120, 77131207042,
  77157463677, 77183105053, 77208131196, 77232542130, 77256337877, 77279518458, 77302083891, 77324034193, 77345369378, 77366089459,
  77386194445, 77405684343, 77424559158, 77442818891, 77460463542, 77477493107, 77493907579, 77509706948, 77524891200, 77539460317,
  77553414279, 77566753062, 77579476636, 77591584968, 77603078021, 77613955754, 77624218119, 77633865064, 77642896532, 77651312460,
  77659112780, 77666297416, 77672866287, 77678819305, 77684156375, 77688877393, 77692982248, 77696470819, 77699342976, 77701598599,
  77703237577, 77704259810, 77704665209, 77704453696, 77703625199, 77702179656, 77700117013, 77697437223, 77694140247, 77690226054,
  77685694621, 77680545932, 77674779977, 77668396755, 77661396271, 77653778537, 77645543570, 77636691395, 77627222043, 77617135552,
  77606431963, 77595111325, 77583173693, 77570619126, 77557447691, 77543659460, 77529254509, 77514232920, 77498594779, 77482340176,
  77465469207, 77447981972, 77429878574, 77411159122, 77391823726, 77371872503, 77351305572, 77330123055, 77308325079, 77285911773,
  77262883270, 77239239706, 77214981220, 77190107953, 77164620049, 77138517657, 77111800925, 77084470005, 77056525049, 77027966213,
  76998793653, 76969007528, 76938607998, 76907595225, 76875969371, 76843730601, 76810879079, 76777414971, 76743338444, 76708649664,
  76673348800, 76637436019, 76600911490, 76563775380, 76526027858, 76487669091, 76448699246, 76409118491, 76368926992, 76328124914,
  76286712422, 76244689679, 76202056848, 76158814090, 76114961564, 76070499427, 76025427836, 75979746945, 75933456906, 75886557872,
  75839049999, 75790933439, 75742208343, 75692874858, 75642933127, 75592383290, 75541225482, 75489459836, 75437086482, 75384105547,
  75330517153, 75276321417, 75221518451, 75166108362, 75110091252, 75053467218, 74996236351, 74938398736, 74879954452, 74820903574,
  74761246168, 74700982295, 74640112009, 74578635358, 74516552384, 74453863122, 74390567600, 74326665837, 74262157845, 74197043627,
  74131323178, 74064996484, 73998063523, 73930524262, 73862378659, 73793626662, 73724268211, 73654303233, 73583731646, 73512553357,
  73440768262, 73368376245, 73295377178, 73221770921, 73147557320, 73072736210, 72997307411, 72921270730, 72844625959, 72767372876,
  72689511244, 72611040810, 72531961305, 72452272443, 72371973921, 72291065418, 72209546596, 72127417096, 72044676540, 71961324530,
  71877360647, 71792784451, 71707595479, 71621793243, 71535377232, 71448346908, 71360701707, 71272441036, 71183564274, 71094070770,
  71003959840, 70913230767, 70821882798, 70729915144, 70637326976, 70544117423, 70450285571, 70355830457, 70260751069, 70165046341,
  70068715148, 69971756303, 69874168549, 69775950553, 69677100897, 69577618070, 69477500450, 69376746285, 69275357037, 69173334152,
  69070679416, 68967394768, 68863481578, 68758941199, 68653774939, 68547984113, 68441570017, 68334533928, 68226877106, 68118600765,
  68009706126, 67900194392, 67790066748, 67679324359, 67567968345, 67455999781, 67343419776, 67230229475, 67116429896, 67002022009,
  66887006876, 66771385513, 66655158944, 66538328316, 66420894557, 66302858548, 66184221181, 66064983385, 65945146012, 65824709894,
  65703675845, 65582044659, 65459817111, 65336993985, 65213576047, 65089564011, 64964958574, 64839760441, 64713970300, 64587588879,
  64460616825, 64333054668, 64204902982, 64076162321, 63946833770, 63816917380, 63686413676, 63555323162, 63423646320, 63291383611,
  63158535476, 63025102334, 62891084582, 62756482562, 62621296628, 62485527112, 62349174325, 62212238555, 62074720068, 61936619070,
  61797935782, 61658670402, 61518823104, 61378394040, 61237383299, 61095790984, 60953617176, 60810861931, 60667525279, 60523607227,
  60379107757, 60234026824, 60088364318, 59942120144, 59795294181, 59647886281, 59499896269, 59351323944, 59202169593, 59052433903,
  58902116492, 58751217035, 58599735090, 58447670185, 58295021910, 58141789731, 57987973085, 57833571935, 57678585649, 57523013564,
  57366854982, 57210109172, 57052775369, 56894852772, 56736340647, 56577238121, 56417544284, 56257258189, 56096378956, 55934905560,
  55772836935, 55610172085, 55446909860, 55283049408, 55118589605, 54953529168, 54787866769, 54621601031, 54454730532, 54287253921,
  54119169675, 53950476218, 53781171923, 53611255106, 53440724162, 53269577293, 53097812643, 52925428295, 52752422471, 52578793231,
  52404538263, 52229655507, 52054142758, 51877997606, 51701217808, 51523800780, 51345744160, 51167045164, 50987701148, 50807709313,
  50627066756, 50445770496, 50263817427, 50081204310, 49897927815, 49713984492, 49529370767, 49344082947, 49158117171, 48971469575,
  48784135993, 48596112097, 48407393385, 48217975171, 48027852572, 47837020499, 47645473637, 47453206433, 47260213077, 47066487548,
  46872023437, 46676814008, 46480852169, 46284130438, 46086640898, 45888375159, 45689324298, 45489478822, 45288828518, 45087362402,
  44885068596, 44681934171, 44477944956, 44273085253, 44067337484, 43860681659, 43653093719, 43445117978, 43236752696, 43028057712,
  42819060272, 42609665954, 42399872956, 42189675190, 41979075080, 41768070767, 41556660370, 41344841990, 41132609318, 40919964806,
  40706906494, 40493432399, 40279540520, 40065224312, 39850477144, 39635306060, 39419718186, 39203692910, 38987223375, 38770326127,
  38552994275, 38335230357, 38117056064, 37898435620, 37679361881, 37459837339, 37239869421, 37019445922, 36798564412, 36577222423,
  36355417477, 36133147054, 35910413708, 35687214891, 35463542849, 35239394926, 35014773710, 34789676512, 34564111253, 34338064550,
  34111517417, 33884477792, 33656942792, 33429003109, 33200484440, 32971467069, 32741947980, 32511924117, 32281392383, 32050349636,
  31818792691, 31586718319, 31354117341, 31120992342, 30887339949, 30653156743, 30418439252, 30183183953, 29947381081, 29711033204,
  29474136637, 29236687651, 28998682434, 28760110659, 28520974882, 28281271135, 28040995357, 27800143436, 27558711192, 27316694378,
  27074088673, 26830882757, 26587079100, 26342673158, 26097660307, 25852035842, 25605794976, 25359020610, 25111781117, 24863895152,
  24615372323, 24366192344, 24116349709, 23865854199, 23614684720, 23362835472, 23110395565, 22857263800, 22603433989, 22348899849,
  22093654935, 21837692684, 21581006410, 21323606404, 21065468494, 20806585551, 20546950250, 20286573137, 20025428523, 19763508608,
  19500824090, 19237348022, 18973129587, 18708121914, 18442296738, 18175645041, 17908157534, 17639824709, 17370657663, 17100625471,
  16829717840, 16557924214, 16285233698, 16011657589, 15737161857, 15461734630, 15185363703, 14908070800, 14629826752, 14350566158,
  14070329546, 13789090423, 13506811652, 13223519070, 12939152492, 12653747318, 12367229127, 12079619091, 11790888391, 11501016172,
  11209986493, 10917775046, 10624356318, 10329711373, 10033816536, 9736647264, 9438179787, 9138381744, 8837249046, 8534726305,
  8230781631, 7925381400, 7618489806, 7310068577, 7000077848, 6688473971, 6375211418, 6060240737, 5743520357, 5424978273,
  5104552528, 4782175916, 4457774709, 4131267983, 3802567036, 3471572981, 3138179867, 2802256123, 2463660186, 2122229186,
  1777772515, 1430066219, 1078836490, 723747967, 364373022, 0]

private def c170_out : List Nat :=
[0, 302945811, 605292058, 907038718, 1208185769, 1508733189, 1808680955, 2108029045, 2406777436, 2704926107,
  3002475035, 3299424198, 3595773574, 3891523141, 4186672877, 4481222760, 4775172769, 5068522881, 5361273075, 5653423329,
  5944973621, 6235923930, 6526274234, 6816024512, 7105174742, 7393724902, 7681674972, 7969024930, 8255774754, 8541924424,
  8827473918, 9112423215, 9396772295, 9680521136, 9963669717, 10246218017, 10528166015, 10809513690, 11090261022, 11370407989,
  11649954571, 11928900748, 12207246499, 12484991803, 12762136640, 13038680989, 13314624830, 13589968142, 13864710905, 14138853099,
  14412394704, 14685335700, 14957676066, 15229415783, 15500554830, 15771093188, 16041030836, 16310367755, 16579103925, 16847239327,
  17114773940, 17381707746, 17648040724, 17913772855, 18178904120, 18443434500, 18707363975, 18970692526, 19233420133, 19495546778,
  19757072442, 20017997105, 20278320749, 20538043355, 20797164904, 21055685378, 21313604758, 21570923025, 21827640161, 22083756147,
  22339270965, 22594184597, 22848497025, 23102208231, 23355318196, 23607826903, 23859734333, 24111040469, 24361745294, 24611848789,
  24861350937, 25110251721, 25358551123, 25606249126, 25853345713, 26099840866, 26345734569, 26591026804, 26835717555, 27079806805,
  27323294537, 27566180734, 27808465381, 28050148460, 28291229956, 28531709852, 28771588132, 29010864780, 29249539780, 29487613116,
  29725084772, 29961954733, 30198222983, 30433889507, 30668954289, 30903417314, 31137278567, 31370538033, 31603195697, 31835251544,
  32066705559, 32297557727, 32527808034, 32757456466, 32986503008, 33214947645, 33442790364, 33670031150, 33896669989, 34122706868,
  34348141772, 34572974688, 34797205602, 35020834501, 35243861371, 35466286199, 35688108971, 35909329675, 36129948297, 36349964824,
  36569379244, 36788191543, 37006401709, 37224009729, 37441015590, 37657419280, 37873220786, 38088420096, 38303017197, 38517012078,
  38730404726, 38943195128, 39155383273, 39366969149, 39577952744, 39788334045, 39998113041, 40207289720, 40415864070, 40623836079,
  40831205736, 41037973028, 41244137944, 41449700472, 41654660601, 41859018318, 42062773612, 42265926471, 42468476883, 42670424837,
  42871770321, 43072513323, 43272653831, 43472191833, 43671127317, 43869460272, 44067190686, 44264318547, 44460843843, 44656766562,
  44852086693, 45046804223, 45240919141, 45434431434, 45627341091, 45819648100, 46011352449, 46202454126, 46392953119, 46582849416,
  46772143005, 46960833875, 47148922014, 47336407409, 47523290049, 47709569923, 47895247018, 48080321323, 48264792826, 48448661515,
  48631927379, 48814590406, 48996650585, 49178107904, 49358962352, 49539213918, 49718862590, 49897908357, 50076351208, 50254191131,
  50431428116, 50608062152, 50784093228, 50959521334, 51134346458, 51308568591, 51482187722, 51655203840, 51827616935, 51999426998,
  52170634018, 52341237986, 52511238891, 52680636725, 52849431477, 53017623139, 53185211701, 53352197155, 53518579491, 53684358701,
  53849534776, 54014107708, 54178077489, 54341444110, 54504207564, 54666367843, 54827924939, 54988878846, 55149229556, 55308977062,
  55468121357, 55626662434, 55784600288, 55941934911, 56098666298, 56254794444, 56410319342, 56565240987, 56719559374, 56873274498,
  57026386354, 57178894937, 57330800243, 57482102268, 57632801008, 57782896459, 57932388618, 58081277481, 58229563046, 58377245309,
  58524324268, 58670799920, 58816672263, 58961941295, 59106607014, 59250669418, 59394128506, 59536984276, 59679236728, 59820885861,
  59961931674, 60102374167, 60242213339, 60381449190, 60520081721, 60658110932, 60795536823, 60932359394, 61068578647, 61204194583,
  61339207202, 61473616506, 61607422496, 61740625174, 61873224541, 62005220599, 62136613350, 62267402796, 62397588939, 62527171782,
  62656151326, 62784527574, 62912300528, 63039470190, 63166036563, 63291999650, 63417359453, 63542115974, 63666269216, 63789819181,
  63912765872, 64035109291, 64156849440, 64277986322, 64398519939, 64518450292, 64637777384, 64756501216, 64874621790, 64992139107,
  65109053169, 65225363976, 65341071529, 65456175829, 65570676875, 65684574667, 65797869205, 65910560488, 66022648514, 66134133282,
  66245014789, 66355293033, 66464968011, 66574039718, 66682508151, 66790373304, 66897635171, 67004293746, 67110349022, 67215800990,
  67320649642, 67424894968, 67528536958, 67631575601, 67734010886, 67835842801, 67937071334, 68037696473, 68137718204, 68237136515,
  68335951392, 68434162822, 68531770791, 68628775285, 68725176290, 68820973793, 68916167780, 69010758237, 69104745150, 69198128506,
  69290908292, 69383084494, 69474657100, 69565626097, 69655991473, 69745753215, 69834911312, 69923465753, 70011416527, 70098763624,
  70185507033, 70271646745, 70357182752, 70442115044, 70526443614, 70610168455, 70693289560, 70775806923, 70857720538, 70939030400,
  71019736505, 71099838850, 71179337431, 71258232247, 71336523296, 71414210577, 71491294090, 71567773836, 71643649816, 71718922033,
  71793590489, 71867655188, 71941116135, 72013973335, 72086226793, 72157876517, 72228922514, 72299364792, 72369203360, 72438438229,
  72507069409, 72575096911, 72642520747, 72709340931, 72775557476, 72841170397, 72906179708, 72970585426, 73034387568, 73097586151,
  73160181193, 73222172713, 73283560730, 73344345265, 73404526338, 73464103971, 73523078187, 73581449008, 73639216458, 73696380560,
  73752941340, 73808898822, 73864253033, 73919003999, 73973151747, 74026696304, 74079637699, 74131975960, 74183711116, 74234843196,
  74285372230, 74335298249, 74384621283, 74433341363, 74481458520, 74528972785, 74575884190, 74622192767, 74667898548, 74713001565,
  74757501851, 74801399437, 74844694356, 74887386640, 74929476321, 74970963431, 75011848003, 75052130068, 75091809657, 75130886802,
  75169361534, 75207233883, 75244503879, 75281171552, 75317236932, 75352700046, 75387560923, 75421819590, 75455476073, 75488530398,
  75520982591, 75552832674, 75584080671, 75614726604, 75644770494, 75674212360, 75703052221, 75731290094, 75758925994, 75785959936,
  75812391932, 75838221993, 75863450129, 75888076347, 75912100652, 75935523049, 75958343539, 75980562121, 76002178793, 76023193549,
  76043606382, 76063417281, 76082626234, 76101233225, 76119238235, 76136641243, 76153442223, 76169641148, 76185237985, 76200232700,
  76214625253, 76228415602, 76241603699, 76254189493, 76266172927, 76277553942, 76288332471, 76298508444, 76308081785, 76317052412,
  76325420237, 76333185166, 76340347099, 76346905928, 76352861539, 76358213809, 76362962606, 76367107791, 76370649214, 76373586735,
  76375920223, 76377649558, 76378774631, 76379295342, 76379211599, 76378523319, 76377230427, 76375332854, 76372830540, 76369723433,
  76366011487, 76361694663, 76356772931, 76351246266, 76345114651, 76338378075, 76331036532, 76323090025, 76314538561, 76305382154,
  76295620822, 76285254591, 76274283491, 76262707558, 76250526835, 76237741369, 76224351212, 76210356422, 76195757059, 76180553191,
  76164744887, 76148332222, 76131315275, 76113694128, 76095468868, 76076639585, 76057206373, 76037169328, 76016528551, 75995284146,
  75973436220, 75950984883, 75927930247, 75904272427, 75880011541, 75855147711, 75829681059, 75803611710, 75776939790, 75749665427,
  75721788751, 75693309894, 75664228989, 75634546171, 75604261575, 75573375337, 75541887596, 75509798489, 75477108156, 75443816737,
  75409924371, 75375431199, 75340337361, 75304642998, 75268348250, 75231453256, 75193958156, 75155863089, 75117168193, 75077873606,
  75037979464, 74997485902, 74956393054, 74914701054, 74872410032, 74829520118, 74786031439, 74741944121, 74697258287, 74651974062,
  74606091574, 74559610946, 74512532301, 74464855756, 74416581426, 74367709423, 74318239853, 74268172820, 74217508426, 74166246768,
  74114387940, 74061932030, 74008879122, 73955229293, 73900982617, 73846139161, 73790698988, 73734662154, 73678028710, 73620798700,
  73562972163, 73504549130, 73445529627, 73385913672, 73325701279, 73264892454, 73203487195, 73141485494, 73078887332, 73015692684,
  72951901516, 72887513786, 72822529441, 72756948421, 72690770654, 72623996060, 72556624549, 72488656020, 72420090362, 72350927453,
  72281167160, 72210809338, 72139853831, 72068300469, 71996149070, 71923399440, 71850051370, 71776104639, 71701559010, 71626414232,
  71550670039, 71474326150, 71397382267, 71319838075, 71241693243, 71162947422, 71083600244, 71003651322, 70923100250, 70841946601,
  70760189929, 70677829764, 70594865614, 70511296964, 70427123274, 70342343978, 70256958483, 70170966169, 70084366386, 69997158455,
  69909341664, 69820915267, 69731878484, 69642230498, 69551970451, 69461097445, 69369610537, 69277508737, 69184791005, 69091456247,
  68997503310, 68902930979, 68807737970, 68711922922, 68615484390, 68518420835, 68420730607, 68322411927, 68223466210, 68123894853,
  68023699597, 67922882332, 67821444383, 67719387056, 67616711614, 67513419325, 67409511441, 67304989193, 67199853796, 67094106420,
  66987748242, 66880780420, 66773204095, 66665020389, 66556230379, 66446835096, 66336835607, 66226233015, 66115028294, 66003222372,
  65890816271, 65777810964, 65664207434, 65550006787, 65435209910, 65319817644, 65203830840, 65087250387, 64970077097, 64852311763,
  64733955159, 64615008040, 64495471142, 64375345210, 64254630972, 64133329104, 64011440264, 63888965120, 63765904322, 63642258561,
  63518028446, 63393214471, 63267817173, 63141837069, 63015275208, 62888131605, 62760406750, 62632101109, 62503215131, 62373749241,
  62243703844, 62113079325, 61981876047, 61850094316, 61717734453, 61584796756, 61451281502, 61317188945, 61182519318, 61047272794,
  60911449561, 60775049783, 60638073603, 60500521139, 60362392448, 60223687602, 60084406650, 59944549615, 59804116497, 59663107271,
  59521521887, 59379360271, 59236622281, 59093307791, 58949416650, 58804948680, 58659903677, 58514281408, 58368082132, 58221306506,
  58073954118, 57926024614, 57777517524, 57628432347, 57478768643, 57328525851, 57177703378, 57026301160, 56874318538, 56721754819,
  56568609279, 56414881159, 56260569666, 56105673973, 55950193318, 55794126801, 55637473486, 55480232399, 55322402634, 55163983140,
  55004972824, 54845370664, 54685175486, 54524386411, 54363002290, 54201021814, 54038443630, 53875266337, 53711488486, 53547108703,
  53382125440, 53216537097, 53050342022, 52883538508, 52716124924, 52548099450, 52379460205, 52210205249, 52040332780, 51869840836,
  51698727081, 51526989431, 51354625659, 51181633333, 51008010187, 50833753613, 50658861228, 50483330226, 50307157940, 50130341550,
  49952878130, 49774764678, 49595998066, 49416575034, 49236492231, 49055746185, 48874333301, 48692249865, 48509491995, 48326055807,
  48141937114, 47957131567, 47771634644, 47585441639, 47398547649, 47210947565, 47022636052, 46833607537, 46643856191, 46453375972,
  46262160453, 46070202878, 45877496137, 45684032727, 45489804714, 45294803688, 45099020708, 44902446261, 44705070117, 44506881273,
  44307867832, 44108016848, 43907314131, 43705743965, 43503288755, 43299928492, 43095639100, 42890961907, 42685895173, 42480498737,
  42274799845, 42068704075, 41862209625, 41655310407, 41448008845, 41240303080, 41032191231, 40823671399, 40614737275, 40405391311,
  40195631547, 39985456000, 39774862669, 39563845009, 39352396389, 39140523853, 38928234527, 38715507800, 38502336813, 38288738113,
  38074704809, 37860239439, 37645363694, 37430041798, 37214266607, 36998040613, 36781371243, 36564246292, 36346663330, 36128619889,
  35910113491, 35691141616, 35471706818, 35251806549, 35031433055, 34810583680, 34589261012, 34367462362, 34145195651, 33922447496,
  33699198911, 33475457834, 33251221382, 33026580247, 32801360126, 32575641303, 32349420762, 32122695448, 31895462262, 31667718063,
  31439459666, 31210683842, 30981381412, 30751554961, 30521201116, 30290316458, 30058897515, 29826940765, 29594436441, 29361387112,
  29127789093, 28893638655, 28658931986, 28423658759, 28187821530, 27951416331, 27714439101, 27476885728, 27238752033, 27000033767,
  26760726610, 26520819242, 26280314133, 26039206739, 25797492436, 25555166519, 25312224201, 25068748383, 24824807438, 24580220021,
  24334995740, 24089114309, 23842570222, 23595373260, 23347502329, 23098951629, 22849810270, 22599977053, 22349445790, 22098210198,
  21846263832, 21593600129, 21340212403, 21086110945, 20831271583, 20575687188, 20319350435, 20062271870, 19804425804, 19545804437,
  19286418467, 19026240947, 18765321060, 18503611935, 18241085307, 17977732158, 17713543199, 17448508922, 17182640424, 16915906780,
  16648297697, 16379802619, 16110410651, 15840133090, 15568935906, 15296807227, 15023734848, 14749740493, 14474794993, 14198832947,
  13921894883, 13643954308, 13364974085, 13084980051, 12803912021, 12521805395, 12238585752, 11954274264, 11668842112, 11382268441,
  11094537310, 10805624411, 10515504231, 10224157834, 9931561545, 9637690821, 9342521892, 9046022397, 8748188247, 8448964054,
  8148317929, 7846216246, 7542623201, 7237500520, 6930808339, 6622503010, 6312539005, 6000866872, 5687445040, 5372201504,
  5055074307, 4735996243, 4414893585, 4091685407, 3766283008, 3438587501, 3108492935, 2775867739, 2440570350, 2102437898,
  1761279775, 1416872027, 1068940846, 717150871, 361074474, 0]

private def c171_out : List Nat :=
[0, 301281125, 601965765, 902053902, 1201545519, 1500440598, 1798739121, 2096441070, 2393546428, 2690055178,
  2985967302, 3281282782, 3576001601, 3870123742, 4163649187, 4456577919, 4748909921, 5040645175, 5331783664, 5622325371,
  5912270279, 6201618371, 6490369629, 6778524037, 7066081577, 7353042233, 7639405987, 7925172823, 8210342724, 8494915673,
  8778891652, 9062270646, 9345052637, 9627237609, 9908825544, 10189816427, 10470210240, 10750006967, 11029206591, 11307809096,
  11585814465, 11863222682, 12140033731, 12416247594, 12691864256, 12966883700, 13241305910, 13515130870, 13788358563, 14060988973,
  14333022084, 14604457880, 14875296344, 15145537461, 15415181215, 15684227589, 15952676568, 16220528136, 16487782277, 16754438975,
  17020498214, 17285959979, 17550824254, 17815091023, 18078760271, 18341831982, 18604306140, 18866182731, 19127461738, 19388143147,
  19648226942, 19907713108, 20166601629, 20424892491, 20682585678, 20939681176, 21196178969, 21452079042, 21707381381, 21962085970,
  22216192795, 22469701842, 22722613095, 22974926540, 23226642162, 23477759947, 23728279881, 23978201949, 24227526137, 24476252430,
  24724380815, 24971911277, 25218843803, 25465178378, 25710914989, 25956053621, 26200594261, 26444536895, 26687881510, 26930628092,
  27172776628, 27414327104, 27655279507, 27895633824, 28135390041, 28374548146, 28613108125, 28851069965, 29088433654, 29325199178,
  29561366525, 29796935683, 30031906639, 30266279380, 30500053894, 30733230168, 30965808190, 31197787948, 31429169430, 31659952624,
  31890137518, 32119724100, 32348712358, 32577102280, 32804893855, 33032087071, 33258681917, 33484678381, 33710076452, 33934876118,
  34159077368, 34382680191, 34605684576, 34828090512, 35049897988, 35271106993, 35491717516, 35711729546, 35931143073, 36149958086,
  36368174574, 36585792527, 36802811934, 37019232784, 37235055068, 37450278774, 37664903893, 37878930414, 38092358327, 38305187622,
  38517418288, 38729050315, 38940083693, 39150518412, 39360354462, 39569591833, 39778230514, 39986270495, 40193711766, 40400554317,
  40606798138, 40812443219, 41017489549, 41221937118, 41425785916, 41629035932, 41831687156, 42033739578, 42235193188, 42436047975,
  42636303928, 42835961037, 43035019292, 43233478682, 43431339196, 43628600824, 43825263555, 44021327379, 44216792284, 44411658261,
  44605925298, 44799593385, 44992662510, 45185132663, 45377003834, 45568276011, 45758949184, 45949023341, 46138498472, 46327374566,
  46515651612, 46703329599, 46890408517, 47076888354, 47262769100, 47448050744, 47632733275, 47816816682, 48000300955, 48183186083,
  48365472055, 48547158861, 48728246490, 48908734931, 49088624174, 49267914208, 49446605023, 49624696609, 49802188956, 49979082053,
  50155375890, 50331070457, 50506165744, 50680661741, 50854558438, 51027855826, 51200553895, 51372652636, 51544152039, 51715052095,
  51885352794, 52055054128, 52224156087, 52392658663, 52560561847, 52727865631, 52894570005, 53060674962, 53226180494, 53391086592,
  53555393249, 53719100456, 53882208207, 54044716493, 54206625308, 54367934644, 54528644494, 54688754852, 54848265711, 55007177064,
  55165488905, 55323201228, 55480314027, 55636827296, 55792741030, 55948055223, 56102769870, 56256884966, 56410400506, 56563316486,
  56715632900, 56867349745, 57018467016, 57168984710, 57318902822, 57468221349, 57616940288, 57765059635, 57912579388, 58059499543,
  58205820098, 58351541050, 58496662398, 58641184138, 58785106269, 58928428790, 59071151698, 59213274992, 59354798671, 59495722734,
  59636047179, 59775772006, 59914897215, 60053422804, 60191348774, 60328675123, 60465401852, 60601528961, 60737056450, 60871984319,
  61006312569, 61140041200, 61273170212, 61405699606, 61537629383, 61668959543, 61799690087, 61929821016, 62059352331, 62188284032,
  62316616121, 62444348598, 62571481464, 62698014720, 62823948367, 62949282406, 63074016838, 63198151663, 63321686882, 63444622495,
  63566958503, 63688694905, 63809831702, 63930368894, 64050306481, 64169644462, 64288382836, 64406521603, 64524060761, 64641000308,
  64757340243, 64873080564, 64988221268, 65102762353, 65216703815, 65330045650, 65442787854, 65554930423, 65666473351, 65777416632,
  65887760260, 65997504228, 66106648528, 66215193151, 66323138088, 66430483329, 66537228864, 66643374680, 66748920765, 66853867107,
  66958213692, 67061960506, 67165107535, 67267654764, 67369602179, 67470949764, 67571697503, 67671845381, 67771393382, 67870341490,
  67968689690, 68066437965, 68163586299, 68260134676, 68356083080, 68451431496, 68546179908, 68640328300, 68733876658, 68826824966,
  68919173210, 69010921375, 69102069448, 69192617414, 69282565261, 69371912975, 69460660544, 69548807957, 69636355202, 69723302267,
  69809649143, 69895395820, 69980542288, 70065088539, 70149034564, 70232380356, 70315125908, 70397271214, 70478816268, 70559761066,
  70640105603, 70719849876, 70798993882, 70877537619, 70955481085, 71032824280, 71109567204, 71185709858, 71261252243, 71336194362,
  71410536218, 71484277814, 71557419155, 71629960247, 71701901096, 71773241709, 71843982093, 71914122257, 71983662210, 72052601961,
  72120941522, 72188680904, 72255820119, 72322359180, 72388298101, 72453636895, 72518375578, 72582514166, 72646052675, 72708991123,
  72771329527, 72833067905, 72894206277, 72954744662, 73014683081, 73074021554, 73132760103, 73190898750, 73248437518, 73305376430,
  73361715510, 73417454782, 73472594271, 73527134002, 73581074001, 73634414295, 73687154910, 73739295873, 73790837211, 73841778952,
  73892121125, 73941863757, 73991006878, 74039550516, 74087494700, 74134839459, 74181584822, 74227730819, 74273277479, 74318224831,
  74362572905, 74406321729, 74449471333, 74492021746, 74533972997, 74575325114, 74616078125, 74656232058, 74695786941, 74734742801,
  74773099664, 74810857556, 74848016503, 74884576530, 74920537661, 74955899920, 74990663329, 75024827910, 75058393684, 75091360671,
  75123728889, 75155498357, 75186669090, 75217241105, 75247214415, 75276589033, 75305364970, 75333542235, 75361120837, 75388100782,
  75414482074, 75440264716, 75465448709, 75490034052, 75514020741, 75537408770, 75560198131, 75582388814, 75603980806, 75624974091,
  75645368650, 75665164462, 75684361503, 75702959745, 75720959157, 75738359705, 75755161352, 75771364055, 75786967769, 75801972444,
  75816378027, 75830184459, 75843391678, 75855999616, 75868008199, 75879417350, 75890226985, 75900437014, 75910047342, 75919057866,
  75927468477, 75935279058, 75942489486, 75949099628, 75955109343, 75960518480, 75965326898, 75969534464, 75973141055, 75976146557,
  75978550869, 75980353897, 75981555556, 75982155769, 75982154465, 75981551582, 75980347065, 75978540866, 75976132945, 75973123268,
  75969511807, 75965298543, 75960483462, 75955066556, 75949047824, 75942427270, 75935204905, 75927380745, 75918954812, 75909927133,
  75900297741, 75890066673, 75879233974, 75867799692, 75855763881, 75843126599, 75829887909, 75816047877, 75801606575, 75786564078,
  75770920464, 75754675816, 75737830221, 75720383768, 75702336551, 75683688666, 75664440213, 75644591295, 75624142018, 75603092491,
  75581442825, 75559193134, 75536343533, 75512894143, 75488845085, 75464196482, 75438948457, 75413101137, 75386654649, 75359609123,
  75331964690, 75303721481, 75274879630, 75245439270, 75215400536, 75184763564, 75153528490, 75121695450, 75089264581, 75056236020,
  75022609904, 74988386370, 74953565555, 74918147595, 74882132626, 74845520783, 74808312201, 74770507013, 74732105351, 74693107347,
  74653513132, 74613322833, 74572536578, 74531154492, 74489176699, 74446603320, 74403434474, 74359670281, 74315310865, 74270356345,
  74224806838, 74178662458, 74131923315, 74084589516, 74036661163, 73988138355, 73939021190, 73889309760, 73839004154, 73788104456,
  73736610745, 73684523094, 73631841571, 73578566240, 73524697159, 73470234379, 73415177946, 73359527901, 73303284277, 73246447101,
  73189016395, 73130992173, 73072374443, 73013163207, 72953358460, 72892960188, 72831968369, 72770382973, 72708203962, 72645431290,
  72582064900, 72518104727, 72453550697, 72388402725, 72322660717, 72256324569, 72189394166, 72121869382, 72053750081, 71985036115,
  71915727323, 71845823534, 71775324562, 71704230210, 71632540266, 71560254506, 71487372690, 71413894565, 71339819863, 71265148300,
  71189879575, 71114013373, 71037549360, 70960487185, 70882826479, 70804566854, 70725707902, 70646249195, 70566190286, 70485530705,
  70404269960, 70322407535, 70239942889, 70156875458, 70073204649, 69988929842, 69904050389, 69818565612, 69732474800, 69645777210,
  69558472064, 69470558547, 69382035805, 69292902943, 69203159022, 69112803056, 69021834011, 68930250797, 68838052268, 68745237216,
  68651804363, 68557752357, 68463079762, 68367785048, 68271866578, 68175322585, 68078154468, 67980363610, 67881951374, 67782919466,
  67683269741, 67583003491, 67482121990, 67380626469, 67278518166, 67175798300, 67072468073, 66968528669, 66863981228, 66758826896,
  66653066803, 66546702060, 66439733760, 66332162951, 66223990636, 66115217853, 66005845677, 65895875055, 65785306888, 65674142170,
  65562381848, 65450026878, 65337078338, 65223537090, 65109403950, 64994679742, 64879365330, 64763461501, 64646969024, 64529888648,
  64412221104, 64293967104, 64175127370, 64055702605, 63935693463, 63815100579, 63693924598, 63572166147, 63449825895, 63326904429,
  63203402221, 63079319788, 62954657625, 62829416757, 62703597181, 62577199366, 62450223759, 62322670787, 62194540856, 62065834352,
  61936551640, 61806693063, 61676258910, 61545249482, 61413665059, 61281505899, 61148772239, 61015464294, 60881582220, 60747126187,
  60612096343, 60476492813, 60340315699, 60203565042, 60066240898, 59928343299, 59789872254, 59650827746, 59511209736, 59371018159,
  59230252925, 59088913879, 58947000881, 58804513766, 58661452341, 58517816389, 58373605664, 58228820408, 58083461261, 57937527798,
  57791019654, 57643936346, 57496277363, 57348042253, 57199230444, 57049841333, 56899874842, 56749330302, 56598207011, 56446504234,
  56294221204, 56141357119, 55987911143, 55833882505, 55679270297, 55524073575, 55368291358, 55211922731, 55054966635, 54897421972,
  54739287712, 54580562675, 54421245974, 54261336453, 54100832799, 53939733652, 53778037607, 53615743212, 53452849087, 53289353680,
  53125255387, 52960552554, 52795243470, 52629326502, 52462799827, 52295661563, 52127909767, 51959542637, 51790558208, 51620954145,
  51450728365, 51279878640, 51108402540, 50936297798, 50763561811, 50590192196, 50416186150, 50241541009, 50066253958, 49890322074,
  49713742360, 49536511693, 49358626820, 49180084396, 49000880957, 48821012916, 48640476567, 48459268038, 48277383454, 48094818640,
  47911569259, 47727630802, 47542998577, 47357667696, 47171633066, 46984889369, 46797431052, 46609252305, 46420347109, 46230709059,
  46040331425, 45849207124, 45657328682, 45464688196, 45271277291, 45077087063, 44882108039, 44686330033, 44489742091, 44292332370,
  44094087982, 43894994804, 43695037195, 43494197644, 43292456242, 43089789034, 42886735756, 42683294677, 42479464057, 42275303735,
  42070840957, 41865981302, 41660722967, 41455059863, 41248994415, 41042524764, 40835649030, 40628365312, 40420667303, 40212557454,
  40004033804, 39795094372, 39585737156, 39375955610, 39165743105, 38955106683, 38744053471, 38532562858, 38320627985, 38108265399,
  37895468209, 37682238954, 37468599324, 37254513542, 37039974465, 36824984585, 36609551329, 36393662492, 36177315645, 35960508318,
  35743238034, 35525502273, 35307303590, 35088639435, 34869502055, 34649888794, 34429802240, 34209239705, 33988209108, 33766697068,
  33544684597, 33322179635, 33099179297, 32875774277, 32651790271, 32427307562, 32202323135, 31976833935, 31750836863, 31524328778,
  31297306496, 31069766786, 30841700471, 30613110134, 30383992404, 30154343860, 29924161032, 29693440396, 29462172187, 29230358973,
  28997997069, 28765082746, 28531612191, 28297575079, 28062973965, 27827804880, 27592063765, 27355746507, 27118848926, 26881366774,
  26643295731, 26404624478, 26165355483, 25925484203, 25685006014, 25443916211, 25202210007, 24959970304, 24717265473, 24473914171,
  24229926004, 23985280688, 23739972716, 23494011869, 23247377053, 23000062468, 22752157224, 22503560121, 22254264972, 22004265494,
  21753555242, 21502127653, 21249976042, 20997110698, 20743507451, 20489159171, 20234058533, 19978216082, 19721606130, 19464220877,
  19206071022, 18947129617, 18687445844, 18426972834, 18165682320, 17903565286, 17640612442, 17376814279, 17112181895, 16846684366,
  16580311397, 16313052433, 16044896580, 15775855134, 15505894065, 15235001501, 14963165236, 14690406995, 14416697610, 14141971678,
  13866269729, 13589565268, 13311821159, 13033063239, 12753231324, 12472360813, 12190377284, 11907301911, 11623105873, 11337768317,
  11051273301, 10763596517, 10474712451, 10184602169, 9893241995, 9600607386, 9306674571, 9011411191, 8714813156, 8416825078,
  8117415067, 7816549499, 7514192568, 7210306002, 6904849936, 6597780722, 6289052831, 5978616813, 5666431095, 5352423673,
  5036532591, 4718690641, 4398824097, 4076852033, 3752685748, 3426226356, 3097367905, 2765978823, 2431917549, 2095021212,
  1755099203, 1411927570, 1065232503, 714678642, 359838359, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel

private theorem h_init_eq : gsInitList180 1005 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 875 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 118777653 119698410 1000000 tailC_130_1024 875 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 823266428829 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    823266428829 * 920757 ^ 300 ≤ 15 * 1000000 ^ 300 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 15 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 1005, (runPrimalTours 1005 130 1024 300 (gsInitList180 1005)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 1005) (b := 130) (epsP := 1024) (s_sub_b := 875) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 118777653) (bp := 119698410) (p := 920757) (q := 1000000)
    (D := 1000000000) (A := 823266428829) (B := 15) (t := 300)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 1005 169 44000 1 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 836) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_ch0 : runPrimalTours 1005 170 44000 14 c169_out = c170_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 835) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_ch1 : runPrimalTours 1005 170 44000 8 c170_m0 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 835) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c170_all : runPrimalTours 1005 170 44000 22 c169_out = c170_out := by
  have ha0 : runPrimalTours 1005 170 44000 14 c169_out = c170_m0 := h_c170_ch0
  have ha1 : runPrimalTours 1005 170 44000 22 c169_out = c170_out :=
    (congrArg (fun t => runPrimalTours 1005 170 44000 t c169_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 1005 170 44000 14 8 c169_out).trans
        ((congrArg (runPrimalTours 1005 170 44000 8) ha0).trans h_c170_ch1))
  exact ha1

private theorem h_c171_all : runPrimalTours 1005 171 44000 4 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 834) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 1005 w14OuterCone c171_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) := by
  have hcone_eq : w14OuterCone = [⟨685, 172, 44000⟩, ⟨514, 172, 44000⟩, ⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 1005 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 (gsConeStepRaw 514 172 171 50593546 (gsConeStepRaw 685 172 171 50593546 c171_out)))) = 299588040 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 1005 W14_D_FIN W14_EPS_172 (runCone 1005 w14OuterCone c171_out) = 299588040 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 299588040 D24 (75434276 * 75434276) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 1005 w14OuterStages <= c171_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 1005 1005 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 1005 1005 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 1005, (gsSchedUQ24_180 1005 w14OuterStages).getD r 0 ≤ c171_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 1005 w14OuterStages = (runPrimalTours 1005 171 W14_EPS_172 4 (runPrimalTours 1005 170 W14_EPS_172 22 (runPrimalTours 1005 169 W14_EPS_172 1 (runPrimalTours 1005 130 W14_EPS_PRE 300 (gsInitList180 1005))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 1005 w14OuterStages = (runPrimalTours 1005 171 44000 4 (runPrimalTours 1005 170 44000 22 (runPrimalTours 1005 169 44000 1 (runPrimalTours 1005 130 1024 300 (gsInitList180 1005))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 1005, (runPrimalTours 1005 169 44000 1 (runPrimalTours 1005 130 1024 300 (gsInitList180 1005))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h_stage0_le r hr
  have h2 : ∀ r ≤ 1005, (runPrimalTours 1005 170 44000 22 (runPrimalTours 1005 169 44000 1 (runPrimalTours 1005 130 1024 300 (gsInitList180 1005)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h1 r hr
  intro r hr
  rw [h0, ← h_c171_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 1005 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 1005) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 1005) (le_refl 1005)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 1005) (le_refl 1005)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 299588040 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 1005 W14_D_FIN W14_EPS_172
            (runCone 1005 w14OuterCone (gsSchedUQ24_180 1005 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 1005 W14_D_FIN W14_EPS_172 (runCone 1005 w14OuterCone c171_out) := hmono_n
      _ = 299588040 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((299588040 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((75434276 * 75434276 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
