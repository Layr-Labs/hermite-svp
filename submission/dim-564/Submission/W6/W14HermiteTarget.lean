import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 564` Hermite Multiplier (`gamma = 1499139 / 10000 = 149.913900`)

Certifies the complete Wave-16 outer schedule (`130x100 -> 169x4 -> 170x3 -> 171x2 -> 172x22` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `168109740` (`gamma_exact = 149.913831 <= 149.913900`).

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
def W14_GAMMA_NUM : Nat := 1499139
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 100 W14_EPS_PRE
  , .primal 169 4 W14_EPS_172
  , .primal 170 3 W14_EPS_172
  , .primal 171 2 W14_EPS_172
  , .primal 172 22 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  [ ⟨343, 172, W14_EPS_172⟩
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
[0, 1422074944, 2839098112, 4251069504, 5657989120, 7059856960, 8456673024, 9848437312, 11235149824, 12616810560,
  13993419520, 15364976704, 16731482112, 18092935744, 19449337600, 20800687680, 22146985984, 23488232512, 24824427264, 26155570240,
  27481661440, 28802700864, 30118688512, 31429624384, 32735508480, 34036340800, 35332121344, 36622850112, 37908527104, 39189152320,
  40464725760, 41735247424, 43000717312, 44261135424, 45516501760, 46766816320, 48012079104, 49252290112, 50487449344, 51717556800,
  52942612480, 54162616384, 55377568512, 56587468864, 57792317440, 58992114240, 60186859264, 61376552512, 62561193984, 63740783680,
  64915321600, 66084807744, 67249242112, 68408624704, 69562955520, 70712234560, 71856461824, 72995637312, 74129761024, 75258832960,
  76382853120, 77501821504, 78615738112, 79724602944, 80828416000, 81927177280, 83020886784, 84109544512, 85193150464, 86271704640,
  87345207040, 88413657664, 89477056512, 90535403584, 91588698880, 92636942400, 93680134144, 94718274112, 95751362304, 96779398720,
  97802383360, 98820316224, 99833197312, 100841026624, 101843804160, 102841529920, 103834203904, 104821826112, 105804396544, 106781915200,
  107754382080, 108721797184, 109684160512, 110641472064, 111593731840, 112540939840, 113483096064, 114420200512, 115352253184, 116279254080,
  117201203200, 118118100544, 119029946112, 119936739904, 120838481920, 121735172160, 122626810624, 123513397312, 124394932224, 125271415360,
  126142846720, 127009226304, 127870554112, 128726830144, 129578054400, 130424226880, 131265347584, 132101416512, 132932433664, 133758399040,
  134579312640, 135395174464, 136205984512, 137011742784, 137812449280, 138608104000, 139398706944, 140184258112, 140964757504, 141740205120,
  142510600960, 143275945024, 144036237312, 144791477824, 145541666560, 146286803520, 147026888704, 147761922112, 148491903744, 149216833600,
  149936711680, 150651537984, 151361312512, 152066035264, 152765706240, 153460325440, 154149892864, 154834408512, 155513872384, 156188284480,
  156857644800, 157521953344, 158181210112, 158835415104, 159484568320, 160128669760, 160767719424, 161401717312, 162030663424, 162654557760,
  163273400320, 163887191104, 164495930112, 165099617344, 165698252800, 166291836480, 166880368384, 167463848512, 168042276864, 168615653440,
  169183978240, 169747251264, 170305472512, 170858641984, 171406759680, 171949825600, 172487839744, 173020802112, 173548712704, 174071571520,
  174589378560, 175102133824, 175609837312, 176112489024, 176610088960, 177102637120, 177590133504, 178072578112, 178549970944, 179022312000,
  179489601280, 179951838784, 180409024512, 180861158464, 181308240640, 181750271040, 182187249664, 182619176512, 183046051584, 183467874880,
  183884646400, 184296366144, 184703034112, 185104650304, 185501214720, 185892727360, 186279188224, 186660597312, 187036954624, 187408260160,
  187774513920, 188135715904, 188491866112, 188842964544, 189189011200, 189530006080, 189865949184, 190196840512, 190522680064, 190843467840,
  191159203840, 191469888064, 191775520512, 192076101184, 192371630080, 192662107200, 192947532544, 193227906112, 193503227904, 193773497920,
  194038716160, 194298882624, 194553997312, 194804060224, 195049071360, 195289030720, 195523938304, 195753794112, 195978598144, 196198350400,
  196413050880, 196622699584, 196827296512, 197026841664, 197221335040, 197410776640, 197595166464, 197774504512, 197948790784, 198118025280,
  198282208000, 198441338944, 198595418112, 198744445504, 198888421120, 199027344960, 199161217024, 199290037312, 199413805824, 199532522560,
  199646187520, 199754800704, 199858362112, 199956871744, 200050329600, 200138735680, 200222089984, 200300392512, 200373643264, 200441842240,
  200504989440, 200563084864, 200616128512, 200664120384, 200707060480, 200744948800, 200777785344, 200805570112, 200828303104, 200845984320,
  200858613760, 200866191424, 200868717312, 200866191424, 200858613760, 200845984320, 200828303104, 200805570112, 200777785344, 200744948800,
  200707060480, 200664120384, 200616128512, 200563084864, 200504989440, 200441842240, 200373643264, 200300392512, 200222089984, 200138735680,
  200050329600, 199956871744, 199858362112, 199754800704, 199646187520, 199532522560, 199413805824, 199290037312, 199161217024, 199027344960,
  198888421120, 198744445504, 198595418112, 198441338944, 198282208000, 198118025280, 197948790784, 197774504512, 197595166464, 197410776640,
  197221335040, 197026841664, 196827296512, 196622699584, 196413050880, 196198350400, 195978598144, 195753794112, 195523938304, 195289030720,
  195049071360, 194804060224, 194553997312, 194298882624, 194038716160, 193773497920, 193503227904, 193227906112, 192947532544, 192662107200,
  192371630080, 192076101184, 191775520512, 191469888064, 191159203840, 190843467840, 190522680064, 190196840512, 189865949184, 189530006080,
  189189011200, 188842964544, 188491866112, 188135715904, 187774513920, 187408260160, 187036954624, 186660597312, 186279188224, 185892727360,
  185501214720, 185104650304, 184703034112, 184296366144, 183884646400, 183467874880, 183046051584, 182619176512, 182187249664, 181750271040,
  181308240640, 180861158464, 180409024512, 179951838784, 179489601280, 179022312000, 178549970944, 178072578112, 177590133504, 177102637120,
  176610088960, 176112489024, 175609837312, 175102133824, 174589378560, 174071571520, 173548712704, 173020802112, 172487839744, 171949825600,
  171406759680, 170858641984, 170305472512, 169747251264, 169183978240, 168615653440, 168042276864, 167463848512, 166880368384, 166291836480,
  165698252800, 165099617344, 164495930112, 163887191104, 163273400320, 162654557760, 162030663424, 161401717312, 160767719424, 160128669760,
  159484568320, 158835415104, 158181210112, 157521953344, 156857644800, 156188284480, 155513872384, 154834408512, 154149892864, 153460325440,
  152765706240, 152066035264, 151361312512, 150651537984, 149936711680, 149216833600, 148491903744, 147761922112, 147026888704, 146286803520,
  145541666560, 144791477824, 144036237312, 143275945024, 142510600960, 141740205120, 140964757504, 140184258112, 139398706944, 138608104000,
  137812449280, 137011742784, 136205984512, 135395174464, 134579312640, 133758399040, 132932433664, 132101416512, 131265347584, 130424226880,
  129578054400, 128726830144, 127870554112, 127009226304, 126142846720, 125271415360, 124394932224, 123513397312, 122626810624, 121735172160,
  120838481920, 119936739904, 119029946112, 118118100544, 117201203200, 116279254080, 115352253184, 114420200512, 113483096064, 112540939840,
  111593731840, 110641472064, 109684160512, 108721797184, 107754382080, 106781915200, 105804396544, 104821826112, 103834203904, 102841529920,
  101843804160, 100841026624, 99833197312, 98820316224, 97802383360, 96779398720, 95751362304, 94718274112, 93680134144, 92636942400,
  91588698880, 90535403584, 89477056512, 88413657664, 87345207040, 86271704640, 85193150464, 84109544512, 83020886784, 81927177280,
  80828416000, 79724602944, 78615738112, 77501821504, 76382853120, 75258832960, 74129761024, 72995637312, 71856461824, 70712234560,
  69562955520, 68408624704, 67249242112, 66084807744, 64915321600, 63740783680, 62561193984, 61376552512, 60186859264, 58992114240,
  57792317440, 56587468864, 55377568512, 54162616384, 52942612480, 51717556800, 50487449344, 49252290112, 48012079104, 46766816320,
  45516501760, 44261135424, 43000717312, 41735247424, 40464725760, 39189152320, 37908527104, 36622850112, 35332121344, 34036340800,
  32735508480, 31429624384, 30118688512, 28802700864, 27481661440, 26155570240, 24824427264, 23488232512, 22146985984, 20800687680,
  19449337600, 18092935744, 16731482112, 15364976704, 13993419520, 12616810560, 11235149824, 9848437312, 8456673024, 7059856960,
  5657989120, 4251069504, 2839098112, 1422074944, 0]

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
[0, 203550379, 406381241, 608492592, 809884438, 1010556786, 1210509643, 1409743015, 1608256909, 1806051333,
  2003126294, 2199481800, 2395117858, 2590034476, 2784231663, 2977709426, 3170467773, 3362506712, 3553826252, 3744426400,
  3934307165, 4123468554, 4311910575, 4499633237, 4686636546, 4872920510, 5058485136, 5243330431, 5427456402, 5610863055,
  5793550396, 5975518430, 6156767162, 6337296596, 6517106736, 6696197585, 6874569146, 7052221420, 7229154408, 7405368111,
  7580862527, 7755637654, 7929693488, 8103030026, 8275647262, 8447545188, 8618723796, 8789183075, 8958923014, 9127943599,
  9296244815, 9463826645, 9630689072, 9796832077, 9962255641, 10126959743, 10290944363, 10454209479, 10616755069, 10778581111,
  10939687583, 11100074462, 11259741726, 11418689353, 11576917320, 11734425605, 11891214187, 12047283045, 12202632158, 12357261506,
  12511171069, 12664360830, 12816830770, 12968580872, 13119611121, 13269921501, 13419511998, 13568382600, 13716533294, 13863964070,
  14010674918, 14156665830, 14301936799, 14446487819, 14590318886, 14733429997, 14875821150, 15017492345, 15158443582, 15298674865,
  15438186197, 15576977584, 15715049033, 15852400553, 15989032154, 16124943848, 16260135648, 16394607569, 16528359626, 16661391838,
  16793704223, 16925296802, 17056169597, 17186322631, 17315755928, 17444469515, 17572463418, 17699737666, 17826292288, 17952127315,
  18077242779, 18201638712, 18325315147, 18448272119, 18570509663, 18692027816, 18812826614, 18932906095, 19052266297, 19170907258,
  19288829018, 19406031615, 19522515090, 19638279482, 19753324831, 19867651177, 19981258560, 20094147020, 20206316596, 20317767327,
  20428499251, 20538512406, 20647806829, 20756382557, 20864239624, 20971378065, 21077797912, 21183499198, 21288481952, 21392746202,
  21496291975, 21599119296, 21701228187, 21802618668, 21903290756, 22003244467, 22102479813, 22200996803, 22298795444, 22395875737,
  22492237682, 22587881274, 22682806504, 22777013358, 22870501819, 22963271864, 23055323466, 23146656591, 23237271200, 23327167249,
  23416344687, 23504803456, 23592543491, 23679564719, 23765867061, 23851450429, 23936314725, 24020459844, 24103885669, 24186592074,
  24268578922, 24349846064, 24430393338, 24510220570, 24589327571, 24667714138, 24745380050, 24822325068, 24898548972, 24974051561,
  25048832650, 25122892070, 25196229669, 25268845310, 25340738877, 25411910265, 25482359383, 25552086155, 25621090519, 25689372426,
  25756931841, 25823768742, 25889883119, 25955274973, 26019944319, 26083891182, 26147115597, 26209617611, 26271397281, 26332454674,
  26392789865, 26452402939, 26511293990, 26569463121, 26626910440, 26683636066, 26739640123, 26794922743, 26849484064, 26903324231,
  26956443395, 27008841711, 27060519340, 27111476448, 27161713205, 27211229785, 27260026367, 27308103132, 27355460269, 27402097981,
  27448016470, 27493215942, 27537696602, 27581458656, 27624502310, 27666827770, 27708435242, 27749324935, 27789497057, 27828951814,
  27867689409, 27905710043, 27943013914, 27979601216, 28015472141, 28050626877, 28085065606, 28118788506, 28151795751, 28184087509,
  28215663942, 28246525206, 28276671451, 28306102823, 28334819461, 28362821497, 28390109053, 28416682242, 28442541168, 28467685927,
  28492116603, 28515833271, 28538835994, 28561124823, 28582699798, 28603560947, 28623708284, 28643141810, 28661861513, 28679867368,
  28697159331, 28713737345, 28729601335, 28744751210, 28759186861, 28772908161, 28785914965, 28798207106, 28809784398, 28820646634,
  28830793585, 28840225000, 28848940603, 28856940093, 28864223146, 28870789409, 28876638502, 28881770018, 28886183518, 28889878535,
  28892854568, 28895111083, 28896647511, 28897463246, 28897557644, 28896930019, 28895579645, 28893505750, 28890707518, 28887184083,
  28882934528, 28877957882, 28872253117, 28865819143, 28858654807, 28850758886, 28842130085, 28832767029, 28822668258, 28811832222,
  28800257269, 28787941638, 28774883448, 28761080682, 28746531170, 28731232568, 28715182321, 28698382553, 28680835431, 28662543003,
  28643507155, 28623729821, 28603212896, 28581958959, 28559969228, 28537245530, 28513789654, 28489603352, 28464688339, 28439046292,
  28412678852, 28385587621, 28357774118, 28329239872, 28299986373, 28270015073, 28239327387, 28207924692, 28175808279, 28142979449,
  28109439464, 28075189548, 28040230887, 28004564578, 27968191729, 27931113410, 27893330650, 27854844439, 27815655728, 27775765427,
  27735174407, 27693883444, 27651893328, 27609204808, 27565818591, 27521735343, 27476955688, 27431480882, 27385312699, 27338451504,
  27290897732, 27242651660, 27193713519, 27144083615, 27093762089, 27042749036, 26991045237, 26938650687, 26885565334, 26831789078,
  26777321771, 26722163215, 26666313162, 26609771446, 26552537715, 26494611567, 26435992545, 26376680278, 26316674199, 26255973686,
  26194578205, 26132487017, 26069699769, 26006215750, 25942034036, 25877153641, 25811573516, 25745292547, 25678309714, 25610623766,
  25542233384, 25473137177, 25403333681, 25332821531, 25261599111, 25189664726, 25117016599, 25043653135, 24969572528, 24894772481,
  24819251028, 24743006014, 24666035015, 24588335824, 24509905789, 24430742552, 24350843198, 24270205000, 24188825029, 24106700220,
  24023827407, 23940203264, 23855824293, 23770686877, 23684787247, 23598121473, 23510685474, 23422474950, 23333485605, 23243712749,
  23153151484, 23061796691, 22969643016, 22876684853, 22782916331, 22688331291, 22592923272, 22496685482, 22399610863, 22301691858,
  22202920494, 22103288343, 22002786475, 21901405411, 21799135062, 21695964659, 21591882705, 21486876782, 21380933484, 21274038260,
  21166175213, 21057326858, 20947473752, 20836594052, 20724662848, 20611650442, 20498162388, 20384206608, 20269769723, 20154832748,
  20039403626, 19923479475, 19807150991, 19690243873, 19572838407, 19454931582, 19336520344, 19217601599, 19098172208, 18978228990,
  18857768718, 18736782218, 18615272076, 18493234925, 18370667347, 18247565876, 18123926991, 17999740931, 17875010268, 17749731320,
  17623900362, 17497513586, 17370560670, 17243044173, 17114960131, 16986304488, 16857073136, 16727261900, 16596866537, 16465882730,
  16334299165, 16202118315, 16069335643, 15935946529, 15801946273, 15667330094, 15532180898, 15396567063, 15260307250, 15123411072,
  14985858250, 14847643284, 14708775961, 14569235193, 14429015186, 14288205058, 14146703615, 14004504677, 13861601968, 13717989051,
  13573659370, 13428606247, 13282839980, 13136336407, 12989088406, 12841088661, 12692347726, 12542839922, 12392557458, 12241511043,
  12089673739, 11937094739, 11783727184, 11629542819, 11474532638, 11318687363, 11161997498, 11004474153, 10846086416, 10686824007,
  10526676384, 10365632668, 10203704170, 10040856875, 9877078928, 9712358140, 9546716253, 9380124117, 9212516349, 9043933497,
  8874349089, 8703726009, 8532090118, 8359381255, 8185634844, 8010776489, 7834827392, 7657758761, 7479549773, 7300184519,
  7119638725, 6937886913, 6754910187, 6570684912, 6385186589, 6198391492, 6010267312, 5820810011, 5629964259, 5437698228,
  5243978358, 5048768916, 4852031707, 4653726952, 4453811095, 4252238711, 4048960461, 3843934899, 3637090161, 3428364448,
  3217690733, 3004995493, 2790198039, 2573209945, 2353932651, 2132260595, 1908062683, 1681197951, 1451504295, 1218792131,
  982838937, 743373053, 500062700, 252487413, 0]

private def eVec130 : List Nat :=
[0, 7940238, 15858366, 23754187, 31627504, 39478123, 47305849, 55110492, 62891858, 70649760,
  78384008, 86094415, 93780795, 101442964, 109080739, 116693937, 124282377, 131845882, 139384271, 146897369,
  154384999, 161846989, 169283164, 176693354, 184077388, 191435097, 198766313, 206070870, 213348603, 220599349,
  227822944, 235019227, 242188040, 249329223, 256442618, 263528071, 270585427, 277614532, 284615234, 291587382,
  298530828, 305445423, 312331020, 319187473, 326014640, 332812376, 339580541, 346318993, 353027594, 359706207,
  366354694, 372972922, 379560755, 386118063, 392644713, 399140576, 405605523, 412039429, 418442167, 424813612,
  431153643, 437462138, 443738975, 449984038, 456197208, 462378370, 468527409, 474644212, 480728667, 486780664,
  492800093, 498786849, 504740824, 510661914, 516550015, 522405026, 528226847, 534015378, 539770521, 545492181,
  551180263, 556834674, 562455321, 568042114, 573594964, 579113783, 584598485, 590048986, 595465201, 600847048,
  606194448, 611507320, 616785588, 622029173, 627238003, 632412001, 637551098, 642655221, 647724301, 652758269,
  657757060, 662720608, 667648848, 672541719, 677399158, 682221106, 687007505, 691758296, 696473424, 701152835,
  705796476, 710404293, 714976238, 719512259, 724012311, 728476345, 732904317, 737296182, 741651899, 745971424,
  750254719, 754501743, 758712460, 762886834, 767024828, 771126409, 775191545, 779220204, 783212356, 787167971,
  791087023, 794969485, 798815331, 802624537, 806397081, 810132940, 813832095, 817494525, 821120213, 824709141,
  828261295, 831776657, 835255217, 838696960, 842101875, 845469953, 848801184, 852095560, 855353074, 858573721,
  861757495, 864904393, 868014413, 871087552, 874123811, 877123190, 880085691, 883011315, 885900068, 888751953,
  891566976, 894345144, 897086465, 899790947, 902458601, 905089435, 907683463, 910240697, 912761150, 915244837,
  917691773, 920101974, 922475458, 924812243, 927112348, 929375793, 931602598, 933792786, 935946380, 938063405,
  940143889, 942187860, 944195350, 946166389, 948101013, 949999257, 951861158, 953686755, 955476089, 957229200,
  958946133, 960626932, 962271644, 963880316, 965452998, 966989740, 968490593, 969955612, 971384850, 972778363,
  974136208, 975458445, 976745131, 977996328, 979212097, 980392502, 981537607, 982647476, 983722177, 984761776,
  985766343, 986735945, 987670655, 988570543, 989435681, 990266144, 991062005, 991823339, 992550223, 993242734,
  993900948, 994524946, 995114806, 995670609, 996192436, 996680368, 997134488, 997554879, 997941626, 998294813,
  998614526, 998900850, 999153872, 999373680, 999560362, 999714007, 999834702, 999922540, 999977608, 1000000000,
  999989806, 999947117, 999872028, 999764629, 999625016, 999453282, 999249521, 999013829, 998746300, 998447030,
  998116116, 997753654, 997359741, 996934474, 996477951, 995990270, 995471529, 994921827, 994341263, 993729936,
  993087946, 992415392, 991712376, 990978997, 990215356, 989421554, 988597693, 987743873, 986860196, 985946764,
  985003680, 984031045, 983028961, 981997533, 980936861, 979847049, 978728201, 977580419, 976403806, 975198467,
  973964504, 972702021, 971411123, 970091912, 968744494, 967368971, 965965448, 964534029, 963074819, 961587921,
  960073441, 958531481, 956962147, 955365543, 953741773, 952090942, 950413154, 948708513, 946977125, 945219092,
  943434521, 941623514, 939786176, 937922612, 936032925, 934117220, 932175601, 930208267, 928215416, 926197244,
  924153946, 922085716, 919992744, 917875222, 915733338, 913567280, 911377234, 909163384, 906925913, 904665002,
  902380834, 900073585, 897743434, 895390557, 893015128, 890617322, 888197310, 885755263, 883291351, 880805741,
  878298601, 875770097, 873220392, 870649650, 868058033, 865445700, 862812812, 860159527, 857486001, 854792391,
  852078850, 849345532, 846592590, 843820173, 841028432, 838217516, 835387572, 832538747, 829671185, 826785031,
  823880427, 820957517, 818016440, 815057336, 812080344, 809085602, 806073246, 803043412, 799996233, 796931844,
  793850377, 790751963, 787636733, 784504816, 781356340, 778191432, 775010220, 771812828, 768599381, 765370003,
  762124815, 758863940, 755587499, 752295610, 748988394, 745665967, 742328447, 738975949, 735608590, 732226483,
  728829742, 725418480, 721992807, 718552836, 715098675, 711630435, 708148223, 704652146, 701142313, 697618827,
  694081795, 690531321, 686967508, 683390458, 679800273, 676197055, 672580904, 668951919, 665310199, 661655841,
  657988944, 654309603, 650617914, 646913973, 643197873, 639469709, 635729572, 631977554, 628213749, 624438245,
  620651133, 616852502, 613042442, 609221039, 605388381, 601544555, 597689646, 593823740, 589946921, 586059274,
  582160881, 578251826, 574332190, 570402054, 566461500, 562510608, 558549456, 554578125, 550596692, 546605235,
  542603831, 538592557, 534571489, 530540701, 526500269, 522450267, 518400265, 514350263, 510300261, 506250259,
  502200257, 498150255, 494100253, 490050251, 486000249, 481950247, 477900245, 473850243, 469800241, 465750239,
  461700237, 457650235, 453600233, 449550231, 445500229, 441450227, 437400225, 433350223, 429300221, 425250219,
  421200217, 417150215, 413100213, 409050211, 405000209, 400950207, 396900205, 392850203, 388800201, 384750199,
  380700197, 376650195, 372600193, 368550191, 364500189, 360450187, 356400185, 352350183, 348300181, 344250179,
  340200177, 336150175, 332100173, 328050171, 324000169, 319950167, 315900165, 311850163, 307800161, 303750159,
  299700157, 295650155, 291600153, 287550151, 283500149, 279450147, 275400145, 271350143, 267300141, 263250139,
  259200137, 255150135, 251100133, 247050131, 243000129, 238950127, 234900125, 230850123, 226800121, 222750119,
  218700117, 214650115, 210600113, 206550111, 202500109, 198450107, 194400105, 190350103, 186300101, 182250099,
  178200097, 174150095, 170100093, 166050091, 162000089, 157950087, 153900085, 149850083, 145800081, 141750079,
  137700077, 133650075, 129600073, 125550071, 121500069, 117450067, 113400065, 109350063, 105300061, 101250059,
  97200057, 93150055, 89100053, 85050051, 81000049, 76950047, 72900045, 68850043, 64800041, 60750039,
  56700037, 52650035, 48600033, 44550031, 40500029, 36450027, 32400024, 28350021, 24300018, 20250015,
  16200012, 12150009, 8100006, 4050003, 0]

private def u130 : List Nat :=
[0, 203550380, 406381242, 608492593, 809884439, 1010556787, 1210509644, 1409743016, 1608256910, 1806051334,
  2003126295, 2199481801, 2395117859, 2590034477, 2784231664, 2977709427, 3170467774, 3362506713, 3553826253, 3744426401,
  3934307166, 4123468555, 4311910576, 4499633238, 4686636547, 4872920511, 5058485137, 5243330432, 5427456403, 5610863056,
  5793550397, 5975518431, 6156767163, 6337296597, 6517106737, 6696197586, 6874569147, 7052221421, 7229154409, 7405368112,
  7580862528, 7755637655, 7929693489, 8103030027, 8275647263, 8447545189, 8618723797, 8789183076, 8958923015, 9127943600,
  9296244816, 9463826646, 9630689073, 9796832078, 9962255642, 10126959744, 10290944364, 10454209480, 10616755070, 10778581112,
  10939687584, 11100074463, 11259741727, 11418689354, 11576917321, 11734425606, 11891214188, 12047283046, 12202632159, 12357261507,
  12511171070, 12664360831, 12816830771, 12968580873, 13119611122, 13269921502, 13419511999, 13568382601, 13716533295, 13863964071,
  14010674919, 14156665831, 14301936800, 14446487820, 14590318887, 14733429998, 14875821151, 15017492346, 15158443583, 15298674866,
  15438186198, 15576977585, 15715049034, 15852400554, 15989032155, 16124943849, 16260135649, 16394607570, 16528359627, 16661391839,
  16793704224, 16925296803, 17056169598, 17186322632, 17315755929, 17444469516, 17572463419, 17699737667, 17826292289, 17952127316,
  18077242780, 18201638713, 18325315148, 18448272120, 18570509664, 18692027817, 18812826615, 18932906096, 19052266298, 19170907259,
  19288829019, 19406031616, 19522515091, 19638279483, 19753324832, 19867651178, 19981258561, 20094147021, 20206316597, 20317767328,
  20428499252, 20538512407, 20647806830, 20756382558, 20864239625, 20971378066, 21077797913, 21183499199, 21288481953, 21392746203,
  21496291976, 21599119297, 21701228188, 21802618669, 21903290757, 22003244468, 22102479814, 22200996804, 22298795445, 22395875738,
  22492237683, 22587881275, 22682806505, 22777013359, 22870501820, 22963271865, 23055323467, 23146656592, 23237271201, 23327167250,
  23416344688, 23504803457, 23592543492, 23679564720, 23765867062, 23851450430, 23936314726, 24020459845, 24103885670, 24186592075,
  24268578923, 24349846065, 24430393339, 24510220571, 24589327572, 24667714139, 24745380051, 24822325069, 24898548973, 24974051562,
  25048832651, 25122892071, 25196229670, 25268845311, 25340738878, 25411910266, 25482359384, 25552086156, 25621090520, 25689372427,
  25756931842, 25823768743, 25889883120, 25955274974, 26019944320, 26083891183, 26147115598, 26209617612, 26271397282, 26332454675,
  26392789866, 26452402940, 26511293991, 26569463122, 26626910441, 26683636067, 26739640124, 26794922744, 26849484065, 26903324232,
  26956443396, 27008841712, 27060519341, 27111476449, 27161713206, 27211229786, 27260026368, 27308103133, 27355460270, 27402097982,
  27448016471, 27493215943, 27537696603, 27581458657, 27624502311, 27666827771, 27708435243, 27749324936, 27789497058, 27828951815,
  27867689410, 27905710044, 27943013915, 27979601217, 28015472142, 28050626878, 28085065607, 28118788507, 28151795752, 28184087510,
  28215663943, 28246525207, 28276671452, 28306102824, 28334819462, 28362821498, 28390109054, 28416682243, 28442541169, 28467685928,
  28492116604, 28515833272, 28538835995, 28561124824, 28582699799, 28603560948, 28623708285, 28643141811, 28661861514, 28679867369,
  28697159332, 28713737346, 28729601336, 28744751211, 28759186862, 28772908162, 28785914966, 28798207107, 28809784399, 28820646635,
  28830793586, 28840225001, 28848940604, 28856940094, 28864223147, 28870789410, 28876638503, 28881770019, 28886183519, 28889878536,
  28892854569, 28895111084, 28896647512, 28897463247, 28897557645, 28896930020, 28895579646, 28893505751, 28890707519, 28887184084,
  28882934529, 28877957883, 28872253118, 28865819144, 28858654808, 28850758887, 28842130086, 28832767030, 28822668259, 28811832223,
  28800257270, 28787941639, 28774883449, 28761080683, 28746531171, 28731232569, 28715182322, 28698382554, 28680835432, 28662543004,
  28643507156, 28623729822, 28603212897, 28581958960, 28559969229, 28537245531, 28513789655, 28489603353, 28464688340, 28439046293,
  28412678853, 28385587622, 28357774119, 28329239873, 28299986374, 28270015074, 28239327388, 28207924693, 28175808280, 28142979450,
  28109439465, 28075189549, 28040230888, 28004564579, 27968191730, 27931113411, 27893330651, 27854844440, 27815655729, 27775765428,
  27735174408, 27693883445, 27651893329, 27609204809, 27565818592, 27521735344, 27476955689, 27431480883, 27385312700, 27338451505,
  27290897733, 27242651661, 27193713520, 27144083616, 27093762090, 27042749037, 26991045238, 26938650688, 26885565335, 26831789079,
  26777321772, 26722163216, 26666313163, 26609771447, 26552537716, 26494611568, 26435992546, 26376680279, 26316674200, 26255973687,
  26194578206, 26132487018, 26069699770, 26006215751, 25942034037, 25877153642, 25811573517, 25745292548, 25678309715, 25610623767,
  25542233385, 25473137178, 25403333682, 25332821532, 25261599112, 25189664727, 25117016600, 25043653136, 24969572529, 24894772482,
  24819251029, 24743006015, 24666035016, 24588335825, 24509905790, 24430742553, 24350843199, 24270205001, 24188825030, 24106700221,
  24023827408, 23940203265, 23855824294, 23770686878, 23684787248, 23598121474, 23510685475, 23422474951, 23333485606, 23243712750,
  23153151485, 23061796692, 22969643017, 22876684854, 22782916332, 22688331292, 22592923273, 22496685483, 22399610864, 22301691859,
  22202920495, 22103288344, 22002786476, 21901405412, 21799135063, 21695964660, 21591882706, 21486876783, 21380933485, 21274038261,
  21166175214, 21057326859, 20947473753, 20836594053, 20724662849, 20611650443, 20498162389, 20384206609, 20269769724, 20154832749,
  20039403627, 19923479476, 19807150992, 19690243874, 19572838408, 19454931583, 19336520345, 19217601600, 19098172209, 18978228991,
  18857768719, 18736782219, 18615272077, 18493234926, 18370667348, 18247565877, 18123926992, 17999740932, 17875010269, 17749731321,
  17623900363, 17497513587, 17370560671, 17243044174, 17114960132, 16986304489, 16857073137, 16727261901, 16596866538, 16465882731,
  16334299166, 16202118316, 16069335644, 15935946530, 15801946274, 15667330095, 15532180899, 15396567064, 15260307251, 15123411073,
  14985858251, 14847643285, 14708775962, 14569235194, 14429015187, 14288205059, 14146703616, 14004504678, 13861601969, 13717989052,
  13573659371, 13428606248, 13282839981, 13136336408, 12989088407, 12841088662, 12692347727, 12542839923, 12392557459, 12241511044,
  12089673740, 11937094740, 11783727185, 11629542820, 11474532639, 11318687364, 11161997499, 11004474154, 10846086417, 10686824008,
  10526676385, 10365632669, 10203704171, 10040856876, 9877078929, 9712358141, 9546716254, 9380124118, 9212516350, 9043933498,
  8874349090, 8703726010, 8532090119, 8359381256, 8185634845, 8010776490, 7834827393, 7657758762, 7479549774, 7300184520,
  7119638726, 6937886914, 6754910188, 6570684913, 6385186590, 6198391493, 6010267313, 5820810012, 5629964260, 5437698229,
  5243978359, 5048768917, 4852031708, 4653726953, 4453811096, 4252238712, 4048960462, 3843934900, 3637090162, 3428364449,
  3217690734, 3004995494, 2790198040, 2573209946, 2353932652, 2132260596, 1908062684, 1681197952, 1451504296, 1218792132,
  982838938, 743373054, 500062701, 252487414, 0]

private def c169_out : List Nat :=
[0, 177887763, 355149455, 531784937, 707794070, 883176718, 1057932743, 1232062010, 1405564384, 1578439730,
  1750687914, 1922308803, 2093302264, 2263668165, 2433406373, 2602516757, 2770999185, 2938853526, 3106079648, 3272677419,
  3438646708, 3603987383, 3768699312, 3932782363, 4096236402, 4259061297, 4421256913, 4582823116, 4743759771, 4904066741,
  5063743889, 5222791076, 5381208162, 5538995007, 5696151468, 5852677401, 6008572661, 6163837099, 6318470567, 6472472912,
  6625843981, 6778583617, 6930691661, 7082167952, 7233012325, 7383224612, 7532804642, 7681752241, 7830067230, 7977749427,
  8124798644, 8271214691, 8416997372, 8562146486, 8706661826, 8850543179, 8993790327, 9136403044, 9278381097, 9419724246,
  9560432241, 9700504845, 9839941834, 9978742997, 10116908136, 10254437062, 10391329597, 10527585573, 10663204832, 10798187227,
  10932532620, 11066240882, 11199311894, 11331745547, 11463541739, 11594700378, 11725221381, 11855104673, 11984350187, 12112957864,
  12240927654, 12368259514, 12494953408, 12621009309, 12746427196, 12871207057, 12995348887, 13118852688, 13241718467, 13363946238,
  13485536023, 13606487848, 13726801746, 13846477756, 13965515921, 14083916292, 14201678923, 14318803875, 14435291213, 14551141007,
  14666353332, 14780928268, 14894865899, 15008166314, 15120829606, 15232855870, 15344245210, 15454997730, 15565113538, 15674592744,
  15783435464, 15891641814, 15999211916, 16106145892, 16212443869, 16318105976, 16423132343, 16527523103, 16631278392, 16734398346,
  16836883105, 16938732809, 17039947600, 17140527622, 17240473018, 17339783934, 17438460517, 17536502913, 17633911269, 17730685734,
  17826826456, 17922333582, 18017207262, 18111447643, 18205054873, 18298029098, 18390370465, 18482079120, 18573155207, 18663598869,
  18753410252, 18842589505, 18931136775, 19019052207, 19106335943, 19192988124, 19279008886, 19364398364, 19449156689, 19533283992,
  19616780400, 19699646036, 19781881020, 19863485466, 19944459485, 20024803184, 20104516664, 20183600022, 20262053350, 20339876735,
  20417070258, 20493633994, 20569568014, 20644872381, 20719547153, 20793592384, 20867008120, 20939794401, 21011951259, 21083478720,
  21154376800, 21224645508, 21294284846, 21363294806, 21431675373, 21499426520, 21566548213, 21633040409, 21698903053, 21764136081,
  21828739420, 21892712985, 21956056679, 22018770394, 22080854011, 22142307398, 22203130410, 22263322889, 22322884665, 22381815552,
  22440115351, 22497783847, 22554820811, 22611225998, 22666999147, 22722139978, 22776648196, 22830523486, 22883765515, 22936373931,
  22988348361, 23039688412, 23090393670, 23140463698, 23189898035, 23238696195, 23286857668, 23334381916, 23381268374, 23427516447,
  23473125511, 23518094909, 23562423951, 23606111912, 23649158029, 23691561500, 23733321481, 23774437084, 23814907373, 23854731363,
  23893908013, 23932436225, 23970314836, 24007542614, 24044118251, 24080040354, 24115307434, 24149917891, 24183869994, 24217165333,
  24249805844, 24281793612, 24313130150, 24343816954, 24373855472, 24403247160, 24431993453, 24460095768, 24487555501, 24514374003,
  24540552631, 24566092723, 24590995597, 24615262551, 24638894838, 24661893662, 24684260264, 24705995918, 24727101770, 24747578918,
  24767428550, 24786651809, 24805249844, 24823223926, 24840575108, 24857304393, 24873412793, 24888901359, 24903771063, 24918022856,
  24931657670, 24944676416, 24957079986, 24968869280, 24980045179, 24990608512, 25000560089, 25009900728, 25018631228, 25026752429,
  25034265089, 25041169846, 25047467384, 25053158365, 25058243983, 25062724394, 25066600229, 25069872096, 25072540581, 25074606251,
  25076069648, 25076931293, 25077191686, 25076851268, 25075910493, 25074369794, 25072229579, 25069490234, 25066152122, 25062215546,
  25057680822, 25052548243, 25046818078, 25040490571, 25033565905, 25026044276, 25017925855, 25009210789, 24999899199, 24989991181,
  24979486806, 24968386117, 24956689091, 24944395721, 24931505970, 24918019777, 24903937052, 24889257677, 24873982026, 24858110875,
  24841643922, 24824580925, 24806921521, 24788665319, 24769811987, 24750361071, 24730312084, 24709665069, 24688419472, 24666574704,
  24644130143, 24621085132, 24597438980, 24573190959, 24548340408, 24522886525, 24496828472, 24470165372, 24442896416, 24415020648,
  24386537070, 24357444755, 24327742621, 24297429884, 24266505486, 24234968210, 24202816791, 24170049918, 24136666231, 24102664443,
  24068043093, 24032800666, 23996935595, 23960446257, 23923331106, 23885588403, 23847216350, 23808213086, 23768576892, 23728305884,
  23687397803, 23645850644, 23603662257, 23560830284, 23517352534, 23473226473, 23428449792, 23383019755, 23336933767, 23290189079,
  23242782834, 23194712097, 23145973807, 23096564771, 23046481702, 22995721193, 22944279711, 22892153604, 22839339049, 22785832223,
  22731628997, 22676725078, 22621116000, 22564797110, 22507763557, 22450010283, 22391532002, 22332323189, 22272378059, 22211690616,
  22150254473, 22088062914, 22025108865, 21961384859, 21896882993, 21831594885, 21765511620, 21698623707, 21630920933, 21562392308,
  21493025943, 21422808892, 21351726960, 21279764416, 21206903637, 21133124575, 21058403089, 20983292062, 20907851333, 20832108148,
  20755968086, 20679429343, 20602485832, 20525139977, 20447389919, 20369233778, 20290669653, 20211691237, 20132300981, 20052496924,
  19972277085, 19891639462, 19810577509, 19729084597, 19647167768, 19564834149, 19482063129, 19398847849, 19315204856, 19231127259,
  19146617597, 19061697559, 18976331370, 18890511886, 18804241599, 18717527936, 18630358692, 18542731437, 18454643703, 18366093012,
  18277076844, 18187597754, 18097653192, 18007235405, 17916341737, 17824974776, 17733131833, 17640820829, 17548028381, 17454735503,
  17360950133, 17266669388, 17171983961, 17076719548, 16980956432, 16884691598, 16787921991, 16690644512, 16592856020, 16494553330,
  16395733213, 16296386490, 16196515746, 16096117609, 15995188658, 15893725423, 15791724380, 15689175763, 15586082142, 15482439831,
  15378245101, 15273494139, 15168176620, 15062295099, 14955845607, 14848824084, 14741226418, 14633048430, 14524285871, 14414934421,
  14304982761, 14194433359, 14083281672, 13971523076, 13859152866, 13746166255, 13632646144, 13518660906, 13404029197, 13288760623,
  13172834899, 13056246519, 12939005265, 12821090041, 12702495048, 12583309396, 12463431886, 12342856330, 12221576445, 12099585786,
  11976877790, 11853445772, 11729300021, 11604416367, 11478787679, 11352406633, 11225283775, 11097393416, 10968727756, 10839297494,
  10709075682, 10578111502, 10446358085, 10313787164, 10180389722, 10046156470, 9911077900, 9775165109, 9638387173, 9500733797,
  9362194426, 9222758166, 9082436312, 8941194836, 8799021865, 8655905193, 8511866545, 8366876752, 8220870413, 8073888056,
  7925903188, 7776878672, 7626840345, 7475728023, 7323577105, 7170313169, 7015957389, 6860480944, 6703862981, 6546087557,
  6387130365, 6226965892, 6065575202, 5902934620, 5739019604, 5573806382, 5407262594, 5239384151, 5070115666, 4899425248,
  4727279273, 4553641935, 4378474962, 4201738488, 4023388866, 3843380568, 3661664143, 3478198018, 3292910189, 3105738700,
  2916616343, 2725469392, 2532216921, 2336770229, 2139030429, 1938891571, 1736222082, 1530880400, 1322703655, 1111501239,
  897049199, 679073725, 457239457, 231118767, 0]

private def c170_out : List Nat :=
[0, 171658081, 342712258, 513162507, 683008805, 852251128, 1020889453, 1188923756, 1356354012, 1523180196,
  1689402282, 1855020244, 2020034055, 2184443687, 2348249111, 2511450298, 2674047217, 2836039837, 2997428125, 3158212047,
  3318391568, 3477966652, 3636937260, 3795303353, 3953064890, 4110221828, 4266774122, 4422721725, 4578064589, 4732802663,
  4886935894, 5040464226, 5193387601, 5345705959, 5497419237, 5648527369, 5799030286, 5948927915, 6098220181, 6246907005,
  6394988304, 6542463992, 6689333979, 6835598170, 6981256466, 7126308764, 7270754955, 7414594926, 7557828558, 7700455727,
  7842476302, 7983890147, 8124697118, 8264897066, 8404489832, 8543475251, 8681853148, 8819623339, 8956785651, 9093339919,
  9229285990, 9364623724, 9499352990, 9633473664, 9766985633, 9899888791, 10032183040, 10163868291, 10294944463, 10425411483,
  10555269284, 10684517808, 10813157005, 10941186830, 11068607247, 11195418226, 11321619743, 11447211782, 11572194332, 11696567389,
  11820330955, 11943485038, 12066029651, 12187964815, 12309290557, 12430006907, 12550113902, 12669611583, 12788499997, 12906779195,
  13024449233, 13141510171, 13257962073, 13373805007, 13489039047, 13603664269, 13717680753, 13831088584, 13943887849, 14056078640,
  14167661052, 14278635182, 14389001130, 14498759000, 14607908900, 14716450939, 14824385228, 14931711881, 15038431013, 15144542742,
  15250047188, 15354944472, 15459234718, 15562918050, 15665994595, 15768464479, 15870327831, 15971584781, 16072235458, 16172279993,
  16271718518, 16370551164, 16468778064, 16566399350, 16663415153, 16759825606, 16855630841, 16950830988, 17045426179, 17139416543,
  17232802210, 17325583308, 17417759964, 17509332303, 17600300450, 17690664527, 17780424656, 17869580956, 17958133546, 18046082551,
  18133428091, 18220170284, 18306309245, 18391845085, 18476777913, 18561107833, 18644834946, 18727959352, 18810481147, 18892400422,
  18973717264, 19054431755, 19134543972, 19214053987, 19292961867, 19371267674, 19448971464, 19526073287, 19602573188, 19678471205,
  19753767370, 19828461710, 19902554244, 19976044985, 20048933941, 20121221112, 20192906491, 20263990061, 20334471798, 20404351670,
  20473629637, 20542305649, 20610379647, 20677851563, 20744721319, 20810988828, 20876653992, 20941716703, 21006176842, 21070034280,
  21133288876, 21195940477, 21257988917, 21319434019, 21380275592, 21440513431, 21500147320, 21559177027, 21617602305, 21675422893,
  21732638515, 21789248878, 21845253672, 21900652572, 21955445233, 22009631294, 22063210373, 22116182070, 22168545964, 22220301614,
  22271448557, 22321986308, 22371914357, 22421232171, 22469939190, 22518034828, 22565518472, 22612389479, 22658647176, 22704290858,
  22749319788, 22793733192, 22837530259, 22880710141, 22923271945, 22965214737, 23006537534, 23047239305, 23087318963, 23126775363,
  23165607298, 23203813492, 23241392592, 23278343162, 23314663670, 23350352476, 23385407808, 23419831112, 23453623813, 23486787682,
  23519324639, 23551236036, 23582523209, 23613187448, 23643230050, 23672652295, 23701455444, 23729640738, 23757209374, 23784162557,
  23810501474, 23836227292, 23861341160, 23885844182, 23909737415, 23933021954, 23955698927, 23977769335, 23999234132, 24020094365,
  24040351034, 24060005148, 24079057837, 24097510015, 24115362547, 24132616310, 24149272217, 24165331105, 24180793792, 24195661076,
  24209933736, 24223612532, 24236698234, 24249191593, 24261093310, 24272404065, 24283124551, 24293255440, 24302797447, 24311751204,
  24320117227, 24327896077, 24335088294, 24341694948, 24347716077, 24353152193, 24358003785, 24362271323, 24365955254, 24369056006,
  24371573984, 24373509573, 24374863101, 24375634910, 24375825319, 24375434625, 24374463104, 24372911009, 24370778534, 24368065887,
  24364773254, 24360900796, 24356448653, 24351416901, 24345805632, 24339614915, 24332844793, 24325495285, 24317566385, 24309058063,
  24299970264, 24290302865, 24280055760, 24269228816, 24257821873, 24245834746, 24233267222, 24220119576, 24206392485, 24192085555,
  24177198450, 24161730718, 24145681876, 24129051502, 24111839052, 24094043951, 24075666152, 24056705013, 24037159860, 24017029984,
  23996314645, 23975013066, 23953124437, 23930648013, 23907582911, 23883928211, 23859682955, 23834846254, 23809417073, 23783394336,
  23756777036, 23729564015, 23701754411, 23673347090, 23644340759, 23614734080, 23584525668, 23553714090, 23522297986, 23490275824,
  23457646019, 23424406934, 23390556877, 23356094233, 23321017195, 23285323899, 23249012418, 23212080965, 23174527592, 23136349977,
  23097546052, 23058113603, 23018050212, 22977353627, 22936021255, 22894050727, 22851439249, 22808184169, 22764282680, 22719731870,
  22674528751, 22628670207, 22582152993, 22534973770, 22487129079, 22438615339, 22389428849, 22339565739, 22289022139, 22237793874,
  22185876608, 22133265831, 22079956851, 22025944776, 21971224510, 21915790730, 21859637876, 21802760130, 21745151464, 21686805461,
  21627715379, 21567874118, 21507274188, 21445907666, 21383766155, 21320840724, 21257121872, 21192599381, 21127262259, 21061098621,
  20994095531, 20926238812, 20857512759, 20787899786, 20717379897, 20645929026, 20574090354, 20501862141, 20429304226, 20356443855,
  20283186606, 20209530677, 20135469980, 20061006939, 19986139695, 19910866367, 19835185056, 19759089454, 19682582012, 19605660769,
  19528323744, 19450568934, 19372389795, 19293779697, 19214745682, 19135294877, 19055406671, 18975074205, 18894314026, 18813119243,
  18731492395, 18649455171, 18566971796, 18484035126, 18400647653, 18316816804, 18232530374, 18147785933, 18062581013, 17976913136,
  17890779782, 17804183506, 17717121758, 17629586785, 17541575931, 17453091784, 17364131655, 17274703465, 17184793831, 17094383767,
  17003481211, 16912083280, 16820280666, 16727899066, 16635018764, 16541636744, 16447749951, 16353355286, 16258449608, 16163029732,
  16067092429, 15970628520, 15873640590, 15776125267, 15678079130, 15579498708, 15480380479, 15380714676, 15280503869, 15179744372,
  15078432455, 14976564307, 14874129602, 14771130894, 14667564216, 14563425507, 14458710655, 14353415481, 14247535736, 14141067100,
  14033998254, 13926331666, 13818062793, 13709187011, 13599699615, 13489595818, 13378958521, 13267856097, 13156107201, 13043721441,
  12930678531, 12816972965, 12702614524, 12587582114, 12471869935, 12355567097, 12238572401, 12120879659, 12002482588, 11883374743,
  11763549561, 11643000357, 11521737420, 11399736580, 11276990706, 11153492474, 11029252430, 10904244885, 10778462039, 10651914591,
  10524575592, 10396494226, 10267623623, 10137935516, 10007420888, 9876070450, 9743874694, 9610844717, 9476949595, 9342179033,
  9206522476, 9069969030, 8932529990, 8794171328, 8654881171, 8514647313, 8373491479, 8231384500, 8088260975, 7944161432,
  7799059378, 7652917676, 7505762163, 7357532655, 7208264551, 7057883429, 6906410463, 6753816832, 6600081682, 6445189072,
  6289114694, 6131833035, 5973325159, 5813567391, 5652535189, 5490204781, 5326543807, 5161548178, 4995162506, 4827354902,
  4658091740, 4487337216, 4315053056, 4141199396, 3965732588, 3788607104, 3609773493, 3429190182, 3246785167, 3062496492,
  2876256949, 2687992812, 2497623155, 2305059277, 2110202291, 1912946246, 1713159571, 1510700703, 1305406772, 1097087170,
  885517943, 670425283, 451473829, 228235953, 0]

private def c171_out : List Nat :=
[0, 169988175, 339378809, 508171900, 676367444, 843965437, 1010965874, 1177368749, 1343174055, 1508381786,
  1672991933, 1837004487, 2000419438, 2163236775, 2325456486, 2487078556, 2648102971, 2808529714, 2968358768, 3127590113,
  3286223728, 3444259590, 3601697675, 3758537956, 3914780405, 4070424990, 4225471680, 4379920439, 4533771229, 4687024011,
  4839678741, 4991735374, 5143193862, 5294054154, 5444316194, 5593979925, 5743045286, 5891512212, 6039380634, 6186650479,
  6333321671, 6479394128, 6624867765, 6769742492, 6914018213, 7057694827, 7200772229, 7343250307, 7485128942, 7626408011,
  7767087383, 7907166920, 8046646475, 8185525895, 8323805018, 8461483671, 8598561692, 8735038927, 8870915234, 9006190482,
  9140864549, 9274937321, 9408408692, 9541278565, 9673546850, 9805213465, 9936278335, 10066741393, 10196602579, 10325861841,
  10454519132, 10582574414, 10710027654, 10836878826, 10963127910, 11088774892, 11213819766, 11338262529, 11462103185, 11585341744,
  11707978221, 11830012638, 11951445022, 12072275405, 12192503823, 12312130317, 12431154933, 12549577722, 12667398738, 12784618040,
  12901235690, 13017251755, 13132666306, 13247479417, 13361691165, 13475301631, 13588310900, 13700719060, 13812526201, 13923732417,
  14034337804, 14144342460, 14253746490, 14362549997, 14470753086, 14578355866, 14685358447, 14791760941, 14897563461, 15002766122,
  15107369041, 15211372336, 15314776126, 15417580531, 15519785672, 15621391671, 15722398651, 15822806734, 15922616044, 16021826704,
  16120438838, 16218452569, 16315868021, 16412685317, 16508904580, 16604525932, 16699549494, 16793975387, 16887803730, 16981034643,
  17073668242, 17165704643, 17257143960, 17347986306, 17438231791, 17527880525, 17616932616, 17705388178, 17793247321, 17880510151,
  17967176773, 18053247287, 18138721790, 18223600376, 18307883134, 18391570153, 18474661517, 18557157306, 18639057595, 18720362455,
  18801071951, 18881186143, 18960705086, 19039628831, 19117957421, 19195690895, 19272829286, 19349372621, 19425320919, 19500674195,
  19575432456, 19649595704, 19723163934, 19796137134, 19868515284, 19940298357, 20011486316, 20082079117, 20152076708, 20221479027,
  20290286003, 20358497556, 20426113596, 20493134024, 20559558731, 20625387596, 20690620489, 20755257270, 20819297785, 20882741869,
  20945589346, 21007840026, 21069493708, 21130550176, 21191009201, 21250870541, 21310133938, 21368799120, 21426865799, 21484333672,
  21541202419, 21597471704, 21653141172, 21708210450, 21762679148, 21816546855, 21869813141, 21922477555, 21974539624, 22025998854,
  22076854727, 22127106699, 22176754203, 22225796645, 22274233403, 22322063826, 22369287234, 22415902915, 22461910123, 22507308079,
  22552095966, 22596272929, 22639838070, 22682790450, 22725129081, 22766852927, 22807960898, 22848451847, 22888324563, 22927577769,
  22966210111, 23004220153, 23041606364, 23078367106, 23114500610, 23150008287, 23184891529, 23219151709, 23252790543, 23285809896,
  23318211070, 23349995348, 23381163971, 23411718186, 23441659222, 23470988291, 23499706585, 23527815253, 23555315453, 23582208322,
  23608494981, 23634176531, 23659254030, 23683728490, 23707600958, 23730872518, 23753544126, 23775616692, 23797091218, 23817968660,
  23838249983, 23857936273, 23877028401, 23895527190, 23913433474, 23930748126, 23947471940, 23963605694, 23979150145, 23994106033,
  24008474077, 24022255007, 24035449535, 24048058323, 24060082013, 24071521259, 24082376696, 24092649000, 24102338766, 24111446474,
  24119972648, 24127917791, 24135282935, 24142068086, 24148273720, 24153900291, 24158948234, 24163417962, 24167309868, 24170624325,
  24173361684, 24175522239, 24177106300, 24178114154, 24178546066, 24178402279, 24177683016, 24176388439, 24174518726, 24172074031,
  24169054486, 24165460201, 24161291223, 24156547614, 24151229414, 24145336637, 24138869275, 24131827293, 24124210634, 24116019214,
  24107252885, 24097911513, 24087994939, 24077502977, 24066435416, 24054792017, 24042573027, 24029779093, 24016409796, 24002464777,
  23987943559, 23972845637, 23957170565, 23940917777, 23924086676, 23906677191, 23888688657, 23870120379, 23850971628, 23831241642,
  23810929625, 23790034747, 23768556242, 23746493209, 23723844708, 23700609764, 23676787468, 23652376767, 23627376567, 23601785845,
  23575603425, 23548828426, 23521459698, 23493495932, 23464935775, 23435777826, 23406020638, 23375662837, 23344702876, 23313139156,
  23280970027, 23248193785, 23214808801, 23180813257, 23146205276, 23110982921, 23075144394, 23038687735, 23001610614, 22963910952,
  22925586527, 22886634913, 22847053849, 22806840735, 22765993194, 22724508427, 22682383775, 22639616427, 22596203466, 22552141898,
  22507428606, 22462060340, 22416033760, 22369345407, 22321991697, 22273968930, 22225273238, 22175900750, 22125847296, 22075108542,
  22023679984, 21971556935, 21918734510, 21865207622, 21810970956, 21756018963, 21700345837, 21643945564, 21586811742, 21528937646,
  21470316196, 21410939922, 21350800926, 21289890837, 21228200754, 21165721209, 21102442020, 21038352235, 20973440016, 20907692479,
  20841095505, 20773633456, 20705288825, 20636041707, 20565868151, 20495308525, 20424361099, 20353024132, 20281357462, 20209388336,
  20137022333, 20064257650, 19991088198, 19917516402, 19843540403, 19769158321, 19694368255, 19619163898, 19543547701, 19467517704,
  19391071924, 19314208360, 19236920467, 19159201614, 19081058845, 19002499286, 18923502325, 18844061104, 18764192171, 18683888633,
  18603153030, 18522007052, 18440414923, 18358369499, 18275873271, 18192933668, 18109538484, 18025685289, 17941371614, 17856594982,
  17771352874, 17685647843, 17599477341, 17512833614, 17425714006, 17338121105, 17250052222, 17161515278, 17072496890, 16982978071,
  16892966761, 16802460076, 16711548708, 16620058354, 16528069297, 16435578523, 16342582975, 16249079556, 16155065124, 16060536494,
  15965490436, 15869917773, 15773821088, 15677197010, 15580042118, 15482352942, 15384125958, 15285351401, 15186031839, 15086163587,
  14985742916, 14884766014, 14783222554, 14681115092, 14578439659, 14475192196, 14371368590, 14266964661, 14161976162, 14056398771,
  13950221170, 13843445827, 13736068199, 13628083662, 13519487511, 13410274960, 13300528909, 13190317731, 13079460081, 12967965566,
  12855813902, 12742999582, 12629532387, 12515391223, 12400570290, 12285158698, 12169055248, 12052253752, 11934747926, 11816531327,
  11697597390, 11577939431, 11457567739, 11336458144, 11214603516, 11091996530, 10968647732, 10844531432, 10719639831, 10593983628,
  10467535875, 10340345754, 10212366396, 10083569534, 9953946152, 9823486960, 9692182450, 9560043719, 9427039842, 9293160525,
  9158395213, 9022733012, 8886185218, 8748717801, 8610318889, 8470976277, 8330711689, 8189495956, 8047263677, 7904055380,
  7759844571, 7614594115, 7468329847, 7320991584, 7172614725, 7023124848, 6872543127, 6720840741, 6567996837, 6413995473,
  6258812341, 6102421928, 5944805298, 5785938776, 5625797819, 5464358657, 5301588929, 5137484546, 4971990120, 4805073761,
  4636701845, 4466838566, 4295445652, 4122483238, 3947907676, 3771673438, 3593731072, 3414039006, 3232525237, 3049127807,
  2863779509, 2676406617, 2486928205, 2295255572, 2101289832, 1904925033, 1706029603, 1504461981, 1300059296, 1092630940,
  881952959, 667751545, 449691337, 227344707, 0]

private def c172_m0 : List Nat :=
[0, 168112700, 335634512, 502565452, 668905537, 834654781, 999813197, 1164380799, 1328357597, 1491743601,
  1654538820, 1816743261, 1978356930, 2139379831, 2299811966, 2459653336, 2618903940, 2777563775, 2935632836, 3093111115,
  3249998604, 3406295291, 3562001161, 3717116199, 3871640386, 4025573700, 4178916116, 4331667608, 4483828145, 4635397693,
  4786376215, 4936763672, 5086560019, 5235765209, 5384379190, 5532401907, 5679833300, 5826673304, 5972921851, 6118578867,
  6263644273, 6408117985, 6551999914, 6695289964, 6837988033, 6980094013, 7121607790, 7262529241, 7402858237, 7542594640,
  7681738303, 7820289070, 7958246794, 8095611337, 8232382568, 8368560367, 8504144622, 8639135233, 8773532108, 8907335162,
  9040544318, 9173159506, 9305180664, 9436607736, 9567440674, 9697679435, 9827323985, 9956374294, 10084830340, 10212692107,
  10339959585, 10466632769, 10592711660, 10718196266, 10843086599, 10967382676, 11091084520, 11214192158, 11336705624, 11458624957,
  11579950200, 11700681401, 11820818612, 11940361889, 12059311293, 12177666888, 12295428742, 12412596927, 12529171518, 12645152594,
  12760540238, 12875334534, 12989535571, 13103143440, 13216158236, 13328580056, 13440409000, 13551645170, 13662288670, 13772339606,
  13881798090, 13990664232, 14098938145, 14206619943, 14313709742, 14420207659, 14526113812, 14631428322, 14736151310, 14840282898,
  14943823208, 15046772364, 15149130490, 15250897710, 15352074149, 15452659933, 15552655186, 15652060033, 15750874599, 15849099009,
  15946733386, 16043777854, 16140232535, 16236097551, 16331373023, 16426059070, 16520155812, 16613663365, 16706581845, 16798911365,
  16890652038, 16981803974, 17072367280, 17162342063, 17251728429, 17340526488, 17428736346, 17516358106, 17603391868, 17689837728,
  17775695779, 17860966109, 17945648804, 18029743947, 18113251617, 18196171889, 18278504832, 18360250511, 18441408985, 18521980308,
  18601964530, 18681361695, 18760171840, 18838394997, 18916031192, 18993080445, 19069542769, 19145418171, 19220706650, 19295408202,
  19369522815, 19443050469, 19515991136, 19588344781, 19660111359, 19731290819, 19801883100, 19871888133, 19941305839, 20010136129,
  20078378905, 20146034060, 20213101476, 20279581024, 20345472566, 20410775953, 20475491022, 20539617601, 20603155504, 20666104533,
  20728464478, 20790235115, 20851416207, 20912007502, 20972008734, 21031419622, 21090239871, 21148469169, 21206107187, 21263153581,
  21319607987, 21375470025, 21430739296, 21485415382, 21539497843, 21592986222, 21645880038, 21698178788, 21749881947, 21800988965,
  21851499267, 21901412251, 21950727289, 21999443723, 22047560866, 22095078000, 22141994374, 22188309202, 22234021662, 22279130894,
  22323635995, 22367536021, 22410829981, 22453516835, 22495595490, 22537064795, 22577923539, 22618170442, 22657804150, 22696823227,
  22735226142, 22773011260, 22810176816, 22846724177, 22882654693, 22917969696, 22952670499, 22986758756, 23020236271, 23053104286,
  23085364027, 23117016678, 23148063429, 23178505452, 23208343903, 23237579918, 23266214592, 23294249026, 23321684304, 23348521492,
  23374761639, 23400405748, 23425454780, 23449909729, 23473771627, 23497041378, 23519719842, 23541807970, 23563306668, 23584216850,
  23604539552, 23624275596, 23643425757, 23661990820, 23679971610, 23697368875, 23714183344, 23730415729, 23746066722, 23761136997,
  23775627239, 23789538114, 23802870239, 23815624212, 23827800643, 23839400122, 23850423282, 23860870675, 23870742739, 23880039956,
  23888762788, 23896912221, 23904488223, 23911491228, 23917921651, 23923779885, 23929066305, 23933781265, 23937925097, 23941498113,
  23944500571, 23946932741, 23948794872, 23950087193, 23950809910, 23950963208, 23950547214, 23949562069, 23948007892, 23945884780,
  23943192806, 23939931984, 23936102342, 23931703885, 23926736595, 23921200429, 23915095320, 23908421177, 23901177885, 23893365264,
  23884983148, 23876031347, 23866509644, 23856417796, 23845755535, 23834523075, 23822721028, 23810348946, 23797406440, 23783893007,
  23769808113, 23755151285, 23739921929, 23724119422, 23707743663, 23690793961, 23673269596, 23655169813, 23636493825, 23617240812,
  23597409919, 23577000357, 23556011199, 23534441484, 23512290213, 23489556454, 23466239132, 23442337131, 23417849406, 23392774760,
  23367112289, 23340860822, 23314019031, 23286585543, 23258558938, 23229937750, 23200720586, 23170905880, 23140492017, 23109477330,
  23077860097, 23045638672, 23012811222, 22979375854, 22945330616, 22910673694, 22875403114, 22839516533, 22803011859, 22765886856,
  22728139087, 22689766278, 22650765818, 22611135319, 22570871973, 22529973110, 22488435911, 22446257450, 22403434725, 22359964612,
  22315843856, 22271069110, 22225636909, 22179543667, 22132785679, 22085359074, 22037259980, 21988484225, 21939027475, 21888885228,
  21838052798, 21786525305, 21734297665, 21681364570, 21627720478, 21573359591, 21518275904, 21462463029, 21405914253, 21348622512,
  21290580355, 21231779904, 21172212810, 21111870199, 21050742631, 20988819957, 20926091263, 20862544753, 20798167591, 20732945712,
  20666863543, 20599903651, 20532046217, 20463267402, 20394104222, 20324554973, 20254617923, 20184291332, 20113635039, 20042676289,
  19971320662, 19899566355, 19827407279, 19754845860, 19681880238, 19608508532, 19534728842, 19460534861, 19385929040, 19310909419,
  19235474015, 19159620827, 19083343310, 19006634833, 18929502440, 18851953257, 18773966672, 18695535827, 18616677270, 18537384108,
  18457658881, 18377523279, 18296941526, 18215906478, 18134420626, 18052491399, 17970106591, 17887263772, 17803960473, 17720194217,
  17635962485, 17551267830, 17466107704, 17380474353, 17294365121, 17207782596, 17120724089, 17033197521, 16945189509, 16856681066,
  16767680132, 16678183823, 16588282831, 16497802853, 16406824172, 16315343774, 16223358602, 16130865559, 16037861503, 15944343249,
  15850307567, 15755745280, 15660658971, 15565045269, 15468900753, 15372221953, 15275005345, 15177241164, 15078931978, 14980074102,
  14880663807, 14780697281, 14680164197, 14579067111, 14477402054, 14375164967, 14272351737, 14168958184, 14064980061, 13960413047,
  13855245822, 13749480855, 13643113603, 13536139442, 13428553667, 13320351492, 13211615817, 13102415015, 12992567741, 12882083602,
  12770942314, 12659138370, 12546681551, 12433550763, 12319740206, 12205338990, 12090245916, 11974454796, 11857959347, 11740753124,
  11622829564, 11504181981, 11384820666, 11264721447, 11143877195, 11022280585, 10899942163, 10776836239, 10652955014, 10528309187,
  10402871810, 10276692065, 10149723083, 10021936597, 9893323591, 9763874775, 9633580641, 9502452286, 9370458785, 9237589844,
  9103834909, 8969183084, 8833645666, 8697188625, 8559800089, 8421467853, 8282213641, 8142008284, 8000786381, 7858588460,
  7715388027, 7571147947, 7425894055, 7279566168, 7132199685, 6983720184, 6834148839, 6683456829, 6531623301, 6378632313,
  6224459557, 6069079520, 5912473266, 5754617120, 5595486539, 5435057753, 5273298401, 5110204394, 4945720344, 4779814361,
  4612452821, 4443599918, 4273217380, 4101265342, 3927700156, 3752476294, 3575544304, 3396862614, 3216359221, 3033972167,
  2849634245, 2663271729, 2474803693, 2284141436, 2091186072, 1895831649, 1697946595, 1497389349, 1293997040, 1087579060,
  877911455, 664720417, 447670585, 226334331, 0]

private def c172_out : List Nat :=
[0, 168109792, 335628706, 502556760, 668893969, 834640348, 999795911, 1164360671, 1328334638, 1491717823,
  1654510234, 1816711878, 1978322762, 2139342889, 2299772262, 2459610881, 2618858746, 2777515853, 2935582198, 3093057773,
  3249942569, 3406236575, 3561939777, 3717052159, 3871573701, 4025504382, 4178844178, 4331593061, 4483751001, 4635317965,
  4786293916, 4936678813, 5086472613, 5235675268, 5384286727, 5532306934, 5679735830, 5826573350, 5972819425, 6118473982,
  6263536942, 6408008221, 6551887729, 6695175371, 6837871045, 6979974643, 7121486050, 7262405145, 7402731797, 7542465869,
  7681607214, 7820155676, 7958111109, 8095473373, 8232242339, 8368417886, 8503999902, 8638988287, 8773382950, 8907183805,
  9040390776, 9173003792, 9305022791, 9436447718, 9567278524, 9697515167, 9827157612, 9956205830, 10084659799, 10212519502,
  10339784929, 10466456076, 10592532944, 10718015540, 10842903876, 10967197970, 11090897845, 11214003528, 11336515053, 11458432458,
  11579755787, 11700485088, 11820620412, 11940161816, 12059109361, 12177463111, 12295223134, 12412389501, 12528962288, 12644941574,
  12760327441, 12875119975, 12989319264, 13102925399, 13215938474, 13328358587, 13440185838, 13551420328, 13662062162, 13772111447,
  13881568293, 13990432811, 14098705114, 14206385316, 14313473532, 14419969880, 14525874479, 14631187449, 14735908910, 14840038985,
  14943577796, 15046525467, 15148882121, 15250647884, 15351822880, 15452407234, 15552401071, 15651804516, 15750617694, 15848840729,
  15946473745, 16043516866, 16139970214, 16235833910, 16331108076, 16425792831, 16519888294, 16613394582, 16706311811, 16798640094,
  16890379544, 16981530270, 17072092380, 17162065981, 17251451179, 17340248083, 17428456799, 17516077431, 17603110079, 17689554838,
  17775411802, 17860681059, 17945362694, 18029456791, 18112963428, 18195882680, 18278214617, 18359959303, 18441116798, 18521687156,
  18601670426, 18681066652, 18759875872, 18838098117, 18915733414, 18992781782, 19069243234, 19145117777, 19220405411, 19295106131,
  19369219925, 19442746773, 19515686648, 19588039514, 19659805327, 19730984035, 19801575577, 19871579884, 19940996876, 20009826466,
  20078068555, 20145723036, 20212789791, 20279268691, 20345159598, 20410462362, 20475176822, 20539302804, 20602840124, 20665788583,
  20728147970, 20789918062, 20851098621, 20911689396, 20971690121, 21031100515, 21089920282, 21148149111, 21205786673, 21262832623,
  21319286598, 21375148218, 21430417083, 21485092775, 21539174855, 21592662865, 21645556325, 21697854732, 21749557560, 21800664259,
  21851174254, 21901086944, 21950401700, 21999117864, 22047234750, 22094751639, 22141667780, 22187982387, 22233694639, 22278803674,
  22323308591, 22367208445, 22410502245, 22453188950, 22495267468, 22536736649, 22577595280, 22617842082, 22657475701, 22696494700,
  22734897550, 22772682615, 22809848129, 22846395460, 22882325957, 22917640952, 22952341759, 22986430032, 23019907573, 23052775626,
  23085035417, 23116688128, 23147734950, 23178177056, 23208015600, 23237251720, 23265886509, 23293921069, 23321356483, 23348193818,
  23374434122, 23400078400, 23425127610, 23449582748, 23473444845, 23496714806, 23519393490, 23541481848, 23562980786, 23583891218,
  23604214180, 23623950494, 23643100935, 23661666288, 23679647377, 23697044951, 23713859739, 23730092452, 23745743782, 23760814404,
  23775305002, 23789216243, 23802548743, 23815303100, 23827479924, 23839079806, 23850103378, 23860551192, 23870423686, 23879721342,
  23888444621, 23896594510, 23904170977, 23911174456, 23917605361, 23923464087, 23928751007, 23933466475, 23937610824, 23941184366,
  23944187357, 23946620069, 23948482751, 23949775630, 23950498914, 23950652787, 23950237376, 23949252822, 23947699244, 23945576738,
  23942885379, 23939625180, 23935796169, 23931398350, 23926431705, 23920896192, 23914791744, 23908118270, 23900875654, 23893063716,
  23884682291, 23875731188, 23866210190, 23856119055, 23845457514, 23834225782, 23822424469, 23810053129, 23797111373, 23783598696,
  23769514565, 23754858507, 23739629929, 23723828206, 23707453238, 23690504334, 23672980773, 23654881801, 23636206631, 23616954443,
  23597124382, 23576715657, 23555727344, 23534158480, 23512008066, 23489275171, 23465958719, 23442057595, 23417570753, 23392496996,
  23366835421, 23340584856, 23313743973, 23286311399, 23258285714, 23229665452, 23200449220, 23170635452, 23140222533, 23109208796,
  23077592519, 23045372056, 23012545574, 22979111180, 22945066921, 22910410984, 22875141394, 22839255810, 22802752138, 22765628143,
  22727881387, 22689509596, 22650510160, 22610880691, 22570618379, 22529720557, 22488184404, 22446006994, 22403185326, 22359716275,
  22315596586, 22270822912, 22225391789, 22179299629, 22132542729, 22085117217, 22037019220, 21988244567, 21938788925, 21888647791,
  21837816479, 21786290109, 21734063597, 21681131634, 21627488679, 21573128934, 21518046394, 21462234670, 21405687050, 21348396470,
  21290355479, 21231556198, 21171990279, 21111648847, 21050522463, 20988600977, 20925873477, 20862328165, 20797952205, 20732731533,
  20666650575, 20599691898, 20531835684, 20463058093, 20393896137, 20324348112, 20254412286, 20184086919, 20113431850, 20042474324,
  19971119921, 19899366838, 19827208986, 19754648791, 19681684393, 19608313911, 19534535445, 19460342688, 19385738091, 19310719694,
  19235285514, 19159433550, 19083157257, 19006450004, 18929318835, 18851770876, 18773785515, 18695355894, 18616498561, 18537206623,
  18457482620, 18377348242, 18296767713, 18215733889, 18134249261, 18052321258, 17969937674, 17887096079, 17803794004, 17720028972,
  17635798464, 17551105033, 17465946131, 17380314004, 17294205996, 17207624695, 17120567412, 17033042068, 16945035280, 16856528062,
  16767528352, 16678033267, 16588133499, 16497654745, 16406677288, 16315198114, 16223214166, 16130722347, 16037719515, 15944202485,
  15850168027, 15755606964, 15660521879, 15564909401, 15468766109, 15372088533, 15274873149, 15177110192, 15078802230, 14979945578,
  14880536507, 14780571205, 14680039345, 14578943483, 14477279650, 14375043787, 14272231781, 14168839452, 14064862553, 13960296763,
  13855130762, 13749367019, 13643000991, 13536028054, 13428443503, 13320242552, 13211508101, 13102308523, 12992462473, 12881979558,
  12770839494, 12659036774, 12546581179, 12433451615, 12319642282, 12205242290, 12090150440, 11974360544, 11857866319, 11740661320,
  11622738984, 11504092625, 11384732534, 11264634539, 11143791511, 11022196125, 10899858927, 10776754227, 10652874226, 10528229623,
  10402793470, 10276614950, 10149647192, 10021861931, 9893250149, 9763802557, 9633509647, 9502382516, 9370390239, 9237522522,
  9103768811, 8969118210, 8833582016, 8697126199, 8559738887, 8421407875, 8282154887, 8141950754, 8000730075, 7858533378,
  7715334169, 7571095313, 7425842645, 7279515982, 7132150723, 6983672446, 6834102325, 6683411539, 6531579235, 6378589471,
  6224417939, 6069039126, 5912434096, 5754579174, 5595449817, 5435022255, 5273264127, 5110171344, 4945688518, 4779783759,
  4612423443, 4443571764, 4273190450, 4101239636, 3927675674, 3752453036, 3575522270, 3396841804, 3216339635, 3033953805,
  2849617107, 2663255815, 2474789004, 2284127971, 2091173831, 1895820632, 1697936803, 1497380781, 1293989696, 1087572940,
  877906559, 664716745, 447668137, 226333107, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_169 : tailC_169_44000 = mkTailCRaw 44000 169 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 564 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 434 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 98867019 99633430 1000000 tailC_130_1024 434 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 288786830776 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    288786830776 * 766411 ^ 100 ≤ 1 * 1000000 ^ 100 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 564, (runPrimalTours 564 130 1024 100 (gsInitList180 564)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 564) (b := 130) (epsP := 1024) (s_sub_b := 434) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 98867019) (bp := 99633430) (p := 766411) (q := 1000000)
    (D := 1000000000) (A := 288786830776) (B := 1) (t := 100)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c169_all : runPrimalTours 564 169 44000 4 u130 = c169_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 395) (b1 := 168) (cBulk := 50326588) (tailC := tailC_169_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_169]
  decide +kernel

private theorem h_c170_all : runPrimalTours 564 170 44000 3 c169_out = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 394) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 564 171 44000 2 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 393) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 564 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 392) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 564 172 44000 8 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 392) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 564 172 44000 22 c171_out = c172_out := by
  have ha0 : runPrimalTours 564 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 564 172 44000 22 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 564 172 44000 t c171_out) (show (22 : Nat) = 14 + 8 from rfl)).trans
      ((runPrimalTours_add 564 172 44000 14 8 c171_out).trans
        ((congrArg (runPrimalTours 564 172 44000 8) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 564 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 564 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 168109740 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 564 W14_D_FIN W14_EPS_172 (runCone 564 w14OuterCone c172_out) = 168109740 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 168109740 D24 (1499139 * 1499139) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 564 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 564 564 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 564 564 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 564, (gsSchedUQ24_180 564 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 564 w14OuterStages = (runPrimalTours 564 172 W14_EPS_172 22 (runPrimalTours 564 171 W14_EPS_172 2 (runPrimalTours 564 170 W14_EPS_172 3 (runPrimalTours 564 169 W14_EPS_172 4 (runPrimalTours 564 130 W14_EPS_PRE 100 (gsInitList180 564)))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 564 w14OuterStages = (runPrimalTours 564 172 44000 22 (runPrimalTours 564 171 44000 2 (runPrimalTours 564 170 44000 3 (runPrimalTours 564 169 44000 4 (runPrimalTours 564 130 1024 100 (gsInitList180 564)))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 564, (runPrimalTours 564 169 44000 4 (runPrimalTours 564 130 1024 100 (gsInitList180 564))).getD r 0 ≤ c169_out.getD r 0 := fun r hr => by
    rw [← h_c169_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 4 h_stage0_le r hr
  have h2 : ∀ r ≤ 564, (runPrimalTours 564 170 44000 3 (runPrimalTours 564 169 44000 4 (runPrimalTours 564 130 1024 100 (gsInitList180 564)))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 3 h1 r hr
  have h3 : ∀ r ≤ 564, (runPrimalTours 564 171 44000 2 (runPrimalTours 564 170 44000 3 (runPrimalTours 564 169 44000 4 (runPrimalTours 564 130 1024 100 (gsInitList180 564))))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 2 h2 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 22 h3 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 564 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 564) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 564) (le_refl 564)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 564) (le_refl 564)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 168109740 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 564 W14_D_FIN W14_EPS_172
            (runCone 564 w14OuterCone (gsSchedUQ24_180 564 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 564 W14_D_FIN W14_EPS_172 (runCone 564 w14OuterCone c172_out) := hmono_n
      _ = 168109740 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((168109740 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1499139 * 1499139 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
