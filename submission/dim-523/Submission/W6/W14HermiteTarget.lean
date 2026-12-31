import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 523` Hermite Multiplier (`gamma = 1049089 / 10000 = 104.908900`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x5 -> 171x1 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `156131853` (`gamma_exact = 104.908844 <= 104.908900`).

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
def W14_GAMMA_NUM : Nat := 1049089
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 5 W14_EPS_172
  , .primal 171 1 W14_EPS_172
  , .primal 172 24 W14_EPS_172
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
[0, 1318513536, 2631975296, 3940385280, 5243743488, 6542049920, 7835304576, 9123507456, 10406658560, 11684757888,
  12957805440, 14225801216, 15488745216, 16746637440, 17999477888, 19247266560, 20490003456, 21727688576, 22960321920, 24187903488,
  25410433280, 26627911296, 27840337536, 29047712000, 30250034688, 31447305600, 32639524736, 33826692096, 35008807680, 36185871488,
  37357883520, 38524843776, 39686752256, 40843608960, 41995413888, 43142167040, 44283868416, 45420518016, 46552115840, 47678661888,
  48800156160, 49916598656, 51027989376, 52134328320, 53235615488, 54331850880, 55423034496, 56509166336, 57590246400, 58666274688,
  59737251200, 60803175936, 61864048896, 62919870080, 63970639488, 65016357120, 66057022976, 67092637056, 68123199360, 69148709888,
  70169168640, 71184575616, 72194930816, 73200234240, 74200485888, 75195685760, 76185833856, 77170930176, 78150974720, 79125967488,
  80095908480, 81060797696, 82020635136, 82975420800, 83925154688, 84869836800, 85809467136, 86744045696, 87673572480, 88598047488,
  89517470720, 90431842176, 91341161856, 92245429760, 93144645888, 94038810240, 94927922816, 95811983616, 96690992640, 97564949888,
  98433855360, 99297709056, 100156510976, 101010261120, 101858959488, 102702606080, 103541200896, 104374743936, 105203235200, 106026674688,
  106845062400, 107658398336, 108466682496, 109269914880, 110068095488, 110861224320, 111649301376, 112432326656, 113210300160, 113983221888,
  114751091840, 115513910016, 116271676416, 117024391040, 117772053888, 118514664960, 119252224256, 119984731776, 120712187520, 121434591488,
  122151943680, 122864244096, 123571492736, 124273689600, 124970834688, 125662928000, 126349969536, 127031959296, 127708897280, 128380783488,
  129047617920, 129709400576, 130366131456, 131017810560, 131664437888, 132306013440, 132942537216, 133574009216, 134200429440, 134821797888,
  135438114560, 136049379456, 136655592576, 137256753920, 137852863488, 138443921280, 139029927296, 139610881536, 140186784000, 140757634688,
  141323433600, 141884180736, 142439876096, 142990519680, 143536111488, 144076651520, 144612139776, 145142576256, 145667960960, 146188293888,
  146703575040, 147213804416, 147718982016, 148219107840, 148714181888, 149204204160, 149689174656, 150169093376, 150643960320, 151113775488,
  151578538880, 152038250496, 152492910336, 152942518400, 153387074688, 153826579200, 154261031936, 154690432896, 155114782080, 155534079488,
  155948325120, 156357518976, 156761661056, 157160751360, 157554789888, 157943776640, 158327711616, 158706594816, 159080426240, 159449205888,
  159812933760, 160171609856, 160525234176, 160873806720, 161217327488, 161555796480, 161889213696, 162217579136, 162540892800, 162859154688,
  163172364800, 163480523136, 163783629696, 164081684480, 164374687488, 164662638720, 164945538176, 165223385856, 165496181760, 165763925888,
  166026618240, 166284258816, 166536847616, 166784384640, 167026869888, 167264303360, 167496685056, 167724014976, 167946293120, 168163519488,
  168375694080, 168582816896, 168784887936, 168981907200, 169173874688, 169360790400, 169542654336, 169719466496, 169891226880, 170057935488,
  170219592320, 170376197376, 170527750656, 170674252160, 170815701888, 170952099840, 171083446016, 171209740416, 171330983040, 171447173888,
  171558312960, 171664400256, 171765435776, 171861419520, 171952351488, 172038231680, 172119060096, 172194836736, 172265561600, 172331234688,
  172391856000, 172447425536, 172497943296, 172543409280, 172583823488, 172619185920, 172649496576, 172674755456, 172694962560, 172710117888,
  172720221440, 172725273216, 172725273216, 172720221440, 172710117888, 172694962560, 172674755456, 172649496576, 172619185920, 172583823488,
  172543409280, 172497943296, 172447425536, 172391856000, 172331234688, 172265561600, 172194836736, 172119060096, 172038231680, 171952351488,
  171861419520, 171765435776, 171664400256, 171558312960, 171447173888, 171330983040, 171209740416, 171083446016, 170952099840, 170815701888,
  170674252160, 170527750656, 170376197376, 170219592320, 170057935488, 169891226880, 169719466496, 169542654336, 169360790400, 169173874688,
  168981907200, 168784887936, 168582816896, 168375694080, 168163519488, 167946293120, 167724014976, 167496685056, 167264303360, 167026869888,
  166784384640, 166536847616, 166284258816, 166026618240, 165763925888, 165496181760, 165223385856, 164945538176, 164662638720, 164374687488,
  164081684480, 163783629696, 163480523136, 163172364800, 162859154688, 162540892800, 162217579136, 161889213696, 161555796480, 161217327488,
  160873806720, 160525234176, 160171609856, 159812933760, 159449205888, 159080426240, 158706594816, 158327711616, 157943776640, 157554789888,
  157160751360, 156761661056, 156357518976, 155948325120, 155534079488, 155114782080, 154690432896, 154261031936, 153826579200, 153387074688,
  152942518400, 152492910336, 152038250496, 151578538880, 151113775488, 150643960320, 150169093376, 149689174656, 149204204160, 148714181888,
  148219107840, 147718982016, 147213804416, 146703575040, 146188293888, 145667960960, 145142576256, 144612139776, 144076651520, 143536111488,
  142990519680, 142439876096, 141884180736, 141323433600, 140757634688, 140186784000, 139610881536, 139029927296, 138443921280, 137852863488,
  137256753920, 136655592576, 136049379456, 135438114560, 134821797888, 134200429440, 133574009216, 132942537216, 132306013440, 131664437888,
  131017810560, 130366131456, 129709400576, 129047617920, 128380783488, 127708897280, 127031959296, 126349969536, 125662928000, 124970834688,
  124273689600, 123571492736, 122864244096, 122151943680, 121434591488, 120712187520, 119984731776, 119252224256, 118514664960, 117772053888,
  117024391040, 116271676416, 115513910016, 114751091840, 113983221888, 113210300160, 112432326656, 111649301376, 110861224320, 110068095488,
  109269914880, 108466682496, 107658398336, 106845062400, 106026674688, 105203235200, 104374743936, 103541200896, 102702606080, 101858959488,
  101010261120, 100156510976, 99297709056, 98433855360, 97564949888, 96690992640, 95811983616, 94927922816, 94038810240, 93144645888,
  92245429760, 91341161856, 90431842176, 89517470720, 88598047488, 87673572480, 86744045696, 85809467136, 84869836800, 83925154688,
  82975420800, 82020635136, 81060797696, 80095908480, 79125967488, 78150974720, 77170930176, 76185833856, 75195685760, 74200485888,
  73200234240, 72194930816, 71184575616, 70169168640, 69148709888, 68123199360, 67092637056, 66057022976, 65016357120, 63970639488,
  62919870080, 61864048896, 60803175936, 59737251200, 58666274688, 57590246400, 56509166336, 55423034496, 54331850880, 53235615488,
  52134328320, 51027989376, 49916598656, 48800156160, 47678661888, 46552115840, 45420518016, 44283868416, 43142167040, 41995413888,
  40843608960, 39686752256, 38524843776, 37357883520, 36185871488, 35008807680, 33826692096, 32639524736, 31447305600, 30250034688,
  29047712000, 27840337536, 26627911296, 25410433280, 24187903488, 22960321920, 21727688576, 20490003456, 19247266560, 17999477888,
  16746637440, 15488745216, 14225801216, 12957805440, 11684757888, 10406658560, 9123507456, 7835304576, 6542049920, 5243743488,
  3940385280, 2631975296, 1318513536, 0]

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
[0, 188884970, 377050643, 564497014, 751224075, 937231818, 1122520233, 1307089307, 1490939027, 1674069378,
  1856480343, 2038171905, 2219144045, 2399396744, 2578929982, 2757743737, 2935837988, 3113212714, 3289867892, 3465803499,
  3641019514, 3815515913, 3989292675, 4162349777, 4334687197, 4506304914, 4677202907, 4847381155, 5016839638, 5185578337,
  5353597233, 5520896308, 5687475545, 5853334929, 6018474444, 6182894076, 6346593813, 6509573642, 6671833553, 6833373536,
  6994193583, 7154293687, 7313673842, 7472334044, 7630274290, 7787494578, 7943994908, 8099775281, 8254835699, 8409176166,
  8562796688, 8715697273, 8867877928, 9019338664, 9170079493, 9320100428, 9469401484, 9617982676, 9765844023, 9912985543,
  10059407257, 10205109187, 10350091356, 10494353788, 10637896510, 10780719548, 10922822931, 11064206689, 11204870851, 11344815450,
  11484040518, 11622546088, 11760332195, 11897398875, 12033746163, 12169374096, 12304282712, 12438472049, 12571942145, 12704693040,
  12836724772, 12968037382, 13098630909, 13228505393, 13357660875, 13486097394, 13613814989, 13740813700, 13867093566, 13992654625,
  14117496915, 14241620473, 14365025336, 14487711538, 14609679114, 14730928097, 14851458518, 14971270407, 15090363792, 15208738700,
  15326395156, 15443333182, 15559552798, 15675054022, 15789836868, 15903901349, 16017247475, 16129875251, 16241784680, 16352975760,
  16463448487, 16573202852, 16682238842, 16790556438, 16898155618, 17005036355, 17111198615, 17216642360, 17321367544, 17425374117,
  17528662021, 17631231191, 17733081555, 17834213032, 17934625535, 18034318966, 18133293220, 18231548180, 18329083720, 18425899703,
  18521995980, 18617372389, 18712028756, 18805964892, 18899180594, 18991675641, 19083449794, 19174502833, 19264834557, 19354444781,
  19443333336, 19531500070, 19618944846, 19705667548, 19791668071, 19876946324, 19961502231, 20045335730, 20128446772, 20210835322,
  20292501358, 20373444870, 20453665859, 20533164340, 20611940338, 20689993888, 20767325037, 20843933843, 20919820371, 20994984697,
  21069426906, 21143147092, 21216145358, 21288421813, 21359976574, 21430809766, 21500921521, 21570311977, 21638981279, 21706929578,
  21774157029, 21840663793, 21906450036, 21971515928, 22035861644, 22099487361, 22162393261, 22224579533, 22286046380, 22346794004,
  22406822611, 22466132406, 22524723595, 22582596384, 22639750979, 22696187586, 22751906414, 22806907671, 22861191563, 22914758293,
  22967608062, 23019741068, 23071157506, 23121857566, 23171841437, 23221109301, 23269661336, 23317497716, 23364618609, 23411024177,
  23456714576, 23501689956, 23545950463, 23589496237, 23632327408, 23674444099, 23715846423, 23756534484, 23796508378, 23835768189,
  23874313992, 23912145850, 23949263814, 23985667924, 24021358208, 24056334680, 24090597341, 24124146179, 24156981169, 24189102267,
  24220509416, 24251202541, 24281181551, 24310446338, 24338996773, 24366832712, 24393953988, 24420360415, 24446051786, 24471027872,
  24495288422, 24518833160, 24541661786, 24563773974, 24585169372, 24605847600, 24625808251, 24645050886, 24663575038, 24681380206,
  24698465856, 24714831419, 24730476289, 24745399822, 24759601332, 24773080093, 24785835333, 24797866236, 24809171936, 24819751516,
  24829604005, 24838728375, 24847123536, 24854788335, 24861721550, 24867921884, 24873387963, 24878118328, 24882111427, 24885365609,
  24887879113, 24889650058, 24890676427, 24890956050, 24890486583, 24889265472, 24887294839, 24884576852, 24881113559, 24876906847,
  24871958648, 24866270858, 24859846056, 24852685460, 24844790897, 24836164156, 24826806989, 24816721111, 24805908199, 24794369894,
  24782107798, 24769123431, 24755418320, 24740993956, 24725851791, 24709993241, 24693419681, 24676132403, 24658132708, 24639421858,
  24620001077, 24599871551, 24579034377, 24557490663, 24535241479, 24512287854, 24488630778, 24464271202, 24439210036, 24413448151,
  24386986323, 24359825342, 24331965957, 24303408875, 24274154762, 24244204242, 24213558572, 24182219524, 24150187464, 24117462827,
  24084045890, 24049936884, 24015136115, 23979643724, 23943459807, 23906585143, 23869019728, 23830763510, 23791816389, 23752178217,
  23711848796, 23670827878, 23629115297, 23586710702, 23543613689, 23499823802, 23455340670, 23410163726, 23364292348, 23317726002,
  23270463949, 23222505836, 23173850952, 23124498373, 23074447113, 23023696123, 22972244289, 22920090591, 22867233778, 22813672531,
  22759405459, 22704431098, 22648748084, 22592354799, 22535249549, 22477430557, 22418896228, 22359644756, 22299673844, 22238981526,
  22177565647, 22115423783, 22052553727, 21988952827, 21924618725, 21859548506, 21793739443, 21727188608, 21659892934, 21591849257,
  21523054249, 21453504413, 21383196132, 21312125637, 21240288998, 21167682134, 21094300745, 21020140535, 20945196814, 20869464684,
  20792939026, 20715614486, 20637485458, 20558546071, 20478790166, 20398211282, 20316802627, 20234557143, 20151467273, 20067525044,
  19982722028, 19897049296, 19810497367, 19723056153, 19634714885, 19545462066, 19455285278, 19364171115, 19272105026, 19179071114,
  19085051894, 18990027923, 18893977358, 18796875289, 18698692018, 18600033099, 18500906454, 18401298704, 18301190864, 18200590877,
  18099495861, 17997996512, 17895918529, 17793342198, 17690264508, 17586682406, 17482592796, 17377992540, 17272878457, 17167247320,
  17061089955, 16954408949, 16847200933, 16739462491, 16631190155, 16522380405, 16413023480, 16303121952, 16192672139, 16081670316,
  15970112675, 15857988894, 15745301532, 15632046625, 15518220117, 15403817900, 15288835799, 15173269571, 15057114899, 14940360469,
  14823008754, 14705055217, 14586495238, 14467324117, 14347537073, 14227217012, 14106432312, 13985001634, 13862934591, 13740210904,
  13616825073, 13492786885, 13368075252, 13242684380, 13116703387, 12990031079, 12862661276, 12734587702, 12605803920, 12476303374,
  12346079386, 12215142254, 12083467816, 11951048950, 11817878340, 11683966540, 11549287871, 11413834543, 11277617263, 11140609094,
  11002859229, 10864320809, 10724965579, 10584784533, 10443768393, 10301907663, 10159213453, 10015654852, 9871221578, 9725903091,
  9579688510, 9432589147, 9284570987, 9135622175, 8985730522, 8834917770, 8683154769, 8530376136, 8376622419, 8221867146,
  8066073202, 7909266446, 7751386718, 7592469442, 7432440222, 7271320260, 7109080764, 6945700912, 6781164793, 6615448134,
  6448525458, 6280377867, 6110981727, 5940312539, 5768346577, 5595051532, 5420423366, 5244406749, 5066969853, 4888079118,
  4707698811, 4525790737, 4342315117, 4157228395, 3970485146, 3782036031, 3591839604, 3399824001, 3205927423, 3010082843,
  2812216738, 2612248419, 2410089460, 2205641301, 1998798380, 1789429603, 1577394006, 1362529485, 1144646456, 923522397,
  698885648, 470404430, 237658278, 0]

private def eVec130 : List Nat :=
[0, 8790627, 17552684, 26285927, 34990113, 43665002, 52310354, 60925934, 69511505, 78066834,
  86591690, 95085842, 103549064, 111981128, 120381812, 128750893, 137088151, 145393367, 153666326, 161906812,
  170114614, 178289520, 186431324, 194539817, 202614795, 210656057, 218663400, 226636628, 234575542, 242479950,
  250349657, 258184474, 265984212, 273748685, 281477707, 289171098, 296828676, 304450262, 312035682, 319584759,
  327097323, 334573203, 342012230, 349414238, 356779064, 364106546, 371396522, 378648835, 385863330, 393039852,
  400178249, 407278371, 414340071, 421363202, 428347621, 435293186, 442199757, 449067196, 455895367, 462684136,
  469433373, 476142945, 482812727, 489442592, 496032416, 502582077, 509091455, 515560432, 521988893, 528376722,
  534723808, 541030041, 547295312, 553519515, 559702545, 565844300, 571944679, 578003584, 584020917, 589996583,
  595930490, 601822546, 607672662, 613480751, 619246725, 624970503, 630652001, 636291140, 641887841, 647442027,
  652953624, 658422558, 663848759, 669232157, 674572684, 679870274, 685124864, 690336390, 695504792, 700630011,
  705711989, 710750671, 715746003, 720697932, 725606409, 730471384, 735292809, 740070639, 744804831, 749495341,
  754142130, 758745157, 763304385, 767819778, 772291302, 776718923, 781102612, 785442336, 789738069, 793989784,
  798197455, 802361059, 806480574, 810555978, 814587253, 818574380, 822517343, 826416128, 830270721, 834081109,
  837847283, 841569232, 845246949, 848880428, 852469663, 856014650, 859515388, 862971876, 866384117, 869752116,
  873075882, 876355426, 879590759, 882781897, 885928858, 889031662, 892090331, 895104890, 898075366, 901001788,
  903884187, 906722596, 909517051, 912267590, 914974251, 917637076, 920256109, 922831396, 925362982, 927850919,
  930295255, 932696046, 935053344, 937367206, 939637690, 941864856, 944048765, 946189480, 948287065, 950341587,
  952353113, 954321713, 956247456, 958130416, 959970665, 961768278, 963523332, 965235905, 966906074, 968533921,
  970119527, 971662975, 973164348, 974623732, 976041214, 977416880, 978750819, 980043122, 981293879, 982503182,
  983671124, 984797799, 985883302, 986927728, 987931176, 988893742, 989815526, 990696626, 991537145, 992337183,
  993096842, 993816226, 994495438, 995134584, 995733768, 996293096, 996812677, 997292616, 997733024, 998134008,
  998495678, 998818145, 999101520, 999345914, 999551439, 999718208, 999846335, 999935933, 999987116, 1000000000,
  999974700, 999911332, 999810012, 999670857, 999493985, 999279512, 999027558, 998738241, 998411679, 998047993,
  997647301, 997209724, 996735383, 996224397, 995676889, 995092978, 994472788, 993816440, 993124056, 992395758,
  991631670, 990831914, 989996613, 989125891, 988219872, 987278678, 986302435, 985291266, 984245296, 983164648,
  982049449, 980899821, 979715891, 978497784, 977245623, 975959535, 974639645, 973286078, 971898959, 970478415,
  969024570, 967537551, 966017482, 964464489, 962878699, 961260237, 959609354, 957926299, 956211321, 954464664,
  952686573, 950877288, 949037051, 947166099, 945264668, 943332993, 941371307, 939379839, 937358821, 935308478,
  933229037, 931120720, 928983751, 926818350, 924624735, 922403124, 920153731, 917876771, 915572456, 913240995,
  910882598, 908497473, 906085824, 903647855, 901183770, 898693768, 896178050, 893636813, 891070254, 888478566,
  885861945, 883220580, 880554663, 877864383, 875149927, 872411481, 869649229, 866863354, 864054039, 861221464,
  858365807, 855487246, 852585958, 849662116, 846715895, 843747467, 840757003, 837744671, 834710641, 831655078,
  828578150, 825480020, 822360851, 819220805, 816060043, 812878724, 809677006, 806455046, 803213000, 799951022,
  796669266, 793367883, 790047026, 786706843, 783347483, 779969093, 776571821, 773155811, 769721208, 766268154,
  762796792, 759307262, 755799704, 752274256, 748731057, 745170243, 741591949, 737996310, 734383459, 730753529,
  727106651, 723442955, 719762571, 716065627, 712352251, 708622568, 704876705, 701114786, 697336934, 693543272,
  689733921, 685909003, 682068636, 678212941, 674342034, 670456032, 666555053, 662639210, 658708619, 654763392,
  650803643, 646829483, 642841023, 638838373, 634821642, 630790939, 626746370, 622688043, 618616063, 614530536,
  610431565, 606319255, 602193707, 598055023, 593903305, 589738653, 585561166, 581370943, 577168082, 572952680,
  568724834, 564484639, 560232190, 555967582, 551690909, 547414236, 543137563, 538860890, 534584217, 530307544,
  526030871, 521754198, 517477525, 513200852, 508924179, 504647506, 500370833, 496094160, 491817487, 487540814,
  483264141, 478987468, 474710795, 470434122, 466157449, 461880776, 457604103, 453327430, 449050757, 444774084,
  440497411, 436220738, 431944065, 427667392, 423390719, 419114046, 414837373, 410560700, 406284027, 402007354,
  397730681, 393454008, 389177334, 384900660, 380623986, 376347312, 372070638, 367793964, 363517290, 359240616,
  354963942, 350687268, 346410594, 342133920, 337857246, 333580572, 329303898, 325027224, 320750550, 316473876,
  312197202, 307920528, 303643854, 299367180, 295090506, 290813832, 286537158, 282260484, 277983810, 273707136,
  269430462, 265153788, 260877114, 256600440, 252323766, 248047092, 243770418, 239493744, 235217070, 230940396,
  226663722, 222387048, 218110374, 213833700, 209557026, 205280352, 201003678, 196727004, 192450330, 188173656,
  183896982, 179620308, 175343634, 171066960, 166790286, 162513612, 158236938, 153960264, 149683590, 145406916,
  141130242, 136853568, 132576894, 128300220, 124023546, 119746872, 115470198, 111193524, 106916850, 102640176,
  98363502, 94086828, 89810154, 85533480, 81256806, 76980132, 72703458, 68426784, 64150110, 59873436,
  55596762, 51320088, 47043414, 42766740, 38490066, 34213392, 29936718, 25660044, 21383370, 17106696,
  12830022, 8553348, 4276674, 0]

private def u130 : List Nat :=
[0, 188884971, 377050644, 564497015, 751224076, 937231819, 1122520234, 1307089308, 1490939028, 1674069379,
  1856480344, 2038171906, 2219144046, 2399396745, 2578929983, 2757743738, 2935837989, 3113212715, 3289867893, 3465803500,
  3641019515, 3815515914, 3989292676, 4162349778, 4334687199, 4506304916, 4677202909, 4847381157, 5016839640, 5185578339,
  5353597235, 5520896310, 5687475547, 5853334931, 6018474446, 6182894078, 6346593815, 6509573644, 6671833555, 6833373538,
  6994193585, 7154293689, 7313673844, 7472334046, 7630274292, 7787494580, 7943994910, 8099775283, 8254835701, 8409176168,
  8562796691, 8715697276, 8867877931, 9019338667, 9170079496, 9320100431, 9469401487, 9617982679, 9765844026, 9912985546,
  10059407260, 10205109190, 10350091359, 10494353791, 10637896513, 10780719551, 10922822934, 11064206692, 11204870854, 11344815453,
  11484040521, 11622546091, 11760332198, 11897398878, 12033746166, 12169374099, 12304282715, 12438472052, 12571942148, 12704693043,
  12836724775, 12968037386, 13098630913, 13228505397, 13357660879, 13486097398, 13613814993, 13740813704, 13867093570, 13992654629,
  14117496919, 14241620477, 14365025340, 14487711542, 14609679118, 14730928101, 14851458522, 14971270411, 15090363796, 15208738704,
  15326395160, 15443333186, 15559552802, 15675054026, 15789836872, 15903901353, 16017247479, 16129875255, 16241784684, 16352975764,
  16463448491, 16573202856, 16682238846, 16790556442, 16898155622, 17005036359, 17111198619, 17216642364, 17321367548, 17425374121,
  17528662025, 17631231196, 17733081560, 17834213037, 17934625540, 18034318971, 18133293225, 18231548185, 18329083725, 18425899708,
  18521995985, 18617372394, 18712028761, 18805964897, 18899180599, 18991675646, 19083449799, 19174502838, 19264834562, 19354444786,
  19443333341, 19531500075, 19618944851, 19705667553, 19791668076, 19876946329, 19961502236, 20045335735, 20128446777, 20210835327,
  20292501363, 20373444875, 20453665864, 20533164345, 20611940343, 20689993893, 20767325042, 20843933848, 20919820376, 20994984702,
  21069426911, 21143147097, 21216145363, 21288421818, 21359976579, 21430809771, 21500921526, 21570311982, 21638981284, 21706929583,
  21774157034, 21840663798, 21906450041, 21971515933, 22035861649, 22099487366, 22162393266, 22224579538, 22286046385, 22346794009,
  22406822616, 22466132411, 22524723600, 22582596389, 22639750984, 22696187591, 22751906419, 22806907676, 22861191568, 22914758298,
  22967608067, 23019741073, 23071157511, 23121857571, 23171841442, 23221109306, 23269661341, 23317497721, 23364618614, 23411024182,
  23456714581, 23501689961, 23545950468, 23589496242, 23632327413, 23674444104, 23715846428, 23756534489, 23796508383, 23835768194,
  23874313997, 23912145855, 23949263819, 23985667929, 24021358213, 24056334685, 24090597346, 24124146184, 24156981174, 24189102272,
  24220509421, 24251202546, 24281181556, 24310446343, 24338996778, 24366832717, 24393953993, 24420360420, 24446051791, 24471027877,
  24495288427, 24518833165, 24541661791, 24563773979, 24585169377, 24605847605, 24625808256, 24645050891, 24663575043, 24681380211,
  24698465861, 24714831424, 24730476294, 24745399827, 24759601337, 24773080098, 24785835338, 24797866241, 24809171941, 24819751521,
  24829604010, 24838728380, 24847123541, 24854788340, 24861721555, 24867921889, 24873387968, 24878118333, 24882111432, 24885365614,
  24887879118, 24889650063, 24890676432, 24890956055, 24890486588, 24889265477, 24887294844, 24884576857, 24881113564, 24876906852,
  24871958653, 24866270863, 24859846061, 24852685465, 24844790902, 24836164161, 24826806994, 24816721116, 24805908204, 24794369899,
  24782107803, 24769123436, 24755418325, 24740993961, 24725851796, 24709993246, 24693419686, 24676132408, 24658132713, 24639421863,
  24620001082, 24599871556, 24579034382, 24557490668, 24535241484, 24512287859, 24488630783, 24464271207, 24439210041, 24413448156,
  24386986328, 24359825347, 24331965962, 24303408880, 24274154767, 24244204247, 24213558577, 24182219529, 24150187469, 24117462832,
  24084045895, 24049936889, 24015136120, 23979643729, 23943459812, 23906585148, 23869019733, 23830763515, 23791816394, 23752178222,
  23711848801, 23670827883, 23629115302, 23586710707, 23543613694, 23499823807, 23455340675, 23410163731, 23364292353, 23317726006,
  23270463953, 23222505840, 23173850956, 23124498377, 23074447117, 23023696127, 22972244293, 22920090595, 22867233782, 22813672535,
  22759405463, 22704431102, 22648748088, 22592354803, 22535249553, 22477430561, 22418896232, 22359644760, 22299673848, 22238981530,
  22177565651, 22115423787, 22052553731, 21988952831, 21924618729, 21859548510, 21793739447, 21727188612, 21659892938, 21591849261,
  21523054253, 21453504417, 21383196136, 21312125641, 21240289002, 21167682138, 21094300749, 21020140539, 20945196818, 20869464688,
  20792939030, 20715614490, 20637485462, 20558546075, 20478790170, 20398211286, 20316802631, 20234557147, 20151467277, 20067525048,
  19982722032, 19897049300, 19810497371, 19723056156, 19634714888, 19545462069, 19455285281, 19364171118, 19272105029, 19179071117,
  19085051897, 18990027926, 18893977361, 18796875292, 18698692021, 18600033102, 18500906457, 18401298707, 18301190867, 18200590880,
  18099495864, 17997996515, 17895918532, 17793342201, 17690264511, 17586682409, 17482592799, 17377992543, 17272878460, 17167247323,
  17061089958, 16954408952, 16847200936, 16739462494, 16631190158, 16522380408, 16413023483, 16303121955, 16192672142, 16081670319,
  15970112678, 15857988897, 15745301535, 15632046628, 15518220120, 15403817903, 15288835802, 15173269574, 15057114902, 14940360472,
  14823008756, 14705055219, 14586495240, 14467324119, 14347537075, 14227217014, 14106432314, 13985001636, 13862934593, 13740210906,
  13616825075, 13492786887, 13368075254, 13242684382, 13116703389, 12990031081, 12862661278, 12734587704, 12605803922, 12476303376,
  12346079388, 12215142256, 12083467818, 11951048952, 11817878342, 11683966542, 11549287873, 11413834545, 11277617265, 11140609096,
  11002859231, 10864320811, 10724965581, 10584784535, 10443768395, 10301907665, 10159213455, 10015654854, 9871221580, 9725903093,
  9579688512, 9432589149, 9284570989, 9135622177, 8985730524, 8834917772, 8683154771, 8530376137, 8376622420, 8221867147,
  8066073203, 7909266447, 7751386719, 7592469443, 7432440223, 7271320261, 7109080765, 6945700913, 6781164794, 6615448135,
  6448525459, 6280377868, 6110981728, 5940312540, 5768346578, 5595051533, 5420423367, 5244406750, 5066969854, 4888079119,
  4707698812, 4525790738, 4342315118, 4157228396, 3970485147, 3782036032, 3591839605, 3399824002, 3205927424, 3010082844,
  2812216739, 2612248420, 2410089461, 2205641302, 1998798381, 1789429604, 1577394007, 1362529486, 1144646457, 923522398,
  698885649, 470404431, 237658279, 0]

private def c170_out : List Nat :=
[0, 160633391, 320656474, 480069107, 638871144, 797062435, 954642825, 1111612154, 1267970256, 1423716960,
  1578852090, 1733375463, 1887286888, 2040586169, 2193273102, 2345347473, 2496809061, 2647657654, 2797893051, 2947515063,
  3096523514, 3244918238, 3392699077, 3539865884, 3686418519, 3832356853, 3977680764, 4122390139, 4266484874, 4409964873,
  4552830047, 4695080317, 4836715609, 4977735859, 5118141009, 5257931008, 5397105813, 5535665387, 5673609700, 5810938729,
  5947652458, 6083750875, 6219233978, 6354101770, 6488354259, 6621991459, 6755013390, 6887420077, 7019211551, 7150387846,
  7280949003, 7410895066, 7540226085, 7668942114, 7797043211, 7924529439, 8051400865, 8177657560, 8303299598, 8428327058,
  8552740022, 8676538574, 8799722803, 8922292803, 9044248669, 9165590498, 9286318390, 9406432448, 9525932776, 9644819483,
  9763092678, 9880752472, 9997798979, 10114232314, 10230052594, 10345259937, 10459854462, 10573836291, 10687205545, 10799962346,
  10912106818, 11023639084, 11134559269, 11244867498, 11354563895, 11463648584, 11572121691, 11679983340, 11787233655, 11893872759,
  11999900776, 12105317827, 12210124033, 12314319513, 12417904386, 12520878769, 12623242777, 12724996527, 12826140140, 12926673733,
  13026597421, 13125911317, 13224615530, 13322710167, 13420195331, 13517071120, 13613337634, 13708994968, 13804043212, 13898482453,
  13992312772, 14085534246, 14178146948, 14270150945, 14361546299, 14452333068, 14542511302, 14632081048, 14721042346, 14809395230,
  14897139728, 14984275861, 15070803645, 15156723091, 15242034201, 15326736970, 15410831385, 15494317426, 15577195064, 15659464263,
  15741124976, 15822177149, 15902620718, 15982455610, 16061681741, 16140299019, 16218307341, 16295706593, 16372496651, 16448677379,
  16524248630, 16599210244, 16673562049, 16747303861, 16820435482, 16892956701, 16964867293, 17036167017, 17106855620, 17176932832,
  17246398367, 17315251923, 17383493182, 17451121807, 17518137443, 17584539718, 17650328238, 17715502591, 17780062344, 17844007042,
  17907336208, 17970049342, 18032145918, 18093625386, 18154487169, 18214730662, 18274355231, 18333360213, 18391744912, 18449508600,
  18506650513, 18563169850, 18619065771, 18674337395, 18728983797, 18783004005, 18836396996, 18889161694, 18941296966, 18992801614,
  19043674372, 19093913899, 19143518769, 19192487461, 19240818345, 19288509661, 19335562890, 19381979493, 19427761276, 19472910195,
  19517427637, 19561314972, 19604573525, 19647204628, 19689209595, 19730589720, 19771346278, 19811480501, 19850993627, 19889886875,
  19928161446, 19965818521, 20002859237, 20039284684, 20075095988, 20110294310, 20144880683, 20178856093, 20212221618, 20244978289,
  20277127146, 20308669350, 20339605846, 20369937530, 20399665308, 20428790124, 20457312845, 20485234319, 20512555374, 20539276819,
  20565399442, 20590924043, 20615851402, 20640182248, 20663917290, 20687057250, 20709602828, 20731554767, 20752913727, 20773680252,
  20793854930, 20813438329, 20832431547, 20850834649, 20868648173, 20885872636, 20902508533, 20918556339, 20934016508, 20948889472,
  20963175641, 20976875369, 20989989024, 21002516950, 21014459471, 21025816887, 21036589476, 21046777458, 21056381066, 21065400509,
  21073835974, 21081687625, 21088955563, 21095639904, 21101740740, 21107258138, 21112192141, 21116542767, 21120310010, 21123493837,
  21126094149, 21128110862, 21129543867, 21130393027, 21130658178, 21130339131, 21129436183, 21127950033, 21125880309, 21123226697,
  21119988767, 21116166057, 21111758167, 21106764575, 21101184727, 21095018598, 21088265566, 21080924978, 21072996147, 21064478352,
  21055370838, 21045672815, 21035383558, 21024502204, 21013027854, 21000959570, 20988296482, 20975037575, 20961181793, 20946728149,
  20931675503, 20916023013, 20899769564, 20882913883, 20865454650, 20847390499, 20828720016, 20809441860, 20789554517, 20769056420,
  20747945951, 20726221436, 20703881277, 20680923687, 20657346818, 20633148762, 20608327749, 20582881849, 20556808758, 20530106424,
  20502772651, 20474805038, 20446201350, 20416959011, 20387075668, 20356548545, 20325375006, 20293552261, 20261077415, 20227947495,
  20194159402, 20159709907, 20124595687, 20088813300, 20052359179, 20015229640, 19977420828, 19938928889, 19899749664, 19859878832,
  19819311899, 19778044187, 19736070820, 19693386717, 19649986569, 19605864832, 19561015702, 19515433166, 19469110822, 19422041942,
  19374219441, 19325635843, 19276283240, 19226153248, 19175236951, 19123524862, 19071006776, 19017671716, 18963507810, 18908502136,
  18852640530, 18795907301, 18738284878, 18679753277, 18620288445, 18560435812, 18500193638, 18439621762, 18378747430, 18317476220,
  18255806330, 18193731672, 18131254670, 18068373465, 18005086176, 17941390904, 17877281341, 17812759937, 17747824733, 17682473746,
  17616704975, 17550511875, 17483887816, 17416839840, 17349375074, 17281472907, 17213126480, 17144352340, 17075143596, 17005502786,
  16935451601, 16864954265, 16794003634, 16722602200, 16650757390, 16578456999, 16505698597, 16432479716, 16358797878, 16284650563,
  16210040325, 16134964616, 16059415682, 15983390867, 15906892759, 15829918669, 15752476518, 15674552923, 15596128898, 15517212381,
  15437800489, 15357983914, 15277588353, 15196694090, 15115298109, 15033397355, 14950988729, 14868069090, 14784635253, 14700683989,
  14616206119, 14531204228, 14445674944, 14359614846, 14273020463, 14185888273, 14098208509, 14009983740, 13921210282, 13831884404,
  13742002295, 13651553628, 13560540959, 13468960320, 13376807650, 13284078837, 13190769702, 13096875996, 13002393399, 12907310592,
  12811630043, 12715347209, 12618457466, 12520956109, 12422838351, 12324187093, 12225070708, 12125307851, 12024908130, 11923851259,
  11822131732, 11719759330, 11616712959, 11512986819, 11408670020, 11303661363, 11197954660, 11091543628, 10984421822, 10876582679,
  10768019513, 10658742615, 10548727814, 10437967979, 10326455786, 10214201781, 10101180275, 9987383468, 9872822059, 9757469099,
  9641373772, 9524489208, 9406787140, 9288258551, 9168894152, 9048684435, 8927640497, 8805731414, 8682946891, 8559276373,
  8434708965, 8309255964, 8182883341, 8055579223, 7927331404, 7798161609, 7668040669, 7536903183, 7404789679, 7271673664,
  7137518001, 7002348527, 6866105058, 6728822992, 6590427909, 6450940981, 6310333389, 6168584278, 6025677707, 5881589368,
  5736293748, 5589771911, 5442000182, 5292954019, 5142609650, 4990934715, 4837925125, 4683525492, 4527703927, 4370426804,
  4211658319, 4051360198, 3889492577, 3726011808, 3560872363, 3394024791, 3225427519, 3055008543, 2882705907, 2708452403,
  2532174305, 2353790687, 2173212848, 1990341901, 1805071895, 1617271259, 1426798430, 1233490538, 1037156975, 837573787,
  634467166, 427501751, 216249914, 0]

private def c171_out : List Nat :=
[0, 159061599, 317519890, 475374750, 632626052, 789273664, 945317447, 1100757259, 1255592951, 1409824368,
  1563451348, 1716473723, 1868891318, 2020703948, 2171911422, 2322513538, 2472510105, 2621900941, 2770685876, 2918864753,
  3066437423, 3213403746, 3359763591, 3505516835, 3650663364, 3795203072, 3939135861, 4082461640, 4225180328, 4367291850,
  4508796138, 4649693132, 4789982780, 4929665035, 5068739857, 5207207214, 5345067080, 5482319435, 5618964264, 5755001560,
  5890431322, 6025253554, 6159468267, 6293075477, 6426075205, 6558467477, 6690252325, 6821429785, 6951999897, 7081962707,
  7211318265, 7340066624, 7468207843, 7595741984, 7722669112, 7848989298, 7974702615, 8099809140, 8224308954, 8348202141,
  8471488787, 8594168981, 8716242818, 8837710394, 8958571806, 9078827154, 9198476540, 9317520069, 9435957847, 9553789983,
  9671016587, 9787637771, 9903653648, 10019064332, 10133869939, 10248070586, 10361666390, 10474657470, 10587043945, 10698825934,
  10810003558, 10920576936, 11030546189, 11139911437, 11248672799, 11356830395, 11464384345, 11571334766, 11677681777, 11783425495,
  11888566035, 11993103511, 12097038037, 12200369725, 12303098685, 12405225025, 12506748854, 12607670286, 12707989430, 12807706394,
  12906821283, 13005334198, 13103245237, 13200554494, 13297262060, 13393368026, 13488872477, 13583775495, 13678077157, 13771777536,
  13864876699, 13957374709, 14049271624, 14140567497, 14231262374, 14321356297, 14410849302, 14499741418, 14588032670, 14675723074,
  14762812642, 14849301379, 14935189284, 15020476350, 15105162560, 15189247891, 15272732311, 15355615780, 15437898250, 15519579664,
  15600659956, 15681139050, 15761016862, 15840293297, 15918968251, 15997041609, 16074513245, 16151383024, 16227650798, 16303316408,
  16378379682, 16452840436, 16526698474, 16599953586, 16672605549, 16744654126, 16816099065, 16886940099, 16957176947, 17026809311,
  17095836877, 17164259314, 17232076273, 17299287388, 17365892274, 17431890525, 17497281718, 17562065407, 17626241126, 17689808385,
  17752766672, 17815115451, 17876854159, 17937982207, 17998498979, 18058403830, 18117696084, 18176375036, 18234439945, 18291890036,
  18348724498, 18404942480, 18460543090, 18515525393, 18569888406, 18623631097, 18676752380, 18729251111, 18781126084, 18832376024,
  18882999580, 18932995319, 18982361712, 19031097123, 19079199784, 19126671127, 19173512566, 19219725857, 19265312905, 19310275051,
  19354613618, 19398329885, 19441425139, 19483900648, 19525757661, 19566997409, 19607621079, 19647629866, 19687024945, 19725807474,
  19763978592, 19801539393, 19838490926, 19874834274, 19910570557, 19945700767, 19980225851, 20014146846, 20047464743, 20080180542,
  20112295365, 20143810117, 20174725656, 20205042850, 20234762605, 20263885751, 20292413099, 20320345440, 20347683546, 20374428170,
  20400580075, 20426140006, 20451108657, 20475486703, 20499274830, 20522473704, 20545084034, 20567106446, 20588541452, 20609389607,
  20629651446, 20649328031, 20668419399, 20686926056, 20704848487, 20722187157, 20738942509, 20755114966, 20770704930, 20785712782,
  20800138846, 20813983460, 20827246940, 20839929581, 20852031654, 20863553410, 20874495040, 20884856750, 20894638722, 20903841116,
  20912464068, 20920507654, 20927971964, 20934857063, 20941162994, 20946889775, 20952037398, 20956605832, 20960595020, 20964004840,
  20966835184, 20969085919, 20970756885, 20971847896, 20972358739, 20972289686, 20971641409, 20970413515, 20968605669, 20966217419,
  20963248284, 20959697844, 20955565556, 20950850848, 20945553671, 20939673386, 20933209321, 20926160771, 20918526997, 20910307227,
  20901500653, 20892106534, 20882123990, 20871552105, 20860389926, 20848636566, 20836290995, 20823352142, 20809819005, 20795690430,
  20780965559, 20765643262, 20749722253, 20733201200, 20716078724, 20698353399, 20680023871, 20661088615, 20641546053, 20621394556,
  20600632439, 20579258095, 20557269726, 20534665475, 20511443426, 20487601799, 20463138656, 20438051686, 20412338830, 20385997885,
  20359026445, 20331422268, 20303182773, 20274305603, 20244787977, 20214627256, 20183820646, 20152365250, 20120258093, 20087496075,
  20054075966, 20019994443, 19985248065, 19949833267, 19913746367, 19876983513, 19839540854, 19801414236, 19762599343, 19723091689,
  19682886603, 19641979218, 19600364464, 19558037043, 19514991423, 19471221815, 19426722220, 19381486255, 19335507210, 19288778022,
  19241291238, 19193038975, 19144012879, 19094204064, 19043603078, 18992199755, 18939983160, 18886941470, 18833061816, 18778330094,
  18722730683, 18666246091, 18608856427, 18550537756, 18491833015, 18432740473, 18373258390, 18313446605, 18253332364, 18192821246,
  18131911448, 18070596881, 18008879970, 17946758856, 17884231659, 17821296478, 17757947006, 17694185694, 17630010581, 17565419686,
  17500411007, 17434977998, 17369114030, 17302826145, 17236121470, 17168979394, 17101393058, 17033379009, 16964930356, 16896049638,
  16826758544, 16757021299, 16686830759, 16616189416, 16545104697, 16473564397, 16401566086, 16329107296, 16256185549, 16182798325,
  16108948179, 16034632561, 15959843718, 15884578994, 15808840977, 15732626979, 15655944919, 15578781416, 15501117482, 15422961057,
  15344309256, 15265252773, 15185617304, 15105483132, 15024847242, 14943706579, 14862058044, 14779898496, 14697224750, 14614033577,
  14530315799, 14446073999, 14361304806, 14276004799, 14190170508, 14103798409, 14016878736, 13929414059, 13841400692, 13752834906,
  13663712888, 13574024313, 13483771736, 13392951188, 13301558610, 13209589889, 13117040845, 13023907230, 12930184724, 12835862008,
  12740941550, 12645418807, 12549289155, 12452547889, 12355190222, 12257299055, 12158942761, 12059939996, 11960300366, 11860003586,
  11759044151, 11657431841, 11555145562, 11452179513, 11348622806, 11244374240, 11139427628, 11033776687, 10927414972, 10820335920,
  10712532846, 10604016039, 10494761329, 10384761586, 10274009485, 10162515571, 10050254156, 9937217440, 9823416122, 9708823254,
  9593488018, 9477363545, 9360421568, 9242653071, 9124048764, 9004599138, 8884315291, 8763166299, 8641141867, 8518231440,
  8394424124, 8269731215, 8144118683, 8017574656, 7890086928, 7761677224, 7632316376, 7501938981, 7370585568, 7238229644,
  7104834072, 6970424689, 6834941311, 6698419337, 6560784345, 6422057509, 6282210008, 6141220989, 5999074510, 5855746263,
  5711210734, 5565448989, 5418437352, 5270151280, 5120567002, 4969652159, 4817402660, 4663763119, 4508701645, 4352184614,
  4194176220, 4034638191, 3873530661, 3710809983, 3546430629, 3380343148, 3212505967, 3042847082, 2871304537, 2697811124,
  2522293117, 2344669590, 2164851842, 1982740987, 1798231073, 1611190528, 1421477790, 1228929990, 1033356518, 834533422,
  632186892, 425981568, 215489822, 0]

private def c172_m0 : List Nat :=
[0, 156133337, 311674802, 466624293, 620981702, 774746914, 927919807, 1080500251, 1232488108, 1383883232,
  1534685467, 1684894665, 1834510689, 1983533408, 2131962701, 2279798457, 2427040575, 2573688964, 2719743539, 2865204222,
  3010070944, 3154343643, 3298022262, 3441106754, 3583597076, 3725493193, 3866795076, 4007502703, 4147616058, 4287135130,
  4426059915, 4564390414, 4702126634, 4839268587, 4975816291, 5111769768, 5247129047, 5381894160, 5516065147, 5649642050,
  5782624918, 5915013802, 6046808759, 6178009850, 6308617138, 6438630692, 6568050584, 6696876888, 6825109684, 6952749054,
  7079795083, 7206247860, 7332107476, 7457374025, 7582047604, 7706128314, 7829616256, 7952511535, 8074814257, 8196524533,
  8317642474, 8438168192, 8558101801, 8677443418, 8796193159, 8914351144, 9031917492, 9148892324, 9265275762, 9381067929,
  9496268948, 9610878944, 9724898041, 9838326363, 9951164036, 10063411185, 10175067934, 10286134409, 10396610733, 10506497031,
  10615793426, 10724500041, 10832616997, 10940144416, 11047082417, 11153431118, 11259190637, 11364361089, 11468942588, 11572935245,
  11676339171, 11779154475, 11881381261, 11983019637, 12084069712, 12184531592, 12284405380, 12383691176, 12482389077, 12580499175,
  12678021559, 12774956313, 12871303521, 12967063263, 13062235612, 13156820639, 13250818408, 13344228978, 13437052404, 13529288735,
  13620938014, 13712000279, 13802475562, 13892363889, 13981665280, 14070379748, 14158507300, 14246047936, 14333001651, 14419368432,
  14505148260, 14590341107, 14674946938, 14758965708, 14842397366, 14925241851, 15007499094, 15089169015, 15170251526, 15250746530,
  15330653918, 15409973573, 15488705366, 15566849159, 15644404802, 15721372133, 15797750980, 15873541157, 15948742466, 16023354696,
  16097377623, 16170811011, 16243654608, 16315908147, 16387571349, 16458643917, 16529125539, 16599015887, 16668314616, 16737021363,
  16805135748, 16872657372, 16939585815, 17005920640, 17071661387, 17136807577, 17201358707, 17265314251, 17328673660, 17391436358,
  17453601743, 17515169187, 17576138033, 17636507594, 17696277151, 17755445953, 17814013215, 17871978114, 17929339790, 17986097341,
  18042249822, 18097796242, 18152735561, 18207066686, 18260788467, 18313899692, 18366399081, 18418285281, 18469556854, 18520212271,
  18570249896, 18619667964, 18668467843, 18716650881, 18764218411, 18811171746, 18857512541, 18903242598, 18948363160, 18992875453,
  19036780661, 19080079973, 19122774563, 19164865585, 19206354176, 19247241430, 19287528449, 19327216317, 19366306100, 19404798846,
  19442695559, 19479997199, 19516704761, 19552819276, 19588341649, 19623272739, 19657613498, 19691364831, 19724527652, 19757102998,
  19789091690, 19820494503, 19851312223, 19881545674, 19911195604, 19940262743, 19968747801, 19996651472, 20023974429, 20050717357,
  20076880922, 20102465741, 20127472412, 20151901545, 20175753730, 20199029601, 20221729709, 20243854491, 20265404430, 20286379987,
  20306782150, 20326610885, 20345866627, 20364549791, 20382660770, 20400199939, 20417167651, 20433564239, 20449390015, 20464645236,
  20479330173, 20493445075, 20506990170, 20519965665, 20532371744, 20544208535, 20555476178, 20566174793, 20576304476, 20585865301,
  20594857281, 20603280445, 20611134797, 20618420319, 20625136968, 20631284678, 20636863358, 20641872892, 20646313099, 20650183815,
  20653484849, 20656215984, 20658376978, 20659967562, 20660987950, 20661438754, 20661319526, 20660629878, 20659369305, 20657537275,
  20655133313, 20652156827, 20648607193, 20644484309, 20639787486, 20634516002, 20628669103, 20622246003, 20615245880, 20607667881,
  20599511215, 20590774956, 20581458143, 20571559776, 20561078924, 20550014512, 20538365424, 20526130615, 20513308887, 20499899337,
  20485900794, 20471311930, 20456131371, 20440357698, 20423989444, 20407025217, 20389463451, 20371302531, 20352540789, 20333176503,
  20313208029, 20292633532, 20271451119, 20249658839, 20227254877, 20204237259, 20180603643, 20156351936, 20131479903, 20105985106,
  20079865272, 20053117790, 20025740271, 19997729907, 19969084029, 19939799817, 19909874345, 19879304612, 19848087493, 19816219733,
  19783697985, 19750518785, 19716678546, 19682173563, 19646999965, 19611153880, 19574631136, 19537427400, 19499538169, 19460958758,
  19421684286, 19381709669, 19341029599, 19299638533, 19257530675, 19214700019, 19171140177, 19126844436, 19081805732, 19036016615,
  18989469205, 18942155154, 18894065588, 18845191067, 18795521442, 18745045800, 18693752343, 18641628236, 18588659414, 18534830304,
  18480123473, 18424519102, 18367993351, 18311083236, 18253787051, 18196103065, 18138029538, 18079626309, 18020920624, 17961818062,
  17902316820, 17842410809, 17782102454, 17721389896, 17660271255, 17598744630, 17536803714, 17474450958, 17411684401, 17348502062,
  17284901939, 17220877486, 17156422074, 17091542745, 17026246626, 16960513106, 16894335326, 16827729833, 16760689736, 16693217574,
  16625335036, 16557006347, 16488224363, 16418991576, 16349315413, 16279183669, 16208593914, 16137543680, 16066030489, 15994051821,
  15921610231, 15848703169, 15775322882, 15701466714, 15627137253, 15552331811, 15477058307, 15401303360, 15325047982, 15248300113,
  15171056868, 15093408941, 15015182028, 14936456412, 14857229078, 14777496971, 14697256992, 14616506000, 14535240810, 14453458193,
  14371148971, 14288315727, 14204955090, 14121063639, 14036637904, 13951674361, 13866163244, 13780107123, 13693502312, 13606345082,
  13518631620, 13430351601, 13341507580, 13252095588, 13162111566, 13071551401, 12980410913, 12888685854, 12796371904, 12703457744,
  12609945842, 12515831655, 12421110559, 12325777849, 12229828738, 12133346127, 12036398389, 11938804180, 11840573106, 11741684882,
  11642134003, 11541930249, 11441052526, 11339495033, 11237346882, 11134506872, 11030968816, 10926726431, 10821773272, 10716102776,
  10609708258, 10502600007, 10394753853, 10286162666, 10176819121, 10066733763, 9955880904, 9844252744, 9731859982, 9618675670,
  9504748990, 9390033073, 9274499652, 9158139711, 9040943960, 8922902890, 8804027599, 8684287163, 8563671287, 8442169416,
  8319770656, 8196486303, 8072282327, 7947146856, 7821067684, 7694066536, 7566114244, 7437145405, 7307200548, 7176253180,
  7044266164, 6911265337, 6777190515, 6642077097, 6505850661, 6368532381, 6230093436, 6090512973, 5949775050, 5807855359,
  5664728386, 5520375197, 5374772116, 5227894600, 5079718878, 4930212591, 4779371648, 4627140663, 4473487745, 4318379270,
  4161779432, 4003649959, 3843950985, 3682638863, 3519668065, 3354989140, 3188560515, 3020310186, 2850176197, 2678091340,
  2503981889, 2327766918, 2149357726, 1968655427, 1785554069, 1599922080, 1411617898, 1220478654, 1026313738, 828899198,
  627961224, 423164456, 214081266, 0]

private def c172_out : List Nat :=
[0, 156131858, 311671850, 466619875, 620975824, 774739583, 927911029, 1080490033, 1232476457, 1383870155,
  1534670970, 1684878756, 1834493374, 1983514694, 2131942595, 2279776965, 2427017705, 2573664723, 2719717933, 2865177259,
  3010042631, 3154313986, 3297991269, 3441074432, 3583563432, 3725458234, 3866758809, 4007465135, 4147577196, 4287094982,
  4426018488, 4564347715, 4702082670, 4839223366, 4975769820, 5111722055, 5247080099, 5381843985, 5516013751, 5649589441,
  5782571103, 5914958789, 6046752555, 6177952462, 6308558574, 6438570960, 6567989691, 6696814842, 6825046492, 6952684724,
  7079729622, 7206181275, 7332039775, 7457305215, 7581977693, 7706057310, 7829544167, 7952438368, 8074740019, 8196449232,
  8317566118, 8438090789, 8558023359, 8677363944, 8796112661, 8914269629, 9031834968, 9148808799, 9265191243, 9380982424,
  9496182465, 9610791490, 9724809623, 9838236990, 9951073715, 10063319924, 10174975741, 10286041291, 10396516699, 10506402088,
  10615697582, 10724403303, 10832519373, 10940045913, 11046983043, 11153330881, 11259089544, 11364259148, 11468839807, 11572831632,
  11676234734, 11779049221, 11881275198, 11982912773, 12083962054, 12184423148, 12284296158, 12383581184, 12482278322, 12580387665,
  12677909301, 12774843315, 12871189791, 12966948808, 13062120440, 13156704757, 13250701824, 13344111700, 13436934439, 13529170091,
  13620818699, 13711880301, 13802354928, 13892242607, 13981543358, 14070257193, 14158384120, 14245924138, 14332877242, 14419243420,
  14505022653, 14590214913, 14674820164, 14758838362, 14842269455, 14925113383, 15007370076, 15089039455, 15170121431, 15250615907,
  15330522775, 15409841918, 15488573206, 15566716501, 15644271654, 15721238503, 15797616874, 15873406583, 15948607431, 16023219208,
  16097241690, 16170674640, 16243517806, 16315770922, 16387433707, 16458505866, 16528987086, 16598877040, 16668175382, 16736881750,
  16804995763, 16872517021, 16939445106, 17005779580, 17071519984, 17136665838, 17201216639, 17265171861, 17328530955, 17391293345,
  17453458430, 17515025581, 17575994141, 17636363423, 17696132708, 17755301245, 17813868249, 17871832898, 17929194330, 17985951644,
  18042103895, 18097650093, 18152589197, 18206920114, 18260641693, 18313752723, 18366251924, 18418137943, 18469409342, 18520064592,
  18570102057, 18619519972, 18668319704, 18716502602, 18764069999, 18811023208, 18857363883, 18903093826, 18948214281, 18992726474,
  19036631588, 19079930813, 19122625322, 19164716269, 19206204792, 19247091985, 19287378949, 19327066768, 19366156508, 19404649217,
  19442545900, 19479847516, 19516555060, 19552669563, 19588191929, 19623123019, 19657463783, 19691215127, 19724377966, 19756953335,
  19788942056, 19820344904, 19851162665, 19881396162, 19911046144, 19940113340, 19968598461, 19996502200, 20023825231, 20050568238,
  20076731888, 20102316797, 20127323564, 20151752798, 20175605090, 20198881072, 20221581297, 20243706202, 20265256268, 20286231958,
  20306634258, 20326463136, 20345719026, 20364402343, 20382513480, 20400052812, 20417020692, 20433417453, 20449243407, 20464498811,
  20479183936, 20493299031, 20506844323, 20519820020, 20532226306, 20544063308, 20555331168, 20566030004, 20576159913, 20585720968,
  20594713183, 20603136586, 20610991182, 20618276952, 20624993854, 20631141821, 20636720762, 20641730562, 20646171040, 20650042031,
  20653343344, 20656074763, 20658236045, 20659826921, 20660847606, 20661298710, 20661179787, 20660490448, 20659230188, 20657398475,
  20654994834, 20652018673, 20648469368, 20644346818, 20639650332, 20634379189, 20628532636, 20622109885, 20615110115, 20607532472,
  20599376166, 20590640272, 20581323827, 20571425833, 20560945357, 20549881324, 20538232620, 20525998198, 20513176861, 20499767706,
  20485769561, 20471181098, 20456000944, 20440227680, 20423859839, 20406896028, 20389334681, 20371174184, 20352412868, 20333049012,
  20313080971, 20292506910, 20271324937, 20249533100, 20227129585, 20204112417, 20180479255, 20156228005, 20131356432, 20105862098,
  20079742730, 20052995717, 20025618670, 19997608782, 19968963383, 19939679653, 19909754666, 19879185421, 19847968793, 19816101527,
  19783580277, 19750401578, 19716561842, 19682057366, 19646884278, 19611038706, 19574516478, 19537313261, 19499424552, 19460845665,
  19421571720, 19381597633, 19340918095, 19299527565, 19257420246, 19214590132, 19171030834, 19126735640, 19081697486, 19035908921,
  18989362066, 18942048573, 18893959567, 18845085609, 18795416550, 18744941476, 18693648590, 18641525056, 18588556811, 18534728280,
  18480022030, 18424418243, 18367893079, 18310983550, 18253687952, 18196004553, 18137931613, 18079528971, 18020823872, 17961721896,
  17902221240, 17842315815, 17782008047, 17721296076, 17660178021, 17598651982, 17536711652, 17474359482, 17411593512, 17348411759,
  17284812222, 17220788356, 17156333530, 17091454788, 17026159256, 16960426322, 16894249128, 16827644222, 16760604711, 16693133135,
  16625251184, 16556923082, 16488141685, 16418909484, 16349233908, 16279102751, 16208513583, 16137463935, 16065951330, 15993973249,
  15921532245, 15848625770, 15775246070, 15701390489, 15627061615, 15552256759, 15476983842, 15401229481, 15324974689, 15248227406,
  15170984748, 15093337407, 15015111080, 14936386050, 14857159303, 14777427782, 14697188390, 14616437985, 14535173382, 14453391351,
  14371082715, 14288250057, 14204890006, 14120999141, 14036573992, 13951611035, 13866100505, 13780044970, 13693440745, 13606284101,
  13518571226, 13430291793, 13341448358, 13252036952, 13162053516, 13071493937, 12980354035, 12888629563, 12796316200, 12703402626,
  12609891310, 12515777709, 12421057199, 12325725075, 12229776551, 12133294527, 12036347376, 11938753753, 11840523265, 11741635628,
  11642085335, 11541882167, 11441005030, 11339448124, 11237300559, 11134461136, 11030923667, 10926681869, 10821729297, 10716059388,
  10609665456, 10502557792, 10394712224, 10286121623, 10176778664, 10066693893, 9955841620, 9844214046, 9731821870, 9618638144,
  9504712050, 9389996719, 9274463885, 9158104530, 9040909365, 8922868882, 8803994178, 8684254328, 8563639038, 8442137754,
  8319739580, 8196455813, 8072252423, 7947117538, 7821038953, 7694038392, 7566086686, 7437118434, 7307174164, 7176227382,
  7044240953, 6911240712, 6777166476, 6642053644, 6505827794, 6368510100, 6230071741, 6090491864, 5949754527, 5807835422,
  5664709036, 5520356433, 5374753938, 5227877008, 5079701873, 4930196172, 4779355816, 4627125417, 4473473085, 4318365196,
  4161765944, 4003637057, 3843938670, 3682627135, 3519656924, 3354978585, 3188550546, 3020300804, 2850167401, 2678083130,
  2503974265, 2327759880, 2149351274, 1968649561, 1785548789, 1599917387, 1411613792, 1220475134, 1026310805, 828896851,
  627959464, 423163283, 214080680, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 523 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 393 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 94581510 95314700 1000000 tailC_130_1024 393 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 252732674504 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    252732674504 * 733190 ^ 80 ≤ 5 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 5 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 523, (runPrimalTours 523 130 1024 80 (gsInitList180 523)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 523) (b := 130) (epsP := 1024) (s_sub_b := 393) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 94581510) (bp := 95314700) (p := 733190) (q := 1000000)
    (D := 1000000000) (A := 252732674504) (B := 5) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 523 170 44000 5 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 353) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 523 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 352) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 523 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 351) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 523 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 351) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 523 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 523 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 523 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 523 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 523 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 523 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 523 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 523 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 156131853 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 523 W14_D_FIN W14_EPS_172 (runCone 523 w14OuterCone c172_out) = 156131853 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 156131853 D24 (1049089 * 1049089) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 523 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 523 523 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 523 523 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 523, (gsSchedUQ24_180 523 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 523 w14OuterStages = (runPrimalTours 523 172 W14_EPS_172 24 (runPrimalTours 523 171 W14_EPS_172 1 (runPrimalTours 523 170 W14_EPS_172 5 (runPrimalTours 523 130 W14_EPS_PRE 80 (gsInitList180 523))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 523 w14OuterStages = (runPrimalTours 523 172 44000 24 (runPrimalTours 523 171 44000 1 (runPrimalTours 523 170 44000 5 (runPrimalTours 523 130 1024 80 (gsInitList180 523))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 523, (runPrimalTours 523 170 44000 5 (runPrimalTours 523 130 1024 80 (gsInitList180 523))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 5 h_stage0_le r hr
  have h2 : ∀ r ≤ 523, (runPrimalTours 523 171 44000 1 (runPrimalTours 523 170 44000 5 (runPrimalTours 523 130 1024 80 (gsInitList180 523)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 523 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 523) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 523) (le_refl 523)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 523) (le_refl 523)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 156131853 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 523 W14_D_FIN W14_EPS_172
            (runCone 523 w14OuterCone (gsSchedUQ24_180 523 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 523 W14_D_FIN W14_EPS_172 (runCone 523 w14OuterCone c172_out) := hmono_n
      _ = 156131853 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((156131853 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1049089 * 1049089 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
