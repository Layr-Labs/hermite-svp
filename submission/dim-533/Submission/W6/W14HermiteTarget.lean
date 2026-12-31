import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 533` Hermite Multiplier (`gamma = 1144609 / 10000 = 114.460900`)

Certifies the complete Wave-16 outer schedule (`130x80 -> 170x6 -> 171x1 -> 172x24` + 2-sweep `172`-cone [343, 172] + closing `d_fin = 172`):
- Closing UQ24 exact value = `159055800` (`gamma_exact = 114.460780 <= 114.460900`).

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
def W14_GAMMA_NUM : Nat := 1144609
def W14_GAMMA_DEN : Nat := 10000

def w14OuterStages : List OuterStage :=
  [ .primal 130 80 W14_EPS_PRE
  , .primal 170 6 W14_EPS_172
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
[0, 1343772416, 2682493056, 4016161920, 5344779008, 6668344320, 7986857856, 9300319616, 10608729600, 11912087808,
  13210394240, 14503648896, 15791851776, 17075002880, 18353102208, 19626149760, 20894145536, 22157089536, 23414981760, 24667822208,
  25915610880, 27158347776, 28396032896, 29628666240, 30856247808, 32078777600, 33296255616, 34508681856, 35716056320, 36918379008,
  38115649920, 39307869056, 40495036416, 41677152000, 42854215808, 44026227840, 45193188096, 46355096576, 47511953280, 48663758208,
  49810511360, 50952212736, 52088862336, 53220460160, 54347006208, 55468500480, 56584942976, 57696333696, 58802672640, 59903959808,
  61000195200, 62091378816, 63177510656, 64258590720, 65334619008, 66405595520, 67471520256, 68532393216, 69588214400, 70638983808,
  71684701440, 72725367296, 73760981376, 74791543680, 75817054208, 76837512960, 77852919936, 78863275136, 79868578560, 80868830208,
  81864030080, 82854178176, 83839274496, 84819319040, 85794311808, 86764252800, 87729142016, 88688979456, 89643765120, 90593499008,
  91538181120, 92477811456, 93412390016, 94341916800, 95266391808, 96185815040, 97100186496, 98009506176, 98913774080, 99812990208,
  100707154560, 101596267136, 102480327936, 103359336960, 104233294208, 105102199680, 105966053376, 106824855296, 107678605440, 108527303808,
  109370950400, 110209545216, 111043088256, 111871579520, 112695019008, 113513406720, 114326742656, 115135026816, 115938259200, 116736439808,
  117529568640, 118317645696, 119100670976, 119878644480, 120651566208, 121419436160, 122182254336, 122940020736, 123692735360, 124440398208,
  125183009280, 125920568576, 126653076096, 127380531840, 128102935808, 128820288000, 129532588416, 130239837056, 130942033920, 131639179008,
  132331272320, 133018313856, 133700303616, 134377241600, 135049127808, 135715962240, 136377744896, 137034475776, 137686154880, 138332782208,
  138974357760, 139610881536, 140242353536, 140868773760, 141490142208, 142106458880, 142717723776, 143323936896, 143925098240, 144521207808,
  145112265600, 145698271616, 146279225856, 146855128320, 147425979008, 147991777920, 148552525056, 149108220416, 149658864000, 150204455808,
  150744995840, 151280484096, 151810920576, 152336305280, 152856638208, 153371919360, 153882148736, 154387326336, 154887452160, 155382526208,
  155872548480, 156357518976, 156837437696, 157312304640, 157782119808, 158246883200, 158706594816, 159161254656, 159610862720, 160055419008,
  160494923520, 160929376256, 161358777216, 161783126400, 162202423808, 162616669440, 163025863296, 163430005376, 163829095680, 164223134208,
  164612120960, 164996055936, 165374939136, 165748770560, 166117550208, 166481278080, 166839954176, 167193578496, 167542151040, 167885671808,
  168224140800, 168557558016, 168885923456, 169209237120, 169527499008, 169840709120, 170148867456, 170451974016, 170750028800, 171043031808,
  171330983040, 171613882496, 171891730176, 172164526080, 172432270208, 172694962560, 172952603136, 173205191936, 173452728960, 173695214208,
  173932647680, 174165029376, 174392359296, 174614637440, 174831863808, 175044038400, 175251161216, 175453232256, 175650251520, 175842219008,
  176029134720, 176210998656, 176387810816, 176559571200, 176726279808, 176887936640, 177044541696, 177196094976, 177342596480, 177484046208,
  177620444160, 177751790336, 177878084736, 177999327360, 178115518208, 178226657280, 178332744576, 178433780096, 178529763840, 178620695808,
  178706576000, 178787404416, 178863181056, 178933905920, 178999579008, 179060200320, 179115769856, 179166287616, 179211753600, 179252167808,
  179287530240, 179317840896, 179343099776, 179363306880, 179378462208, 179388565760, 179393617536, 179393617536, 179388565760, 179378462208,
  179363306880, 179343099776, 179317840896, 179287530240, 179252167808, 179211753600, 179166287616, 179115769856, 179060200320, 178999579008,
  178933905920, 178863181056, 178787404416, 178706576000, 178620695808, 178529763840, 178433780096, 178332744576, 178226657280, 178115518208,
  177999327360, 177878084736, 177751790336, 177620444160, 177484046208, 177342596480, 177196094976, 177044541696, 176887936640, 176726279808,
  176559571200, 176387810816, 176210998656, 176029134720, 175842219008, 175650251520, 175453232256, 175251161216, 175044038400, 174831863808,
  174614637440, 174392359296, 174165029376, 173932647680, 173695214208, 173452728960, 173205191936, 172952603136, 172694962560, 172432270208,
  172164526080, 171891730176, 171613882496, 171330983040, 171043031808, 170750028800, 170451974016, 170148867456, 169840709120, 169527499008,
  169209237120, 168885923456, 168557558016, 168224140800, 167885671808, 167542151040, 167193578496, 166839954176, 166481278080, 166117550208,
  165748770560, 165374939136, 164996055936, 164612120960, 164223134208, 163829095680, 163430005376, 163025863296, 162616669440, 162202423808,
  161783126400, 161358777216, 160929376256, 160494923520, 160055419008, 159610862720, 159161254656, 158706594816, 158246883200, 157782119808,
  157312304640, 156837437696, 156357518976, 155872548480, 155382526208, 154887452160, 154387326336, 153882148736, 153371919360, 152856638208,
  152336305280, 151810920576, 151280484096, 150744995840, 150204455808, 149658864000, 149108220416, 148552525056, 147991777920, 147425979008,
  146855128320, 146279225856, 145698271616, 145112265600, 144521207808, 143925098240, 143323936896, 142717723776, 142106458880, 141490142208,
  140868773760, 140242353536, 139610881536, 138974357760, 138332782208, 137686154880, 137034475776, 136377744896, 135715962240, 135049127808,
  134377241600, 133700303616, 133018313856, 132331272320, 131639179008, 130942033920, 130239837056, 129532588416, 128820288000, 128102935808,
  127380531840, 126653076096, 125920568576, 125183009280, 124440398208, 123692735360, 122940020736, 122182254336, 121419436160, 120651566208,
  119878644480, 119100670976, 118317645696, 117529568640, 116736439808, 115938259200, 115135026816, 114326742656, 113513406720, 112695019008,
  111871579520, 111043088256, 110209545216, 109370950400, 108527303808, 107678605440, 106824855296, 105966053376, 105102199680, 104233294208,
  103359336960, 102480327936, 101596267136, 100707154560, 99812990208, 98913774080, 98009506176, 97100186496, 96185815040, 95266391808,
  94341916800, 93412390016, 92477811456, 91538181120, 90593499008, 89643765120, 88688979456, 87729142016, 86764252800, 85794311808,
  84819319040, 83839274496, 82854178176, 81864030080, 80868830208, 79868578560, 78863275136, 77852919936, 76837512960, 75817054208,
  74791543680, 73760981376, 72725367296, 71684701440, 70638983808, 69588214400, 68532393216, 67471520256, 66405595520, 65334619008,
  64258590720, 63177510656, 62091378816, 61000195200, 59903959808, 58802672640, 57696333696, 56584942976, 55468500480, 54347006208,
  53220460160, 52088862336, 50952212736, 49810511360, 48663758208, 47511953280, 46355096576, 45193188096, 44026227840, 42854215808,
  41677152000, 40495036416, 39307869056, 38115649920, 36918379008, 35716056320, 34508681856, 33296255616, 32078777600, 30856247808,
  29628666240, 28396032896, 27158347776, 25915610880, 24667822208, 23414981760, 22157089536, 20894145536, 19626149760, 18353102208,
  17075002880, 15791851776, 14503648896, 13210394240, 11912087808, 10608729600, 9300319616, 7986857856, 6668344320, 5344779008,
  4016161920, 2682493056, 1343772416, 0]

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
[0, 192459836, 384200374, 575221618, 765523571, 955106236, 1143969614, 1332113706, 1519538513, 1706244033,
  1892230264, 2077497202, 2262044844, 2445873184, 2628982214, 2811371926, 2993042309, 3173993352, 3354225041, 3533737361,
  3712530295, 3890603826, 4067957935, 4244592603, 4420507809, 4595703533, 4770179753, 4943936447, 5116973593, 5289291169,
  5460889152, 5631767520, 5801926251, 5971365322, 6140084711, 6308084397, 6475364359, 6641924576, 6807765028, 6972885695,
  7137286560, 7300967604, 7463928810, 7626170163, 7787691647, 7948493248, 8108574954, 8267936752, 8426578632, 8584500584,
  8741702600, 8898184673, 9053946797, 9208988968, 9363311183, 9516913440, 9669795739, 9821958080, 9973400467, 10124122903,
  10274125394, 10423407947, 10571970571, 10719813276, 10866936074, 11013338978, 11159022003, 11303985164, 11448228480, 11591751969,
  11734555652, 11876639551, 12018003689, 12158648090, 12298572781, 12437777788, 12576263140, 12714028866, 12851074997, 12987401565,
  13123008602, 13257896141, 13392064217, 13525512865, 13658242122, 13790252024, 13921542609, 14052113915, 14181965980, 14311098844,
  14439512545, 14567207124, 14694182620, 14820439073, 14945976523, 15070795010, 15194894574, 15318275254, 15440937089, 15562880117,
  15684104376, 15804609903, 15924396735, 16043464906, 16161814451, 16279445402, 16396357792, 16512551650, 16628027004, 16742783881,
  16856822306, 16970142301, 17082743886, 17194627078, 17305791893, 17416238343, 17525966437, 17634976182, 17743267579, 17850840628,
  17957695324, 18063831658, 18169249616, 18273949181, 18377930330, 18481193036, 18583737265, 18685562978, 18786670131, 18887058673,
  18986728546, 19085679685, 19183912017, 19281425463, 19378219935, 19474295335, 19569651558, 19664288487, 19758205996, 19851403948,
  19943882194, 20035640572, 20126678908, 20216997013, 20306594684, 20395471700, 20483627822, 20571062830, 20657776523, 20743768716,
  20829039240, 20913587943, 20997414688, 21080519359, 21162901851, 21244562073, 21325499949, 21405715417, 21485208428, 21563978947,
  21642026952, 21719352433, 21795955391, 21871835841, 21946993808, 22021429327, 22095142445, 22168133219, 22240401716, 22311948011,
  22382772189, 22452874344, 22522254579, 22590913002, 22658849732, 22726064893, 22792558617, 22858331042, 22923382313, 22987712581,
  23051322001, 23114210734, 23176378946, 23237826807, 23298554491, 23358562177, 23417850046, 23476418287, 23534267103, 23591396696,
  23647807272, 23703499036, 23758472194, 23812726952, 23866263516, 23919082092, 23971182889, 24022566115, 24073231976, 24123180675,
  24172412413, 24220927388, 24268725794, 24315807823, 24362173663, 24407823496, 24452757500, 24496975849, 24540478711, 24583266248,
  24625338616, 24666695965, 24707338441, 24747266183, 24786479323, 24824977983, 24862762276, 24899832306, 24936188169, 24971829949,
  25006757721, 25040971548, 25074471481, 25107257560, 25139329813, 25170688254, 25201332884, 25231263691, 25260480650, 25288983717,
  25316772835, 25343847929, 25370208908, 25395855663, 25420788067, 25445005975, 25468509220, 25491297616, 25513370956, 25534729011,
  25555371530, 25575298237, 25594508831, 25613002988, 25630780355, 25647840552, 25664183172, 25679807776, 25694713897, 25708901034,
  25722368653, 25735116185, 25747143024, 25758448526, 25769032005, 25778892735, 25788029944, 25796442816, 25804130485, 25811092034,
  25817326492, 25822832831, 25827609961, 25831656729, 25834971912, 25837554215, 25839402263, 25840514596, 25840889664, 25840525815,
  25839421288, 25837574202, 25834982540, 25831644132, 25827556634, 25822717491, 25817128827, 25810792809, 25803711485, 25795886741,
  25787320511, 25778014690, 25767971857, 25757193230, 25745680636, 25733435864, 25720460666, 25706756757, 25692325814, 25677169478,
  25661289351, 25644686952, 25627363810, 25609321415, 25590561219, 25571084637, 25550893046, 25529987737, 25508370011, 25486041130,
  25463002318, 25439254761, 25414799556, 25389637811, 25363770596, 25337198940, 25309923833, 25281946226, 25253267029, 25223887113,
  25193807254, 25163028242, 25131550826, 25099375713, 25066503569, 25032935018, 24998671316, 24963714237, 24928064146, 24891721478,
  24854686510, 24816959473, 24778540673, 24739430251, 24699628302, 24659135607, 24617952161, 24576077912, 24533512760, 24490256557,
  24446309105, 24401670156, 24356339544, 24310316917, 24263601873, 24216193955, 24168092792, 24119297817, 24069808408, 24019624031,
  23968743947, 23917167803, 23864894888, 23811924278, 23758254987, 23703885966, 23648816101, 23593044372, 23536569528, 23479390250,
  23421505147, 23362912755, 23303611709, 23243600393, 23182877112, 23121440089, 23059287729, 22996418226, 22932829283, 22868518934,
  22803485024, 22737725129, 22671237042, 22604018111, 22536065978, 22467377728, 22397950634, 22327781767, 22256868062, 22185206353,
  22112793314, 22039625447, 21965699135, 21891010609, 21815555939, 21739331044, 21662331624, 21584553383, 21505991631, 21426641470,
  21346497781, 21265555210, 21183808151, 21101250733, 21017876797, 20933679882, 20848653196, 20762789681, 20676081780, 20588521520,
  20500100473, 20410809709, 20320639749, 20229580504, 20137621205, 20044750355, 19950955536, 19856223342, 19760539222, 19663887279,
  19566250028, 19467608026, 19367939430, 19267219330, 19165418028, 19063141077, 18960396401, 18857170620, 18753444749, 18649226730,
  18544513683, 18439396303, 18333700289, 18227505927, 18120810206, 18013610072, 17905902431, 17797684144, 17688952030, 17579702862,
  17469927466, 17359628428, 17248802381, 17137445907, 17025555540, 16913127759, 16800152803, 16686633244, 16572565400, 16457945546,
  16342769874, 16227028062, 16110722669, 15993849731, 15876405192, 15758384944, 15639784812, 15520600553, 15400827850, 15280455389,
  15159485643, 15037914075, 14915736065, 14792946913, 14669541838, 14545603746, 14421201015, 14296152306, 14170467232, 14044125514,
  13917121652, 13789465433, 13661135769, 13532126866, 13402527842, 13272237503, 13141249669, 13009558064, 12877156251, 12744037674,
  12610195655, 12475640492, 12340348023, 12204311126, 12067522485, 11929992654, 11791695954, 11652624594, 11512789283, 11372163083,
  11230795187, 11088638736, 10945665475, 10801866398, 10657232227, 10511753466, 10365441225, 10218264592, 10070213287, 9921276768,
  9771444156, 9620726762, 9469090571, 9316523728, 9163014044, 9008583261, 8853202229, 8696805565, 8539433817, 8381060513,
  8221648537, 8061223750, 7899725991, 7737190684, 7573543433, 7408805440, 7242947913, 7075950029, 6907795879, 6738461189,
  6567920481, 6396154859, 6223140688, 6048853469, 5873269476, 5696356400, 5518110203, 5338475555, 5157420628, 4974911862,
  4790913524, 4605387419, 4418293768, 4229589015, 4039227735, 3847160589, 3653346131, 3457712497, 3260197888, 3060735277,
  2859251141, 2655664791, 2449887801, 2241821611, 2031360659, 1818373851, 1602720223, 1384237671, 1162736611, 937994521,
  709739741, 477640492, 241276309, 0]

private def eVec130 : List Nat :=
[0, 8567591, 17108401, 25622200, 34108758, 42567847, 50999239, 59402712, 67778040, 76125003,
  84443382, 92732957, 100993514, 109224835, 117426710, 125598926, 133741273, 141853544, 149935532, 157987032,
  166007841, 173997758, 181956584, 189884120, 197780171, 205644542, 213477040, 221277475, 229045658, 236781401,
  244484519, 252154828, 259792147, 267396296, 274967095, 282504370, 290007944, 297477646, 304913305, 312314751,
  319681817, 327014339, 334312151, 341575094, 348803006, 355995729, 363153109, 370274990, 377361219, 384411648,
  391426126, 398404506, 405346645, 412252399, 419121625, 425954186, 432749944, 439508762, 446230507, 452915047,
  459562251, 466171992, 472744143, 479278580, 485775178, 492233819, 498654381, 505036749, 511380806, 517686439,
  523953537, 530181988, 536371685, 542522522, 548634393, 554707196, 560740830, 566735195, 572690195, 578605733,
  584481715, 590318049, 596114645, 601871415, 607588270, 613265126, 618901899, 624498507, 630054872, 635570913,
  641046555, 646481722, 651876342, 657230342, 662543652, 667816206, 673047935, 678238775, 683388663, 688497536,
  693565336, 698592003, 703577480, 708521713, 713424648, 718286232, 723106416, 727885150, 732622388, 737318083,
  741972190, 746584669, 751155476, 755684573, 760171922, 764617485, 769021228, 773383117, 777703120, 781981205,
  786217345, 790411511, 794563676, 798673815, 802741906, 806767926, 810751854, 814693671, 818593359, 822450901,
  826266282, 830039488, 833770508, 837459328, 841105941, 844710336, 848272507, 851792449, 855270155, 858705624,
  862098852, 865449839, 868758586, 872025093, 875249365, 878431404, 881571217, 884668811, 887724196, 890737385,
  893708391, 896637234, 899523931, 902368504, 905170977, 907931375, 910649727, 913326061, 915960411, 918552811,
  921103295, 923611902, 926078671, 928503645, 930886866, 933228380, 935528234, 937786476, 940003158, 942178330,
  944312048, 946404366, 948455341, 950465033, 952433500, 954360806, 956247013, 958092185, 959896389, 961659692,
  963382163, 965063873, 966704892, 968305294, 969865153, 971384544, 972863544, 974302231, 975700684, 977058983,
  978377209, 979655446, 980893775, 982092284, 983251056, 984370179, 985449740, 986489829, 987490535, 988451949,
  989374163, 990257268, 991101360, 991906531, 992672877, 993400494, 994089479, 994739930, 995351945, 995925623,
  996461065, 996958370, 997417641, 997838980, 998222488, 998568270, 998876430, 999147073, 999380303, 999576227,
  999734951, 999856582, 999941229, 999988999, 1000000000, 999974343, 999912136, 999813490, 999678516, 999507325,
  999300028, 999056737, 998777564, 998462624, 998112028, 997725890, 997304324, 996847444, 996355366, 995828203,
  995266071, 994669086, 994037364, 993371021, 992670172, 991934935, 991165427, 990361764, 989524065, 988652446,
  987747025, 986807921, 985835252, 984829135, 983789690, 982717035, 981611289, 980472570, 979300999, 978096693,
  976859773, 975590357, 974288566, 972954519, 971588335, 970190134, 968760037, 967298162, 965804630, 964279560,
  962723073, 961135288, 959516326, 957866306, 956185349, 954473574, 952731219, 950958518, 949155706, 947323013,
  945460669, 943568904, 941647942, 939698009, 937719328, 935712119, 933676602, 931612995, 929521514, 927402373,
  925255785, 923081961, 920881111, 918653442, 916399162, 914118474, 911811581, 909478686, 907119989, 904735687,
  902325977, 899891056, 897431117, 894946353, 892436954, 889903111, 887345010, 884762839, 882156783, 879527025,
  876873748, 874197133, 871497359, 868774605, 866029047, 863260861, 860470220, 857657298, 854822265, 851965293,
  849086549, 846186201, 843264416, 840321357, 837357190, 834372076, 831366176, 828339651, 825292658, 822225356,
  819137901, 816030447, 812903148, 809756158, 806589627, 803403706, 800198545, 796974290, 793731089, 790469088,
  787188431, 783889262, 780571723, 777235955, 773882099, 770510294, 767120678, 763713388, 760288560, 756846329,
  753386828, 749910191, 746416549, 742906033, 739378773, 735834898, 732274536, 728697813, 725104855, 721495787,
  717870733, 714229816, 710573158, 706900880, 703213103, 699509945, 695791525, 692057959, 688309366, 684545860,
  680767556, 676974568, 673167008, 669344990, 665508623, 661658019, 657793287, 653914536, 650021873, 646115406,
  642195240, 638261482, 634314235, 630353604, 626379691, 622392598, 618392427, 614379279, 610353253, 606314449,
  602262964, 598198897, 594122343, 590033400, 585932162, 581818724, 577693179, 573555622, 569406144, 565244837,
  561071792, 556887099, 552690848, 548483128, 544264028, 540044928, 535825827, 531606726, 527387625, 523168524,
  518949423, 514730322, 510511221, 506292120, 502073019, 497853918, 493634817, 489415716, 485196615, 480977514,
  476758413, 472539312, 468320211, 464101110, 459882009, 455662908, 451443807, 447224706, 443005605, 438786504,
  434567403, 430348302, 426129201, 421910100, 417690999, 413471898, 409252797, 405033696, 400814595, 396595494,
  392376393, 388157292, 383938191, 379719090, 375499989, 371280888, 367061787, 362842686, 358623585, 354404484,
  350185383, 345966282, 341747181, 337528080, 333308979, 329089878, 324870777, 320651676, 316432575, 312213474,
  307994373, 303775272, 299556171, 295337070, 291117969, 286898868, 282679767, 278460666, 274241565, 270022464,
  265803363, 261584262, 257365161, 253146060, 248926959, 244707858, 240488757, 236269656, 232050555, 227831454,
  223612353, 219393252, 215174151, 210955050, 206735949, 202516848, 198297747, 194078646, 189859545, 185640444,
  181421343, 177202242, 172983141, 168764040, 164544939, 160325838, 156106737, 151887636, 147668535, 143449434,
  139230333, 135011232, 130792131, 126573030, 122353929, 118134828, 113915727, 109696626, 105477525, 101258424,
  97039323, 92820222, 88601121, 84382020, 80162919, 75943818, 71724717, 67505616, 63286515, 59067414,
  54848313, 50629212, 46410111, 42191010, 37971909, 33752808, 29533707, 25314606, 21095505, 16876404,
  12657303, 8438202, 4219101, 0]

private def u130 : List Nat :=
[0, 192459837, 384200375, 575221619, 765523572, 955106237, 1143969615, 1332113707, 1519538514, 1706244034,
  1892230266, 2077497204, 2262044846, 2445873186, 2628982216, 2811371928, 2993042311, 3173993354, 3354225043, 3533737363,
  3712530297, 3890603829, 4067957938, 4244592606, 4420507812, 4595703536, 4770179756, 4943936450, 5116973596, 5289291172,
  5460889155, 5631767524, 5801926255, 5971365326, 6140084715, 6308084401, 6475364363, 6641924580, 6807765032, 6972885699,
  7137286564, 7300967608, 7463928815, 7626170168, 7787691652, 7948493253, 8108574959, 8267936757, 8426578637, 8584500589,
  8741702605, 8898184678, 9053946802, 9208988973, 9363311189, 9516913446, 9669795745, 9821958086, 9973400473, 10124122909,
  10274125400, 10423407953, 10571970577, 10719813282, 10866936080, 11013338984, 11159022009, 11303985171, 11448228487, 11591751976,
  11734555659, 11876639558, 12018003696, 12158648097, 12298572788, 12437777795, 12576263147, 12714028873, 12851075004, 12987401572,
  13123008610, 13257896149, 13392064225, 13525512873, 13658242130, 13790252032, 13921542617, 14052113923, 14181965988, 14311098852,
  14439512553, 14567207132, 14694182628, 14820439081, 14945976531, 15070795019, 15194894583, 15318275263, 15440937098, 15562880126,
  15684104385, 15804609912, 15924396744, 16043464915, 16161814460, 16279445411, 16396357801, 16512551659, 16628027013, 16742783890,
  16856822315, 16970142310, 17082743896, 17194627088, 17305791903, 17416238353, 17525966447, 17634976192, 17743267589, 17850840638,
  17957695334, 18063831668, 18169249626, 18273949191, 18377930340, 18481193046, 18583737275, 18685562988, 18786670141, 18887058683,
  18986728556, 19085679695, 19183912028, 19281425474, 19378219946, 19474295346, 19569651569, 19664288498, 19758206007, 19851403959,
  19943882205, 20035640583, 20126678919, 20216997024, 20306594695, 20395471711, 20483627833, 20571062841, 20657776534, 20743768727,
  20829039251, 20913587954, 20997414699, 21080519370, 21162901862, 21244562084, 21325499960, 21405715428, 21485208439, 21563978959,
  21642026964, 21719352445, 21795955403, 21871835853, 21946993820, 22021429339, 22095142457, 22168133231, 22240401728, 22311948023,
  22382772201, 22452874356, 22522254591, 22590913014, 22658849744, 22726064905, 22792558629, 22858331054, 22923382325, 22987712593,
  23051322013, 23114210746, 23176378958, 23237826819, 23298554503, 23358562189, 23417850058, 23476418299, 23534267115, 23591396708,
  23647807284, 23703499048, 23758472206, 23812726964, 23866263528, 23919082104, 23971182901, 24022566127, 24073231988, 24123180687,
  24172412425, 24220927400, 24268725806, 24315807835, 24362173675, 24407823508, 24452757512, 24496975861, 24540478723, 24583266260,
  24625338628, 24666695977, 24707338453, 24747266195, 24786479335, 24824977995, 24862762288, 24899832318, 24936188181, 24971829961,
  25006757733, 25040971560, 25074471493, 25107257572, 25139329825, 25170688266, 25201332896, 25231263703, 25260480662, 25288983729,
  25316772847, 25343847941, 25370208920, 25395855675, 25420788079, 25445005987, 25468509232, 25491297628, 25513370968, 25534729023,
  25555371542, 25575298249, 25594508843, 25613003000, 25630780367, 25647840564, 25664183184, 25679807788, 25694713909, 25708901046,
  25722368665, 25735116197, 25747143036, 25758448538, 25769032017, 25778892747, 25788029956, 25796442828, 25804130497, 25811092046,
  25817326504, 25822832843, 25827609973, 25831656741, 25834971924, 25837554227, 25839402275, 25840514608, 25840889676, 25840525827,
  25839421300, 25837574214, 25834982552, 25831644144, 25827556646, 25822717503, 25817128839, 25810792821, 25803711497, 25795886753,
  25787320523, 25778014702, 25767971869, 25757193242, 25745680648, 25733435876, 25720460678, 25706756769, 25692325826, 25677169490,
  25661289363, 25644686964, 25627363822, 25609321427, 25590561230, 25571084648, 25550893057, 25529987748, 25508370022, 25486041141,
  25463002329, 25439254772, 25414799567, 25389637822, 25363770607, 25337198951, 25309923844, 25281946237, 25253267040, 25223887124,
  25193807265, 25163028253, 25131550837, 25099375724, 25066503580, 25032935029, 24998671327, 24963714248, 24928064157, 24891721489,
  24854686521, 24816959484, 24778540684, 24739430262, 24699628313, 24659135618, 24617952171, 24576077922, 24533512770, 24490256567,
  24446309115, 24401670166, 24356339554, 24310316927, 24263601883, 24216193965, 24168092802, 24119297827, 24069808418, 24019624041,
  23968743957, 23917167813, 23864894898, 23811924288, 23758254997, 23703885976, 23648816111, 23593044382, 23536569538, 23479390260,
  23421505157, 23362912764, 23303611718, 23243600402, 23182877121, 23121440098, 23059287738, 22996418235, 22932829292, 22868518943,
  22803485033, 22737725138, 22671237051, 22604018120, 22536065987, 22467377737, 22397950643, 22327781776, 22256868071, 22185206362,
  22112793323, 22039625456, 21965699144, 21891010618, 21815555947, 21739331052, 21662331632, 21584553391, 21505991639, 21426641478,
  21346497789, 21265555218, 21183808159, 21101250741, 21017876805, 20933679890, 20848653204, 20762789689, 20676081788, 20588521528,
  20500100481, 20410809717, 20320639757, 20229580512, 20137621213, 20044750362, 19950955543, 19856223349, 19760539229, 19663887286,
  19566250035, 19467608033, 19367939437, 19267219337, 19165418035, 19063141084, 18960396408, 18857170627, 18753444756, 18649226737,
  18544513690, 18439396310, 18333700296, 18227505934, 18120810213, 18013610078, 17905902437, 17797684150, 17688952036, 17579702868,
  17469927472, 17359628434, 17248802387, 17137445913, 17025555546, 16913127765, 16800152809, 16686633250, 16572565406, 16457945552,
  16342769880, 16227028068, 16110722675, 15993849737, 15876405198, 15758384949, 15639784817, 15520600558, 15400827855, 15280455394,
  15159485648, 15037914080, 14915736070, 14792946918, 14669541843, 14545603751, 14421201020, 14296152311, 14170467237, 14044125519,
  13917121657, 13789465438, 13661135774, 13532126871, 13402527846, 13272237507, 13141249673, 13009558068, 12877156255, 12744037678,
  12610195659, 12475640496, 12340348027, 12204311130, 12067522489, 11929992658, 11791695958, 11652624598, 11512789287, 11372163087,
  11230795191, 11088638740, 10945665479, 10801866402, 10657232230, 10511753469, 10365441228, 10218264595, 10070213290, 9921276771,
  9771444159, 9620726765, 9469090574, 9316523731, 9163014047, 9008583264, 8853202232, 8696805568, 8539433820, 8381060516,
  8221648540, 8061223753, 7899725994, 7737190687, 7573543435, 7408805442, 7242947915, 7075950031, 6907795881, 6738461191,
  6567920483, 6396154861, 6223140690, 6048853471, 5873269478, 5696356402, 5518110205, 5338475557, 5157420630, 4974911864,
  4790913526, 4605387421, 4418293770, 4229589017, 4039227736, 3847160590, 3653346132, 3457712498, 3260197889, 3060735278,
  2859251142, 2655664792, 2449887802, 2241821612, 2031360660, 1818373852, 1602720224, 1384237672, 1162736612, 937994522,
  709739742, 477640493, 241276310, 0]

private def c170_out : List Nat :=
[0, 162488316, 324371865, 485650570, 646324351, 806393126, 965856810, 1124715314, 1282968547, 1440616412,
  1597658811, 1754095640, 1909926793, 2065152158, 2219771619, 2373785055, 2527192341, 2679993345, 2832187931, 2983775957,
  3134757275, 3285131729, 3434899158, 3584059392, 3732612253, 3880557556, 4027895106, 4174624717, 4320746214, 4466259434,
  4611164225, 4755460444, 4899147959, 5042226645, 5184696386, 5326557074, 5467808610, 5608450903, 5748483869, 5887907433,
  6026721527, 6164926091, 6302521072, 6439506423, 6575882105, 6711648086, 6846804341, 6981350850, 7115287601, 7248614586,
  7381331805, 7513439264, 7644936975, 7775824956, 7906103231, 8035771827, 8164830779, 8293280125, 8421119909, 8548350179,
  8674970987, 8800982391, 8926384452, 9051177236, 9175360812, 9298935254, 9421900640, 9544257050, 9666004569, 9787143285,
  9907673290, 10027594677, 10146907543, 10265611991, 10383708124, 10501196046, 10618075865, 10734347692, 10850011638, 10965067817,
  11079516345, 11193357340, 11306590921, 11419217209, 11531236326, 11642648395, 11753453540, 11863651887, 11973243561, 12082228689,
  12190607398, 12298379816, 12405546069, 12512106286, 12618060594, 12723409120, 12828151991, 12932289333, 13035821272, 13138747934,
  13241069442, 13342785920, 13443897489, 13544404270, 13644306381, 13743603940, 13842297063, 13940385865, 14037870467, 14134750986,
  14231027537, 14326700231, 14421769177, 14516234479, 14610096239, 14703354555, 14796009523, 14888061236, 14979509783, 15070355248,
  15160597709, 15250237241, 15339273913, 15427707790, 15515538931, 15602767389, 15689393212, 15775416443, 15860837117, 15945655264,
  16029870908, 16113484066, 16196494750, 16278902965, 16360708708, 16441911970, 16522512733, 16602510971, 16681906650, 16760699728,
  16838890153, 16916477865, 16993462793, 17069844859, 17145623973, 17220800036, 17295372938, 17369342559, 17442708769, 17515471424,
  17587630370, 17659185441, 17730136457, 17800483227, 17870225545, 17939363193, 18007895938, 18075823532, 18143145713, 18209862204,
  18275972710, 18341476922, 18406374513, 18470665137, 18534348432, 18597424016, 18659891487, 18721750424, 18783000386, 18843640908,
  18903671505, 18963091666, 19021900858, 19080098520, 19137684066, 19194656882, 19251016325, 19306761721, 19361892366, 19416407521,
  19470306412, 19523588229, 19576252122, 19628297199, 19679722525, 19730527117, 19780709943, 19830269917, 19879205895, 19927516668,
  19975200960, 20022257419, 20068684609, 20114480997, 20159644944, 20204174678, 20248071648, 20291337285, 20333973364, 20375981808,
  20417363975, 20458121204, 20498254790, 20537766034, 20576656220, 20614926612, 20652578457, 20689612955, 20726031316, 20761834730,
  20797024368, 20831601384, 20865566884, 20898921931, 20931667623, 20963805092, 20995335342, 21026259333, 21056578115, 21086292691,
  21115404074, 21143913398, 21171821580, 21199129490, 21225838007, 21251948049, 21277460456, 21302376050, 21326695632, 21350419986,
  21373549874, 21396086071, 21418029330, 21439380356, 21460139833, 21480308457, 21499886904, 21518875892, 21537276056, 21555087916,
  21572312036, 21588948959, 21604999759, 21620464478, 21635343629, 21649637706, 21663347182, 21676472507, 21689014112, 21700972406,
  21712347776, 21723140554, 21733351084, 21742979689, 21752026670, 21760492305, 21768376850, 21775680502, 21782403473, 21788545950,
  21794108099, 21799090061, 21803491917, 21807313761, 21810555665, 21813217674, 21815299811, 21816802073, 21817724433, 21818066837,
  21817829167, 21817011319, 21815613162, 21813634540, 21811075270, 21807935142, 21804214434, 21799913825, 21795032924, 21789571397,
  21783528795, 21776904638, 21769698506, 21761909858, 21753538123, 21744583255, 21735044615, 21724921531, 21714213297, 21702919175,
  21691038391, 21678570138, 21665513673, 21651868115, 21637632546, 21622806012, 21607387626, 21591376354, 21574771123, 21557570930,
  21539774618, 21521381327, 21502389925, 21482799123, 21462607584, 21441813926, 21420416718, 21398414603, 21375806050, 21352589477,
  21328763248, 21304325675, 21279275143, 21253609849, 21227327930, 21200427462, 21172906660, 21144763578, 21115995897, 21086601550,
  21056578325, 21025923807, 20994635745, 20962711549, 20930148851, 20896944860, 20863096925, 20828602243, 20793457903, 20757660917,
  20721208174, 20684096429, 20646322345, 20607882467, 20568773214, 20528990887, 20488531618, 20447391539, 20405566477, 20363052098,
  20319843894, 20275937174, 20231327049, 20186008425, 20139975979, 20093224154, 20045747134, 19997538892, 19948593014, 19898902758,
  19848461027, 19797260333, 19745292754, 19692549894, 19639022825, 19584702048, 19529577346, 19473637729, 19416871313, 19359265164,
  19300805107, 19241475438, 19181258573, 19120134518, 19058079208, 18995636097, 18932803445, 18869641091, 18806176281, 18742314594,
  18678054226, 18613389090, 18548321610, 18482849927, 18416972160, 18350686410, 18283986369, 18216874488, 18149348806, 18081407342,
  18013048094, 17944264516, 17875049979, 17805411525, 17735356281, 17664863636, 17593926731, 17522562113, 17450762891, 17378531604,
  17305889941, 17232802127, 17159261018, 17085269106, 17010833818, 16935942949, 16860594069, 16784784710, 16708512394, 16631774601,
  16554573886, 16476907699, 16398768287, 16320152994, 16241064408, 16161499840, 16081467211, 16000953138, 15919938635, 15838431640,
  15756429270, 15674022218, 15591036180, 15507551439, 15423564980, 15339073748, 15254074644, 15168564527, 15082540212, 14995998470,
  14908930122, 14821337753, 14733217991, 14644567415, 14555382554, 14465659886, 14375389644, 14284574398, 14193210462, 14101294107,
  14008821520, 13915782376, 13822179230, 13728008113, 13633264965, 13537945674, 13442046061, 13345561877, 13248488802, 13150815517,
  13052544490, 12953671178, 12854190957, 12754099122, 12653390886, 12552149150, 12450442287, 12348088952, 12245098753, 12141451404,
  12037141399, 11932178520, 11826541671, 11720225053, 11613317776, 11505718641, 11397421460, 11288419950, 11178707666, 11068278045,
  10957124402, 10845257026, 10732651747, 10619301434, 10505198763, 10390354280, 10274742296, 10158355011, 10041203124, 9923259686,
  9804573881, 9685098839, 9564806293, 9443687226, 9321732349, 9198932154, 9075297738, 8950798177, 8825423176, 8699162180,
  8572004295, 8443960816, 8314997715, 8185103119, 8054264822, 7922504549, 7789793131, 7656065167, 7521361185, 7385654692,
  7248908551, 7111148599, 6972314652, 6832442109, 6691456548, 6549379143, 6406181073, 6261841484, 6116344435, 5969665618,
  5821779520, 5672667205, 5522304998, 5370668357, 5217733510, 5063468097, 4907868029, 4750877919, 4592465876, 4432598275,
  4271239312, 4108350713, 3943892614, 3777821367, 3610091444, 3440653394, 3269465644, 3096456190, 2921563076, 2744719094,
  2565850518, 2384876422, 2201708105, 2016246680, 1828386196, 1637995082, 1444931775, 1249033405, 1050109364, 847935699,
  642238600, 432682707, 218840392, 0]

private def c171_out : List Nat :=
[0, 161400323, 322200698, 482401057, 642001330, 801001442, 959401316, 1117200872, 1274400025, 1430998687,
  1586996765, 1742394163, 1897190781, 2051386512, 2204981247, 2357974870, 2510367260, 2662158291, 2813347830, 2963935739,
  3113921873, 3263306079, 3412088197, 3560268059, 3707845489, 3854820301, 4001192318, 4146961374, 4292127313, 4436689992,
  4580649276, 4724005040, 4866757165, 5008905542, 5150450070, 5291390656, 5431727214, 5571459666, 5710587943, 5849111981,
  5987031724, 6124347123, 6261058137, 6397164730, 6532666873, 6667564545, 6801857729, 6935546415, 7068630598, 7201110281,
  7332985471, 7464256182, 7594922434, 7724984251, 7854441663, 7983294704, 8111543414, 8239187837, 8366228021, 8492664019,
  8618495887, 8743723687, 8868347484, 8992367347, 9115783348, 9238595563, 9360804072, 9482408958, 9603410307, 9723808209,
  9843602756, 9962794042, 10081382167, 10199367231, 10316749336, 10433528587, 10549705091, 10665278957, 10780250295, 10894619217,
  11008385838, 11121550273, 11234112638, 11346073051, 11457431631, 11568188498, 11678343773, 11787897576, 11896850029, 12005201254,
  12112951374, 12220100510, 12326648785, 12432596321, 12537943239, 12642689660, 12746835706, 12850381495, 12953327147, 13055672780,
  13157418511, 13258564455, 13359110726, 13459057436, 13558404696, 13657152615, 13755301302, 13852850870, 13949801430, 14046153088,
  14141905950, 14237060116, 14331615683, 14425572746, 14518931395, 14611691720, 14703853805, 14795417731, 14886383574, 14976751406,
  15066521293, 15155693296, 15244267472, 15332243871, 15419622539, 15506403516, 15592586836, 15678172527, 15763160610, 15847551101,
  15931344008, 16014539335, 16097137079, 16179137229, 16260539767, 16341344666, 16421551892, 16501161403, 16580173147, 16658587065,
  16736403087, 16813621135, 16890241121, 16966262948, 17041686507, 17116511680, 17190738339, 17264366344, 17337395544, 17409825776,
  17481656865, 17552888623, 17623520850, 17693553331, 17762985841, 17831818137, 17900049964, 17967681051, 18034711112, 18101139846,
  18166966934, 18232192040, 18296814812, 18360834878, 18424251849, 18487065315, 18549274847, 18610879995, 18671880288, 18732275232,
  18792064310, 18851246980, 18909822674, 18967790799, 19025150734, 19081901828, 19138043401, 19193574741, 19248495103, 19302803707,
  19356499736, 19409582334, 19462050603, 19513903603, 19565140345, 19615759791, 19665760851, 19715142374, 19763903149, 19812041895,
  19859557257, 19906447794, 19952711972, 19998348148, 20043354550, 20087732592, 20131483671, 20174609525, 20217112042, 20258992546,
  20300252343, 20340892696, 20380914875, 20420320130, 20459109695, 20497284785, 20534846570, 20571796228, 20608134919, 20643863785,
  20678983948, 20713496487, 20747402435, 20780702860, 20813398866, 20845491430, 20876981482, 20907870045, 20938158095, 20967846616,
  20996936715, 21025429283, 21053325162, 21080625206, 21107330307, 21133441279, 21158958919, 21183884003, 21208217290, 21231959518,
  21255111436, 21277673775, 21299647214, 21321032415, 21341830050, 21362040772, 21381665275, 21400704173, 21419157963, 21437027187,
  21454312367, 21471014551, 21487133763, 21502670496, 21517625222, 21531998393, 21545790439, 21559001771, 21571632777, 21583683826,
  21595155229, 21606047312, 21616360378, 21626094709, 21635250566, 21643828186, 21651827748, 21659249446, 21666093450, 21672359908,
  21678048945, 21683160624, 21687695023, 21691652197, 21695032176, 21697834966, 21700060549, 21701708882, 21702779897, 21703273460,
  21703189452, 21702527729, 21701288120, 21699470428, 21697074429, 21694100384, 21690548954, 21686419735, 21681712382, 21676426433,
  21670561396, 21664116839, 21657092210, 21649486926, 21641300929, 21632533568, 21623184162, 21613251995, 21602736318, 21591636349,
  21579951271, 21567680332, 21554822642, 21541377276, 21527343271, 21512719731, 21497505615, 21481699843, 21465301404, 21448309135,
  21430722166, 21412539361, 21393759423, 21374381010, 21354402735, 21333823162, 21312640929, 21290854501, 21268462292, 21245462663,
  21221853922, 21197634451, 21172802445, 21147356037, 21121293303, 21094612454, 21067311544, 21039388253, 21010840514, 20981666115,
  20951862642, 20921427844, 20890359133, 20858654142, 20826310084, 20793324310, 20759694020, 20725416307, 20690488189, 20654906558,
  20618668176, 20581769712, 20544207717, 20505978619, 20467078727, 20427504183, 20387251127, 20346315399, 20304692675, 20262378460,
  20219368077, 20175656652, 20131239106, 20086110135, 20040264199, 19993695502, 19946398039, 19898365418, 19849590923, 19800067483,
  19749787639, 19698743501, 19646926707, 19594328366, 19540939018, 19486748490, 19431745840, 19375919239, 19319255811, 19261741446,
  19203360515, 19144095520, 19083926564, 19022829705, 18961346776, 18899476046, 18837215775, 18774625802, 18711733373, 18648444067,
  18584756081, 18520663326, 18456168227, 18391268925, 18325963540, 18260250171, 18194122511, 18127583011, 18060629710, 17993260627,
  17925473760, 17857262563, 17788620407, 17719554334, 17650071471, 17580151207, 17509786683, 17438994446, 17367767605, 17296108699,
  17224039418, 17151523985, 17078555257, 17005135726, 16931272819, 16856954331, 16782177833, 16706940855, 16631240920, 16555075508,
  16478447174, 16401353368, 16323786337, 16245743425, 16167227220, 16088235034, 16008774786, 15928833095, 15848390973, 15767456360,
  15686026371, 15604191700, 15521778043, 15438865683, 15355451605, 15271532754, 15187106031, 15102168295, 15016716362, 14930747001,
  14844251035, 14757231047, 14669683666, 14581605471, 14492992992, 14403842705, 14314144845, 14223901980, 14133110425, 14041766451,
  13949866245, 13857399482, 13764368717, 13670769981, 13576599215, 13481852306, 13386525074, 13290613271, 13194112577, 13097011673,
  12999313027, 12901012096, 12802104256, 12702584802, 12602448947, 12501779593, 12400645111, 12298864158, 12196446340, 12093371372,
  11989633749, 11885243251, 11780178784, 11674434548, 11568099653, 11461072899, 11353348099, 11244918970, 11135779067, 11025921827,
  10915340565, 10804045570, 10692012672, 10579234741, 10465704452, 10351432350, 10236392747, 10120577843, 10003998337, 9886627281,
  9768513857, 9649611196, 9529891031, 9409344346, 9287961851, 9165734037, 9042672002, 8918744822, 8793942202, 8668253587,
  8541668083, 8414196986, 8285806266, 8156484051, 8026218135, 7895030243, 7762891207, 7629735624, 7495604024, 7360469912,
  7224296152, 7087108581, 6948847015, 6809546853, 6669133673, 6527628649, 6385002960, 6241235753, 6096311086, 5950204651,
  5802890934, 5654351001, 5504561176, 5353496916, 5201134450, 5047441419, 4892413733, 4735996004, 4578156342, 4418861123,
  4258074541, 4095758324, 3931872607, 3766373742, 3599216200, 3430350531, 3259735162, 3087298089, 2912977356, 2736705755,
  2558409560, 2378007845, 2195411909, 2010522866, 1823234764, 1633416031, 1440925106, 1245599118, 1047247458, 845646174,
  640521456, 431537944, 218268010, 0]

private def c172_m0 : List Nat :=
[0, 159057451, 317523750, 475398846, 632682684, 789375203, 945476340, 1100986025, 1255904185, 1410230741,
  1563965609, 1717108699, 1869659916, 2021619158, 2172986317, 2323761279, 2473943921, 2623534113, 2772531718, 2920936589,
  3068748570, 3215967514, 3362593282, 3508625745, 3654064781, 3798910279, 3943162139, 4086820269, 4229884584, 4372355007,
  4514231468, 4655513904, 4796202261, 4936296489, 5075796547, 5214702399, 5353014016, 5490731376, 5627854463, 5764383267,
  5900317783, 6035658012, 6170403961, 6304555643, 6438113075, 6571076280, 6703445285, 6835220124, 6966400836, 7096987464,
  7226980056, 7356378663, 7485183342, 7613394154, 7741011163, 7868034437, 7994464048, 8120300071, 8245542585, 8370191672,
  8494247418, 8617709910, 8740579240, 8862855503, 8984538796, 9105629218, 9226126872, 9346031862, 9465344294, 9584064280,
  9702191930, 9819727356, 9936670673, 10053021997, 10168781445, 10283949135, 10398525188, 10512509724, 10625902866, 10738704736,
  10850915458, 10962535155, 11073563952, 11184001974, 11293849346, 11403106193, 11511772640, 11619848812, 11727334833, 11834230827,
  11940536918, 12046253228, 12151379878, 12255916990, 12359864683, 12463223076, 12565992286, 12668172428, 12769763617, 12870765964,
  12971179579, 13071004571, 13170241045, 13268889108, 13366948869, 13464420434, 13561303907, 13657599388, 13753306972, 13848426753,
  13942958819, 14036903255, 14130260144, 14223029566, 14315211595, 14406806301, 14497813748, 14588233996, 14678067099, 14767313106,
  14855972061, 14944044001, 15031528959, 15118426960, 15204738025, 15290462166, 15375599390, 15460149697, 15544113082, 15627489533,
  15710279031, 15792481547, 15874097046, 15955125484, 16035566809, 16115420961, 16194687870, 16273367457, 16351459633, 16428964301,
  16505881353, 16582210671, 16657952127, 16733105581, 16807670885, 16881647877, 16955036384, 17027836220, 17100047187, 17171669075,
  17242701660, 17313144705, 17382997958, 17452261154, 17520934011, 17589016234, 17656507510, 17723407512, 17789715894, 17855432294,
  17920556331, 17985087606, 18049025700, 18112370175, 18175120572, 18237276411, 18298837190, 18359802383, 18420171439, 18479943784,
  18539118816, 18597695907, 18655674399, 18713053605, 18769832807, 18826011253, 18881588158, 18936562700, 18990934018, 19044701211,
  19097863333, 19150419394, 19202368354, 19253709119, 19304440539, 19354561403, 19404070430, 19452966267, 19501247477, 19548912531,
  19595959792, 19642387496, 19688197010, 19733389683, 19777966847, 19821929816, 19865280244, 19908019933, 19950150127, 19991672052,
  20032586891, 20072895834, 20112600054, 20151700705, 20190198925, 20228095808, 20265392455, 20302089951, 20338189361, 20373691734,
  20408598074, 20442909340, 20476626528, 20509750668, 20542282665, 20574223379, 20605573761, 20636334717, 20666507161, 20696092129,
  20725090443, 20753502878, 20781330219, 20808573291, 20835232841, 20861309599, 20886804277, 20911717567, 20936050142, 20959802688,
  20982975871, 21005570307, 21027586595, 21049025345, 21069887146, 21090172632, 21109882355, 21129016752, 21147576306, 21165561478,
  21182973254, 21199811603, 21216076958, 21231769734, 21246890326, 21261439107, 21275416431, 21288822630, 21301658017, 21313922849,
  21325617396, 21336741908, 21347296613, 21357281717, 21366697405, 21375543804, 21383821055, 21391529278, 21398668568, 21405239000,
  21411240587, 21416673357, 21421537315, 21425832443, 21429558697, 21432716012, 21435304296, 21437323434, 21438773246, 21439653566,
  21439964203, 21439704941, 21438875538, 21437475724, 21435505714, 21432966119, 21429856493, 21426176446, 21421925474, 21417103044,
  21411708683, 21405741797, 21399201763, 21392088479, 21384401255, 21376139370, 21367302070, 21357888568, 21347898043, 21337329641,
  21326182572, 21314455910, 21302148694, 21289259924, 21275788669, 21261733853, 21247094361, 21231869147, 21216057015, 21199657060,
  21182668112, 21165088842, 21146917877, 21128153798, 21108795138, 21088840504, 21068288331, 21047137004, 21025384854, 21003030161,
  20980071278, 20956506372, 20932333551, 20907550862, 20882156491, 20856148464, 20829524439, 20802282323, 20774419880, 20745934673,
  20716824428, 20687086535, 20656718605, 20625717829, 20594081540, 20561806916, 20528891032, 20495330887, 20461123356, 20426265183,
  20390753022, 20354583409, 20317752756, 20280257360, 20242093349, 20203256850, 20163743692, 20123549542, 20082669897, 20041100071,
  19998835184, 19955870151, 19912199665, 19867818184, 19822719910, 19776898838, 19730348579, 19683062421, 19635033301, 19586253767,
  19536715940, 19486411472, 19435331488, 19383466549, 19330806506, 19277340445, 19223056570, 19167942044, 19111982804, 19055163275,
  18997466025, 18938871235, 18879355065, 18819454530, 18759167926, 18698493521, 18637429575, 18576035927, 18514339823, 18452246841,
  18389755179, 18326858749, 18263559975, 18199856998, 18135747937, 18071230893, 18006299557, 17940956381, 17875199405, 17809026646,
  17742436103, 17675421231, 17607975400, 17540105652, 17471819114, 17403095175, 17333926976, 17264331064, 17194300548, 17123837966,
  17052965009, 16981645901, 16909873498, 16837650292, 16764983710, 16691861547, 16618281373, 16544240720, 16469737110, 16394768023,
  16319336013, 16243438532, 16167067826, 16090221239, 16012901359, 15935105497, 15856841574, 15778096207, 15698850410, 15619112121,
  15538878457, 15458240110, 15377022777, 15295306742, 15213088989, 15130366463, 15047136065, 14963394654, 14879139045, 14794366009,
  14709066367, 14623242704, 14536891647, 14450009777, 14362593622, 14274639660, 14186138124, 14097091583, 14007496352, 13917348702,
  13826644821, 13735374382, 13643539941, 13551137530, 13458163088, 13364612503, 13270481596, 13175766118, 13080461749, 12984557169,
  12888054848, 12790950242, 12693238727, 12594915598, 12495976068, 12396503038, 12296564881, 12195980252, 12094758759, 11992880116,
  11890338817, 11787144643, 11683276500, 11578728588, 11473590017, 11367759588, 11261231113, 11153998309, 11046054731, 10937393816,
  10828008878, 10717910208, 10607073634, 10495492027, 10383158062, 10270082285, 10156239007, 10041620428, 9926237246, 9810062514,
  9693145415, 9575439078, 9456915238, 9337564877, 9217378706, 9096347217, 8974481507, 8851750652, 8728144357, 8603652067,
  8478262887, 8351988114, 8224793718, 8096667827, 7967598236, 7837606669, 7706663957, 7574704699, 7441769423, 7307831636,
  7172854201, 7036862955, 6899797713, 6761693875, 6622477020, 6482168320, 6340738956, 6198168073, 6054439730, 5909529619,
  5763412227, 5616068618, 5467475117, 5317607181, 5166441040, 5013944333, 4860112971, 4704891566, 4548248229, 4390149334,
  4230559077, 4069439184, 3906749791, 3742447250, 3576486033, 3408816688, 3239397644, 3068156896, 2895032487, 2719957211,
  2542857341, 2363651951, 2182252340, 1998559621, 1812467843, 1623845435, 1432550834, 1238421170, 1041265835, 840860875,
  636932482, 429145295, 217071686, 0]

private def c172_out : List Nat :=
[0, 159055807, 317520469, 475393935, 632676150, 789367053, 945466581, 1100974664, 1255891229, 1410216198,
  1563949486, 1717091003, 1869640654, 2021598338, 2172963946, 2323737364, 2473918469, 2623507132, 2772503215, 2920906572,
  3068717046, 3215934491, 3362558768, 3508589747, 3654027307, 3798871336, 3943121735, 4086778411, 4229841280, 4372310265,
  4514185296, 4655466310, 4796153252, 4936246073, 5075744732, 5214649193, 5352959427, 5490675412, 5627797132, 5764324576,
  5900257740, 6035596625, 6170341239, 6304491593, 6438047705, 6571009598, 6703377300, 6835150844, 6966330269, 7096915618,
  7226906939, 7356304283, 7485107708, 7613317273, 7740933044, 7867955088, 7994383477, 8120218286, 8245459594, 8370107484,
  8494162041, 8617623353, 8740491511, 8862766610, 8984448747, 9105538022, 9226034537, 9345938396, 9465249705, 9583968576,
  9702095120, 9819629449, 9936571677, 10052921920, 10168680295, 10283846921, 10398421918, 10512405407, 10625797510, 10738598349,
  10850808048, 10962426731, 11073454523, 11183891548, 11293737931, 11402993798, 11511659273, 11619734481, 11727219547, 11834114594,
  11940419746, 12046135125, 12151260853, 12255797051, 12359743839, 12463101335, 12565869656, 12668048918, 12769639235, 12870640718,
  12971053478, 13070877623, 13170113258, 13268760490, 13366819429, 13464290181, 13561172849, 13657467533, 13753174329, 13848293329,
  13942824623, 14036768295, 14130124429, 14222893104, 14315074394, 14406668369, 14497675094, 14588094628, 14677927025, 14767172335,
  14855830601, 14943901860, 15031386145, 15118283482, 15204593890, 15290317383, 15375453967, 15460003643, 15543966405, 15627342241,
  15710131131, 15792333048, 15873947956, 15954975811, 16035416562, 16115270147, 16194536497, 16273215533, 16351307167, 16428811301,
  16505727827, 16582056627, 16657797572, 16732950524, 16807515334, 16881491840, 16954879869, 17027679235, 17099889740, 17171511174,
  17242543313, 17312985920, 17382838743, 17452101516, 17520773959, 17588855775, 17656346653, 17723246264, 17789554263, 17855270288,
  17920393958, 17984924874, 18048862617, 18112206748, 18174956809, 18237112320, 18298672778, 18359637658, 18420006409, 18479778456,
  18538953198, 18597530006, 18655508223, 18712887162, 18769666104, 18825844299, 18881420960, 18936395266, 18990766355, 19044533326,
  19097695234, 19150251089, 19202199850, 19253540424, 19304271661, 19354392348, 19403901206, 19452796882, 19501077938, 19548742845,
  19595789967, 19642217539, 19688026928, 19733219483, 19777796537, 19821759403, 19865109735, 19907849335, 19949979447, 19991501297,
  20032416068, 20072724950, 20112429116, 20151529720, 20190027900, 20227924749, 20265221370, 20301918846, 20338018243, 20373520609,
  20408426948, 20442738220, 20476455421, 20509579580, 20542111603, 20574052350, 20605402771, 20636163772, 20666336267, 20695921293,
  20724919671, 20753332176, 20781159593, 20808402747, 20835062385, 20861139237, 20886634015, 20911547411, 20935880098, 20959632762,
  20982806068, 21005400634, 21027417058, 21048855949, 21069717897, 21090003536, 21109713417, 21128847978, 21147407701, 21165393048,
  21182805005, 21199643540, 21215909087, 21231602060, 21246722854, 21261271843, 21275249380, 21288655798, 21301491409, 21313756470,
  21325451251, 21336576002, 21347130951, 21357116304, 21366532247, 21375378906, 21383656422, 21391364914, 21398504479, 21405075191,
  21411077063, 21416510123, 21421374376, 21425669803, 21429396361, 21432553985, 21435142583, 21437162039, 21438612173, 21439492820,
  21439803789, 21439544864, 21438715802, 21437316334, 21435346675, 21432807436, 21429698169, 21426018486, 21421767883, 21416945826,
  21411551842, 21405585338, 21399045690, 21391932796, 21384245967, 21375984481, 21367147584, 21357734489, 21347744376, 21337176390,
  21326029741, 21314303503, 21301996714, 21289108376, 21275637557, 21261583181, 21246944133, 21231719367, 21215907686, 21199508187,
  21182519699, 21164940893, 21146770395, 21128006787, 21108648602, 21088694447, 21068142757, 21046991916, 21025240256, 21002886056,
  20979927671, 20956363266, 20932190950, 20907408770, 20882014911, 20856007400, 20829383894, 20802142300, 20774280383, 20745795705,
  20716685993, 20686948636, 20656581246, 20625581014, 20593945271, 20561671197, 20528755866, 20495196277, 20460989306, 20426131696,
  20390620102, 20354451059, 20317620980, 20280126160, 20241962728, 20203126812, 20163614240, 20123420679, 20082541626, 20040972395,
  19998708106, 19955743675, 19912073793, 19867692919, 19822595256, 19776774798, 19730225156, 19682939618, 19634911120, 19586132211,
  19536595012, 19486291175, 19435211825, 19383347523, 19330688120, 19277222702, 19222939472, 19167825594, 19111867005, 19055048130,
  18997351536, 18938757405, 18879241897, 18819342024, 18759056082, 18698382339, 18637319055, 18575926069, 18514230626, 18452138306,
  18389647306, 18326751537, 18263453425, 18199751110, 18135642711, 18071126329, 18006195655, 17940853141, 17875096827, 17808924730,
  17742334849, 17675320639, 17607875469, 17540006383, 17471720507, 17402997229, 17333829691, 17264234441, 17194204586, 17123742666,
  17052870371, 16981551925, 16909780184, 16837557639, 16764891719, 16691770218, 16618190706, 16544150714, 16469647765, 16394679340,
  16319247992, 16243351173, 16166981129, 16090135204, 16012815986, 15935020786, 15856757525, 15778012820, 15698767685, 15619030058,
  15538797056, 15458159371, 15376942700, 15295227326, 15213010235, 15130288370, 15047058634, 14963317885, 14879062938, 14794290564,
  14708991584, 14623168582, 14536818187, 14449936978, 14362521485, 14274568184, 14186067310, 14097021431, 14007426862, 13917279874,
  13826576655, 13735306878, 13643473099, 13551071349, 13458097569, 13364547646, 13270417400, 13175702584, 13080398877, 12984494959,
  12887993299, 12790889354, 12693178500, 12594856032, 12495917164, 12396444796, 12296507301, 12195923334, 12094702502, 11992824521,
  11890283884, 11787090372, 11683222891, 11578675641, 11473537732, 11367707965, 11261180152, 11153948010, 11046005094, 10937344841,
  10827960565, 10717862557, 10607026645, 10495445700, 10383112397, 10270037282, 10156194665, 10041576747, 9926194227, 9810020157,
  9693103720, 9575398045, 9456874867, 9337525168, 9217339659, 9096308832, 8974443784, 8851713590, 8728107956, 8603616328,
  8478227810, 8351953699, 8224759965, 8096634736, 7967565807, 7837574902, 7706632852, 7574674256, 7441739642, 7307802516,
  7172825743, 7036835158, 6899770578, 6761667402, 6622451208, 6482143170, 6340714467, 6198144246, 6054416565, 5909507116,
  5763390386, 5616047439, 5467454600, 5317587326, 5166421847, 5013925802, 4860095102, 4704874359, 4548231683, 4390133450,
  4230543854, 4069424623, 3906735892, 3742434013, 3576473458, 3408804775, 3239386392, 3068146306, 2895022559, 2719947945,
  2542848736, 2363644008, 2182245058, 1998553001, 1812461885, 1623840139, 1432546200, 1238417198, 1041262525, 840858227,
  636930496, 429143971, 217071024, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_170 : tailC_170_44000 = mkTailCRaw 44000 170 := by decide +kernel
private theorem h_tailC_171 : tailC_171_44000 = mkTailCRaw 44000 171 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 533 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 403 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 95702391 96444270 1000000 tailC_130_1024 403 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 261310669501 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    261310669501 * 741879 ^ 80 ≤ 12 * 1000000 ^ 80 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 12 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 533, (runPrimalTours 533 130 1024 80 (gsInitList180 533)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 533) (b := 130) (epsP := 1024) (s_sub_b := 403) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 95702391) (bp := 96444270) (p := 741879) (q := 1000000)
    (D := 1000000000) (A := 261310669501) (B := 12) (t := 80)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c170_all : runPrimalTours 533 170 44000 6 u130 = c170_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 363) (b1 := 169) (cBulk := 50416069) (tailC := tailC_170_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_170]
  decide +kernel

private theorem h_c171_all : runPrimalTours 533 171 44000 1 c170_out = c171_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 362) (b1 := 170) (cBulk := 50505050) (tailC := tailC_171_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_171]
  decide +kernel

private theorem h_c172_ch0 : runPrimalTours 533 172 44000 14 c171_out = c172_m0 := by
  rw [runPrimalTours_eq_raw (s_sub_b := 361) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_ch1 : runPrimalTours 533 172 44000 10 c172_m0 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 361) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c172_all : runPrimalTours 533 172 44000 24 c171_out = c172_out := by
  have ha0 : runPrimalTours 533 172 44000 14 c171_out = c172_m0 := h_c172_ch0
  have ha1 : runPrimalTours 533 172 44000 24 c171_out = c172_out :=
    (congrArg (fun t => runPrimalTours 533 172 44000 t c171_out) (show (24 : Nat) = 14 + 10 from rfl)).trans
      ((runPrimalTours_add 533 172 44000 14 10 c171_out).trans
        ((congrArg (runPrimalTours 533 172 44000 10) ha0).trans h_c172_ch1))
  exact ha1

private theorem runCone_cons_local (k p β epsP : Nat) (rest : List ConeSweep) (S : List Nat) :
    runCone k (⟨p, β, epsP⟩ :: rest) S = runCone k rest (gsConeStep k p β epsP S) := rfl

private theorem h_c5_cone_eq :
    runCone 533 w14OuterCone c172_out = (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) := by
  have hcone_eq : w14OuterCone = [⟨343, 172, 44000⟩, ⟨172, 172, 44000⟩] := rfl
  rw [hcone_eq,
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide),
      runCone_cons_local, gsConeStep_eq_raw (b1 := 171) (cBulk := 50593546) (by decide) (by decide) rfl (by decide)]
  rfl

private theorem h_c5_val_raw :
    gsClosingVal 533 172 44000 (gsConeStepRaw 172 172 171 50593546 (gsConeStepRaw 343 172 171 50593546 c172_out)) = 159055800 := by
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 533 W14_D_FIN W14_EPS_172 (runCone 533 w14OuterCone c172_out) = 159055800 := by
  rw [show W14_D_FIN = 172 from rfl, show W14_EPS_172 = 44000 from rfl, h_c5_cone_eq]
  exact h_c5_val_raw

private theorem h_exp_closing :
    expMulCheckNat 1 159055800 D24 (1144609 * 1144609) (10000 * 10000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 533 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 533 533 w14OuterCone := by
  simp only [w14OuterCone, coneValidList, coneValidTop]
  exact ⟨⟨by decide, by decide⟩, Or.inl (by decide), ⟨⟨by decide, by decide⟩, Or.inr (by decide), trivial⟩⟩

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 533 533 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 533, (gsSchedUQ24_180 533 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 533 w14OuterStages = (runPrimalTours 533 172 W14_EPS_172 24 (runPrimalTours 533 171 W14_EPS_172 1 (runPrimalTours 533 170 W14_EPS_172 6 (runPrimalTours 533 130 W14_EPS_PRE 80 (gsInitList180 533))))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 533 w14OuterStages = (runPrimalTours 533 172 44000 24 (runPrimalTours 533 171 44000 1 (runPrimalTours 533 170 44000 6 (runPrimalTours 533 130 1024 80 (gsInitList180 533))))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw
  have h1 : ∀ r ≤ 533, (runPrimalTours 533 170 44000 6 (runPrimalTours 533 130 1024 80 (gsInitList180 533))).getD r 0 ≤ c170_out.getD r 0 := fun r hr => by
    rw [← h_c170_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 6 h_stage0_le r hr
  have h2 : ∀ r ≤ 533, (runPrimalTours 533 171 44000 1 (runPrimalTours 533 170 44000 6 (runPrimalTours 533 130 1024 80 (gsInitList180 533)))).getD r 0 ≤ c171_out.getD r 0 := fun r hr => by
    rw [← h_c171_all]
    exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 1 h1 r hr
  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 24 h2 r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 533 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 533) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 533) (le_refl 533)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 533) (le_refl 533)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 159055800 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 533 W14_D_FIN W14_EPS_172
            (runCone 533 w14OuterCone (gsSchedUQ24_180 533 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 533 W14_D_FIN W14_EPS_172 (runCone 533 w14OuterCone c172_out) := hmono_n
      _ = 159055800 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((159055800 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((1144609 * 1144609 : Nat) : ℝ)) / (((10000 * 10000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
