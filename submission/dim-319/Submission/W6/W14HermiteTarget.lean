import Submission.W6.W14OuterSched

/-!
# Parallel Leaf: Wave-16 5-Level `D+P` (`45/90/114/130`, `m <= 42`, `tInner = 25`, `K = 415` CE `167..172`) All-`k <= 319` Hermite Multiplier (`gamma = 17655443 / 1000000 = 17.655443`)

Certifies the complete Wave-16 outer schedule (`130x40 -> 172x12` + 0-sweep `172`-cone [] + closing `d_fin = 172`):
- Closing UQ24 exact value = `96336078` (`gamma_exact = 17.655350 <= 17.655443`).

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
def W14_GAMMA_NUM : Nat := 17655443
def W14_GAMMA_DEN : Nat := 1000000

def w14OuterStages : List OuterStage :=
  [ .primal 130 40 W14_EPS_PRE
  , .primal 172 12 W14_EPS_172
  ]

def w14OuterCone : List ConeSweep :=
  []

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
[0, 803232384, 1601412992, 2394541824, 3182618880, 3965644160, 4743617664, 5516539392, 6284409344, 7047227520,
  7804993920, 8557708544, 9305371392, 10047982464, 10785541760, 11518049280, 12245505024, 12967908992, 13685261184, 14397561600,
  15104810240, 15807007104, 16504152192, 17196245504, 17883287040, 18565276800, 19242214784, 19914100992, 20580935424, 21242718080,
  21899448960, 22551128064, 23197755392, 23839330944, 24475854720, 25107326720, 25733746944, 26355115392, 26971432064, 27582696960,
  28188910080, 28790071424, 29386180992, 29977238784, 30563244800, 31144199040, 31720101504, 32290952192, 32856751104, 33417498240,
  33973193600, 34523837184, 35069428992, 35609969024, 36145457280, 36675893760, 37201278464, 37721611392, 38236892544, 38747121920,
  39252299520, 39752425344, 40247499392, 40737521664, 41222492160, 41702410880, 42177277824, 42647092992, 43111856384, 43571568000,
  44026227840, 44475835904, 44920392192, 45359896704, 45794349440, 46223750400, 46648099584, 47067396992, 47481642624, 47890836480,
  48294978560, 48694068864, 49088107392, 49477094144, 49861029120, 50239912320, 50613743744, 50982523392, 51346251264, 51704927360,
  52058551680, 52407124224, 52750644992, 53089113984, 53422531200, 53750896640, 54074210304, 54392472192, 54705682304, 55013840640,
  55316947200, 55615001984, 55908004992, 56195956224, 56478855680, 56756703360, 57029499264, 57297243392, 57559935744, 57817576320,
  58070165120, 58317702144, 58560187392, 58797620864, 59030002560, 59257332480, 59479610624, 59696836992, 59909011584, 60116134400,
  60318205440, 60515224704, 60707192192, 60894107904, 61075971840, 61252784000, 61424544384, 61591252992, 61752909824, 61909514880,
  62061068160, 62207569664, 62349019392, 62485417344, 62616763520, 62743057920, 62864300544, 62980491392, 63091630464, 63197717760,
  63298753280, 63394737024, 63485668992, 63571549184, 63652377600, 63728154240, 63798879104, 63864552192, 63925173504, 63980743040,
  64031260800, 64076726784, 64117140992, 64152503424, 64182814080, 64208072960, 64228280064, 64243435392, 64253538944, 64258590720,
  64258590720, 64253538944, 64243435392, 64228280064, 64208072960, 64182814080, 64152503424, 64117140992, 64076726784, 64031260800,
  63980743040, 63925173504, 63864552192, 63798879104, 63728154240, 63652377600, 63571549184, 63485668992, 63394737024, 63298753280,
  63197717760, 63091630464, 62980491392, 62864300544, 62743057920, 62616763520, 62485417344, 62349019392, 62207569664, 62061068160,
  61909514880, 61752909824, 61591252992, 61424544384, 61252784000, 61075971840, 60894107904, 60707192192, 60515224704, 60318205440,
  60116134400, 59909011584, 59696836992, 59479610624, 59257332480, 59030002560, 58797620864, 58560187392, 58317702144, 58070165120,
  57817576320, 57559935744, 57297243392, 57029499264, 56756703360, 56478855680, 56195956224, 55908004992, 55615001984, 55316947200,
  55013840640, 54705682304, 54392472192, 54074210304, 53750896640, 53422531200, 53089113984, 52750644992, 52407124224, 52058551680,
  51704927360, 51346251264, 50982523392, 50613743744, 50239912320, 49861029120, 49477094144, 49088107392, 48694068864, 48294978560,
  47890836480, 47481642624, 47067396992, 46648099584, 46223750400, 45794349440, 45359896704, 44920392192, 44475835904, 44026227840,
  43571568000, 43111856384, 42647092992, 42177277824, 41702410880, 41222492160, 40737521664, 40247499392, 39752425344, 39252299520,
  38747121920, 38236892544, 37721611392, 37201278464, 36675893760, 36145457280, 35609969024, 35069428992, 34523837184, 33973193600,
  33417498240, 32856751104, 32290952192, 31720101504, 31144199040, 30563244800, 29977238784, 29386180992, 28790071424, 28188910080,
  27582696960, 26971432064, 26355115392, 25733746944, 25107326720, 24475854720, 23839330944, 23197755392, 22551128064, 21899448960,
  21242718080, 20580935424, 19914100992, 19242214784, 18565276800, 17883287040, 17196245504, 16504152192, 15807007104, 15104810240,
  14397561600, 13685261184, 12967908992, 12245505024, 11518049280, 10785541760, 10047982464, 9305371392, 8557708544, 7804993920,
  7047227520, 6284409344, 5516539392, 4743617664, 3965644160, 3182618880, 2394541824, 1601412992, 803232384, 0]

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
[0, 116199222, 231684077, 346454669, 460511094, 573853436, 686481770, 798396159, 909596654, 1020083295,
  1129856110, 1238915113, 1347260305, 1454891674, 1561809195, 1668012824, 1773502504, 1878278160, 1982339701, 2085687019,
  2188319985, 2290238455, 2391442262, 2491931220, 2591705122, 2690763739, 2789106820, 2886734089, 2983645246, 3079839965,
  3175317894, 3270078654, 3364121836, 3457447002, 3550053685, 3641941384, 3733109565, 3823557659, 3913285060, 4002291124,
  4090575165, 4178136457, 4264974229, 4351087663, 4436475894, 4521138005, 4605073025, 4688279926, 4770757619, 4852504949,
  4933520695, 5013803560, 5093352170, 5172165066, 5250240696, 5327577409, 5404173445, 5480026921, 5555135821, 5629497975,
  5703111039, 5775972459, 5848084357, 5919448901, 5990068139, 6059943958, 6129078290, 6197473031, 6265130760, 6332052695,
  6398240663, 6463696453, 6528421817, 6592418470, 6655688090, 6718232316, 6780052751, 6841150915, 6901528335, 6961186502,
  7020126869, 7078350850, 7135859821, 7192655074, 7248737910, 7304109591, 7358771342, 7412724347, 7465969704, 7518508521,
  7570341868, 7621470774, 7671896229, 7721619184, 7770640549, 7818961195, 7866581898, 7913503448, 7959726594, 8005252043,
  8050080461, 8094212472, 8137649333, 8180392816, 8222443287, 8263801181, 8304466775, 8344440300, 8383722062, 8422312202,
  8460210816, 8497418683, 8533935799, 8569762112, 8604897522, 8639341881, 8673094991, 8706156604, 8738526554, 8770204490,
  8801190008, 8831482652, 8861082051, 8889987638, 8918198791, 8945714976, 8972535454, 8998659872, 9024087519, 9048817471,
  9072848742, 9096180283, 9118810980, 9140739813, 9161965531, 9182486815, 9202302274, 9221410444, 9239809961, 9257499207,
  9274476488, 9290740027, 9306288230, 9321119289, 9335230908, 9348621121, 9361287773, 9373228440, 9384440915, 9394922547,
  9404670976, 9413683288, 9421956756, 9429488452, 9436275309, 9442314163, 9447601686, 9452134381, 9455908631, 9458920667,
  9461166559, 9462642226, 9463343368, 9463265689, 9462404499, 9460754900, 9458311773, 9455069765, 9451023268, 9446166412,
  9440493038, 9433996685, 9426670561, 9418507608, 9409500269, 9399640571, 9388920086, 9377329885, 9364860487, 9351501804,
  9337243068, 9322072780, 9305978523, 9288946891, 9270963333, 9252011953, 9232075264, 9211133824, 9189165790, 9166146252,
  9142045512, 9117469124, 9092425010, 9066899791, 9040874482, 9014357026, 8987344541, 8959927723, 8931932271, 8903438471,
  8874443312, 8844943741, 8814936662, 8784418937, 8753387385, 8721838779, 8689763945, 8657165470, 8624039985, 8590384074,
  8556194269, 8521467050, 8486192656, 8450373659, 8414006377, 8377087085, 8339611975, 8301570725, 8262965894, 8223793518,
  8184049541, 8143729855, 8102830285, 8061346588, 8019274447, 7976602548, 7933333365, 7889462359, 7844984911, 7799896321,
  7754191808, 7707954278, 7661252109, 7613903962, 7565919450, 7517278294, 7467974994, 7418019337, 7367390235, 7316081894,
  7264183432, 7211593655, 7158306384, 7104315342, 7049614091, 6994196076, 6938054619, 6881200018, 6823608111, 6765271776,
  6706183697, 6646354428, 6585758290, 6524387493, 6462252745, 6399327107, 6335659773, 6271203884, 6205931185, 6139832670,
  6072899061, 6005120862, 5936509183, 5867033113, 5796682370, 5725446414, 5653314364, 5580297532, 5506361903, 5431495622,
  5355686500, 5278956279, 5201275809, 5122579707, 5042908521, 4962235779, 4880524366, 4797800141, 4714002944, 4629168199,
  4543221510, 4456184079, 4368027114, 4278729793, 4188276205, 4096642077, 4003801932, 3909736872, 3814423263, 3717836606,
  3619953176, 3520740662, 3420195028, 3318260943, 3214906578, 3110098374, 3003800598, 2895975055, 2786581966, 2675577775,
  2562917057, 2448550473, 2332436577, 2214503505, 2094689458, 1972927409, 1849143835, 1723258047, 1595181619, 1464815991,
  1332055601, 1196769355, 1058816289, 918034299, 774233801, 627192273, 476638055, 322239368, 163575747, 0]

private def eVec130 : List Nat :=
[0, 18044570, 35927299, 53647647, 71205091, 88599126, 105829267, 122895043, 139796000, 156531703,
  173101732, 189505683, 205743169, 221813818, 237717273, 253453193, 269021254, 284421144, 299652566, 314715241,
  329608899, 344333288, 358888169, 373273316, 387488517, 401533573, 415408298, 429112520, 442646079, 456008827,
  469200629, 482221362, 495070916, 507749191, 520256099, 532591565, 544755525, 556747924, 568568720, 580217882,
  591695388, 603001228, 614135401, 625097918, 635888798, 646508070, 656955775, 667231962, 677336688, 687270022,
  697032040, 706622827, 716042479, 725291099, 734368798, 743275696, 752011922, 760577612, 768972912, 777197972,
  785252954, 793138025, 800854493, 808403653, 815786793, 823005191, 830060113, 836952817, 843684551, 850256553,
  856670051, 862926265, 869026406, 874971672, 880763256, 886402341, 891890098, 897227692, 902416279, 907457003,
  912351004, 917099409, 921703338, 926163903, 930482206, 934659343, 938696398, 942594449, 946354566, 949977810,
  953465232, 956817880, 960036788, 963122985, 966077494, 968901326, 971595487, 974160974, 976598777, 978909878,
  981095252, 983155866, 985092680, 986906646, 988598708, 990169806, 991620868, 992952819, 994166575, 995263045,
  996243131, 997107729, 997857726, 998494005, 999017439, 999428898, 999729243, 999919327, 1000000000, 999972103,
  999836471, 999593933, 999245311, 998791422, 998233074, 997571072, 996806213, 995939288, 994971082, 993902374,
  992733938, 991466541, 990100943, 988637900, 987078162, 985422473, 983671570, 981826186, 979887048, 977854877,
  975730389, 973514293, 971207295, 968810094, 966323383, 963747851, 961084182, 958333053, 955495137, 952571101,
  949561609, 946467317, 943288878, 940026940, 936682143, 933255127, 929746522, 926156957, 922487055, 918737434,
  914908706, 911001481, 907016362, 902953948, 898814834, 894599610, 890308861, 885943168, 881503109, 876989254,
  872402172, 867742425, 863010573, 858207171, 853332769, 848387912, 843373143, 838289001, 833136017, 827914722,
  822625642, 817269297, 811846206, 806356881, 800801833, 795181566, 789496582, 783747380, 777934453, 772058291,
  766119382, 760180473, 754241564, 748302655, 742363746, 736424837, 730485928, 724547019, 718608110, 712669200,
  706730290, 700791380, 694852470, 688913560, 682974650, 677035740, 671096830, 665157920, 659219010, 653280100,
  647341190, 641402280, 635463370, 629524460, 623585550, 617646640, 611707730, 605768820, 599829910, 593891000,
  587952090, 582013180, 576074270, 570135360, 564196450, 558257540, 552318630, 546379720, 540440810, 534501900,
  528562990, 522624080, 516685170, 510746260, 504807350, 498868440, 492929530, 486990620, 481051710, 475112800,
  469173890, 463234980, 457296070, 451357160, 445418250, 439479340, 433540430, 427601520, 421662610, 415723700,
  409784790, 403845880, 397906970, 391968060, 386029150, 380090240, 374151330, 368212420, 362273510, 356334600,
  350395690, 344456780, 338517870, 332578960, 326640050, 320701140, 314762230, 308823320, 302884410, 296945500,
  291006590, 285067680, 279128770, 273189860, 267250950, 261312040, 255373130, 249434220, 243495310, 237556400,
  231617490, 225678580, 219739670, 213800760, 207861850, 201922940, 195984030, 190045120, 184106210, 178167300,
  172228390, 166289480, 160350570, 154411660, 148472750, 142533840, 136594930, 130656020, 124717110, 118778200,
  112839290, 106900380, 100961470, 95022560, 89083650, 83144740, 77205830, 71266920, 65328010, 59389100,
  53450190, 47511280, 41572370, 35633460, 29694550, 23755640, 17816730, 11877820, 5938910, 0]

private def u130 : List Nat :=
[0, 116199223, 231684078, 346454670, 460511095, 573853437, 686481771, 798396160, 909596655, 1020083296,
  1129856111, 1238915114, 1347260306, 1454891675, 1561809196, 1668012825, 1773502505, 1878278161, 1982339702, 2085687020,
  2188319986, 2290238456, 2391442263, 2491931221, 2591705123, 2690763740, 2789106821, 2886734090, 2983645247, 3079839966,
  3175317895, 3270078655, 3364121837, 3457447003, 3550053686, 3641941385, 3733109566, 3823557660, 3913285061, 4002291125,
  4090575166, 4178136458, 4264974230, 4351087664, 4436475895, 4521138006, 4605073026, 4688279927, 4770757620, 4852504950,
  4933520696, 5013803561, 5093352171, 5172165067, 5250240697, 5327577410, 5404173446, 5480026922, 5555135822, 5629497976,
  5703111040, 5775972460, 5848084358, 5919448902, 5990068140, 6059943959, 6129078291, 6197473032, 6265130761, 6332052696,
  6398240664, 6463696454, 6528421818, 6592418471, 6655688091, 6718232317, 6780052752, 6841150916, 6901528336, 6961186503,
  7020126870, 7078350851, 7135859822, 7192655075, 7248737911, 7304109592, 7358771343, 7412724348, 7465969705, 7518508522,
  7570341869, 7621470775, 7671896230, 7721619185, 7770640550, 7818961196, 7866581899, 7913503449, 7959726595, 8005252044,
  8050080462, 8094212473, 8137649334, 8180392817, 8222443288, 8263801182, 8304466776, 8344440301, 8383722063, 8422312203,
  8460210817, 8497418684, 8533935800, 8569762113, 8604897523, 8639341882, 8673094992, 8706156605, 8738526555, 8770204491,
  8801190009, 8831482653, 8861082052, 8889987639, 8918198792, 8945714977, 8972535455, 8998659873, 9024087520, 9048817472,
  9072848743, 9096180284, 9118810981, 9140739814, 9161965532, 9182486816, 9202302275, 9221410445, 9239809962, 9257499208,
  9274476489, 9290740028, 9306288231, 9321119290, 9335230909, 9348621122, 9361287774, 9373228441, 9384440916, 9394922548,
  9404670977, 9413683289, 9421956757, 9429488453, 9436275310, 9442314164, 9447601687, 9452134382, 9455908632, 9458920668,
  9461166560, 9462642227, 9463343369, 9463265690, 9462404500, 9460754901, 9458311774, 9455069766, 9451023269, 9446166413,
  9440493039, 9433996686, 9426670562, 9418507609, 9409500270, 9399640572, 9388920087, 9377329886, 9364860488, 9351501805,
  9337243069, 9322072781, 9305978524, 9288946892, 9270963334, 9252011954, 9232075265, 9211133825, 9189165791, 9166146253,
  9142045513, 9117469125, 9092425011, 9066899792, 9040874483, 9014357027, 8987344542, 8959927724, 8931932272, 8903438472,
  8874443313, 8844943742, 8814936663, 8784418938, 8753387386, 8721838780, 8689763946, 8657165471, 8624039986, 8590384075,
  8556194270, 8521467051, 8486192657, 8450373660, 8414006378, 8377087086, 8339611976, 8301570726, 8262965895, 8223793519,
  8184049542, 8143729856, 8102830286, 8061346589, 8019274448, 7976602549, 7933333366, 7889462360, 7844984912, 7799896322,
  7754191809, 7707954279, 7661252110, 7613903963, 7565919451, 7517278295, 7467974995, 7418019338, 7367390236, 7316081895,
  7264183433, 7211593656, 7158306385, 7104315343, 7049614092, 6994196077, 6938054620, 6881200019, 6823608112, 6765271777,
  6706183698, 6646354429, 6585758291, 6524387494, 6462252746, 6399327108, 6335659774, 6271203885, 6205931186, 6139832671,
  6072899062, 6005120863, 5936509184, 5867033114, 5796682371, 5725446415, 5653314365, 5580297533, 5506361904, 5431495623,
  5355686501, 5278956280, 5201275810, 5122579708, 5042908522, 4962235780, 4880524367, 4797800142, 4714002945, 4629168200,
  4543221511, 4456184080, 4368027115, 4278729794, 4188276206, 4096642078, 4003801933, 3909736873, 3814423264, 3717836607,
  3619953177, 3520740663, 3420195029, 3318260944, 3214906579, 3110098375, 3003800599, 2895975056, 2786581967, 2675577776,
  2562917058, 2448550474, 2332436578, 2214503506, 2094689459, 1972927410, 1849143836, 1723258048, 1595181620, 1464815992,
  1332055602, 1196769356, 1058816290, 918034300, 774233802, 627192274, 476638056, 322239369, 163575748, 0]

private def c172_out : List Nat :=
[0, 96336079, 192081832, 287238165, 381805993, 475786351, 569180061, 661987898, 754210648, 845849134,
  936904105, 1027376290, 1117266400, 1206575128, 1295303148, 1383451144, 1471019783, 1558009681, 1644421437, 1730255660,
  1815512941, 1900193913, 1984299127, 2067829021, 2150784077, 2233164756, 2314972046, 2396205913, 2476866793, 2556955099,
  2636471226, 2715415547, 2793788416, 2871590166, 2948821109, 3025481503, 3101571617, 3177091701, 3252041983, 3326422669,
  3400233945, 3473475937, 3546148786, 3618252611, 3689787509, 3760753554, 3831150759, 3900979152, 3970238738, 4038929498,
  4107051390, 4174604347, 4241588278, 4308003068, 4373848536, 4439124517, 4503830820, 4567967228, 4631533500, 4694529366,
  4756955040, 4818811134, 4880097201, 4940812851, 5000957581, 5060530857, 5119532206, 5177961035, 5235816720, 5293099160,
  5349807664, 5405941511, 5461499948, 5516482187, 5570887407, 5624714754, 5677963438, 5730632534, 5782721079, 5834228075,
  5885152589, 5935493546, 5985249832, 6034420400, 6083004053, 6130999888, 6178406733, 6225223261, 6271448097, 6317079823,
  6362116972, 6406558151, 6450401795, 6493646288, 6536289962, 6578331096, 6619768045, 6660598974, 6700821992, 6740435146,
  6779436621, 6817824444, 6855596272, 6892750012, 6929283429, 6965194086, 7000479708, 7035137686, 7069165630, 7102560732,
  7135320323, 7167441583, 7198921587, 7229757333, 7259945696, 7289483421, 7318367161, 7346593452, 7374158707, 7401059221,
  7427291123, 7452850541, 7477733303, 7501935076, 7525451357, 7548277461, 7570408506, 7591839409, 7612564862, 7632579323,
  7651876994, 7670451870, 7688297562, 7705407358, 7721774195, 7737390621, 7752248757, 7766340255, 7779656240, 7792187273,
  7803923204, 7814853121, 7824965226, 7834246683, 7842683428, 7850259888, 7856958629, 7862759833, 7867639660, 7872135122,
  7876244514, 7879966105, 7883298155, 7886300503, 7889000395, 7891303410, 7893207745, 7894707311, 7895804533, 7896497552,
  7896784488, 7896663440, 7896128101, 7895180922, 7893819942, 7892043180, 7889848634, 7887229758, 7884179923, 7880706171,
  7876815629, 7872487686, 7867715483, 7862515567, 7856881047, 7850814462, 7844337502, 7837414390, 7830037983, 7822210773,
  7813940187, 7805214020, 7796029843, 7786385186, 7776277572, 7765704481, 7754668468, 7743166984, 7731192275, 7718741685,
  7705817801, 7692417936, 7678550009, 7664200639, 7649350838, 7634008546, 7618170878, 7601928528, 7585107192, 7567787153,
  7549965397, 7531638867, 7512804465, 7493459051, 7473599439, 7453222399, 7432318754, 7410891087, 7388936027, 7366450153,
  7343429995, 7319872029, 7295766490, 7271115946, 7245916712, 7220165059, 7193857174, 7166982732, 7139544288, 7111537873,
  7082959428, 7053804840, 7024069929, 6993750447, 6962842074, 6931333491, 6899227166, 6866518556, 6833203037, 6799275904,
  6764732370, 6729655337, 6694113176, 6657924544, 6621099047, 6583616401, 6545471099, 6506672922, 6467200776, 6427048861,
  6386306287, 6344871854, 6302739376, 6259902568, 6216354986, 6172090067, 6127101126, 6081398452, 6034957875, 5987772265,
  5939834297, 5891154516, 5841707234, 5791484651, 5740497466, 5688718731, 5636197628, 5582887288, 5528759444, 5473805080,
  5418014906, 5361379413, 5303909699, 5245574840, 5186364541, 5126268247, 5065275064, 5003396288, 4940597889, 4876867995,
  4812194401, 4746598830, 4680052115, 4612488854, 4543949575, 4474407784, 4403826345, 4332231095, 4259561850, 4185854009,
  4111033150, 4035120447, 3958087079, 3879912193, 3800579847, 3720065733, 3638344337, 3555396725, 3471199221, 3385727282,
  3298957137, 3210856427, 3121421062, 3030595654, 2938348313, 2844645415, 2749451154, 2652727258, 2554433862, 2454527318,
  2352962098, 2249688750, 2144665702, 2037820950, 1929092538, 1818413258, 1705709384, 1590899990, 1473896375, 1354599653,
  1232903872, 1108677460, 981778856, 852045189, 719285851, 583276888, 443744491, 300353301, 152675689, 0]

/-! ### Section 4: Stage-by-Stage Kernel-Checked Bounds -/

private theorem h_tailC_130 : tailC_130_1024 = mkTailCRaw 1024 130 := by decide +kernel
private theorem h_tailC_172 : tailC_172_44000 = mkTailCRaw 44000 172 := by decide +kernel

private theorem h_init_eq : gsInitList180 319 = s0Lit := by decide +kernel

private theorem h_fp_130 :
    checkFPBulk 130 129 6033050009 tailC_130_1024 189 0 sStar130.tail (sStar130.drop 130) = true := by
  decide +kernel

private theorem h_eig_130 :
    checkEigenBulk 130 54595767 55018990 1000000 tailC_130_1024 189 0 eVec130.tail (eVec130.drop 130) = true := by
  decide +kernel

private theorem h_init_130 :
    checkInitBound 1000000000 107706066770 s0Lit sStar130 eVec130 = true := by
  decide +kernel

private theorem h_pow_130 :
    107706066770 * 423223 ^ 40 ≤ 1 * 1000000 ^ 40 := by
  decide +kernel

private theorem h_out_130 :
    checkOutBound 1000000000 1 sStar130 eVec130 u130 = true := by
  decide +kernel

private theorem h_stage0_le :
    ∀ r ≤ 319, (runPrimalTours 319 130 1024 40 (gsInitList180 319)).getD r 0 ≤ u130.getD r 0 := by
  rw [h_init_eq]
  have hfs : (0 :: sStar130.tail) = sStar130 := rfl
  have hes : (0 :: eVec130.tail) = eVec130 := rfl
  exact perron_stage_le (s := 319) (b := 130) (epsP := 1024) (s_sub_b := 189) (b1 := 129)
    (cBulk := 46408076) (cTerm := 6033050009)
    (b1p := 54595767) (bp := 55018990) (p := 423223) (q := 1000000)
    (D := 1000000000) (A := 107706066770) (B := 1) (t := 40)
    (tailC := tailC_130_1024) (f0 := 0) (e0 := 0) (fTail := sStar130.tail) (eTail := eVec130.tail)
    (S_in := s0Lit) (U := u130)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_130 rfl rfl rfl (by decide) (by decide)
    (by rw [hfs]; exact h_fp_130) (by rw [hes]; exact h_eig_130)
    (by rw [hfs, hes]; exact h_init_130) h_pow_130 (by rw [hfs, hes]; exact h_out_130)

private theorem h_c172_all : runPrimalTours 319 172 44000 12 u130 = c172_out := by
  rw [runPrimalTours_eq_raw (s_sub_b := 147) (b1 := 171) (cBulk := 50593546) (tailC := tailC_172_44000)
    (by decide) (by decide) rfl rfl (by decide) h_tailC_172]
  decide +kernel

private theorem h_c5_closing_val :
    gsClosingVal 319 W14_D_FIN W14_EPS_172 (runCone 319 w14OuterCone c172_out) = 96336078 := by
  change gsClosingVal 319 172 44000 c172_out = 96336078
  decide +kernel

private theorem h_exp_closing :
    expMulCheckNat 1 96336078 D24 (17655443 * 17655443) (1000000 * 1000000) = true := by
  decide +kernel

/-! ### Section 5: Assemble `gsSchedUQ24_180 319 w14OuterStages <= c172_out` & Final Theorem -/

private theorem w14OuterStages_valid : ∀ st ∈ w14OuterStages, st.valid := by
  intro st hst
  simp only [w14OuterStages, List.mem_cons, List.not_mem_nil, or_false] at hst
  rcases hst with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem w14OuterCone_valid : coneValidList 319 319 w14OuterCone := by
  trivial

private theorem w14OuterCone_endTop : W14_D_FIN ≤ coneEndTop 319 319 w14OuterCone := by
  simp only [w14OuterCone, coneEndTop, coneValidTop, W14_D_FIN]
  decide

private theorem applyStage_primal (k : Nat) (S : List Nat) (β tours epsP : Nat) :
    applyStage k S (.primal β tours epsP) = runPrimalTours k β epsP tours S := rfl

private theorem h_sched_le_final :
    ∀ r ≤ 319, (gsSchedUQ24_180 319 w14OuterStages).getD r 0 ≤ c172_out.getD r 0 := by
  have h0_raw : gsSchedUQ24_180 319 w14OuterStages = (runPrimalTours 319 172 W14_EPS_172 12 (runPrimalTours 319 130 W14_EPS_PRE 40 (gsInitList180 319))) := by
    unfold gsSchedUQ24_180 w14OuterStages
    rw [List.foldl_cons, List.foldl_cons, List.foldl_nil, applyStage_primal, applyStage_primal]
  have h0 : gsSchedUQ24_180 319 w14OuterStages = (runPrimalTours 319 172 44000 12 (runPrimalTours 319 130 1024 40 (gsInitList180 319))) := by
    rw [show W14_EPS_PRE = 1024 from rfl, show W14_EPS_172 = 44000 from rfl] at h0_raw
    exact h0_raw

  intro r hr
  rw [h0, ← h_c172_all]
  exact runPrimalTours_mono_same (by decide) (by decide) (by decide) 12 h_stage0_le r hr

theorem w14_hermite_target_all_k :
    ∀ k, 2 ≤ k → k ≤ 319 →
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
  have hSn_0 := gsSchedUQ24_180_getD_k (by decide : 2 ≤ 319) w14OuterStages
  have ⟨hCone0_n, hConeMono_n⟩ :=
    runCone_mono_k (by decide : 2 ≤ 319) (le_refl 319)
      w14OuterCone_valid hSn_0 h_sched_le_final
  have hmono_n :=
    gsClosingVal_mono_k (epsClose := W14_EPS_172) (by decide : 2 ≤ 319) (le_refl 319)
      (by decide) (by decide) w14OuterCone_endTop hCone0_n hConeMono_n
  have hval_le :
      gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) ≤ 96336078 := by
    calc
      gsClosingVal k W14_D_FIN W14_EPS_172
          (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages))
        ≤ gsClosingVal 319 W14_D_FIN W14_EPS_172
            (runCone 319 w14OuterCone (gsSchedUQ24_180 319 w14OuterStages)) := hmono_k
      _ ≤ gsClosingVal 319 W14_D_FIN W14_EPS_172 (runCone 319 w14OuterCone c172_out) := hmono_n
      _ = 96336078 := h_c5_closing_val
  have hexp_le :
      Real.exp ((gsClosingVal k W14_D_FIN W14_EPS_172
        (runCone k w14OuterCone (gsSchedUQ24_180 k w14OuterStages)) : ℝ) / (D24 : ℝ)) ≤
      Real.exp ((96336078 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (by exact_mod_cast hval_le) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound h_exp_closing).2.2
  simp only [Nat.cast_one, one_mul] at hmain
  have hsq : (((17655443 * 17655443 : Nat) : ℝ)) / (((1000000 * 1000000 : Nat) : ℝ)) =
      ((W14_GAMMA_NUM : ℝ) / (W14_GAMMA_DEN : ℝ)) ^ 2 := by
    unfold W14_GAMMA_NUM W14_GAMMA_DEN
    norm_num
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w14_hermite_target_all_k

end HermiteSVP.W14.HermiteTarget
