import Submission.W6.W6PolyFast
import Submission.W6.W6PolyConstrs
import Submission.W6.W6MathBase

/-!
# Fast Sparse-Term Objective Verifier & General `T^k` Monotone `gsIterUQ24` (`W6SparseObj`)

Replaces `mkDm2HkzBasePair` + `mkFn4Pair3Aux` + `accumPair3` with direct `O(|terms|)` sparse-term
accumulation using `Nat.shiftLeft`-based `pow64Fast` / `prefSumFast`, O(1) `hkzTailRhsLit160` /
`hkzDropRhsLit160` decision trees, direct `(zLo zHi : List Int)` scanning (ZERO 4000-bit `aPacked`/`bPacked`
divisions!), and general `T^k` monotone `gsSplitUKCheck` (`b_prev ∈ {52, 96, 125}`).
Zero edits to `W6PolyFast` or `W6PolyConstrs`; strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 16000000

namespace HermiteSVP.W6.SparseObj

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private theorem nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private theorem chunk32_pos : 0 < CHUNK32 := by unfold CHUNK32; decide

/-! ## Section 1: General `T^k` Monotone `gsIterUQ24` Bound (`b_prev ∈ {52, 96, 125}`) -/

def gsInitRawGo (s : Nat) : Nat → List Nat → List Nat
  | 0, acc => 0 :: acc
  | r + 1, acc =>
    let r1 := Nat.add r 1
    let val := Nat.div (Nat.add (Nat.mul (Nat.mul r1 (Nat.sub s r1)) LN_LLL_NAT) 1) 2
    gsInitRawGo s r (val :: acc)

def gsTourRaw (s b_prev : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (Nat.sub s i)
    let cond := Nat.blt (Nat.add i b_prev) s
    let sTail := match cond with | true => tail.headD 0 | false => 0
    let val := Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub L 1) prev) sTail) L) 1) L) (lnGbHiLit L)) EPS_TOP_NAT
    let tail' := match cond with | true => tail.drop 1 | false => tail
    gsTourRaw s b_prev rem (Nat.add i 1) val tail' (val :: acc)

def gsIterUQ24AuxRaw (s b_prev : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24AuxRaw s b_prev t (gsTourRaw s b_prev (Nat.sub s 1) 0 0 (S.drop b_prev) [0])

def gsIterUQ24Raw (s b_prev T_inner : Nat) : List Nat :=
  gsIterUQ24AuxRaw s b_prev T_inner (gsInitRawGo s s [])

def listNatLe : List Nat → List Nat → Bool
  | [], [] => true
  | a :: as, b :: bs => Nat.ble a b && listNatLe as bs
  | _, _ => false

def lnGbHiEpsTopRev160 : List Nat := [49604445, 49508663, 49407943, 49311030, 49213554, 49115508, 49016887, 48913162, 48804234, 48703760, 48611899, 48500991, 48384681, 48286358, 48182726, 48083201, 48006984, 47896795, 47781052, 47669374, 47566748, 47453630, 47339744, 47225070, 47109618, 46993365, 46881405, 46768693, 46650046, 46530544, 46415452, 46299556, 46193488, 46076053, 45941588, 45816914, 45691317, 45658398, 45453953, 45331197, 45207536, 45082957, 44957446, 44830989, 44703572, 44575181, 44439898, 44309465, 44178010, 44045517, 43911970, 43777351, 43635453, 43498589, 43360599, 43221477, 43081179, 42933231, 42790492, 42646542, 42501333, 42354856, 42207089, 42058010, 41907594, 41748891, 41595665, 41441028, 41284952, 41127410, 40968376, 40895595, 40895595, 40719597, 40556630, 40377036, 40195483, 40027320, 39841923, 39654469, 39559936, 39369287, 39176432, 38981350, 38783957, 38584214, 38382081, 38194618, 37987690, 37778196, 37566035, 37369174, 37151743, 36931477, 36726982, 36501010, 36329527, 36117514, 35883125, 35645436, 35404310, 35159668, 34932262, 34680588, 34425080, 34165643, 33902110, 33656851, 33385160, 33108974, 32828165, 32576878, 32305160, 31976715, 31696617, 31399266, 31074047, 30783716, 30443514, 30148311, 29789891, 29462803, 29118412, 28764840, 28407392, 28038281, 27656702, 27269646, 26873043, 26466629, 26051831, 25620832, 25202478, 24747179, 24278430, 23795434, 23297031, 22781858, 22249515, 21697563, 21125545, 20531162, 19924060, 19276454, 18599797, 17891289, 17147187, 16363420, 15535784, 14658257, 13728584, 12727307, 11650478, 10484855, 9212593, 7812607, 6251225, 4488040, 2463438, 8400, 8400]

private def checkLockstepSO (f : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | i, x :: xs => Nat.beq x (f i) && checkLockstepSO f (Nat.add i 1) xs

private theorem checkLockstepSO_getD (f : Nat → Nat) :
    ∀ (xs : List Nat) (i k : Nat),
      checkLockstepSO f i xs = true → k < xs.length → xs.getD k 0 = f (i + k)
  | [], _, _, _, hk => by simp at hk
  | x :: xs, i, 0, h, _ => by
    unfold checkLockstepSO at h; simp only [Bool.and_eq_true] at h
    simpa using Nat.eq_of_beq_eq_true h.1
  | x :: xs, i, k + 1, h, hk => by
    unfold checkLockstepSO at h; simp only [Bool.and_eq_true] at h
    have hlt : k < xs.length := by simpa using hk
    have ih := checkLockstepSO_getD f xs (i + 1) k h.2 hlt
    simpa [List.getD_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using ih

private theorem checkLnGbHiEpsTopRev160 :
    checkLockstepSO (fun i => Nat.add (lnGbHiLit (Nat.sub 160 i)) EPS_TOP_NAT) 0 lnGbHiEpsTopRev160 = true := by decide

private theorem lnGbHiEpsTopRev160_len : lnGbHiEpsTopRev160.length = 161 := rfl

private theorem lnGbHiEpsTopRev160_getD {i : Nat} (hi : i ≤ 160) :
    lnGbHiEpsTopRev160.getD i 0 = Nat.add (lnGbHiLit (160 - i)) EPS_TOP_NAT := by
  simpa [nat_sub_eq] using checkLockstepSO_getD (fun j => Nat.add (lnGbHiLit (Nat.sub 160 j)) EPS_TOP_NAT)
    lnGbHiEpsTopRev160 0 i checkLnGbHiEpsTopRev160 (by rw [lnGbHiEpsTopRev160_len]; omega)

def gsTourRawFast (s b_prev lnB : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, cList, acc =>
    match Nat.blt (Nat.add i b_prev) s with
    | true =>
      let sTail := tail.headD 0
      let val := Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub b_prev 1) prev) sTail) b_prev) 1) b_prev) lnB
      gsTourRawFast s b_prev lnB rem (Nat.add i 1) val (tail.drop 1) cList (val :: acc)
    | false =>
      let L := Nat.sub s i
      let lnL := cList.headD 0
      let val := Nat.add (Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.sub L 1) prev) L) 1) L) lnL
      gsTourRawFast s b_prev lnB rem (Nat.add i 1) val tail (cList.drop 1) (val :: acc)

def gsIterUQ24AuxRawFast (s b_prev lnB : Nat) (cInit : List Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24AuxRawFast s b_prev lnB cInit t (gsTourRawFast s b_prev lnB (Nat.sub s 1) 0 0 (S.drop b_prev) cInit [0])

/-- General `T^k` monotone upper-bound check: verifies `T¹(init) ≤ init` and `(T^k(init))[m] ≤ uVal` (`k ≥ 1`). -/
def gsSplitUKCheck (s b m k uVal : Nat) : Bool :=
  match Nat.ble s 160 && Nat.ble b 160 with
  | false => false
  | true =>
    match k with
    | 0 => false
    | k' + 1 =>
      let lnB := lnGbHiEpsTopRev160.getD (Nat.sub 160 b) 0
      let cInit := lnGbHiEpsTopRev160.drop (Nat.sub 160 (fastMin b s))
      let s0 := gsInitRawGo s s []
      let s1 := gsTourRawFast s b lnB (Nat.sub s 1) 0 0 (s0.drop b) cInit [0]
      let sk := gsIterUQ24AuxRawFast s b lnB cInit k' s1
      listNatLe s1 s0 && Nat.ble (sk.getD m 0) uVal

private theorem gsInitRawGo_eq (s : Nat) :
    ∀ k acc, gsInitRawGo s k acc =
      ((List.range (k + 1)).map fun r => (r * (s - r) * LN_LLL_NAT + 1) / 2) ++ acc
  | 0, acc => by simp [gsInitRawGo]
  | r + 1, acc => by
    unfold gsInitRawGo
    rw [gsInitRawGo_eq s r]
    rw [List.range_succ (n := r + 1), List.map_append]
    simp only [List.append_assoc, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
    rfl

private theorem gsTourRaw_eq (s b_prev : Nat) :
    ∀ rem i prev tail acc, gsTourFastAux s b_prev rem i prev tail acc = gsTourRaw s b_prev rem i prev tail acc
  | 0, _, _, _, _ => rfl
  | rem + 1, i, prev, tail, acc => by
    unfold gsTourFastAux gsTourRaw
    exact gsTourRaw_eq s b_prev rem _ _ _ _

private theorem gsIterUQ24AuxRaw_eq (s b_prev : Nat) :
    ∀ T S, gsIterUQ24Aux s b_prev T S = gsIterUQ24AuxRaw s b_prev T S
  | 0, _ => rfl
  | t + 1, S => by
    unfold gsIterUQ24Aux gsIterUQ24AuxRaw
    rw [gsTourRaw_eq]
    exact gsIterUQ24AuxRaw_eq s b_prev t _

theorem gsIterUQ24_eq_raw (s b_prev T : Nat) :
    gsIterUQ24 s b_prev T = gsIterUQ24Raw s b_prev T := by
  unfold gsIterUQ24 gsIterUQ24Raw
  rw [gsInitRawGo_eq s s [], List.append_nil, gsIterUQ24AuxRaw_eq]

private theorem list_getD_drop {α : Type} (d : α) (l : List α) (k i : Nat) :
    (l.drop k).getD i d = l.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

private theorem listNatLe_sound :
    ∀ l1 l2, listNatLe l1 l2 = true → l1.length = l2.length ∧ ∀ r, l1.getD r 0 ≤ l2.getD r 0
  | [], [], _ => ⟨rfl, fun r => by simp⟩
  | [], _ :: _, h => by simp [listNatLe] at h
  | _ :: _, [], h => by simp [listNatLe] at h
  | a :: as, b :: bs, h => by
    unfold listNatLe at h
    simp only [Bool.and_eq_true] at h
    have ⟨hlen, hall⟩ := listNatLe_sound as bs h.2
    refine ⟨by simp [hlen], fun r => ?_⟩
    cases r with
    | zero => simpa using Nat.le_of_ble_eq_true h.1
    | succ r' => simpa using hall r'

private theorem list_getD_reverse_le {l1 l2 : List Nat}
    (hlen : l1.length = l2.length) (hle : ∀ r, l1.getD r 0 ≤ l2.getD r 0) :
    ∀ r, l1.reverse.getD r 0 ≤ l2.reverse.getD r 0 := by
  intro r
  by_cases hr : r < l1.length
  · have hr2 : r < l2.length := hlen ▸ hr
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)]
    simp only [Option.getD_some, List.getElem_reverse]
    have h := hle (l1.length - 1 - r)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
    simpa [hlen] using h
  · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem gsTourRaw_mono (s b_prev : Nat) :
    ∀ rem i prev1 prev2 tail1 tail2 acc1 acc2,
      prev1 ≤ prev2 →
      (∀ r, tail1.getD r 0 ≤ tail2.getD r 0) →
      acc1.length = acc2.length →
      (∀ r, acc1.getD r 0 ≤ acc2.getD r 0) →
      (gsTourRaw s b_prev rem i prev1 tail1 acc1).length = (gsTourRaw s b_prev rem i prev2 tail2 acc2).length ∧
      ∀ r, (gsTourRaw s b_prev rem i prev1 tail1 acc1).getD r 0 ≤ (gsTourRaw s b_prev rem i prev2 tail2 acc2).getD r 0
  | 0, _, _, _, _, _, acc1, acc2, _, _, hlen, hacc => by
    unfold gsTourRaw
    refine ⟨by simp [hlen], list_getD_reverse_le (by simp [hlen]) fun r => ?_⟩
    cases r with
    | zero => exact le_refl 0
    | succ r' => simpa using hacc r'
  | rem + 1, i, prev1, prev2, tail1, tail2, acc1, acc2, hprev, htail, hlen, hacc => by
    unfold gsTourRaw
    dsimp only
    have hsTail :
        (match Nat.blt (Nat.add i b_prev) s with | true => tail1.headD 0 | false => 0) ≤
        (match Nat.blt (Nat.add i b_prev) s with | true => tail2.headD 0 | false => 0) := by
      cases Nat.blt (Nat.add i b_prev) s with
      | false => exact le_refl 0
      | true =>
        have h0 := htail 0
        cases tail1 <;> cases tail2 <;> simp at h0 ⊢ <;> exact h0
    have hval :
        Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub (fastMin b_prev (Nat.sub s i)) 1) prev1)
          (match Nat.blt (Nat.add i b_prev) s with | true => tail1.headD 0 | false => 0)) (fastMin b_prev (Nat.sub s i))) 1)
          (fastMin b_prev (Nat.sub s i))) (lnGbHiLit (fastMin b_prev (Nat.sub s i)))) EPS_TOP_NAT ≤
        Nat.add (Nat.add (Nat.div (Nat.sub (Nat.add (Nat.add (Nat.mul (Nat.sub (fastMin b_prev (Nat.sub s i)) 1) prev2)
          (match Nat.blt (Nat.add i b_prev) s with | true => tail2.headD 0 | false => 0)) (fastMin b_prev (Nat.sub s i))) 1)
          (fastMin b_prev (Nat.sub s i))) (lnGbHiLit (fastMin b_prev (Nat.sub s i)))) EPS_TOP_NAT := by
      change (((fastMin b_prev (Nat.sub s i) - 1) * prev1 +
        (match Nat.blt (Nat.add i b_prev) s with | true => tail1.headD 0 | false => 0) +
        fastMin b_prev (Nat.sub s i) - 1) / fastMin b_prev (Nat.sub s i) +
        lnGbHiLit (fastMin b_prev (Nat.sub s i)) + EPS_TOP_NAT) ≤ _
      apply Nat.add_le_add_right
      apply Nat.add_le_add_right
      apply Nat.div_le_div_right
      apply Nat.sub_le_sub_right
      apply Nat.add_le_add_right
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hprev) hsTail
    have htail' : ∀ r,
        (match Nat.blt (Nat.add i b_prev) s with | true => tail1.drop 1 | false => tail1).getD r 0 ≤
        (match Nat.blt (Nat.add i b_prev) s with | true => tail2.drop 1 | false => tail2).getD r 0 := by
      intro r
      cases Nat.blt (Nat.add i b_prev) s with
      | false => exact htail r
      | true => rw [list_getD_drop, list_getD_drop]; exact htail (1 + r)
    exact gsTourRaw_mono s b_prev rem (Nat.add i 1) _ _ _ _ _ _ hval htail' (by simp [hlen]) fun r => by
      cases r with
      | zero => simpa using hval
      | succ r' => simpa using hacc r'

private theorem gsIterUQ24AuxRaw_mono (s b_prev : Nat) :
    ∀ T S1 S2, S1.length = S2.length → (∀ r, S1.getD r 0 ≤ S2.getD r 0) →
      (gsIterUQ24AuxRaw s b_prev T S1).length = (gsIterUQ24AuxRaw s b_prev T S2).length ∧
      ∀ r, (gsIterUQ24AuxRaw s b_prev T S1).getD r 0 ≤ (gsIterUQ24AuxRaw s b_prev T S2).getD r 0
  | 0, _, _, hlen, hle => ⟨hlen, hle⟩
  | t + 1, S1, S2, hlen, hle => by
    unfold gsIterUQ24AuxRaw
    have ⟨hl1, hm1⟩ := gsTourRaw_mono s b_prev (Nat.sub s 1) 0 0 0 (S1.drop b_prev) (S2.drop b_prev) [0] [0]
      (le_refl 0) (fun r => by rw [list_getD_drop, list_getD_drop]; exact hle (b_prev + r)) rfl (fun _ => le_refl _)
    exact gsIterUQ24AuxRaw_mono s b_prev t _ _ hl1 hm1

private theorem gsIterUQ24AuxRaw_antitone (s b_prev : Nat) :
    ∀ T S,
      (gsTourRaw s b_prev (Nat.sub s 1) 0 0 (S.drop b_prev) [0]).length = S.length →
      (∀ r, (gsTourRaw s b_prev (Nat.sub s 1) 0 0 (S.drop b_prev) [0]).getD r 0 ≤ S.getD r 0) →
      ∀ r, (gsIterUQ24AuxRaw s b_prev T S).getD r 0 ≤ S.getD r 0
  | 0, _, _, _, r => le_refl _
  | t + 1, S, hlen, hle, r => by
    unfold gsIterUQ24AuxRaw
    have ⟨_, hmono⟩ := gsIterUQ24AuxRaw_mono s b_prev t _ S hlen hle
    exact (hmono r).trans (gsIterUQ24AuxRaw_antitone s b_prev t S hlen hle r)

private theorem list_headD_eq_getD0 (l : List Nat) : l.headD 0 = l.getD 0 0 := by
  cases l <;> rfl

private theorem gsTourRawFast_eq (s b_prev : Nat) (hs160 : s ≤ 160) (hb160 : b_prev ≤ 160) :
    ∀ rem i prev tail acc,
      i + rem ≤ s →
      gsTourRawFast s b_prev (Nat.add (lnGbHiLit b_prev) EPS_TOP_NAT) rem i prev tail
        (lnGbHiEpsTopRev160.drop (160 - fastMin b_prev (s - i))) acc =
      gsTourRaw s b_prev rem i prev tail acc
  | 0, _, _, _, _, _ => rfl
  | rem + 1, i, prev, tail, acc, hle => by
    unfold gsTourRawFast gsTourRaw
    cases hc : Nat.blt (Nat.add i b_prev) s with
    | true =>
      have hlt : i + b_prev < s := Nat.blt_eq.mp hc
      have hmin1 : fastMin b_prev (s - i) = b_prev := by unfold fastMin; rw [Nat.ble_eq_true_of_le (by omega)]
      have hmin2 : fastMin b_prev (s - (i + 1)) = b_prev := by unfold fastMin; rw [Nat.ble_eq_true_of_le (by omega)]
      dsimp only
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hmin1 hmin2 ⊢
      rw [hmin1]
      have hrec := gsTourRawFast_eq s b_prev hs160 hb160 rem (i + 1)
        ((((b_prev - 1) * prev + tail.headD 0 + b_prev - 1) / b_prev) + (lnGbHiLit b_prev + EPS_TOP_NAT))
        (tail.drop 1)
        (((((b_prev - 1) * prev + tail.headD 0 + b_prev - 1) / b_prev) + (lnGbHiLit b_prev + EPS_TOP_NAT)) :: acc)
        (by omega)
      rw [hmin2] at hrec
      simpa only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, Nat.add_assoc] using hrec
    | false =>
      have hge : s ≤ i + b_prev := by
        rw [nat_add_eq] at hc
        by_contra h; exact absurd (Nat.blt_eq.mpr (show i + b_prev < s by omega)) (by rw [hc]; decide)
      have hmin1 : fastMin b_prev (s - i) = s - i := by
        unfold fastMin
        cases h : Nat.ble b_prev (s - i) with
        | true => dsimp only; have := Nat.le_of_ble_eq_true h; omega
        | false => rfl
      have hmin2 : fastMin b_prev (s - (i + 1)) = s - (i + 1) := by
        unfold fastMin
        cases h : Nat.ble b_prev (s - (i + 1)) with
        | true => dsimp only; have := Nat.le_of_ble_eq_true h; omega
        | false => rfl
      have hdrop : (lnGbHiEpsTopRev160.drop (160 - (s - i))).drop 1 = lnGbHiEpsTopRev160.drop (160 - (s - (i + 1))) := by
        rw [List.drop_drop]; congr 1; omega
      have hhd : (lnGbHiEpsTopRev160.drop (160 - (s - i))).headD 0 = lnGbHiLit (s - i) + EPS_TOP_NAT := by
        rw [list_headD_eq_getD0, list_getD_drop, Nat.add_zero, lnGbHiEpsTopRev160_getD (by omega)]
        rw [nat_add_eq]; congr 1; congr 1; omega
      dsimp only
      simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq] at hmin1 hmin2 ⊢
      rw [hmin1, hhd, hdrop]
      have hrec := gsTourRawFast_eq s b_prev hs160 hb160 rem (i + 1)
        ((((s - i - 1) * prev + 0 + (s - i) - 1) / (s - i)) + (lnGbHiLit (s - i) + EPS_TOP_NAT))
        tail
        (((((s - i - 1) * prev + 0 + (s - i) - 1) / (s - i)) + (lnGbHiLit (s - i) + EPS_TOP_NAT)) :: acc)
        (by omega)
      rw [hmin2] at hrec
      simpa only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, Nat.add_zero, Nat.add_assoc] using hrec

private theorem gsIterUQ24AuxRawFast_eq (s b_prev : Nat) (hs160 : s ≤ 160) (hb160 : b_prev ≤ 160) :
    ∀ t S,
      gsIterUQ24AuxRawFast s b_prev (Nat.add (lnGbHiLit b_prev) EPS_TOP_NAT)
        (lnGbHiEpsTopRev160.drop (160 - fastMin b_prev s)) t S =
      gsIterUQ24AuxRaw s b_prev t S
  | 0, _ => rfl
  | t + 1, S => by
    unfold gsIterUQ24AuxRawFast gsIterUQ24AuxRaw
    have ht := gsTourRawFast_eq s b_prev hs160 hb160 (Nat.sub s 1) 0 0 (S.drop b_prev) [0] (by rw [nat_sub_eq]; omega)
    simp only [Nat.sub_zero] at ht
    rw [ht]
    exact gsIterUQ24AuxRawFast_eq s b_prev hs160 hb160 t _

theorem gsSplitUKCheck_sound {s b m k uVal T : Nat} (hk : k ≤ T)
    (hchk : gsSplitUKCheck s b m k uVal = true) :
    (gsIterUQ24 s b T).getD m 0 ≤ uVal := by
  unfold gsSplitUKCheck at hchk
  cases hsb : (Nat.ble s 160 && Nat.ble b 160) with
  | false => rw [hsb] at hchk; simp at hchk
  | true =>
    rw [hsb] at hchk; dsimp only at hchk
    simp only [Bool.and_eq_true] at hsb
    have hs160 : s ≤ 160 := Nat.le_of_ble_eq_true hsb.1
    have hb160 : b ≤ 160 := Nat.le_of_ble_eq_true hsb.2
    have hlnB : lnGbHiEpsTopRev160.getD (Nat.sub 160 b) 0 = Nat.add (lnGbHiLit b) EPS_TOP_NAT := by
      rw [nat_sub_eq, lnGbHiEpsTopRev160_getD (by omega)]; congr 1; congr 1; omega
    cases k with
    | zero => simp at hchk
    | succ k' =>
      rw [gsIterUQ24_eq_raw]
      dsimp only at hchk
      rw [hlnB] at hchk
      have ht1 := gsTourRawFast_eq s b hs160 hb160 (Nat.sub s 1) 0 0 ((gsInitRawGo s s []).drop b) [0] (by rw [nat_sub_eq]; omega)
      simp only [Nat.sub_zero] at ht1
      have hc1 : Nat.sub 160 (fastMin b s) = 160 - fastMin b s := rfl
      rw [hc1, ht1, gsIterUQ24AuxRawFast_eq s b hs160 hb160 k'] at hchk
      simp only [Bool.and_eq_true] at hchk
      have ⟨hl10, hle10⟩ := listNatLe_sound _ _ hchk.1
      have hsk_le : (gsIterUQ24Raw s b (k' + 1)).getD m 0 ≤ uVal := Nat.le_of_ble_eq_true hchk.2
      have haux_add : ∀ a c S, gsIterUQ24AuxRaw s b (a + c) S = gsIterUQ24AuxRaw s b a (gsIterUQ24AuxRaw s b c S) := by
        intro a c
        induction c with
        | zero => intro S; rfl
        | succ c' ih =>
          intro S
          rw [show a + (c' + 1) = (a + c') + 1 by omega]
          change gsIterUQ24AuxRaw s b (a + c') (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]) =
            gsIterUQ24AuxRaw s b a (gsIterUQ24AuxRaw s b c' (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]))
          exact ih _
      have hstep : ∀ S,
          (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]).length = S.length →
          (∀ r, (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]).getD r 0 ≤ S.getD r 0) →
          (gsTourRaw s b (Nat.sub s 1) 0 0 ((gsIterUQ24AuxRaw s b (k' + 1) S).drop b) [0]).length = (gsIterUQ24AuxRaw s b (k' + 1) S).length ∧
          ∀ r, (gsTourRaw s b (Nat.sub s 1) 0 0 ((gsIterUQ24AuxRaw s b (k' + 1) S).drop b) [0]).getD r 0 ≤ (gsIterUQ24AuxRaw s b (k' + 1) S).getD r 0 := by
        intro S hl hle
        have := gsIterUQ24AuxRaw_mono s b (k' + 1) (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]) S hl hle
        have hcomm : gsTourRaw s b (Nat.sub s 1) 0 0 ((gsIterUQ24AuxRaw s b (k' + 1) S).drop b) [0] =
            gsIterUQ24AuxRaw s b (k' + 1) (gsTourRaw s b (Nat.sub s 1) 0 0 (S.drop b) [0]) := by
          have h1 := haux_add 1 (k' + 1) S
          have h2 := haux_add (k' + 1) 1 S
          rw [show (1 + (k' + 1) : Nat) = (k' + 1) + 1 by omega] at h1
          exact h1.symm.trans h2
        rw [hcomm]; exact this
      have ⟨hlk, hlek⟩ := hstep (gsInitRawGo s s []) hl10 hle10
      have hTsplit : T = (T - (k' + 1)) + (k' + 1) := by omega
      have hanti := gsIterUQ24AuxRaw_antitone s b (T - (k' + 1)) (gsIterUQ24Raw s b (k' + 1)) hlk hlek m
      have hrew : gsIterUQ24Raw s b T = gsIterUQ24AuxRaw s b (T - (k' + 1)) (gsIterUQ24Raw s b (k' + 1)) := by
        unfold gsIterUQ24Raw; conv_lhs => rw [hTsplit]
        rw [haux_add]
      rw [hrew]; exact hanti.trans hsk_le

/-! ## Section 2: O(1) `pow64Fast`, `prefSumFast`, `hkzTailRhsLit160`, `hkzDropRhsLit160` -/

@[inline] def B64M1 : Nat := 0xffffffffffffffff
@[inline] def pow64Fast (i : Nat) : Nat := Nat.shiftLeft 1 (Nat.mul 64 i)
@[inline] def prefSumFast (i : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 64 i)) 1) B64M1

theorem pow64Fast_eq (i : Nat) : pow64Fast i = BASE64 ^ i := by
  unfold pow64Fast BASE64
  change (1 <<< (64 * i)) = 18446744073709551616 ^ i
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.pow_mul]

private theorem prefSumFast_zero : prefSumFast 0 = 0 := by
  unfold prefSumFast B64M1; decide

theorem prefSumFast_eq (i : Nat) : prefSumFast i = ∑ j ∈ Finset.range i, BASE64 ^ j := by
  have hgeom : (∑ j ∈ Finset.range i, BASE64 ^ j) * B64M1 = BASE64 ^ i - 1 := by
    induction i with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Nat.add_mul, ih]
      have h1 : 1 ≤ BASE64 ^ k := Nat.one_le_pow k BASE64 (by unfold BASE64; decide)
      have hbm : B64M1 + 1 = BASE64 := by unfold B64M1 BASE64; decide
      have : BASE64 ^ k - 1 + BASE64 ^ k * B64M1 + 1 = BASE64 ^ k * (B64M1 + 1) := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [hbm, ← pow_succ] at this
      omega
  have hbm_pos : 0 < B64M1 := by unfold B64M1; decide
  have hpf : prefSumFast i = (pow64Fast i - 1) / B64M1 := rfl
  rw [hpf, pow64Fast_eq, ← hgeom, Nat.mul_div_cancel _ hbm_pos]

def hkzTailRhsLit160 (i : Nat) : Nat :=
  match Nat.blt i 161 with | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 4830000 | false => (match Nat.blt i 4 with | true => 13970604 | false => 26956700))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 43456254 | false => 63197452) | false => (match Nat.blt i 8 with | true => 85957671 | false => (match Nat.blt i 9 with | true => 111547251 | false => 139804037)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 170587017 | false => 203765069) | false => (match Nat.blt i 13 with | true => 239232597 | false => (match Nat.blt i 14 with | true => 276891023 | false => 316651901))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 358434519 | false => 402165345) | false => (match Nat.blt i 18 with | true => 447777343 | false => (match Nat.blt i 19 with | true => 495208691 | false => 544387524))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 595272383 | false => 647813924) | false => (match Nat.blt i 23 with | true => 701966713 | false => (match Nat.blt i 24 with | true => 757687192 | false => 814935564))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 873673642 | false => 933865676) | false => (match Nat.blt i 28 with | true => 995478116 | false => (match Nat.blt i 29 with | true => 1058479112 | false => 1122813343)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 1188476759 | false => 1255437057) | false => (match Nat.blt i 33 with | true => 1323670497 | false => (match Nat.blt i 34 with | true => 1393152584 | false => 1463859676))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 1535772882 | false => 1608866712) | false => (match Nat.blt i 38 with | true => 1683116895 | false => (match Nat.blt i 39 with | true => 1758507514 | false => 1835017752)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 1912618807 | false => 1991331885) | false => (match Nat.blt i 43 with | true => 2071082581 | false => (match Nat.blt i 44 with | true => 2151906334 | false => 2233742958))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 2316618326 | false => 2400495322) | false => (match Nat.blt i 48 with | true => 2485347469 | false => (match Nat.blt i 49 with | true => 2571215303 | false => 2658033466)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 2745772780 | false => 2834455002) | false => (match Nat.blt i 53 with | true => 2924067930 | false => (match Nat.blt i 54 with | true => 3014599720 | false => 3106016346))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 3198329124 | false => 3291527166) | false => (match Nat.blt i 58 with | true => 3385599946 | false => (match Nat.blt i 59 with | true => 3480537167 | false => 3576307920))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 3672923308 | false => 3770373847) | false => (match Nat.blt i 63 with | true => 3868650259 | false => (match Nat.blt i 64 with | true => 3967743525 | false => 4067625394))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 4168249005 | false => 4269663555) | false => (match Nat.blt i 68 with | true => 4371842106 | false => (match Nat.blt i 69 with | true => 4474795353 | false => 4578515527)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 4682976924 | false => 4788190117) | false => (match Nat.blt i 73 with | true => 4894147772 | false => (match Nat.blt i 74 with | true => 5000842792 | false => 5108250984))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 5216382662 | false => 5325231145) | false => (match Nat.blt i 78 with | true => 5434789876 | false => (match Nat.blt i 79 with | true => 5545052423 | false => 5656012506))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 5767663933 | false => 5879905520) | false => (match Nat.blt i 83 with | true => 5992826387 | false => (match Nat.blt i 84 with | true => 6106420744 | false => 6220667484))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 6335576405 | false => 6451142020) | false => (match Nat.blt i 88 with | true => 6567344024 | false => (match Nat.blt i 89 with | true => 6684192037 | false => 6801504732)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 6919350471 | false => 7037812179) | false => (match Nat.blt i 93 with | true => 7156885053 | false => (match Nat.blt i 94 with | true => 7276564404 | false => 7396845617))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 7517724135 | false => 7639202448) | false => (match Nat.blt i 98 with | true => 7761269249 | false => (match Nat.blt i 99 with | true => 7883920196 | false => 8007151065))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 8130957666 | false => 8255335908) | false => (match Nat.blt i 103 with | true => 8380281718 | false => (match Nat.blt i 104 with | true => 8505791142 | false => 8631866735))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 8758498176 | false => 8885681659) | false => (match Nat.blt i 108 with | true => 9013413456 | false => (match Nat.blt i 109 with | true => 9141689876 | false => 9270513509)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 9399874574 | false => 9529769576) | false => (match Nat.blt i 113 with | true => 9660195011 | false => (match Nat.blt i 114 with | true => 9791147506 | false => 9922623650))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 10054626061 | false => 10187145551) | false => (match Nat.blt i 118 with | true => 10320178892 | false => (match Nat.blt i 119 with | true => 10453722906 | false => 10587774458)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 10722330431 | false => 10857387814) | false => (match Nat.blt i 123 with | true => 10992943551 | false => (match Nat.blt i 124 with | true => 11129077956 | false => 11265616720))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 11402650525 | false => 11540176514) | false => (match Nat.blt i 128 with | true => 11678202622 | false => (match Nat.blt i 129 with | true => 11816709847 | false => 11955684832)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 12095135482 | false => 12235059123) | false => (match Nat.blt i 133 with | true => 12375458331 | false => (match Nat.blt i 134 with | true => 12516330465 | false => 12657667789))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 12799467712 | false => 12941732821) | false => (match Nat.blt i 138 with | true => 13084460602 | false => (match Nat.blt i 139 with | true => 13227648574 | false => 13371294259))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 13515395233 | false => 13659939315) | false => (match Nat.blt i 143 with | true => 13804933907 | false => (match Nat.blt i 144 with | true => 13950381513 | false => 14096274984))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 14242578567 | false => 14389313930) | false => (match Nat.blt i 148 with | true => 14536483625 | false => (match Nat.blt i 149 with | true => 14684080770 | false => 14832121900)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 14980600160 | false => 15129494948) | false => (match Nat.blt i 153 with | true => 15278813381 | false => (match Nat.blt i 154 with | true => 15428562519 | false => 15578735724))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 15729326451 | false => (match Nat.blt i 157 with | true => 15880332710 | false => 16031752516)) | false => (match Nat.blt i 159 with | true => 16183583902 | false => (match Nat.blt i 160 with | true => 16335829320 | false => 16488482472)))))))) | false => 0

def hkzDropRhsLit160 (i : Nat) : Nat :=
  match Nat.blt i 161 with | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 4096 | false => 4096) | false => (match Nat.blt i 3 with | true => 4830000 | false => (match Nat.blt i 4 with | true => 9140604 | false => 12986096))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 16499554 | false => 19741198) | false => (match Nat.blt i 8 with | true => 22760219 | false => (match Nat.blt i 9 with | true => 25589582 | false => 28256787)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 30782984 | false => 33178053) | false => (match Nat.blt i 13 with | true => 35467533 | false => (match Nat.blt i 14 with | true => 37658429 | false => 39760880))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 41782624 | false => 43730832) | false => (match Nat.blt i 18 with | true => 45611999 | false => (match Nat.blt i 19 with | true => 47431356 | false => 49178839))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 50884867 | false => 52541548) | false => (match Nat.blt i 23 with | true => 54152796 | false => (match Nat.blt i 24 with | true => 55720483 | false => 57248384))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 58738085 | false => 60192047) | false => (match Nat.blt i 28 with | true => 61612446 | false => (match Nat.blt i 29 with | true => 63001011 | false => 64334241)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 65663431 | false => 66960307) | false => (match Nat.blt i 33 with | true => 68233455 | false => (match Nat.blt i 34 with | true => 69482100 | false => 70707108))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 71913216 | false => 73093844) | false => (match Nat.blt i 38 with | true => 74250196 | false => (match Nat.blt i 39 with | true => 75390636 | false => 76510251)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 77601072 | false => 78713093) | false => (match Nat.blt i 43 with | true => 79750716 | false => (match Nat.blt i 44 with | true => 80823762 | false => 81836646))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 82875387 | false => 83877012) | false => (match Nat.blt i 48 with | true => 84852163 | false => (match Nat.blt i 49 with | true => 85867861 | false => 86818175)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 87739337 | false => 88682240) | false => (match Nat.blt i 53 with | true => 89612953 | false => (match Nat.blt i 54 with | true => 90531809 | false => 91416650))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 92312801 | false => 93198071) | false => (match Nat.blt i 58 with | true => 94072799 | false => (match Nat.blt i 59 with | true => 94937245 | false => 95770778))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 96615421 | false => 97450566) | false => (match Nat.blt i 63 with | true => 98276433 | false => (match Nat.blt i 64 with | true => 99093294 | false => 99881898))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 100623643 | false => 101414580) | false => (match Nat.blt i 68 with | true => 102178578 | false => (match Nat.blt i 69 with | true => 102953284 | false => 103720199)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 104461433 | false => 105213222) | false => (match Nat.blt i 73 with | true => 105957694 | false => (match Nat.blt i 74 with | true => 106695044 | false => 107408230))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 108131714 | false => 108848520) | false => (match Nat.blt i 78 with | true => 109558769 | false => (match Nat.blt i 79 with | true => 110262580 | false => 110960115))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 111651469 | false => 112241630) | false => (match Nat.blt i 83 with | true => 112920907 | false => (match Nat.blt i 84 with | true => 113594390 | false => 114246785))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 114908966 | false => 115565647) | false => (match Nat.blt i 88 with | true => 116202048 | false => (match Nat.blt i 89 with | true => 116848061 | false => 117312735)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 117845787 | false => 118461745) | false => (match Nat.blt i 93 with | true => 119072921 | false => (match Nat.blt i 94 with | true => 119679397 | false => 120281253))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 120878571 | false => 121478362) | false => (match Nat.blt i 98 with | true => 122066838 | false => (match Nat.blt i 99 with | true => 122650998 | false => 123230914))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 123806654 | false => 124378286) | false => (match Nat.blt i 103 with | true => 124945862 | false => (match Nat.blt i 104 with | true => 125509473 | false => 126075644))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 126631492 | false => 127183532) | false => (match Nat.blt i 108 with | true => 127731846 | false => (match Nat.blt i 109 with | true => 128276478 | false => 128823682)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 129361124 | false => 129895046) | false => (match Nat.blt i 113 with | true => 130425501 | false => (match Nat.blt i 114 with | true => 130952538 | false => 131476207))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 132002463 | false => 132519544) | false => (match Nat.blt i 118 with | true => 133033398 | false => (match Nat.blt i 119 with | true => 133544070 | false => 134051604)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 134556043 | false => 135057429) | false => (match Nat.blt i 123 with | true => 135555802 | false => (match Nat.blt i 124 with | true => 136134461 | false => 136538820))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 137033874 | false => 137526047) | false => (match Nat.blt i 128 with | true => 138026161 | false => (match Nat.blt i 129 with | true => 138507291 | false => 138975041)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 139450714 | false => 139923701) | false => (match Nat.blt i 133 with | true => 140399278 | false => (match Nat.blt i 134 with | true => 140872201 | false => 141337373))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 141799998 | false => 142265180) | false => (match Nat.blt i 138 with | true => 142727844 | false => (match Nat.blt i 139 with | true => 143188033 | false => 143645755))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 144101049 | false => 144544140) | false => (match Nat.blt i 143 with | true => 144994661 | false => (match Nat.blt i 144 with | true => 145447676 | false => 145893549))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 146303648 | false => 146735438) | false => (match Nat.blt i 148 with | true => 147169769 | false => (match Nat.blt i 149 with | true => 147597211 | false => 148041202)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 148478336 | false => 148894861) | false => (match Nat.blt i 153 with | true => 149318514 | false => (match Nat.blt i 154 with | true => 149749211 | false => 150173280))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 150590805 | false => (match Nat.blt i 157 with | true => 151006331 | false => 151419876)) | false => (match Nat.blt i 159 with | true => 151831462 | false => (match Nat.blt i 160 with | true => 152245501 | false => 152653234)))))))) | false => 0

private theorem hkzTailRhsLit160_check :
    (List.range 161).all (fun L => decide (hkzTailRhsLit160 L = hkzTailRhsNat L)) = true := by
  decide

private theorem hkzDropRhsLit160_check :
    (List.range' 2 159).all (fun L => decide (hkzDropRhsLit160 L = hkzDropRhsNat L)) = true := by
  decide

theorem hkzTailRhsLit160_eq {L : Nat} (hL : L ≤ 160) :
    hkzTailRhsLit160 L = hkzTailRhsNat L :=
  of_decide_eq_true (List.all_eq_true.mp hkzTailRhsLit160_check L (List.mem_range.mpr (by omega)))

theorem hkzDropRhsLit160_eq {L : Nat} (hL1 : 2 ≤ L) (hL2 : L ≤ 160) :
    hkzDropRhsLit160 L = hkzDropRhsNat L :=
  of_decide_eq_true (List.all_eq_true.mp hkzDropRhsLit160_check L (List.mem_range'.mpr ⟨L - 2, by omega, by omega⟩))

private theorem ico_succ_self (i : Nat) : Finset.Ico i (i + 1) = {i} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega

private theorem pow_eq_range_diff (i : Nat) :
    BASE64 ^ i = (∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - (∑ j ∈ Finset.range i, BASE64 ^ j) := by
  rw [Finset.sum_range_succ]; omega

private theorem foldl_add_eq_sum (f : Nat → Nat) (ls : List Nat) (init : Nat) :
    ls.foldl (fun acc r => acc + f r) init = init + (ls.map f).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem fastRange'_2_eq_range' {L : Nat} (hL : L ≤ 160) :
    fastRange' 2 (L - 1) = List.range' 2 (L - 1) := by
  have hall : (List.range 161).all (fun n => decide (fastRange' 2 (n - 1) = List.range' 2 (n - 1))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall L (List.mem_range.mpr (by omega)))

private theorem list_sum_range'_eq_finset_ico (f : Nat → Nat) (a n : Nat) :
    ((List.range' a n).map f).sum = ∑ r ∈ Finset.Ico a (a + n), f r := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1)]
    have hsplit : Finset.Ico a (a + (k + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

private theorem real_div_le_ceil_div (a d : Nat) (hd : 1 ≤ d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + (d - 1)) / d : Nat) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hd_pos]
  have hnat : a ≤ ((a + (d - 1)) / d) * d := by
    have h1 := Nat.div_add_mod (a + (d - 1)) d
    have h2 : (a + (d - 1)) % d < d := Nat.mod_lt _ (by omega)
    have h3 : ((a + (d - 1)) / d) * d = d * ((a + (d - 1)) / d) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

/-- Telescoping HKZ average-to-endpoint bound inside any HKZ-reduced segment `[a0, b0)`. -/
private theorem hkz_telescope_div {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ k, 1 ≤ k → k ≤ u + 1 - a0 →
      (∑ j ∈ Finset.Ico (u + 1 - k) (u + 1), z j) / (k : ℝ) - z u ≤
        (∑ r ∈ Finset.Ico 2 (k + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
  have hD : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hico : Finset.Ico (u + 1 - 1) (u + 1) = {u} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [hico]
    | succ m =>
      -- k = m + 2 >= 2, prev = m + 1 >= 1
      have hprev := ih (by omega) (by omega)
      set i := u - (m + 1)
      have hi_eq : u + 1 - (m + 2) = i := by omega
      have hi1_eq : u + 1 - (m + 1) = i + 1 := by omega
      have hP_split : ∑ j ∈ Finset.Ico i (u + 1), z j = z i + ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j := by
        have hs : Finset.Ico i (u + 1) = insert i (Finset.Ico (i + 1) (u + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
      have hsum_step : ∑ r ∈ Finset.Ico 2 (m + 3), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) =
          (∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) +
          (hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ) := by
        have hs : Finset.Ico 2 (m + 3) = insert (m + 2) (Finset.Ico 2 (m + 2)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), add_comm]
      have hstep_div :
          (∑ j ∈ Finset.Ico i (u + 1), z j) / ((m + 2 : Nat) : ℝ) -
          (∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((m + 1 : Nat) : ℝ) ≤
          ((hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
        cases m with
        | zero =>
          have hu_eq : i + 1 = u := by omega
          have hico1 : Finset.Ico (i + 1) (u + 1) = {u} := by
            rw [hu_eq]; exact ico_succ_self u
          rw [hP_split, hico1, Finset.sum_singleton]
          have hlov_i := hlov i (by omega) (by omega)
          rw [hu_eq] at hlov_i
          have ht2 : hkzStepTerm 2 = LN_LOVASZ_NAT / 2 := rfl
          rw [ht2]
          unfold LN_LOVASZ_Q24 LN_LOVASZ_NAT D24 at hlov_i
          unfold LN_LOVASZ_NAT D24
          norm_num at hlov_i ⊢
          linarith
        | succ m' =>
          set r := m' + 3
          have hr_eq : i + r = u + 1 := by omega
          have hce_i := hce i (by omega) (by omega) r (by omega) (by omega)
          rw [hr_eq] at hce_i
          have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
          have hr1_pos : (0 : ℝ) < ((r - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hne2 : Nat.beq r 2 = false := by
            cases h : Nat.beq r 2
            · rfl
            · have := Nat.eq_of_beq_eq_true h; omega
          have ht_eq : (hkzStepTerm r : ℝ) = (lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ) := by
            unfold hkzStepTerm; rw [hne2]; dsimp only
            rw [lnGbHiLit_eq (by omega)]; push_cast; rfl
          have halg : (∑ j ∈ Finset.Ico i (u + 1), z j) / (r : ℝ) -
              (∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r - 1 : Nat) : ℝ) =
              (((r - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := by
            rw [hP_split]
            have hcast : (r : ℝ) = ((r - 1 : Nat) : ℝ) + 1 := by
              have : r = (r - 1) + 1 := by omega
              exact_mod_cast this
            field_simp; rw [hcast]; ring
          have hcast_ce : ((r : Int) * ((lnGbCENat160 r : Int) + EPS_FP_Q24) : ℝ) =
              (r : ℝ) * ((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) := by
            unfold EPS_FP_Q24; push_cast; ring
          rw [show m' + 1 + 1 = r - 1 by omega]
          rw [halg, ht_eq]
          rw [hcast_ce] at hce_i
          have hdiv := div_le_div_of_nonneg_right hce_i (mul_pos hr_pos hr1_pos).le
          calc (((r - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ))
              ≤ ((r : ℝ) * ((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ)) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := hdiv
            _ = (((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
                field_simp
      rw [hi_eq, hsum_step]
      rw [hi1_eq] at hprev
      have hadd_div : ((∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) +
          (hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) =
          (∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) +
          ((hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) := add_div _ _ _
      rw [hadd_div]
      linarith

private theorem hkz_tail_ineq {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    (∑ j ∈ Finset.Ico a0 u, z j) - ((u - a0 : Nat) : ℝ) * z u ≤
      ((hkzTailRhsNat (u + 1 - a0) : Int) : ℝ) / (D24 : ℝ) := by
  set L := u + 1 - a0
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have htele := hkz_telescope_div hs160 hb0 ha0 hu hlov hce L (by omega) (le_refl _)
  have hidx_eq : u + 1 - L = a0 := by omega
  rw [hidx_eq] at htele
  have hmul := mul_le_mul_of_nonneg_left htele hL_pos.le
  have hP_split : ∑ j ∈ Finset.Ico a0 (u + 1), z j = (∑ j ∈ Finset.Ico a0 u, z j) + z u := by
    have hs : Finset.Ico a0 (u + 1) = insert u (Finset.Ico a0 u) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), add_comm]
  have hL_sub : (L : ℝ) = ((u - a0 : Nat) : ℝ) + 1 := by
    have : L = (u - a0) + 1 := by omega
    exact_mod_cast this
  have hlhs : (L : ℝ) * ((∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) - z u) =
      (∑ j ∈ Finset.Ico a0 u, z j) - ((u - a0 : Nat) : ℝ) * z u := by
    rw [hP_split]; field_simp; rw [hL_sub]; ring
  rw [hlhs] at hmul
  have hrhs_eq : (hkzTailRhsNat L : Nat) = ∑ r ∈ Finset.Ico 2 (L + 1), (L * hkzStepTerm r + (r - 2)) / (r - 1) := by
    unfold hkzTailRhsNat
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
    rw [foldl_add_eq_sum, Nat.zero_add, fastRange'_2_eq_range' (by omega), list_sum_range'_eq_finset_ico,
      show 2 + (L - 1) = L + 1 by omega]
  have hsum_le : (L : ℝ) * ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) ≤
      (hkzTailRhsNat L : ℝ) := by
    rw [hrhs_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
    have h1 := real_div_le_ceil_div (L * hkzStepTerm r) (r - 1) (by omega)
    have hr_sub : r - 1 - 1 = r - 2 := by omega
    rw [hr_sub, Nat.cast_mul] at h1
    simpa [mul_div_assoc] using h1
  have hrhs_div : (L : ℝ) * ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ)) ≤
      (hkzTailRhsNat L : ℝ) / (D24 : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hD_pos.le
  exact hmul.trans (by simpa using hrhs_div)

private theorem hkz_drop_ineq {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    z a0 - z u ≤ ((hkzDropRhsNat (u + 1 - a0) : Int) : ℝ) / (D24 : ℝ) := by
  set L := u + 1 - a0
  have hD_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  by_cases hL2 : L = 2
  · have hu_eq : u = a0 + 1 := by omega
    have hbeq : Nat.beq L 2 = true := by rw [hL2]; rfl
    unfold hkzDropRhsNat; rw [hbeq]; dsimp only
    rw [hu_eq]; simpa [LN_LOVASZ_Q24] using hlov a0 (le_refl _) (by omega)
  · have hL3 : 3 ≤ L := by omega
    have hbeq : Nat.beq L 2 = false := by
      cases h : Nat.beq L 2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hL2
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hce0 := hce a0 (le_refl _) (by omega) L (by omega) (by omega)
    have ha0L : a0 + L = u + 1 := by omega
    rw [ha0L] at hce0
    have hP_split : ∑ j ∈ Finset.Ico a0 (u + 1), z j = z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
      have hs : Finset.Ico a0 (u + 1) = insert a0 (Finset.Ico (a0 + 1) (u + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
    have hcast_ce : ((L : Int) * ((lnGbCENat160 L : Int) + EPS_FP_Q24) : ℝ) =
        (L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) := by
      unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have htop : z a0 - (∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) ≤
        ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by
      have hL1 : ((L - 1 : Nat) : ℝ) + 1 = (L : ℝ) := by
        have : (L - 1) + 1 = L := by omega
        exact_mod_cast this
      have h1 : (L : ℝ) * z a0 - ∑ j ∈ Finset.Ico a0 (u + 1), z j ≤
          (L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by
        have hlhs : (L : ℝ) * z a0 - (z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j) =
            ((L - 1 : Nat) : ℝ) * z a0 - ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
          rw [← hL1]; ring
        rw [hP_split, hlhs]; rw [hcast_ce] at hce0; exact hce0
      have hdiv := div_le_div_of_nonneg_right h1 hL_pos.le
      calc z a0 - (∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ)
          = ((L : ℝ) * z a0 - ∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) := by field_simp
        _ ≤ ((L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ)) / (L : ℝ) := hdiv
        _ = ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by field_simp
    have htele := hkz_telescope_div hs160 hb0 ha0 hu hlov hce L (by omega) (le_refl _)
    rw [show u + 1 - L = a0 by omega] at htele
    have hrhs_eq : (hkzDropRhsNat L : Nat) =
        (lnGbHiLit L + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) := by
      unfold hkzDropRhsNat; rw [hbeq]; dsimp only
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
      rw [foldl_add_eq_sum, Nat.zero_add, fastRange'_2_eq_range' (by omega), list_sum_range'_eq_finset_ico,
        show 2 + (L - 1) = L + 1 by omega]
    have hsum_le : ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) ≤
        ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) : Nat) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have h1 := real_div_le_ceil_div (hkzStepTerm r) (r - 1) (by omega)
      have hr_sub : r - 1 - 1 = r - 2 := by omega
      rwa [hr_sub] at h1
    have hsum_div := div_le_div_of_nonneg_right hsum_le hD_pos.le
    have hcomb : z a0 - z u ≤ (((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) +
        ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) : Nat) : ℝ)) / (D24 : ℝ) := by
      rw [add_div]; linarith
    rw [Int.cast_natCast, hrhs_eq]
    simpa [Nat.cast_add] using hcomb

/-! ## Section 3: Sparse-Term Dual Objective Accumulator (`ObjTerm` + `accumSparseObj`) -/

inductive ObjTerm where
  | prefix_ (r w : Nat)
  | splitU  (w : Nat)
  | lov     (i w : Nat)
  | ce      (i k w : Nat)
  | bdry    (w : Nat)
  | tail    (w : Nat)
  | t0      (w : Nat)
  | t1      (w : Nat)
  | hkzTail (a u w : Nat)
  | hkzDrop (a u w : Nat)
  deriving Repr

structure SparseObjCert where
  s          : Nat
  scale      : Nat
  cInt       : Nat
  lnCDivPiLo : Nat
  lnCDivPiHi : Nat
  lgsRLoQ24  : Int
  lgsRHiQ24  : Int
  qPacked    : Nat
  terms      : List ObjTerm
  boundQ24   : Int
  deriving Repr

private def splitIntS : Int → Nat × Nat
  | .ofNat k => (k, 0)
  | .negSucc k => (0, k + 1)

private theorem splitIntS_eq (x : Int) : ((splitIntS x).1 : Int) - ((splitIntS x).2 : Int) = x := by
  cases x with
  | ofNat k => simp [splitIntS]
  | negSucc k => unfold splitIntS; dsimp only; omega

/-- Single-pass `O(|terms|)` pure-`Nat` sparse dual accumulator (ZERO `BASE64^s` div/mod!). -/
def accumSparseObj (s m uVal lgsLoNat lgsHiNat t0Pos t0Neg : Nat) (t1Pair : Option (Nat × Nat)) :
    List ObjTerm → Nat → Nat → Nat → Nat → Nat → Bool × Nat × Nat × Nat × Nat × Nat
  | [], pAcc, nAcc, rPos, rNeg, sumW => (true, pAcc, nAcc, rPos, rNeg, sumW)
  | term :: rest, pAcc, nAcc, rPos, rNeg, sumW =>
    match term with
    | .prefix_ r w =>
      match Nat.ble 1 r && Nat.blt r s with
      | false => (false, 0, 0, 0, 0, 0)
      | true =>
        accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
          pAcc
          (Nat.add nAcc (Nat.mul w (prefSumFast r)))
          (Nat.add rPos (Nat.mul w (Nat.mul r (Nat.add (lnGbHiLit r) EPS_TOP_NAT))))
          (Nat.add rNeg (Nat.mul w (Nat.mul r lgsLoNat)))
          (Nat.add sumW w)
    | .splitU w =>
      let pfM := prefSumFast m
      let pfS := prefSumFast s
      accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
        (Nat.add pAcc (Nat.mul w (Nat.mul (Nat.sub s m) pfM)))
        (Nat.add nAcc (Nat.mul w (Nat.mul m (Nat.sub pfS pfM))))
        (Nat.add rPos (Nat.mul w (Nat.mul s uVal)))
        rNeg
        (Nat.add sumW w)
    | .lov i w =>
      match Nat.blt i (Nat.sub m 1) || (Nat.ble m i && Nat.blt i (Nat.sub s 1)) with
      | false => (false, 0, 0, 0, 0, 0)
      | true =>
        accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
          (Nat.add pAcc (Nat.mul w (pow64Fast i)))
          (Nat.add nAcc (Nat.mul w (pow64Fast (Nat.add i 1))))
          (Nat.add rPos (Nat.mul w LN_LOVASZ_NAT))
          rNeg
          (Nat.add sumW w)
    | .ce i k w =>
      match Nat.ble 2 k && ((Nat.ble (Nat.add i k) m) || (Nat.ble m i && Nat.ble (Nat.add i k) s)) with
      | false => (false, 0, 0, 0, 0, 0)
      | true =>
        accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
          (Nat.add pAcc (Nat.mul w (Nat.mul (Nat.sub k 1) (pow64Fast i))))
          (Nat.add nAcc (Nat.mul w (Nat.sub (prefSumFast (Nat.add i k)) (prefSumFast (Nat.add i 1)))))
          (Nat.add rPos (Nat.mul w (Nat.mul k (Nat.add (lnGbHiLit k) EPS_FP_NAT))))
          rNeg
          (Nat.add sumW w)
    | .bdry w =>
      accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
        (Nat.add pAcc (Nat.mul w (pow64Fast (Nat.sub m 1))))
        (Nat.add nAcc (Nat.mul w (pow64Fast m)))
        (Nat.add rPos (Nat.mul w LN_LLL_NAT))
        rNeg
        (Nat.add sumW w)
    | .tail w =>
      accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
        (Nat.add pAcc (Nat.mul w (pow64Fast (Nat.sub s 1))))
        nAcc
        (Nat.add rPos (Nat.mul w lgsHiNat))
        rNeg
        (Nat.add sumW w)
    | .t0 w =>
      accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
        pAcc
        (Nat.add nAcc (Nat.mul w (prefSumFast s)))
        (Nat.add rPos (Nat.mul w t0Pos))
        (Nat.add rNeg (Nat.mul w t0Neg))
        (Nat.add sumW w)
    | .t1 w =>
      match t1Pair with
      | none => (false, 0, 0, 0, 0, 0)
      | some (t1Pos, t1Neg) =>
        accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
          (Nat.add pAcc (Nat.mul w (prefSumFast s)))
          nAcc
          (Nat.add rPos (Nat.mul w t1Pos))
          (Nat.add rNeg (Nat.mul w t1Neg))
          (Nat.add sumW w)
    | .hkzTail a u w =>
      match (Nat.blt a u && Nat.blt u m) || (Nat.ble m a && Nat.blt a u && Nat.blt u s) with
      | false => (false, 0, 0, 0, 0, 0)
      | true =>
        let L := Nat.sub (Nat.add u 1) a
        accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
          (Nat.add pAcc (Nat.mul w (Nat.sub (prefSumFast u) (prefSumFast a))))
          (Nat.add nAcc (Nat.mul w (Nat.mul (Nat.sub u a) (pow64Fast u))))
          (Nat.add rPos (Nat.mul w (hkzTailRhsLit160 L)))
          rNeg
          (Nat.add sumW w)
    | .hkzDrop a u w =>
      match (Nat.blt a u && Nat.blt u m) || (Nat.ble m a && Nat.blt a u && Nat.blt u s) with
      | false => (false, 0, 0, 0, 0, 0)
      | true =>
        let L := Nat.sub (Nat.add u 1) a
        accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair rest
          (Nat.add pAcc (Nat.mul w (pow64Fast a)))
          (Nat.add nAcc (Nat.mul w (pow64Fast u)))
          (Nat.add rPos (Nat.mul w (hkzDropRhsLit160 L)))
          rNeg
          (Nat.add sumW w)

private theorem sum_range_ico_sub {s a b : Nat} (hab : a ≤ b) (hbs : b ≤ s) :
    prefSumFast b - prefSumFast a = ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j := by
  rw [prefSumFast_eq, prefSumFast_eq]
  have hsub : (∑ j ∈ Finset.range b, BASE64 ^ j) - (∑ j ∈ Finset.range a, BASE64 ^ j) =
      ∑ j ∈ Finset.Ico a b, BASE64 ^ j := by
    have hsplit : ∑ j ∈ Finset.range b, BASE64 ^ j =
        (∑ j ∈ Finset.range a, BASE64 ^ j) + ∑ j ∈ Finset.Ico a b, BASE64 ^ j := by
      have h1 : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
        ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range a) (Finset.Ico a b) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
      rw [h1, Finset.sum_union hdisj]
    omega
  rw [hsub]
  have h2 : ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j =
      ∑ j ∈ Finset.range s, if a ≤ j ∧ j < b then BASE64 ^ j else 0 := by
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h2, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega

private theorem sum_range_single {s i : Nat} (hi : i < s) :
    pow64Fast i = ∑ j ∈ Finset.range s, (if j = i then 1 else 0) * BASE64 ^ j := by
  rw [pow64Fast_eq]
  have h1 : ∑ j ∈ Finset.range s, (if j = i then 1 else 0) * BASE64 ^ j =
      ∑ j ∈ Finset.range s, if j = i then BASE64 ^ j else 0 := by
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, Finset.sum_ite_eq' (Finset.range s) i (fun j => BASE64 ^ j)]
  simp [Finset.mem_range.mpr hi]

private theorem sum_ico_eq_range_ite {s a b : Nat} (hbs : b ≤ s) (z : Nat → ℝ) :
    ∑ j ∈ Finset.Ico a b, z j = ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then (1 : ℝ) else 0) * z j := by
  have h1 : ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then (1 : ℝ) else 0) * z j =
      ∑ j ∈ Finset.range s, if a ≤ j ∧ j < b then z j else 0 := by
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext x; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega

private theorem single_eq_range_ite {s i : Nat} (hi : i < s) (z : Nat → ℝ) :
    z i = ∑ j ∈ Finset.range s, (if j = i then (1 : ℝ) else 0) * z j := by
  have h1 : ∑ j ∈ Finset.range s, (if j = i then (1 : ℝ) else 0) * z j =
      ∑ j ∈ Finset.range s, if j = i then z j else 0 := by
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [h1, Finset.sum_ite_eq' (Finset.range s) i z]
  simp [Finset.mem_range.mpr hi]

private theorem accum_step_inv {s : Nat} {z : Nat → ℝ}
    {pAcc nAcc rPos rNeg sumW w dp dn drPos drNeg : Nat}
    {pFn nFn dpFn dnFn : Nat → Nat}
    (hp : pAcc = ∑ j ∈ Finset.range s, pFn j * BASE64 ^ j)
    (hn : nAcc = ∑ j ∈ Finset.range s, nFn j * BASE64 ^ j)
    (hb : ∀ j < s, pFn j ≤ 160 * sumW ∧ nFn j ≤ 160 * sumW)
    (hineq : ∑ j ∈ Finset.range s, (((pFn j : Int) - (nFn j : Int) : Int) : ℝ) * z j ≤ ((rPos : Int) - (rNeg : Int) : ℝ) / (D24 : ℝ))
    (hdp : dp = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j)
    (hdn : dn = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j)
    (hdb : ∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160)
    (hdineq : ∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤ ((drPos : Int) - (drNeg : Int) : ℝ) / (D24 : ℝ)) :
    (Nat.add pAcc (Nat.mul w dp) = ∑ j ∈ Finset.range s, (pFn j + w * dpFn j) * BASE64 ^ j) ∧
    (Nat.add nAcc (Nat.mul w dn) = ∑ j ∈ Finset.range s, (nFn j + w * dnFn j) * BASE64 ^ j) ∧
    (∀ j < s, pFn j + w * dpFn j ≤ 160 * (Nat.add sumW w) ∧ nFn j + w * dnFn j ≤ 160 * (Nat.add sumW w)) ∧
    (∑ j ∈ Finset.range s, ((((pFn j + w * dpFn j : Nat) : Int) - ((nFn j + w * dnFn j : Nat) : Int) : Int) : ℝ) * z j ≤
      (((Nat.add rPos (Nat.mul w drPos) : Nat) : Int) - ((Nat.add rNeg (Nat.mul w drNeg) : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  simp only [nat_add_eq, nat_mul_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hp, hdp, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  · rw [hn, hdn, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  · intro j hj
    have ⟨h1, h2⟩ := hb j hj
    have ⟨d1, d2⟩ := hdb j hj
    exact ⟨by nlinarith, by nlinarith⟩
  · have hw : (0 : ℝ) ≤ (w : ℝ) := Nat.cast_nonneg w
    have hmul := mul_le_mul_of_nonneg_left hdineq hw
    have hsum_eq : ∑ j ∈ Finset.range s, ((((pFn j + w * dpFn j : Nat) : Int) - ((nFn j + w * dnFn j : Nat) : Int) : Int) : ℝ) * z j =
        (∑ j ∈ Finset.range s, (((pFn j : Int) - (nFn j : Int) : Int) : ℝ) * z j) +
        (w : ℝ) * (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by push_cast; ring
    have hrhs_eq : ((((rPos + w * drPos : Nat) : Int) : ℝ) - (((rNeg + w * drNeg : Nat) : Int) : ℝ)) / (D24 : ℝ) =
        ((rPos : Int) - (rNeg : Int) : ℝ) / (D24 : ℝ) + (w : ℝ) * (((drPos : Int) - (drNeg : Int) : ℝ) / (D24 : ℝ)) := by
      push_cast; ring
    rw [hsum_eq, hrhs_eq]; linarith

private theorem accum_step_prefix_ {s b_prev m r : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hc : (Nat.ble 1 r && Nat.blt r s) = true) :
    let dpFn : Nat → Nat := fun _ => 0
    let dnFn : Nat → Nat := fun j => if 0 ≤ j ∧ j < r then 1 else 0
    (0 = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (prefSumFast r = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      ((((Nat.mul r (Nat.add (lnGbHiLit r) EPS_TOP_NAT)) : Nat) : Int) -
       (((Nat.mul r (Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT)) : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have hs160 := hyp.hs_le
  simp only [Bool.and_eq_true] at hc
  have hr1 : 1 ≤ r := Nat.le_of_ble_eq_true hc.1
  have hrs : r < s := Nat.blt_eq.mp hc.2
  refine ⟨by simp, ?_, fun j _ => by dsimp only; split_ifs <;> omega, ?_⟩
  · have h := sum_range_ico_sub (s := s) (a := 0) (b := r) (Nat.zero_le r) (le_of_lt hrs)
    rwa [prefSumFast_zero, Nat.sub_zero] at h
  · have hp_hyp := hyp.hprefix r hr1 hrs
    have hlhs : ∑ j ∈ Finset.range s, ((((0 : Nat) : Int) - ((if 0 ≤ j ∧ j < r then 1 else 0 : Nat) : Int) : Int) : ℝ) * z j =
        -∑ j ∈ Finset.Ico 0 r, z j := by
      rw [sum_ico_eq_range_ite (le_of_lt hrs) z, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [hlhs]
    simp only [nat_mul_eq, nat_add_eq]
    have hrhs : (((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * (lnGbLoLit s + EPS_TOP_LO_NAT) : Nat) : Int) : ℝ) / (D24 : ℝ) =
        ((r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ) := by
      rw [lnGbHiLit_eq (by omega)]; unfold lnGbCENat160Lo EPS_TOP_Q24 EPS_TOP_LO_Q24; push_cast; ring
    rw [hrhs]; exact hp_hyp

private theorem accum_step_splitU {s b_prev m uVal : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2) (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m 0 ≤ uVal) :
    let dpFn : Nat → Nat := fun j => (s - m) * (if 0 ≤ j ∧ j < m then 1 else 0)
    let dnFn : Nat → Nat := fun j => m * (if m ≤ j ∧ j < s then 1 else 0)
    (Nat.mul (Nat.sub s m) (prefSumFast m) = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (Nat.mul m (Nat.sub (prefSumFast s) (prefSumFast m)) = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((Nat.mul s uVal : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have hs160 := hyp.hs_le
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbne
  have hD : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  simp only [nat_mul_eq, nat_sub_eq]
  refine ⟨?_, ?_, fun j _ => by split_ifs <;> omega, ?_⟩
  · have h := sum_range_ico_sub (s := s) (a := 0) (b := m) (Nat.zero_le m) (le_of_lt hms)
    rw [prefSumFast_zero, Nat.sub_zero] at h
    rw [h, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  · have h := sum_range_ico_sub (s := s) (a := m) (b := s) (le_of_lt hms) (le_refl s)
    rw [h, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
  · have hs_hyp := hyp.hsplit_U hbne
    have hlhs : ∑ j ∈ Finset.range s, (((( (s - m) * (if 0 ≤ j ∧ j < m then 1 else 0) : Nat) : Int) -
        ((m * (if m ≤ j ∧ j < s then 1 else 0) : Nat) : Int) : Int) : ℝ) * z j =
        ((s - m : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m, z j) - (m : ℝ) * (∑ j ∈ Finset.Ico m s, z j) := by
      rw [sum_ico_eq_range_ite (le_of_lt hms) z, sum_ico_eq_range_ite (le_refl s) z,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> (try omega) <;> push_cast <;> ring
    rw [hlhs]
    have hu_r : ((s : Int) * ((gsIterUQ24 s b_prev 25).getD m 0 : Int) : ℝ) / (D24 : ℝ) ≤
        (((s * uVal : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ) := by
      apply div_le_div_of_nonneg_right _ hD.le
      push_cast; simp only [sub_zero]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (Nat.cast_nonneg s)
    exact hs_hyp.trans hu_r

private theorem accum_step_lov {s b_prev m i : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2) (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hc : (Nat.blt i (Nat.sub m 1) || (Nat.ble m i && Nat.blt i (Nat.sub s 1))) = true) :
    let dpFn : Nat → Nat := fun j => if j = i then 1 else 0
    let dnFn : Nat → Nat := fun j => if j = i + 1 then 1 else 0
    (pow64Fast i = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (pow64Fast (Nat.add i 1) = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      ((LN_LOVASZ_NAT : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbne
  have hlov_i : i < s ∧ i + 1 < s ∧ z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ) := by
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
    rcases hc with h1 | ⟨h1, h2⟩
    · have hi : i < m - 1 := Nat.blt_eq.mp h1
      exact ⟨by omega, by omega, hyp.hlovasz_lo hbne i hi⟩
    · have hmi : m ≤ i := Nat.le_of_ble_eq_true h1
      have his : i < s - 1 := Nat.blt_eq.mp h2
      exact ⟨by omega, by omega, hyp.hlovasz_hi hbne i hmi his⟩
  refine ⟨sum_range_single hlov_i.1, sum_range_single hlov_i.2.1, fun j _ => by dsimp only; split_ifs <;> omega, ?_⟩
  have hlhs : ∑ j ∈ Finset.range s, ((((if j = i then 1 else 0 : Nat) : Int) - ((if j = i + 1 then 1 else 0 : Nat) : Int) : Int) : ℝ) * z j =
      z i - z (i + 1) := by
    rw [single_eq_range_ite hlov_i.1 z, single_eq_range_ite hlov_i.2.1 z, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hlhs]; simpa [LN_LOVASZ_Q24] using hlov_i.2.2

private theorem accum_step_ce {s b_prev m i k : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2) (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hc : (Nat.ble 2 k && (Nat.ble (Nat.add i k) m || (Nat.ble m i && Nat.ble (Nat.add i k) s))) = true) :
    let dpFn : Nat → Nat := fun j => (k - 1) * (if j = i then 1 else 0)
    let dnFn : Nat → Nat := fun j => if i + 1 ≤ j ∧ j < i + k then 1 else 0
    (Nat.mul (Nat.sub k 1) (pow64Fast i) = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (Nat.sub (prefSumFast (Nat.add i k)) (prefSumFast (Nat.add i 1)) = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((Nat.mul k (Nat.add (lnGbHiLit k) EPS_FP_NAT) : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have hs160 := hyp.hs_le
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbne
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  have hk2 : 2 ≤ k := Nat.le_of_ble_eq_true hc.1
  have hce_i : i < s ∧ i + k ≤ s ∧
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    rcases hc.2 with h1 | ⟨h1, h2⟩
    · have hik : i + k ≤ m := Nat.le_of_ble_eq_true h1
      exact ⟨by omega, by omega, hyp.hce_lo hbne i (by omega) k hk2 hik⟩
    · have hmi : m ≤ i := Nat.le_of_ble_eq_true h1
      have hik : i + k ≤ s := Nat.le_of_ble_eq_true h2
      exact ⟨by omega, hik, hyp.hce_hi hbne i hmi (by omega) k hk2 hik⟩
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  refine ⟨by rw [sum_range_single hce_i.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring,
          sum_range_ico_sub (by omega) hce_i.2.1,
          fun j _ => by split_ifs <;> omega, ?_⟩
  have hlhs : ∑ j ∈ Finset.range s, (((( (k - 1) * (if j = i then 1 else 0) : Nat) : Int) -
      ((if i + 1 ≤ j ∧ j < i + k then 1 else 0 : Nat) : Int) : Int) : ℝ) * z j =
      ((k - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (i + k), z j := by
    rw [single_eq_range_ite hce_i.1 z, sum_ico_eq_range_ite hce_i.2.1 z, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> (try omega) <;> push_cast <;> ring
  rw [hlhs]
  have hrhs : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ) =
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit_eq (by omega)]; unfold EPS_FP_Q24; push_cast; ring
  rw [hrhs]; exact hce_i.2.2

private theorem accum_step_bdry {s b_prev m : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2) (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z) :
    let dpFn : Nat → Nat := fun j => if j = m - 1 then 1 else 0
    let dnFn : Nat → Nat := fun j => if j = m then 1 else 0
    (pow64Fast (Nat.sub m 1) = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (pow64Fast m = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      ((LN_LLL_NAT : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbne
  simp only [nat_sub_eq]
  refine ⟨sum_range_single (s := s) (by omega), sum_range_single hms, fun j _ => by split_ifs <;> omega, ?_⟩
  have hlhs : ∑ j ∈ Finset.range s, ((((if j = m - 1 then 1 else 0 : Nat) : Int) - ((if j = m then 1 else 0 : Nat) : Int) : Int) : ℝ) * z j =
      z (m - 1) - z m := by
    rw [single_eq_range_ite (s := s) (by omega) z, single_eq_range_ite hms z, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hlhs]; simpa [LN_LLL_Q24] using hyp.hbdry_lll hbne

private theorem accum_step_tail {s b_prev m : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z) :
    let dpFn : Nat → Nat := fun j => if j = s - 1 then 1 else 0
    let dnFn : Nat → Nat := fun _ => 0
    (pow64Fast (Nat.sub s 1) = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (0 = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((Nat.add (lnGbHiLit s) EPS_TOP_NAT : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have hs2 := hyp.hs_pos
  have hs160 := hyp.hs_le
  simp only [nat_sub_eq, nat_add_eq]
  refine ⟨sum_range_single (s := s) (by omega), by simp, fun j _ => by split_ifs <;> omega, ?_⟩
  have hlhs : ∑ j ∈ Finset.range s, ((((if j = s - 1 then 1 else 0 : Nat) : Int) - ((0 : Nat) : Int) : Int) : ℝ) * z j = z (s - 1) := by
    rw [single_eq_range_ite (s := s) (by omega) z]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hlhs]
  have ht := hyp.hinner_tail rfl
  rw [lnGbHiLit_eq hs160]; simpa [EPS_TOP_Q24] using ht

private theorem accum_step_t0 {s b_prev m : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z) :
    let dpFn : Nat → Nat := fun _ => 0
    let dnFn : Nat → Nat := fun j => if 0 ≤ j ∧ j < s then 1 else 0
    (0 = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (prefSumFast s = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((splitIntS (-(s : Int) * t0Q24)).1 : Int) - ((splitIntS (-(s : Int) * t0Q24)).2 : Int) : ℝ) / (D24 : ℝ)) := by
  refine ⟨by simp, ?_, fun j _ => by dsimp only; split_ifs <;> omega, ?_⟩
  · have h := sum_range_ico_sub (s := s) (a := 0) (b := s) (Nat.zero_le s) (le_refl s)
    rwa [prefSumFast_zero, Nat.sub_zero] at h
  · have hlhs : ∑ j ∈ Finset.range s, ((((0 : Nat) : Int) - ((if 0 ≤ j ∧ j < s then 1 else 0 : Nat) : Int) : Int) : ℝ) * z j =
        -∑ j ∈ Finset.Ico 0 s, z j := by
      rw [sum_ico_eq_range_ite (le_refl s) z, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hsp : ((((splitIntS (-(s : Int) * t0Q24)).1 : Int) : ℝ) - (((splitIntS (-(s : Int) * t0Q24)).2 : Int) : ℝ)) =
        ((-(s : Int) * t0Q24 : Int) : ℝ) := by exact_mod_cast splitIntS_eq (-(s : Int) * t0Q24)
    rw [hlhs, hsp]; exact hyp.hinner_t0 rfl

private theorem accum_step_t1 {s b_prev m : Nat} {t0Q24 t1Val : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z) (ht1 : t1Opt = some t1Val) :
    let dpFn : Nat → Nat := fun j => if 0 ≤ j ∧ j < s then 1 else 0
    let dnFn : Nat → Nat := fun _ => 0
    (prefSumFast s = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (0 = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((splitIntS ((s : Int) * t1Val)).1 : Int) - ((splitIntS ((s : Int) * t1Val)).2 : Int) : ℝ) / (D24 : ℝ)) := by
  refine ⟨?_, by simp, fun j _ => by dsimp only; split_ifs <;> omega, ?_⟩
  · have h := sum_range_ico_sub (s := s) (a := 0) (b := s) (Nat.zero_le s) (le_refl s)
    rwa [prefSumFast_zero, Nat.sub_zero] at h
  · have hlhs : ∑ j ∈ Finset.range s, ((((if 0 ≤ j ∧ j < s then 1 else 0 : Nat) : Int) - ((0 : Nat) : Int) : Int) : ℝ) * z j =
        ∑ j ∈ Finset.Ico 0 s, z j := by
      rw [sum_ico_eq_range_ite (le_refl s) z]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    have hsp : ((((splitIntS ((s : Int) * t1Val)).1 : Int) : ℝ) - (((splitIntS ((s : Int) * t1Val)).2 : Int) : ℝ)) =
        (((s : Int) * t1Val : Int) : ℝ) := by exact_mod_cast splitIntS_eq ((s : Int) * t1Val)
    rw [hlhs, hsp]; exact hyp.hinner_t1 rfl t1Val ht1

private theorem accum_step_hkzTail {s b_prev m a u : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2) (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hc : ((Nat.blt a u && Nat.blt u m) || (Nat.ble m a && Nat.blt a u && Nat.blt u s)) = true) :
    let dpFn : Nat → Nat := fun j => if a ≤ j ∧ j < u then 1 else 0
    let dnFn : Nat → Nat := fun j => (u - a) * (if j = u then 1 else 0)
    (Nat.sub (prefSumFast u) (prefSumFast a) = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (Nat.mul (Nat.sub u a) (pow64Fast u) = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((hkzTailRhsLit160 (Nat.sub (Nat.add u 1) a) : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have hs160 := hyp.hs_le
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbne
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  have ht_i : a < u ∧ u < s ∧
      (∑ j ∈ Finset.Ico a u, z j) - ((u - a : Nat) : ℝ) * z u ≤
        ((hkzTailRhsNat (u + 1 - a) : Int) : ℝ) / (D24 : ℝ) := by
    rcases hc with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · have hau := Nat.blt_eq.mp h1; have hum := Nat.blt_eq.mp h2
      exact ⟨hau, by omega, hkz_tail_ineq hs160 (le_of_lt hms) hau hum
        (fun i _ hi => hyp.hlovasz_lo hbne i hi) (fun i _ hi k hk1 hk2 => hyp.hce_lo hbne i hi k hk1 hk2)⟩
    · have hma := Nat.le_of_ble_eq_true h1; have hau := Nat.blt_eq.mp h2; have hus := Nat.blt_eq.mp h3
      exact ⟨hau, hus, hkz_tail_ineq hs160 (le_refl s) hau hus
        (fun i hi1 hi2 => hyp.hlovasz_hi hbne i (by omega) hi2)
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbne i (by omega) hi2 k hk1 hk2)⟩
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  refine ⟨sum_range_ico_sub (le_of_lt ht_i.1) (le_of_lt ht_i.2.1),
          by rw [sum_range_single ht_i.2.1, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring,
          fun j _ => by split_ifs <;> omega, ?_⟩
  have hlhs : ∑ j ∈ Finset.range s, ((((if a ≤ j ∧ j < u then 1 else 0 : Nat) : Int) -
      (((u - a) * (if j = u then 1 else 0) : Nat) : Int) : Int) : ℝ) * z j =
      (∑ j ∈ Finset.Ico a u, z j) - ((u - a : Nat) : ℝ) * z u := by
    rw [sum_ico_eq_range_ite (le_of_lt ht_i.2.1) z, single_eq_range_ite ht_i.2.1 z,
        Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> (try omega) <;> push_cast <;> ring
  rw [hlhs, hkzTailRhsLit160_eq (by omega)]
  simpa using ht_i.2.2

private theorem accum_step_hkzDrop {s b_prev m a u : Nat} {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2) (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hc : ((Nat.blt a u && Nat.blt u m) || (Nat.ble m a && Nat.blt a u && Nat.blt u s)) = true) :
    let dpFn : Nat → Nat := fun j => if j = a then 1 else 0
    let dnFn : Nat → Nat := fun j => if j = u then 1 else 0
    (pow64Fast a = ∑ j ∈ Finset.range s, dpFn j * BASE64 ^ j) ∧
    (pow64Fast u = ∑ j ∈ Finset.range s, dnFn j * BASE64 ^ j) ∧
    (∀ j < s, dpFn j ≤ 160 ∧ dnFn j ≤ 160) ∧
    (∑ j ∈ Finset.range s, (((dpFn j : Int) - (dnFn j : Int) : Int) : ℝ) * z j ≤
      (((hkzDropRhsLit160 (Nat.sub (Nat.add u 1) a) : Nat) : Int) - ((0 : Nat) : Int) : ℝ) / (D24 : ℝ)) := by
  have hs160 := hyp.hs_le
  have ⟨hm1, hms⟩ := hyp.hm_bounds hbne
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hc
  have hd_i : a < u ∧ u < s ∧
      z a - z u ≤ ((hkzDropRhsNat (u + 1 - a) : Int) : ℝ) / (D24 : ℝ) := by
    rcases hc with ⟨h1, h2⟩ | ⟨⟨h1, h2⟩, h3⟩
    · have hau := Nat.blt_eq.mp h1; have hum := Nat.blt_eq.mp h2
      exact ⟨hau, by omega, hkz_drop_ineq hs160 (le_of_lt hms) hau hum
        (fun i _ hi => hyp.hlovasz_lo hbne i hi) (fun i _ hi k hk1 hk2 => hyp.hce_lo hbne i hi k hk1 hk2)⟩
    · have hma := Nat.le_of_ble_eq_true h1; have hau := Nat.blt_eq.mp h2; have hus := Nat.blt_eq.mp h3
      exact ⟨hau, hus, hkz_drop_ineq hs160 (le_refl s) hau hus
        (fun i hi1 hi2 => hyp.hlovasz_hi hbne i (by omega) hi2)
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbne i (by omega) hi2 k hk1 hk2)⟩
  simp only [nat_add_eq, nat_sub_eq]
  refine ⟨sum_range_single (s := s) (by omega), sum_range_single hd_i.2.1, fun j _ => by split_ifs <;> omega, ?_⟩
  have hlhs : ∑ j ∈ Finset.range s, ((((if j = a then 1 else 0 : Nat) : Int) -
      ((if j = u then 1 else 0 : Nat) : Int) : Int) : ℝ) * z j = z a - z u := by
    rw [single_eq_range_ite (s := s) (by omega) z, single_eq_range_ite hd_i.2.1 z, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [hlhs, hkzDropRhsLit160_eq (by omega) (by omega)]
  simpa using hd_i.2.2

private theorem accumSparseObj_sound_aux {s b_prev m uVal lgsLoNat lgsHiNat t0Pos t0Neg : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {t1Pair : Option (Nat × Nat)} {z : Nat → ℝ}
    (hbne : b_prev ≠ 2)
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m 0 ≤ uVal)
    (hlgsLo : lgsLoNat = Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT)
    (hlgsHi : lgsHiNat = Nat.add (lnGbHiLit s) EPS_TOP_NAT)
    (ht0P : t0Pos = (splitIntS (-(s : Int) * t0Q24)).1)
    (ht0N : t0Neg = (splitIntS (-(s : Int) * t0Q24)).2)
    (ht1P : t1Pair = t1Opt.map fun t1 => splitIntS ((s : Int) * t1)) :
    ∀ (terms : List ObjTerm) (pAcc nAcc rPos rNeg sumW : Nat) (pFn nFn : Nat → Nat),
      pAcc = ∑ j ∈ Finset.range s, pFn j * BASE64 ^ j →
      nAcc = ∑ j ∈ Finset.range s, nFn j * BASE64 ^ j →
      (∀ j < s, pFn j ≤ 160 * sumW ∧ nFn j ≤ 160 * sumW) →
      (∑ j ∈ Finset.range s, (((pFn j : Int) - (nFn j : Int) : Int) : ℝ) * z j ≤ ((rPos : Int) - (rNeg : Int) : ℝ) / (D24 : ℝ)) →
      ∀ (pOut nOut rPosOut rNegOut sumWOut : Nat),
      accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair terms pAcc nAcc rPos rNeg sumW =
        (true, pOut, nOut, rPosOut, rNegOut, sumWOut) →
      sumWOut < MAX_WEIGHT_SUM →
      evalPoly s pOut nOut z ≤ ((rPosOut : Int) - (rNegOut : Int) : ℝ) / (D24 : ℝ) := by
  have h0 : ∀ a w : Nat, Nat.add a (Nat.mul w 0) = a := fun a w => by simp
  intro terms
  induction terms with
  | nil =>
    intro pAcc nAcc rPos rNeg sumW pFn nFn hp hn hb hineq pOut nOut rPosOut rNegOut sumWOut hres hsw
    simp only [accumSparseObj, Prod.mk.injEq] at hres
    obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := hres
    have hltP : ∀ j < s, pFn j < BASE64 := fun j hj => by
      have := (hb j hj).1; unfold MAX_WEIGHT_SUM BASE64 at *; omega
    have hltN : ∀ j < s, nFn j < BASE64 := fun j hj => by
      have := (hb j hj).2; unfold MAX_WEIGHT_SUM BASE64 at *; omega
    unfold evalPoly
    have hrew : ∑ j ∈ Finset.range s, (((polyDigit pAcc j : Int) - (polyDigit nAcc j : Int) : Int) : ℝ) * z j =
        ∑ j ∈ Finset.range s, (((pFn j : Int) - (nFn j : Int) : Int) : ℝ) * z j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hp, polyDigit_sum_base hltP j hj', hn, polyDigit_sum_base hltN j hj']
    rw [hrew]; exact hineq
  | cons term rest ih =>
    intro pAcc nAcc rPos rNeg sumW pFn nFn hp hn hb hineq pOut nOut rPosOut rNegOut sumWOut hres hsw
    cases term with
    | prefix_ r w =>
      simp only [accumSparseObj] at hres
      cases hc : (Nat.ble 1 r && Nat.blt r s) with
      | false => rw [hc] at hres; simp at hres
      | true =>
        rw [hc] at hres; dsimp only at hres
        have ⟨h1, h2, h3, h4⟩ := accum_step_prefix_ hyp hc
        rw [← hlgsLo] at h4
        have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
        rw [h0] at hst
        exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | splitU w =>
      simp only [accumSparseObj] at hres
      have ⟨h1, h2, h3, h4⟩ := accum_step_splitU hbne hyp hu
      have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
      rw [h0] at hst
      exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | lov i w =>
      simp only [accumSparseObj] at hres
      cases hc : (Nat.blt i (Nat.sub m 1) || (Nat.ble m i && Nat.blt i (Nat.sub s 1))) with
      | false => rw [hc] at hres; simp at hres
      | true =>
        rw [hc] at hres; dsimp only at hres
        have ⟨h1, h2, h3, h4⟩ := accum_step_lov hbne hyp hc
        have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
        rw [h0] at hst
        exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | ce i k w =>
      simp only [accumSparseObj] at hres
      cases hc : (Nat.ble 2 k && (Nat.ble (Nat.add i k) m || (Nat.ble m i && Nat.ble (Nat.add i k) s))) with
      | false => rw [hc] at hres; simp at hres
      | true =>
        rw [hc] at hres; dsimp only at hres
        have ⟨h1, h2, h3, h4⟩ := accum_step_ce hbne hyp hc
        have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
        rw [h0] at hst
        exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | bdry w =>
      simp only [accumSparseObj] at hres
      have ⟨h1, h2, h3, h4⟩ := accum_step_bdry hbne hyp
      have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
      rw [h0] at hst
      exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | tail w =>
      simp only [accumSparseObj] at hres
      have ⟨h1, h2, h3, h4⟩ := accum_step_tail hyp
      rw [← hlgsHi] at h4
      have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
      rw [h0, h0] at hst
      exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | t0 w =>
      simp only [accumSparseObj] at hres
      have ⟨h1, h2, h3, h4⟩ := accum_step_t0 hyp
      rw [← ht0P, ← ht0N] at h4
      have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
      rw [h0] at hst
      exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | t1 w =>
      simp only [accumSparseObj] at hres
      cases ht1 : t1Opt with
      | none =>
        have hnone : t1Pair = none := by rw [ht1P, ht1]; rfl
        rw [hnone] at hres; simp at hres
      | some t1Val =>
        have hsome : t1Pair = some (splitIntS ((s : Int) * t1Val)) := by rw [ht1P, ht1]; rfl
        rw [hsome] at hres; dsimp only at hres
        rw [← hsome] at hres
        have ⟨h1, h2, h3, h4⟩ := accum_step_t1 hyp ht1
        have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
        rw [h0] at hst
        exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | hkzTail a u w =>
      simp only [accumSparseObj] at hres
      cases hc : ((Nat.blt a u && Nat.blt u m) || (Nat.ble m a && Nat.blt a u && Nat.blt u s)) with
      | false => rw [hc] at hres; simp at hres
      | true =>
        rw [hc] at hres; dsimp only at hres
        have ⟨h1, h2, h3, h4⟩ := accum_step_hkzTail hbne hyp hc
        have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
        rw [h0] at hst
        exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw
    | hkzDrop a u w =>
      simp only [accumSparseObj] at hres
      cases hc : ((Nat.blt a u && Nat.blt u m) || (Nat.ble m a && Nat.blt a u && Nat.blt u s)) with
      | false => rw [hc] at hres; simp at hres
      | true =>
        rw [hc] at hres; dsimp only at hres
        have ⟨h1, h2, h3, h4⟩ := accum_step_hkzDrop hbne hyp hc
        have hst := accum_step_inv hp hn hb hineq h1 h2 h3 h4 (w := w)
        rw [h0] at hst
        exact ih _ _ _ _ _ _ _ hst.1 hst.2.1 hst.2.2.1 hst.2.2.2 _ _ _ _ _ hres hsw

/-! ## Section 4: Direct `(zLo zHi : List Int)` Pure-`Nat` Objective Scanner & Soundness -/

private def BIG_U          : Nat := 16777216000          -- 1000 * D24
private def BIG_U2         : Nat := 33554432000          -- 2000 * D24
private def HALF_D24       : Nat := 8388608              -- D24 / 2
private def HALF_D24_BIG_U : Nat := 140737488355328000   -- (D24 / 2) * BIG_U
private def BIAS32_D24     : Nat := 36028797018963968    -- BIAS32 * D24
private def SEG_M2         : Nat := 16743661568          -- BIG_U - 2 * D24
private def SEG_M32        : Nat := 16752050176          -- BIG_U - 3 * (D24 / 2)
private def SEG_M1         : Nat := 16760438784          -- BIG_U - D24
private def SEG_M34        : Nat := 16764633088          -- BIG_U - 3 * (D24 / 4)
private def SEG_M12        : Nat := 16768827392          -- BIG_U - D24 / 2
private def SEG_M38        : Nat := 16770924544          -- BIG_U - 3 * (D24 / 8)
private def SEG_M14        : Nat := 16773021696          -- BIG_U - D24 / 4
private def SEG_M18        : Nat := 16775118848          -- BIG_U - D24 / 8
private def SEG_M116       : Nat := 16776167424          -- BIG_U - D24 / 16
private def SEG_0          : Nat := 16777216000          -- BIG_U
private def SEG_P116       : Nat := 16778264576          -- BIG_U + D24 / 16
private def SEG_P18        : Nat := 16779313152          -- BIG_U + D24 / 8
private def SEG_P14        : Nat := 16781410304          -- BIG_U + D24 / 4
private def SEG_P38        : Nat := 16783507456          -- BIG_U + 3 * (D24 / 8)
private def SEG_P12        : Nat := 16785604608          -- BIG_U + D24 / 2
private def SEG_P34        : Nat := 16789798912          -- BIG_U + 3 * (D24 / 4)
private def SEG_P1         : Nat := 16793993216          -- BIG_U + D24
private def SEG_P32        : Nat := 16802381824          -- BIG_U + 3 * (D24 / 2)
private def SEG_P2         : Nat := 16810770432          -- BIG_U + 2 * D24
private def C0_D24         : Nat := 23351602970624       -- C0_Q24  * D24
private def C16_D24        : Nat := 19914555392000       -- C16_Q24 * D24
private def C8_D24         : Nat := 16055795712000       -- C8_Q24  * D24
private def C0q_D24        : Nat := 9999220736000        -- C0q_Q24 * D24
private def C38_D24        : Nat := 5838471168000        -- C38_Q24 * D24
private def C1_D24         : Nat := 3221225472000        -- C1_Q24  * D24
private def C1q_D24        : Nat := 751619276800         -- C1q_Q24 * D24
private def C2_D24         : Nat := 111568486400         -- C2_Q24  * D24
private def C32_D24        : Nat := 436207616            -- C32_Q24 * D24
private def C3_D24         : Nat := 33554432             -- C3_Q24  * D24

private def splitInt : Int → Nat × Nat
  | .ofNat k => (k, 0)
  | .negSucc k => (0, k + 1)

private theorem splitInt_eq (x : Int) : ((splitInt x).1 : Int) - ((splitInt x).2 : Int) = x := by
  cases x with
  | ofNat k => simp [splitInt]
  | negSucc k => unfold splitInt; dsimp only; omega

private def MASK64 : Nat := 18446744073709551615
private def MASK32 : Nat := 4294967295

private theorem land_mask64_eq_mod (x : Nat) : Nat.land x MASK64 = x % BASE64 := by
  have h1 : MASK64 = 2 ^ 64 - 1 := by decide
  have h2 : BASE64 = 2 ^ 64 := by decide
  rw [h1, h2]; exact Nat.and_two_pow_sub_one_eq_mod x 64

private theorem shr_64_eq_div (x : Nat) : Nat.shiftRight x 64 = x / BASE64 := by
  have h2 : BASE64 = 2 ^ 64 := by decide
  rw [h2]; exact Nat.shiftRight_eq_div_pow x 64

private theorem land_mask32_eq_mod (x : Nat) : Nat.land x MASK32 = x % CHUNK32 := by
  have h1 : MASK32 = 2 ^ 32 - 1 := by decide
  have h2 : CHUNK32 = 2 ^ 32 := by decide
  rw [h1, h2]; exact Nat.and_two_pow_sub_one_eq_mod x 32

private theorem shr_32_eq_div (x : Nat) : Nat.shiftRight x 32 = x / CHUNK32 := by
  have h2 : CHUNK32 = 2 ^ 32 := by decide
  rw [h2]; exact Nat.shiftRight_eq_div_pow x 32

/-! ### Exact Convexity of `u ↦ log(theta3(π * exp(-u)))` (Reduces 20-Segment Envelope to 2 Endpoints!) -/

private noncomputable def gTheta (u : ℝ) : ℝ := Real.log (theta3 (Real.pi * Real.exp (-u)))

private theorem gTheta_sym (u : ℝ) : gTheta u = u / 2 + gTheta (-u) := by
  unfold gTheta
  have ha : 0 < Real.pi * Real.exp (-u) := mul_pos Real.pi_pos (Real.exp_pos _)
  have hdual := theta3_eq_dual ha
  have h1 : Real.pi / (Real.pi * Real.exp (-u)) = Real.exp u := by
    rw [div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div, ← Real.exp_neg, neg_neg]
  have h2 : Real.pi ^ 2 / (Real.pi * Real.exp (-u)) = Real.pi * Real.exp u := by
    rw [sq, mul_div_mul_left _ _ Real.pi_ne_zero, div_eq_mul_inv, ← Real.exp_neg, neg_neg]
  have hsqrt : Real.sqrt (Real.exp u) = Real.exp (u / 2) := (Real.exp_half u).symm
  rw [h1, h2, hsqrt] at hdual
  rw [hdual, Real.log_mul (Real.exp_pos _).ne' (MathBase.theta3_pos (mul_pos Real.pi_pos (Real.exp_pos _))).ne',
      Real.log_exp, neg_neg]

private theorem pow_le_exp_half (k : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
  have := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hle : x ^ k / (k.factorial : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  have hfac : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [mul_comm]; exact (div_le_iff₀ hfac).mp (hle.trans this)

private theorem term_mul_exp_le (y : ℝ) : y * Real.exp (-y) ≤ 2 * Real.exp (-(y / 2)) := by
  have h1 : y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
  have h2 : y ≤ 2 * Real.exp (y / 2) := by linarith
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-y)).le
  calc y * Real.exp (-y) ≤ 2 * Real.exp (y / 2) * Real.exp (-y) := h3
    _ = 2 * (Real.exp (y / 2) * Real.exp (-y)) := by ring
    _ = 2 * Real.exp (-(y / 2)) := by rw [← Real.exp_add]; congr 2; ring

private theorem summable_exp_neg_sq_mul {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hr : 0 ≤ Real.exp (-c) ∧ Real.exp (-c) < 1 := ⟨(Real.exp_pos _).le, Real.exp_lt_one_iff.mpr (by linarith)⟩
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) (summable_geometric_of_lt_one hr.1 hr.2)
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hsq : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
    push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  nlinarith

private theorem summable_poly_exp_neg_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ 2) ^ k * Real.exp (-c * ((n + 1 : ℕ) : ℝ) ^ 2) := by
  have hc2 : 0 < c / 2 := by linarith
  have hs := (summable_exp_neg_sq_mul hc2).mul_left ((k.factorial : ℝ) / (c / 2) ^ k)
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg (sq_nonneg _) _) (Real.exp_pos _).le) (fun n => ?_) hs
  set m2 : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hm2 : 0 ≤ m2 := sq_nonneg _
  have hpow := pow_le_exp_half k (c / 2 * m2) (mul_nonneg hc2.le hm2)
  have h1 : m2 ^ k ≤ ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (c / 2 * m2) := by
    rw [mul_pow] at hpow
    have hpos : 0 < (c / 2) ^ k := pow_pos hc2 k
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-c * m2)).le
  calc m2 ^ k * Real.exp (-c * m2)
      ≤ ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (c / 2 * m2) * Real.exp (-c * m2) := h2
    _ = ((k.factorial : ℝ) / (c / 2) ^ k) * (Real.exp (c / 2 * m2) * Real.exp (-c * m2)) := by ring
    _ = ((k.factorial : ℝ) / (c / 2) ^ k) * Real.exp (-(c / 2) * m2) := by rw [← Real.exp_add]; congr 2; ring

private noncomputable def tFn (x : ℝ) : ℝ := Real.pi * Real.exp (-x)
private noncomputable def f0 (n : ℕ) (x : ℝ) : ℝ := Real.exp (-tFn x * ((n + 1 : ℕ) : ℝ) ^ 2)
private noncomputable def f1 (n : ℕ) (x : ℝ) : ℝ := tFn x * ((n + 1 : ℕ) : ℝ) ^ 2 * Real.exp (-tFn x * ((n + 1 : ℕ) : ℝ) ^ 2)
private noncomputable def f2 (n : ℕ) (x : ℝ) : ℝ :=
  (tFn x ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 - tFn x * ((n + 1 : ℕ) : ℝ) ^ 2) * Real.exp (-tFn x * ((n + 1 : ℕ) : ℝ) ^ 2)

private theorem hasDerivAt_tFn (x : ℝ) : HasDerivAt tFn (-tFn x) x := by
  unfold tFn
  have h := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  simpa [mul_neg, neg_mul] using h.const_mul Real.pi

private theorem hasDerivAt_f0 (n : ℕ) (x : ℝ) : HasDerivAt (f0 n) (f1 n x) x := by
  unfold f0 f1
  have h1 : HasDerivAt (fun y => -tFn y * ((n + 1 : ℕ) : ℝ) ^ 2) (tFn x * ((n + 1 : ℕ) : ℝ) ^ 2) x := by
    have ht := (hasDerivAt_tFn x).neg.mul_const (((n + 1 : ℕ) : ℝ) ^ 2)
    simpa [neg_neg] using ht
  have h2 := h1.exp
  convert h2 using 1; ring

private theorem hasDerivAt_f1 (n : ℕ) (x : ℝ) : HasDerivAt (f1 n) (f2 n x) x := by
  unfold f1 f2
  set m2 : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hA : HasDerivAt (fun y => tFn y * m2) (-tFn x * m2) x :=
    (hasDerivAt_tFn x).mul_const m2
  have hB : HasDerivAt (fun y => Real.exp (-tFn y * m2)) (tFn x * m2 * Real.exp (-tFn x * m2)) x :=
    hasDerivAt_f0 n x
  have hP := hA.mul hB
  convert hP using 1; ring

private theorem tsum_f0_hasDerivAt {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y => ∑' n : ℕ, f0 n y) (∑' n : ℕ, f1 n x) x := by
  set R : ℝ := |x| + 1
  have hR : 0 < R := by positivity
  have hmem : x ∈ Set.Ioo (-R) 1 := ⟨by linarith [neg_abs_le x], hx⟩
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) 1 := ⟨by linarith, by norm_num⟩
  set cLo : ℝ := Real.pi * Real.exp (-1)
  set cHi : ℝ := Real.pi * Real.exp R
  have hcLo : 0 < cLo := mul_pos Real.pi_pos (Real.exp_pos _)
  have hu_sum : Summable fun n : ℕ => cHi * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 1 * Real.exp (-cLo * ((n + 1 : ℕ) : ℝ) ^ 2) := by
    simpa [mul_assoc] using (summable_poly_exp_neg_sq hcLo 1).mul_left cHi
  refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_f0 n y) (fun n y hy => ?_) h0mem (by simpa [f0, tFn] using summable_exp_neg_sq_mul (mul_pos Real.pi_pos (Real.exp_pos 0))) hmem
  have ht_lo : cLo ≤ tFn y := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.2])) Real.pi_pos.le
  have ht_hi : tFn y ≤ cHi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.1])) Real.pi_pos.le
  unfold f1
  have hty : 0 ≤ tFn y := (mul_pos Real.pi_pos (Real.exp_pos _)).le
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hty (sq_nonneg _)) (Real.exp_pos _).le)]
  have hexp : Real.exp (-tFn y * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ Real.exp (-cLo * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ((n + 1 : ℕ) : ℝ)])
  simp only [pow_one]
  exact mul_le_mul (mul_le_mul_of_nonneg_right ht_hi (sq_nonneg _)) hexp (Real.exp_pos _).le (mul_nonneg (mul_pos Real.pi_pos (Real.exp_pos R)).le (sq_nonneg _))

private theorem tsum_f1_hasDerivAt {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y => ∑' n : ℕ, f1 n y) (∑' n : ℕ, f2 n x) x := by
  set R : ℝ := |x| + 1
  have hmem : x ∈ Set.Ioo (-R) 1 := ⟨by linarith [neg_abs_le x], hx⟩
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-R) 1 := ⟨by linarith [abs_nonneg x], by norm_num⟩
  set cLo : ℝ := Real.pi * Real.exp (-1)
  set cHi : ℝ := Real.pi * Real.exp R
  have hcLo : 0 < cLo := mul_pos Real.pi_pos (Real.exp_pos _)
  have hcHi : 0 ≤ cHi := mul_nonneg Real.pi_pos.le (Real.exp_pos _).le
  have hu_sum : Summable fun n : ℕ =>
      cHi ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 * Real.exp (-cLo * ((n + 1 : ℕ) : ℝ) ^ 2) +
      cHi * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 1 * Real.exp (-cLo * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    ((summable_poly_exp_neg_sq hcLo 2).mul_left (cHi ^ 2)).add ((summable_poly_exp_neg_sq hcLo 1).mul_left cHi) |>.congr (fun n => by ring)
  have hf1_sum0 : Summable fun n : ℕ => f1 n 0 := by
    have hs := (summable_poly_exp_neg_sq (mul_pos Real.pi_pos (Real.exp_pos 0)) 1).mul_left (Real.pi * Real.exp (-0))
    exact hs.congr (fun n => by unfold f1 tFn; simp [pow_one, mul_assoc])
  refine hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => hasDerivAt_f1 n y) (fun n y hy => ?_) h0mem hf1_sum0 hmem
  have ht_lo : cLo ≤ tFn y := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.2])) Real.pi_pos.le
  have ht_hi : tFn y ≤ cHi := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hy.1])) Real.pi_pos.le
  have ht_pos : 0 ≤ tFn y := (mul_pos Real.pi_pos (Real.exp_pos _)).le
  unfold f2
  set m2 : ℝ := ((n + 1 : ℕ) : ℝ) ^ 2
  have hm2 : 0 ≤ m2 := sq_nonneg _
  have hexp : Real.exp (-tFn y * m2) ≤ Real.exp (-cLo * m2) :=
    Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have habs : |tFn y ^ 2 * m2 ^ 2 - tFn y * m2| ≤ cHi ^ 2 * m2 ^ 2 + cHi * m2 := by
    have h1 := abs_sub (tFn y ^ 2 * m2 ^ 2) (tFn y * m2)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg (tFn y)) (sq_nonneg m2)), abs_of_nonneg (mul_nonneg ht_pos hm2)] at h1
    have h2 : tFn y ^ 2 ≤ cHi ^ 2 := by nlinarith
    nlinarith
  have hmul := mul_le_mul habs hexp (Real.exp_pos _).le (by positivity)
  simpa [pow_one, add_mul, mul_assoc] using hmul

private noncomputable def gThetaD1 (x : ℝ) : ℝ :=
  (2 * ∑' n : ℕ, f1 n x) / theta3 (tFn x)

private noncomputable def gThetaD2 (x : ℝ) : ℝ :=
  ((2 * ∑' n : ℕ, f2 n x) * theta3 (tFn x) - (2 * ∑' n : ℕ, f1 n x) ^ 2) / theta3 (tFn x) ^ 2

private theorem theta3_tFn_eq (x : ℝ) : theta3 (tFn x) = 1 + 2 * ∑' n : ℕ, f0 n x := by
  unfold f0 tFn
  exact theta3_eq_one_add_two_pos (mul_pos Real.pi_pos (Real.exp_pos (-x)))

private theorem hasDerivAt_theta3_tFn {x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y => theta3 (tFn y)) (2 * ∑' n : ℕ, f1 n x) x := by
  have hfun : (fun y => theta3 (tFn y)) = fun y => 1 + 2 * ∑' n : ℕ, f0 n y := funext theta3_tFn_eq
  rw [hfun]
  exact ((tsum_f0_hasDerivAt hx).const_mul 2).const_add 1

private theorem hasDerivAt_gTheta {x : ℝ} (hx : x < 1) :
    HasDerivAt gTheta (gThetaD1 x) x := by
  unfold gTheta gThetaD1 tFn
  have hpos : theta3 (Real.pi * Real.exp (-x)) ≠ 0 := (MathBase.theta3_pos (mul_pos Real.pi_pos (Real.exp_pos _))).ne'
  exact (hasDerivAt_theta3_tFn hx).log hpos

private theorem hasDerivAt_gThetaD1 {x : ℝ} (hx : x < 1) :
    HasDerivAt gThetaD1 (gThetaD2 x) x := by
  unfold gThetaD1 gThetaD2
  have hpos : theta3 (tFn x) ≠ 0 := (MathBase.theta3_pos (mul_pos Real.pi_pos (Real.exp_pos _))).ne'
  have hnum : HasDerivAt (fun y => 2 * ∑' n : ℕ, f1 n y) (2 * ∑' n : ℕ, f2 n x) x :=
    (tsum_f1_hasDerivAt hx).const_mul 2
  have hden := hasDerivAt_theta3_tFn hx
  convert hnum.div hden hpos using 1; ring

private theorem gThetaD2_nonneg {x : ℝ} (hx : x ≤ 0) : 0 ≤ gThetaD2 x := by
  unfold gThetaD2
  apply div_nonneg _ (sq_nonneg _)
  set t := tFn x
  have ht_ge_pi : Real.pi ≤ t := by
    unfold t tFn
    have h1 : 1 ≤ Real.exp (-x) := Real.one_le_exp (by linarith)
    nlinarith [Real.pi_pos]
  have ht_ge3 : (3 : ℝ) ≤ t := le_trans (by linarith [Real.pi_gt_three]) ht_ge_pi
  have ht_pos : 0 < t := by linarith
  have hf1_sum : Summable fun n : ℕ => f1 n x := by
    have hs := (summable_poly_exp_neg_sq ht_pos 1).mul_left t
    exact hs.congr (fun n => by unfold f1; simp [t, pow_one, mul_assoc])
  have hf2_sum : Summable fun n : ℕ => f2 n x := by
    have hs := ((summable_poly_exp_neg_sq ht_pos 2).mul_left (t ^ 2)).sub ((summable_poly_exp_neg_sq ht_pos 1).mul_left t)
    exact hs.congr (fun n => by unfold f2; simp [t, pow_one]; ring)
  have hS1_nonneg : 0 ≤ 2 * ∑' n : ℕ, f1 n x := by
    refine mul_nonneg (by norm_num) (tsum_nonneg fun n => ?_)
    unfold f1; exact mul_nonneg (mul_nonneg ht_pos.le (sq_nonneg _)) (Real.exp_pos _).le
  have hS2_ge : (t - 1) * (2 * ∑' n : ℕ, f1 n x) ≤ 2 * ∑' n : ℕ, f2 n x := by
    rw [show (t - 1) * (2 * ∑' n : ℕ, f1 n x) = 2 * ∑' n : ℕ, (t - 1) * f1 n x by rw [tsum_mul_left]; ring]
    refine mul_le_mul_of_nonneg_left (hf1_sum.mul_left (t - 1) |>.tsum_le_tsum (fun n => ?_) hf2_sum) (by norm_num)
    unfold f1 f2
    have hm1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith
    have hsq : ((n + 1 : ℕ) : ℝ) ^ 2 ≤ (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 := by nlinarith
    have hcoef : (t - 1) * (t * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ t ^ 2 * (((n + 1 : ℕ) : ℝ) ^ 2) ^ 2 - t * ((n + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith
    have := mul_le_mul_of_nonneg_right hcoef (Real.exp_pos (-t * ((n + 1 : ℕ) : ℝ) ^ 2)).le
    simpa [t, mul_assoc] using this
  have hS1_le2 : 2 * ∑' n : ℕ, f1 n x ≤ 2 := by
    set r : ℝ := Real.exp (-(3 / 2 : ℝ))
    have hr0 : 0 < r := Real.exp_pos _
    have hr_le : r ≤ 8 / 29 := by
      have hexp : (29 : ℝ) / 8 ≤ Real.exp (3 / 2 : ℝ) := by
        have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 2 by norm_num) 3
        simp [Finset.sum_range_succ, Nat.factorial] at h
        linarith
      rw [show r = (Real.exp (3 / 2 : ℝ))⁻¹ by simp [r, Real.exp_neg]]
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    have hr1 : r < 1 := by linarith
    have hgeom : Summable fun n : ℕ => 2 * (r * r ^ n) :=
      ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_left 2
    have hle_sum : ∑' n : ℕ, f1 n x ≤ ∑' n : ℕ, 2 * (r * r ^ n) := by
      refine hf1_sum.tsum_le_tsum (fun n => ?_) hgeom
      unfold f1
      have h1 := term_mul_exp_le (t * ((n + 1 : ℕ) : ℝ) ^ 2)
      have h2 : Real.exp (-(t * ((n + 1 : ℕ) : ℝ) ^ 2 / 2)) ≤ r * r ^ n := by
        rw [show r * r ^ n = r ^ (n + 1) by ring, show r ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-(3 / 2 : ℝ))) by
          simp [r, ← Real.exp_nat_mul]]
        apply Real.exp_le_exp.mpr
        have hge : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
          have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
          nlinarith
        nlinarith
      simpa [t, neg_mul] using h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    have hsum_val : ∑' n : ℕ, 2 * (r * r ^ n) = 2 * r / (1 - r) := by
      rw [tsum_mul_left, tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]; ring
    have hfrac : 2 * (2 * r / (1 - r)) ≤ 2 := by
      have h1mr : 0 < 1 - r := by linarith
      rw [mul_div_assoc', div_le_iff₀ h1mr]; linarith
    linarith [mul_le_mul_of_nonneg_left (hle_sum.trans_eq hsum_val) (show (0 : ℝ) ≤ 2 by norm_num)]
  have hth_ge1 : (1 : ℝ) ≤ theta3 t := MathBase.theta3_ge_one ht_pos
  have hS2_nonneg : 0 ≤ 2 * ∑' n : ℕ, f2 n x := le_trans (mul_nonneg (by linarith) hS1_nonneg) hS2_ge
  have hmul_th : 2 * ∑' n : ℕ, f2 n x ≤ (2 * ∑' n : ℕ, f2 n x) * theta3 t := by nlinarith
  nlinarith

private theorem log_theta3_exp_convex : ConvexOn ℝ Set.univ gTheta := by
  have hmono_neg : MonotoneOn gThetaD1 (Set.Iic 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
    · exact fun x hx => (hasDerivAt_gThetaD1 (lt_of_le_of_lt hx zero_lt_one)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      exact (hasDerivAt_gThetaD1 (lt_trans hx zero_lt_one)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Iic] at hx
      rw [(hasDerivAt_gThetaD1 (lt_trans hx zero_lt_one)).deriv]
      exact gThetaD2_nonneg hx.le
  have hg0 : gThetaD1 0 = 1 / 2 - gThetaD1 0 := by
    have h1 := hasDerivAt_gTheta (show (0 : ℝ) < 1 by norm_num)
    have h2 : HasDerivAt (fun y => y / 2 + gTheta (-y)) (1 / 2 - gThetaD1 0) 0 := by
      have ha : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
      have hb : HasDerivAt (fun y : ℝ => gTheta (-y)) (gThetaD1 (-0) * (-1)) 0 :=
        (hasDerivAt_gTheta (by norm_num)).comp 0 (hasDerivAt_neg 0)
      have hadd := ha.add hb
      convert hadd using 1
      simp [sub_eq_add_neg]
    have heq : gTheta = fun y => y / 2 + gTheta (-y) := funext gTheta_sym
    rw [heq] at h1
    exact h1.unique h2
  let G' : ℝ → ℝ := fun x => if x ≤ 0 then gThetaD1 x else 1 / 2 - gThetaD1 (-x)
  have hG'_deriv : ∀ x : ℝ, HasDerivAt gTheta (G' x) x := by
    intro x
    by_cases hx : x ≤ 0
    · simp only [G', hx, ↓reduceIte]
      exact hasDerivAt_gTheta (lt_of_le_of_lt hx zero_lt_one)
    · simp only [G', hx, ↓reduceIte]
      have hneg : -x < 1 := by linarith
      have ha : HasDerivAt (fun y : ℝ => y / 2) (1 / 2) x := by simpa using (hasDerivAt_id x).div_const 2
      have hb : HasDerivAt (fun y : ℝ => gTheta (-y)) (gThetaD1 (-x) * (-1)) x :=
        (hasDerivAt_gTheta hneg).comp x (hasDerivAt_neg x)
      have hcomb : HasDerivAt (fun y => y / 2 + gTheta (-y)) (1 / 2 - gThetaD1 (-x)) x := by
        have hadd := ha.add hb
        convert hadd using 1
        ring
      rwa [show (fun y => y / 2 + gTheta (-y)) = gTheta from (funext gTheta_sym).symm] at hcomb
  have hG'_mono : Monotone G' := by
    intro x y hxy
    by_cases hx : x ≤ 0 <;> by_cases hy : y ≤ 0
    · simp only [G', hx, hy, ↓reduceIte]; exact hmono_neg hx hy hxy
    · simp only [G', hx, hy, ↓reduceIte]
      have h1 : gThetaD1 x ≤ gThetaD1 0 := hmono_neg hx (Set.mem_Iic.mpr (le_refl 0)) hx
      have hny : -y ≤ 0 := by linarith
      have h2 : gThetaD1 (-y) ≤ gThetaD1 0 := hmono_neg hny (Set.mem_Iic.mpr (le_refl 0)) hny
      linarith
    · exfalso; linarith
    · simp only [G', hx, hy, ↓reduceIte]
      have hny : -y ≤ 0 := by linarith
      have hnx : -x ≤ 0 := by linarith
      have h1 : gThetaD1 (-y) ≤ gThetaD1 (-x) := hmono_neg hny hnx (by linarith)
      linarith
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  by_cases hab : a = b
  · subst hab; rw [show s • a + t • a = a by rw [← add_smul, hst, one_smul], ← add_smul, hst, one_smul]
  have hsym : ∀ x y p q : ℝ, x < y → 0 ≤ p → 0 ≤ q → p + q = 1 →
      gTheta (p * x + q * y) ≤ p * gTheta x + q * gTheta y := by
    intro x y p q hxy hp hq hpq
    by_cases hp0 : p = 0
    · subst hp0; have hq1 : q = 1 := by linarith
      subst hq1; simp
    by_cases hq0 : q = 0
    · subst hq0; have hp1 : p = 1 := by linarith
      subst hp1; simp
    have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
    have hq_pos : 0 < q := lt_of_le_of_ne hq (Ne.symm hq0)
    set u := p * x + q * y
    have hux : u - x = q * (y - x) := by dsimp only [u]; rw [show p = 1 - q by linarith]; ring
    have hyu : y - u = p * (y - x) := by dsimp only [u]; rw [show q = 1 - p by linarith]; ring
    have hxu : x < u := by linarith [mul_pos hq_pos (sub_pos.mpr hxy)]
    have huy : u < y := by linarith [mul_pos hp_pos (sub_pos.mpr hxy)]
    have hcont : Continuous gTheta := Differentiable.continuous (fun z => (hG'_deriv z).differentiableAt)
    obtain ⟨c1, hc1, hslope1⟩ := exists_hasDerivAt_eq_slope gTheta G' hxu
      hcont.continuousOn (fun z _ => hG'_deriv z)
    obtain ⟨c2, hc2, hslope2⟩ := exists_hasDerivAt_eq_slope gTheta G' huy
      hcont.continuousOn (fun z _ => hG'_deriv z)
    have hG12 : G' c1 ≤ G' c2 := hG'_mono (le_of_lt (lt_trans hc1.2 hc2.1))
    rw [hslope1, hslope2] at hG12
    have hcross : (gTheta u - gTheta x) * (y - u) ≤ (gTheta y - gTheta u) * (u - x) := by
      have h1 := (div_le_div_iff₀ (sub_pos.mpr hxu) (sub_pos.mpr huy)).mp hG12
      linarith
    rw [hux, hyu] at hcross
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have hmul : (gTheta u - (p * gTheta x + q * gTheta y)) * (y - x) ≤ 0 := by
      have : (gTheta u - gTheta x) * (p * (y - x)) - (gTheta y - gTheta u) * (q * (y - x)) =
          (gTheta u - (p * gTheta x + q * gTheta y)) * (y - x) := by
        rw [show p = 1 - q by linarith]; ring
      linarith
    nlinarith
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · simpa [smul_eq_mul] using hsym a b s t hlt hs ht hst
  · have := hsym b a t s hgt ht hs (by linarith)
    simpa [smul_eq_mul, add_comm] using this



private theorem gTheta_mono_neg {x y : ℝ} (hxy : x ≤ y) :
    Real.log (theta3 (Real.pi * Real.exp y)) ≤ Real.log (theta3 (Real.pi * Real.exp x)) := by
  have hpos : 0 < theta3 (Real.pi * Real.exp y) := MathBase.theta3_pos (mul_pos Real.pi_pos (Real.exp_pos y))
  exact Real.log_le_log hpos (MathElem.theta3_antitone (mul_pos Real.pi_pos (Real.exp_pos x))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxy) Real.pi_pos.le))

private theorem ble_false_lt {x y : Nat} (hf : Nat.ble x y = false) : y < x := by
  by_contra h; exact absurd (Nat.ble_eq_true_of_le (Nat.le_of_not_lt h)) (by rw [hf]; decide)

/-- O(1) fast-path 20-segment envelope lookup (`u ≤ -2` in 1 `Nat.ble`, `u ≥ 2` in 2 `Nat.ble`s!). -/
private def envParams (uN : Nat) : Bool × Nat :=
  match Nat.ble uN SEG_M2 with
  | true => (false, C3_D24)
  | false =>
    match Nat.ble SEG_P2 uN with
    | true => (true, C3_D24)
    | false =>
      match Nat.ble uN SEG_0 with
      | true =>
        match Nat.ble uN SEG_M12 with
        | true =>
          match Nat.ble uN SEG_M1 with
          | true => match Nat.ble uN SEG_M32 with | true => (false, C32_D24) | false => (false, C2_D24)
          | false => match Nat.ble uN SEG_M34 with | true => (false, C1q_D24) | false => (false, C1_D24)
        | false =>
          match Nat.ble uN SEG_M14 with
          | true => match Nat.ble uN SEG_M38 with | true => (false, C38_D24) | false => (false, C0q_D24)
          | false =>
            match Nat.ble uN SEG_M18 with
            | true => (false, C8_D24)
            | false => match Nat.ble uN SEG_M116 with | true => (false, C16_D24) | false => (false, C0_D24)
      | false =>
        match Nat.ble uN SEG_P12 with
        | true =>
          match Nat.ble uN SEG_P14 with
          | true => match Nat.ble uN SEG_P18 with
            | true => match Nat.ble uN SEG_P116 with | true => (true, C0_D24) | false => (true, C16_D24)
            | false => (true, C8_D24)
          | false => match Nat.ble uN SEG_P38 with | true => (true, C0q_D24) | false => (true, C38_D24)
        | false =>
          match Nat.ble uN SEG_P1 with
          | true => match Nat.ble uN SEG_P34 with | true => (true, C1_D24) | false => (true, C1q_D24)
          | false => match Nat.ble uN SEG_P32 with | true => (true, C2_D24) | false => (true, C32_D24)

private theorem cD24_div (cD24 : Nat) (cQ24 : Int) (hc : (cD24 : Int) = cQ24 * (D24 : Int)) :
    (cQ24 : ℝ) / (D24 : ℝ) = (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by
  have hd : (D24 : ℝ) ≠ 0 := by unfold D24; norm_num
  have hcr : (cD24 : ℝ) = (cQ24 : ℝ) * (D24 : ℝ) := by exact_mod_cast hc
  rw [hcr]; field_simp [hd]

private theorem envParams_sound (uN : Nat) :
    let p := envParams uN
    let u : ℝ := ((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)
    gTheta u ≤ (if p.1 then (1 : ℝ) / 2 else 0) * u + (p.2 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by
  have hd : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hneg : ∀ (bound : Nat) (t : ℝ) (cD24 : Nat) (cQ24 : Int),
      uN ≤ bound →
      ((bound : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ) = -t →
      (cD24 : Int) = cQ24 * (D24 : Int) →
      Real.log (theta3 (Real.pi * Real.exp t)) ≤ (cQ24 : ℝ) / (D24 : ℝ) →
      gTheta (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) ≤
        0 * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by
    intro bound t cD24 cQ24 hle heq hc hth
    have hu : ((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ) ≤ -t := by
      rw [← heq]
      apply div_le_div_of_nonneg_right _ hd.le
      have : (uN : ℝ) ≤ (bound : ℝ) := Nat.cast_le.mpr hle
      push_cast; linarith
    have h1 := (gTheta_mono_neg (show t ≤ -(((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) by linarith)).trans hth
    rw [cD24_div cD24 cQ24 hc] at h1
    simpa [gTheta] using h1
  have hpos : ∀ (bound : Nat) (t : ℝ) (cD24 : Nat) (cQ24 : Int),
      bound ≤ uN →
      ((bound : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ) = t →
      (cD24 : Int) = cQ24 * (D24 : Int) →
      Real.log (theta3 (Real.pi * Real.exp t)) ≤ (cQ24 : ℝ) / (D24 : ℝ) →
      gTheta (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) ≤
        ((1 : ℝ) / 2) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by
    intro bound t cD24 cQ24 hge heq hc hth
    have hu : t ≤ ((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ) := by
      rw [← heq]
      apply div_le_div_of_nonneg_right _ hd.le
      have : (bound : ℝ) ≤ (uN : ℝ) := Nat.cast_le.mpr hge
      push_cast; linarith
    have h1 := (gTheta_mono_neg hu).trans hth
    rw [cD24_div cD24 cQ24 hc] at h1
    have hsym := log_theta3_pi_exp_neg (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ))
    unfold gTheta; rw [hsym]; linarith
  unfold envParams
  cases h1 : Nat.ble uN SEG_M2 with
  | true =>
    dsimp only
    exact hneg SEG_M2 2 C3_D24 C3_Q24 (Nat.le_of_ble_eq_true h1) (by unfold SEG_M2 BIG_U D24; norm_num) (by unfold C3_D24 C3_Q24 D24; norm_num) log_theta3_pi_exp_two_le
  | false =>
  cases h2 : Nat.ble SEG_P2 uN with
  | true =>
    dsimp only
    exact hpos SEG_P2 2 C3_D24 C3_Q24 (Nat.le_of_ble_eq_true h2) (by unfold SEG_P2 BIG_U D24; norm_num) (by unfold C3_D24 C3_Q24 D24; norm_num) log_theta3_pi_exp_two_le
  | false =>
  cases h3 : Nat.ble uN SEG_0 with
  | true =>
    cases h4 : Nat.ble uN SEG_M12 with
    | true =>
      cases h5 : Nat.ble uN SEG_M1 with
      | true =>
        cases h6 : Nat.ble uN SEG_M32 with
        | true => dsimp only; exact hneg SEG_M32 (3/2) C32_D24 C32_Q24 (Nat.le_of_ble_eq_true h6) (by unfold SEG_M32 BIG_U D24; norm_num) (by unfold C32_D24 C32_Q24 D24; norm_num) log_theta3_pi_exp_3half_le
        | false => dsimp only; exact hneg SEG_M1 1 C2_D24 C2_Q24 (Nat.le_of_ble_eq_true h5) (by unfold SEG_M1 BIG_U D24; norm_num) (by unfold C2_D24 C2_Q24 D24; norm_num) log_theta3_pi_exp_one_le
      | false =>
        cases h6 : Nat.ble uN SEG_M34 with
        | true => dsimp only; exact hneg SEG_M34 (3/4) C1q_D24 C1q_Q24 (Nat.le_of_ble_eq_true h6) (by unfold SEG_M34 BIG_U D24; norm_num) (by unfold C1q_D24 C1q_Q24 D24; norm_num) log_theta3_pi_exp_3qtr_le
        | false => dsimp only; exact hneg SEG_M12 (1/2) C1_D24 C1_Q24 (Nat.le_of_ble_eq_true h4) (by unfold SEG_M12 BIG_U D24; norm_num) (by unfold C1_D24 C1_Q24 D24; norm_num) log_theta3_pi_exp_half_le
    | false =>
      cases h5 : Nat.ble uN SEG_M14 with
      | true =>
        cases h6 : Nat.ble uN SEG_M38 with
        | true => dsimp only; exact hneg SEG_M38 (3/8) C38_D24 C38_Q24 (Nat.le_of_ble_eq_true h6) (by unfold SEG_M38 BIG_U D24; norm_num) (by unfold C38_D24 C38_Q24 D24; norm_num) log_theta3_pi_exp_38th_le
        | false => dsimp only; exact hneg SEG_M14 (1/4) C0q_D24 C0q_Q24 (Nat.le_of_ble_eq_true h5) (by unfold SEG_M14 BIG_U D24; norm_num) (by unfold C0q_D24 C0q_Q24 D24; norm_num) log_theta3_pi_exp_qtr_le
      | false =>
        cases h6 : Nat.ble uN SEG_M18 with
        | true => dsimp only; exact hneg SEG_M18 (1/8) C8_D24 C8_Q24 (Nat.le_of_ble_eq_true h6) (by unfold SEG_M18 BIG_U D24; norm_num) (by unfold C8_D24 C8_Q24 D24; norm_num) log_theta3_pi_exp_8th_le
        | false =>
          cases h7 : Nat.ble uN SEG_M116 with
          | true => dsimp only; exact hneg SEG_M116 (1/16) C16_D24 C16_Q24 (Nat.le_of_ble_eq_true h7) (by unfold SEG_M116 BIG_U D24; norm_num) (by unfold C16_D24 C16_Q24 D24; norm_num) log_theta3_pi_exp_16th_le
          | false => dsimp only; exact hneg SEG_0 0 C0_D24 C0_Q24 (Nat.le_of_ble_eq_true h3) (by unfold SEG_0 BIG_U D24; norm_num) (by unfold C0_D24 C0_Q24 D24; norm_num) (by simpa using log_theta3_pi_le)
  | false =>
    have hgt0 : SEG_0 < uN := ble_false_lt h3
    cases h4 : Nat.ble uN SEG_P12 with
    | true =>
      cases h5 : Nat.ble uN SEG_P14 with
      | true =>
        cases h6 : Nat.ble uN SEG_P18 with
        | true =>
          cases h7 : Nat.ble uN SEG_P116 with
          | true => dsimp only; exact hpos SEG_0 0 C0_D24 C0_Q24 (by omega) (by unfold SEG_0 BIG_U D24; norm_num) (by unfold C0_D24 C0_Q24 D24; norm_num) (by simpa using log_theta3_pi_le)
          | false => dsimp only; exact hpos SEG_P116 (1/16) C16_D24 C16_Q24 (Nat.le_of_lt (ble_false_lt h7)) (by unfold SEG_P116 BIG_U D24; norm_num) (by unfold C16_D24 C16_Q24 D24; norm_num) log_theta3_pi_exp_16th_le
        | false => dsimp only; exact hpos SEG_P18 (1/8) C8_D24 C8_Q24 (Nat.le_of_lt (ble_false_lt h6)) (by unfold SEG_P18 BIG_U D24; norm_num) (by unfold C8_D24 C8_Q24 D24; norm_num) log_theta3_pi_exp_8th_le
      | false =>
        cases h6 : Nat.ble uN SEG_P38 with
        | true => dsimp only; exact hpos SEG_P14 (1/4) C0q_D24 C0q_Q24 (Nat.le_of_lt (ble_false_lt h5)) (by unfold SEG_P14 BIG_U D24; norm_num) (by unfold C0q_D24 C0q_Q24 D24; norm_num) log_theta3_pi_exp_qtr_le
        | false => dsimp only; exact hpos SEG_P38 (3/8) C38_D24 C38_Q24 (Nat.le_of_lt (ble_false_lt h6)) (by unfold SEG_P38 BIG_U D24; norm_num) (by unfold C38_D24 C38_Q24 D24; norm_num) log_theta3_pi_exp_38th_le
    | false =>
      cases h5 : Nat.ble uN SEG_P1 with
      | true =>
        cases h6 : Nat.ble uN SEG_P34 with
        | true => dsimp only; exact hpos SEG_P12 (1/2) C1_D24 C1_Q24 (Nat.le_of_lt (ble_false_lt h4)) (by unfold SEG_P12 BIG_U D24; norm_num) (by unfold C1_D24 C1_Q24 D24; norm_num) log_theta3_pi_exp_half_le
        | false => dsimp only; exact hpos SEG_P34 (3/4) C1q_D24 C1q_Q24 (Nat.le_of_lt (ble_false_lt h6)) (by unfold SEG_P34 BIG_U D24; norm_num) (by unfold C1q_D24 C1q_Q24 D24; norm_num) log_theta3_pi_exp_3qtr_le
      | false =>
        cases h6 : Nat.ble uN SEG_P32 with
        | true => dsimp only; exact hpos SEG_P1 1 C2_D24 C2_Q24 (Nat.le_of_lt (ble_false_lt h5)) (by unfold SEG_P1 BIG_U D24; norm_num) (by unfold C2_D24 C2_Q24 D24; norm_num) log_theta3_pi_exp_one_le
        | false => dsimp only; exact hpos SEG_P32 (3/2) C32_D24 C32_Q24 (Nat.le_of_lt (ble_false_lt h6)) (by unfold SEG_P32 BIG_U D24; norm_num) (by unfold C32_D24 C32_Q24 D24; norm_num) log_theta3_pi_exp_3half_le

@[inline] private def checkPtPos0 (mPos lhsBase rhsBase cD24 uN : Nat) : Bool :=
  Nat.ble (Nat.add lhsBase cD24) (Nat.add rhsBase (Nat.mul mPos uN))

@[inline] private def checkPtPos1 (mPos lhsBase rhsBase cD24 uN : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add lhsBase cD24) (Nat.mul HALF_D24 uN))
          (Nat.add (Nat.add rhsBase HALF_D24_BIG_U) (Nat.mul mPos uN))

@[inline] private def checkPtNeg0 (mNeg lhsBase rhsBase cD24 uN : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add lhsBase cD24) (Nat.mul mNeg uN)) rhsBase

@[inline] private def checkPtNeg1 (mNeg lhsBase rhsBase cD24 uN : Nat) : Bool :=
  Nat.ble (Nat.add (Nat.add lhsBase cD24) (Nat.mul (Nat.add HALF_D24 mNeg) uN))
          (Nat.add rhsBase HALF_D24_BIG_U)

private def checkPtEnvPos (mPos lhsBase rhsBase uN : Nat) : Bool :=
  match envParams uN with
  | (false, cD24) => checkPtPos0 mPos lhsBase rhsBase cD24 uN
  | (true,  cD24) => checkPtPos1 mPos lhsBase rhsBase cD24 uN

private def checkPtEnvNeg (mNeg lhsBase rhsBase uN : Nat) : Bool :=
  match envParams uN with
  | (false, cD24) => checkPtNeg0 mNeg lhsBase rhsBase cD24 uN
  | (true,  cD24) => checkPtNeg1 mNeg lhsBase rhsBase cD24 uN

private def checkLineAboveZeroPos (aN bN mPos qCur : Nat) : Bool :=
  let lhsBase := Nat.add BIAS32_D24 (Nat.mul BIG_U mPos)
  let rhsBase := Nat.mul D24 qCur
  match Nat.ble lhsBase (Nat.add rhsBase (Nat.mul mPos aN)) with
  | false => false
  | true => Nat.ble lhsBase (Nat.add rhsBase (Nat.mul mPos bN))

private def checkLineAboveZeroNeg (aN bN mNeg qCur : Nat) : Bool :=
  let rhsBase := Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)
  match Nat.ble (Nat.add BIAS32_D24 (Nat.mul mNeg aN)) rhsBase with
  | false => false
  | true => Nat.ble (Nat.add BIAS32_D24 (Nat.mul mNeg bN)) rhsBase

private def checkLineAboveConvPos (aN bN mPos qCur : Nat) : Bool :=
  let lhsBase := Nat.add (Nat.mul mPos BIG_U) BIAS32_D24
  let rhsBase := Nat.mul qCur D24
  match checkPtEnvPos mPos lhsBase rhsBase aN with
  | false => false
  | true => checkPtEnvPos mPos lhsBase rhsBase bN

private def checkLineAboveConvNeg (aN bN mNeg qCur : Nat) : Bool :=
  let lhsBase := BIAS32_D24
  let rhsBase := Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)
  match checkPtEnvNeg mNeg lhsBase rhsBase aN with
  | false => false
  | true => checkPtEnvNeg mNeg lhsBase rhsBase bN

private theorem checkPtPos_real {mPos qCur cD24 uN : Nat} {isS1 : Bool} {mQ24 qQ24 : Int}
    (hm : (mPos : Int) = mQ24) (hq : (qCur : Int) - (BIAS32 : Int) = qQ24)
    (hchk : (match isS1 with
      | false => checkPtPos0 mPos (Nat.add (Nat.mul mPos BIG_U) BIAS32_D24) (Nat.mul qCur D24) cD24 uN
      | true  => checkPtPos1 mPos (Nat.add (Nat.mul mPos BIG_U) BIAS32_D24) (Nat.mul qCur D24) cD24 uN) = true) :
    let u : ℝ := ((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)
    (if isS1 then (1 : ℝ) / 2 else 0) * u + (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) ≤
      ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  have hd : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hd2 : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) := mul_pos hd hd
  have hbd : (BIAS32_D24 : ℝ) = (BIAS32 : ℝ) * (D24 : ℝ) := by unfold BIAS32_D24 BIAS32 D24; norm_num
  have hhm : (HALF_D24 : ℝ) = ((1 : ℝ) / 2) * (D24 : ℝ) := by unfold HALF_D24 D24; norm_num
  have hhb : (HALF_D24_BIG_U : ℝ) = ((1 : ℝ) / 2) * (D24 : ℝ) * (BIG_U : ℝ) := by unfold HALF_D24_BIG_U D24 BIG_U; norm_num
  have hmr : (mPos : ℝ) = (mQ24 : ℝ) := by exact_mod_cast hm
  have hqr : (qCur : ℝ) - (BIAS32 : ℝ) = (qQ24 : ℝ) := by exact_mod_cast hq
  cases isS1 with
  | false =>
    unfold checkPtPos0 at hchk
    have hle : ((mPos * BIG_U + BIAS32_D24 + cD24 : Nat) : ℝ) ≤ ((qCur * D24 + mPos * uN : Nat) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hchk)
    push_cast at hle; rw [hbd] at hle
    have h1 : (cD24 : ℝ) ≤ (mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ) := by
      rw [← hmr, ← hqr]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hd2.le
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    calc (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ))
        ≤ ((mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := hdiv
      _ = ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
          push_cast; field_simp [hd.ne']
  | true =>
    unfold checkPtPos1 at hchk
    have hle : ((mPos * BIG_U + BIAS32_D24 + cD24 + HALF_D24 * uN : Nat) : ℝ) ≤
        ((qCur * D24 + HALF_D24_BIG_U + mPos * uN : Nat) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hchk)
    push_cast at hle; rw [hbd, hhm, hhb] at hle
    have h1 : ((1 : ℝ) / 2) * (D24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (cD24 : ℝ) ≤
        (mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ) := by
      rw [← hmr, ← hqr]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hd2.le
    simp only [↓reduceIte]
    calc ((1 : ℝ) / 2) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ))
        = (((1 : ℝ) / 2) * (D24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (cD24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := by
          push_cast; field_simp [hd.ne']
      _ ≤ ((mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := hdiv
      _ = ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
          push_cast; field_simp [hd.ne']

private theorem checkPtNeg_real {mNeg qCur cD24 uN : Nat} {isS1 : Bool} {mQ24 qQ24 : Int}
    (hm : -(mNeg : Int) = mQ24) (hq : (qCur : Int) - (BIAS32 : Int) = qQ24)
    (hchk : (match isS1 with
      | false => checkPtNeg0 mNeg BIAS32_D24 (Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)) cD24 uN
      | true  => checkPtNeg1 mNeg BIAS32_D24 (Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)) cD24 uN) = true) :
    let u : ℝ := ((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)
    (if isS1 then (1 : ℝ) / 2 else 0) * u + (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) ≤
      ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  have hd : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hd2 : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) := mul_pos hd hd
  have hbd : (BIAS32_D24 : ℝ) = (BIAS32 : ℝ) * (D24 : ℝ) := by unfold BIAS32_D24 BIAS32 D24; norm_num
  have hhm : (HALF_D24 : ℝ) = ((1 : ℝ) / 2) * (D24 : ℝ) := by unfold HALF_D24 D24; norm_num
  have hhb : (HALF_D24_BIG_U : ℝ) = ((1 : ℝ) / 2) * (D24 : ℝ) * (BIG_U : ℝ) := by unfold HALF_D24_BIG_U D24 BIG_U; norm_num
  have hmr : -(mNeg : ℝ) = (mQ24 : ℝ) := by exact_mod_cast hm
  have hqr : (qCur : ℝ) - (BIAS32 : ℝ) = (qQ24 : ℝ) := by exact_mod_cast hq
  cases isS1 with
  | false =>
    unfold checkPtNeg0 at hchk
    have hle : ((BIAS32_D24 + cD24 + mNeg * uN : Nat) : ℝ) ≤ ((mNeg * BIG_U + qCur * D24 : Nat) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hchk)
    push_cast at hle; rw [hbd] at hle
    have h1 : (cD24 : ℝ) ≤ (mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ) := by
      rw [← hmr, ← hqr]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hd2.le
    simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, zero_add]
    calc (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ))
        ≤ ((mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := hdiv
      _ = ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
          push_cast; field_simp [hd.ne']
  | true =>
    unfold checkPtNeg1 at hchk
    have hle : ((BIAS32_D24 + cD24 + (HALF_D24 + mNeg) * uN : Nat) : ℝ) ≤
        ((mNeg * BIG_U + qCur * D24 + HALF_D24_BIG_U : Nat) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hchk)
    push_cast at hle; rw [hbd, hhm, hhb] at hle
    have h1 : ((1 : ℝ) / 2) * (D24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (cD24 : ℝ) ≤
        (mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ) := by
      rw [← hmr, ← hqr]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hd2.le
    simp only [↓reduceIte]
    calc ((1 : ℝ) / 2) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (cD24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ))
        = (((1 : ℝ) / 2) * (D24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (cD24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := by
          push_cast; field_simp [hd.ne']
      _ ≤ ((mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := hdiv
      _ = ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
          push_cast; field_simp [hd.ne']

private theorem convex_line_of_endpoints {a b m q u : ℝ}
    (ha : a ≤ u) (hb : u ≤ b)
    (hLa : gTheta a ≤ m * a + q) (hLb : gTheta b ≤ m * b + q) :
    gTheta u ≤ m * u + q := by
  by_cases hab : a = b
  · subst hab; have : u = a := le_antisymm hb ha; subst this; exact hLa
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans ha hb) hab)
    set t := (u - a) / (b - a)
    set s := (b - u) / (b - a)
    have hs : 0 ≤ s := div_nonneg (sub_nonneg.mpr hb) hpos.le
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr ha) hpos.le
    have hst : s + t = 1 := by dsimp only [s, t]; field_simp [hpos.ne']; ring
    have hu_eq : s * a + t * b = u := by dsimp only [s, t]; field_simp [hpos.ne']; ring
    have hconv := log_theta3_exp_convex.2 (Set.mem_univ a) (Set.mem_univ b) hs ht hst
    simp only [smul_eq_mul] at hconv
    rw [hu_eq] at hconv
    have hlin : s * (m * a + q) + t * (m * b + q) = m * u + q := by
      dsimp only [s, t]; field_simp [hpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hLa hs, mul_le_mul_of_nonneg_left hLb ht]

private theorem affine_nonneg_of_endpoints {a b m q u : ℝ}
    (ha : a ≤ u) (hb : u ≤ b) (hLa : 0 ≤ m * a + q) (hLb : 0 ≤ m * b + q) :
    0 ≤ m * u + q := by
  by_cases hab : a = b
  · subst hab; have : u = a := le_antisymm hb ha; subst this; exact hLa
  · have hpos : 0 < b - a := sub_pos.mpr (lt_of_le_of_ne (le_trans ha hb) hab)
    have hs : 0 ≤ (b - u) / (b - a) := div_nonneg (sub_nonneg.mpr hb) hpos.le
    have ht : 0 ≤ (u - a) / (b - a) := div_nonneg (sub_nonneg.mpr ha) hpos.le
    have hlin : (b - u) / (b - a) * (m * a + q) + (u - a) / (b - a) * (m * b + q) = m * u + q := by
      field_simp [hpos.ne']; ring
    linarith [mul_nonneg hs hLa, mul_nonneg ht hLb]

private theorem checkLineAboveZeroPos_sound {aN bN mPos qCur : Nat} {aQ24 bQ24 mQ24 qQ24 : Int}
    (ha : (aN : Int) - (BIG_U : Int) = aQ24) (hb : (bN : Int) - (BIG_U : Int) = bQ24)
    (hm : (mPos : Int) = mQ24) (hq : (qCur : Int) - (BIAS32 : Int) = qQ24)
    (hchk : checkLineAboveZeroPos aN bN mPos qCur = true)
    {u : ℝ} (hau : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hbu : u ≤ (bQ24 : ℝ) / (D24 : ℝ)) :
    (0 : ℝ) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  have hpt : ∀ uN, Nat.ble (Nat.add BIAS32_D24 (Nat.mul BIG_U mPos)) (Nat.add (Nat.mul D24 qCur) (Nat.mul mPos uN)) = true →
      (0 : ℝ) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
    intro uN hp
    have hd : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
    have hd2 : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) := mul_pos hd hd
    have hbd : (BIAS32_D24 : ℝ) = (BIAS32 : ℝ) * (D24 : ℝ) := by unfold BIAS32_D24 BIAS32 D24; norm_num
    have hmr : (mPos : ℝ) = (mQ24 : ℝ) := by exact_mod_cast hm
    have hqr : (qCur : ℝ) - (BIAS32 : ℝ) = (qQ24 : ℝ) := by exact_mod_cast hq
    have hle : ((BIAS32_D24 + BIG_U * mPos : Nat) : ℝ) ≤ ((D24 * qCur + mPos * uN : Nat) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_of_ble_eq_true hp)
    push_cast at hle; rw [hbd] at hle
    have h1 : (0 : ℝ) ≤ (mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ) := by
      rw [← hmr, ← hqr]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hd2.le
    calc (0 : ℝ) = (0 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by simp
      _ ≤ ((mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := hdiv
      _ = ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
          push_cast; field_simp [hd.ne']
  unfold checkLineAboveZeroPos at hchk; dsimp only at hchk
  cases ha1 : Nat.ble (Nat.add BIAS32_D24 (Nat.mul BIG_U mPos)) (Nat.add (Nat.mul D24 qCur) (Nat.mul mPos aN)) with
  | false => rw [ha1] at hchk; cases hchk
  | true =>
    rw [ha1] at hchk; dsimp only at hchk
    have hLa := hpt aN ha1
    have hLb := hpt bN hchk
    have haR : ((aN : Int) - (BIG_U : Int) : ℝ) = (aQ24 : ℝ) := by exact_mod_cast ha
    have hbR : ((bN : Int) - (BIG_U : Int) : ℝ) = (bQ24 : ℝ) := by exact_mod_cast hb
    rw [haR] at hLa; rw [hbR] at hLb
    exact affine_nonneg_of_endpoints hau hbu hLa hLb

private theorem checkLineAboveZeroNeg_sound {aN bN mNeg qCur : Nat} {aQ24 bQ24 mQ24 qQ24 : Int}
    (ha : (aN : Int) - (BIG_U : Int) = aQ24) (hb : (bN : Int) - (BIG_U : Int) = bQ24)
    (hm : -(mNeg : Int) = mQ24) (hq : (qCur : Int) - (BIAS32 : Int) = qQ24)
    (hchk : checkLineAboveZeroNeg aN bN mNeg qCur = true)
    {u : ℝ} (hau : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hbu : u ≤ (bQ24 : ℝ) / (D24 : ℝ)) :
    (0 : ℝ) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  have hpt : ∀ uN, Nat.ble (Nat.add BIAS32_D24 (Nat.mul mNeg uN)) (Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)) = true →
      (0 : ℝ) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
    intro uN hp
    have hd : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
    have hd2 : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) := mul_pos hd hd
    have hbd : (BIAS32_D24 : ℝ) = (BIAS32 : ℝ) * (D24 : ℝ) := by unfold BIAS32_D24 BIAS32 D24; norm_num
    have hmr : -(mNeg : ℝ) = (mQ24 : ℝ) := by exact_mod_cast hm
    have hqr : (qCur : ℝ) - (BIAS32 : ℝ) = (qQ24 : ℝ) := by exact_mod_cast hq
    have hle_n := Nat.le_of_ble_eq_true hp
    rw [nat_add_eq, nat_add_eq, nat_mul_eq, nat_mul_eq, nat_mul_eq] at hle_n
    have hle : ((BIAS32_D24 + mNeg * uN : Nat) : ℝ) ≤ ((mNeg * BIG_U + qCur * D24 : Nat) : ℝ) := Nat.cast_le.mpr hle_n
    push_cast at hle; rw [hbd] at hle
    have h1 : (0 : ℝ) ≤ (mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ) := by
      rw [← hmr, ← hqr]; linarith
    have hdiv := div_le_div_of_nonneg_right h1 hd2.le
    calc (0 : ℝ) = (0 : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by simp
      _ ≤ ((mQ24 : ℝ) * ((uN : ℝ) - (BIG_U : ℝ)) + (qQ24 : ℝ) * (D24 : ℝ)) / ((D24 : ℝ) * (D24 : ℝ)) := hdiv
      _ = ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
          push_cast; field_simp [hd.ne']
  unfold checkLineAboveZeroNeg at hchk; dsimp only at hchk
  cases ha1 : Nat.ble (Nat.add BIAS32_D24 (Nat.mul mNeg aN)) (Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)) with
  | false => rw [ha1] at hchk; cases hchk
  | true =>
    rw [ha1] at hchk; dsimp only at hchk
    have hLa := hpt aN ha1
    have hLb := hpt bN hchk
    have haR : ((aN : Int) - (BIG_U : Int) : ℝ) = (aQ24 : ℝ) := by exact_mod_cast ha
    have hbR : ((bN : Int) - (BIG_U : Int) : ℝ) = (bQ24 : ℝ) := by exact_mod_cast hb
    rw [haR] at hLa; rw [hbR] at hLb
    exact affine_nonneg_of_endpoints hau hbu hLa hLb

private theorem checkLineAboveConvPos_sound {aN bN mPos qCur : Nat} {aQ24 bQ24 mQ24 qQ24 : Int}
    (ha : (aN : Int) - (BIG_U : Int) = aQ24) (hb : (bN : Int) - (BIG_U : Int) = bQ24)
    (hm : (mPos : Int) = mQ24) (hq : (qCur : Int) - (BIAS32 : Int) = qQ24)
    (hchk : checkLineAboveConvPos aN bN mPos qCur = true)
    {u : ℝ} (hau : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hbu : u ≤ (bQ24 : ℝ) / (D24 : ℝ)) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkLineAboveConvPos at hchk; dsimp only at hchk
  cases ha1 : checkPtEnvPos mPos (Nat.add (Nat.mul mPos BIG_U) BIAS32_D24) (Nat.mul qCur D24) aN with
  | false => rw [ha1] at hchk; cases hchk
  | true =>
    rw [ha1] at hchk; dsimp only at hchk
    have hpt : ∀ uN, checkPtEnvPos mPos (Nat.add (Nat.mul mPos BIG_U) BIAS32_D24) (Nat.mul qCur D24) uN = true →
        gTheta (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) ≤
          ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
      intro uN hp
      have he := envParams_sound uN
      unfold checkPtEnvPos at hp
      cases hep : envParams uN with
      | mk isS1 cD24 =>
        rw [hep] at he hp; dsimp only at he hp
        cases isS1 with
        | false => exact he.trans (checkPtPos_real (isS1 := false) hm hq hp)
        | true  => exact he.trans (checkPtPos_real (isS1 := true) hm hq hp)
    have hLa := hpt aN ha1
    have hLb := hpt bN hchk
    have haR : ((aN : Int) - (BIG_U : Int) : ℝ) = (aQ24 : ℝ) := by exact_mod_cast ha
    have hbR : ((bN : Int) - (BIG_U : Int) : ℝ) = (bQ24 : ℝ) := by exact_mod_cast hb
    rw [haR] at hLa; rw [hbR] at hLb
    exact convex_line_of_endpoints hau hbu hLa hLb

private theorem checkLineAboveConvNeg_sound {aN bN mNeg qCur : Nat} {aQ24 bQ24 mQ24 qQ24 : Int}
    (ha : (aN : Int) - (BIG_U : Int) = aQ24) (hb : (bN : Int) - (BIG_U : Int) = bQ24)
    (hm : -(mNeg : Int) = mQ24) (hq : (qCur : Int) - (BIAS32 : Int) = qQ24)
    (hchk : checkLineAboveConvNeg aN bN mNeg qCur = true)
    {u : ℝ} (hau : (aQ24 : ℝ) / (D24 : ℝ) ≤ u) (hbu : u ≤ (bQ24 : ℝ) / (D24 : ℝ)) :
    Real.log (theta3 (Real.pi * Real.exp (-u))) ≤ ((mQ24 : ℝ) / (D24 : ℝ)) * u + (qQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkLineAboveConvNeg at hchk; dsimp only at hchk
  cases ha1 : checkPtEnvNeg mNeg BIAS32_D24 (Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)) aN with
  | false => rw [ha1] at hchk; cases hchk
  | true =>
    rw [ha1] at hchk; dsimp only at hchk
    have hpt : ∀ uN, checkPtEnvNeg mNeg BIAS32_D24 (Nat.add (Nat.mul mNeg BIG_U) (Nat.mul qCur D24)) uN = true →
        gTheta (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) ≤
          ((mQ24 : ℝ) / (D24 : ℝ)) * (((uN : Int) - (BIG_U : Int) : ℝ) / (D24 : ℝ)) + (qQ24 : ℝ) / (D24 : ℝ) := by
      intro uN hp
      have he := envParams_sound uN
      unfold checkPtEnvNeg at hp
      cases hep : envParams uN with
      | mk isS1 cD24 =>
        rw [hep] at he hp; dsimp only at he hp
        cases isS1 with
        | false => exact he.trans (checkPtNeg_real (isS1 := false) hm hq hp)
        | true  => exact he.trans (checkPtNeg_real (isS1 := true) hm hq hp)
    have hLa := hpt aN ha1
    have hLb := hpt bN hchk
    have haR : ((aN : Int) - (BIG_U : Int) : ℝ) = (aQ24 : ℝ) := by exact_mod_cast ha
    have hbR : ((bN : Int) - (BIG_U : Int) : ℝ) = (bQ24 : ℝ) := by exact_mod_cast hb
    rw [haR] at hLa; rw [hbR] at hLb
    exact convex_line_of_endpoints hau hbu hLa hLb

/-- 100% pure-`Nat` objective scanner walking `BIAS32`-shifted `(zLoB zHiB : List Nat)` with `shiftRight`/`land` and 2-endpoint convex envelope! -/
def scanObjListNat (mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg : Nat) :
    Nat → Nat → Nat → Nat → List Nat → List Nat → Nat → Nat → Nat → Bool × Nat × Nat
  | 0, _, _, _, _, _, _, totPos, totNeg => (true, totPos, totNeg)
  | Nat.succ rem, jRem, posA, negA, aCur :: aRest, bCur :: bRest, qStr, totPos, totNeg =>
    let p0 := Nat.land posA MASK64
    let n0 := Nat.land negA MASK64
    let qCur := Nat.land qStr MASK32
    let aN := Nat.sub shLoS bCur
    let bN := Nat.sub shHiS aCur
    let jNext := Nat.sub jRem 1
    let useZero := Nat.blt 0 jRem
    match Nat.ble p0 n0 with
    | true =>
      let mPos := Nat.mul (Nat.sub n0 p0) mult
      let okLine := match useZero with
        | true  => checkLineAboveZeroPos aN bN mPos qCur
        | false => checkLineAboveConvPos aN bN mPos qCur
      match okLine with
      | false => (false, 0, 0)
      | true =>
        scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem jNext
          (Nat.shiftRight posA 64) (Nat.shiftRight negA 64) aRest bRest (Nat.shiftRight qStr 32)
          (Nat.add (Nat.add totPos (Nat.mul mPos shHiPos)) (Nat.mul qCur D24))
          (Nat.add totNeg (Nat.mul mPos shHiNeg))
    | false =>
      let mNeg := Nat.mul (Nat.sub p0 n0) mult
      let okLine := match useZero with
        | true  => checkLineAboveZeroNeg aN bN mNeg qCur
        | false => checkLineAboveConvNeg aN bN mNeg qCur
      match okLine with
      | false => (false, 0, 0)
      | true =>
        scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem jNext
          (Nat.shiftRight posA 64) (Nat.shiftRight negA 64) aRest bRest (Nat.shiftRight qStr 32)
          (Nat.add (Nat.add totPos (Nat.mul mNeg shLoNeg)) (Nat.mul qCur D24))
          (Nat.add totNeg (Nat.mul mNeg shLoPos))
  | Nat.succ _, _, _, _, _, _, _, _, _ => (false, 0, 0)

private theorem scanObjListNat_succ_pos_zero_ok {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = true)
    (hjz : Nat.blt 0 jRem = true)
    (hln : checkLineAboveZeroPos (shLoS - bCur) (shHiS - aCur) ((negA % BASE64 - posA % BASE64) * mult) (qStr % CHUNK32) = true) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg =
      scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r (jRem - 1)
        (posA / BASE64) (negA / BASE64) aRest bRest (qStr / CHUNK32)
        (totPos + (negA % BASE64 - posA % BASE64) * mult * shHiPos + (qStr % CHUNK32) * D24)
        (totNeg + (negA % BASE64 - posA % BASE64) * mult * shHiNeg) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, shr_64_eq_div, land_mask32_eq_mod, shr_32_eq_div,
             nat_add_eq, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_pos_zero_bad {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = true)
    (hjz : Nat.blt 0 jRem = true)
    (hln : checkLineAboveZeroPos (shLoS - bCur) (shHiS - aCur) ((negA % BASE64 - posA % BASE64) * mult) (qStr % CHUNK32) = false) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg = (false, 0, 0) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, land_mask32_eq_mod, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_pos_step_ok {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = true)
    (hjz : Nat.blt 0 jRem = false)
    (hln : checkLineAboveConvPos (shLoS - bCur) (shHiS - aCur) ((negA % BASE64 - posA % BASE64) * mult) (qStr % CHUNK32) = true) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg =
      scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r (jRem - 1)
        (posA / BASE64) (negA / BASE64) aRest bRest (qStr / CHUNK32)
        (totPos + (negA % BASE64 - posA % BASE64) * mult * shHiPos + (qStr % CHUNK32) * D24)
        (totNeg + (negA % BASE64 - posA % BASE64) * mult * shHiNeg) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, shr_64_eq_div, land_mask32_eq_mod, shr_32_eq_div,
             nat_add_eq, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_pos_step_bad {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = true)
    (hjz : Nat.blt 0 jRem = false)
    (hln : checkLineAboveConvPos (shLoS - bCur) (shHiS - aCur) ((negA % BASE64 - posA % BASE64) * mult) (qStr % CHUNK32) = false) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg = (false, 0, 0) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, land_mask32_eq_mod, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_neg_zero_ok {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = false)
    (hjz : Nat.blt 0 jRem = true)
    (hln : checkLineAboveZeroNeg (shLoS - bCur) (shHiS - aCur) ((posA % BASE64 - negA % BASE64) * mult) (qStr % CHUNK32) = true) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg =
      scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r (jRem - 1)
        (posA / BASE64) (negA / BASE64) aRest bRest (qStr / CHUNK32)
        (totPos + (posA % BASE64 - negA % BASE64) * mult * shLoNeg + (qStr % CHUNK32) * D24)
        (totNeg + (posA % BASE64 - negA % BASE64) * mult * shLoPos) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, shr_64_eq_div, land_mask32_eq_mod, shr_32_eq_div,
             nat_add_eq, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_neg_zero_bad {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = false)
    (hjz : Nat.blt 0 jRem = true)
    (hln : checkLineAboveZeroNeg (shLoS - bCur) (shHiS - aCur) ((posA % BASE64 - negA % BASE64) * mult) (qStr % CHUNK32) = false) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg = (false, 0, 0) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, land_mask32_eq_mod, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_neg_step_ok {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = false)
    (hjz : Nat.blt 0 jRem = false)
    (hln : checkLineAboveConvNeg (shLoS - bCur) (shHiS - aCur) ((posA % BASE64 - negA % BASE64) * mult) (qStr % CHUNK32) = true) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg =
      scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r (jRem - 1)
        (posA / BASE64) (negA / BASE64) aRest bRest (qStr / CHUNK32)
        (totPos + (posA % BASE64 - negA % BASE64) * mult * shLoNeg + (qStr % CHUNK32) * D24)
        (totNeg + (posA % BASE64 - negA % BASE64) * mult * shLoPos) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, shr_64_eq_div, land_mask32_eq_mod, shr_32_eq_div,
             nat_add_eq, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_succ_neg_step_bad {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg r jRem posA negA aCur bCur qStr totPos totNeg : Nat}
    {aRest bRest : List Nat}
    (hpn : Nat.ble (posA % BASE64) (negA % BASE64) = false)
    (hjz : Nat.blt 0 jRem = false)
    (hln : checkLineAboveConvNeg (shLoS - bCur) (shHiS - aCur) ((posA % BASE64 - negA % BASE64) * mult) (qStr % CHUNK32) = false) :
    scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg (r + 1) jRem posA negA (aCur :: aRest) (bCur :: bRest) qStr totPos totNeg = (false, 0, 0) := by
  conv_lhs => unfold scanObjListNat
  simp only [land_mask64_eq_mod, land_mask32_eq_mod, nat_sub_eq, nat_mul_eq, hpn, hjz, hln]

private theorem scanObjListNat_sound {mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg : Nat}
    {shLo shHi : Int}
    (hshLo : (shLoPos : Int) - (shLoNeg : Int) = shLo)
    (hshHi : (shHiPos : Int) - (shHiNeg : Int) = shHi)
    (hshLe : shLo ≤ shHi)
    (hshLoS_ge : CHUNK32 ≤ shLoS) (hshLoS_eq : (shLoS : Int) = shLo + (BIG_U : Int) + (BIAS32 : Int))
    (hshHiS_ge : CHUNK32 ≤ shHiS) (hshHiS_eq : (shHiS : Int) = shHi + (BIG_U : Int) + (BIAS32 : Int)) :
    ∀ (rem jRem u0 pos0 neg0 q0 totPos0 totNeg0 : Nat) (zLoB zHiB : List Nat)
      (totPosOut totNegOut : Nat),
      (∀ k < rem, zLoB.getD k 0 < CHUNK32 ∧ zHiB.getD k 0 < CHUNK32) →
      scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg rem jRem
        (pos0 / BASE64 ^ u0) (neg0 / BASE64 ^ u0) zLoB zHiB (q0 / CHUNK32 ^ u0) totPos0 totNeg0 =
        (true, totPosOut, totNegOut) →
      (∀ k < rem, ∀ u : ℝ,
        ((shLo - ((zHiB.getD k 0 : Int) - (BIAS32 : Int)) : Int) : ℝ) / (D24 : ℝ) ≤ u →
        u ≤ ((shHi - ((zLoB.getD k 0 : Int) - (BIAS32 : Int)) : Int) : ℝ) / (D24 : ℝ) →
        let mFn : Nat → Int := fun idx => -(((polyDigit pos0 idx : Int) - (polyDigit neg0 idx : Int))) * (mult : Int)
        (if k < jRem then (0 : ℝ) else Real.log (theta3 (Real.pi * Real.exp (-u)))) ≤
          ((mFn (u0 + k) : ℝ) / (D24 : ℝ)) * u + (intDigit32 q0 (u0 + k) : ℝ) / (D24 : ℝ)) ∧
      (totPosOut : Int) - (totNegOut : Int) - ((rem * BIAS32_D24 : Nat) : Int) =
        ((totPos0 : Int) - (totNeg0 : Int)) +
          ∑ k ∈ Finset.range rem,
            (let mK : Int := -(((polyDigit pos0 (u0 + k) : Int) - (polyDigit neg0 (u0 + k) : Int))) * (mult : Int)
             max (mK * shLo) (mK * shHi) + intDigit32 q0 (u0 + k) * (D24 : Int)) := by
  have hbd : (BIAS32_D24 : Int) = (BIAS32 : Int) * (D24 : Int) := by unfold BIAS32_D24 BIAS32 D24; norm_num
  have hblt0 : ∀ j : Nat, Nat.blt 0 j = true ↔ 0 < j := fun j => by
    cases j with | zero => decide | succ j' => simp [Nat.blt]
  intro rem
  induction rem with
  | zero =>
    intro jRem u0 pos0 neg0 q0 totPos0 totNeg0 zLoB zHiB totPosOut totNegOut _ hres
    simp only [scanObjListNat, Prod.mk.injEq] at hres
    obtain ⟨_, rfl, rfl⟩ := hres
    exact ⟨fun k hk => by omega, by simp⟩
  | succ r ih =>
    intro jRem u0 pos0 neg0 q0 totPos0 totNeg0 zLoB zHiB totPosOut totNegOut hltC hres
    cases zLoB with
    | nil => simp [scanObjListNat] at hres
    | cons aCur aRest =>
    cases zHiB with
    | nil => simp [scanObjListNat] at hres
    | cons bCur bRest =>
    have ⟨ha_lt, hb_lt⟩ := hltC 0 (Nat.zero_lt_succ r)
    simp only [List.getD_cons_zero] at ha_lt hb_lt
    have hltC_rest : ∀ k < r, aRest.getD k 0 < CHUNK32 ∧ bRest.getD k 0 < CHUNK32 := fun k hk => by
      simpa only [List.getD_cons_succ] using hltC (k + 1) (Nat.succ_lt_succ hk)
    have hp_div : pos0 / BASE64 ^ u0 / BASE64 = pos0 / BASE64 ^ (u0 + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hn_div : neg0 / BASE64 ^ u0 / BASE64 = neg0 / BASE64 ^ (u0 + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    have hq_div : q0 / CHUNK32 ^ u0 / CHUNK32 = q0 / CHUNK32 ^ (u0 + 1) := by rw [Nat.div_div_eq_div_mul, pow_succ]
    set p0 := pos0 / BASE64 ^ u0 % BASE64
    set n0 := neg0 / BASE64 ^ u0 % BASE64
    set qCur := q0 / CHUNK32 ^ u0 % CHUNK32
    have haN_eq : ((shLoS - bCur : Nat) : Int) - (BIG_U : Int) = shLo - ((bCur : Int) - (BIAS32 : Int)) := by
      have : bCur ≤ shLoS := by omega
      omega
    have hbN_eq : ((shHiS - aCur : Nat) : Int) - (BIG_U : Int) = shHi - ((aCur : Int) - (BIAS32 : Int)) := by
      have : aCur ≤ shHiS := by omega
      omega
    have hq_eq : (qCur : Int) - (BIAS32 : Int) = intDigit32 q0 u0 := rfl
    let mFn : Nat → Int := fun u => -(((polyDigit pos0 u : Int) - (polyDigit neg0 u : Int))) * (mult : Int)
    have hsum_split : ∑ k ∈ Finset.range (r + 1),
          (max (mFn (u0 + k) * shLo) (mFn (u0 + k) * shHi) + intDigit32 q0 (u0 + k) * (D24 : Int)) =
        (max (mFn u0 * shLo) (mFn u0 * shHi) + intDigit32 q0 u0 * (D24 : Int)) +
        ∑ k ∈ Finset.range r,
          (max (mFn (u0 + 1 + k) * shLo) (mFn (u0 + 1 + k) * shHi) + intDigit32 q0 (u0 + 1 + k) * (D24 : Int)) := by
      rw [Finset.sum_range_succ', Nat.add_zero, add_comm]
      congr 1; exact Finset.sum_congr rfl fun k _ => by rw [show u0 + (k + 1) = u0 + 1 + k by omega]
    have hrem : (((r + 1) * BIAS32_D24 : Nat) : Int) = ((r * BIAS32_D24 : Nat) : Int) + (BIAS32 : Int) * (D24 : Int) := by
      rw [Nat.add_mul, Nat.one_mul]; push_cast; rw [hbd]
    cases hpn : Nat.ble p0 n0 with
    | true =>
      have hle : p0 ≤ n0 := Nat.le_of_ble_eq_true hpn
      have hm_eq : (((n0 - p0) * mult : Nat) : Int) = mFn u0 := by
        dsimp only [mFn, polyDigit, p0, n0]; rw [Nat.cast_mul]
        have hsub : ((n0 - p0 : Nat) : Int) = (n0 : Int) - (p0 : Int) := by omega
        rw [hsub]; ring
      have hmax_pos : max (mFn u0 * shLo) (mFn u0 * shHi) = (((n0 - p0) * mult : Nat) : Int) * shHi := by
        have hm_nn : (0 : Int) ≤ mFn u0 := by omega
        rw [max_eq_right (mul_le_mul_of_nonneg_left hshLe hm_nn), ← hm_eq]
      cases hjz : Nat.blt 0 jRem with
      | true =>
        have hj0 : 0 < jRem := (hblt0 jRem).mp hjz
        cases hln : checkLineAboveZeroPos (shLoS - bCur) (shHiS - aCur) ((n0 - p0) * mult) qCur with
        | false => rw [scanObjListNat_succ_pos_zero_bad hpn hjz hln] at hres; cases hres
        | true =>
          rw [scanObjListNat_succ_pos_zero_ok hpn hjz hln, hp_div, hn_div, hq_div] at hres
          have ⟨hrec_lines, hrec_sum⟩ := ih (jRem - 1) (u0 + 1) pos0 neg0 q0
            (totPos0 + (n0 - p0) * mult * shHiPos + qCur * D24) (totNeg0 + (n0 - p0) * mult * shHiNeg)
            aRest bRest totPosOut totNegOut hltC_rest hres
          refine ⟨fun k hk u hau hbu => ?_, ?_⟩
          · cases k with
            | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero, hj0, ↓reduceIte] at hau hbu ⊢
              exact checkLineAboveZeroPos_sound haN_eq hbN_eq hm_eq hq_eq hln hau hbu
            | succ k' =>
              have hk' := hrec_lines k' (by omega) u (by simpa only [List.getD_cons_succ] using hau) (by simpa only [List.getD_cons_succ] using hbu)
              have hiff : k' + 1 < jRem ↔ k' < jRem - 1 := by omega
              simpa only [show u0 + (k' + 1) = u0 + 1 + k' by omega, hiff] using hk'
          · change (totPosOut : Int) - (totNegOut : Int) - (((r + 1) * BIAS32_D24 : Nat) : Int) =
              ((totPos0 : Int) - (totNeg0 : Int)) +
              ∑ k ∈ Finset.range (r + 1), (max (mFn (u0 + k) * shLo) (mFn (u0 + k) * shHi) + intDigit32 q0 (u0 + k) * (D24 : Int))
            rw [hsum_split, hmax_pos, ← hq_eq, hrem]
            have hstep : (((totPos0 + (n0 - p0) * mult * shHiPos + qCur * D24 : Nat) : Int) - ((totNeg0 + (n0 - p0) * mult * shHiNeg : Nat) : Int)) - (BIAS32 : Int) * (D24 : Int) =
                ((totPos0 : Int) - (totNeg0 : Int)) + ((((n0 - p0) * mult : Nat) : Int) * shHi + ((qCur : Int) - (BIAS32 : Int)) * (D24 : Int)) := by
              rw [← hshHi]; push_cast; ring
            dsimp only [mFn] at hrec_sum ⊢; linarith [hrec_sum, hstep]
      | false =>
        have hj0 : jRem = 0 := by by_contra h; exact absurd ((hblt0 jRem).mpr (by omega)) (by rw [hjz]; decide)
        cases hln : checkLineAboveConvPos (shLoS - bCur) (shHiS - aCur) ((n0 - p0) * mult) qCur with
        | false => rw [scanObjListNat_succ_pos_step_bad hpn hjz hln] at hres; cases hres
        | true =>
          rw [scanObjListNat_succ_pos_step_ok hpn hjz hln, hp_div, hn_div, hq_div] at hres
          have ⟨hrec_lines, hrec_sum⟩ := ih (jRem - 1) (u0 + 1) pos0 neg0 q0
            (totPos0 + (n0 - p0) * mult * shHiPos + qCur * D24) (totNeg0 + (n0 - p0) * mult * shHiNeg)
            aRest bRest totPosOut totNegOut hltC_rest hres
          refine ⟨fun k hk u hau hbu => ?_, ?_⟩
          · cases k with
            | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero, hj0, Nat.not_lt_zero, ↓reduceIte] at hau hbu ⊢
              exact checkLineAboveConvPos_sound haN_eq hbN_eq hm_eq hq_eq hln hau hbu
            | succ k' =>
              have hk' := hrec_lines k' (by omega) u (by simpa only [List.getD_cons_succ] using hau) (by simpa only [List.getD_cons_succ] using hbu)
              simp only [hj0, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte] at hk' ⊢
              simpa only [show u0 + (k' + 1) = u0 + 1 + k' by omega] using hk'
          · change (totPosOut : Int) - (totNegOut : Int) - (((r + 1) * BIAS32_D24 : Nat) : Int) =
              ((totPos0 : Int) - (totNeg0 : Int)) +
              ∑ k ∈ Finset.range (r + 1), (max (mFn (u0 + k) * shLo) (mFn (u0 + k) * shHi) + intDigit32 q0 (u0 + k) * (D24 : Int))
            rw [hsum_split, hmax_pos, ← hq_eq, hrem]
            have hstep : (((totPos0 + (n0 - p0) * mult * shHiPos + qCur * D24 : Nat) : Int) - ((totNeg0 + (n0 - p0) * mult * shHiNeg : Nat) : Int)) - (BIAS32 : Int) * (D24 : Int) =
                ((totPos0 : Int) - (totNeg0 : Int)) + ((((n0 - p0) * mult : Nat) : Int) * shHi + ((qCur : Int) - (BIAS32 : Int)) * (D24 : Int)) := by
              rw [← hshHi]; push_cast; ring
            dsimp only [mFn] at hrec_sum ⊢; linarith [hrec_sum, hstep]
    | false =>
      have hlt : n0 < p0 := by
        by_contra hc; exact absurd (Nat.ble_eq_true_of_le (show p0 ≤ n0 by omega)) (by rw [hpn]; decide)
      have hm_eq : -(((p0 - n0) * mult : Nat) : Int) = mFn u0 := by
        dsimp only [mFn, polyDigit, p0, n0]; rw [Nat.cast_mul]
        have hsub : ((p0 - n0 : Nat) : Int) = (p0 : Int) - (n0 : Int) := by omega
        rw [hsub]; ring
      have hmax_neg : max (mFn u0 * shLo) (mFn u0 * shHi) = -(((p0 - n0) * mult : Nat) : Int) * shLo := by
        have hm_np : mFn u0 ≤ (0 : Int) := by omega
        rw [max_eq_left (mul_le_mul_of_nonpos_left hshLe hm_np), ← hm_eq]
      cases hjz : Nat.blt 0 jRem with
      | true =>
        have hj0 : 0 < jRem := (hblt0 jRem).mp hjz
        cases hln : checkLineAboveZeroNeg (shLoS - bCur) (shHiS - aCur) ((p0 - n0) * mult) qCur with
        | false => rw [scanObjListNat_succ_neg_zero_bad hpn hjz hln] at hres; cases hres
        | true =>
          rw [scanObjListNat_succ_neg_zero_ok hpn hjz hln, hp_div, hn_div, hq_div] at hres
          have ⟨hrec_lines, hrec_sum⟩ := ih (jRem - 1) (u0 + 1) pos0 neg0 q0
            (totPos0 + (p0 - n0) * mult * shLoNeg + qCur * D24) (totNeg0 + (p0 - n0) * mult * shLoPos)
            aRest bRest totPosOut totNegOut hltC_rest hres
          refine ⟨fun k hk u hau hbu => ?_, ?_⟩
          · cases k with
            | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero, hj0, ↓reduceIte] at hau hbu ⊢
              exact checkLineAboveZeroNeg_sound haN_eq hbN_eq hm_eq hq_eq hln hau hbu
            | succ k' =>
              have hk' := hrec_lines k' (by omega) u (by simpa only [List.getD_cons_succ] using hau) (by simpa only [List.getD_cons_succ] using hbu)
              have hiff : k' + 1 < jRem ↔ k' < jRem - 1 := by omega
              simpa only [show u0 + (k' + 1) = u0 + 1 + k' by omega, hiff] using hk'
          · change (totPosOut : Int) - (totNegOut : Int) - (((r + 1) * BIAS32_D24 : Nat) : Int) =
              ((totPos0 : Int) - (totNeg0 : Int)) +
              ∑ k ∈ Finset.range (r + 1), (max (mFn (u0 + k) * shLo) (mFn (u0 + k) * shHi) + intDigit32 q0 (u0 + k) * (D24 : Int))
            rw [hsum_split, hmax_neg, ← hq_eq, hrem]
            have hstep : (((totPos0 + (p0 - n0) * mult * shLoNeg + qCur * D24 : Nat) : Int) - ((totNeg0 + (p0 - n0) * mult * shLoPos : Nat) : Int)) - (BIAS32 : Int) * (D24 : Int) =
                ((totPos0 : Int) - (totNeg0 : Int)) + (-(((p0 - n0) * mult : Nat) : Int) * shLo + ((qCur : Int) - (BIAS32 : Int)) * (D24 : Int)) := by
              rw [← hshLo]; push_cast; ring
            dsimp only [mFn] at hrec_sum ⊢; linarith [hrec_sum, hstep]
      | false =>
        have hj0 : jRem = 0 := by by_contra h; exact absurd ((hblt0 jRem).mpr (by omega)) (by rw [hjz]; decide)
        cases hln : checkLineAboveConvNeg (shLoS - bCur) (shHiS - aCur) ((p0 - n0) * mult) qCur with
        | false => rw [scanObjListNat_succ_neg_step_bad hpn hjz hln] at hres; cases hres
        | true =>
          rw [scanObjListNat_succ_neg_step_ok hpn hjz hln, hp_div, hn_div, hq_div] at hres
          have ⟨hrec_lines, hrec_sum⟩ := ih (jRem - 1) (u0 + 1) pos0 neg0 q0
            (totPos0 + (p0 - n0) * mult * shLoNeg + qCur * D24) (totNeg0 + (p0 - n0) * mult * shLoPos)
            aRest bRest totPosOut totNegOut hltC_rest hres
          refine ⟨fun k hk u hau hbu => ?_, ?_⟩
          · cases k with
            | zero =>
              simp only [Nat.add_zero, List.getD_cons_zero, hj0, Nat.not_lt_zero, ↓reduceIte] at hau hbu ⊢
              exact checkLineAboveConvNeg_sound haN_eq hbN_eq hm_eq hq_eq hln hau hbu
            | succ k' =>
              have hk' := hrec_lines k' (by omega) u (by simpa only [List.getD_cons_succ] using hau) (by simpa only [List.getD_cons_succ] using hbu)
              simp only [hj0, Nat.zero_sub, Nat.not_lt_zero, ↓reduceIte] at hk' ⊢
              simpa only [show u0 + (k' + 1) = u0 + 1 + k' by omega] using hk'
          · change (totPosOut : Int) - (totNegOut : Int) - (((r + 1) * BIAS32_D24 : Nat) : Int) =
              ((totPos0 : Int) - (totNeg0 : Int)) +
              ∑ k ∈ Finset.range (r + 1), (max (mFn (u0 + k) * shLo) (mFn (u0 + k) * shHi) + intDigit32 q0 (u0 + k) * (D24 : Int))
            rw [hsum_split, hmax_neg, ← hq_eq, hrem]
            have hstep : (((totPos0 + (p0 - n0) * mult * shLoNeg + qCur * D24 : Nat) : Int) - ((totNeg0 + (p0 - n0) * mult * shLoPos : Nat) : Int)) - (BIAS32 : Int) * (D24 : Int) =
                ((totPos0 : Int) - (totNeg0 : Int)) + (-(((p0 - n0) * mult : Nat) : Int) * shLo + ((qCur : Int) - (BIAS32 : Int)) * (D24 : Int)) := by
              rw [← hshLo]; push_cast; ring
            dsimp only [mFn] at hrec_sum ⊢; linarith [hrec_sum, hstep]

def checkSparseObjCore (s m uVal lgsLoNat lgsHiNat t0Pos t0Neg : Nat) (t1Pair : Option (Nat × Nat))
    (zLoB zHiB : List Nat) (jStart : Nat) (obj : SparseObjCert) : Bool :=
  let sc := obj.scale
  if !Nat.beq obj.s s || Nat.beq s 0 || Nat.blt 160 s || Nat.beq sc 0 || !Nat.beq (Nat.mod D24 sc) 0 then false
  else
    let mult := Nat.div D24 sc
    let shLo : Int := obj.lgsRLoQ24 - (obj.lnCDivPiHi : Int)
    let shHi : Int := obj.lgsRHiQ24 - (obj.lnCDivPiLo : Int)
    match splitInt shLo, splitInt shHi, splitInt obj.boundQ24 with
    | (shLoPos, shLoNeg), (shHiPos, shHiNeg), (bdPos, bdNeg) =>
      let shLoShift := Nat.add (Nat.add shLoPos BIG_U) BIAS32
      let shHiShift := Nat.add (Nat.add shHiPos BIG_U) BIAS32
      if !Nat.ble (Nat.add shLoPos shHiNeg) (Nat.add shHiPos shLoNeg) ||
         !Nat.ble (Nat.add shLoNeg CHUNK32) shLoShift ||
         !Nat.ble (Nat.add shHiNeg CHUNK32) shHiShift then false
      else
        let shLoS := Nat.sub shLoShift shLoNeg
        let shHiS := Nat.sub shHiShift shHiNeg
        match accumSparseObj s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair obj.terms 0 0 0 0 0 with
        | (accOk, pPackObj, nPackObj, rPosObj, rNegObj, sumWObj) =>
          match accOk && Nat.blt sumWObj MAX_WEIGHT_SUM with
          | false => false
          | true =>
            match scanObjListNat mult shLoS shHiS shLoPos shLoNeg shHiPos shHiNeg
                s jStart pPackObj nPackObj zLoB zHiB obj.qPacked 0 0 with
            | (linesOk, totPos, totNeg) =>
              let lhsTot := Nat.add (Nat.add (Nat.add (Nat.mul (Nat.mul (Nat.mul obj.cInt D24) D24) sc)
                              (Nat.mul rPosObj D24)) (Nat.mul totPos sc)) (Nat.mul (Nat.mul bdNeg D24) sc)
              let rhsTot := Nat.add (Nat.add (Nat.add (Nat.mul rNegObj D24) (Nat.mul totNeg sc))
                              (Nat.mul (Nat.mul s BIAS32_D24) sc)) (Nat.mul (Nat.mul bdPos D24) sc)
              lnCDivPiFast obj.cInt obj.lnCDivPiLo obj.lnCDivPiHi &&
              linesOk &&
              Nat.ble lhsTot rhsTot

def checkSparseObjList (s m uVal : Nat) (t0Q24 : Int) (t1Opt : Option Int)
    (zLoB zHiB : List Nat) (objs : List (Nat × SparseObjCert)) : Bool :=
  let lgsLoNat := Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT
  let lgsHiNat := Nat.add (lnGbHiLit s) EPS_TOP_NAT
  let (t0Pos, t0Neg) := splitIntS (-(s : Int) * t0Q24)
  let t1Pair := t1Opt.map fun t1 => splitIntS ((s : Int) * t1)
  objs.all fun p => checkSparseObjCore s m uVal lgsLoNat lgsHiNat t0Pos t0Neg t1Pair zLoB zHiB p.1 p.2

theorem checkSparseObjCore_sound {s b_prev m uVal jStart : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {zLoB zHiB : List Nat}
    {obj : SparseObjCert} {z : Nat → ℝ} {lgsR : ℝ}
    (hbne : b_prev ≠ 2)
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m 0 ≤ uVal)
    (hbox_z : ∀ u < s,
      (((zLoB.getD u 0 : Int) - (BIAS32 : Int) : ℝ) / (D24 : ℝ) ≤ z u) ∧
      (z u ≤ ((zHiB.getD u 0 : Int) - (BIAS32 : Int) : ℝ) / (D24 : ℝ)) ∧
      zLoB.getD u 0 < CHUNK32 ∧ zHiB.getD u 0 < CHUNK32)
    (hlgsLo : (obj.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ (obj.lgsRHiQ24 : ℝ) / (D24 : ℝ))
    (hchk : checkSparseObjCore s m uVal (Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT) (Nat.add (lnGbHiLit s) EPS_TOP_NAT)
      (splitIntS (-(s : Int) * t0Q24)).1 (splitIntS (-(s : Int) * t0Q24)).2
      (t1Opt.map fun t1 => splitIntS ((s : Int) * t1))
      zLoB zHiB jStart obj = true) :
    (obj.cInt : ℝ) +
      ∑ u ∈ Finset.Ico jStart s,
        Real.log (theta3 ((obj.cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      (obj.boundQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkSparseObjCore at hchk
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq, nat_mod_eq] at hchk
  by_cases hbad : (!Nat.beq obj.s s || Nat.beq s 0 || Nat.blt 160 s || Nat.beq obj.scale 0 || !Nat.beq (D24 % obj.scale) 0) = true
  · simp [hbad] at hchk
  simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hchk
  have hsc_pos : 0 < obj.scale := by
    by_contra h; apply hbad
    have : obj.scale = 0 := by omega
    simp [this]
  have hdiv_exact : (D24 / obj.scale) * obj.scale = D24 := by
    have hmod : D24 % obj.scale = 0 := by
      by_contra h; apply hbad
      have : Nat.beq (D24 % obj.scale) 0 = false := by
        cases hb : Nat.beq (D24 % obj.scale) 0 <;> [rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h]
      simp [this]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod)
  set shLo : Int := obj.lgsRLoQ24 - (obj.lnCDivPiHi : Int)
  set shHi : Int := obj.lgsRHiQ24 - (obj.lnCDivPiLo : Int)
  set shLoPos := (splitInt shLo).1
  set shLoNeg := (splitInt shLo).2
  set shHiPos := (splitInt shHi).1
  set shHiNeg := (splitInt shHi).2
  set bdPos := (splitInt obj.boundQ24).1
  set bdNeg := (splitInt obj.boundQ24).2
  set shLoShift := shLoPos + BIG_U + BIAS32
  set shHiShift := shHiPos + BIG_U + BIAS32
  by_cases hbad2 : (!Nat.ble (shLoPos + shHiNeg) (shHiPos + shLoNeg) ||
       !Nat.ble (shLoNeg + CHUNK32) shLoShift ||
       !Nat.ble (shHiNeg + CHUNK32) shHiShift) = true
  · simp [hbad2] at hchk
  simp only [hbad2, Bool.false_eq_true, ↓reduceIte] at hchk
  cases hacc_eq : accumSparseObj s m uVal (lnGbLoLit s + EPS_TOP_LO_NAT) (lnGbHiLit s + EPS_TOP_NAT)
      (splitIntS (-(s : Int) * t0Q24)).1 (splitIntS (-(s : Int) * t0Q24)).2
      (t1Opt.map fun t1 => splitIntS ((s : Int) * t1)) obj.terms 0 0 0 0 0 with
  | mk accOk restAcc =>
  rcases restAcc with ⟨posObj, negObj, rp, rn, sumWObj⟩
  rw [hacc_eq] at hchk; dsimp only at hchk
  have hacc_b : (accOk && Nat.blt sumWObj MAX_WEIGHT_SUM) = true := by
    cases h : (accOk && Nat.blt sumWObj MAX_WEIGHT_SUM)
    · rw [h] at hchk; simp at hchk
    · rfl
  rw [hacc_b] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true] at hacc_b
  obtain ⟨haccOk, hsw_b⟩ := hacc_b
  subst haccOk
  have hsw : sumWObj < MAX_WEIGHT_SUM := Nat.blt_eq.mp hsw_b
  have hacc : evalPoly s posObj negObj z ≤ ((rp : Int) - (rn : Int) : ℝ) / (D24 : ℝ) :=
    accumSparseObj_sound_aux hbne hyp hu rfl rfl rfl rfl rfl obj.terms 0 0 0 0 0 (fun _ => 0) (fun _ => 0)
      (by simp) (by simp) (fun _ _ => by simp) (by simp) posObj negObj rp rn sumWObj hacc_eq hsw
  cases hscan_eq : scanObjListNat (D24 / obj.scale) (shLoShift - shLoNeg) (shHiShift - shHiNeg)
      shLoPos shLoNeg shHiPos shHiNeg s jStart posObj negObj zLoB zHiB obj.qPacked 0 0 with
  | mk linesOk restSc =>
  rcases restSc with ⟨totPosOut, totNegOut⟩
  rw [hscan_eq] at hchk; dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨hlnCF, hlines⟩, htot⟩ := hchk
  subst hlines
  have hshLo_split : (shLoPos : Int) - (shLoNeg : Int) = shLo := splitInt_eq shLo
  have hshHi_split : (shHiPos : Int) - (shHiNeg : Int) = shHi := splitInt_eq shHi
  have hbd_split : (bdPos : Int) - (bdNeg : Int) = obj.boundQ24 := splitInt_eq obj.boundQ24
  have hshLe_nat : shLoPos + shHiNeg ≤ shHiPos + shLoNeg := by
    cases h : Nat.ble (shLoPos + shHiNeg) (shHiPos + shLoNeg) <;> [exact absurd (by simp [h]) hbad2; exact Nat.le_of_ble_eq_true h]
  have hshLe : shLo ≤ shHi := by omega
  have hshLoShift_ge : shLoNeg + CHUNK32 ≤ shLoShift := by
    cases h : Nat.ble (shLoNeg + CHUNK32) shLoShift <;> [exact absurd (by simp [h]) hbad2; exact Nat.le_of_ble_eq_true h]
  have hshHiShift_ge : shHiNeg + CHUNK32 ≤ shHiShift := by
    cases h : Nat.ble (shHiNeg + CHUNK32) shHiShift <;> [exact absurd (by simp [h]) hbad2; exact Nat.le_of_ble_eq_true h]
  have hshLoS_ge : CHUNK32 ≤ shLoShift - shLoNeg := by omega
  have hshLoS_eq : ((shLoShift - shLoNeg : Nat) : Int) = shLo + (BIG_U : Int) + (BIAS32 : Int) := by dsimp only [shLoShift]; omega
  have hshHiS_ge : CHUNK32 ≤ shHiShift - shHiNeg := by omega
  have hshHiS_eq : ((shHiShift - shHiNeg : Nat) : Int) = shHi + (BIG_U : Int) + (BIAS32 : Int) := by dsimp only [shHiShift]; omega
  have ⟨hc4, hlnLoPi, hlnHiPi⟩ := lnCDivPiCheck_sound (lnCDivPiFast_sound hlnCF)
  have hc_pos : 0 < obj.cInt := by omega
  have hc_R : (0 : ℝ) < (obj.cInt : ℝ) := Nat.cast_pos.mpr hc_pos
  have hlog_neg : Real.log (Real.pi / (obj.cInt : ℝ)) = -Real.log ((obj.cInt : ℝ) / Real.pi) := by
    rw [Real.log_div Real.pi_pos.ne' hc_R.ne', Real.log_div hc_R.ne' Real.pi_pos.ne']; ring
  have hlnLo : (obj.lnCDivPiLo : ℝ) / 16777216 ≤ Real.log ((obj.cInt : ℝ) / Real.pi) := by
    rw [hlog_neg] at hlnHiPi; linarith
  have hlnHi : Real.log ((obj.cInt : ℝ) / Real.pi) ≤ (obj.lnCDivPiHi : ℝ) / 16777216 := by
    rw [hlog_neg] at hlnLoPi; linarith
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  have hsc_R : (0 : ℝ) < (obj.scale : ℝ) := Nat.cast_pos.mpr hsc_pos
  let mult : Int := (D24 / obj.scale : Nat)
  have hmult_R : (mult : ℝ) / (D24 : ℝ) = 1 / (obj.scale : ℝ) := by
    have hm : (mult : ℝ) * (obj.scale : ℝ) = (D24 : ℝ) := by dsimp only [mult]; exact_mod_cast hdiv_exact
    field_simp [hd_pos.ne', hsc_R.ne']; linarith
  let shift : ℝ := lgsR - Real.log ((obj.cInt : ℝ) / Real.pi)
  have hshLo : (shLo : ℝ) / (D24 : ℝ) ≤ shift := by
    dsimp only [shLo, shift]; push_cast
    have h1 : Real.log ((obj.cInt : ℝ) / Real.pi) ≤ (obj.lnCDivPiHi : ℝ) / (D24 : ℝ) := by simpa [D24] using hlnHi
    linarith [sub_div (obj.lgsRLoQ24 : ℝ) (obj.lnCDivPiHi : ℝ) (D24 : ℝ)]
  have hshHi : shift ≤ (shHi : ℝ) / (D24 : ℝ) := by
    dsimp only [shHi, shift]; push_cast
    have h1 : (obj.lnCDivPiLo : ℝ) / (D24 : ℝ) ≤ Real.log ((obj.cInt : ℝ) / Real.pi) := by simpa [D24] using hlnLo
    linarith [sub_div (obj.lgsRHiQ24 : ℝ) (obj.lnCDivPiLo : ℝ) (D24 : ℝ)]
  set rhsObj : Int := (rp : Int) - (rn : Int)
  have hscan := scanObjListNat_sound (mult := D24 / obj.scale) hshLo_split hshHi_split hshLe hshLoS_ge hshLoS_eq hshHiS_ge hshHiS_eq
    s jStart 0 posObj negObj obj.qPacked 0 0 zLoB zHiB totPosOut totNegOut
    (fun u hu_lt => ⟨(hbox_z u hu_lt).2.2.1, (hbox_z u hu_lt).2.2.2⟩)
  simp only [pow_zero, Nat.div_one, Nat.zero_add, Int.sub_self, Int.zero_add] at hscan
  obtain ⟨hlines', hsum_nat⟩ := hscan hscan_eq
  have htot_le :
      (obj.cInt : Int) * (D24 : Int) * (D24 : Int) * (obj.scale : Int) +
      rhsObj * (D24 : Int) +
      ∑ u ∈ Finset.range s,
        (max (-((polyDigit posObj u : Int) - (polyDigit negObj u : Int)) * mult * shLo)
             (-((polyDigit posObj u : Int) - (polyDigit negObj u : Int)) * mult * shHi) * (obj.scale : Int) +
         intDigit32 obj.qPacked u * (D24 : Int) * (obj.scale : Int)) ≤
      obj.boundQ24 * (D24 : Int) * (obj.scale : Int) := by
    have hnat_le : obj.cInt * D24 * D24 * obj.scale + rp * D24 + totPosOut * obj.scale + bdNeg * D24 * obj.scale ≤
        rn * D24 + totNegOut * obj.scale + s * BIAS32_D24 * obj.scale + bdPos * D24 * obj.scale :=
      Nat.le_of_ble_eq_true htot
    have hint_le : ((obj.cInt * D24 * D24 * obj.scale + rp * D24 + totPosOut * obj.scale + bdNeg * D24 * obj.scale : Nat) : Int) ≤
        (((rn * D24 + totNegOut * obj.scale + s * BIAS32_D24 * obj.scale + bdPos * D24 * obj.scale : Nat) : Int)) :=
      Int.ofNat_le.mpr hnat_le
    push_cast at hint_le
    have hsum_sc : ∑ u ∈ Finset.range s,
          (max (-((polyDigit posObj u : Int) - (polyDigit negObj u : Int)) * mult * shLo)
               (-((polyDigit posObj u : Int) - (polyDigit negObj u : Int)) * mult * shHi) * (obj.scale : Int) +
           intDigit32 obj.qPacked u * (D24 : Int) * (obj.scale : Int)) =
        ((totPosOut : Int) - (totNegOut : Int) - ((s * BIAS32_D24 : Nat) : Int)) * (obj.scale : Int) := by
      rw [hsum_nat, Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_; dsimp only [mult]; ring
    rw [hsum_sc]
    have hsc_bd : ((s * BIAS32_D24 : Nat) : Int) * (obj.scale : Int) = (s : Int) * (BIAS32_D24 : Int) * (obj.scale : Int) := by
      push_cast; ring
    dsimp only [rhsObj]; rw [← hbd_split]
    linarith [hint_le, hsc_bd]
  let coeffFn : Nat → Int := fun u => (polyDigit posObj u : Int) - (polyDigit negObj u : Int)
  have hcoord : ∀ u ∈ Finset.range s,
      (if jStart ≤ u then Real.log (theta3 ((obj.cInt : ℝ) * Real.exp (-(lgsR - z u)))) else 0) ≤
        (max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) +
        (intDigit32 obj.qPacked u : ℝ) / (D24 : ℝ) +
        ((coeffFn u : ℝ) / (obj.scale : ℝ)) * z u := by
    intro u hu_mem
    have hu_lt : u < s := Finset.mem_range.mp hu_mem
    have ⟨hzu_lo, hzu_hi, _, _⟩ := hbox_z u hu_lt
    have hua : ((shLo - ((zHiB.getD u 0 : Int) - (BIAS32 : Int)) : Int) : ℝ) / (D24 : ℝ) ≤ shift - z u := by
      push_cast at hzu_hi ⊢; rw [sub_div]; linarith
    have hub : shift - z u ≤ ((shHi - ((zLoB.getD u 0 : Int) - (BIAS32 : Int)) : Int) : ℝ) / (D24 : ℝ) := by
      push_cast at hzu_lo ⊢; rw [sub_div]; linarith
    let mR : ℝ := ((-coeffFn u * mult : Int) : ℝ) / (D24 : ℝ)
    have hm_z : mR * (-z u) = ((coeffFn u : ℝ) / (obj.scale : ℝ)) * z u := by
      dsimp only [mR]; push_cast
      calc
        -(coeffFn u : ℝ) * (mult : ℝ) / (D24 : ℝ) * -z u
            = (coeffFn u : ℝ) * ((mult : ℝ) / (D24 : ℝ)) * z u := by ring
        _ = (coeffFn u : ℝ) * (1 / (obj.scale : ℝ)) * z u := by rw [hmult_R]
        _ = (coeffFn u : ℝ) / (obj.scale : ℝ) * z u := by ring
    have hm_sh : mR * shift ≤
        (max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by
      dsimp only [mR]
      by_cases hm_nn : 0 ≤ (-coeffFn u * mult : Int)
      · have hnnR : (0 : ℝ) ≤ ((-coeffFn u * mult : Int) : ℝ) := by exact_mod_cast hm_nn
        have h1 : 0 ≤ ((-coeffFn u * mult : Int) : ℝ) / (D24 : ℝ) := div_nonneg hnnR hd_pos.le
        have h2 := mul_le_mul_of_nonneg_left hshHi h1
        have h3 : ((-coeffFn u * mult : Int) : ℝ) / (D24 : ℝ) * ((shHi : ℝ) / (D24 : ℝ)) =
            ((-coeffFn u * mult * shHi : Int) : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by push_cast; ring
        rw [h3] at h2
        exact h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_right _ _) (mul_pos hd_pos hd_pos).le)
      · have hnpR : ((-coeffFn u * mult : Int) : ℝ) ≤ 0 := by exact_mod_cast (show (-coeffFn u * mult : Int) ≤ 0 by omega)
        have h1 : ((-coeffFn u * mult : Int) : ℝ) / (D24 : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hnpR hd_pos.le
        have h2 := mul_le_mul_of_nonpos_left hshLo h1
        have h3 : ((-coeffFn u * mult : Int) : ℝ) / (D24 : ℝ) * ((shLo : ℝ) / (D24 : ℝ)) =
            ((-coeffFn u * mult * shLo : Int) : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by push_cast; ring
        rw [h3] at h2
        exact h2.trans (div_le_div_of_nonneg_right (by exact_mod_cast le_max_left _ _) (mul_pos hd_pos hd_pos).le)
    have hsplit_lin : mR * (shift - z u) = mR * shift + mR * (-z u) := by ring
    have hline_u := hlines' u hu_lt (shift - z u) hua hub
    by_cases hju : jStart ≤ u
    · simp only [hju, ↓reduceIte]
      have hnotlt : ¬ u < jStart := by omega
      simp only [hnotlt, ↓reduceIte] at hline_u
      have harg : (obj.cInt : ℝ) * Real.exp (-(lgsR - z u)) = Real.pi * Real.exp (-(shift - z u)) := by
        dsimp only [shift]
        have hrew : -((lgsR - Real.log ((obj.cInt : ℝ) / Real.pi)) - z u) =
            Real.log ((obj.cInt : ℝ) / Real.pi) + (-(lgsR - z u)) := by ring
        rw [hrew, Real.exp_add, Real.exp_log (div_pos hc_R Real.pi_pos)]
        field_simp [Real.pi_ne_zero]
      rw [harg]
      linarith [hline_u, hsplit_lin, hm_z, hm_sh]
    · simp only [hju, ↓reduceIte]
      have hltj : u < jStart := by omega
      simp only [hltj, ↓reduceIte] at hline_u
      linarith [hline_u, hsplit_lin, hm_z, hm_sh]
  have hsum_ico : ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((obj.cInt : ℝ) * Real.exp (-(lgsR - z u)))) =
      ∑ u ∈ Finset.range s, if jStart ≤ u then Real.log (theta3 ((obj.cInt : ℝ) * Real.exp (-(lgsR - z u)))) else 0 := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext u; simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]; omega
  rw [hsum_ico]
  have hsum_le := Finset.sum_le_sum hcoord
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
  have hdual_r : ∑ u ∈ Finset.range s, ((coeffFn u : ℝ) / (obj.scale : ℝ)) * z u ≤
      (rhsObj : ℝ) / ((D24 : ℝ) * (obj.scale : ℝ)) := by
    have heq : ∑ u ∈ Finset.range s, ((coeffFn u : ℝ) / (obj.scale : ℝ)) * z u =
        evalPoly s posObj negObj z / (obj.scale : ℝ) := by
      unfold evalPoly; rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by dsimp only [coeffFn]; push_cast; ring
    rw [heq]
    have hdiv := div_le_div_of_nonneg_right hacc hsc_R.le
    simpa [div_div, rhsObj] using hdiv
  have htot_R : (((obj.cInt : Int) * (D24 : Int) * (D24 : Int) * (obj.scale : Int) +
      rhsObj * (D24 : Int) +
      ∑ u ∈ Finset.range s,
        (max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) * (obj.scale : Int) +
         intDigit32 obj.qPacked u * (D24 : Int) * (obj.scale : Int)) : Int) : ℝ) ≤
      ((obj.boundQ24 * (D24 : Int) * (obj.scale : Int) : Int) : ℝ) := Int.cast_le.mpr htot_le
  have hdenom : (0 : ℝ) < (D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ) := mul_pos (mul_pos hd_pos hd_pos) hsc_R
  have hdiv_tot := div_le_div_of_nonneg_right htot_R hdenom.le
  have hlhs_alg :
      (((obj.cInt : Int) * (D24 : Int) * (D24 : Int) * (obj.scale : Int) +
       rhsObj * (D24 : Int) +
       ∑ u ∈ Finset.range s,
         (max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) * (obj.scale : Int) +
          intDigit32 obj.qPacked u * (D24 : Int) * (obj.scale : Int)) : Int) : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ)) =
      (obj.cInt : ℝ) +
      (rhsObj : ℝ) / ((D24 : ℝ) * (obj.scale : ℝ)) +
      (∑ u ∈ Finset.range s, (max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) : ℝ) / ((D24 : ℝ) * (D24 : ℝ))) +
      (∑ u ∈ Finset.range s, (intDigit32 obj.qPacked u : ℝ) / (D24 : ℝ)) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_sum]
    rw [add_div, add_div, Finset.sum_div]
    simp_rw [add_div]
    rw [Finset.sum_add_distrib]
    have h1 : (obj.cInt : ℝ) * (D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ)) = (obj.cInt : ℝ) := by
      field_simp [hd_pos.ne', hsc_R.ne']
    have h2 : (rhsObj : ℝ) * (D24 : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ)) = (rhsObj : ℝ) / ((D24 : ℝ) * (obj.scale : ℝ)) := by
      field_simp [hd_pos.ne', hsc_R.ne']
    have h3 : ∑ u ∈ Finset.range s, ((max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) : Int) : ℝ) * (obj.scale : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ)) =
        ∑ u ∈ Finset.range s, ((max (-coeffFn u * mult * shLo) (-coeffFn u * mult * shHi) : Int) : ℝ) / ((D24 : ℝ) * (D24 : ℝ)) := by
      refine Finset.sum_congr rfl fun u _ => by field_simp [hd_pos.ne', hsc_R.ne']
    have h4 : ∑ u ∈ Finset.range s, (intDigit32 obj.qPacked u : ℝ) * (D24 : ℝ) * (obj.scale : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ)) =
        ∑ u ∈ Finset.range s, (intDigit32 obj.qPacked u : ℝ) / (D24 : ℝ) := by
      refine Finset.sum_congr rfl fun u _ => by field_simp [hd_pos.ne', hsc_R.ne']
    rw [h1, h2, h3, h4]
    simp only [Int.cast_max, Int.cast_neg, Int.cast_mul]; ring
  have hrhs_alg : ((obj.boundQ24 * (D24 : Int) * (obj.scale : Int) : Int) : ℝ) / ((D24 : ℝ) * (D24 : ℝ) * (obj.scale : ℝ)) =
      (obj.boundQ24 : ℝ) / (D24 : ℝ) := by
    push_cast; field_simp [hd_pos.ne', hsc_R.ne']
  rw [hlhs_alg, hrhs_alg] at hdiv_tot
  linarith

theorem checkSparseObjList_sound {s b_prev m uVal jStart : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {zLoB zHiB : List Nat}
    {objs : List (Nat × SparseObjCert)} {obj : SparseObjCert}
    {z : Nat → ℝ} {lgsR : ℝ}
    (hbne : b_prev ≠ 2)
    (hyp : W6BlockHyp s b_prev m false t0Q24 t1Opt 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m 0 ≤ uVal)
    (hbox_z : ∀ u < s,
      (((zLoB.getD u 0 : Int) - (BIAS32 : Int) : ℝ) / (D24 : ℝ) ≤ z u) ∧
      (z u ≤ ((zHiB.getD u 0 : Int) - (BIAS32 : Int) : ℝ) / (D24 : ℝ)) ∧
      zLoB.getD u 0 < CHUNK32 ∧ zHiB.getD u 0 < CHUNK32)
    (hchk : checkSparseObjList s m uVal t0Q24 t1Opt zLoB zHiB objs = true)
    (hmem : (jStart, obj) ∈ objs)
    (hlgsLo : (obj.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ (obj.lgsRHiQ24 : ℝ) / (D24 : ℝ)) :
    (obj.cInt : ℝ) +
      ∑ u ∈ Finset.Ico jStart s,
        Real.log (theta3 ((obj.cInt : ℝ) * Real.exp (-(lgsR - z u)))) ≤
      (obj.boundQ24 : ℝ) / (D24 : ℝ) := by
  unfold checkSparseObjList at hchk
  dsimp only at hchk
  have h1 := List.all_eq_true.mp hchk (jStart, obj) hmem
  exact checkSparseObjCore_sound hbne hyp hu hbox_z hlgsLo hlgsHi h1

end HermiteSVP.W6.SparseObj
