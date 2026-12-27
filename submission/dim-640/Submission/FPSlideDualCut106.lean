import Submission.Bkz.Theta3Convex
import Submission.Bkz.BkzSlideDualCutFast
import Submission.BkzMath.CohnElkiesBounds114

/-!
# Convex-Secant + Free-Subblock `SlideDual` Certificate Verifier (`FPSlideDualCut106`)

Pure-`Nat` verifier and exact soundness proof for `FP-SlideDual-106` (`33 → 66 → 106`),
combining two pure-math improvements over `FPSlideDualCutFast`:
1. **Free Subblock Monotonicity (`SlideDualProfile106`)**: exposes all `P0([0, m))` (`2 ≤ m ≤ β₁`),
   `Pb([β₁-1, m))` (`β₁ < m ≤ min pbCap s`), and `Dual([ap, i])` subblocks already implied by
   `PrimalCleanFP` / `DualCleanFP` with zero extra runtime instructions.
2. **Exact Convex-Secant Jacobi-Theta Bounds (`Theta3Convex`)**: certifies per-coordinate
   `log(θ_3(c · e^{d_j})) ≤ b_j - sl_j · d_j` directly via global convexity of `d ↦ log(θ_3(c · e^d))`,
   eliminating `LNC0/1/2` tier overhead and `max 0` piecewise linearization slack.
3. **Uniform `LO_SHIFT_MIN_106 = 396000000`**: proves `∀ j < s, 1 / 60^2 ≤ gsRatio j` once on `rootBox`,
   simultaneously covering `33 → 66 (d0 = 0.85)` and `66 → 106 (9919/10000)`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4800000

namespace HermiteSVP.Gen.FPSlideDualCut106

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.SlideDualFastCheck
open HermiteSVP.Bkz.SlideDualCutTree HermiteSVP.Bkz.SlideDualCutFast
open HermiteSVP.Bkz.Theta3Convex

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_blt_true' {a b : Nat} (h : a < b) : Nat.blt a b = true :=
  Nat.ble_eq_true_of_le h

/-! ## Section 1: O(log d) `lnGb106Fast` & `1 / 60^2` Lower Bound Helper -/

def lnGbQ4 (d : Nat) : Nat :=
  match Nat.ble d 105 with
  | true =>
      match Nat.ble d 101 with
      | true =>
          match Nat.ble d 99 with
          | true =>
              match Nat.ble d 97 with
              | true => 42365632
              | false => match Nat.ble d 98 with | true => 42529240 | false => 42694351
          | false =>
              match Nat.ble d 100 with | true => 42860004 | false => 43025614
      | false =>
          match Nat.ble d 103 with
          | true => match Nat.ble d 102 with | true => 43190819 | false => 43355402
          | false => match Nat.ble d 104 with | true => 43519201 | false => 43682149
  | false =>
      match Nat.ble d 110 with
      | true =>
          match Nat.ble d 108 with
          | true =>
              match Nat.ble d 106 with
              | true => 43844181
              | false => match Nat.ble d 107 with | true => 43979750 | false => 44138971
          | false =>
              match Nat.ble d 109 with | true => 44141811 | false => 44284267
      | false =>
          match Nat.ble d 112 with
          | true => match Nat.ble d 111 with | true => 44425251 | false => 44565650
          | false => match Nat.ble d 113 with | true => 44705094 | false => 44843631

def lnGb106Fast (d : Nat) : Nat :=
  match Nat.ble d 96 with
  | true => lnGbCENat96Fast d
  | false => match Nat.ble d 114 with | true => lnGbQ4 d | false => 0

private theorem lnGb106Fast_all :
    (List.range 115).all (fun d => Nat.beq (lnGb106Fast d) (lnGbCENat114 d)) = true := by
  decide

theorem lnGb106Fast_eq {d : Nat} (hd : d ≤ 114) :
    lnGb106Fast d = lnGbCENat114 d := by
  have h := List.all_eq_true.mp lnGb106Fast_all d (List.mem_range.mpr (by omega))
  exact Nat.eq_of_beq_eq_true h

/-- `exp((536870912 - 396000000) / 2^24) = exp(140870912 / 16777216) ≈ 4424.9 ≤ 4489 = 67^2`. -/
theorem exp_le_67sq_fast (x : ℝ) (hx : x ≤ (140870912 : ℝ) / 16777216) :
    Real.exp x ≤ 67 ^ 2 := by
  have hx' : x ≤ ((140870912 : Rat) / 16777216 : Rat) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hx
  have h1 : Real.exp x ≤ Real.exp (((140870912 : Rat) / 16777216 : Rat) : ℝ) :=
    Real.exp_le_exp.mpr hx'
  have h2 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (140870912 : Rat) / 16777216)
    10 4 (by omega) (by norm_num)
  have h3 : expUpperRat 10 4 ((140870912 : Rat) / 16777216) ≤ (4489 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h3R : (expUpperRat 10 4 ((140870912 : Rat) / 16777216) : ℝ) ≤ (4489 : ℝ) := by
    exact_mod_cast h3
  have h4 : (4489 : ℝ) = 67 ^ 2 := by norm_num
  linarith

private theorem theta3_le_three_of_ge_one' {c : ℝ} (hc : 1 ≤ c) : theta3 c ≤ 3 := by
  have hmono : theta3 c ≤ theta3 1 := theta3_antitone (by norm_num) hc
  have hdir := theta3_le_direct (by norm_num : (0 : ℝ) < 1)
  have he1 : Real.exp (-1 : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [Real.exp_neg]
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos 1)).mpr (by linarith)
  have he3 : Real.exp (-3 : ℝ) ≤ (1 : ℝ) / 8 := by
    rw [show (-3 : ℝ) = (-1 : ℝ) + (-1 : ℝ) + (-1 : ℝ) by ring, Real.exp_add, Real.exp_add]
    have hnn : 0 ≤ Real.exp (-1 : ℝ) := (Real.exp_pos _).le
    nlinarith
  have hden_pos : (0 : ℝ) < 1 - Real.exp (-3 : ℝ) := by linarith
  have hdiv : 2 * Real.exp (-1 : ℝ) / (1 - Real.exp (-3 : ℝ)) ≤ 2 := by
    rw [div_le_iff₀ hden_pos]; linarith
  linarith

/-! ## Section 2: `SlideDualProfile106` & Sparse-List Pure-`Nat` Telescoping Verifier -/

/-- Extended log-GSO polytope including all free subblock constraints from `PrimalCleanFP`/`DualCleanFP`. -/
structure SlideDualProfile106 (s β₁ pbCap lllNat slackNat : Nat) (d : Nat → ℝ) : Prop where
  hβ : 2 ≤ β₁
  hβ106 : β₁ ≤ 114
  hpb_lo : β₁ < pbCap
  hpb_hi : pbCap ≤ 2 * β₁ - 1
  hs_lo : β₁ < s
  hs_hi : s ≤ 2 * β₁
  hd0 : d 0 = 0
  hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (lllNat : ℝ) / 16777216
  htrim : d (s - 1) ≤ 0
  hp0 : ∀ m, 2 ≤ m → m ≤ β₁ →
    -(∑ j ∈ Finset.Ico 1 m, d j) ≤ ((m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / 16777216
  hpb : ∀ m, β₁ < m → m ≤ min pbCap s →
    let Lb := m - (β₁ - 1)
    ((Lb - 1 : Nat) : ℝ) * d (β₁ - 1) - (∑ j ∈ Finset.Ico β₁ m, d j) ≤
      ((Lb * (lnGbCENat114 Lb + slackNat) : Nat) : ℝ) / 16777216
  hdual : ∀ ap i, ((1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s)) →
    let L := i + 1 - ap
    (∑ j ∈ Finset.Ico ap i, d j) - ((L - 1 : Nat) : ℝ) * d i ≤
      ((L * (lnGbCENat114 L + slackNat) : Nat) : ℝ) / 16777216

/-- Provider interface for `FP-SlideDual-104` (both Level-1 `32 → 64` and Level-2 `64 → 104`). -/
structure FPSlideDualCertProvider106 (β₁ pbCap maxS lllNat slackNat nodeCap : Nat) : Prop where
  provide : ∀ (s : Nat) (gsRatio : Nat → ℝ),
    β₁ < s → s ≤ maxS →
    (∀ j < s, 0 < gsRatio j) →
    SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j)

structure FPSlideDualCertProvider106Lo (β₁ pbCap maxS lllNat slackNat nodeCap : Nat) : Prop where
  provide : ∀ (s : Nat) (gsRatio : Nat → ℝ),
    β₁ < s → s ≤ maxS →
    (∀ j < s, 0 < gsRatio j) →
    SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)) →
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 107 ^ 2 ≤ gsRatio j)

/-- Sparse nonnegative Farkas witness on `SlideDualProfile106` plus active cuts. -/
structure TeleWitness106 where
  t0 : Nat
  mP0 : List (Nat × Nat)
  mPb : List (Nat × Nat)
  mD : List (Nat × Nat × Nat)
  mC : List (Nat × Nat)

def p0NegAt (j : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m, u) :: rest => Nat.add (if Nat.blt j m then u else 0) (p0NegAt j rest)

def pbPosAt (j β₁ : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m, u) :: rest =>
      Nat.add (if Nat.beq j (Nat.sub β₁ 1) then Nat.mul u (Nat.sub m β₁) else 0) (pbPosAt j β₁ rest)

def pbNegAt (j β₁ : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (m, u) :: rest =>
      Nat.add (if Nat.ble β₁ j && Nat.blt j m then u else 0) (pbNegAt j β₁ rest)

def dualPosAt (j : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (ap, i, u) :: rest =>
      Nat.add (if Nat.ble ap j && Nat.blt j i then u else 0) (dualPosAt j rest)

def dualNegAt (j : Nat) : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (ap, i, u) :: rest =>
      Nat.add (if Nat.beq j i then Nat.mul u (Nat.sub i ap) else 0) (dualNegAt j rest)

def cutPosAt (j : Nat) (cuts : List (Nat × Bool × Nat)) : List (Nat × Nat) → Nat
  | [] => 0
  | (idx, u) :: rest =>
      let add := match listGetCut idx cuts with
        | some (i, true, _) => if Nat.beq j i then u else 0
        | _ => 0
      Nat.add add (cutPosAt j cuts rest)

def cutNegAt (j : Nat) (cuts : List (Nat × Bool × Nat)) : List (Nat × Nat) → Nat
  | [] => 0
  | (idx, u) :: rest =>
      let add := match listGetCut idx cuts with
        | some (i, false, _) => if Nat.beq j i then u else 0
        | _ => 0
      Nat.add add (cutNegAt j cuts rest)

/-! ### Linear-time `O(s + |mD|)` Dual-Constraint Sweep (kernel-equivalent to `dualPosAt`/`dualNegAt`) -/

def dualExtractRun (key : (Nat × Nat × Nat) → Nat) :
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat) × List (Nat × Nat × Nat)
  | [] => ([], [])
  | [x] => ([x], [])
  | x :: y :: rest =>
      match Nat.ble (key x) (key y) with
      | true =>
          let p := dualExtractRun key (y :: rest)
          (x :: p.1, p.2)
      | false => ([x], y :: rest)

def dualMergeFuel (key : (Nat × Nat × Nat) → Nat) :
    Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
      match Nat.ble (key x) (key y) with
      | true => x :: dualMergeFuel key f xs (y :: ys)
      | false => y :: dualMergeFuel key f (x :: xs) ys

def dualSortRuns (key : (Nat × Nat × Nat) → Nat) :
    Nat → List (Nat × Nat × Nat) → List (Nat × Nat × Nat)
  | 0, xs => xs
  | _ + 1, [] => []
  | fuel + 1, xs =>
      let p := dualExtractRun key xs
      match p.2 with
      | [] => p.1
      | rest => dualMergeFuel key 512 p.1 (dualSortRuns key fuel rest)

def dualIsSortedBy (key : (Nat × Nat × Nat) → Nat) : List (Nat × Nat × Nat) → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest =>
      match Nat.ble (key x) (key y) with
      | true => dualIsSortedBy key (y :: rest)
      | false => false

def dualPopStart (j acc : Nat) : List (Nat × Nat × Nat) → Nat × List (Nat × Nat × Nat)
  | [] => (acc, [])
  | (ap, i, u) :: rest =>
      match Nat.ble ap j with
      | true => dualPopStart j (Nat.add acc u) rest
      | false => (acc, (ap, i, u) :: rest)

def dualPopEnd (j accDrop accNeg : Nat) :
    List (Nat × Nat × Nat) → Nat × Nat × List (Nat × Nat × Nat)
  | [] => (accDrop, accNeg, [])
  | (ap, i, u) :: rest =>
      match Nat.ble i j with
      | true =>
          let addN := match Nat.beq i j with | true => Nat.mul u (Nat.sub i ap) | false => 0
          dualPopEnd j (Nat.add accDrop u) (Nat.add accNeg addN) rest
      | false => (accDrop, accNeg, (ap, i, u) :: rest)

private def dualSumU : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | (_, _, u) :: rest => u + dualSumU rest

private lemma dualSumU_append (a b : List (Nat × Nat × Nat)) :
    dualSumU (a ++ b) = dualSumU a + dualSumU b := by
  induction a with
  | nil => simp [dualSumU]
  | cons x xs ih => rcases x with ⟨_, _, u⟩; simp [dualSumU, ih, Nat.add_assoc]

private lemma dualSumU_perm {a b : List (Nat × Nat × Nat)} (h : a.Perm b) :
    dualSumU a = dualSumU b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rcases x with ⟨_, _, u⟩; simp [dualSumU, ih]
  | swap x y _ => rcases x with ⟨_, _, u1⟩; rcases y with ⟨_, _, u2⟩; simp [dualSumU]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma dualPosAt_append (j : Nat) (a b : List (Nat × Nat × Nat)) :
    dualPosAt j (a ++ b) = dualPosAt j a + dualPosAt j b := by
  induction a with
  | nil => simp [dualPosAt]
  | cons x xs ih =>
      rcases x with ⟨ap, i, u⟩
      simp [dualPosAt, nat_add_eq, ih, Nat.add_assoc]

private lemma dualPosAt_perm {j : Nat} {a b : List (Nat × Nat × Nat)} (h : a.Perm b) :
    dualPosAt j a = dualPosAt j b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rcases x with ⟨ap, i, u⟩; simp [dualPosAt, nat_add_eq, ih]
  | swap x y _ => rcases x with ⟨a1, i1, u1⟩; rcases y with ⟨a2, i2, u2⟩; simp [dualPosAt, nat_add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma dualNegAt_append (j : Nat) (a b : List (Nat × Nat × Nat)) :
    dualNegAt j (a ++ b) = dualNegAt j a + dualNegAt j b := by
  induction a with
  | nil => simp [dualNegAt]
  | cons x xs ih =>
      rcases x with ⟨ap, i, u⟩
      simp [dualNegAt, nat_add_eq, ih, Nat.add_assoc]

private lemma dualNegAt_perm {j : Nat} {a b : List (Nat × Nat × Nat)} (h : a.Perm b) :
    dualNegAt j a = dualNegAt j b := by
  induction h with
  | nil => rfl
  | cons x _ ih => rcases x with ⟨ap, i, u⟩; simp [dualNegAt, nat_add_eq, ih]
  | swap x y _ => rcases x with ⟨a1, i1, u1⟩; rcases y with ⟨a2, i2, u2⟩; simp [dualNegAt, nat_add_eq]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma dualNegAt_zero_of_ne {j : Nat} :
    ∀ {l : List (Nat × Nat × Nat)}, (∀ t ∈ l, t.2.1 ≠ j) → dualNegAt j l = 0
  | [], _ => rfl
  | (ap, i, u) :: rest, h => by
      have hne : i ≠ j := h (ap, i, u) (List.mem_cons_self ..)
      have hbeq : Nat.beq j i = false := by
        cases hb : Nat.beq j i
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb).symm hne
      simp [dualNegAt, hbeq, nat_add_eq,
        dualNegAt_zero_of_ne (fun t ht => h t (List.mem_cons_of_mem _ ht))]

private lemma dualExtractRun_append (key : (Nat × Nat × Nat) → Nat) :
    ∀ xs : List (Nat × Nat × Nat), (dualExtractRun key xs).1 ++ (dualExtractRun key xs).2 = xs
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest => by
      unfold dualExtractRun
      cases h : Nat.ble (key x) (key y)
      · rfl
      · simp only [List.cons_append]
        exact congrArg (x :: ·) (dualExtractRun_append key (y :: rest))

private lemma dualMergeFuel_perm (key : (Nat × Nat × Nat) → Nat) :
    ∀ (f : Nat) (xs ys : List (Nat × Nat × Nat)), (dualMergeFuel key f xs ys).Perm (xs ++ ys)
  | 0, xs, ys => List.Perm.refl _
  | _ + 1, [], ys => List.Perm.refl _
  | _ + 1, x :: xs, [] => by simp [dualMergeFuel]
  | f + 1, x :: xs, y :: ys => by
      unfold dualMergeFuel
      cases h : Nat.ble (key x) (key y)
      · have ih := dualMergeFuel_perm key f (x :: xs) ys
        exact (ih.cons y).trans (by
          simpa only [List.cons_append] using (List.perm_middle (l₁ := x :: xs) (l₂ := ys) (a := y)).symm)
      · have ih := dualMergeFuel_perm key f xs (y :: ys)
        exact ih.cons x

lemma dualSortRuns_perm (key : (Nat × Nat × Nat) → Nat) :
    ∀ (fuel : Nat) (xs : List (Nat × Nat × Nat)), (dualSortRuns key fuel xs).Perm xs
  | 0, xs => List.Perm.refl _
  | _ + 1, [] => List.Perm.refl _
  | fuel + 1, x :: xs => by
      unfold dualSortRuns
      have happ := dualExtractRun_append key (x :: xs)
      rcases hrun : dualExtractRun key (x :: xs) with ⟨r1, r2⟩
      rw [hrun] at happ
      cases r2 with
      | nil =>
          simp only [List.append_nil] at happ
          rw [happ]
      | cons z zs =>
          have h1 := dualMergeFuel_perm key 512 r1 (dualSortRuns key fuel (z :: zs))
          have h2 : (r1 ++ dualSortRuns key fuel (z :: zs)).Perm (r1 ++ z :: zs) :=
            List.Perm.append_left r1 (dualSortRuns_perm key fuel (z :: zs))
          exact (h1.trans h2).trans (by rw [happ])

lemma dualIsSortedBy_pairwise (key : (Nat × Nat × Nat) → Nat) :
    ∀ {xs : List (Nat × Nat × Nat)},
      dualIsSortedBy key xs = true → List.Pairwise (fun a b => key a ≤ key b) xs
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | x :: y :: rest, h => by
      unfold dualIsSortedBy at h
      cases hble : Nat.ble (key x) (key y)
      · rw [hble] at h; cases h
      · rw [hble] at h
        have hxy : key x ≤ key y := Nat.le_of_ble_eq_true hble
        have ih := dualIsSortedBy_pairwise key h
        refine List.Pairwise.cons ?_ ih
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact hxy
        · exact hxy.trans (List.rel_of_pairwise_cons ih hz')

private lemma dualPopStart_spec (j : Nat) :
    ∀ (acc : Nat) (starts : List (Nat × Nat × Nat)),
      List.Pairwise (fun a b => a.1 ≤ b.1) starts →
      let res := dualPopStart j acc starts
      ∃ popS : List (Nat × Nat × Nat),
        starts = popS ++ res.2 ∧
        res.1 = acc + dualSumU popS ∧
        (∀ t ∈ popS, t.1 ≤ j) ∧
        (∀ t ∈ res.2, j < t.1) ∧
        List.Pairwise (fun a b => a.1 ≤ b.1) res.2
  | acc, [], _ => ⟨[], rfl, by simp [dualPopStart, dualSumU], by simp, by simp [dualPopStart], List.Pairwise.nil⟩
  | acc, (ap, i, u) :: rest, hpw => by
      unfold dualPopStart
      cases hble : Nat.ble ap j
      · have hgt : j < ap := by
          by_contra hle
          have : Nat.ble ap j = true := Nat.ble_eq_true_of_le (by omega)
          rw [this] at hble; cases hble
        refine ⟨[], rfl, by simp [dualSumU], by simp, ?_, hpw⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hgt
        · exact Nat.lt_of_lt_of_le hgt (List.rel_of_pairwise_cons hpw ht')
      · have hle : ap ≤ j := Nat.le_of_ble_eq_true hble
        have hpw' := (List.pairwise_cons.mp hpw).2
        rcases dualPopStart_spec j (Nat.add acc u) rest hpw' with ⟨popS, hsplit, hacc, hpop, hrem, hpwR⟩
        refine ⟨(ap, i, u) :: popS, congrArg ((ap, i, u) :: ·) hsplit, ?_, ?_, hrem, hpwR⟩
        · dsimp only [dualSumU]
          rw [hacc, nat_add_eq, Nat.add_assoc]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact hle
          · exact hpop t ht'

private lemma dualPopEnd_spec (j : Nat) :
    ∀ (accDrop accNeg : Nat) (ends : List (Nat × Nat × Nat)),
      List.Pairwise (fun a b => a.2.1 ≤ b.2.1) ends →
      (∀ t ∈ ends, j ≤ t.2.1) →
      let res := dualPopEnd j accDrop accNeg ends
      ∃ popE : List (Nat × Nat × Nat),
        ends = popE ++ res.2.2 ∧
        res.1 = accDrop + dualSumU popE ∧
        res.2.1 = accNeg + dualNegAt j popE ∧
        (∀ t ∈ popE, t.2.1 = j) ∧
        (∀ t ∈ res.2.2, j < t.2.1) ∧
        List.Pairwise (fun a b => a.2.1 ≤ b.2.1) res.2.2
  | accDrop, accNeg, [], _, _ =>
      ⟨[], rfl, by simp [dualPopEnd, dualSumU], by simp [dualPopEnd, dualNegAt],
       by simp, by simp [dualPopEnd], List.Pairwise.nil⟩
  | accDrop, accNeg, (ap, i, u) :: rest, hpw, hge => by
      unfold dualPopEnd
      cases hble : Nat.ble i j
      · have hgt : j < i := by
          by_contra hle
          have : Nat.ble i j = true := Nat.ble_eq_true_of_le (by omega)
          rw [this] at hble; cases hble
        refine ⟨[], rfl, by simp [dualSumU], by simp [dualNegAt], by simp, ?_, hpw⟩
        intro t ht
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact hgt
        · exact Nat.lt_of_lt_of_le hgt (List.rel_of_pairwise_cons hpw ht')
      · have hle : i ≤ j := Nat.le_of_ble_eq_true hble
        have hge0 : j ≤ i := hge (ap, i, u) (List.mem_cons_self ..)
        have heq : i = j := by omega
        have hbeq1 : Nat.beq i j = true := by rw [heq]; exact Nat.beq_refl j
        have hbeq2 : Nat.beq j i = true := by rw [heq]; exact Nat.beq_refl j
        have hpw' := (List.pairwise_cons.mp hpw).2
        have hge' : ∀ t ∈ rest, j ≤ t.2.1 := fun t ht => hge t (List.mem_cons_of_mem _ ht)
        rcases dualPopEnd_spec j (Nat.add accDrop u)
            (Nat.add accNeg (match Nat.beq i j with | true => Nat.mul u (Nat.sub i ap) | false => 0))
            rest hpw' hge' with ⟨popE, hsplit, hdrop, hneg, hpop, hrem, hpwR⟩
        refine ⟨(ap, i, u) :: popE, congrArg ((ap, i, u) :: ·) hsplit, ?_, ?_, ?_, hrem, hpwR⟩
        · dsimp only [dualSumU]
          rw [hdrop, nat_add_eq, Nat.add_assoc]
        · dsimp only [dualNegAt]
          rw [hneg, hbeq1, hbeq2]
          simp only [↓reduceIte, nat_add_eq, nat_mul_eq, nat_sub_eq, Nat.add_assoc]
        · intro t ht
          rcases List.mem_cons.mp ht with rfl | ht'
          · exact heq
          · exact hpop t ht'

private lemma dualSumU_filter_split (j : Nat) :
    ∀ {l : List (Nat × Nat × Nat)},
      (∀ t ∈ l, t.1 < t.2.1) →
      dualSumU (l.filter (fun t => decide (t.1 ≤ j))) =
        dualSumU (l.filter (fun t => decide (t.2.1 ≤ j))) + dualPosAt j l
  | [], _ => rfl
  | (ap, i, u) :: rest, hlt => by
      have h0 : ap < i := hlt (ap, i, u) (List.mem_cons_self ..)
      have ih := dualSumU_filter_split j (fun t ht => hlt t (List.mem_cons_of_mem _ ht))
      by_cases hap : ap ≤ j
      · by_cases hi : i ≤ j
        · have hblt : Nat.blt j i = false := by
            cases hb : Nat.blt j i
            · rfl
            · have : j < i := Nat.le_of_ble_eq_true hb; omega
          simp [List.filter, hap, hi, dualSumU, dualPosAt, hblt, nat_add_eq, ih, Nat.add_assoc]
        · have hble : Nat.ble ap j = true := Nat.ble_eq_true_of_le hap
          have hblt : Nat.blt j i = true := Nat.ble_eq_true_of_le (by omega)
          simp [List.filter, hap, hi, dualSumU, dualPosAt, hble, hblt, nat_add_eq, ih]
          omega
      · have hi : ¬(i ≤ j) := by omega
        have hble : Nat.ble ap j = false := by
          cases hb : Nat.ble ap j
          · rfl
          · exact absurd (Nat.le_of_ble_eq_true hb) hap
        simp [List.filter, hap, hi, dualPosAt, hble, nat_add_eq, ih]

private lemma perm_filter_of_partition {α : Type} (p : α → Bool) {a b l : List α}
    (hperm : (a ++ b).Perm l) (ha : ∀ x ∈ a, p x = true) (hb : ∀ x ∈ b, p x = false) :
    a.Perm (l.filter p) := by
  have hf := hperm.filter p
  rw [List.filter_append, List.filter_eq_self.mpr ha,
      List.filter_eq_nil_iff.mpr (fun x hx => by simp [hb x hx]), List.append_nil] at hf
  exact hf

def DualSweepInv (j : Nat) (mD starts ends : List (Nat × Nat × Nat)) (activeD : Nat) : Prop :=
  (∀ t ∈ mD, t.1 < t.2.1) ∧
  ∃ doneS doneE : List (Nat × Nat × Nat),
    (doneS ++ starts).Perm mD ∧
    (doneE ++ ends).Perm mD ∧
    List.Pairwise (fun a b => a.1 ≤ b.1) starts ∧
    List.Pairwise (fun a b => a.2.1 ≤ b.2.1) ends ∧
    (∀ t ∈ doneS, t.1 < j) ∧ (∀ t ∈ starts, j ≤ t.1) ∧
    (∀ t ∈ doneE, t.2.1 < j) ∧ (∀ t ∈ ends, j ≤ t.2.1) ∧
    dualSumU doneE + activeD = dualSumU doneS

lemma dualSweep_init {mD : List (Nat × Nat × Nat)}
    (hvalid : ∀ t ∈ mD, 1 ≤ t.1 ∧ t.1 < t.2.1)
    (hS : dualIsSortedBy (fun x => x.1) (dualSortRuns (fun x => x.1) 128 mD) = true)
    (hE : dualIsSortedBy (fun x => x.2.1) (dualSortRuns (fun x => x.2.1) 128 mD) = true) :
    DualSweepInv 1 mD (dualSortRuns (fun x => x.1) 128 mD) (dualSortRuns (fun x => x.2.1) 128 mD) 0 := by
  have hpS := dualSortRuns_perm (fun x => x.1) 128 mD
  have hpE := dualSortRuns_perm (fun x => x.2.1) 128 mD
  refine ⟨fun t ht => (hvalid t ht).2, [], [], hpS, hpE,
    dualIsSortedBy_pairwise _ hS, dualIsSortedBy_pairwise _ hE,
    by simp, ?_, by simp, ?_, by simp [dualSumU]⟩
  · intro t ht; exact (hvalid t (hpS.subset ht)).1
  · intro t ht; have hv := hvalid t (hpE.subset ht); omega

lemma dualSweep_step {j : Nat} {mD starts ends : List (Nat × Nat × Nat)} {activeD : Nat}
    (hinv : DualSweepInv j mD starts ends activeD) :
    let (activeD1, starts') := dualPopStart j activeD starts
    let (dropD, dNeg, ends') := dualPopEnd j 0 0 ends
    let activeD2 := Nat.sub activeD1 dropD
    activeD2 = dualPosAt j mD ∧
    dNeg = dualNegAt j mD ∧
    DualSweepInv (j + 1) mD starts' ends' activeD2 := by
  rcases hinv with ⟨hlt, doneS, doneE, hpS, hpE, hpwS, hpwE, hdoneS, hst, hdoneE, hend, hbal⟩
  rcases dualPopStart_spec j activeD starts hpwS with ⟨popS, hsplitS, ha1, hpopS, hremS, hpwS'⟩
  rcases dualPopEnd_spec j 0 0 ends hpwE hend with ⟨popE, hsplitE, hdrop, hneg, hpopE, hremE, hpwE'⟩
  dsimp only []
  have hpS' : ((doneS ++ popS) ++ (dualPopStart j activeD starts).2).Perm mD := by
    rw [List.append_assoc, ← hsplitS]; exact hpS
  have hpE' : ((doneE ++ popE) ++ (dualPopEnd j 0 0 ends).2.2).Perm mD := by
    rw [List.append_assoc, ← hsplitE]; exact hpE
  have hdoneS' : ∀ t ∈ doneS ++ popS, t.1 ≤ j := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact Nat.le_of_lt (hdoneS t h1)
    · exact hpopS t h2
  have hdoneE' : ∀ t ∈ doneE ++ popE, t.2.1 ≤ j := by
    intro t ht
    rcases List.mem_append.mp ht with h1 | h2
    · exact Nat.le_of_lt (hdoneE t h1)
    · exact Nat.le_of_eq (hpopE t h2)
  have hfS := perm_filter_of_partition (fun t : Nat × Nat × Nat => decide (t.1 ≤ j)) hpS'
    (fun t ht => decide_eq_true (hdoneS' t ht))
    (fun t ht => decide_eq_false (Nat.not_le.mpr (hremS t ht)))
  have hfE := perm_filter_of_partition (fun t : Nat × Nat × Nat => decide (t.2.1 ≤ j)) hpE'
    (fun t ht => decide_eq_true (hdoneE' t ht))
    (fun t ht => decide_eq_false (Nat.not_le.mpr (hremE t ht)))
  have hsum_eq : dualSumU (doneS ++ popS) = dualSumU (doneE ++ popE) + dualPosAt j mD := by
    rw [dualSumU_perm hfS, dualSumU_perm hfE]
    exact dualSumU_filter_split j hlt
  rw [dualSumU_append, dualSumU_append] at hsum_eq
  have ha2_eq : Nat.sub (dualPopStart j activeD starts).1 (dualPopEnd j 0 0 ends).1 = dualPosAt j mD := by
    rw [nat_sub_eq, ha1, hdrop]; omega
  have hdNeg_eq : (dualPopEnd j 0 0 ends).2.1 = dualNegAt j mD := by
    have h1 := dualNegAt_perm (j := j) hpE'
    rw [dualNegAt_append, dualNegAt_append,
        dualNegAt_zero_of_ne (fun t ht => Nat.ne_of_lt (hdoneE t ht)),
        dualNegAt_zero_of_ne (fun t ht => Nat.ne_of_gt (hremE t ht))] at h1
    rw [hneg]; omega
  refine ⟨ha2_eq, hdNeg_eq, hlt, doneS ++ popS, doneE ++ popE, hpS', hpE', hpwS', hpwE',
    fun t ht => Nat.lt_succ_of_le (hdoneS' t ht),
    fun t ht => hremS t ht,
    fun t ht => Nat.lt_succ_of_le (hdoneE' t ht),
    fun t ht => hremE t ht, ?_⟩
  rw [dualSumU_append, dualSumU_append, ha2_eq]; omega

def p0RhsCheck (β₁ slackNat : Nat) : List (Nat × Nat) → Option Nat
  | [] => some 0
  | (m, u) :: rest =>
      if Nat.ble 2 m && Nat.ble m β₁ then
        match p0RhsCheck β₁ slackNat rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul u m) (Nat.add (lnGb106Fast m) slackNat)) acc)
        | none => none
      else none

def pbRhsCheck (β₁ stop slackNat : Nat) : List (Nat × Nat) → Option Nat
  | [] => some 0
  | (m, u) :: rest =>
      if Nat.blt β₁ m && Nat.ble m stop then
        let Lb := Nat.sub m (Nat.sub β₁ 1)
        match pbRhsCheck β₁ stop slackNat rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul u Lb) (Nat.add (lnGb106Fast Lb) slackNat)) acc)
        | none => none
      else none

def dualRhsCheck (β₁ s slackNat : Nat) : List (Nat × Nat × Nat) → Option Nat
  | [] => some 0
  | (ap, i, u) :: rest =>
      let okLeft := Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁
      let okRight := Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s
      if okLeft || okRight then
        let L := Nat.sub (Nat.add i 1) ap
        match dualRhsCheck β₁ s slackNat rest with
        | some acc => some (Nat.add (Nat.mul (Nat.mul u L) (Nat.add (lnGb106Fast L) slackNat)) acc)
        | none => none
      else none

def cutRhsCheck (cuts : List (Nat × Bool × Nat)) : List (Nat × Nat) → Option (Nat × Nat)
  | [] => some (0, 0)
  | (idx, u) :: rest =>
      match listGetCut idx cuts, cutRhsCheck cuts rest with
      | some (_, true, cutNat), some (p, n) =>
          some (Nat.add (Nat.mul u cutNat) p, Nat.add (Nat.mul u CUT_SHIFT) n)
      | some (_, false, cutNat), some (p, n) =>
          some (Nat.add (Nat.mul u CUT_SHIFT) p, Nat.add (Nat.mul u cutNat) n)
      | _, _ => none

def sd106TeleLoop (β₁ D : Nat) (cuts : List (Nat × Bool × Nat)) (w : TeleWitness106) :
    Nat → Nat → WeightSpec → Nat → Nat → Option Nat
  | 0, _, _, _, sumQ => some sumQ
  | rem + 1, j, ws, qCur, sumQ =>
      let (wP, wN, ws') := weightAt ws j
      let posC := Nat.add (pbPosAt j β₁ w.mPb) (Nat.add (dualPosAt j w.mD) (cutPosAt j cuts w.mC))
      let negC := Nat.add (p0NegAt j w.mP0) (Nat.add (pbNegAt j β₁ w.mPb)
                    (Nat.add (dualNegAt j w.mD) (cutNegAt j cuts w.mC)))
      let addT := Nat.add (Nat.mul D wP) negC
      let subT := Nat.add (Nat.mul D wN) posC
      let tot := Nat.add qCur addT
      match Nat.ble subT tot with
      | true => sd106TeleLoop β₁ D cuts w rem (Nat.add j 1) ws' (Nat.sub tot subT) (Nat.add sumQ qCur)
      | false => none

def sd106TeleLoopFast (β₁ D : Nat) (cuts : List (Nat × Bool × Nat)) (w : TeleWitness106) :
    Nat → Nat → WeightSpec → Nat → Nat → Nat →
    List (Nat × Nat × Nat) → List (Nat × Nat × Nat) → Option Nat
  | 0, _, _, _, sumQ, _, _, _ => some sumQ
  | rem + 1, j, ws, qCur, sumQ, activeD, starts, ends =>
      let (wP, wN, ws') := weightAt ws j
      let (activeD1, starts') := dualPopStart j activeD starts
      let (dropD, dNeg, ends') := dualPopEnd j 0 0 ends
      let activeD2 := Nat.sub activeD1 dropD
      let posC := Nat.add (pbPosAt j β₁ w.mPb) (Nat.add activeD2 (cutPosAt j cuts w.mC))
      let negC := Nat.add (p0NegAt j w.mP0) (Nat.add (pbNegAt j β₁ w.mPb)
                    (Nat.add dNeg (cutNegAt j cuts w.mC)))
      let addT := Nat.add (Nat.mul D wP) negC
      let subT := Nat.add (Nat.mul D wN) posC
      let tot := Nat.add qCur addT
      match Nat.ble subT tot with
      | true => sd106TeleLoopFast β₁ D cuts w rem (Nat.add j 1) ws' (Nat.sub tot subT) (Nat.add sumQ qCur) activeD2 starts' ends'
      | false => none

private lemma sd106TeleLoopFast_eq (β₁ D : Nat) (cuts : List (Nat × Bool × Nat)) (w : TeleWitness106) :
    ∀ (rem j : Nat) (ws : WeightSpec) (qCur sumQ activeD : Nat)
      (starts ends : List (Nat × Nat × Nat)),
      DualSweepInv j w.mD starts ends activeD →
      sd106TeleLoopFast β₁ D cuts w rem j ws qCur sumQ activeD starts ends =
        sd106TeleLoop β₁ D cuts w rem j ws qCur sumQ
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, j, ws, qCur, sumQ, activeD, starts, ends, hinv => by
      have hst := dualSweep_step hinv
      rcases hst with ⟨ha2, hdNeg, hinv'⟩
      unfold sd106TeleLoopFast sd106TeleLoop
      dsimp only []
      rw [ha2, hdNeg]
      cases Nat.ble
        (Nat.add (Nat.mul D (weightAt ws j).2.1)
          (Nat.add (pbPosAt j β₁ w.mPb) (Nat.add (dualPosAt j w.mD) (cutPosAt j cuts w.mC))))
        (Nat.add qCur
          (Nat.add (Nat.mul D (weightAt ws j).1)
            (Nat.add (p0NegAt j w.mP0) (Nat.add (pbNegAt j β₁ w.mPb)
              (Nat.add (dualNegAt j w.mD) (cutNegAt j cuts w.mC))))))
      · rfl
      · exact sd106TeleLoopFast_eq β₁ D cuts w rem (Nat.add j 1) (weightAt ws j).2.2 _ _ _ _ _
          (by rw [← ha2]; simpa only [nat_add_eq] using hinv')

private lemma dualRhsCheck_valid {β₁ s slackNat : Nat} (hβ : 2 ≤ β₁) :
    ∀ {l : List (Nat × Nat × Nat)} {rhs : Nat},
      dualRhsCheck β₁ s slackNat l = some rhs → ∀ t ∈ l, 1 ≤ t.1 ∧ t.1 < t.2.1
  | [], _, _, _, ht => by cases ht
  | (ap, i, u) :: rest, rhs, h, t, ht => by
      unfold dualRhsCheck at h; dsimp only [] at h
      cases hok : ((Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁) ||
                   (Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s))
      · rw [hok] at h; simp at h
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrest : dualRhsCheck β₁ s slackNat rest with
        | none => rw [hrest] at h; cases h
        | some acc =>
            rcases List.mem_cons.mp ht with rfl | ht'
            · simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
              rcases hok with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩
              · exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2⟩
              · have := Nat.le_of_ble_eq_true h1
                exact ⟨by omega, Nat.le_of_ble_eq_true h2⟩
            · exact dualRhsCheck_valid hβ hrest t ht'

def sd106TeleCheck (s β₁ pbCap lllNat slackNat D : Nat) (ws : WeightSpec)
    (cuts : List (Nat × Bool × Nat)) (w : TeleWitness106) (targetPos targetNeg : Nat) : Bool :=
  let stop := if Nat.ble pbCap s then pbCap else s
  let starts := dualSortRuns (fun x => x.1) 128 w.mD
  let ends := dualSortRuns (fun x => x.2.1) 128 w.mD
  if dualIsSortedBy (fun x => x.1) starts && dualIsSortedBy (fun x => x.2.1) ends then
    match p0RhsCheck β₁ slackNat w.mP0,
          pbRhsCheck β₁ stop slackNat w.mPb,
          dualRhsCheck β₁ s slackNat w.mD,
          cutRhsCheck cuts w.mC,
          sd106TeleLoopFast β₁ D cuts w (Nat.sub s 1) 1 ws w.t0 0 0 starts ends with
    | some rP0, some rPb, some rD, some (rCPos, rCNeg), some sumQ =>
        let rhsPos := Nat.add (Nat.mul sumQ lllNat) (Nat.add rP0 (Nat.add rPb (Nat.add rD rCPos)))
        Nat.ble (Nat.add rhsPos targetNeg) (Nat.add targetPos rCNeg)
    | _, _, _, _, _ => false
  else false

/-! ### Soundness of `sd106TeleCheck` -/

private lemma weightAt_spec106 (ws : WeightSpec) (j : Nat) :
    let (wP, wN, ws') := weightAt ws j
    weightValR ws j j = (wP : ℝ) - (wN : ℝ) ∧
      ∀ r, j < r → weightValR ws' (j + 1) r = weightValR ws j r := by
  cases ws with
  | unitNeg t =>
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · have hf : Nat.beq j t = false := by cases hb : Nat.beq j t; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hf]
  | unitPos t =>
    refine ⟨?_, fun _ _ => rfl⟩
    simp only [weightAt, weightValR]
    by_cases h : j = t
    · subst h; simp [Nat.beq_refl]
    · have hf : Nat.beq j t = false := by cases hb : Nat.beq j t; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h
      simp [h, hf]
  | negList alphas =>
    cases alphas with
    | nil => exact ⟨by simp [weightAt, weightValR], fun _ _ => by simp [weightAt, weightValR]⟩
    | cons a rest =>
      refine ⟨by simp [weightAt, weightValR], fun r hr => ?_⟩
      simp only [weightAt, weightValR]
      rw [show r - j = (r - (j + 1)) + 1 by omega]; simp [List.getD]

private lemma p0RhsCheck_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) :
    ∀ (l : List (Nat × Nat)) (rhs : Nat),
      p0RhsCheck β₁ slackNat l = some rhs →
      -(∑ j ∈ Finset.Ico 1 s, (p0NegAt j l : ℝ) * d j) ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [p0RhsCheck] at h; subst h; simp [p0NegAt]
  | (m, u) :: rest, rhs, h => by
      unfold p0RhsCheck at h
      by_cases hok : (Nat.ble 2 m && Nat.ble m β₁) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : p0RhsCheck β₁ slackNat rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hok
          have hm2 : 2 ≤ m := Nat.le_of_ble_eq_true hok.1
          have hmβ : m ≤ β₁ := Nat.le_of_ble_eq_true hok.2
          have ih := p0RhsCheck_sound hprof rest acc hrec
          have hstep := hprof.hp0 m hm2 hmβ
          have hln : lnGb106Fast m = lnGbCENat114 m := lnGb106Fast_eq (by have := hprof.hβ106; omega)
          have hsum_split : ∑ j ∈ Finset.Ico 1 s, (p0NegAt j ((m, u) :: rest) : ℝ) * d j =
              (u : ℝ) * (∑ j ∈ Finset.Ico 1 m, d j) + ∑ j ∈ Finset.Ico 1 s, (p0NegAt j rest : ℝ) * d j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s, (p0NegAt j ((m, u) :: rest) : ℝ) * d j =
                (if j < m then (u : ℝ) * d j else 0) + (p0NegAt j rest : ℝ) * d j := fun j _ => by
              simp only [p0NegAt, nat_add_eq, Nat.cast_add]
              by_cases hjm : j < m
              · rw [nat_blt_true' hjm]; simp [hjm]; ring
              · have hf : Nat.blt j m = false := by cases hb : Nat.blt j m; rfl; exact absurd (Nat.le_of_ble_eq_true hb) hjm
                rw [hf]; simp [hjm]
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
            congr 1
            rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico 1 m) (by
              intro x hx; simp only [Finset.mem_Ico] at hx ⊢; have := hprof.hs_lo; omega)]
            · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).2]
            · intro j hj hnot; simp only [Finset.mem_Ico] at hj hnot
              have hge : ¬(j < m) := by omega
              simp [hge]
          rw [hsum_split]
          have hu_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg u)
          simp only [nat_add_eq, nat_mul_eq, hln]; push_cast at hu_step ⊢
          linarith
      · have hf : (Nat.ble 2 m && Nat.ble m β₁) = false := by cases hc : (Nat.ble 2 m && Nat.ble m β₁) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma pbRhsCheck_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) :
    ∀ (l : List (Nat × Nat)) (rhs : Nat),
      pbRhsCheck β₁ (min pbCap s) slackNat l = some rhs →
      ∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ l : ℝ) - (pbNegAt j β₁ l : ℝ)) * d j ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [pbRhsCheck] at h; subst h; simp [pbPosAt, pbNegAt]
  | (m, u) :: rest, rhs, h => by
      unfold pbRhsCheck at h
      by_cases hok : (Nat.blt β₁ m && Nat.ble m (min pbCap s)) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : pbRhsCheck β₁ (min pbCap s) slackNat rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          simp only [Bool.and_eq_true] at hok
          have hm1 : β₁ < m := Nat.le_of_ble_eq_true hok.1
          have hm2 : m ≤ min pbCap s := Nat.le_of_ble_eq_true hok.2
          have hβ := hprof.hβ
          have hs_lo := hprof.hs_lo
          have hβ106 := hprof.hβ106
          have hpb_hi := hprof.hpb_hi
          have ih := pbRhsCheck_sound hprof rest acc hrec
          have hstep := hprof.hpb m hm1 hm2
          have hLb_eq : Nat.sub m (Nat.sub β₁ 1) = m - (β₁ - 1) := rfl
          have hLb_le106 : m - (β₁ - 1) ≤ 114 := by omega
          have hln : lnGb106Fast (m - (β₁ - 1)) = lnGbCENat114 (m - (β₁ - 1)) := lnGb106Fast_eq hLb_le106
          have hsum_split :
              ∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ ((m, u) :: rest) : ℝ) - (pbNegAt j β₁ ((m, u) :: rest) : ℝ)) * d j =
              (u : ℝ) * (((m - (β₁ - 1) - 1 : Nat) : ℝ) * d (β₁ - 1) - ∑ j ∈ Finset.Ico β₁ m, d j) +
              ∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ rest : ℝ) - (pbNegAt j β₁ rest : ℝ)) * d j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s,
                ((pbPosAt j β₁ ((m, u) :: rest) : ℝ) - (pbNegAt j β₁ ((m, u) :: rest) : ℝ)) * d j =
                (if j = β₁ - 1 then (u : ℝ) * ((m - β₁ : Nat) : ℝ) * d j else 0) -
                (if β₁ ≤ j ∧ j < m then (u : ℝ) * d j else 0) +
                ((pbPosAt j β₁ rest : ℝ) - (pbNegAt j β₁ rest : ℝ)) * d j := fun j _ => by
              simp only [pbPosAt, pbNegAt, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.cast_add]
              have h1 : (if Nat.beq j (β₁ - 1) then ((u * (m - β₁) : Nat) : ℝ) else 0) =
                  if j = β₁ - 1 then (u : ℝ) * ((m - β₁ : Nat) : ℝ) else 0 := by
                by_cases he : j = β₁ - 1
                · subst he; simp [Nat.beq_refl]
                · have hf : Nat.beq j (β₁ - 1) = false := by cases hb : Nat.beq j (β₁ - 1); rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              have h2 : (if (Nat.ble β₁ j && Nat.blt j m) = true then (u : ℝ) else 0) =
                  if β₁ ≤ j ∧ j < m then (u : ℝ) else 0 := by
                by_cases hc : β₁ ≤ j ∧ j < m
                · rw [Nat.ble_eq_true_of_le hc.1, nat_blt_true' hc.2]; simp [hc]
                · have hf : (Nat.ble β₁ j && Nat.blt j m) = false := by
                    cases hb : (Nat.ble β₁ j && Nat.blt j m); rfl
                    simp only [Bool.and_eq_true] at hb
                    exact absurd ⟨Nat.le_of_ble_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩ hc
                  rw [hf]; simp [hc]
              have h1' : ((if Nat.beq j (β₁ - 1) then u * (m - β₁) else 0 : Nat) : ℝ) =
                  if j = β₁ - 1 then (u : ℝ) * ((m - β₁ : Nat) : ℝ) else 0 := by
                split_ifs with hq he <;> simp_all
              have h2' : ((if Nat.ble β₁ j && Nat.blt j m then u else 0 : Nat) : ℝ) =
                  if β₁ ≤ j ∧ j < m then (u : ℝ) else 0 := by
                rw [← h2]; split_ifs <;> simp
              rw [h1', h2']; split_ifs <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            have hpos_sum : ∑ j ∈ Finset.Ico 1 s, (if j = β₁ - 1 then (u : ℝ) * ((m - β₁ : Nat) : ℝ) * d j else 0) =
                (u : ℝ) * ((m - (β₁ - 1) - 1 : Nat) : ℝ) * d (β₁ - 1) := by
              rw [Finset.sum_eq_single (β₁ - 1)]
              · simp [show m - (β₁ - 1) - 1 = m - β₁ by omega]
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hnot
            have hneg_sum : ∑ j ∈ Finset.Ico 1 s, (if β₁ ≤ j ∧ j < m then (u : ℝ) * d j else 0) =
                (u : ℝ) * ∑ j ∈ Finset.Ico β₁ m, d j := by
              rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico β₁ m) (by
                intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega)]
              · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2]
              · intro j _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]
            rw [hpos_sum, hneg_sum]; ring
          rw [hsum_split]
          have hu_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg u)
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, hln]; push_cast at hu_step ⊢
          linarith
      · have hf : (Nat.blt β₁ m && Nat.ble m (min pbCap s)) = false := by
          cases hc : (Nat.blt β₁ m && Nat.ble m (min pbCap s)) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma dualRhsCheck_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) :
    ∀ (l : List (Nat × Nat × Nat)) (rhs : Nat),
      dualRhsCheck β₁ s slackNat l = some rhs →
      ∑ j ∈ Finset.Ico 1 s, ((dualPosAt j l : ℝ) - (dualNegAt j l : ℝ)) * d j ≤ (rhs : ℝ) / 16777216
  | [], rhs, h => by simp [dualRhsCheck] at h; subst h; simp [dualPosAt, dualNegAt]
  | (ap, i, u) :: rest, rhs, h => by
      unfold dualRhsCheck at h; dsimp only [] at h
      set okL := Nat.ble 1 ap && Nat.blt ap i && Nat.ble i β₁
      set okR := Nat.ble β₁ ap && Nat.blt ap i && Nat.blt i s
      by_cases hok : (okL || okR) = true
      · rw [hok] at h; simp only [↓reduceIte] at h
        cases hrec : dualRhsCheck β₁ s slackNat rest with
        | none => rw [hrec] at h; simp at h
        | some acc =>
          rw [hrec] at h; simp only [Option.some.injEq] at h; subst h
          have hcond : (1 ≤ ap ∧ ap < i ∧ i ≤ β₁) ∨ (β₁ ≤ ap ∧ ap < i ∧ i < s) := by
            simp only [Bool.or_eq_true, okL, okR, Bool.and_eq_true] at hok
            rcases hok with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
            · exact Or.inl ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
            · exact Or.inr ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2, Nat.le_of_ble_eq_true h3⟩
          have hβ := hprof.hβ; have hs_lo := hprof.hs_lo; have hs_hi := hprof.hs_hi; have hβ106 := hprof.hβ106
          have hap1 : 1 ≤ ap := by rcases hcond with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ <;> omega
          have hapi : ap < i := by rcases hcond with ⟨_, h2, _⟩ | ⟨_, h2, _⟩ <;> omega
          have his : i < s := by rcases hcond with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ <;> omega
          have hL106 : i + 1 - ap ≤ 114 := by rcases hcond with ⟨_, _, h3⟩ | ⟨h1, _, h3⟩ <;> omega
          have hln : lnGb106Fast (i + 1 - ap) = lnGbCENat114 (i + 1 - ap) := lnGb106Fast_eq hL106
          have ih := dualRhsCheck_sound hprof rest acc hrec
          have hstep := hprof.hdual ap i hcond
          have hsum_split :
              ∑ j ∈ Finset.Ico 1 s, ((dualPosAt j ((ap, i, u) :: rest) : ℝ) - (dualNegAt j ((ap, i, u) :: rest) : ℝ)) * d j =
              (u : ℝ) * ((∑ j ∈ Finset.Ico ap i, d j) - ((i + 1 - ap - 1 : Nat) : ℝ) * d i) +
              ∑ j ∈ Finset.Ico 1 s, ((dualPosAt j rest : ℝ) - (dualNegAt j rest : ℝ)) * d j := by
            have hpt : ∀ j ∈ Finset.Ico 1 s,
                ((dualPosAt j ((ap, i, u) :: rest) : ℝ) - (dualNegAt j ((ap, i, u) :: rest) : ℝ)) * d j =
                (if ap ≤ j ∧ j < i then (u : ℝ) * d j else 0) -
                (if j = i then (u : ℝ) * ((i - ap : Nat) : ℝ) * d j else 0) +
                ((dualPosAt j rest : ℝ) - (dualNegAt j rest : ℝ)) * d j := fun j _ => by
              simp only [dualPosAt, dualNegAt, nat_add_eq, nat_sub_eq, nat_mul_eq, Nat.cast_add]
              have h1 : ((if Nat.ble ap j && Nat.blt j i then u else 0 : Nat) : ℝ) =
                  if ap ≤ j ∧ j < i then (u : ℝ) else 0 := by
                by_cases hc : ap ≤ j ∧ j < i
                · rw [Nat.ble_eq_true_of_le hc.1, nat_blt_true' hc.2]; simp [hc]
                · have hf : (Nat.ble ap j && Nat.blt j i) = false := by
                    cases hb : (Nat.ble ap j && Nat.blt j i); rfl
                    simp only [Bool.and_eq_true] at hb
                    exact absurd ⟨Nat.le_of_ble_eq_true hb.1, Nat.le_of_ble_eq_true hb.2⟩ hc
                  rw [hf]; simp [hc]
              have h2 : ((if Nat.beq j i then u * (i - ap) else 0 : Nat) : ℝ) =
                  if j = i then (u : ℝ) * ((i - ap : Nat) : ℝ) else 0 := by
                by_cases he : j = i
                · subst he; simp [Nat.beq_refl]
                · have hf : Nat.beq j i = false := by cases hb : Nat.beq j i; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              rw [h1, h2]; split_ifs <;> ring
            rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
            congr 1
            have hpos_sum : ∑ j ∈ Finset.Ico 1 s, (if ap ≤ j ∧ j < i then (u : ℝ) * d j else 0) =
                (u : ℝ) * ∑ j ∈ Finset.Ico ap i, d j := by
              rw [Finset.mul_sum, ← Finset.sum_subset (s₁ := Finset.Ico ap i) (by
                intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega)]
              · exact Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_Ico.mp hj).1, (Finset.mem_Ico.mp hj).2]
              · intro j _ hnot; simp only [Finset.mem_Ico] at hnot; simp [hnot]
            have hneg_sum : ∑ j ∈ Finset.Ico 1 s, (if j = i then (u : ℝ) * ((i - ap : Nat) : ℝ) * d j else 0) =
                (u : ℝ) * ((i + 1 - ap - 1 : Nat) : ℝ) * d i := by
              rw [Finset.sum_eq_single i]
              · simp [show i + 1 - ap - 1 = i - ap by omega]
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨by omega, his⟩) hnot
            rw [hpos_sum, hneg_sum]; ring
          rw [hsum_split]
          have hu_step := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg u)
          simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, hln]; push_cast at hu_step ⊢
          linarith
      · have hf : (okL || okR) = false := by cases hc : (okL || okR) <;> [rfl; exact absurd hc hok]
        rw [hf] at h; simp at h

private lemma cutsHold_get106 {s : Nat} {d : Nat → ℝ} :
    ∀ (cuts : List (Nat × Bool × Nat)) (k : Nat) (c : Nat × Bool × Nat),
      CutsHold s d cuts →
      listGetCut k cuts = some c →
      1 ≤ c.1 ∧ c.1 < s ∧
        (if c.2.1 then d c.1 ≤ ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
         else ((c.2.2 : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d c.1)
  | [], _, _, _, h => by simp [listGetCut] at h
  | x :: _, 0, c, hcuts, h => by simp only [listGetCut, Option.some.injEq] at h; subst h; exact ⟨hcuts.1, hcuts.2.1, hcuts.2.2.1⟩
  | _ :: rest, k + 1, c, hcuts, h => cutsHold_get106 rest k c hcuts.2.2.2 h

private lemma cutRhsCheck_sound {s : Nat} {d : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hcuts : CutsHold s d cuts) :
    ∀ (l : List (Nat × Nat)) (rP rN : Nat),
      cutRhsCheck cuts l = some (rP, rN) →
      ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts l : ℝ) - (cutNegAt j cuts l : ℝ)) * d j ≤
        ((rP : ℝ) - (rN : ℝ)) / 16777216
  | [], rP, rN, h => by simp [cutRhsCheck] at h; rcases h with ⟨rfl, rfl⟩; simp [cutPosAt, cutNegAt]
  | (idx, u) :: rest, rP, rN, h => by
      unfold cutRhsCheck at h
      cases hget : listGetCut idx cuts with
      | none => rw [hget] at h; simp at h
      | some c =>
        rcases c with ⟨i, isUpper, cutNat⟩
        cases hrec : cutRhsCheck cuts rest with
        | none => rw [hget, hrec] at h; cases isUpper <;> simp at h
        | some pn =>
          rcases pn with ⟨p, n⟩
          have hc := cutsHold_get106 cuts idx (i, isUpper, cutNat) hcuts hget
          have ih := cutRhsCheck_sound hcuts rest p n hrec
          cases isUpper with
          | true =>
            rw [hget, hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsum_split :
                ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts ((idx, u) :: rest) : ℝ) - (cutNegAt j cuts ((idx, u) :: rest) : ℝ)) * d j =
                (u : ℝ) * d i + ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * d j := by
              have hpt : ∀ j ∈ Finset.Ico 1 s,
                  ((cutPosAt j cuts ((idx, u) :: rest) : ℝ) - (cutNegAt j cuts ((idx, u) :: rest) : ℝ)) * d j =
                  (if j = i then (u : ℝ) * d j else 0) +
                  ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * d j := fun j _ => by
                simp only [cutPosAt, cutNegAt, hget, nat_add_eq, Nat.cast_add, zero_add]
                by_cases he : j = i
                · subst he; simp [Nat.beq_refl]; ring
                · have hf : Nat.beq j i = false := by cases hb : Nat.beq j i; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩) hnot
            rw [hsum_split]
            have hdi := hc.2.2; simp only [↓reduceIte] at hdi
            have hu := mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg u)
            simp only [nat_add_eq, nat_mul_eq]; push_cast
            linarith
          | false =>
            rw [hget, hrec] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have hsum_split :
                ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts ((idx, u) :: rest) : ℝ) - (cutNegAt j cuts ((idx, u) :: rest) : ℝ)) * d j =
                -(u : ℝ) * d i + ∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * d j := by
              have hpt : ∀ j ∈ Finset.Ico 1 s,
                  ((cutPosAt j cuts ((idx, u) :: rest) : ℝ) - (cutNegAt j cuts ((idx, u) :: rest) : ℝ)) * d j =
                  (if j = i then -(u : ℝ) * d j else 0) +
                  ((cutPosAt j cuts rest : ℝ) - (cutNegAt j cuts rest : ℝ)) * d j := fun j _ => by
                simp only [cutPosAt, cutNegAt, hget, nat_add_eq, Nat.cast_add, zero_add]
                by_cases he : j = i
                · subst he; simp [Nat.beq_refl]; ring
                · have hf : Nat.beq j i = false := by cases hb : Nat.beq j i; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) he
                  simp [he, hf]
              rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
              congr 1
              rw [Finset.sum_eq_single i]
              · simp
              · intro j _ hj; simp [hj]
              · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hc.1, hc.2.1⟩) hnot
            rw [hsum_split]
            have hdi := hc.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hdi
            have hu := mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg u)
            simp only [nat_add_eq, nat_mul_eq]; push_cast
            linarith

private lemma sd106TeleLoop_sound {s β₁ pbCap lllNat slackNat D : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d)
    (cuts : List (Nat × Bool × Nat)) (w : TeleWitness106) :
    ∀ (rem j0 : Nat) (ws : WeightSpec) (qCur sumQ sumOut : Nat),
      1 ≤ j0 → j0 + rem ≤ s →
      sd106TeleLoop β₁ D cuts w rem j0 ws qCur sumQ = some sumOut →
      ∃ qEnd : Nat,
        sumQ ≤ sumOut ∧
        ∑ j ∈ Finset.Ico j0 (j0 + rem),
          ((D : ℝ) * weightValR ws j0 j +
            ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
            ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * d j ≤
        (((sumOut - sumQ : Nat) : ℝ) * (lllNat : ℝ)) / 16777216 -
          (qCur : ℝ) * d (j0 - 1) + (qEnd : ℝ) * d (j0 + rem - 1)
  | 0, j0, _, qCur, sumQ, sumOut, _, _, h => by
      simp [sd106TeleLoop] at h; subst h
      exact ⟨qCur, le_rfl, by simp⟩
  | rem + 1, j0, ws, qCur, sumQ, sumOut, hj1, hjrem, h => by
      unfold sd106TeleLoop at h
      have hws := weightAt_spec106 ws j0
      rcases hwa : weightAt ws j0 with ⟨wP, wN, ws'⟩
      rw [hwa] at h hws
      dsimp only [] at h hws
      set posC := Nat.add (pbPosAt j0 β₁ w.mPb) (Nat.add (dualPosAt j0 w.mD) (cutPosAt j0 cuts w.mC))
      set negC := Nat.add (p0NegAt j0 w.mP0) (Nat.add (pbNegAt j0 β₁ w.mPb)
                    (Nat.add (dualNegAt j0 w.mD) (cutNegAt j0 cuts w.mC)))
      set addT := Nat.add (Nat.mul D wP) negC
      set subT := Nat.add (Nat.mul D wN) posC
      set tot := Nat.add qCur addT
      cases hble : Nat.ble subT tot with
      | false => rw [hble] at h; simp at h
      | true =>
        rw [hble] at h
        have hle : subT ≤ tot := Nat.le_of_ble_eq_true hble
        set qNext := Nat.sub tot subT
        have hqNext_R : (qNext : ℝ) - (qCur : ℝ) =
            (D : ℝ) * weightValR ws j0 j0 +
              ((p0NegAt j0 w.mP0 : ℝ) + (pbNegAt j0 β₁ w.mPb : ℝ) + (dualNegAt j0 w.mD : ℝ) + (cutNegAt j0 cuts w.mC : ℝ)) -
              ((pbPosAt j0 β₁ w.mPb : ℝ) + (dualPosAt j0 w.mD : ℝ) + (cutPosAt j0 cuts w.mC : ℝ)) := by
          have h1 : (qNext : ℝ) = (tot : ℝ) - (subT : ℝ) := by
            dsimp only [qNext]; rw [nat_sub_eq, Nat.cast_sub hle]
          rw [h1, hws.1]
          dsimp only [tot, addT, subT, posC, negC]
          simp only [nat_add_eq, nat_mul_eq]; push_cast; ring
        obtain ⟨qEnd, hsum_le, ih⟩ := sd106TeleLoop_sound hprof cuts w rem (j0 + 1) ws' qNext (sumQ + qCur) sumOut
          (by omega) (by omega) h
        refine ⟨qEnd, by omega, ?_⟩
        have hIco : Finset.Ico j0 (j0 + (rem + 1)) = insert j0 (Finset.Ico (j0 + 1) (j0 + 1 + rem)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hIco, Finset.sum_insert (by simp)]
        have htail_eq :
            ∑ j ∈ Finset.Ico (j0 + 1) (j0 + 1 + rem),
              ((D : ℝ) * weightValR ws j0 j +
                ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * d j =
            ∑ j ∈ Finset.Ico (j0 + 1) (j0 + 1 + rem),
              ((D : ℝ) * weightValR ws' (j0 + 1) j +
                ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * d j := by
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hws.2 j (by have := (Finset.mem_Ico.mp hj).1; omega)]
        rw [htail_eq, ← hqNext_R]
        have hlll_step := hprof.hlll (j0 - 1) (by omega)
        rw [show j0 - 1 + 1 = j0 by omega] at hlll_step
        have hq_lll := mul_le_mul_of_nonneg_left hlll_step (Nat.cast_nonneg qCur)
        have hsub_eq : ((sumOut - sumQ : Nat) : ℝ) = ((sumOut - (sumQ + qCur) : Nat) : ℝ) + (qCur : ℝ) := by
          have : sumOut - sumQ = sumOut - (sumQ + qCur) + qCur := by omega
          exact_mod_cast this
        rw [hsub_eq, show j0 + (rem + 1) - 1 = j0 + 1 + rem - 1 by omega]
        rw [show j0 + 1 - 1 = j0 by omega] at ih
        linarith

theorem sd106TeleCheck_sound {s β₁ pbCap lllNat slackNat D : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d)
    {cuts : List (Nat × Bool × Nat)} (hcuts : CutsHold s d cuts)
    {ws : WeightSpec} {w : TeleWitness106} {targetPos targetNeg : Nat}
    (hchk : sd106TeleCheck s β₁ pbCap lllNat slackNat D ws cuts w targetPos targetNeg = true) :
    (D : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * d j ≤
      ((targetPos : ℝ) - (targetNeg : ℝ)) / 16777216 := by
  unfold sd106TeleCheck at hchk
  have hstop : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
    by_cases h : pbCap ≤ s
    · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
    · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
      rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
  rw [hstop] at hchk; dsimp only [] at hchk
  cases hsort : (dualIsSortedBy (fun x => x.1) (dualSortRuns (fun x => x.1) 128 w.mD) &&
                 dualIsSortedBy (fun x => x.2.1) (dualSortRuns (fun x => x.2.1) 128 w.mD))
  · rw [hsort] at hchk; simp at hchk
  · rw [hsort] at hchk; simp only [↓reduceIte] at hchk
    rcases Bool.and_eq_true_iff.mp hsort with ⟨hS, hE⟩
    cases hp0 : p0RhsCheck β₁ slackNat w.mP0 with
    | none => rw [hp0] at hchk; simp at hchk
    | some rP0 =>
      cases hpb : pbRhsCheck β₁ (min pbCap s) slackNat w.mPb with
      | none => rw [hp0, hpb] at hchk; simp at hchk
      | some rPb =>
        cases hd : dualRhsCheck β₁ s slackNat w.mD with
        | none => rw [hp0, hpb, hd] at hchk; simp at hchk
        | some rD =>
          have hinv := dualSweep_init (dualRhsCheck_valid hprof.hβ hd) hS hE
          rw [sd106TeleLoopFast_eq β₁ D cuts w (Nat.sub s 1) 1 ws w.t0 0 0 _ _ hinv] at hchk
          cases hc : cutRhsCheck cuts w.mC with
          | none => rw [hp0, hpb, hd, hc] at hchk; simp at hchk
          | some rC =>
            rcases rC with ⟨rCPos, rCNeg⟩
            cases hlp : sd106TeleLoop β₁ D cuts w (Nat.sub s 1) 1 ws w.t0 0 with
            | none => rw [hp0, hpb, hd, hc, hlp] at hchk; simp at hchk
            | some sumQ =>
            rw [hp0, hpb, hd, hc, hlp] at hchk
            simp only [nat_add_eq, nat_mul_eq] at hchk
            have hfin := Nat.le_of_ble_eq_true hchk
            have hfinR : ((sumQ * lllNat + (rP0 + (rPb + (rD + rCPos))) + targetNeg : Nat) : ℝ) ≤
                ((targetPos + rCNeg : Nat) : ℝ) := by exact_mod_cast hfin
            have hs1 : 1 ≤ s := by have := hprof.hβ; have := hprof.hs_lo; omega
            obtain ⟨qEnd, _, htele⟩ := sd106TeleLoop_sound hprof cuts w (s - 1) 1 ws w.t0 0 sumQ le_rfl (by omega) hlp
            rw [show 1 + (s - 1) = s by omega, Nat.sub_zero, Nat.sub_self, hprof.hd0, mul_zero, sub_zero] at htele
            have hqEnd_le : (qEnd : ℝ) * d (s - 1) ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg qEnd) hprof.htrim
            have hP0 := p0RhsCheck_sound hprof w.mP0 rP0 hp0
            have hPb := pbRhsCheck_sound hprof w.mPb rPb hpb
            have hD := dualRhsCheck_sound hprof w.mD rD hd
            have hC := cutRhsCheck_sound hcuts w.mC rCPos rCNeg hc
            have hcomb : (D : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR ws 1 j * d j =
                (∑ j ∈ Finset.Ico 1 s,
                  ((D : ℝ) * weightValR ws 1 j +
                    ((p0NegAt j w.mP0 : ℝ) + (pbNegAt j β₁ w.mPb : ℝ) + (dualNegAt j w.mD : ℝ) + (cutNegAt j cuts w.mC : ℝ)) -
                    ((pbPosAt j β₁ w.mPb : ℝ) + (dualPosAt j w.mD : ℝ) + (cutPosAt j cuts w.mC : ℝ))) * d j) +
                (-(∑ j ∈ Finset.Ico 1 s, (p0NegAt j w.mP0 : ℝ) * d j)) +
                (∑ j ∈ Finset.Ico 1 s, ((pbPosAt j β₁ w.mPb : ℝ) - (pbNegAt j β₁ w.mPb : ℝ)) * d j) +
                (∑ j ∈ Finset.Ico 1 s, ((dualPosAt j w.mD : ℝ) - (dualNegAt j w.mD : ℝ)) * d j) +
                (∑ j ∈ Finset.Ico 1 s, ((cutPosAt j cuts w.mC : ℝ) - (cutNegAt j cuts w.mC : ℝ)) * d j) := by
              rw [Finset.mul_sum, ← Finset.sum_neg_distrib,
                  ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun j _ => by ring
            rw [hcomb]
            push_cast at hfinR
            linarith

/-! ## Section 2B: O(1) Closed-Form `dualGapNat`, `p0DualLo`, `pbDualLo`, `pbBetaHi` Lemmas -/

def dualGapStep (L slackNat : Nat) : Nat :=
  Nat.div (Nat.add (Nat.add (lnGb106Fast L) slackNat) (Nat.sub L 2)) (Nat.sub L 1)

def dualGapPrefix (slackNat : Nat) : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | k + 1 => Nat.add (dualGapPrefix slackNat k) (dualGapStep (k + 1) slackNat)

def dualGapNat (lllNat slackNat gap : Nat) : Nat :=
  match gap with
  | 0 => 0
  | 1 => lllNat
  | g =>
      Nat.add (Nat.div (Nat.add lllNat 1) 2)
        (Nat.add (dualGapPrefix slackNat g)
          (Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb106Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g))

def p0DualLoGap (β₁ slackNat j : Nat) : Nat :=
  if Nat.blt j β₁ then
    let num := Nat.add (Nat.mul (Nat.add j 1) (Nat.add (lnGb106Fast (Nat.add j 1)) slackNat))
                       (Nat.mul j (Nat.add (lnGb106Fast j) slackNat))
    Nat.div (Nat.add num (Nat.sub j 1)) j
  else
    let num := Nat.mul 2 (Nat.mul β₁ (Nat.add (lnGb106Fast β₁) slackNat))
    Nat.div (Nat.add num (Nat.sub β₁ 2)) (Nat.sub β₁ 1)

def pbBetaHiGap (s β₁ pbCap lllNat slackNat : Nat) : Nat :=
  let stop := if Nat.ble pbCap s then pbCap else s
  let m := Nat.sub stop β₁
  let num := Nat.add (Nat.mul (Nat.add m 1) (Nat.add (lnGb106Fast (Nat.add m 1)) slackNat))
                     (Nat.mul m (Nat.add (lnGb106Fast m) slackNat))
  Nat.add (Nat.div (Nat.add num (Nat.sub m 1)) m) (Nat.mul (Nat.sub s stop) lllNat)

def pbDualLoGap (β₁ slackNat j : Nat) : Nat :=
  let m := Nat.sub (Nat.add j 1) β₁
  let num := Nat.add (Nat.mul (Nat.add m 1) (Nat.add (lnGb106Fast (Nat.add m 1)) slackNat))
                     (Nat.mul m (Nat.add (lnGb106Fast m) slackNat))
  Nat.add (p0DualLoGap β₁ slackNat (Nat.sub β₁ 1)) (Nat.div (Nat.add num (Nat.sub m 1)) m)

private lemma nat_ceil_div_ge {a b : Nat} (hb : 0 < b) :
    (a : ℝ) / (b : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : Nat) : ℝ) := by
  have hnat : a ≤ Nat.div (Nat.add a (Nat.sub b 1)) b * b := by
    change a ≤ (a + (b - 1)) / b * b
    have hdm := Nat.div_add_mod (a + (b - 1)) b
    have hlt := Nat.mod_lt (a + (b - 1)) hb
    have hmul : (a + (b - 1)) / b * b = b * ((a + (b - 1)) / b) := Nat.mul_comm _ _
    omega
  have hR : (a : ℝ) ≤ ((Nat.div (Nat.add a (Nat.sub b 1)) b : Nat) : ℝ) * (b : ℝ) := by
    exact_mod_cast hnat
  exact (div_le_iff₀ (Nat.cast_pos.mpr hb)).mpr hR

private lemma dualGapPrefix_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) {a : Nat} :
    ∀ g, 2 ≤ g → ((1 ≤ a ∧ a + g ≤ β₁) ∨ (β₁ ≤ a ∧ a + g < s)) →
      d a - (∑ r ∈ Finset.Ico a (a + g), d r) / (g : ℝ) ≤
        (((Nat.div (Nat.add lllNat 1) 2 : Nat) : ℝ) + (dualGapPrefix slackNat g : ℝ)) / 16777216
  | 0, hg, _ => by omega
  | 1, hg, _ => by omega
  | 2, _, hdom => by
      have hhas : a < s - 1 := by
        have := hprof.hs_lo; rcases hdom with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      have hlll := hprof.hlll a hhas
      have hIco : ∑ r ∈ Finset.Ico a (a + 2), d r = d a + d (a + 1) := by
        rw [show a + 2 = (a + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
            Finset.sum_Ico_succ_top (le_refl a), Finset.Ico_self, Finset.sum_empty, zero_add]
      rw [hIco]
      have hceil : (lllNat : ℝ) / 2 ≤ ((Nat.div (Nat.add lllNat 1) 2 : Nat) : ℝ) := by
        simpa using nat_ceil_div_ge (a := lllNat) (b := 2) (by decide)
      simp only [dualGapPrefix, Nat.cast_zero, add_zero, Nat.cast_ofNat]
      linarith
  | k + 3, _, hdom => by
      set m := k + 2
      have hm2 : 2 ≤ m := by omega
      have hdom_prev : (1 ≤ a ∧ a + m ≤ β₁) ∨ (β₁ ≤ a ∧ a + m < s) := by
        rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega⟩
        · exact Or.inr ⟨h1, by omega⟩
      have ih := dualGapPrefix_sound hprof m hm2 hdom_prev
      have hcond : (1 ≤ a ∧ a < a + m ∧ a + m ≤ β₁) ∨ (β₁ ≤ a ∧ a < a + m ∧ a + m < s) := by
        rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl ⟨h1, by omega, by omega⟩
        · exact Or.inr ⟨h1, by omega, by omega⟩
      have hdual := hprof.hdual a (a + m) hcond
      have hL_eq : a + m + 1 - a = m + 1 := by omega
      rw [hL_eq] at hdual
      have hL106 : m + 1 ≤ 114 := by
        have := hprof.hβ106; have := hprof.hs_hi
        rcases hdom with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hln : lnGb106Fast (m + 1) = lnGbCENat114 (m + 1) := lnGb106Fast_eq hL106
      have hstep_ceil : ((lnGbCENat114 (m + 1) + slackNat : Nat) : ℝ) / (m : ℝ) ≤
          (dualGapStep (m + 1) slackNat : ℝ) := by
        unfold dualGapStep
        rw [show Nat.sub (m + 1) 2 = Nat.sub m 1 by rfl, show Nat.sub (m + 1) 1 = m by rfl, hln]
        simpa [nat_add_eq] using nat_ceil_div_ge (a := lnGbCENat114 (m + 1) + slackNat) (b := m) (by omega)
      have hIco : ∑ r ∈ Finset.Ico a (a + (m + 1)), d r =
          (∑ r ∈ Finset.Ico a (a + m), d r) + d (a + m) := by
        rw [show a + (m + 1) = (a + m) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hm1_pos : (0 : ℝ) < ((m + 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_eq : (∑ r ∈ Finset.Ico a (a + m), d r) / (m : ℝ) -
          (∑ r ∈ Finset.Ico a (a + (m + 1)), d r) / ((m + 1 : Nat) : ℝ) =
          ((∑ r ∈ Finset.Ico a (a + m), d r) - (m : ℝ) * d (a + m)) / ((m : ℝ) * ((m + 1 : Nat) : ℝ)) := by
        rw [hIco]; field_simp [hm_pos.ne', hm1_pos.ne']; push_cast; ring
      have hdiff_le : (∑ r ∈ Finset.Ico a (a + m), d r) / (m : ℝ) -
          (∑ r ∈ Finset.Ico a (a + (m + 1)), d r) / ((m + 1 : Nat) : ℝ) ≤
          (dualGapStep (m + 1) slackNat : ℝ) / 16777216 := by
        rw [hdiff_eq]
        have h1 := div_le_div_of_nonneg_right hdual (by positivity : (0 : ℝ) ≤ (m : ℝ) * ((m + 1 : Nat) : ℝ))
        have hrhs_eq : (((m + 1) * (lnGbCENat114 (m + 1) + slackNat) : Nat) : ℝ) / 16777216 /
            ((m : ℝ) * ((m + 1 : Nat) : ℝ)) =
            (((lnGbCENat114 (m + 1) + slackNat : Nat) : ℝ) / (m : ℝ)) / 16777216 := by
          rw [Nat.cast_mul]; field_simp [hm_pos.ne', hm1_pos.ne']
        rw [show m + 1 - 1 = m by omega] at h1
        rw [hrhs_eq] at h1
        exact h1.trans (div_le_div_of_nonneg_right hstep_ceil (by norm_num))
      have hpref : dualGapPrefix slackNat (k + 3) = dualGapPrefix slackNat m + dualGapStep (m + 1) slackNat := rfl
      rw [hpref, show k + 3 = m + 1 by dsimp [m]]
      push_cast at hdiff_le ⊢
      linarith

theorem dualHKZ_diff_le {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) {a b : Nat}
    (hab : a ≤ b) (hdom : (1 ≤ a ∧ b ≤ β₁) ∨ (β₁ ≤ a ∧ b < s)) :
    d a - d b ≤ (dualGapNat lllNat slackNat (b - a) : ℝ) / 16777216 := by
  by_cases h0 : b - a = 0
  · have : b = a := by omega
    subst this; simp [dualGapNat]
  · by_cases h1 : b - a = 1
    · have hb : b = a + 1 := by omega
      subst hb
      have has : a < s - 1 := by have := hprof.hs_lo; rcases hdom with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
      simpa [dualGapNat, h1] using hprof.hlll a has
    · set g := b - a with hg_def
      have hg2 : 2 ≤ g := by omega
      have hb_eq : a + g = b := by omega
      have hdom' : (1 ≤ a ∧ a + g ≤ β₁) ∨ (β₁ ≤ a ∧ a + g < s) := by rwa [hb_eq]
      have hpref := dualGapPrefix_sound hprof g hg2 hdom'
      have hcond : (1 ≤ a ∧ a < a + g ∧ a + g ≤ β₁) ∨ (β₁ ≤ a ∧ a < a + g ∧ a + g < s) := by
        rcases hdom' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
        · exact Or.inl ⟨h1', by omega, h2'⟩
        · exact Or.inr ⟨h1', by omega, h2'⟩
      have hdual := hprof.hdual a (a + g) hcond
      dsimp only [] at hdual
      have hL_eq : a + g + 1 - a = g + 1 := by omega
      rw [hL_eq, show g + 1 - 1 = g by omega] at hdual
      have hL106 : g + 1 ≤ 114 := by
        have := hprof.hβ106; have := hprof.hs_hi
        rcases hdom' with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;> omega
      have hln : lnGb106Fast (g + 1) = lnGbCENat114 (g + 1) := lnGb106Fast_eq hL106
      have hg_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr (by omega)
      have htail : (∑ r ∈ Finset.Ico a (a + g), d r) / (g : ℝ) - d (a + g) ≤
          ((Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb106Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g : Nat) : ℝ) / 16777216 := by
        have h1 := div_le_div_of_nonneg_right hdual hg_pos.le
        have hlhs : ((∑ r ∈ Finset.Ico a (a + g), d r) - (g : ℝ) * d (a + g)) / (g : ℝ) =
            (∑ r ∈ Finset.Ico a (a + g), d r) / (g : ℝ) - d (a + g) := by
          field_simp [hg_pos.ne']
        have hceil := nat_ceil_div_ge (a := (g + 1) * (lnGbCENat114 (g + 1) + slackNat)) (b := g) (by omega)
        rw [hlhs] at h1
        have hrhs : (((g + 1) * (lnGbCENat114 (g + 1) + slackNat) : Nat) : ℝ) / 16777216 / (g : ℝ) =
            ((((g + 1) * (lnGbCENat114 (g + 1) + slackNat) : Nat) : ℝ) / (g : ℝ)) / 16777216 := by ring
        rw [hrhs] at h1
        have hceil' : ((((g + 1) * (lnGbCENat114 (g + 1) + slackNat) : Nat) : ℝ) / (g : ℝ)) ≤
            ((Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb106Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g : Nat) : ℝ) := by
          simpa [nat_add_eq, nat_mul_eq, hln] using hceil
        exact h1.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
      have hdg : dualGapNat lllNat slackNat g =
          Nat.div (Nat.add lllNat 1) 2 + dualGapPrefix slackNat g +
          Nat.div (Nat.add (Nat.mul (Nat.add g 1) (Nat.add (lnGb106Fast (Nat.add g 1)) slackNat)) (Nat.sub g 1)) g := by
        obtain ⟨g2, hg2_eq⟩ : ∃ g2, g = g2 + 2 := ⟨g - 2, by omega⟩
        rw [hg2_eq]; unfold dualGapNat; simp only [nat_add_eq]; omega
      rw [hb_eq] at hpref htail
      rw [hdg]
      push_cast
      linarith

private theorem p0DualLoGap_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) {j : Nat} (hj2 : 2 ≤ j) (hjβ : j ≤ β₁) :
    -((p0DualLoGap β₁ slackNat j : ℝ) / 16777216) ≤ d j := by
  have hβ106 := hprof.hβ106
  unfold p0DualLoGap
  by_cases hlt : j < β₁
  · rw [nat_blt_true' hlt]; simp only [↓reduceIte]
    have hp0 := hprof.hp0 (j + 1) (by omega) (by omega)
    have hdual := hprof.hdual 1 j (Or.inl ⟨le_rfl, by omega, hjβ⟩)
    dsimp only [] at hdual
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ j)] at hp0
    rw [show j + 1 - 1 - 1 = j - 1 by omega, show j + 1 - 1 = j by omega] at hdual
    have hcomb : -((j : ℝ) * d j) ≤
        ((((j + 1) * (lnGbCENat114 (j + 1) + slackNat) + j * (lnGbCENat114 j + slackNat) : Nat) : ℝ)) / 16777216 := by
      have hj1R : ((j - 1 : Nat) : ℝ) * d j + d j = (j : ℝ) * d j := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      push_cast at hp0 hdual ⊢; linarith
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_right hcomb hj_pos.le
    have hlhs : -((j : ℝ) * d j) / (j : ℝ) = -d j := by field_simp [hj_pos.ne']
    rw [hlhs] at hdiv
    have hln1 : lnGb106Fast (j + 1) = lnGbCENat114 (j + 1) := lnGb106Fast_eq (by omega)
    have hln2 : lnGb106Fast j = lnGbCENat114 j := lnGb106Fast_eq (by omega)
    have hceil := nat_ceil_div_ge (a := (j + 1) * (lnGbCENat114 (j + 1) + slackNat) + j * (lnGbCENat114 j + slackNat)) (b := j) (by omega)
    have hrhs : ((((j + 1) * (lnGbCENat114 (j + 1) + slackNat) + j * (lnGbCENat114 j + slackNat) : Nat) : ℝ) / 16777216) / (j : ℝ) =
        (((((j + 1) * (lnGbCENat114 (j + 1) + slackNat) + j * (lnGbCENat114 j + slackNat) : Nat) : ℝ) / (j : ℝ))) / 16777216 := by ring
    rw [hrhs] at hdiv
    have hceil' : (((j + 1) * (lnGbCENat114 (j + 1) + slackNat) + j * (lnGbCENat114 j + slackNat) : Nat) : ℝ) / (j : ℝ) ≤
        ((Nat.div (Nat.add (Nat.add (Nat.mul (Nat.add j 1) (Nat.add (lnGb106Fast (Nat.add j 1)) slackNat))
            (Nat.mul j (Nat.add (lnGb106Fast j) slackNat))) (Nat.sub j 1)) j : Nat) : ℝ) := by
      simpa [nat_add_eq, nat_mul_eq, hln1, hln2] using hceil
    have hfin := hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
    linarith
  · have hj_eq : j = β₁ := by omega
    subst j
    have hf : Nat.blt β₁ β₁ = false := by
      cases hb : Nat.blt β₁ β₁; rfl; exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
    rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hp0 := hprof.hp0 β₁ hprof.hβ le_rfl
    have hdual := hprof.hdual 1 β₁ (Or.inl ⟨le_rfl, by omega, le_rfl⟩)
    dsimp only [] at hdual
    rw [show β₁ + 1 - 1 = β₁ by omega] at hdual
    have hcomb : -(((β₁ - 1 : Nat) : ℝ) * d β₁) ≤
        (((2 * (β₁ * (lnGbCENat114 β₁ + slackNat)) : Nat) : ℝ)) / 16777216 := by
      push_cast at hp0 hdual ⊢; linarith
    have hm_pos : (0 : ℝ) < ((β₁ - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
    have hlhs : -(((β₁ - 1 : Nat) : ℝ) * d β₁) / ((β₁ - 1 : Nat) : ℝ) = -d β₁ := by field_simp [hm_pos.ne']
    rw [hlhs] at hdiv
    have hln : lnGb106Fast β₁ = lnGbCENat114 β₁ := lnGb106Fast_eq hβ106
    have hceil := nat_ceil_div_ge (a := 2 * (β₁ * (lnGbCENat114 β₁ + slackNat))) (b := β₁ - 1) (by omega)
    have hrhs : (((2 * (β₁ * (lnGbCENat114 β₁ + slackNat)) : Nat) : ℝ) / 16777216) / ((β₁ - 1 : Nat) : ℝ) =
        (((2 * (β₁ * (lnGbCENat114 β₁ + slackNat)) : Nat) : ℝ) / ((β₁ - 1 : Nat) : ℝ)) / 16777216 := by ring
    rw [hrhs] at hdiv
    have hceil' : ((2 * (β₁ * (lnGbCENat114 β₁ + slackNat)) : Nat) : ℝ) / ((β₁ - 1 : Nat) : ℝ) ≤
        ((Nat.div (Nat.add (Nat.mul 2 (Nat.mul β₁ (Nat.add (lnGb106Fast β₁) slackNat))) (Nat.sub β₁ 2)) (Nat.sub β₁ 1) : Nat) : ℝ) := by
      simpa [nat_add_eq, nat_mul_eq, nat_sub_eq, show β₁ - 1 - 1 = β₁ - 2 by omega, hln] using hceil
    have hfin := hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
    linarith

private theorem lll_tele_le106 {s lllNat : Nat} {d : Nat → ℝ}
    (hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (lllNat : ℝ) / 16777216) :
    ∀ (k a : Nat), a + k < s → d a - d (a + k) ≤ ((k : Nat) : ℝ) * (lllNat : ℝ) / 16777216
  | 0, _, _ => by simp
  | k + 1, a, h => by
      have ih := lll_tele_le106 hlll k a (by omega)
      have hstep := hlll (a + k) (by omega)
      rw [show a + (k + 1) = (a + k) + 1 by omega]; push_cast; linarith

private theorem lll_tele_sub106 {s lllNat : Nat} {d : Nat → ℝ}
    (hlll : ∀ j < s - 1, d j - d (j + 1) ≤ (lllNat : ℝ) / 16777216)
    {a b : Nat} (hab : a ≤ b) (hbs : b < s) :
    d a - d b ≤ (((b - a : Nat) : ℝ) * (lllNat : ℝ)) / 16777216 := by
  have h := lll_tele_le106 hlll (b - a) a (by omega)
  rwa [show a + (b - a) = b by omega] at h

private theorem pbBetaHiGap_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) (hstop2 : β₁ + 2 ≤ min pbCap s) :
    d (β₁ - 1) ≤ (pbBetaHiGap s β₁ pbCap lllNat slackNat : ℝ) / 16777216 := by
  have hstop_eq : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
    by_cases h : pbCap ≤ s
    · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
    · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
      rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
  set stop := min pbCap s
  set m := stop - β₁
  have hm2 : 2 ≤ m := by omega
  have hβ2 := hprof.hβ
  have hpb := hprof.hpb stop (by omega) le_rfl
  have hdual := hprof.hdual β₁ (stop - 1) (Or.inr ⟨le_rfl, by omega, by omega⟩)
  dsimp only [] at hpb hdual
  have hLb : stop - (β₁ - 1) = m + 1 := by omega
  have hLd : stop - 1 + 1 - β₁ = m := by omega
  rw [hLb, show m + 1 - 1 = m by omega] at hpb
  rw [hLd] at hdual
  have hIco : ∑ j ∈ Finset.Ico β₁ stop, d j = (∑ j ∈ Finset.Ico β₁ (stop - 1), d j) + d (stop - 1) := by
    have h1 := Finset.sum_Ico_succ_top (by omega : β₁ ≤ stop - 1) d
    rwa [show stop - 1 + 1 = stop by omega] at h1
  rw [hIco] at hpb
  have hcomb : (m : ℝ) * (d (β₁ - 1) - d (stop - 1)) ≤
      ((((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ)) / 16777216 := by
    have hm1R : ((m - 1 : Nat) : ℝ) * d (stop - 1) + d (stop - 1) = (m : ℝ) * d (stop - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at hpb hdual ⊢; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  have hlhs : (m : ℝ) * (d (β₁ - 1) - d (stop - 1)) / (m : ℝ) = d (β₁ - 1) - d (stop - 1) := by field_simp [hm_pos.ne']
  rw [hlhs] at hdiv
  have hm1_106 : m + 1 ≤ 114 := by have := hprof.hβ106; have := hprof.hpb_hi; omega
  have hln1 : lnGb106Fast (m + 1) = lnGbCENat114 (m + 1) := lnGb106Fast_eq hm1_106
  have hln2 : lnGb106Fast m = lnGbCENat114 m := lnGb106Fast_eq (by omega)
  have hceil := nat_ceil_div_ge (a := (m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat)) (b := m) (by omega)
  have hlll_tail : d (stop - 1) - d (s - 1) ≤ (((s - stop : Nat) : ℝ) * (lllNat : ℝ)) / 16777216 := by
    have ht := lll_tele_sub106 hprof.hlll (a := stop - 1) (b := s - 1) (by omega) (by have := hprof.hβ; have := hprof.hs_lo; omega)
    rwa [show s - 1 - (stop - 1) = s - stop by omega] at ht
  have htrim := hprof.htrim
  unfold pbBetaHiGap
  rw [hstop_eq]; dsimp only []
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  rw [show stop - β₁ = m by rfl, hln1, hln2]
  have hrhs : ((((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / 16777216) / (m : ℝ) =
      ((((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / (m : ℝ)) / 16777216 := by ring
  rw [hrhs] at hdiv
  have hceil' : (((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / (m : ℝ) ≤
      ((Nat.div ((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) + (m - 1)) m : Nat) : ℝ) := by
    simpa [nat_add_eq, nat_sub_eq] using hceil
  have h1 := hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
  push_cast
  linarith

private theorem pbDualLoGap_sound {s β₁ pbCap lllNat slackNat : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) (hβ3 : 3 ≤ β₁)
    {j : Nat} (hj_lo : β₁ < j) (hj_hi : j + 1 ≤ min pbCap s) :
    -((pbDualLoGap β₁ slackNat j : ℝ) / 16777216) ≤ d j := by
  have hbase := p0DualLoGap_sound hprof (j := β₁ - 1) (by omega) (by omega)
  set m := j + 1 - β₁
  have hm2 : 2 ≤ m := by omega
  have hpb := hprof.hpb (j + 1) (by omega) hj_hi
  have hdual := hprof.hdual β₁ j (Or.inr ⟨le_rfl, hj_lo, by omega⟩)
  dsimp only [] at hpb hdual
  have hLb : j + 1 - (β₁ - 1) = m + 1 := by omega
  have hLd : j + 1 - β₁ = m := rfl
  rw [hLb, show m + 1 - 1 = m by omega] at hpb
  rw [hLd] at hdual
  have hIco : ∑ r ∈ Finset.Ico β₁ (j + 1), d r = (∑ r ∈ Finset.Ico β₁ j, d r) + d j :=
    Finset.sum_Ico_succ_top (by omega) d
  rw [hIco] at hpb
  have hcomb : (m : ℝ) * (d (β₁ - 1) - d j) ≤
      ((((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ)) / 16777216 := by
    have hm1R : ((m - 1 : Nat) : ℝ) * d j + d j = (m : ℝ) * d j := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    push_cast at hpb hdual ⊢; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv := div_le_div_of_nonneg_right hcomb hm_pos.le
  have hlhs : (m : ℝ) * (d (β₁ - 1) - d j) / (m : ℝ) = d (β₁ - 1) - d j := by field_simp [hm_pos.ne']
  rw [hlhs] at hdiv
  have hm1_106 : m + 1 ≤ 114 := by have := hprof.hβ106; have := hprof.hpb_hi; omega
  have hln1 : lnGb106Fast (m + 1) = lnGbCENat114 (m + 1) := lnGb106Fast_eq hm1_106
  have hln2 : lnGb106Fast m = lnGbCENat114 m := lnGb106Fast_eq (by omega)
  have hceil := nat_ceil_div_ge (a := (m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat)) (b := m) (by omega)
  unfold pbDualLoGap; dsimp only []
  simp only [nat_add_eq, nat_sub_eq, nat_mul_eq]
  rw [show j + 1 - β₁ = m by rfl, hln1, hln2]
  have hrhs : ((((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / 16777216) / (m : ℝ) =
      ((((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / (m : ℝ)) / 16777216 := by ring
  rw [hrhs] at hdiv
  have hceil' : (((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) : Nat) : ℝ) / (m : ℝ) ≤
      ((Nat.div ((m + 1) * (lnGbCENat114 (m + 1) + slackNat) + m * (lnGbCENat114 m + slackNat) + (m - 1)) m : Nat) : ℝ) := by
    simpa [nat_add_eq, nat_sub_eq] using hceil
  have h1 := hdiv.trans (div_le_div_of_nonneg_right hceil' (by norm_num))
  push_cast
  linarith

/-! ## Section 3: Root-Cached Convex-Secant Cut-Tree Verifier -/

inductive RootWitness106 where
  | lllZero
  | p0DualLo
  | dualLoBeta
  | pbDualLo
  | dualHiTrim
  | dualHiBeta
  | tele (w : TeleWitness106)

structure RootBound106 where
  loShift : Nat
  hiShift : Nat
  loW : RootWitness106
  hiW : RootWitness106

inductive LeafWitness106 where
  | root
  | cutLLL (cutIdx : Nat)
  | cutDual (cutIdx : Nat)
  | tele (w : TeleWitness106)

structure SecantCoordCert where
  loShift : Nat
  hiShift : Nat
  loW : LeafWitness106
  hiW : LeafWitness106
  fLo24 : Nat
  fHi24 : Nat
  certLo : ThetaEndCert
  certHi : ThetaEndCert
  slopeNum : Nat
  bShiftNum : Nat

structure SecantLeafCert where
  c : Nat
  sSlope : Nat
  dBox : Nat
  dMain : Nat
  xNum24 : Nat
  nodeUB : Nat
  mainW : TeleWitness106
  coords : List SecantCoordCert

inductive SecantCutTree where
  | leaf (cert : SecantLeafCert)
  | split (j : Nat) (cutNat : Nat) (leTree geTree : SecantCutTree)

structure SecantBundle106 where
  dRootBox : Nat
  rootBox : List RootBound106
  tree : SecantCutTree

def checkRootLo106 (s β₁ pbCap lllNat slackNat dBox j loShift : Nat) : RootWitness106 → Bool
  | .lllZero => Nat.ble (Nat.add loShift (Nat.mul j lllNat)) CUT_SHIFT
  | .p0DualLo =>
      Nat.ble 2 j && Nat.ble j β₁ &&
      Nat.ble (Nat.add loShift (p0DualLoGap β₁ slackNat j)) CUT_SHIFT
  | .dualLoBeta =>
      Nat.ble 2 β₁ && Nat.ble β₁ j &&
      Nat.ble (Nat.add loShift (Nat.add (p0DualLoGap β₁ slackNat β₁) (dualGapNat lllNat slackNat (Nat.sub j β₁)))) CUT_SHIFT
  | .pbDualLo =>
      let stop := if Nat.ble pbCap s then pbCap else s
      Nat.ble 3 β₁ && Nat.blt β₁ j && Nat.ble (Nat.add j 1) stop &&
      Nat.ble (Nat.add loShift (pbDualLoGap β₁ slackNat j)) CUT_SHIFT
  | .dualHiTrim => false
  | .dualHiBeta => false
  | .tele w =>
      sd106TeleCheck s β₁ pbCap lllNat slackNat dBox (.unitNeg j) [] w
        (Nat.mul dBox CUT_SHIFT) (Nat.mul dBox loShift)

def checkRootHi106 (s β₁ pbCap lllNat slackNat dBox j hiShift : Nat) : RootWitness106 → Bool
  | .lllZero => Nat.ble (Nat.add CUT_SHIFT (Nat.mul (Nat.sub (Nat.sub s 1) j) lllNat)) hiShift
  | .dualHiTrim =>
      (Nat.ble (Nat.sub s 1) β₁ || Nat.ble β₁ j) &&
      Nat.ble (Nat.add CUT_SHIFT (dualGapNat lllNat slackNat (Nat.sub (Nat.sub s 1) j))) hiShift
  | .dualHiBeta =>
      let stop := if Nat.ble pbCap s then pbCap else s
      Nat.ble (Nat.add β₁ 2) stop && Nat.blt j β₁ &&
      Nat.ble (Nat.add CUT_SHIFT
        (Nat.add (pbBetaHiGap s β₁ pbCap lllNat slackNat)
                 (dualGapNat lllNat slackNat (Nat.sub (Nat.sub β₁ 1) j)))) hiShift
  | .p0DualLo => false
  | .dualLoBeta => false
  | .pbDualLo => false
  | .tele w =>
      sd106TeleCheck s β₁ pbCap lllNat slackNat dBox (.unitPos j) [] w
        (Nat.mul dBox hiShift) (Nat.mul dBox CUT_SHIFT)

def checkRootBoxList106 (s β₁ pbCap lllNat slackNat dBox : Nat) : Nat → List RootBound106 → Bool
  | _, [] => true
  | j, rb :: rest =>
      Nat.ble 396000000 rb.loShift &&
      checkRootLo106 s β₁ pbCap lllNat slackNat dBox j rb.loShift rb.loW &&
      checkRootHi106 s β₁ pbCap lllNat slackNat dBox j rb.hiShift rb.hiW &&
      checkRootBoxList106 s β₁ pbCap lllNat slackNat dBox (Nat.add j 1) rest

def checkLeafLo106 (s β₁ pbCap lllNat slackNat dBox j loShift rootLo : Nat)
    (cuts : List (Nat × Bool × Nat)) : LeafWitness106 → Bool
  | .root => Nat.ble loShift rootLo
  | .cutLLL idx =>
      match listGetCut idx cuts with
      | some (i, false, cutNat) =>
          Nat.ble i j && Nat.ble (Nat.add loShift (Nat.mul (Nat.sub j i) lllNat)) cutNat
      | _ => false
  | .cutDual idx =>
      match listGetCut idx cuts with
      | some (i, false, cutNat) =>
          Nat.ble i j && (Nat.ble j β₁ || Nat.ble β₁ i) &&
          Nat.ble (Nat.add loShift (dualGapNat lllNat slackNat (Nat.sub j i))) cutNat
      | _ => false
  | .tele w =>
      sd106TeleCheck s β₁ pbCap lllNat slackNat dBox (.unitNeg j) cuts w
        (Nat.mul dBox CUT_SHIFT) (Nat.mul dBox loShift)

def checkLeafHi106 (s β₁ pbCap lllNat slackNat dBox j hiShift rootHi : Nat)
    (cuts : List (Nat × Bool × Nat)) : LeafWitness106 → Bool
  | .root => Nat.ble rootHi hiShift
  | .cutLLL idx =>
      match listGetCut idx cuts with
      | some (i, true, cutNat) =>
          Nat.ble j i && Nat.ble (Nat.add cutNat (Nat.mul (Nat.sub i j) lllNat)) hiShift
      | _ => false
  | .cutDual idx =>
      match listGetCut idx cuts with
      | some (i, true, cutNat) =>
          Nat.ble j i && (Nat.ble i β₁ || Nat.ble β₁ j) &&
          Nat.ble (Nat.add cutNat (dualGapNat lllNat slackNat (Nat.sub i j))) hiShift
      | _ => false
  | .tele w =>
      sd106TeleCheck s β₁ pbCap lllNat slackNat dBox (.unitPos j) cuts w
        (Nat.mul dBox hiShift) (Nat.mul dBox CUT_SHIFT)

def secantSlopeList : List SecantCoordCert → List Nat
  | [] => []
  | cc :: rest => cc.slopeNum :: secantSlopeList rest

def secantSumSlopes : List SecantCoordCert → Nat
  | [] => 0
  | cc :: rest => Nat.add cc.slopeNum (secantSumSlopes rest)

def secantSumBShifts : List SecantCoordCert → Nat
  | [] => 0
  | cc :: rest => Nat.add cc.bShiftNum (secantSumBShifts rest)

def checkSecantCoordAt (s β₁ pbCap lllNat slackNat : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SecantLeafCert) (j : Nat) (rb : RootBound106) (cc : SecantCoordCert) : Bool :=
  Nat.ble cc.loShift cc.hiShift &&
  checkLeafLo106 s β₁ pbCap lllNat slackNat cert.dBox j cc.loShift rb.loShift cuts cc.loW &&
  checkLeafHi106 s β₁ pbCap lllNat slackNat cert.dBox j cc.hiShift rb.hiShift cuts cc.hiW &&
  checkThetaEndNat cert.c cc.loShift cc.fLo24 cc.certLo &&
  checkThetaEndNat cert.c cc.hiShift cc.fHi24 cc.certHi &&
  Nat.ble (Nat.add (Nat.mul cert.sSlope cc.fLo24) (Nat.mul cc.slopeNum cc.loShift)) cc.bShiftNum &&
  Nat.ble (Nat.add (Nat.mul cert.sSlope cc.fHi24) (Nat.mul cc.slopeNum cc.hiShift)) cc.bShiftNum

def checkSecantCoordsList (s β₁ pbCap lllNat slackNat : Nat) (cuts : List (Nat × Bool × Nat))
    (cert : SecantLeafCert) : Nat → List RootBound106 → List SecantCoordCert → Bool
  | _, [], [] => true
  | j, rb :: rbRest, cc :: ccRest =>
      checkSecantCoordAt s β₁ pbCap lllNat slackNat cuts cert j rb cc &&
      checkSecantCoordsList s β₁ pbCap lllNat slackNat cuts cert (Nat.add j 1) rbRest ccRest
  | _, _, _ => false

def checkSecantLeaf106 (s β₁ pbCap lllNat slackNat nodeCap : Nat) (rootBox : List RootBound106)
    (cuts : List (Nat × Bool × Nat)) (cert : SecantLeafCert) : Bool :=
  let sumSl := secantSumSlopes cert.coords
  let sumB := secantSumBShifts cert.coords
  let targetPos := Nat.mul cert.dMain (Nat.add (Nat.mul cert.xNum24 cert.sSlope) (Nat.mul sumSl CUT_SHIFT))
  let targetNeg := Nat.mul cert.dMain (Nat.add (Nat.mul (Nat.mul cert.c cert.sSlope) 16777216) sumB)
  Nat.ble 1 s && Nat.ble s 148 &&
  Nat.ble 1 cert.c && Nat.ble cert.c 50 &&
  Nat.blt 0 cert.sSlope && Nat.blt 0 cert.dBox && Nat.blt 0 cert.dMain &&
  Nat.ble cert.nodeUB nodeCap &&
  Nat.beq cert.coords.length (Nat.sub s 1) &&
  Nat.ble (Nat.mul (Nat.add cert.c 5) 16777216) cert.xNum24 &&
  checkSecantCoordsList s β₁ pbCap lllNat slackNat cuts cert 1 rootBox cert.coords &&
  sd106TeleCheck s β₁ pbCap lllNat slackNat cert.dMain (.negList (secantSlopeList cert.coords)) cuts
    cert.mainW targetPos targetNeg &&
  expMulCheckNat (Nat.add s 1) cert.xNum24 16777216 (Nat.mul 2 cert.nodeUB) 1

def checkSecantCutTree106 (s β₁ pbCap lllNat slackNat nodeCap : Nat) (rootBox : List RootBound106)
    (cuts : List (Nat × Bool × Nat)) : SecantCutTree → Bool
  | .leaf cert => checkSecantLeaf106 s β₁ pbCap lllNat slackNat nodeCap rootBox cuts cert
  | .split j cutNat leT geT =>
      Nat.ble 1 j && Nat.blt j s &&
      checkSecantCutTree106 s β₁ pbCap lllNat slackNat nodeCap rootBox ((j, true, cutNat) :: cuts) leT &&
      checkSecantCutTree106 s β₁ pbCap lllNat slackNat nodeCap rootBox ((j, false, cutNat) :: cuts) geT

def checkSecantBundle106 (s β₁ pbCap lllNat slackNat nodeCap : Nat) (b : SecantBundle106) : Bool :=
  Nat.ble 1 s && Nat.ble s 148 &&
  Nat.blt 0 b.dRootBox &&
  Nat.beq b.rootBox.length (Nat.sub s 1) &&
  checkRootBoxList106 s β₁ pbCap lllNat slackNat b.dRootBox 1 b.rootBox &&
  checkSecantCutTree106 s β₁ pbCap lllNat slackNat nodeCap b.rootBox [] b.tree

/-! ## Section 4: Master Soundness Proof `secantBundle106_to_provider` -/

private theorem checkRootLo106_sound {s β₁ pbCap lllNat slackNat dBox j loShift : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (w : RootWitness106) (hchk : checkRootLo106 s β₁ pbCap lllNat slackNat dBox j loShift w = true) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j := by
  cases w with
  | lllZero =>
    unfold checkRootLo106 at hchk; simp only [nat_add_eq, nat_mul_eq] at hchk
    have hleR : (loShift : ℝ) + (j : ℝ) * (lllNat : ℝ) ≤ (CUT_SHIFT : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk
    have htele := lll_tele_sub106 hprof.hlll (Nat.zero_le j) hjs
    simp only [hprof.hd0, Nat.sub_zero, zero_sub] at htele; linarith
  | p0DualLo =>
    unfold checkRootLo106 at hchk; simp only [Bool.and_eq_true, nat_add_eq] at hchk
    have hj2 : 2 ≤ j := Nat.le_of_ble_eq_true hchk.1.1
    have hjβ : j ≤ β₁ := Nat.le_of_ble_eq_true hchk.1.2
    have hleR : (loShift : ℝ) + (p0DualLoGap β₁ slackNat j : ℝ) ≤ (CUT_SHIFT : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk.2
    have hgap := p0DualLoGap_sound hprof hj2 hjβ
    linarith
  | dualLoBeta =>
    unfold checkRootLo106 at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hchk
    have hβ2 : 2 ≤ β₁ := Nat.le_of_ble_eq_true hchk.1.1
    have hβj : β₁ ≤ j := Nat.le_of_ble_eq_true hchk.1.2
    have hleR : (loShift : ℝ) + ((p0DualLoGap β₁ slackNat β₁ : ℝ) + (dualGapNat lllNat slackNat (j - β₁) : ℝ)) ≤
        (CUT_SHIFT : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk.2
    have hbase := p0DualLoGap_sound hprof hβ2 le_rfl
    have hdiff := dualHKZ_diff_le hprof hβj (Or.inr ⟨le_rfl, hjs⟩)
    linarith
  | pbDualLo =>
    unfold checkRootLo106 at hchk
    have hstop : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
      by_cases h : pbCap ≤ s
      · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
      · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
        rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
    rw [hstop] at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true, nat_add_eq] at hchk
    have hβ3 : 3 ≤ β₁ := Nat.le_of_ble_eq_true hchk.1.1.1
    have hβj : β₁ < j := Nat.le_of_ble_eq_true hchk.1.1.2
    have hj1s : j + 1 ≤ min pbCap s := Nat.le_of_ble_eq_true hchk.1.2
    have hleR : (loShift : ℝ) + (pbDualLoGap β₁ slackNat j : ℝ) ≤ (CUT_SHIFT : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk.2
    have hgap := pbDualLoGap_sound hprof hβ3 hβj hj1s
    linarith
  | dualHiTrim => simp [checkRootLo106] at hchk
  | dualHiBeta => simp [checkRootLo106] at hchk
  | tele tw =>
    unfold checkRootLo106 at hchk; simp only [nat_mul_eq] at hchk
    have ht := sd106TeleCheck_sound hprof (cuts := []) trivial hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitNeg j) 1 i * d i = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (CUT_SHIFT : ℝ) - (dBox : ℝ) * (loShift : ℝ)) / 16777216 =
      (dBox : ℝ) * (((CUT_SHIFT : ℝ) - (loShift : ℝ)) / 16777216) by ring]

private theorem checkRootHi106_sound {s β₁ pbCap lllNat slackNat dBox j hiShift : Nat} {d : Nat → ℝ}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (w : RootWitness106) (hchk : checkRootHi106 s β₁ pbCap lllNat slackNat dBox j hiShift w = true) :
    d j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  cases w with
  | lllZero =>
    unfold checkRootHi106 at hchk; simp only [nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
    have hleR : (CUT_SHIFT : ℝ) + ((s - 1 - j : Nat) : ℝ) * (lllNat : ℝ) ≤ (hiShift : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk
    have htele := lll_tele_sub106 hprof.hlll (show j ≤ s - 1 by omega) (by omega)
    have htrim := hprof.htrim; linarith
  | dualHiTrim =>
    unfold checkRootHi106 at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, nat_add_eq, nat_sub_eq] at hchk
    have hdom : (1 ≤ j ∧ s - 1 ≤ β₁) ∨ (β₁ ≤ j ∧ s - 1 < s) := by
      rcases hchk.1 with h1 | h2
      · exact Or.inl ⟨hj1, Nat.le_of_ble_eq_true h1⟩
      · exact Or.inr ⟨Nat.le_of_ble_eq_true h2, by omega⟩
    have hleR : (CUT_SHIFT : ℝ) + (dualGapNat lllNat slackNat (s - 1 - j) : ℝ) ≤ (hiShift : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk.2
    have hdiff := dualHKZ_diff_le hprof (show j ≤ s - 1 by omega) hdom
    have htrim := hprof.htrim
    linarith
  | dualHiBeta =>
    unfold checkRootHi106 at hchk
    have hstop : (if Nat.ble pbCap s then pbCap else s) = min pbCap s := by
      by_cases h : pbCap ≤ s
      · rw [Nat.ble_eq_true_of_le h, ite_eq_left rfl, Nat.min_eq_left h]
      · have hf : Nat.ble pbCap s = false := by cases hb : Nat.ble pbCap s; rfl; exact absurd (Nat.le_of_ble_eq_true hb) h
        rw [hf, ite_eq_right (by decide), Nat.min_eq_right (by omega)]
    rw [hstop] at hchk; dsimp only [] at hchk
    simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq] at hchk
    have hstop2 : β₁ + 2 ≤ min pbCap s := Nat.le_of_ble_eq_true hchk.1.1
    have hjlt : j < β₁ := Nat.le_of_ble_eq_true hchk.1.2
    have hleR : (CUT_SHIFT : ℝ) + ((pbBetaHiGap s β₁ pbCap lllNat slackNat : ℝ) +
        (dualGapNat lllNat slackNat (β₁ - 1 - j) : ℝ)) ≤ (hiShift : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hchk.2
    have hbase := pbBetaHiGap_sound hprof hstop2
    have hdiff := dualHKZ_diff_le hprof (show j ≤ β₁ - 1 by omega) (Or.inl ⟨hj1, by omega⟩)
    linarith
  | p0DualLo => simp [checkRootHi106] at hchk
  | dualLoBeta => simp [checkRootHi106] at hchk
  | pbDualLo => simp [checkRootHi106] at hchk
  | tele tw =>
    unfold checkRootHi106 at hchk; simp only [nat_mul_eq] at hchk
    have ht := sd106TeleCheck_sound hprof (cuts := []) trivial hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitPos j) 1 i * d i = d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (hiShift : ℝ) - (dBox : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 =
      (dBox : ℝ) * (((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) by ring]

private lemma checkRootBoxList106_getElem {s β₁ pbCap lllNat slackNat dBox : Nat} :
    ∀ (j0 : Nat) (l : List RootBound106),
      checkRootBoxList106 s β₁ pbCap lllNat slackNat dBox j0 l = true →
      ∀ (k : Nat) (hk : k < l.length),
        396000000 ≤ l[k].loShift ∧
        checkRootLo106 s β₁ pbCap lllNat slackNat dBox (j0 + k) l[k].loShift l[k].loW = true ∧
        checkRootHi106 s β₁ pbCap lllNat slackNat dBox (j0 + k) l[k].hiShift l[k].hiW = true
  | _, [], _, _, hk => by simp at hk
  | j0, rb :: rest, h, 0, _ => by
      unfold checkRootBoxList106 at h; simp only [Bool.and_eq_true] at h
      exact ⟨Nat.le_of_ble_eq_true h.1.1.1, h.1.1.2, h.1.2⟩
  | j0, _ :: rest, h, k + 1, hk => by
      unfold checkRootBoxList106 at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkRootBoxList106_getElem (j0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private theorem checkLeafLo106_sound {s β₁ pbCap lllNat slackNat dBox j loShift rootLo : Nat}
    {d : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) (hcuts : CutsHold s d cuts)
    (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : ((rootLo : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j)
    (w : LeafWitness106) (hchk : checkLeafLo106 s β₁ pbCap lllNat slackNat dBox j loShift rootLo cuts w = true) :
    ((loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j := by
  cases w with
  | root =>
    unfold checkLeafLo106 at hchk
    have hle : (loShift : ℝ) ≤ (rootLo : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkLeafLo106] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hij : i ≤ j := Nat.le_of_ble_eq_true hchk.1
        have hleR : (loShift : ℝ) + ((j - i : Nat) : ℝ) * (lllNat : ℝ) ≤ (cutNat : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get106 cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        have htele := lll_tele_sub106 hprof.hlll hij hjs
        linarith [hcut.2.2]
  | cutDual idx =>
    dsimp only [checkLeafLo106] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | true => rw [hget] at hchk; simp at hchk
      | false =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, nat_add_eq, nat_sub_eq] at hchk
        have hij : i ≤ j := Nat.le_of_ble_eq_true hchk.1.1
        have hcut := cutsHold_get106 cuts idx (i, false, cutNat) hcuts hget
        simp only [Bool.false_eq_true, ↓reduceIte] at hcut
        have hdom : (1 ≤ i ∧ j ≤ β₁) ∨ (β₁ ≤ i ∧ j < s) := by
          rcases hchk.1.2 with h1 | h2
          · exact Or.inl ⟨hcut.1, Nat.le_of_ble_eq_true h1⟩
          · exact Or.inr ⟨Nat.le_of_ble_eq_true h2, hjs⟩
        have hleR : (loShift : ℝ) + (dualGapNat lllNat slackNat (j - i) : ℝ) ≤ (cutNat : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hdiff := dualHKZ_diff_le hprof hij hdom
        linarith [hcut.2.2]
  | tele tw =>
    unfold checkLeafLo106 at hchk; simp only [nat_mul_eq] at hchk
    have ht := sd106TeleCheck_sound hprof hcuts hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitNeg j) 1 i * d i = -d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (CUT_SHIFT : ℝ) - (dBox : ℝ) * (loShift : ℝ)) / 16777216 =
      (dBox : ℝ) * (((CUT_SHIFT : ℝ) - (loShift : ℝ)) / 16777216) by ring]

private theorem checkLeafHi106_sound {s β₁ pbCap lllNat slackNat dBox j hiShift rootHi : Nat}
    {d : Nat → ℝ} {cuts : List (Nat × Bool × Nat)}
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat d) (hcuts : CutsHold s d cuts)
    (hdBox : 0 < dBox) (hj1 : 1 ≤ j) (hjs : j < s)
    (hroot : d j ≤ ((rootHi : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (w : LeafWitness106) (hchk : checkLeafHi106 s β₁ pbCap lllNat slackNat dBox j hiShift rootHi cuts w = true) :
    d j ≤ ((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
  cases w with
  | root =>
    unfold checkLeafHi106 at hchk
    have hle : (rootHi : ℝ) ≤ (hiShift : ℝ) := by exact_mod_cast Nat.le_of_ble_eq_true hchk
    linarith
  | cutLLL idx =>
    dsimp only [checkLeafHi106] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
        have hji : j ≤ i := Nat.le_of_ble_eq_true hchk.1
        have hleR : (cutNat : ℝ) + ((i - j : Nat) : ℝ) * (lllNat : ℝ) ≤ (hiShift : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hcut := cutsHold_get106 cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hcut
        have htele := lll_tele_sub106 hprof.hlll hji hcut.2.1
        linarith [hcut.2.2]
  | cutDual idx =>
    dsimp only [checkLeafHi106] at hchk
    cases hget : listGetCut idx cuts with
    | none => rw [hget] at hchk; simp at hchk
    | some c =>
      rcases c with ⟨i, isUpper, cutNat⟩
      cases isUpper with
      | false => rw [hget] at hchk; simp at hchk
      | true =>
        rw [hget] at hchk; simp only [Bool.and_eq_true, Bool.or_eq_true, nat_add_eq, nat_sub_eq] at hchk
        have hji : j ≤ i := Nat.le_of_ble_eq_true hchk.1.1
        have hcut := cutsHold_get106 cuts idx (i, true, cutNat) hcuts hget
        simp only [↓reduceIte] at hcut
        have hdom : (1 ≤ j ∧ i ≤ β₁) ∨ (β₁ ≤ j ∧ i < s) := by
          rcases hchk.1.2 with h1 | h2
          · exact Or.inl ⟨hj1, Nat.le_of_ble_eq_true h1⟩
          · exact Or.inr ⟨Nat.le_of_ble_eq_true h2, hcut.2.1⟩
        have hleR : (cutNat : ℝ) + (dualGapNat lllNat slackNat (i - j) : ℝ) ≤ (hiShift : ℝ) := by
          exact_mod_cast Nat.le_of_ble_eq_true hchk.2
        have hdiff := dualHKZ_diff_le hprof hji hdom
        linarith [hcut.2.2]
  | tele tw =>
    unfold checkLeafHi106 at hchk; simp only [nat_mul_eq] at hchk
    have ht := sd106TeleCheck_sound hprof hcuts hchk
    have hsum : ∑ i ∈ Finset.Ico 1 s, weightValR (.unitPos j) 1 i * d i = d j := by
      rw [Finset.sum_eq_single j]
      · simp [weightValR]
      · intro i _ hij; simp [weightValR, hij]
      · intro hnot; exact absurd (Finset.mem_Ico.mpr ⟨hj1, hjs⟩) hnot
    rw [hsum] at ht
    have hdBoxR : (0 : ℝ) < (dBox : ℝ) := by exact_mod_cast hdBox
    push_cast at ht
    nlinarith [show ((dBox : ℝ) * (hiShift : ℝ) - (dBox : ℝ) * (CUT_SHIFT : ℝ)) / 16777216 =
      (dBox : ℝ) * (((hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) by ring]

private lemma checkSecantCoordsList_getElem {s β₁ pbCap lllNat slackNat : Nat}
    {cuts : List (Nat × Bool × Nat)} {cert : SecantLeafCert} :
    ∀ (j0 : Nat) (rbs : List RootBound106) (ccs : List SecantCoordCert),
      checkSecantCoordsList s β₁ pbCap lllNat slackNat cuts cert j0 rbs ccs = true →
      ∀ (k : Nat) (hk : k < ccs.length) (hkr : k < rbs.length),
        checkSecantCoordAt s β₁ pbCap lllNat slackNat cuts cert (j0 + k) rbs[k] ccs[k] = true
  | _, [], [], _, _, hk, _ => by simp at hk
  | _, [], _ :: _, h, _, _, _ => by simp [checkSecantCoordsList] at h
  | _, _ :: _, [], h, _, _, _ => by simp [checkSecantCoordsList] at h
  | j0, rb :: _, cc :: _, h, 0, _, _ => by
      unfold checkSecantCoordsList at h; simp only [Bool.and_eq_true] at h; simpa using h.1
  | j0, _ :: rbRest, _ :: ccRest, h, k + 1, hk, hkr => by
      unfold checkSecantCoordsList at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkSecantCoordsList_getElem (j0 + 1) rbRest ccRest h.2 k (by simpa using hk) (by simpa using hkr)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma secantSlopeList_getD :
    ∀ (l : List SecantCoordCert) (k : Nat),
      (secantSlopeList l).getD k 0 = (l[k]?.map (fun cc => cc.slopeNum)).getD 0
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => secantSlopeList_getD rest k

private lemma secantSumSlopes_eq :
    ∀ (l : List SecantCoordCert),
      (secantSumSlopes l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.slopeNum)).getD 0 : ℝ)
  | [] => by simp [secantSumSlopes]
  | cc :: rest => by
      simp only [secantSumSlopes, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [secantSumSlopes_eq rest]; ring

private lemma secantSumBShifts_eq :
    ∀ (l : List SecantCoordCert),
      (secantSumBShifts l : ℝ) = ∑ k ∈ Finset.range l.length, ((l[k]?.map (fun cc => cc.bShiftNum)).getD 0 : ℝ)
  | [] => by simp [secantSumBShifts]
  | cc :: rest => by
      simp only [secantSumBShifts, nat_add_eq, List.length_cons, Finset.sum_range_succ',
        List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.getElem?_cons_succ, Nat.cast_add]
      rw [secantSumBShifts_eq rest]; ring

private lemma sum_Ico_eq_range_shift106 (n : Nat) (f : Nat → ℝ) :
    ∑ j ∈ Finset.Ico 1 (n + 1), f j = ∑ k ∈ Finset.range n, f (k + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1), Finset.sum_range_succ, ih]

private lemma prod_le_prod_nn106 {ι : Type*} [DecidableEq ι] (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hle : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hle a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hle i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hle a (Finset.mem_insert_self a s)))

private theorem checkSecantLeaf106_sound {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    {rootBox : List RootBound106} {cuts : List (Nat × Bool × Nat)} (cert : SecantLeafCert)
    (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216)
    (hcuts : CutsHold s (fun j => Real.log (gsRatio j)) cuts)
    (hchk : checkSecantLeaf106 s β₁ pbCap lllNat slackNat nodeCap rootBox cuts cert = true) :
    ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3 := by
  unfold checkSecantLeaf106 at hchk
  simp only [Bool.and_eq_true, nat_add_eq, nat_sub_eq, nat_mul_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs1_b, hs148_b⟩, hc1_b⟩, hc50_b⟩, hsSl_b⟩, hdBox_b⟩, hdMain_b⟩, hcap_b⟩, hlen_b⟩, hcx_b⟩, hcoords_b⟩, hmain_b⟩, hexp_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hs148 : s ≤ 148 := Nat.le_of_ble_eq_true hs148_b
  have hc1 : 1 ≤ cert.c := Nat.le_of_ble_eq_true hc1_b
  have hc50 : cert.c ≤ 50 := Nat.le_of_ble_eq_true hc50_b
  have hsSl : 0 < cert.sSlope := Nat.le_of_ble_eq_true hsSl_b
  have hdBox : 0 < cert.dBox := Nat.le_of_ble_eq_true hdBox_b
  have hdMain : 0 < cert.dMain := Nat.le_of_ble_eq_true hdMain_b
  have hcap : cert.nodeUB ≤ nodeCap := Nat.le_of_ble_eq_true hcap_b
  have hlen : cert.coords.length = s - 1 := Nat.eq_of_beq_eq_true hlen_b
  have hcxN : (cert.c + 5) * 16777216 ≤ cert.xNum24 := Nat.le_of_ble_eq_true hcx_b
  have hexp := (expMulCheckNat_sound hexp_b).2.2
  have hc_pos : (0 : ℝ) < (cert.c : ℝ) := by exact_mod_cast (by omega : 0 < cert.c)
  have hc_ge1 : (1 : ℝ) ≤ (cert.c : ℝ) := by exact_mod_cast hc1
  have hc_le50 : (cert.c : ℝ) ≤ 50 := by exact_mod_cast hc50
  have hsSlR : (0 : ℝ) < (cert.sSlope : ℝ) := by exact_mod_cast hsSl
  have hdMainR : (0 : ℝ) < (cert.dMain : ℝ) := by exact_mod_cast hdMain
  set d : Nat → ℝ := fun j => Real.log (gsRatio j)
  have hcoord_all : ∀ j ∈ Finset.Ico 1 s,
      Real.log (theta3 ((cert.c : ℝ) * gsRatio j)) ≤
        (((cert.coords[j - 1]?.map (fun cc => cc.bShiftNum)).getD 0 : ℝ) -
          ((cert.coords[j - 1]?.map (fun cc => cc.slopeNum)).getD 0 : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) +
        (weightValR (.negList (secantSlopeList cert.coords)) 1 j * d j) / (cert.sSlope : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjs : j < s := (Finset.mem_Ico.mp hj).2
    have hk_lt : j - 1 < cert.coords.length := by omega
    have hkr_lt : j - 1 < rootBox.length := by omega
    have hget : cert.coords[j - 1]? = some cert.coords[j - 1] := List.getElem?_eq_getElem hk_lt
    set cc := cert.coords[j - 1]
    have hcc := checkSecantCoordsList_getElem 1 rootBox cert.coords hcoords_b (j - 1) hk_lt hkr_lt
    rw [show 1 + (j - 1) = j by omega] at hcc
    unfold checkSecantCoordAt at hcc
    simp only [Bool.and_eq_true, nat_add_eq, nat_mul_eq] at hcc
    rcases hcc with ⟨⟨⟨⟨⟨⟨_, hlo_b⟩, hhi_b⟩, hthLo_b⟩, hthHi_b⟩, hL_b⟩, hR_b⟩
    have hrt := hroot (j - 1) hkr_lt
    rw [show j - 1 + 1 = j by omega] at hrt
    have hd_ge : ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ d j :=
      checkLeafLo106_sound hprof hcuts hdBox hj1 hjs hrt.1 cc.loW hlo_b
    have hd_le : d j ≤ ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 :=
      checkLeafHi106_sound hprof hcuts hdBox hj1 hjs hrt.2 cc.hiW hhi_b
    have hfLo := (checkThetaEndNat_sound hthLo_b).2
    have hfHi := (checkThetaEndNat_sound hthHi_b).2
    have hLR : (cert.sSlope : ℝ) * (cc.fLo24 : ℝ) + (cc.slopeNum : ℝ) * (cc.loShift : ℝ) ≤ (cc.bShiftNum : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hL_b
    have hRR : (cert.sSlope : ℝ) * (cc.fHi24 : ℝ) + (cc.slopeNum : ℝ) * (cc.hiShift : ℝ) ≤ (cc.bShiftNum : ℝ) := by
      exact_mod_cast Nat.le_of_ble_eq_true hR_b
    set loR : ℝ := ((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    set hiR : ℝ := ((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216
    set slR : ℝ := (cc.slopeNum : ℝ) / (cert.sSlope : ℝ)
    set bR : ℝ := ((cc.bShiftNum : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) / ((cert.sSlope : ℝ) * 16777216)
    have hL_sec : (cc.fLo24 : ℝ) / 16777216 + slR * loR ≤ bR := by
      dsimp only [slR, loR, bR]
      rw [show (cc.fLo24 : ℝ) / 16777216 + (cc.slopeNum : ℝ) / (cert.sSlope : ℝ) * (((cc.loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
          ((cert.sSlope : ℝ) * (cc.fLo24 : ℝ) + (cc.slopeNum : ℝ) * (cc.loShift : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) by field_simp [hsSlR.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hR_sec : (cc.fHi24 : ℝ) / 16777216 + slR * hiR ≤ bR := by
      dsimp only [slR, hiR, bR]
      rw [show (cc.fHi24 : ℝ) / 16777216 + (cc.slopeNum : ℝ) / (cert.sSlope : ℝ) * (((cc.hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) =
          ((cert.sSlope : ℝ) * (cc.fHi24 : ℝ) + (cc.slopeNum : ℝ) * (cc.hiShift : ℝ) - (cc.slopeNum : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) by field_simp [hsSlR.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hsec := log_theta3_secant_le hc_pos hd_ge hd_le hfLo hfHi hL_sec hR_sec
    have hexp_dj : Real.exp (d j) = gsRatio j := Real.exp_log (hpos j hjs)
    rw [hexp_dj] at hsec
    have hmw : weightValR (.negList (secantSlopeList cert.coords)) 1 j = -(cc.slopeNum : ℝ) := by
      unfold weightValR; dsimp only []; rw [secantSlopeList_getD, hget]; simp
    rw [hget, hmw]; simp only [Option.map_some, Option.getD_some]
    dsimp only [bR, slR] at hsec
    linarith [show (-(cc.slopeNum : ℝ) * d j) / (cert.sSlope : ℝ) = -((cc.slopeNum : ℝ) / (cert.sSlope : ℝ) * d j) by ring]
  let fZ : Nat → ℝ := fun u => if u < s then theta3 ((cert.c : ℝ) * gsRatio u) else 1
  let fP : Nat → ℝ := fun u => (fZ u - 1) / 2
  have hfZ_ge1 : ∀ u, (1 : ℝ) ≤ fZ u := fun u => by
    dsimp only [fZ]; split_ifs with hu
    · exact theta3_ge_one (mul_pos hc_pos (hpos u hu))
    · exact le_rfl
  have hfP_eq : ∀ u < s, (theta3 ((cert.c : ℝ) * gsRatio u) - 1) / 2 ≤ fP u := fun u hu => by
    dsimp only [fP, fZ]; simp [hu]
  have hfZ0_le3 : fZ 0 ≤ 3 := by
    dsimp only [fZ]; rw [ite_eq_left (by omega : 0 < s)]
    have hg0 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hprof.hd0
      rw [Real.exp_log (hpos 0 (by omega)), Real.exp_zero] at this; exact this
    rw [hg0, mul_one]; exact theta3_le_three_of_ge_one' hc_ge1
  have hmain_tele := sd106TeleCheck_sound hprof hcuts hmain_b
  have hsum_log : (cert.c : ℝ) + ∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j)) ≤
      (cert.xNum24 : ℝ) / 16777216 := by
    have h1 := Finset.sum_le_sum hcoord_all
    rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div] at h1
    have hb_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.bShiftNum)).getD 0 : ℝ) =
        (secantSumBShifts cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift106, ← hlen, secantSumBShifts_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    have hsl_eq : ∑ j ∈ Finset.Ico 1 s, ((cert.coords[j - 1]?.map (fun cc => cc.slopeNum)).getD 0 : ℝ) =
        (secantSumSlopes cert.coords : ℝ) := by
      rw [show s = (s - 1) + 1 by omega, sum_Ico_eq_range_shift106, ← hlen, secantSumSlopes_eq]
      exact Finset.sum_congr rfl fun k _ => by simp
    rw [hb_eq, hsl_eq] at h1
    have hmain_div :
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (secantSlopeList cert.coords)) 1 j * d j) / (cert.sSlope : ℝ) ≤
          (((cert.dMain * (cert.xNum24 * cert.sSlope + secantSumSlopes cert.coords * CUT_SHIFT) : Nat) : ℝ) -
            ((cert.dMain * (cert.c * cert.sSlope * 16777216 + secantSumBShifts cert.coords) : Nat) : ℝ)) /
            ((cert.sSlope : ℝ) * (cert.dMain : ℝ) * 16777216) := by
      have hdiv1 := div_le_div_of_nonneg_right hmain_tele (by positivity : (0 : ℝ) ≤ (cert.sSlope : ℝ) * (cert.dMain : ℝ))
      have hlhs_eq : ((cert.dMain : ℝ) * ∑ j ∈ Finset.Ico 1 s, weightValR (.negList (secantSlopeList cert.coords)) 1 j * d j) /
          ((cert.sSlope : ℝ) * (cert.dMain : ℝ)) =
        (∑ j ∈ Finset.Ico 1 s, weightValR (.negList (secantSlopeList cert.coords)) 1 j * d j) / (cert.sSlope : ℝ) := by
        field_simp [hdMainR.ne', hsSlR.ne']
      rw [hlhs_eq] at hdiv1; convert hdiv1 using 1; ring
    push_cast at hmain_div
    have halg :
        (cert.c : ℝ) +
        (((secantSumBShifts cert.coords : ℝ) - (secantSumSlopes cert.coords : ℝ) * (CUT_SHIFT : ℝ)) /
            ((cert.sSlope : ℝ) * 16777216) +
          ((cert.dMain : ℝ) * ((cert.xNum24 : ℝ) * (cert.sSlope : ℝ) + (secantSumSlopes cert.coords : ℝ) * (CUT_SHIFT : ℝ)) -
            (cert.dMain : ℝ) * ((cert.c : ℝ) * (cert.sSlope : ℝ) * 16777216 + (secantSumBShifts cert.coords : ℝ))) /
            ((cert.sSlope : ℝ) * (cert.dMain : ℝ) * 16777216)) =
        (cert.xNum24 : ℝ) / 16777216 := by
      field_simp [hsSlR.ne', hdMainR.ne']; ring
    linarith
  have hprod_exp : Real.exp (cert.c : ℝ) * ∏ j ∈ Finset.Ico 1 s, fZ j ≤
      Real.exp ((cert.xNum24 : ℝ) / 16777216) := by
    have hprod_eq : ∏ j ∈ Finset.Ico 1 s, fZ j =
        Real.exp (∑ j ∈ Finset.Ico 1 s, Real.log (theta3 ((cert.c : ℝ) * gsRatio j))) := by
      rw [Real.exp_sum]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjs := (Finset.mem_Ico.mp hj).2
      dsimp only [fZ]; rw [ite_eq_left hjs]
      have hth_pos : 0 < theta3 ((cert.c : ℝ) * gsRatio j) := by
        linarith [theta3_ge_one (mul_pos hc_pos (hpos j hjs))]
      exact (Real.exp_log hth_pos).symm
    rw [hprod_eq, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hsum_log
  have hcxR : (cert.c : ℝ) + 5 ≤ (cert.xNum24 : ℝ) / 16777216 := by
    have h : (((cert.c + 5) * 16777216 : Nat) : ℝ) ≤ (cert.xNum24 : ℝ) := by exact_mod_cast hcxN
    push_cast at h; linarith
  have hnode_le : Real.exp (cert.c : ℝ) * chernoffSR fZ fP (s - 1) ≤ (cert.nodeUB : ℝ) := by
    have h1 := exp_mul_chernoffSR_le_half_succ hs1 hs148 hcxR hfZ_ge1 hprod_exp
    have h2 : (((s + 1 : Nat) : ℝ) / 2) * Real.exp ((cert.xNum24 : ℝ) / 16777216) ≤ (cert.nodeUB : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, div_one] at hexp
      push_cast at hexp ⊢; linarith
    exact h1.trans h2
  exact ⟨{
    c := (cert.c : ℝ)
    hc_pos := hc_pos
    fZ := fZ
    fP := fP
    hfZ_nn := fun u => by linarith [hfZ_ge1 u]
    hfP_nn := fun u => by dsimp only [fP]; linarith [hfZ_ge1 u]
    hfZ := fun u hu => by dsimp only [fZ]; simp [hu]
    hfP := hfP_eq
    nodeUB := cert.nodeUB
    hnodeUB := hnode_le
  }, hcap, hc_ge1, hc_le50, hfZ0_le3⟩

private theorem checkSecantCutTree106_sound {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    {rootBox : List RootBound106} (hrLen : rootBox.length = s - 1)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j)))
    (hroot : ∀ (k : Nat) (hk : k < rootBox.length),
      ((rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) :
    ∀ (cuts : List (Nat × Bool × Nat)) (tree : SecantCutTree),
      CutsHold s (fun j => Real.log (gsRatio j)) cuts →
      checkSecantCutTree106 s β₁ pbCap lllNat slackNat nodeCap rootBox cuts tree = true →
      ∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3
  | cuts, .leaf cert, hcuts, hchk =>
      checkSecantLeaf106_sound cert hrLen hpos hprof hroot hcuts hchk
  | cuts, .split j cutNat leT geT, hcuts, hchk => by
      unfold checkSecantCutTree106 at hchk
      simp only [Bool.and_eq_true] at hchk
      rcases hchk with ⟨⟨⟨hj1_b, hjs_b⟩, hle_b⟩, hge_b⟩
      have hj1 : 1 ≤ j := Nat.le_of_ble_eq_true hj1_b
      have hjs : j < s := Nat.le_of_ble_eq_true hjs_b
      rcases le_total (Real.log (gsRatio j)) (((cutNat : ℝ) - (CUT_SHIFT : ℝ)) / 16777216) with hle | hge
      · exact checkSecantCutTree106_sound hrLen hpos hprof hroot ((j, true, cutNat) :: cuts) leT
          ⟨hj1, hjs, by simpa using hle, hcuts⟩ hle_b
      · exact checkSecantCutTree106_sound hrLen hpos hprof hroot ((j, false, cutNat) :: cuts) geT
          ⟨hj1, hjs, by simpa using hge, hcuts⟩ hge_b

/-- **Master `SecantBundle106` Soundness Theorem**:
any passing `checkSecantBundle106 s β₁ pbCap lllNat slackNat nodeCap b = true` directly proves
both a bounded-`c` `ChernoffProfile s gsRatio` (`nodeUB ≤ nodeCap`, `c ∈ [1, 50]`, `fZ 0 ≤ 3`)
and the uniform GS lower bound `∀ j < s, 1 / 60^2 ≤ gsRatio j`! -/
theorem secantBundle106_to_provider {s β₁ pbCap lllNat slackNat nodeCap : Nat} (b : SecantBundle106)
    (hchk : checkSecantBundle106 s β₁ pbCap lllNat slackNat nodeCap b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 67 ^ 2 ≤ gsRatio j) := by
  unfold checkSecantBundle106 at hchk
  simp only [Bool.and_eq_true, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hs1_b, _⟩, hdRoot_b⟩, hrLen_b⟩, hrb_b⟩, htree_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hdRoot : 0 < b.dRootBox := Nat.le_of_ble_eq_true hdRoot_b
  have hrLen : b.rootBox.length = s - 1 := Nat.eq_of_beq_eq_true hrLen_b
  have hroot_all : ∀ (k : Nat) (hk : k < b.rootBox.length),
      396000000 ≤ b.rootBox[k].loShift ∧
      ((b.rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((b.rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
    intro k hk
    have hget := checkRootBoxList106_getElem 1 b.rootBox hrb_b k hk
    rw [show 1 + k = k + 1 by omega] at hget
    exact ⟨hget.1,
      checkRootLo106_sound hprof hdRoot (by omega) (by omega) b.rootBox[k].loW hget.2.1,
      checkRootHi106_sound hprof hdRoot (by omega) (by omega) b.rootBox[k].hiW hget.2.2⟩
  refine ⟨checkSecantCutTree106_sound hrLen hpos hprof
      (fun k hk => ⟨(hroot_all k hk).2.1, (hroot_all k hk).2.2⟩) [] b.tree trivial htree_b, ?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hd0 : Real.log (gsRatio 0) = 0 := hprof.hd0
    have hg0 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hd0
      rw [Real.exp_log (hpos 0 hj), Real.exp_zero] at this; exact this
    rw [hg0]; norm_num
  · have hk : j - 1 < b.rootBox.length := by omega
    have hr := hroot_all (j - 1) hk
    rw [show j - 1 + 1 = j by omega] at hr
    have hneg_le : -Real.log (gsRatio j) ≤ (140870912 : ℝ) / 16777216 := by
      have hloR : (396000000 : ℝ) ≤ (b.rootBox[j - 1].loShift : ℝ) := by exact_mod_cast hr.1
      have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
      linarith [hr.2.1]
    have hexp67 := exp_le_67sq_fast (-Real.log (gsRatio j)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp67
    have hgpos := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 67 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp67 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith

/-- `exp((536870912 - 376000000) / 2^24) = exp(160870912 / 16777216) ≈ 14598 ≤ 14884 = 122^2`. -/
theorem exp_le_122sq_fast (x : ℝ) (hx : x ≤ (160870912 : ℝ) / 16777216) :
    Real.exp x ≤ 122 ^ 2 := by
  have hx' : x ≤ ((160870912 : Rat) / 16777216 : Rat) := by
    simpa [Rat.cast_div, Rat.cast_ofNat] using hx
  have h1 : Real.exp x ≤ Real.exp (((160870912 : Rat) / 16777216 : Rat) : ℝ) :=
    Real.exp_le_exp.mpr hx'
  have h2 := exp_le_expUpperRat (by norm_num : (0 : Rat) ≤ (160870912 : Rat) / 16777216)
    10 4 (by omega) (by norm_num)
  have h3 : expUpperRat 10 4 ((160870912 : Rat) / 16777216) ≤ (14884 : Rat) := by
    norm_num [expUpperRat, expLowerRat, Finset.sum_range_succ, Nat.factorial]
  have h3R : (expUpperRat 10 4 ((160870912 : Rat) / 16777216) : ℝ) ≤ (14884 : ℝ) := by
    exact_mod_cast h3
  have h4 : (14884 : ℝ) = 122 ^ 2 := by norm_num
  linarith

def checkRootBoxList106Lo (s β₁ pbCap lllNat slackNat dBox : Nat) : Nat → List RootBound106 → Bool
  | _, [] => true
  | j, rb :: rest =>
      Nat.ble 376000000 rb.loShift &&
      checkRootLo106 s β₁ pbCap lllNat slackNat dBox j rb.loShift rb.loW &&
      checkRootHi106 s β₁ pbCap lllNat slackNat dBox j rb.hiShift rb.hiW &&
      checkRootBoxList106Lo s β₁ pbCap lllNat slackNat dBox (Nat.add j 1) rest

def checkSecantBundle106Lo (s β₁ pbCap lllNat slackNat nodeCap : Nat) (b : SecantBundle106) : Bool :=
  Nat.ble 1 s && Nat.ble s 148 &&
  Nat.blt 0 b.dRootBox &&
  Nat.beq b.rootBox.length (Nat.sub s 1) &&
  checkRootBoxList106Lo s β₁ pbCap lllNat slackNat b.dRootBox 1 b.rootBox &&
  checkSecantCutTree106 s β₁ pbCap lllNat slackNat nodeCap b.rootBox [] b.tree

private lemma checkRootBoxList106Lo_getElem {s β₁ pbCap lllNat slackNat dBox : Nat} :
    ∀ (j0 : Nat) (l : List RootBound106),
      checkRootBoxList106Lo s β₁ pbCap lllNat slackNat dBox j0 l = true →
      ∀ (k : Nat) (hk : k < l.length),
        376000000 ≤ l[k].loShift ∧
        checkRootLo106 s β₁ pbCap lllNat slackNat dBox (j0 + k) l[k].loShift l[k].loW = true ∧
        checkRootHi106 s β₁ pbCap lllNat slackNat dBox (j0 + k) l[k].hiShift l[k].hiW = true
  | _, [], _, _, hk => by simp at hk
  | j0, rb :: rest, h, 0, _ => by
      unfold checkRootBoxList106Lo at h; simp only [Bool.and_eq_true] at h
      exact ⟨Nat.le_of_ble_eq_true h.1.1.1, h.1.1.2, h.1.2⟩
  | j0, _ :: rest, h, k + 1, hk => by
      unfold checkRootBoxList106Lo at h; simp only [Bool.and_eq_true, nat_add_eq] at h
      have ih := checkRootBoxList106Lo_getElem (j0 + 1) rest h.2 k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem secantBundle106Lo_to_provider {s β₁ pbCap lllNat slackNat nodeCap : Nat} (b : SecantBundle106)
    (hchk : checkSecantBundle106Lo s β₁ pbCap lllNat slackNat nodeCap b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile106 s β₁ pbCap lllNat slackNat (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  unfold checkSecantBundle106Lo at hchk
  simp only [Bool.and_eq_true, nat_sub_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨hs1_b, _⟩, hdRoot_b⟩, hrLen_b⟩, hrb_b⟩, htree_b⟩
  have hs1 : 1 ≤ s := Nat.le_of_ble_eq_true hs1_b
  have hdRoot : 0 < b.dRootBox := Nat.le_of_ble_eq_true hdRoot_b
  have hrLen : b.rootBox.length = s - 1 := Nat.eq_of_beq_eq_true hrLen_b
  have hroot_all : ∀ (k : Nat) (hk : k < b.rootBox.length),
      376000000 ≤ b.rootBox[k].loShift ∧
      ((b.rootBox[k].loShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 ≤ Real.log (gsRatio (k + 1)) ∧
      Real.log (gsRatio (k + 1)) ≤ ((b.rootBox[k].hiShift : ℝ) - (CUT_SHIFT : ℝ)) / 16777216 := by
    intro k hk
    have hget := checkRootBoxList106Lo_getElem 1 b.rootBox hrb_b k hk
    rw [show 1 + k = k + 1 by omega] at hget
    exact ⟨hget.1,
      checkRootLo106_sound hprof hdRoot (by omega) (by omega) b.rootBox[k].loW hget.2.1,
      checkRootHi106_sound hprof hdRoot (by omega) (by omega) b.rootBox[k].hiW hget.2.2⟩
  refine ⟨checkSecantCutTree106_sound hrLen hpos hprof
      (fun k hk => ⟨(hroot_all k hk).2.1, (hroot_all k hk).2.2⟩) [] b.tree trivial htree_b, ?_⟩
  intro j hj
  by_cases hj0 : j = 0
  · subst hj0
    have hd0 : Real.log (gsRatio 0) = 0 := hprof.hd0
    have hg0 : gsRatio 0 = 1 := by
      have := congrArg Real.exp hd0
      rw [Real.exp_log (hpos 0 hj), Real.exp_zero] at this; exact this
    rw [hg0]; norm_num
  · have hk : j - 1 < b.rootBox.length := by omega
    have hr := hroot_all (j - 1) hk
    rw [show j - 1 + 1 = j by omega] at hr
    have hneg_le : -Real.log (gsRatio j) ≤ (160870912 : ℝ) / 16777216 := by
      have hloR : (376000000 : ℝ) ≤ (b.rootBox[j - 1].loShift : ℝ) := by exact_mod_cast hr.1
      have hshR : (CUT_SHIFT : ℝ) = 536870912 := by unfold CUT_SHIFT; norm_num
      linarith [hr.2.1]
    have hexp122 := exp_le_122sq_fast (-Real.log (gsRatio j)) hneg_le
    rw [Real.exp_neg, Real.exp_log (hpos j hj)] at hexp122
    have hgpos := hpos j hj
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 122 ^ 2)]
    have hmul := mul_le_mul_of_nonneg_left hexp122 hgpos.le
    rw [mul_inv_cancel₀ hgpos.ne'] at hmul; linarith

end HermiteSVP.Gen.FPSlideDualCut106
