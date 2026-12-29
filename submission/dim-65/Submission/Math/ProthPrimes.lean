module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Pow
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proth's Primality Theorem and Certified 144-Prime Superlattice Table

This module proves Proth's theorem (`p = c * 2^a + 1` with `c` odd, `0 < a`, `c < 2^a`, and
`w^((p - 1)/2) ≡ -1 (mod p)` implies `Nat.Prime p`) and certifies all 144 Proth prime entries
covering `[257, 2^143)` with consecutive ratio `p_{i+1} / p_i ≤ 202 / 100` using pure kernel
`decide` (zero `native_decide`, zero `sorry`).
-/

set_option autoImplicit false
set_option maxRecDepth 4096

namespace Submission.Math.ProthPrimes

/-- One entry `(c, a, w)` representing the Proth number `p = c * 2^a + 1` with witness `w`. -/
public structure ProthEntry where
  c : Nat
  a : Nat
  w : Nat
  deriving DecidableEq, Repr

/-- The integer value `c * 2^a + 1` represented by a `ProthEntry`. -/
@[expose] public def ProthEntry.val (e : ProthEntry) : Nat :=
  e.c * 2 ^ e.a + 1

/-! ## Binary Modular Exponentiation (Structural Recursion for Kernel `decide`) -/

/-- Fuel-bounded binary square-and-multiply accumulator `acc * b ^ e % m`. -/
@[expose] public def modPowFuel : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, m, b, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then (acc * b) % m else acc
      modPowFuel fuel m ((b * b) % m) (e / 2) acc'

/-- Fast binary modular exponentiation `base ^ exp % m` with explicit bit-length `fuel`. -/
@[expose] public def modPow (fuel base exp m : Nat) : Nat :=
  if m ≤ 1 then 0
  else modPowFuel fuel m (base % m) exp 1

private theorem modPowFuel_eq (m : Nat) (hm : 1 < m) :
    ∀ fuel b e acc, acc < m → e < 2 ^ fuel → modPowFuel fuel m b e acc = (acc * b ^ e) % m := by
  intro fuel
  induction fuel with
  | zero =>
    intro b e acc hacc he
    have he0 : e = 0 := by simpa using he
    subst he0
    simp only [modPowFuel, pow_zero, mul_one, Nat.mod_eq_of_lt hacc]
  | succ fuel ih =>
    intro b e acc hacc he
    unfold modPowFuel
    by_cases he0 : e = 0
    · subst he0
      simp only [beq_self_eq_true, ↓reduceIte, pow_zero, mul_one, Nat.mod_eq_of_lt hacc]
    · have hbeq0 : (e == 0) = false := beq_false_of_ne he0
      rw [hbeq0, ite_eq_right (fun h => absurd h Bool.false_ne_true)]
      have hm_pos : 0 < m := by omega
      have hdiv_lt : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      have hdiv_mod : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      by_cases hodd : e % 2 = 1
      · have hbeq1 : (e % 2 == 1) = true := beq_iff_eq.mpr hodd
        simp only [hbeq1, ↓reduceIte]
        have hacc' : (acc * b) % m < m := Nat.mod_lt _ hm_pos
        rw [ih ((b * b) % m) (e / 2) ((acc * b) % m) hacc' hdiv_lt]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have hexp : acc * b * (b * b) ^ (e / 2) = acc * b ^ e := by
          conv_rhs => rw [hdiv_mod, hodd, pow_add, pow_one, pow_mul, sq]
          ring
        rw [hexp]
      · have hbeq1 : (e % 2 == 1) = false := beq_false_of_ne hodd
        simp only [hbeq1, Bool.false_eq_true, ↓reduceIte]
        rw [ih ((b * b) % m) (e / 2) acc hacc hdiv_lt]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
        have heven : e % 2 = 0 := by omega
        have hexp : acc * (b * b) ^ (e / 2) = acc * b ^ e := by
          conv_rhs => rw [hdiv_mod, heven, add_zero, pow_mul, sq]
        rw [hexp]

public theorem modPow_eq (fuel base exp m : Nat) (hm : 1 < m) (hexp : exp < 2 ^ fuel) :
    modPow fuel base exp m = base ^ exp % m := by
  unfold modPow
  have hnot : ¬ m ≤ 1 := by omega
  rw [ite_eq_right (fun h => absurd h hnot), modPowFuel_eq m hm fuel (base % m) exp 1 hm hexp,
    one_mul, ← Nat.pow_mod]

/-! ## Proth's Primality Theorem -/

/-- **Proth's Theorem:** if `p = c * 2^a + 1` with `c` odd, `0 < a`, `c < 2^a`, and
`w^(c * 2^(a - 1)) % p = c * 2^a`, then `p` is prime. -/
public theorem proth_prime {c a w : Nat}
    (hc_odd : c % 2 = 1) (ha_pos : 0 < a) (hc_lt : c < 2 ^ a)
    (hw : w ^ (c * 2 ^ (a - 1)) % (c * 2 ^ a + 1) = c * 2 ^ a) :
    Nat.Prime (c * 2 ^ a + 1) := by
  set p : Nat := c * 2 ^ a + 1
  have hc_pos : 0 < c := by omega
  have h2a_ge : 2 ≤ 2 ^ a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha_pos
    simpa using this
  have hp_ge3 : 3 ≤ p := by
    dsimp [p]
    nlinarith
  by_contra hnp
  set q : Nat := p.minFac
  have hq_prime : Nat.Prime q := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hq_sq : q ^ 2 ≤ p := Nat.minFac_sq_le_self (by omega) hnp
  have hp_odd : p % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ a := by
      have ha_eq : a = (a - 1) + 1 := by omega
      rw [ha_eq, pow_succ]
      exact dvd_mul_left 2 _
    rcases h2dvd with ⟨k, hk⟩
    have hrew : p = 2 * (c * k) + 1 := by dsimp [p]; rw [hk]; ring
    rw [hrew]
    omega
  have hq_ne2 : q ≠ 2 := by
    intro hq2
    rw [hq2] at hq_dvd
    omega
  have hp_dvd : p ∣ w ^ (c * 2 ^ (a - 1)) + 1 := by
    refine Nat.dvd_of_mod_eq_zero ?_
    rw [Nat.add_mod, hw, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hsum : c * 2 ^ a + 1 = p := rfl
    rw [hsum, Nat.mod_self]
  have hq_dvd_pow : q ∣ w ^ (c * 2 ^ (a - 1)) + 1 := dvd_trans hq_dvd hp_dvd
  have : Fact (Nat.Prime q) := ⟨hq_prime⟩
  have hz_zero : ((w ^ (c * 2 ^ (a - 1)) + 1 : Nat) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hq_dvd_pow
  set x : ZMod q := (w : ZMod q) ^ c
  have hx_half : x ^ (2 ^ (a - 1)) = -1 := by
    have hcast : ((w ^ (c * 2 ^ (a - 1)) + 1 : Nat) : ZMod q) = x ^ (2 ^ (a - 1)) + 1 := by
      push_cast
      rw [← pow_mul]
    rw [hcast] at hz_zero
    exact eq_neg_of_add_eq_zero_left hz_zero
  have hx_ne0 : x ≠ 0 := by
    intro hx0
    have hpow0 : x ^ (2 ^ (a - 1)) = 0 := by
      rw [hx0, zero_pow (pow_ne_zero _ (by decide))]
    rw [hpow0] at hx_half
    have h10 : (1 : ZMod q) = 0 := neg_eq_zero.mp hx_half.symm
    exact one_ne_zero h10
  let u : (ZMod q)ˣ := Units.mk0 x hx_ne0
  have hu_half_ne1 : u ^ (2 ^ (a - 1)) ≠ 1 := by
    intro hu1
    have hx1 : x ^ (2 ^ (a - 1)) = 1 := by
      have := congrArg Units.val hu1
      simpa [u] using this
    rw [hx_half] at hx1
    have h2z : ((2 : Nat) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by
        have h := congrArg (fun t : ZMod q => t + 1) hx1
        simpa using h.symm
      simpa [Nat.cast_ofNat, one_add_one_eq_two] using this
    have hqdvd2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h2z
    have hqle2 : q ≤ 2 := Nat.le_of_dvd (by decide) hqdvd2
    have hqge2 : 2 ≤ q := hq_prime.two_le
    omega
  have hu_pow : u ^ (2 ^ a) = 1 := by
    apply Units.ext
    have ha_eq : 2 ^ a = 2 ^ (a - 1) * 2 := by
      conv_lhs => rw [show a = (a - 1) + 1 by omega, pow_succ]
    simp only [Units.val_pow_eq_pow_val, Units.val_one, u, Units.val_mk0, ha_eq, pow_mul, hx_half]
    norm_num
  have hord_dvd : orderOf u ∣ 2 ^ a := orderOf_dvd_of_pow_eq_one hu_pow
  obtain ⟨b, hb_le, hord_eq⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hord_dvd
  have hb_eq : b = a := by
    by_contra hne
    have hb_lt : b ≤ a - 1 := by omega
    have hdvd_half : orderOf u ∣ 2 ^ (a - 1) := by
      rw [hord_eq]
      exact Nat.pow_dvd_pow 2 hb_lt
    exact hu_half_ne1 (orderOf_dvd_iff_pow_eq_one.mp hdvd_half)
  have hord_card : 2 ^ a ∣ q - 1 := by
    have h1 : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
    rw [hord_eq, hb_eq, ZMod.card_units] at h1
    exact h1
  have hq_ge : 2 ^ a + 1 ≤ q := by
    have hpos : 0 < q - 1 := by have := hq_prime.two_le; omega
    have hle : 2 ^ a ≤ q - 1 := Nat.le_of_dvd hpos hord_card
    omega
  have hsq_gt : p < q ^ 2 := by
    have h1 : (2 ^ a + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left hq_ge 2
    have h2 : c * 2 ^ a + 1 < (2 ^ a + 1) ^ 2 := by
      have hmul : c * 2 ^ a < 2 ^ a * 2 ^ a := Nat.mul_lt_mul_of_pos_right hc_lt (by positivity)
      nlinarith
    exact lt_of_lt_of_le h2 h1
  omega

/-- Executable Proth primality checker for a single `ProthEntry` using structural `modPow`. -/
@[expose] public def checkProthEntry (e : ProthEntry) : Bool :=
  (e.c % 2 == 1) && (0 < e.a) && (e.c < 2 ^ e.a) &&
    (modPow (2 * e.a) e.w (e.c * 2 ^ (e.a - 1)) e.val == e.c * 2 ^ e.a)

public theorem checkProthEntry_sound (e : ProthEntry) (h : checkProthEntry e = true) :
    Nat.Prime e.val := by
  unfold checkProthEntry at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hc_odd, ha_pos⟩, hc_lt⟩, hmp⟩
  have h2a_ge : 2 ≤ 2 ^ e.a := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) ha_pos
    simpa using this
  have hm1 : 1 < e.val := by
    unfold ProthEntry.val
    have hc_pos : 0 < e.c := by omega
    nlinarith
  have hexp : e.c * 2 ^ (e.a - 1) < 2 ^ (2 * e.a) := by
    have h1 : e.c * 2 ^ (e.a - 1) < 2 ^ e.a * 2 ^ (e.a - 1) :=
      Nat.mul_lt_mul_of_pos_right hc_lt (by positivity)
    have h2 : 2 ^ e.a * 2 ^ (e.a - 1) ≤ 2 ^ (2 * e.a) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
    exact lt_of_lt_of_le h1 h2
  rw [modPow_eq (2 * e.a) e.w (e.c * 2 ^ (e.a - 1)) e.val hm1 hexp] at hmp
  exact proth_prime hc_odd ha_pos hc_lt hmp

/-! ## Certified 144-Prime Table (`[257, 2^143)`) -/

/-- Exact 144 Proth prime entries matching `dim65_spec_verify.py` and the 576-byte `.rodata` table. -/
@[expose] public def prothPrimeTable : List ProthEntry := [
  ⟨1, 8, 3⟩, ⟨7, 6, 3⟩, ⟨3, 8, 11⟩, ⟨11, 7, 3⟩, ⟨21, 7, 13⟩, ⟨39, 7, 5⟩,
  ⟨37, 8, 3⟩, ⟨9, 11, 5⟩, ⟨71, 9, 3⟩, ⟨69, 10, 5⟩, ⟨65, 11, 3⟩, ⟨61, 12, 3⟩,
  ⟨115, 12, 3⟩, ⟨113, 13, 3⟩, ⟨27, 16, 5⟩, ⟨207, 14, 7⟩, ⟨51, 17, 5⟩, ⟨95, 17, 3⟩,
  ⟨11, 21, 3⟩, ⟨163, 18, 3⟩, ⟨39, 21, 7⟩, ⟨37, 22, 3⟩, ⟨277, 20, 3⟩, ⟨275, 21, 3⟩,
  ⟨33, 25, 5⟩, ⟨63, 25, 5⟩, ⟨125, 25, 3⟩, ⟨59, 27, 3⟩, ⟨449, 25, 3⟩, ⟨111, 28, 5⟩,
  ⟨211, 28, 3⟩, ⟨103, 30, 3⟩, ⟨3, 36, 11⟩, ⟨375, 30, 7⟩, ⟨175, 32, 3⟩, ⟨85, 34, 3⟩,
  ⟨5, 39, 3⟩, ⟨149, 35, 3⟩, ⟨567, 34, 29⟩, ⟨141, 37, 5⟩, ⟨135, 38, 11⟩, ⟨135, 39, 7⟩,
  ⟨505, 38, 3⟩, ⟨15, 44, 7⟩, ⟨115, 42, 3⟩, ⟨461, 41, 3⟩, ⟨27, 46, 7⟩, ⟨27, 47, 5⟩,
  ⟨203, 45, 3⟩, ⟨101, 47, 3⟩, ⟨393, 46, 5⟩, ⟨187, 48, 3⟩, ⟨367, 48, 3⟩, ⟨681, 48, 5⟩,
  ⟨161, 51, 3⟩, ⟨309, 51, 5⟩, ⟨143, 53, 3⟩, ⟨69, 55, 5⟩, ⟨131, 55, 3⟩, ⟨505, 54, 3⟩,
  ⟨123, 57, 5⟩, ⟨31, 60, 3⟩, ⟨237, 58, 7⟩, ⟨237, 59, 5⟩, ⟨897, 58, 7⟩, ⟨27, 64, 5⟩,
  ⟨207, 62, 7⟩, ⟨385, 62, 3⟩, ⟨365, 63, 3⟩, ⟨677, 63, 3⟩, ⟨1275, 63, 19⟩, ⟨599, 65, 3⟩,
  ⟨279, 67, 5⟩, ⟨545, 67, 3⟩, ⟨255, 69, 11⟩, ⟨967, 68, 3⟩, ⟨457, 70, 3⟩, ⟨447, 71, 5⟩,
  ⟨421, 72, 3⟩, ⟨1607, 71, 3⟩, ⟨25, 78, 3⟩, ⟨399, 75, 5⟩, ⟨385, 76, 3⟩, ⟨1461, 75, 7⟩,
  ⟨693, 77, 5⟩, ⟨1353, 77, 5⟩, ⟨1317, 78, 17⟩, ⟨661, 80, 3⟩, ⟨1255, 80, 3⟩, ⟨147, 84, 5⟩,
  ⟨1129, 82, 3⟩, ⟨263, 85, 3⟩, ⟨61, 88, 3⟩, ⟨227, 87, 3⟩, ⟨57, 90, 23⟩, ⟨27, 92, 5⟩,
  ⟨51, 92, 5⟩, ⟨813, 89, 5⟩, ⟨399, 91, 5⟩, ⟨373, 92, 3⟩, ⟨365, 93, 3⟩, ⟨1431, 92, 5⟩,
  ⟨43, 98, 3⟩, ⟨657, 95, 5⟩, ⟨315, 97, 11⟩, ⟨599, 97, 3⟩, ⟨577, 98, 3⟩, ⟨67, 102, 3⟩,
  ⟨261, 101, 5⟩, ⟨981, 100, 5⟩, ⟨477, 102, 11⟩, ⟨223, 104, 3⟩, ⟨1737, 102, 11⟩, ⟨105, 107, 11⟩,
  ⟨415, 106, 3⟩, ⟨1559, 105, 3⟩, ⟨1495, 106, 3⟩, ⟨705, 108, 7⟩, ⟨705, 109, 11⟩, ⟨329, 111, 3⟩,
  ⟨307, 112, 3⟩, ⟨1179, 111, 5⟩, ⟨1183, 112, 3⟩, ⟨1121, 113, 3⟩, ⟨141, 117, 5⟩, ⟨71, 119, 3⟩,
  ⟨267, 118, 7⟩, ⟨267, 119, 5⟩, ⟨521, 119, 3⟩, ⟨501, 120, 5⟩, ⟨483, 121, 5⟩, ⟨1843, 120, 3⟩,
  ⟨897, 122, 7⟩, ⟨1707, 122, 17⟩, ⟨199, 126, 3⟩, ⟨399, 126, 5⟩, ⟨793, 126, 3⟩, ⟨1473, 126, 5⟩,
  ⟨2769, 126, 5⟩, ⟨2675, 127, 3⟩, ⟨311, 131, 3⟩, ⟨1195, 130, 3⟩, ⟨147, 134, 11⟩, ⟨575, 133, 3⟩
]

private def checkConsecutive : List ProthEntry → Bool
  | [] => true
  | [_] => true
  | e1 :: e2 :: rest =>
    (e1.val < e2.val) && (100 * e2.val ≤ 202 * e1.val) && checkConsecutive (e2 :: rest)

private theorem checkConsecutive_spec :
    ∀ (l : List ProthEntry), checkConsecutive l = true →
      ∀ (i : Nat) (hi : i + 1 < l.length),
        l[i].val < l[i + 1].val ∧ 100 * l[i + 1].val ≤ 202 * l[i].val
  | [], _, i, hi => by simp at hi
  | [_], _, i, hi => by simp at hi
  | e1 :: e2 :: rest, hchk, i, hi => by
    unfold checkConsecutive at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hlt, hrat⟩, hrest⟩
    cases i with
    | zero => exact ⟨hlt, hrat⟩
    | succ j =>
      have hj : j + 1 < (e2 :: rest).length := by simpa using hi
      exact checkConsecutive_spec (e2 :: rest) hrest j hj

private theorem prothPrimeTable_all_check :
    prothPrimeTable.all checkProthEntry = true := by
  decide

private theorem prothPrimeTable_consecutive_check :
    checkConsecutive prothPrimeTable = true := by
  decide

private theorem prothPrimeTable_rodata_check :
    prothPrimeTable.all (fun e => e.c < 2 ^ 16 && e.a < 2 ^ 8 && e.w < 2 ^ 8) = true := by
  decide

public theorem prothPrimeTable_length : prothPrimeTable.length = 144 := by
  decide

public theorem prothPrimeTable_nonempty : prothPrimeTable ≠ [] := by
  decide

public theorem prothPrimeTable_all_prime :
    ∀ e ∈ prothPrimeTable, Nat.Prime e.val := by
  intro e he
  exact checkProthEntry_sound e (List.all_eq_true.mp prothPrimeTable_all_check e he)

public theorem prothPrimeTable_first :
    (prothPrimeTable.head prothPrimeTable_nonempty).val = 257 := by
  decide

public theorem prothPrimeTable_last_ge :
    2 ^ 142 ≤ (prothPrimeTable.getLast prothPrimeTable_nonempty).val := by
  decide

public theorem prothPrimeTable_last_lt :
    (prothPrimeTable.getLast prothPrimeTable_nonempty).val < 2 ^ 143 := by
  decide

public theorem prothPrimeTable_consecutive (i : Nat) (hi : i + 1 < prothPrimeTable.length) :
    prothPrimeTable[i].val < prothPrimeTable[i + 1].val ∧
    100 * prothPrimeTable[i + 1].val ≤ 202 * prothPrimeTable[i].val :=
  checkConsecutive_spec prothPrimeTable prothPrimeTable_consecutive_check i hi

public theorem prothPrimeTable_fits_rodata :
    ∀ e ∈ prothPrimeTable, e.c < 2 ^ 16 ∧ e.a < 2 ^ 8 ∧ e.w < 2 ^ 8 := by
  intro e he
  have h := List.all_eq_true.mp prothPrimeTable_rodata_check e he
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

/-- Bundled specification of the 144-entry Proth prime table (`dim65-spec.md §8.2`). -/
public theorem proth_prime_table_spec :
    prothPrimeTable.length = 144 ∧
    (∀ e ∈ prothPrimeTable, Nat.Prime e.val) ∧
    (prothPrimeTable.head prothPrimeTable_nonempty).val = 257 ∧
    2 ^ 142 ≤ (prothPrimeTable.getLast prothPrimeTable_nonempty).val ∧
    (prothPrimeTable.getLast prothPrimeTable_nonempty).val < 2 ^ 143 ∧
    (∀ (i : Nat) (hi : i + 1 < prothPrimeTable.length),
      prothPrimeTable[i].val < prothPrimeTable[i + 1].val ∧
      100 * prothPrimeTable[i + 1].val ≤ 202 * prothPrimeTable[i].val) ∧
    (∀ e ∈ prothPrimeTable, e.c < 2 ^ 16 ∧ e.a < 2 ^ 8 ∧ e.w < 2 ^ 8) :=
  ⟨prothPrimeTable_length, prothPrimeTable_all_prime, prothPrimeTable_first,
    prothPrimeTable_last_ge, prothPrimeTable_last_lt, prothPrimeTable_consecutive,
    prothPrimeTable_fits_rodata⟩

/-- Covering lemma: for any `X` with `257 ≤ X ≤ 2^142`, there is a prime entry `e` in
`prothPrimeTable` with `X ≤ e.val` and `100 * e.val ≤ 202 * X`. -/
public theorem exists_proth_prime_in_range {X : Nat} (hlo : 257 ≤ X) (hhi : X ≤ 2 ^ 142) :
    ∃ e ∈ prothPrimeTable, Nat.Prime e.val ∧ X ≤ e.val ∧ 100 * e.val ≤ 202 * X := by
  have hlen : 0 < prothPrimeTable.length := by rw [prothPrimeTable_length]; omega
  have hlast_ge : X ≤ prothPrimeTable[prothPrimeTable.length - 1].val := by
    have hget : prothPrimeTable[prothPrimeTable.length - 1] =
        prothPrimeTable.getLast prothPrimeTable_nonempty := by
      rw [List.getLast_eq_getElem]
    rw [hget]
    exact le_trans hhi prothPrimeTable_last_ge
  have hex : ∃ i : Nat, ∃ hi : i < prothPrimeTable.length, X ≤ prothPrimeTable[i].val :=
    ⟨prothPrimeTable.length - 1, by omega, hlast_ge⟩
  let i0 : Nat := Nat.find hex
  obtain ⟨hi0, hge0⟩ := Nat.find_spec hex
  refine ⟨prothPrimeTable[i0], List.getElem_mem hi0,
    prothPrimeTable_all_prime _ (List.getElem_mem hi0), hge0, ?_⟩
  by_cases h0 : i0 = 0
  · have hval0 : prothPrimeTable[i0].val = 257 := by
      have hhead : prothPrimeTable[0] = prothPrimeTable.head prothPrimeTable_nonempty := by
        rw [List.head_eq_getElem]
      have hidx : prothPrimeTable[i0] = prothPrimeTable[0] := by simp [h0]
      rw [hidx, hhead, prothPrimeTable_first]
    omega
  · let j : Nat := i0 - 1
    have hj_lt : j < i0 := by omega
    have hj_len : j < prothPrimeTable.length := lt_trans hj_lt hi0
    have hnot : ¬ X ≤ prothPrimeTable[j].val := by
      intro hj_ge
      exact Nat.find_min hex hj_lt ⟨hj_len, hj_ge⟩
    have hj_succ : j + 1 < prothPrimeTable.length := by omega
    have hrat := (prothPrimeTable_consecutive j hj_succ).2
    have heq : prothPrimeTable[i0] = prothPrimeTable[j + 1] := by
      congr 1; omega
    rw [heq]
    omega

end Submission.Math.ProthPrimes
