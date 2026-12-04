import RiscvCandidate.HermiteFactor

/-!
An integer-only logarithmic bound on the number of LLL swaps.
Every swap reduces a positive integer potential by a factor at most 77/96.
Six such swaps halve the potential. If the initial potential is below 2^k,
there cannot be 6*k consecutive swaps.

Connecting the potential to the LLL state and bounding machine cycles remain
separate obligations for the algorithm certificate.
-/

namespace HermiteSVP.RiscvCandidate

theorem swap_decay (potential : Nat → Nat) (count : Nat)
    (hstep : ∀ i : Nat, i < count → 96 * potential (i + 1) ≤ 77 * potential i) :
    96 ^ count * potential count ≤ 77 ^ count * potential 0 := by
  induction count with
  | zero => simp
  | succ count ih =>
    have hp := ih (fun i hi => hstep i (by omega))
    have hs := hstep count (by omega)
    calc
      96 ^ (count + 1) * potential (count + 1) =
          96 ^ count * (96 * potential (count + 1)) := by ring
      _ ≤ 96 ^ count * (77 * potential count) := Nat.mul_le_mul_left _ hs
      _ = 77 * (96 ^ count * potential count) := by ring
      _ ≤ 77 * (77 ^ count * potential 0) := Nat.mul_le_mul_left _ hp
      _ = 77 ^ (count + 1) * potential 0 := by ring

theorem six_swap_halving {before after : Nat}
    (h : 96 ^ 6 * after ≤ 77 ^ 6 * before) : 2 * after ≤ before := by
  norm_num at h
  omega

theorem halving_decay (potential : Nat → Nat) (count : Nat)
    (hstep : ∀ i : Nat, i < count → 2 * potential (i + 1) ≤ potential i) :
    2 ^ count * potential count ≤ potential 0 := by
  induction count with
  | zero => simp
  | succ count ih =>
    have hp := ih (fun i hi => hstep i (by omega))
    calc
      2 ^ (count + 1) * potential (count + 1) =
          2 ^ count * (2 * potential (count + 1)) := by ring
      _ ≤ 2 ^ count * potential count :=
        Nat.mul_le_mul_left _ (hstep count (by omega))
      _ ≤ potential 0 := hp

theorem no_six_times_bit_bound_swaps (potential : Nat → Nat) (bits : Nat)
    (hinitial : potential 0 < 2 ^ bits)
    (hfinal : 0 < potential (6 * bits))
    (hstep : ∀ i : Nat, i < 6 * bits → 96 * potential (i + 1) ≤ 77 * potential i) :
    False := by
  have hblocks : ∀ i : Nat, i < bits →
      2 * potential (6 * (i + 1)) ≤ potential (6 * i) := by
    intro i hi
    have hp := swap_decay (fun j => potential (6 * i + j)) 6 (by
      intro j hj
      simpa only [Nat.add_assoc] using hstep (6 * i + j) (by omega))
    have hh := six_swap_halving hp
    convert hh using 1 <;> congr 1
  have hdecay := halving_decay (fun i => potential (6 * i)) bits hblocks
  have hlow : 2 ^ bits ≤ 2 ^ bits * potential (6 * bits) := by
    exact Nat.le_mul_of_pos_right _ hfinal
  have : 2 ^ bits ≤ potential 0 := hlow.trans (by simpa using hdecay)
  omega

end HermiteSVP.RiscvCandidate
