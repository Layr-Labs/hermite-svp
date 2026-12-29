import Submission.BKZDepPotentialAll
namespace HermiteSVP.FP
open HermiteSVP.Gen
set_option maxHeartbeats 0
set_option exponentiation.threshold 4096

def depFuelBound : Nat := 693*(28016+1)

/-- The finite budget follows from the same rational contraction as the
machine comparison, without constructing a sequence of millions of swaps. -/
theorem depFuel_witness {p b : Nat} (hp : p ≤ 2^b) :
    999^(693*(b+1))*p < 1000^(693*(b+1)) := by
  have hh : (2*999^693)^(b+1) < (1000^693)^(b+1) :=
    Nat.pow_lt_pow_left contraction693 (by omega)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hh
  have h1 : p ≤ (2 : Nat)^(b+1) := hp.trans (Nat.pow_le_pow_right (by decide) (by omega))
  exact (Nat.mul_le_mul_left _ h1).trans_lt (by rwa [Nat.mul_comm] at hh)

private theorem depFuel_exists_aux {p b : Nat} (hp : p ≤ 2^b) :
    ∃ t : Nat, 999^t*p < 1000^t :=
  ⟨693*(b+1), depFuel_witness hp⟩

theorem depFuel_exists {p : Nat} (hp : p ≤ 2^28016) :
    ∃ t : Nat, 999^t*p < 1000^t :=
  @depFuel_exists_aux p 28016 hp

noncomputable def depFuel (p : Nat) (hp : p ≤ 2^28016) : Nat := Nat.find (depFuel_exists hp)

private theorem depFuel_le_aux {p b : Nat} (hp : p ≤ 2^b) :
    Nat.find (depFuel_exists_aux hp) ≤ 693*(b+1) :=
  Nat.find_min' (depFuel_exists_aux hp) (depFuel_witness hp)

theorem depFuel_le {p : Nat} (hp : p ≤ 2^28016) : depFuel p hp ≤ depFuelBound :=
  @depFuel_le_aux p 28016 hp

/-- A positive potential needs at least one unit of fuel, and every
machine swap decreases the fuel by at least one. -/
theorem depFuel_pos {p : Nat} (hp : p ≤ 2^28016) (hpos : 0 < p) : 0 < depFuel p hp := by
  have hh := Nat.find_spec (depFuel_exists hp)
  change 999^(depFuel p hp)*p < 1000^(depFuel p hp) at hh
  by_contra h
  have he : depFuel p hp = 0 := by omega
  rw [he] at hh
  simp at hh
  omega

theorem depFuel_swap {p q : Nat} (hp : p ≤ 2^28016) (hq : q ≤ 2^28016)
    (hpos : 0 < p) (h : 1000*q ≤ 999*p) : depFuel q hq < depFuel p hp := by
  let t := depFuel p hp
  have ht : 0 < t := depFuel_pos hp hpos
  have hspec := Nat.find_spec (depFuel_exists hp)
  change 999^t*p < 1000^t at hspec
  have he : t = t-1+1 := by omega
  rw [he,Nat.pow_succ,Nat.pow_succ] at hspec
  have h1 : 1000*(999^(t-1)*q) ≤ 999^(t-1)*(999*p) := by
    calc 1000*(999^(t-1)*q) = 999^(t-1)*(1000*q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ h
  have h2 : 1000*(999^(t-1)*q) < 1000*(1000^(t-1)) := by
    apply h1.trans_lt
    simpa only [Nat.mul_assoc,Nat.mul_comm 1000] using hspec
  have hh : 999^(t-1)*q < 1000^(t-1) := Nat.lt_of_mul_lt_mul_left h2
  have hf : depFuel q hq ≤ t-1 := Nat.find_min' (depFuel_exists hq) hh
  omega

#print axioms depFuel_swap
#print axioms depFuel_le
end HermiteSVP.FP
