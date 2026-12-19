import Submission.Digit32Cell
import Submission.Digit32Normalization

namespace HermiteSVP.Lll.Digit32CompareMath
open RiscvZkvm.Rv64 Digit32
set_option maxHeartbeats 1000000

/-- A differing high digit determines the ordering regardless of the lower digits. -/
theorem high_lt (us vs : List Word) (u v : Word)
    (same : us.length=vs.length) (hu : Digits us) (hv : Digits vs) (less : u.toNat<v.toNat) :
    value (us++[u])<value (vs++[v]) := by
  have ub := value_bound us hu
  have vb := value_bound vs hv
  have scalePositive : 0<base^us.length := pow_pos (by decide) _
  have scaled := Nat.mul_le_mul_left (base^us.length) (show u.toNat+1≤v.toNat from less)
  rw [value_append,value_append]
  change value us+base^us.length*u.toNat<value vs+base^vs.length*v.toNat
  rw [← same] at vb ⊢
  nlinarith

theorem high_eq_lt (us vs : List Word) (u v : Word) (same : us.length=vs.length) (equal : u=v) :
    (value (us++[u])<value (vs++[v])) ↔ value us<value vs := by
  rw [equal,value_append,value_append,← same]
  omega

theorem high_eq_eq (us vs : List Word) (u v : Word) (same : us.length=vs.length) (equal : u=v) :
    (value (us++[u])=value (vs++[v])) ↔ value us=value vs := by
  rw [equal,value_append,value_append,← same]
  omega

theorem high_lt_iff (us vs : List Word) (u v : Word)
    (same : us.length=vs.length) (hu : Digits us) (hv : Digits vs) :
    value (us++[u])<value (vs++[v]) ↔ u.toNat<v.toNat ∨ (u=v ∧ value us<value vs) := by
  rcases lt_trichotomy u.toNat v.toNat with less | equal | greater
  · exact iff_of_true (high_lt us vs u v same hu hv less) (Or.inl less)
  · have eq : u=v := BitVec.eq_of_toNat_eq equal
    rw [high_eq_lt us vs u v same eq]
    simp only [eq,lt_self_iff_false,false_or,true_and]
  · have opposite := high_lt vs us v u same.symm hv hu greater
    constructor
    · intro impossible;omega
    · rintro (impossible | ⟨eq,_⟩)
      · omega
      · subst v;omega

theorem high_eq_iff (us vs : List Word) (u v : Word)
    (same : us.length=vs.length) (hu : Digits us) (hv : Digits vs) :
    value (us++[u])=value (vs++[v]) ↔ u=v ∧ value us=value vs := by
  rcases lt_trichotomy u.toNat v.toNat with less | equal | greater
  · have different := high_lt us vs u v same hu hv less
    constructor
    · intro impossible;omega
    · rintro ⟨eq,_⟩;subst v;omega
  · have eq : u=v := BitVec.eq_of_toNat_eq equal
    rw [high_eq_eq us vs u v same eq]
    simp only [eq,true_and]
  · have different := high_lt vs us v u same.symm hv hu greater
    constructor
    · intro impossible;omega
    · rintro ⟨eq,_⟩;subst v;omega

/-- Canonical nonzero words have the expected lower bound from their used length. -/
theorem nonzero_last_lower (ws : List Word) (nonempty : ws≠[]) (last : ws.getLast?≠some 0) :
    base^(ws.length-1)≤value ws := by
  induction ws with
  | nil => exact (nonempty rfl).elim
  | cons w ws ih =>
    cases ws with
    | nil =>
      have wordNonzero : w≠0 := by simpa only [List.getLast?_singleton,ne_eq,Option.some.injEq] using last
      have positive : 0<w.toNat := by
        by_contra no
        have zero : w.toNat=0 := by omega
        exact wordNonzero (BitVec.eq_of_toNat_eq zero)
      change 1≤w.toNat+base*0
      omega
    | cons v vs =>
      have tailLast : (v::vs).getLast?≠some 0 := by simpa only [List.getLast?_cons_cons] using last
      have lower := ih (by simp) tailLast
      change base^vs.length≤value (v::vs) at lower
      change base^(vs.length+1)≤w.toNat+base*value (v::vs)
      rw [Nat.pow_succ]
      exact le_trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left base lower) (Nat.le_add_left _ _)

theorem longer_gt (us vs : List Word) (nonempty : us≠[]) (hu : Digits us)
    (canonical : Digit32Cell.Canonical vs) (longer : us.length<vs.length) : value us<value vs := by
  have bound := value_bound us hu
  rcases canonical with zero | ⟨vnonempty,last⟩
  · subst vs
    have positive := List.length_pos_iff.mpr nonempty
    simp only [List.length_singleton] at longer
    omega
  · have lower := nonzero_last_lower vs vnonempty last
    have exponents : us.length≤vs.length-1 := by omega
    have monotone : base^us.length≤base^(vs.length-1) := Nat.pow_le_pow_right (by decide) exponents
    omega

end HermiteSVP.Lll.Digit32CompareMath
