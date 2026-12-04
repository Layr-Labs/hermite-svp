import RiscvCandidate.AxpyMath

/-!
Arithmetic model of the fused pivot update `ν[k][j] ← ν[k][j] - q·d_(j+1)` computed inside the
nearest-quotient block: one signed-carry pass over the divisor's limbs computing
`σ·a_t + e·d_t + c` digit by digit, with `(σ, e) = (1, -m)` or `(-1, m)`.
-/
namespace HermiteSVP.RiscvCandidate.PivotFold

open HermiteSVP.RiscvCandidate ExactDivMath AxpyMath

/-- `t` signed steps of `σ·a + e·d` with a signed carry. -/
def fc (af df : ℕ → ℕ) (σ e : ℤ) : ℕ → (ℕ → ℕ) × ℤ
  | 0 => (fun _ => 0, 0)
  | t + 1 =>
    let s : ℤ := σ * (af t : ℤ) + e * (df t : ℤ) + (fc af df σ e t).2
    (Function.update (fc af df σ e t).1 t (s % 4294967296).toNat, s / 4294967296)

theorem fc_spec (af df : ℕ → ℕ) (σ e : ℤ) (E : ℕ) (ha : ∀ x, af x < B) (hd : ∀ x, df x < B)
    (hσ : σ = 1 ∨ σ = -1) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) :
    ∀ t, ((arrVal (fc af df σ e t).1 t : ℤ) + (fc af df σ e t).2 * (B : ℤ) ^ t =
        σ * arrVal af t + e * arrVal df t) ∧
      (∀ x, (fc af df σ e t).1 x < B) ∧
      -((E : ℤ) + 1) ≤ (fc af df σ e t).2 ∧ (fc af df σ e t).2 ≤ E + 1 := by
  intro t
  induction t with
  | zero => simp [fc, arrVal, B_pos]; omega
  | succ t ih =>
    obtain ⟨value, digits, c1, c2⟩ := ih
    set c := (fc af df σ e t).2 with hc
    set W := (fc af df σ e t).1 with hW
    have hat := ha t
    have hdt := hd t
    rw [B_eq] at hat hdt
    have p_le : e * (df t : ℤ) ≤ E * 4294967295 := by
      have : (df t : ℤ) ≤ 4294967295 := by omega
      have : (0 : ℤ) ≤ df t := by positivity
      nlinarith
    have p_ge : -(E * 4294967295 : ℤ) ≤ e * (df t : ℤ) := by
      have : (df t : ℤ) ≤ 4294967295 := by omega
      have : (0 : ℤ) ≤ df t := by positivity
      nlinarith
    have s_le : σ * (af t : ℤ) ≤ 4294967295 := by rcases hσ with h | h <;> subst h <;> omega
    have s_ge : -4294967295 ≤ σ * (af t : ℤ) := by rcases hσ with h | h <;> subst h <;> omega
    set p := e * (df t : ℤ) with hp
    set u := σ * (af t : ℤ) with hu
    refine ⟨?_, ?_, ?_, ?_⟩
    · show ((arrVal (Function.update W t _) (t + 1) : ℕ) : ℤ) + _ * _ = _
      rw [arrVal_update_succ]
      push_cast
      rw [emod_toNat, arrVal, arrVal]
      push_cast
      have split := Int.emod_add_mul_ediv (u + p + c) 4294967296
      rw [pow_succ]
      have hB : ((B : ℕ) : ℤ) = 4294967296 := B_int
      have e2 : (fc af df σ e (t + 1)).2 = (u + p + c) / 4294967296 := rfl
      rw [e2]
      rw [hB] at value ⊢
      linear_combination value + (4294967296 : ℤ) ^ t * split
    · exact update_lt W t _ digits
    · show -((E : ℤ) + 1) ≤ (u + p + c) / 4294967296
      omega
    · show (u + p + c) / 4294967296 ≤ E + 1
      omega

theorem fc_stable (af df : ℕ → ℕ) (σ e : ℤ) (t : ℕ) :
    ∀ k x, x < t → (fc af df σ e (t + k)).1 x = (fc af df σ e t).1 x
  | 0, _, _ => rfl
  | k + 1, x, hx => by
    show Function.update (fc af df σ e (t + k)).1 (t + k) _ x = _
    rw [Function.update_of_ne (by omega), fc_stable af df σ e t k x hx]

/-- The digits after the final (carry-free) step at position `t`. -/
def fd (af df : ℕ → ℕ) (σ e : ℤ) (t : ℕ) : ℕ → ℕ :=
  Function.update (fc af df σ e t).1 t
    ((σ * (af t : ℤ) + e * (df t : ℤ) + (fc af df σ e t).2) % 4294967296).toNat

theorem fd_lt (af df : ℕ → ℕ) (σ e : ℤ) (E : ℕ) (ha : ∀ x, af x < B) (hd : ∀ x, df x < B)
    (hσ : σ = 1 ∨ σ = -1) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (t : ℕ) :
    ∀ x, fd af df σ e t x < B :=
  update_lt _ t _ (fc_spec af df σ e E ha hd hσ he1 he2 t).2.1

/-- The final digits represent `σ·a + e·d` modulo `B^(t+1)`: when that value is known to lie in
`[0, B^(t+1))`, the digits represent it exactly. -/
theorem fd_value (af df : ℕ → ℕ) (σ e : ℤ) (E : ℕ) (ha : ∀ x, af x < B) (hd : ∀ x, df x < B)
    (hσ : σ = 1 ∨ σ = -1) (he1 : -(E : ℤ) ≤ e) (he2 : e ≤ E) (t : ℕ) (V : ℤ)
    (hV0 : 0 ≤ V) (hV1 : V < (B : ℤ) ^ (t + 1))
    (cong : ∃ z : ℤ, V = σ * arrVal af (t + 1) + e * arrVal df (t + 1) + z * (B : ℤ) ^ (t + 1)) :
    (arrVal (fd af df σ e t) (t + 1) : ℤ) = V := by
  obtain ⟨value, _, _, _⟩ := fc_spec af df σ e E ha hd hσ he1 he2 t
  obtain ⟨z, hz⟩ := cong
  set c := (fc af df σ e t).2
  set W := (fc af df σ e t).1
  set s : ℤ := σ * (af t : ℤ) + e * (df t : ℤ) + c with hs
  have hB : ((B : ℕ) : ℤ) = 4294967296 := B_int
  have split := Int.emod_add_mul_ediv s 4294967296
  have dig : (((s % 4294967296).toNat : ℕ) : ℤ) = s % 4294967296 := emod_toNat s
  have X : (arrVal (fd af df σ e t) (t + 1) : ℤ) = arrVal W t + (s % 4294967296) * (B : ℤ) ^ t := by
    unfold fd
    rw [arrVal_update_succ]
    push_cast
    rw [dig]
  have Xlt : (arrVal (fd af df σ e t) (t + 1) : ℤ) < (B : ℤ) ^ (t + 1) := by
    have := arrVal_lt (fd af df σ e t) (t + 1)
      (fun x _ => fd_lt af df σ e E ha hd hσ he1 he2 t x)
    exact_mod_cast this
  have X0 : (0 : ℤ) ≤ arrVal (fd af df σ e t) (t + 1) := by positivity
  -- the represented value differs from V by a multiple of B^(t+1)
  have diff : (arrVal (fd af df σ e t) (t + 1) : ℤ) =
      V - (z + s / 4294967296) * (B : ℤ) ^ (t + 1) := by
    rw [X, hz]
    rw [arrVal, arrVal] at *
    push_cast
    rw [hB] at value ⊢
    rw [pow_succ]
    linear_combination value + (4294967296 : ℤ) ^ t * split
  set w := z + s / 4294967296
  have Bpos : (0 : ℤ) < (B : ℤ) ^ (t + 1) := pow_pos (by exact_mod_cast B_pos) _
  rcases lt_trichotomy w 0 with h | h | h
  · have : (1 : ℤ) * (B : ℤ) ^ (t + 1) ≤ -w * (B : ℤ) ^ (t + 1) :=
      mul_le_mul_of_nonneg_right (by omega) Bpos.le
    nlinarith
  · rw [diff, h]; ring
  · have : (1 : ℤ) * (B : ℤ) ^ (t + 1) ≤ w * (B : ℤ) ^ (t + 1) :=
      mul_le_mul_of_nonneg_right (by omega) Bpos.le
    nlinarith

end HermiteSVP.RiscvCandidate.PivotFold
