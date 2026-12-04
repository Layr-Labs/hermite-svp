import RiscvCandidate.NQRun

/-!
Arithmetic of the probe-free nearest-quotient block. The block reads the limbs of `V = |a|`
directly and works with `A = 2V`:

* the top window `⌊A·2^s / B^(L-1)⌋` is formed from the limbs of `V` with the shift `s + 1`
  (`top_shift'` allows a shift of 32);
* the correction compares `A` with `qh·D + n` by a signed carry chain
  `c_0 = -n`, `c_(i+1) = ⌊(2·V_i - qh·D_i + c_i) / B⌋`, so that
  `A < qh·D + n ↔ 2·⌊V / B^L⌋ + c_L < 0` (`chainD_final`).
-/
namespace HermiteSVP.RiscvCandidate.NQMath

open ExactDivMath

theorem pow32_split' (s : Nat) (hs : s ≤ 32) : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
  rw [← pow_add]; congr 1; omega

/-- `top_shift` for shifts up to 32. -/
theorem top_shift' (V e s : ℕ) (hs : s ≤ 32) (he : 1 ≤ e) :
    V * 2 ^ s / B ^ e = V / B ^ e * 2 ^ s + V / B ^ (e - 1) % B / 2 ^ (32 - s) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hBf : 0 < B ^ f := pow_pos B_pos f
  have hB : B = 2 ^ s * 2 ^ (32 - s) := pow32_split' s hs
  have h2s : 0 < 2 ^ s := by positivity
  have h2t : 0 < 2 ^ (32 - s) := by positivity
  set W := V / B ^ f with hW
  set r := V % B ^ f with hr
  have hrl : r < B ^ f := Nat.mod_lt _ hBf
  have hV : V * 2 ^ s = W * 2 ^ s * B ^ f + r * 2 ^ s := by
    have := Nat.div_add_mod V (B ^ f)
    rw [← hW, ← hr] at this
    calc V * 2 ^ s = (B ^ f * W + r) * 2 ^ s := by rw [this]
      _ = _ := by ring
  set y := r * 2 ^ s / B ^ f with hy
  have hyl : y < 2 ^ s := by
    rw [hy, Nat.div_lt_iff_lt_mul hBf]
    calc r * 2 ^ s < B ^ f * 2 ^ s := Nat.mul_lt_mul_of_pos_right hrl h2s
      _ = 2 ^ s * B ^ f := by ring
  have step1 : V * 2 ^ s / B ^ f = W * 2 ^ s + y := by
    rw [hV, Nat.add_comm, Nat.add_mul_div_right _ _ hBf, Nat.add_comm]
  have hWB := Nat.div_add_mod W B
  have step2 : W * 2 ^ s + y = (W / B * 2 ^ s) * B + (W % B * 2 ^ s + y) := by
    calc W * 2 ^ s + y = (B * (W / B) + W % B) * 2 ^ s + y := by rw [hWB]
      _ = _ := by ring
  have step3 : (W % B * 2 ^ s + y) / B = W % B / 2 ^ (32 - s) := by
    rw [hB, ← Nat.div_div_eq_div_mul, Nat.mul_comm (W % (2 ^ s * 2 ^ (32 - s))) (2 ^ s),
      Nat.mul_add_div h2s, Nat.div_eq_of_lt hyl, Nat.add_zero]
  rw [pow_succ, ← Nat.div_div_eq_div_mul, step1, step2, Nat.add_comm, Nat.add_mul_div_right _ _ B_pos,
    step3, Nat.div_div_eq_div_mul, ← pow_succ, Nat.add_comm]

/-- The signed multiply-compare carry chain over the limbs of `V` (doubled) and `D`. -/
def chainD (qh : ℕ) (Df Vf : ℕ → ℕ) (n : ℕ) : ℕ → ℤ
  | 0 => -(n : ℤ)
  | i + 1 => (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ) + chainD qh Df Vf n i) / (B : ℤ)

theorem chainD_spec (qh D V n : ℕ) (Df Vf : ℕ → ℕ) (hDf : ∀ i, Df i = D / B ^ i % B)
    (hVf : ∀ i, Vf i = V / B ^ i % B) :
    ∀ i, chainD qh Df Vf n i =
      (2 * ((V % B ^ i : ℕ) : ℤ) - (qh : ℤ) * ((D % B ^ i : ℕ) : ℤ) - n) / ((B : ℤ) ^ i)
  | 0 => by simp [chainD]
  | i + 1 => by
    have ih := chainD_spec qh D V n Df Vf hDf hVf i
    have hBi : (0 : ℤ) < (B : ℤ) ^ i := by exact_mod_cast pow_pos B_pos i
    have hB : (0 : ℤ) < (B : ℤ) := by exact_mod_cast B_pos
    have hDsplit : D % B ^ (i + 1) = D / B ^ i % B * B ^ i + D % B ^ i := by
      rw [pow_succ, Nat.mod_mul, Nat.add_comm]; ring
    have hVsplit : V % B ^ (i + 1) = V / B ^ i % B * B ^ i + V % B ^ i := by
      rw [pow_succ, Nat.mod_mul, Nat.add_comm]; ring
    show (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ) + chainD qh Df Vf n i) / (B : ℤ) = _
    rw [ih, hDsplit, hVsplit, ← hDf i, ← hVf i]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
    generalize ((V % B ^ i : ℕ) : ℤ) = x
    generalize ((D % B ^ i : ℕ) : ℤ) = y
    have e : 2 * ((Vf i : ℤ) * (B : ℤ) ^ i + x) - (qh : ℤ) * ((Df i : ℤ) * (B : ℤ) ^ i + y) - n =
        (2 * x - (qh : ℤ) * y - n) + (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ)) * (B : ℤ) ^ i := by ring
    rw [e, pow_succ, ← Int.ediv_ediv_of_nonneg (le_of_lt hBi), Int.add_mul_ediv_right _ _ (ne_of_gt hBi)]
    congr 1
    ring

/-- The final comparison of the chain decides `2V < qh · D + n`. -/
theorem chainD_final (qh D V n L : ℕ) (Df Vf : ℕ → ℕ) (hDf : ∀ i, Df i = D / B ^ i % B)
    (hVf : ∀ i, Vf i = V / B ^ i % B) (hD : D < B ^ L) :
    (2 * V < qh * D + n ↔ 2 * ((V / B ^ L : ℕ) : ℤ) + chainD qh Df Vf n L < 0) := by
  rw [chainD_spec qh D V n Df Vf hDf hVf L, Nat.mod_eq_of_lt hD]
  have hBL : (0 : ℤ) < (B : ℤ) ^ L := by exact_mod_cast pow_pos B_pos L
  have split : (V : ℤ) = ((V / B ^ L : ℕ) : ℤ) * (B : ℤ) ^ L + ((V % B ^ L : ℕ) : ℤ) := by
    have := Nat.div_add_mod V (B ^ L)
    have h : ((B ^ L * (V / B ^ L) + V % B ^ L : ℕ) : ℤ) = (V : ℤ) := by rw [this]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h
    linarith
  set X : ℤ := 2 * ((V % B ^ L : ℕ) : ℤ) - (qh : ℤ) * (D : ℤ) - n
  set c := X / (B : ℤ) ^ L
  have hc := Int.mul_ediv_add_emod X ((B : ℤ) ^ L)
  have r0 := Int.emod_nonneg X (ne_of_gt hBL)
  have r1 := Int.emod_lt_of_pos X hBL
  have whole : 2 * (V : ℤ) - (qh : ℤ) * D - n = (2 * ((V / B ^ L : ℕ) : ℤ) + c) * (B : ℤ) ^ L + X % (B : ℤ) ^ L := by
    rw [split]; simp only [c, X] at hc ⊢; linarith
  have iff1 : 2 * V < qh * D + n ↔ 2 * (V : ℤ) - (qh : ℤ) * D - n < 0 := by
    constructor
    · intro h; have : ((2 * V : ℕ) : ℤ) < ((qh * D + n : ℕ) : ℤ) := by exact_mod_cast h
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at this; linarith
    · intro h; have : ((2 * V : ℕ) : ℤ) < ((qh * D + n : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact_mod_cast this
  rw [iff1, whole]
  constructor
  · intro h
    by_contra hc'
    push_neg at hc'
    have : 0 ≤ (2 * ((V / B ^ L : ℕ) : ℤ) + c) * (B : ℤ) ^ L := mul_nonneg hc' (le_of_lt hBL)
    linarith
  · intro h
    have h1 : 2 * ((V / B ^ L : ℕ) : ℤ) + c ≤ -1 := by omega
    have : (2 * ((V / B ^ L : ℕ) : ℤ) + c) * (B : ℤ) ^ L ≤ -1 * (B : ℤ) ^ L :=
      mul_le_mul_of_nonneg_right h1 (le_of_lt hBL)
    linarith

/-- The chain carries stay in `[-(qh+1), 1]`. -/
theorem chainD_bounds (qh n : ℕ) (hn : n ≤ 1) (Df Vf : ℕ → ℕ) (hD : ∀ j, Df j < B) (hV : ∀ j, Vf j < B) :
    ∀ i, -((qh : ℤ) + 1) ≤ chainD qh Df Vf n i ∧ chainD qh Df Vf n i ≤ 1
  | 0 => by simp only [chainD]; constructor <;> omega
  | i + 1 => by
    obtain ⟨lo, hi⟩ := chainD_bounds qh n hn Df Vf hD hV i
    have hB : (0 : ℤ) < (B : ℤ) := by exact_mod_cast B_pos
    have dB : (Df i : ℤ) ≤ (B : ℤ) - 1 := by have := hD i; omega
    have vB : (Vf i : ℤ) ≤ (B : ℤ) - 1 := by have := hV i; omega
    have d0 : (0 : ℤ) ≤ Df i := Int.natCast_nonneg _
    have v0 : (0 : ℤ) ≤ Vf i := Int.natCast_nonneg _
    have q0 : (0 : ℤ) ≤ qh := Int.natCast_nonneg _
    have p1 : (qh : ℤ) * Df i ≤ (qh : ℤ) * ((B : ℤ) - 1) := mul_le_mul_of_nonneg_left dB q0
    have p0 : (0 : ℤ) ≤ (qh : ℤ) * Df i := mul_nonneg q0 d0
    show -((qh : ℤ) + 1) ≤ (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ) + chainD qh Df Vf n i) / (B : ℤ) ∧
      (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ) + chainD qh Df Vf n i) / (B : ℤ) ≤ 1
    constructor
    · rw [Int.le_ediv_iff_mul_le hB]
      nlinarith
    · have : (2 * (Vf i : ℤ) - (qh : ℤ) * (Df i : ℤ) + chainD qh Df Vf n i) < 2 * (B : ℤ) := by linarith
      have h2 := Int.ediv_lt_of_lt_mul hB (show _ < 2 * (B : ℤ) from this)
      omega

end HermiteSVP.RiscvCandidate.NQMath
