import TuringCandidate.AlgoProg
import TuringCandidate.SlicerProg
import TuringCandidate.TablesProg

/-!
# `AlgorithmSpec`

The structured program outputs the encoding of `answer B` within
`5·10⁹ (ℓ+1)¹¹ 8ⁿ` instructions, where `ℓ` is the input length.
-/

namespace HermiteSVP.Candidate

open HermiteSVP

private theorem size_two_pow (L : ℕ) : Nat.size (2 ^ L) ≤ L + 1 :=
  Nat.size_le.2 (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self L))

private theorem size_le (a : ℕ) : Nat.size a ≤ a :=
  Nat.size_le.2 Nat.lt_two_pow_self

private theorem size_mul (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-- The instruction budget is single-exponential in the dimension. -/
theorem algoCost_le (n L : ℕ) (hnL : n ≤ L) :
    algoCost tablesCost n L ≤ 5 * 10 ^ 9 * (L + 1) ^ 11 * 8 ^ n := by
  set M := L + 1 with hM
  have hM1 : 1 ≤ M := by omega
  have h8 : 1 ≤ 8 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hn1 : n + 1 ≤ M := by omega
  have hJ1 : 8 * L ^ 2 + 1 ≤ 8 * M ^ 2 := by rw [hM]; nlinarith
  have hsz : Nat.size (2 ^ L) ≤ L + 1 := size_two_pow L
  have hB : 8 * L ^ 2 + Nat.size (2 ^ L) + n + 2 ≤ 8 * M ^ 2 := by rw [hM]; nlinarith
  have hT : tablesCost n (8 * L ^ 2) (2 ^ L) ≤ 10 ^ 6 * M ^ 3 * (8 * M ^ 2) ^ 2 * (8 * M ^ 2) ^ 2 * 8 ^ n := by
    unfold tablesCost
    gcongr
  have hT' : 10 ^ 6 * M ^ 3 * (8 * M ^ 2) ^ 2 * (8 * M ^ 2) ^ 2 * 8 ^ n = 4096000000 * (M ^ 11 * 8 ^ n) := by
    ring
  have hsn : Nat.size (n * n * 2 ^ L) + 2 ≤ 5 * M := by
    have h1 := size_mul (n * n) (2 ^ L)
    have h2 := size_mul n n
    have h3 := size_le n
    omega
  have h2n : 2 ^ n ≤ 8 ^ n := Nat.pow_le_pow_left (by norm_num) n
  have hO : 2000 * (n + 1) * 2 ^ n * (Nat.size (n * n * 2 ^ L) + 2) ≤ 2000 * M * 8 ^ n * (5 * M) := by
    gcongr
  have hO' : 2000 * M * 8 ^ n * (5 * M) = 10000 * (M ^ 2 * 8 ^ n) := by ring
  have hpow : ∀ a, a ≤ 11 → M ^ a ≤ M ^ 11 := fun a ha => Nat.pow_le_pow_right hM1 ha
  have hM11 : 1 ≤ M ^ 11 := Nat.one_le_pow _ _ hM1
  have hX : 1 ≤ M ^ 11 * 8 ^ n := Nat.mul_pos hM11 h8
  have hM2 : M ^ 2 * 8 ^ n ≤ M ^ 11 * 8 ^ n := Nat.mul_le_mul_right _ (hpow 2 (by norm_num))
  have hML : M ≤ M ^ 11 * 8 ^ n := by
    calc M = M ^ 1 * 1 := by ring
      _ ≤ M ^ 11 * 8 ^ n := Nat.mul_le_mul (hpow 1 (by norm_num)) h8
  have hszL : Nat.size L ≤ M := by have := size_le L; omega
  unfold algoCost
  have e : 5 * 10 ^ 9 * M ^ 11 * 8 ^ n = 5000000000 * (M ^ 11 * 8 ^ n) := by ring
  rw [e]
  rw [hT'] at hT
  rw [hO'] at hO
  generalize M ^ 11 * 8 ^ n = X at *
  generalize M ^ 2 * 8 ^ n = Y at *
  generalize tablesCost n (8 * L ^ 2) (2 ^ L) = T at *
  generalize 2000 * (n + 1) * 2 ^ n * (Nat.size (n * n * 2 ^ L) + 2) = O at *
  omega

theorem algorithmSpec : AlgorithmSpec := by
  refine ⟨5 * 10 ^ 9, 11, fun n hn B hdet => ?_⟩
  obtain ⟨s', t, hex, hout, ht⟩ :=
    algorithm_run tablesCost
      (fun hn cols hI J hfar β hβ s hc hcols hJ hcount hpar =>
        tablesS_spec slicerSpec hn cols hI J hfar β hβ s hc hcols hJ hcount hpar)
      (fun hn cols hI J hfar β hβ => tableUpTo_entry_bound hn cols hI J hfar β hβ) hn B hdet
  exact ⟨s', t, hex, hout, le_trans ht (algoCost_le n _ (dim_le_length B))⟩

end HermiteSVP.Candidate
