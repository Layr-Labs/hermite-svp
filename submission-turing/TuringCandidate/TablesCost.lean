import TuringCandidate.TablesRank

/-!
# The instruction budget of the table construction

The budgets of `makeRep`, `makeEntry`, `makeTable`, `makeRank` are added up over all ranks and
bounded by the closed form `tablesCost`.
-/

namespace HermiteSVP.Candidate

/-- The exact budget that comes out of the verification of the rank loop. -/
def tablesCostRaw (n J X : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, (rankCost n J (j + 1) X + 12 + 3) + 11

/-- Instruction budget of the table construction. -/
def tablesCost (n J β : ℕ) : ℕ :=
  10 ^ 6 * (n + 1) ^ 3 * (J + 1) ^ 2 * (J + Nat.size β + n + 2) ^ 2 * 8 ^ n

theorem rankCost_mono {n J k X : ℕ} (hk : k ≤ n) : rankCost n J k X ≤ rankCost n J n X := by
  unfold rankCost tableCost entryCost_tb repCost slicerCost
  have h1 : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hk
  have h2 : 2 ^ k - 1 ≤ 2 ^ n - 1 := Nat.sub_le_sub_right h1 1
  gcongr

/-- One rank costs at most `16232 (J + 1) (n + 1)² 8ⁿ W²`, `W` the bit length. -/
theorem rankCost_le {n : ℕ} (hn : 0 < n) (J X : ℕ) :
    rankCost n J n X ≤
      16232 * ((J + 1) * ((n + 1) ^ 2 * (2 ^ n) ^ 3 * (Nat.size (n * X) + 2) ^ 2)) := by
  have hS : Nat.size X ≤ Nat.size (n * X) + 2 := by
    have : X ≤ n * X := Nat.le_mul_of_pos_left X hn
    have := Nat.size_le_size this
    omega
  have hT1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hsub : 2 ^ n - 1 + 1 = 2 ^ n := by omega
  unfold rankCost tableCost entryCost_tb slicerCost
  rw [hsub]
  have hrep : repCost n n ≤ 60 * ((n + 1) * (n + 1)) := by
    unfold repCost; nlinarith [Nat.zero_le (n * n), Nat.zero_le n]
  generalize repCost n n = RP at hrep ⊢
  obtain ⟨W, hW⟩ : ∃ W, W = Nat.size (n * X) + 2 := ⟨_, rfl⟩
  have hW2 : 2 ≤ W := by omega
  rw [← hW] at hS ⊢
  clear hW
  obtain ⟨T, hT⟩ : ∃ T, T = 2 ^ n := ⟨_, rfl⟩
  rw [← hT] at hT1 ⊢
  clear hT hsub
  generalize Nat.size X = S at hS ⊢
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (n + 1) * (n + 1) * (T * T) * (W * W) := ⟨_, rfl⟩
  have hTT : 1 ≤ T * T := Nat.mul_pos hT1 hT1
  have hWW : 4 ≤ W * W := Nat.mul_le_mul hW2 hW2
  have hPP : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos n)
  have m1 : (n + 1) * (T * T) * (W * W) ≤ Q := by
    rw [hQ]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hPP)
  have m2 : 4 * ((n + 1) * (n + 1)) ≤ Q := by
    calc 4 * ((n + 1) * (n + 1)) = (n + 1) * (n + 1) * 1 * 4 := by ring
      _ ≤ (n + 1) * (n + 1) * (T * T) * (W * W) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hTT) hWW
      _ = Q := hQ.symm
  have m3 : 2 * ((n + 1) * W) ≤ Q := by
    have h : 2 ≤ (n + 1) * (T * T) * W := by
      calc 2 = 1 * 1 * 2 := rfl
        _ ≤ (n + 1) * (T * T) * W := Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_pos n) hTT) hW2
    calc 2 * ((n + 1) * W) = (n + 1) * W * 2 := by ring
      _ ≤ (n + 1) * W * ((n + 1) * (T * T) * W) := Nat.mul_le_mul_left _ h
      _ = Q := by rw [hQ]; ring
  have hsl : 4000 * (n + 1) * T * (T + 1) * W ^ 2 ≤ 8000 * ((n + 1) * (T * T) * (W * W)) := by
    calc 4000 * (n + 1) * T * (T + 1) * W ^ 2 ≤ 4000 * (n + 1) * T * (2 * T) * W ^ 2 := by
          gcongr; omega
      _ = 8000 * ((n + 1) * (T * T) * (W * W)) := by ring
  have hnS : n * (80 * S + 141) ≤ 80 * ((n + 1) * W) + 141 * (n + 1) := by
    calc n * (80 * S + 141) ≤ (n + 1) * (80 * W + 141) := by gcongr; omega
      _ = 80 * ((n + 1) * W) + 141 * (n + 1) := by ring
  have hE : RP + 2 * (4000 * (n + 1) * T * (T + 1) * W ^ 2) + n * (80 * S + 141) + n * 54 +
      60 + 9 ≤ 16200 * Q := by omega
  generalize RP + 2 * (4000 * (n + 1) * T * (T + 1) * W ^ 2) + n * (80 * S + 141) + n * 54 +
      60 + 9 = E at hE ⊢
  have hQ' : Q ≤ T * Q := Nat.le_mul_of_pos_left Q hT1
  have hTE : (T - 1) * E ≤ T * (16200 * Q) := Nat.mul_le_mul (Nat.sub_le T 1) hE
  have e1 : T * (16200 * Q) = 16200 * (T * Q) := by ring
  have hTab : (T - 1) * E + 20 + n * 38 + 26 ≤ 16222 * (T * Q) := by omega
  generalize (T - 1) * E + 20 + n * 38 + 26 = A at hTab ⊢
  have e : (n + 1) ^ 2 * T ^ 3 * W ^ 2 = T * Q := by rw [hQ]; ring
  rw [e]
  have h2 : (J + 1) * A ≤ (J + 1) * (16222 * (T * Q)) := Nat.mul_le_mul_left _ hTab
  have h3 : n * 19 + 20 ≤ (J + 1) * (10 * (T * Q)) := by
    calc n * 19 + 20 ≤ 10 * (T * Q) := by omega
      _ ≤ (J + 1) * (10 * (T * Q)) := Nat.le_mul_of_pos_left _ (Nat.succ_pos J)
  have e2 : 16232 * ((J + 1) * (T * Q)) =
      (J + 1) * (16222 * (T * Q)) + (J + 1) * (10 * (T * Q)) := by ring
  omega

theorem tablesCostRaw_le {n : ℕ} (hn : 0 < n) (J β : ℕ) :
    tablesCostRaw n J (entryBound n J β) ≤ tablesCost n J β := by
  obtain ⟨X, hX⟩ : ∃ X, X = entryBound n J β := ⟨_, rfl⟩
  have hW := size_entryBound_le n J β
  rw [← hX] at hW ⊢
  have hsum : ∑ j ∈ Finset.range n, (rankCost n J (j + 1) X + 12 + 3) ≤
      n * (rankCost n J n X + 15) := by
    calc ∑ j ∈ Finset.range n, (rankCost n J (j + 1) X + 12 + 3)
        ≤ ∑ _j ∈ Finset.range n, (rankCost n J n X + 15) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := rankCost_mono (J := J) (X := X)
            (show j + 1 ≤ n by have := Finset.mem_range.1 hj; omega)
          omega
      _ = n * (rankCost n J n X + 15) := by simp
  have hR := rankCost_le hn J X
  unfold tablesCostRaw tablesCost
  generalize rankCost n J n X = RC at hsum hR
  generalize Nat.size (n * X) + 2 = W at hW hR
  have hB : 1 ≤ J + Nat.size β + n + 2 := by omega
  generalize J + Nat.size β + n + 2 = B at hW hB ⊢
  have hT : (2 ^ n) ^ 3 = 8 ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hT] at hR
  have hWW : W ^ 2 ≤ 16 * B ^ 2 := by
    calc W ^ 2 ≤ (4 * B) ^ 2 := Nat.pow_le_pow_left hW 2
      _ = 16 * B ^ 2 := by ring
  -- the common monomial
  obtain ⟨M, hM⟩ : ∃ M, M = (n + 1) ^ 2 * 8 ^ n * B ^ 2 := ⟨_, rfl⟩
  have hR' : RC ≤ 16232 * ((J + 1) * (16 * M)) := by
    refine hR.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    calc (n + 1) ^ 2 * 8 ^ n * W ^ 2 ≤ (n + 1) ^ 2 * 8 ^ n * (16 * B ^ 2) :=
          Nat.mul_le_mul_left _ hWW
      _ = 16 * M := by rw [hM]; ring
  have hM1 : 1 ≤ M := by
    rw [hM]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (Nat.succ_pos n)) (Nat.pow_pos (by norm_num)))
      (Nat.pow_pos hB)
  have hK : RC + 15 ≤ 259727 * ((J + 1) * M) := by
    have e : 16232 * ((J + 1) * (16 * M)) = 259712 * ((J + 1) * M) := by ring
    have : 1 ≤ (J + 1) * M := Nat.mul_pos (Nat.succ_pos J) hM1
    omega
  have h1 : ∑ j ∈ Finset.range n, (rankCost n J (j + 1) X + 12 + 3) + 11 ≤
      (n + 1) * (RC + 15) := by
    have e : (n + 1) * (RC + 15) = n * (RC + 15) + RC + 15 := by ring
    omega
  have hJ : J + 1 ≤ (J + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
  calc ∑ j ∈ Finset.range n, (rankCost n J (j + 1) X + 12 + 3) + 11
      ≤ (n + 1) * (RC + 15) := h1
    _ ≤ (n + 1) * (259727 * ((J + 1) * M)) := Nat.mul_le_mul_left _ hK
    _ = 259727 * ((n + 1) ^ 3 * (J + 1) * B ^ 2 * 8 ^ n) := by rw [hM]; ring
    _ ≤ 10 ^ 6 * ((n + 1) ^ 3 * (J + 1) ^ 2 * B ^ 2 * 8 ^ n) :=
      Nat.mul_le_mul (by norm_num)
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hJ)))
    _ = 10 ^ 6 * (n + 1) ^ 3 * (J + 1) ^ 2 * B ^ 2 * 8 ^ n := by ring

end HermiteSVP.Candidate
