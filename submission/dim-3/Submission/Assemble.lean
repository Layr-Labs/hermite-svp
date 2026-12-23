import Submission.Exit

/-!
# Glue between the machine layer and the scored statement
-/

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter HermiteSVP.GreedyBits

theorem colNorm_eq_sum (M : Nat → Nat → Int) (c : Nat) :
    ∀ n, colNorm M c n = ∑ m ∈ Finset.range n, M m c * M m c
  | 0 => by simp [colNorm]
  | n + 1 => by
    rw [colNorm, Finset.sum_range_succ, colNorm_eq_sum M c n]

theorem colNorm_le {M : Nat → Nat → Int} {c : Nat} (B : Int) (hB : 0 ≤ B) :
    ∀ n, (∀ m, m < n → M m c * M m c ≤ B) → colNorm M c n ≤ (n : Int) * B
  | 0, _ => by simp [colNorm]
  | n + 1, h => by
    have ih := colNorm_le B hB n (fun m hm => h m (by omega))
    have := h n (by omega)
    rw [colNorm]
    push_cast
    linarith

theorem colNorm_zero_entries {M : Nat → Nat → Int} {c : Nat} :
    ∀ n, colNorm M c n = 0 → ∀ m, m < n → M m c = 0
  | 0, _, _, hm => absurd hm (by omega)
  | n + 1, h, m, hm => by
    rw [colNorm] at h
    have h1 := colNorm_nonneg M c n
    have h2 : (0 : Int) ≤ M n c * M n c := mul_self_nonneg _
    have hz : colNorm M c n = 0 := by omega
    have hz2 : M n c * M n c = 0 := by omega
    rcases Nat.lt_or_ge m n with hlt | hge
    · exact colNorm_zero_entries n hz m hlt
    · have : m = n := by omega
      subst this
      exact by
        rcases mul_eq_zero.mp hz2 with h' | h' <;> exact h'

/-- A nonzero determinant forces every column to be nonzero. -/
theorem colNorm_pos_of_det {M : Nat → Nat → Int} {k x : Nat}
    (hk0 : 0 < k) (hk : k ≤ 3) (hx : x < k) (hdet : detK M k ≠ 0) :
    0 < colNorm M x k := by
  rcases lt_or_eq_of_le (colNorm_nonneg M x k) with h | h
  · exact h
  · exfalso
    have hzero := colNorm_zero_entries k h.symm
    apply hdet
    interval_cases k
    · interval_cases x
      · simp only [detK, hzero 0 (by omega)]
    · interval_cases x <;>
        simp only [detK, hzero 0 (by omega), hzero 1 (by omega)] <;> ring
    · interval_cases x <;>
        simp only [detK, hzero 0 (by omega), hzero 1 (by omega), hzero 2 (by omega)] <;> ring

/-- The determinant of the leading block is the matrix determinant. -/
theorem detK_basisM {k : Nat} (basis : Basis k) (hk0 : 0 < k) (hk : k ≤ 3) :
    detK (basisM basis) k = basis.det := by
  interval_cases k
  · rw [Matrix.det_fin_one]
    simp only [detK, basisM_eq basis (by omega) (by omega)]
    rfl
  · rw [Matrix.det_fin_two]
    simp only [detK, basisM_eq basis (by omega : (0:Nat) < 2) (by omega : (0:Nat) < 2),
      basisM_eq basis (by omega : (0:Nat) < 2) (by omega : (1:Nat) < 2),
      basisM_eq basis (by omega : (1:Nat) < 2) (by omega : (0:Nat) < 2),
      basisM_eq basis (by omega : (1:Nat) < 2) (by omega : (1:Nat) < 2)]
    rfl
  · rw [Matrix.det_fin_three]
    simp only [detK,
      basisM_eq basis (by omega : (0:Nat) < 3) (by omega : (0:Nat) < 3),
      basisM_eq basis (by omega : (0:Nat) < 3) (by omega : (1:Nat) < 3),
      basisM_eq basis (by omega : (0:Nat) < 3) (by omega : (2:Nat) < 3),
      basisM_eq basis (by omega : (1:Nat) < 3) (by omega : (0:Nat) < 3),
      basisM_eq basis (by omega : (1:Nat) < 3) (by omega : (1:Nat) < 3),
      basisM_eq basis (by omega : (1:Nat) < 3) (by omega : (2:Nat) < 3),
      basisM_eq basis (by omega : (2:Nat) < 3) (by omega : (0:Nat) < 3),
      basisM_eq basis (by omega : (2:Nat) < 3) (by omega : (1:Nat) < 3),
      basisM_eq basis (by omega : (2:Nat) < 3) (by omega : (2:Nat) < 3)]
    have e0 : (⟨0, by omega⟩ : Fin 3) = 0 := by ext; simp
    have e1 : (⟨1, by omega⟩ : Fin 3) = 1 := by ext; simp
    have e2 : (⟨2, by omega⟩ : Fin 3) = 2 := by ext; simp
    rw [e0, e1, e2]
    ring

theorem colNorm_term_le (M : Nat → Nat → Int) (c : Nat) :
    ∀ n m, m < n → M m c * M m c ≤ colNorm M c n
  | 0, _, hm => absurd hm (by omega)
  | n + 1, m, hm => by
    rw [colNorm]
    rcases Nat.lt_or_ge m n with hlt | hge
    · have := colNorm_term_le M c n m hlt
      have h2 : (0 : Int) ≤ M n c * M n c := mul_self_nonneg _
      omega
    · have hmn : m = n := by omega
      rw [hmn]
      have := colNorm_nonneg M c n
      omega

/-- Entries of a short column fit in a signed 63-bit word. -/
theorem entry_small {M : Nat → Nat → Int} {b m k : Nat} (hm : m < k)
    (h : colNorm M b k ≤ 51538821123) :
    -2 ^ 62 ≤ M m b ∧ M m b < 2 ^ 62 := by
  have hterm := colNorm_term_le M b k m hm
  have hsq : M m b * M m b ≤ 51538821123 := by omega
  constructor
  · by_contra hc
    rw [not_le] at hc
    nlinarith [hc]
  · by_contra hc
    rw [not_lt] at hc
    nlinarith [hc]

theorem entry_sq_bound {k p : Nat} {basis : Basis k} (hp : p ≤ 4)
    (hfit : EntriesFit (riscvDimensionEntryBits p) basis) (m c : Nat)
    (hm : m < k) (hc : c < k) :
    basisM basis m c * basisM basis m c ≤ 17179607041 := by
  have hb : riscvDimensionEntryBits p ≤ 17 := by interval_cases p <;> decide
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 17 :=
    Nat.pow_le_pow_right (by omega) hb
  have hnat := hfit ⟨m, hm⟩ ⟨c, hc⟩
  rw [basisM_eq basis hm hc]
  set x : Int := basis ⟨m, hm⟩ ⟨c, hc⟩ with hx
  have habs : x.natAbs ≤ 131071 := by
    have : (2 : Nat) ^ 17 = 131072 := by norm_num
    omega
  have hsq : (x.natAbs : Int) * (x.natAbs : Int) ≤ 131071 * 131071 := by
    have h1 : (x.natAbs : Int) ≤ 131071 := by exact_mod_cast habs
    have h2 : (0 : Int) ≤ (x.natAbs : Int) := Int.natCast_nonneg _
    nlinarith
  calc x * x = (x.natAbs : Int) * (x.natAbs : Int) := by
        rw [Int.natAbs_mul_self']
    _ ≤ 131071 * 131071 := hsq
    _ = 17179607041 := by norm_num

theorem squaredNorm_eq {k : Nat} (M : Nat → Nat → Int) (b : Nat) :
    squaredNorm (fun m : Fin k => M (m : Nat) b) = colNorm M b k := by
  rw [colNorm_eq_sum]
  simp only [squaredNorm, sq]
  exact Fin.sum_univ_eq_sum_range (fun m => M m b * M m b) k

/-- With one output limb the scored output is the stored word. -/
theorem output_eq {p k b : Nat} {M : Nat → Nat → Int} {st : State}
    (hp : p ≤ 4) (hk : k ≤ 3)
    (hout : ∀ m', m' < k →
      st.getMem (word (outAddr (riscvDimensionOutputBase p k) m')) = val (M m' b))
    (hsmall : ∀ m', m' < k → -2 ^ 62 ≤ M m' b ∧ M m' b < 2 ^ 62) (i : Fin k) :
    riscvDimensionOutput p k gNum gDen st i = M (i : Nat) b := by
  have hol := outputLimbs_one (p := p) hp
  show decodeSigned (outputLimbs p gNum gDen)
    (fun j => st.getMem (BitVec.ofNat 64
      (riscvDimensionOutputBase p k + 8 * ((i : Nat) * outputLimbs p gNum gDen + j)))) = _
  rw [hol]
  show (st.getMem (BitVec.ofNat 64
    (riscvDimensionOutputBase p k + 8 * ((i : Nat) * 1 + 0)))).toInt = _
  have haddr : riscvDimensionOutputBase p k + 8 * ((i : Nat) * 1 + 0)
      = outAddr (riscvDimensionOutputBase p k) (i : Nat) := by
    simp only [outAddr]; ring
  rw [haddr, hout (i : Nat) i.isLt]
  obtain ⟨lo, hi⟩ := hsmall (i : Nat) i.isLt
  exact toInt_ofInt lo hi

theorem pot_le (M : Nat → Nat → Int) (k : Nat) (B : Int) (hB : 0 ≤ B) :
    ∀ n, (∀ c, c < n → colNorm M c k ≤ B) → pot M k n ≤ (n : Int) * B
  | 0, _ => by simp [pot]
  | n + 1, h => by
    have ih := pot_le M k B hB n (fun c hc => h c (by omega))
    have := h n (by omega)
    rw [pot]
    push_cast
    linarith

end HermiteSVP.Greedy
