import RiscvCandidate.ExactDivTheory

/-!
Arithmetic of the nearest-quotient block used by size reduction.

For `a : ℤ` and `d > 0`, the nearest quotient `⌊(2a + d) / 2d⌋` has magnitude
`(⌊(|2a| - n) / d⌋ + 1) / 2` with `n = [a < 0]` and the sign of `a`. The block
estimates `Q = ⌊(|2a| - n) / d⌋` from the top bits with one 64-bit division
(`qhat ∈ {Q, Q+1}`) and decides between the two with a single borrow chain that
compares `|2a|` with `qhat · d + n`.
-/
namespace HermiteSVP.RiscvCandidate.NQMath

open ExactDivMath

theorem nearest_formula (a : Int) (d : Nat) (hd : 0 < d) :
    (2 * a + (d : Int)) / (2 * (d : Int)) =
      if a < 0 then -(((((2 * a).natAbs - 1) / d + 1) / 2 : Nat) : Int) else (((((2 * a).natAbs) / d + 1) / 2 : Nat) : Int) := by
  rcases Int.lt_or_le a 0 with h | h
  · rw [if_pos h]
    obtain ⟨x, hx⟩ : ∃ x : Nat, a = -((x : Int) + 1) := ⟨(-a - 1).toNat, by omega⟩
    subst hx
    have hA : (2 * -((x : Int) + 1)).natAbs = 2 * x + 2 := by omega
    rw [hA, show 2 * x + 2 - 1 = 2 * x + 1 by omega]
    set N := 2 * x + 1 + d with hN
    have hdiv : ((2 * x + 1) / d + 1) / 2 = N / (2 * d) := by
      rw [hN, Nat.mul_comm 2 d, ← Nat.div_div_eq_div_mul, Nat.add_div_right _ hd]
    rw [hdiv]
    have key := (Int.ediv_emod_unique (a := 2 * -((x : Int) + 1) + d) (b := 2 * (d : Int))
      (r := 2 * d - 1 - (N % (2 * d) : Nat)) (q := -((N / (2 * d) : Nat) : Int)) (by omega)).2
    refine (key ?_).1
    have h1 := Nat.mod_add_div N (2 * d)
    have h2 : N % (2 * d) < 2 * d := Nat.mod_lt _ (by omega)
    refine ⟨?_, by omega, by omega⟩
    have h1' : ((N % (2 * d) : Nat) : Int) + 2 * (d : Int) * ((N / (2 * d) : Nat) : Int) = 2 * x + 1 + d := by
      have : ((N % (2 * d) + 2 * d * (N / (2 * d)) : Nat) : Int) = ((2 * x + 1 + d : Nat) : Int) := by
        rw [h1, hN]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at this
      linarith
    linear_combination (-1 : Int) * h1'
  · rw [if_neg (by omega)]
    obtain ⟨x, rfl⟩ : ∃ x : Nat, a = x := ⟨a.toNat, by omega⟩
    have hA : (2 * (x : Int)).natAbs = 2 * x := by omega
    rw [hA]
    have : (2 * x / d + 1) / 2 = (2 * x + d) / (2 * d) := by
      rw [← Nat.add_div_right _ hd, Nat.div_div_eq_div_mul, Nat.mul_comm d 2]
    rw [this]
    push_cast
    rw [show (2 * (x : Int) + d) = ((2 * x + d : Nat) : Int) by push_cast; ring,
      show (2 * (d : Int)) = ((2 * d : Nat) : Int) by push_cast; ring]

theorem pow32_split (s : Nat) (hs : s < 32) : (2 : Nat) ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
  rw [← pow_add]; congr 1; omega

/-- The top 32 bits of `V · 2^s` above `B^e`. -/
theorem top_shift (V e s : ℕ) (hs : s < 32) (he : 1 ≤ e) :
    V * 2 ^ s / B ^ e = V / B ^ e * 2 ^ s + V / B ^ (e - 1) % B / 2 ^ (32 - s) := by
  obtain ⟨f, rfl⟩ : ∃ f, e = f + 1 := ⟨e - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hBf : 0 < B ^ f := pow_pos B_pos f
  have hB : B = 2 ^ s * 2 ^ (32 - s) := pow32_split s hs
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

/-- The 64-bit estimate `qhat = ⌊Nt / Dt⌋` is `Q` or `Q + 1`. -/
theorem estimate (A D n s Dt Nt β Q : ℕ) (hβ : 0 < β) (hD : 0 < D) (hn : n ≤ 1) (hnA : n ≤ A)
    (hQ : Q = (A - n) / D) (hDt : Dt = D * 2 ^ s / β) (hNt : Nt = A * 2 ^ s / β) (big : Q + 2 ≤ Dt) :
    Q ≤ Nt / Dt ∧ Nt / Dt ≤ Q + 1 ∧ Nt < (Q + 1) * (Dt + 1) := by
  have hDt0 : 0 < Dt := by omega
  have qd : Q * D ≤ A - n := by rw [hQ]; exact Nat.div_mul_le_self _ _
  have qd' : A - n < (Q + 1) * D := by
    rw [hQ]; exact (Nat.div_lt_iff_lt_mul hD).1 (Nat.lt_succ_self _)
  have dtl : Dt * β ≤ D * 2 ^ s := by rw [hDt]; exact Nat.div_mul_le_self _ _
  have dtu : D * 2 ^ s < (Dt + 1) * β := by
    rw [hDt]; exact (Nat.div_lt_iff_lt_mul hβ).1 (Nat.lt_succ_self _)
  have ntl : Nt * β ≤ A * 2 ^ s := by rw [hNt]; exact Nat.div_mul_le_self _ _
  -- lower bound
  have lo : Q * Dt ≤ Nt := by
    rw [hNt, Nat.le_div_iff_mul_le hβ]
    calc Q * Dt * β = Q * (Dt * β) := by ring
      _ ≤ Q * (D * 2 ^ s) := Nat.mul_le_mul_left _ dtl
      _ = (Q * D) * 2 ^ s := by ring
      _ ≤ A * 2 ^ s := Nat.mul_le_mul_right _ (by omega)
  -- upper bound on Nt
  have aq : A ≤ (Q + 1) * D := by omega
  have nt : Nt < (Q + 1) * (Dt + 1) := by
    have h1 : Nt * β < (Q + 1) * (Dt + 1) * β := by
      calc Nt * β ≤ A * 2 ^ s := ntl
        _ ≤ (Q + 1) * D * 2 ^ s := Nat.mul_le_mul_right _ aq
        _ = (Q + 1) * (D * 2 ^ s) := by ring
        _ < (Q + 1) * ((Dt + 1) * β) := Nat.mul_lt_mul_of_pos_left dtu (by omega)
        _ = _ := by ring
    exact Nat.lt_of_mul_lt_mul_right h1
  refine ⟨(Nat.le_div_iff_mul_le hDt0).2 lo, ?_, nt⟩
  by_contra hc
  have h2 : (Q + 2) * Dt ≤ Nt := by
    have := (Nat.le_div_iff_mul_le hDt0).1 (show Q + 2 ≤ Nt / Dt by omega)
    exact this
  have : (Q + 1) * (Dt + 1) ≤ (Q + 2) * Dt := by nlinarith
  omega

/-- Comparison of two-part numbers through a borrow bit. -/
theorem cmp_step (x1 x0 y1 y0 n P : ℕ) (hx : x0 < P) (hy : y0 < P) (hn : n ≤ 1) :
    (x1 * P + x0 < y1 * P + y0 + n ↔ x1 < y1 + (if x0 < y0 + n then 1 else 0)) := by
  split
  · rename_i h
    constructor
    · intro h'
      by_contra hc
      have : (y1 + 1) * P ≤ x1 * P := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this
      omega
    · intro h'
      have : x1 * P ≤ y1 * P := Nat.mul_le_mul_right _ (by omega)
      omega
  · rename_i h
    constructor
    · intro h'
      by_contra hc
      have : y1 * P ≤ x1 * P := Nat.mul_le_mul_right _ (by omega)
      omega
    · intro h'
      have : (x1 + 1) * P ≤ y1 * P := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at this
      omega

/-- The multiply-compare borrow chain. -/
def chain (qh : ℕ) (Df Af : ℕ → ℕ) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, n)
  | i + 1 =>
    let p := chain qh Df Af n i
    let t := qh * Df i + p.1
    (t / B, if Af i < t % B + p.2 then 1 else 0)

theorem chain_spec (qh D A n : ℕ) (hn : n ≤ 1) (Df Af : ℕ → ℕ) (hDf : ∀ i, Df i = D / B ^ i % B)
    (hAf : ∀ i, Af i = A / B ^ i % B) :
    ∀ i, (chain qh Df Af n i).1 = qh * (D % B ^ i) / B ^ i ∧
      (chain qh Df Af n i).2 = if A % B ^ i < qh * (D % B ^ i) % B ^ i + n then 1 else 0
  | 0 => by
    refine ⟨by simp [chain, Nat.mod_one], ?_⟩
    simp only [chain, pow_zero, Nat.mod_one, Nat.zero_add]
    split <;> omega
  | i + 1 => by
    obtain ⟨c, b⟩ := chain_spec qh D A n hn Df Af hDf hAf i
    have hBi : 0 < B ^ i := pow_pos B_pos i
    have hDsplit : D % B ^ (i + 1) = D / B ^ i % B * B ^ i + D % B ^ i := by
      rw [pow_succ, Nat.mod_mul, Nat.add_comm]; ring
    have hAsplit : A % B ^ (i + 1) = A / B ^ i % B * B ^ i + A % B ^ i := by
      rw [pow_succ, Nat.mod_mul, Nat.add_comm]; ring
    set P := qh * (D % B ^ i) with hP
    have hPsplit : P = P / B ^ i * B ^ i + P % B ^ i := by rw [Nat.div_add_mod']
    set t := qh * Df i + P / B ^ i with ht
    have prod0 : qh * (D % B ^ (i + 1)) = t * B ^ i + P % B ^ i := by
      calc qh * (D % B ^ (i + 1)) = qh * Df i * B ^ i + P := by rw [hDsplit, ← hDf i, hP]; ring
        _ = qh * Df i * B ^ i + (P / B ^ i * B ^ i + P % B ^ i) := by rw [← hPsplit]
        _ = t * B ^ i + P % B ^ i := by rw [ht]; ring
    have prod : qh * (D % B ^ (i + 1)) = (t / B * B + t % B) * B ^ i + P % B ^ i := by
      rw [Nat.div_add_mod']; exact prod0
    have hPm : P % B ^ i < B ^ i := Nat.mod_lt _ hBi
    have htm : t % B < B := Nat.mod_lt _ B_pos
    have prod' : qh * (D % B ^ (i + 1)) = t / B * B ^ (i + 1) + (t % B * B ^ i + P % B ^ i) := by
      rw [prod, pow_succ]; ring
    have lowlt : t % B * B ^ i + P % B ^ i < B ^ (i + 1) := by
      rw [pow_succ]
      calc t % B * B ^ i + P % B ^ i < t % B * B ^ i + B ^ i := by omega
        _ = (t % B + 1) * B ^ i := by ring
        _ ≤ B * B ^ i := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
    have hBi1 : 0 < B ^ (i + 1) := pow_pos B_pos _
    have divEq : qh * (D % B ^ (i + 1)) / B ^ (i + 1) = t / B := by
      rw [prod', Nat.add_comm, Nat.add_mul_div_right _ _ hBi1, Nat.div_eq_of_lt lowlt, Nat.zero_add]
    have modEq : qh * (D % B ^ (i + 1)) % B ^ (i + 1) = t % B * B ^ i + P % B ^ i := by
      rw [prod', Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lowlt]
    have e : chain qh Df Af n (i + 1) = ((qh * Df i + (chain qh Df Af n i).1) / B,
        if Af i < (qh * Df i + (chain qh Df Af n i).1) % B + (chain qh Df Af n i).2 then 1 else 0) := rfl
    rw [e, c, ← ht]
    refine ⟨divEq.symm, ?_⟩
    · show (if Af i < t % B + (chain qh Df Af n i).2 then 1 else 0) = _
      rw [modEq, hAsplit, ← hAf i, b]
      have hAm : A % B ^ i < B ^ i := Nat.mod_lt _ hBi
      have := cmp_step (Af i) (A % B ^ i) (t % B) (P % B ^ i) n (B ^ i) hAm hPm hn
      by_cases hh : Af i * B ^ i + A % B ^ i < t % B * B ^ i + P % B ^ i + n
      · rw [if_pos hh, if_pos (this.1 hh)]
      · rw [if_neg hh, if_neg (fun h' => hh (this.2 h'))]

/-- The final comparison of the chain decides `A < qh · D + n`. -/
theorem chain_final (qh D A n L : ℕ) (hn : n ≤ 1) (Df Af : ℕ → ℕ) (hDf : ∀ i, Df i = D / B ^ i % B)
    (hAf : ∀ i, Af i = A / B ^ i % B) (hD : D < B ^ L) :
    (A < qh * D + n ↔ A / B ^ L < (chain qh Df Af n L).1 + (chain qh Df Af n L).2) := by
  obtain ⟨c, b⟩ := chain_spec qh D A n hn Df Af hDf hAf L
  rw [Nat.mod_eq_of_lt hD] at c b
  rw [c, b]
  have hBL : 0 < B ^ L := pow_pos B_pos L
  have := cmp_step (A / B ^ L) (A % B ^ L) (qh * D / B ^ L) (qh * D % B ^ L) n (B ^ L)
    (Nat.mod_lt _ hBL) (Nat.mod_lt _ hBL) hn
  rw [Nat.div_add_mod' A (B ^ L), Nat.div_add_mod' (qh * D) (B ^ L)] at this
  exact this

/-- One stage of the leading-zero count. -/
theorem clz_stage (v k : ℕ) (hk : k ≤ 16) (lo : 2 ^ (32 - 2 * k) ≤ v) (hi : v < 2 ^ 32) :
    let z := if v / 2 ^ (32 - k) = 0 then 1 else 0
    2 ^ (32 - k) ≤ v * 2 ^ (z * k) ∧ v * 2 ^ (z * k) < 2 ^ 32 := by
  intro z
  by_cases h : v / 2 ^ (32 - k) = 0
  · have hz : z = 1 := if_pos h
    rw [hz, one_mul]
    have hv : v < 2 ^ (32 - k) := by
      rcases Nat.lt_or_ge v (2 ^ (32 - k)) with h' | h'
      · exact h'
      · have := Nat.div_pos h' (by positivity); omega
    constructor
    · calc 2 ^ (32 - k) = 2 ^ (32 - 2 * k) * 2 ^ k := by rw [← pow_add]; congr 1; omega
        _ ≤ v * 2 ^ k := Nat.mul_le_mul_right _ lo
    · calc v * 2 ^ k < 2 ^ (32 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right hv (by positivity)
        _ = 2 ^ 32 := by rw [← pow_add]; congr 1; omega
  · have hz : z = 0 := if_neg h
    rw [hz, zero_mul, pow_zero, mul_one]
    refine ⟨?_, hi⟩
    by_contra hc
    exact h (Nat.div_eq_of_lt (by omega))

def clzStep (k : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.1 / 2 ^ (32 - k) = 0 then (p.1 * 2 ^ k, p.2 + k) else p

def clzAll (v : ℕ) : ℕ × ℕ := clzStep 1 (clzStep 2 (clzStep 4 (clzStep 8 (clzStep 16 (v, 0)))))

theorem clzStep_spec (k v s : ℕ) (hk : k ≤ 16) (lo : 2 ^ (32 - 2 * k) ≤ v) (hi : v < 2 ^ 32) :
    2 ^ (32 - k) ≤ (clzStep k (v, s)).1 ∧ (clzStep k (v, s)).1 < 2 ^ 32 ∧
      (clzStep k (v, s)).1 = v * 2 ^ ((clzStep k (v, s)).2 - s) ∧ s ≤ (clzStep k (v, s)).2 ∧
      (clzStep k (v, s)).2 ≤ s + k := by
  have st := clz_stage v k hk lo hi
  unfold clzStep
  by_cases h : v / 2 ^ (32 - k) = 0
  · simp only [h, ↓reduceIte, if_pos h, one_mul] at st ⊢
    refine ⟨st.1, st.2, by rw [Nat.add_sub_cancel_left], by omega, le_refl _⟩
  · simp only [h, ↓reduceIte, if_neg h, zero_mul, pow_zero, mul_one] at st ⊢
    exact ⟨st.1, st.2, by simp, le_refl _, by omega⟩

theorem clzAll_spec (v : ℕ) (h0 : 1 ≤ v) (hv : v < 2 ^ 32) :
    (clzAll v).1 = v * 2 ^ (clzAll v).2 ∧ 2 ^ 31 ≤ (clzAll v).1 ∧ (clzAll v).1 < 2 ^ 32 ∧ (clzAll v).2 < 32 := by
  unfold clzAll
  obtain ⟨a1, b1, c1, d1, e1⟩ := clzStep_spec 16 v 0 (by norm_num) (by simpa using h0) hv
  set p1 := clzStep 16 (v, 0)
  obtain ⟨a2, b2, c2, d2, e2⟩ := clzStep_spec 8 p1.1 p1.2 (by norm_num) (by simpa using a1) b1
  set p2 := clzStep 8 (p1.1, p1.2)
  obtain ⟨a3, b3, c3, d3, e3⟩ := clzStep_spec 4 p2.1 p2.2 (by norm_num) (by simpa using a2) b2
  set p3 := clzStep 4 (p2.1, p2.2)
  obtain ⟨a4, b4, c4, d4, e4⟩ := clzStep_spec 2 p3.1 p3.2 (by norm_num) (by simpa using a3) b3
  set p4 := clzStep 2 (p3.1, p3.2)
  obtain ⟨a5, b5, c5, d5, e5⟩ := clzStep_spec 1 p4.1 p4.2 (by norm_num) (by simpa using a4) b4
  set p5 := clzStep 1 (p4.1, p4.2)
  refine ⟨?_, by simpa using a5, b5, by omega⟩
  rw [c5, c4, c3, c2, c1, mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← pow_add, ← pow_add, ← pow_add,
    ← pow_add]
  congr 2
  omega

end HermiteSVP.RiscvCandidate.NQMath
