import RiscvCandidate.ExactColMath
import RiscvCandidate.ExactDivTheory

/-!
Arithmetic model of the 64-bit column Hensel loop.

The divisor and numerator windows are packed two 32-bit limbs per word (`pairF`), the base-`2^32` column
model of `ExactColMath` is replayed in base `W = 2^64` (`colRunW`), and the word digits it produces are
unpacked back into 32-bit limbs. Only the first `Q` limbs are kept, so a garbage limb at position `Q`
(the odd-length top word) does not matter.
-/
namespace HermiteSVP.RiscvCandidate.ExactDivMath

open HermiteSVP.RiscvCandidate

local notation "W" => (2 ^ 64 : Nat)

theorem W_pos : 0 < W := by positivity

theorem W_eq_B : W = B * B := by rw [show B = 2 ^ 32 from rfl, ← pow_add]

/-- Value of the first `len` words of an array of 64-bit words. -/
def arrW (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 => arrW f len + f len * W ^ len

def colTermsW (Df qd : ℕ → ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => colTermsW Df qd c m + qd (c - (m + 1)) * Df (m + 1)

def lowW (Df qd : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | c + 1 => lowW Df qd c + W ^ c * (colTermsW Df qd c c + qd c * Df 0)

def colRunW (Df : ℕ → ℕ) (E inv : ℕ) (Rf : ℕ → ℕ) : ℕ → (ℕ → ℕ) × ℕ
  | 0 => (fun _ => 0, 0)
  | c + 1 =>
    let p := colRunW Df E inv Rf c
    let S := p.2 + colTermsW Df p.1 c (min c (E - 1))
    let q := (Rf c + W - S % W) % W * inv % W
    (Function.update p.1 c q, (S + q * Df 0) / W)

theorem colTermsW_congr (Df qd qd' : ℕ → ℕ) (c : ℕ) :
    ∀ m, m ≤ c → (∀ j, j < c → qd j = qd' j) → colTermsW Df qd c m = colTermsW Df qd' c m
  | 0, _, _ => rfl
  | m + 1, hm, h => by
    rw [colTermsW, colTermsW, colTermsW_congr Df qd qd' c m (by omega) h, h _ (by omega)]

theorem lowW_congr (Df qd qd' : ℕ → ℕ) :
    ∀ c, (∀ j, j < c → qd j = qd' j) → lowW Df qd c = lowW Df qd' c
  | 0, _ => rfl
  | c + 1, h => by
    rw [lowW, lowW, lowW_congr Df qd qd' c (fun j hj => h j (by omega)),
      colTermsW_congr Df qd qd' c c le_rfl (fun j hj => h j (by omega)), h c (by omega)]

theorem colTermsW_trunc (Df qd : ℕ → ℕ) (c E : ℕ) (hDE : ∀ i, E ≤ i → Df i = 0) :
    ∀ m, min c (E - 1) ≤ m → m ≤ c → colTermsW Df qd c m = colTermsW Df qd c (min c (E - 1))
  | 0, h, _ => by rw [show min c (E - 1) = 0 by omega]
  | m + 1, h, hc => by
    by_cases e : min c (E - 1) = m + 1
    · rw [e]
    · rw [colTermsW, colTermsW_trunc Df qd c E hDE m (by omega) (by omega), hDE (m + 1) (by omega), mul_zero,
        add_zero]

theorem colTermsW_bound (Df qd : ℕ → ℕ) (c : ℕ) (hD : ∀ i, Df i < W) (hq : ∀ i, qd i < W) :
    ∀ m, colTermsW Df qd c m ≤ m * ((W - 1) * (W - 1))
  | 0 => by simp [colTermsW]
  | m + 1 => by
    rw [colTermsW]
    have ih := colTermsW_bound Df qd c hD hq m
    have a := hq (c - (m + 1)); have b := hD (m + 1)
    have : qd (c - (m + 1)) * Df (m + 1) ≤ (W - 1) * (W - 1) := Nat.mul_le_mul (by omega) (by omega)
    rw [Nat.succ_mul]; omega

theorem colRunW_spec (Df : ℕ → ℕ) (E inv : ℕ) (Rf : ℕ → ℕ) (hD : ∀ i, Df i < W) (hR : ∀ i, Rf i < W)
    (hDE : ∀ i, E ≤ i → Df i = 0) (hE : 1 ≤ E) (hinv : Df 0 * inv % W = 1) :
    ∀ c, (∀ x, (colRunW Df E inv Rf c).1 x < W) ∧ (∀ x, c ≤ x → (colRunW Df E inv Rf c).1 x = 0) ∧
      lowW Df (colRunW Df E inv Rf c).1 c = arrW Rf c + (colRunW Df E inv Rf c).2 * W ^ c ∧
      (colRunW Df E inv Rf c).2 < E * W
  | 0 => ⟨fun _ => W_pos, fun _ _ => rfl, by simp [lowW, arrW, colRunW], show 0 < E * W from Nat.mul_pos hE W_pos⟩
  | c + 1 => by
    obtain ⟨dl, zr, inv_c, cb⟩ := colRunW_spec Df E inv Rf hD hR hDE hE hinv c
    set p := colRunW Df E inv Rf c with hp
    set S := p.2 + colTermsW Df p.1 c (min c (E - 1)) with hS
    set q := (Rf c + W - S % W) % W * inv % W with hq
    have run : colRunW Df E inv Rf (c + 1) = (Function.update p.1 c q, (S + q * Df 0) / W) := rfl
    rw [run]
    have qW : q < W := Nat.mod_lt _ W_pos
    have upd_lt : ∀ x, Function.update p.1 c q x < W := by
      intro x; by_cases h : x = c
      · subst h; rw [Function.update_self]; exact qW
      · rw [Function.update_of_ne h]; exact dl x
    have digit : (S + q * Df 0) % W = Rf c := by
      have h1 : q * Df 0 % W = (Rf c + W - S % W) % W := by
        rw [hq, Nat.mod_mul_mod, mul_assoc, Nat.mul_mod,
          show inv * Df 0 % W = 1 by rw [mul_comm]; exact hinv, mul_one, Nat.mod_mod, Nat.mod_mod]
      have h2 := Nat.mod_lt S W_pos
      have h3 := hR c
      rw [Nat.add_mod, h1, ← Nat.add_mod]
      have e : S + (Rf c + W - S % W) = Rf c + W + W * (S / W) := by
        have := Nat.mod_add_div S W; omega
      rw [e, Nat.add_mul_mod_self_left, Nat.add_mod_right, Nat.mod_eq_of_lt h3]
    refine ⟨upd_lt, fun x hx => ?_, ?_, ?_⟩
    · show Function.update p.1 c q x = 0
      rw [Function.update_of_ne (by omega)]; exact zr x (by omega)
    · have lowc : lowW Df (Function.update p.1 c q) c = lowW Df p.1 c :=
        lowW_congr _ _ _ c (fun j hj => by rw [Function.update_of_ne (by omega)])
      have termc : colTermsW Df (Function.update p.1 c q) c c = colTermsW Df p.1 c (min c (E - 1)) := by
        rw [colTermsW_congr Df _ p.1 c c le_rfl (fun j hj => by rw [Function.update_of_ne (by omega)])]
        exact colTermsW_trunc Df p.1 c E hDE c (by omega) le_rfl
      show lowW Df (Function.update p.1 c q) (c + 1) = arrW Rf (c + 1) + (S + q * Df 0) / W * W ^ (c + 1)
      rw [lowW, lowc, termc, Function.update_self, inv_c]
      have split : S + q * Df 0 = Rf c + (S + q * Df 0) / W * W := by
        have := Nat.mod_add_div (S + q * Df 0) W; rw [digit] at this; linarith
      rw [arrW]
      calc arrW Rf c + p.2 * W ^ c + W ^ c * (colTermsW Df p.1 c (min c (E - 1)) + q * Df 0)
          = arrW Rf c + W ^ c * (S + q * Df 0) := by rw [hS]; ring
        _ = arrW Rf c + W ^ c * (Rf c + (S + q * Df 0) / W * W) := by rw [← split]
        _ = arrW Rf c + Rf c * W ^ c + (S + q * Df 0) / W * W ^ (c + 1) := by rw [pow_succ]; ring
    · have tb := colTermsW_bound Df p.1 c hD dl (min c (E - 1))
      have hm : min c (E - 1) * ((W - 1) * (W - 1)) ≤ (E - 1) * ((W - 1) * (W - 1)) :=
        Nat.mul_le_mul_right _ (by omega)
      have qd0 : q * Df 0 ≤ (W - 1) * (W - 1) := Nat.mul_le_mul (by omega) (by have := hD 0; omega)
      have total : S + q * Df 0 < E * W * W := by
        have e : (E - 1) * ((W - 1) * (W - 1)) + (W - 1) * (W - 1) = E * ((W - 1) * (W - 1)) := by
          rw [← Nat.succ_mul, show (E - 1).succ = E by omega]
        have : E * ((W - 1) * (W - 1)) + E * W ≤ E * W * W := by
          rw [mul_assoc, ← Nat.mul_add]; apply Nat.mul_le_mul_left
          norm_num
        omega
      exact (Nat.div_lt_iff_lt_mul W_pos).mpr total

theorem arrW_sum (f : ℕ → ℕ) : ∀ n, arrW f n = ∑ j ∈ Finset.range n, f j * W ^ j
  | 0 => rfl
  | n + 1 => by rw [arrW, Finset.sum_range_succ, arrW_sum f n]

theorem colTermsW_sum (Df qd : ℕ → ℕ) (c : ℕ) :
    ∀ m, colTermsW Df qd c m = ∑ i ∈ Finset.range m, qd (c - (i + 1)) * Df (i + 1)
  | 0 => rfl
  | m + 1 => by rw [colTermsW, Finset.sum_range_succ, colTermsW_sum Df qd c m]

theorem lowW_sum (Df qd : ℕ → ℕ) :
    ∀ c, lowW Df qd c = ∑ j ∈ Finset.range c, qd j * W ^ j * arrW Df (c - j)
  | 0 => rfl
  | c + 1 => by
    rw [lowW, lowW_sum Df qd c, colTermsW_sum,
      Finset.sum_range_succ (fun j => qd j * W ^ j * arrW Df (c + 1 - j))]
    have reflE : ∑ i ∈ Finset.range c, qd (c - (i + 1)) * Df (i + 1) =
        ∑ j ∈ Finset.range c, qd j * Df (c - j) := by
      rw [← Finset.sum_range_reflect (fun j => qd j * Df (c - j)) c]
      apply Finset.sum_congr rfl; intro i hi; rw [Finset.mem_range] at hi
      congr 2 <;> omega
    rw [reflE, show c + 1 - c = 1 by omega]
    have step : ∀ j ∈ Finset.range c, qd j * W ^ j * arrW Df (c + 1 - j) =
        qd j * W ^ j * arrW Df (c - j) + W ^ c * (qd j * Df (c - j)) := by
      intro j hj; rw [Finset.mem_range] at hj
      rw [show c + 1 - j = (c - j) + 1 by omega, arrW]
      have : W ^ c = W ^ j * W ^ (c - j) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [Finset.sum_congr rfl step, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [arrW, zero_add, pow_zero, mul_one]
    ring

theorem lowW_mod (Df qd : ℕ → ℕ) (dv Q : ℕ) (hDf : ∀ k, arrW Df k = dv % W ^ k) :
    lowW Df qd Q % W ^ Q = arrW qd Q * dv % W ^ Q := by
  have h1 := Finset.sum_nat_mod (Finset.range Q) (W ^ Q) (fun j => qd j * W ^ j * arrW Df (Q - j))
  have h2 := Finset.sum_nat_mod (Finset.range Q) (W ^ Q) (fun j => qd j * W ^ j * dv)
  rw [lowW_sum, arrW_sum, Finset.sum_mul, h1, h2]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj; rw [Finset.mem_range] at hj
  rw [hDf]
  have hp : W ^ Q = W ^ j * W ^ (Q - j) := by rw [← pow_add]; congr 1; omega
  have key : qd j * W ^ j * (dv % W ^ (Q - j)) ≡ qd j * W ^ j * dv [MOD W ^ Q] := by
    rw [hp, show qd j * W ^ j * (dv % W ^ (Q - j)) = qd j * (W ^ j * (dv % W ^ (Q - j))) by ring,
      show qd j * W ^ j * dv = qd j * (W ^ j * dv) by ring]
    apply Nat.ModEq.mul_left
    exact Nat.ModEq.mul_left' _ (Nat.mod_modEq dv _)
  exact key

/-! ### Packing limbs into words -/

/-- Two 32-bit limbs per word. -/
def pairF (f : ℕ → ℕ) (k : ℕ) : ℕ := f (2 * k) + f (2 * k + 1) * B

/-- The 32-bit limbs of a word array. -/
def unpairF (g : ℕ → ℕ) (x : ℕ) : ℕ := g (x / 2) / B ^ (x % 2) % B

theorem W_pow (n : ℕ) : W ^ n = B ^ (2 * n) := by rw [W_eq_B, ← pow_two, ← pow_mul]

theorem arrW_pair (f : ℕ → ℕ) : ∀ n, arrW (pairF f) n = arrVal f (2 * n)
  | 0 => rfl
  | n + 1 => by
    rw [arrW, arrW_pair f n, show 2 * (n + 1) = 2 * n + 1 + 1 by ring, arrVal, arrVal, W_pow, pairF,
      pow_succ]
    ring

theorem pairF_lt (f : ℕ → ℕ) (hf : ∀ x, f x < B) (k : ℕ) : pairF f k < W := by
  unfold pairF; rw [W_eq_B]
  have a := hf (2 * k); have b := hf (2 * k + 1)
  have : f (2 * k + 1) * B ≤ (B - 1) * B := Nat.mul_le_mul_right _ (by omega)
  have : (B - 1) * B + B = B * B := by
    rw [Nat.sub_mul, one_mul]; have : B ≤ B * B := Nat.le_mul_of_pos_left _ B_pos
    omega
  omega

theorem pair_unpair (g : ℕ → ℕ) (hg : ∀ x, g x < W) (k : ℕ) : pairF (unpairF g) k = g k := by
  unfold pairF unpairF
  rw [show 2 * k / 2 = k by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k % 2 = 0 by omega,
    show (2 * k + 1) % 2 = 1 by omega, pow_zero, pow_one, Nat.div_one]
  have h := hg k; rw [W_eq_B] at h
  have : g k / B < B := (Nat.div_lt_iff_lt_mul B_pos).mpr h
  rw [Nat.mod_eq_of_lt this]
  have := Nat.mod_add_div (g k) B
  linarith

theorem unpairF_lt (g : ℕ → ℕ) (x : ℕ) : unpairF g x < B := Nat.mod_lt _ B_pos

theorem arrVal_mod (f : ℕ → ℕ) (hf : ∀ x, f x < B) (Q n : ℕ) (h : Q ≤ n) :
    arrVal f n % B ^ Q = arrVal f Q := by
  rw [show n = Q + (n - Q) by omega, arrVal_split, Nat.add_mul_mod_self_right,
    Nat.mod_eq_of_lt (arrVal_lt f Q (fun j _ => hf j))]

/-- The packed column loop recovers the exact quotient, limb by limb. -/
theorem h64_quotient (Df Rf : ℕ → ℕ) (hD : ∀ j, Df j < B) (hR : ∀ x, Rf x < B)
    (E inv Q d' q : ℕ) (hE : 1 ≤ E) (hDE : ∀ i, E ≤ i → Df i = 0) (odd : d' % 2 = 1)
    (hinv : pairF Df 0 * inv % W = 1) (hDf : ∀ k, arrVal Df k = d' % B ^ k)
    (hRf : arrVal Rf Q = (q * d') % B ^ Q) (hq : q < B ^ Q) :
    (∀ c, (colRunW (pairF Df) ((E + 1) / 2) inv (pairF Rf) ((Q + 1) / 2)).1 c < W) ∧
    ∀ x < Q, unpairF (colRunW (pairF Df) ((E + 1) / 2) inv (pairF Rf) ((Q + 1) / 2)).1 x = q / B ^ x % B := by
  set E2 := (E + 1) / 2
  set Q2 := (Q + 1) / 2
  have hD2 : ∀ i, pairF Df i < W := pairF_lt Df hD
  have hR2 : ∀ i, pairF Rf i < W := pairF_lt Rf hR
  have hDE2 : ∀ i, E2 ≤ i → pairF Df i = 0 := by
    intro i hi; unfold pairF; rw [hDE _ (by omega), hDE _ (by omega)]; rfl
  obtain ⟨digits, _, inv_Q, _⟩ := colRunW_spec (pairF Df) E2 inv (pairF Rf) hD2 hR2 hDE2 (by omega) hinv Q2
  refine ⟨digits, ?_⟩
  set qw := (colRunW (pairF Df) E2 inv (pairF Rf) Q2).1
  set L := unpairF qw
  have hL : ∀ x, L x < B := unpairF_lt qw
  have hX : arrW qw Q2 = arrVal L (2 * Q2) := by
    rw [← arrW_pair]; congr 1; funext k; exact (pair_unpair qw digits k).symm
  have hDw : ∀ k, arrW (pairF Df) k = d' % W ^ k := by
    intro k; rw [arrW_pair, hDf, W_pow]
  have m1 := lowW_mod (pairF Df) qw d' Q2 hDw
  rw [inv_Q, Nat.add_mul_mod_self_right, hX, arrW_pair, W_pow] at m1
  -- m1 : arrVal Rf (2Q2) % B^(2Q2) = arrVal L (2Q2) * d' % B^(2Q2)
  have hQQ : Q ≤ 2 * Q2 := by omega
  have dvd : B ^ Q ∣ B ^ (2 * Q2) := pow_dvd_pow B hQQ
  have m2 : arrVal Rf (2 * Q2) % B ^ Q = arrVal L (2 * Q2) * d' % B ^ Q := by
    rw [← Nat.mod_mod_of_dvd _ dvd, m1, Nat.mod_mod_of_dvd _ dvd]
  rw [arrVal_mod Rf hR Q _ hQQ, hRf] at m2
  have cong : d' * arrVal L Q ≡ d' * q [MOD B ^ Q] := by
    show d' * arrVal L Q % B ^ Q = d' * q % B ^ Q
    rw [mul_comm d', mul_comm d', Nat.mul_mod, arrVal_mod L hL Q _ (le_refl _)]
    have : arrVal L (2 * Q2) % B ^ Q = arrVal L Q := arrVal_mod L hL Q _ hQQ
    rw [← this, ← Nat.mul_mod, ← m2]
  have hrec := quotient_recovery d' q (arrVal L Q) Q odd hq (arrVal_lt _ _ (fun j _ => hL j)) cong
  intro x hx
  rw [← hrec, ExactDiv.arrVal_digit L hL Q x hx]

end HermiteSVP.RiscvCandidate.ExactDivMath
