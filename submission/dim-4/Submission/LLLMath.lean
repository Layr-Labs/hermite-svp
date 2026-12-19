import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic

/-! Pure mathematical specification and verification of exact Bareiss integer LLL (`δ = 3/4`)
and exact finite SVP enumeration in dimensions `k ∈ {1, 2, 3, 4}` for `|B_{ij}| < 2^17`.

The basis is stored as `k` row vectors `B : Fin k → Fin k → Int` (after transposing the
column-basis input matrix in place). All Gram–Schmidt quantities are exact rationals `ℚ`,
linked via explicit 2×2, 3×3, and 4×4 bordered-determinant identities to the integer
Bareiss scalars `d[0..k]` and `lam[i][j]`. -/

namespace HermiteSVP.Dim4

/-- Dot product of integer vectors of length `k`. -/
def vdot {k : Nat} (u v : Fin k → Int) : Int :=
  ∑ r : Fin k, u r * v r

/-- Squared Euclidean norm of an integer vector. -/
def vnorm2 {k : Nat} (u : Fin k → Int) : Int :=
  vdot u u

/-- Integer Gram matrix `G_{ij} = ⟨B_i, B_j⟩`. -/
def gramMat {k : Nat} (B : Fin k → Fin k → Int) : Matrix (Fin k) (Fin k) Int :=
  Matrix.of fun i j => vdot (B i) (B j)

/-- Row-lattice membership: `v = ∑_j c_j B_j`. -/
def InRowLat {k : Nat} (B : Fin k → Fin k → Int) (v : Fin k → Int) : Prop :=
  ∃ c : Fin k → Int, ∀ r : Fin k, v r = ∑ j : Fin k, c j * B j r

/-- Two bases generate the same `ℤ`-lattice of row vectors. -/
def SameRowLat {k : Nat} (B0 B : Fin k → Fin k → Int) : Prop :=
  (∀ i, InRowLat B0 (B i)) ∧ (∀ i, InRowLat B (B0 i))

theorem SameRowLat.refl {k : Nat} (B : Fin k → Fin k → Int) : SameRowLat B B :=
  ⟨fun i => ⟨fun j => if j = i then 1 else 0, fun r => by simp⟩,
   fun i => ⟨fun j => if j = i then 1 else 0, fun r => by simp⟩⟩

theorem InRowLat.linear_comb {k : Nat} {B0 B : Fin k → Fin k → Int}
    (h : ∀ i, InRowLat B0 (B i)) (c : Fin k → Int) :
    InRowLat B0 (fun r => ∑ j, c j * B j r) := by
  choose f hf using h
  refine ⟨fun m => ∑ j, c j * f j m, fun r => ?_⟩
  simp_rw [hf, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp_rw [Finset.sum_mul, mul_assoc]

theorem SameRowLat.trans {k : Nat} {A B C : Fin k → Fin k → Int}
    (h1 : SameRowLat A B) (h2 : SameRowLat B C) : SameRowLat A C :=
  ⟨fun i => let ⟨c, hc⟩ := h2.1 i
      let ⟨d, hd⟩ := InRowLat.linear_comb h1.1 c
      ⟨d, fun r => (hc r).trans (hd r)⟩,
   fun i => let ⟨c, hc⟩ := h1.2 i
      let ⟨d, hd⟩ := InRowLat.linear_comb h2.2 c
      ⟨d, fun r => (hc r).trans (hd r)⟩⟩

theorem det_sq_eq_of_sameRowLat {k : Nat} {A B : Fin k → Fin k → Int}
    (hdetA : (Matrix.of A).det ≠ 0) (hs : SameRowLat A B) :
    (Matrix.of B).det ^ 2 = (Matrix.of A).det ^ 2 := by
  choose U hU using hs.1
  choose V hV using hs.2
  have hB : Matrix.of B = Matrix.of U * Matrix.of A := by
    ext i r; simpa [Matrix.mul_apply] using hU i r
  have hA : Matrix.of A = Matrix.of V * Matrix.of B := by
    ext i r; simpa [Matrix.mul_apply] using hV i r
  have h1 : (Matrix.of A).det = (Matrix.of V).det * (Matrix.of U).det * (Matrix.of A).det := by
    conv_lhs => rw [hA, hB]
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc]
  have hUV : (Matrix.of V).det * (Matrix.of U).det = 1 :=
    mul_right_cancel₀ hdetA (by linarith)
  have hU1 : (Matrix.of U).det ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hUV with ⟨_, h⟩ | ⟨_, h⟩ <;> rw [h] <;> norm_num
  rw [hB, Matrix.det_mul]; nlinarith

/-- Symmetric size-reduction row operation `B[i] ← B[i] - q * B[j]` (`j ≠ i`). -/
def rowUpdate {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (q : Int) : Fin k → Fin k → Int :=
  fun a r => if a = i then B i r - q * B j r else B a r

theorem sameRowLat_rowUpdate {k : Nat} (B : Fin k → Fin k → Int) {i j : Fin k} (hne : j ≠ i) (q : Int) :
    SameRowLat B (rowUpdate B i j q) := by
  constructor
  · intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨fun m => if m = a then 1 else if m = j then -q else 0, fun r => ?_⟩
      have hsum : (∑ m : Fin k, (if m = a then (1 : Int) else if m = j then -q else 0) * B m r) =
          B a r + (-q) * B j r := by
        have hsub : (∑ m : Fin k, (if m = a then (1 : Int) else if m = j then -q else 0) * B m r) =
            ∑ m ∈ ({a, j} : Finset (Fin k)), (if m = a then (1 : Int) else if m = j then -q else 0) * B m r := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro m _ hm; simp at hm; simp [hm.1, hm.2]
        rw [hsub, Finset.sum_pair (Ne.symm hne)]; simp [hne]
      rw [hsum]; simp [rowUpdate, sub_eq_add_neg]
    · exact ⟨fun m => if m = a then 1 else 0, fun r => by
        rw [Finset.sum_eq_single a]
        · simp [rowUpdate, ha]
        · intro m _ hm; simp [hm]
        · intro hn; exact absurd (Finset.mem_univ a) hn⟩
  · intro a
    by_cases ha : a = i
    · subst ha
      refine ⟨fun m => if m = a then 1 else if m = j then q else 0, fun r => ?_⟩
      have hsum : (∑ m : Fin k, (if m = a then (1 : Int) else if m = j then q else 0) * rowUpdate B a j q m r) =
          rowUpdate B a j q a r + q * rowUpdate B a j q j r := by
        have hsub : (∑ m : Fin k, (if m = a then (1 : Int) else if m = j then q else 0) * rowUpdate B a j q m r) =
            ∑ m ∈ ({a, j} : Finset (Fin k)), (if m = a then (1 : Int) else if m = j then q else 0) * rowUpdate B a j q m r := by
          symm; apply Finset.sum_subset (Finset.subset_univ _)
          intro m _ hm; simp at hm; simp [hm.1, hm.2]
        rw [hsub, Finset.sum_pair (Ne.symm hne)]; simp [hne]
      rw [hsum]; simp [rowUpdate, hne]
    · exact ⟨fun m => if m = a then 1 else 0, fun r => by
        rw [Finset.sum_eq_single a]
        · simp [rowUpdate, ha]
        · intro m _ hm; simp [hm]
        · intro hn; exact absurd (Finset.mem_univ a) hn⟩

/-- Row swap `B[i] ↔ B[j]`. -/
def rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) : Fin k → Fin k → Int :=
  fun a => if a = i then B j else if a = j then B i else B a

theorem sameRowLat_rowSwap {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) :
    SameRowLat B (rowSwap B i j) := by
  constructor
  · intro a
    by_cases h1 : a = i
    · subst h1; exact ⟨fun m => if m = j then 1 else 0, fun r => by simp [rowSwap]⟩
    · by_cases h2 : a = j
      · subst h2; exact ⟨fun m => if m = i then 1 else 0, fun r => by simp [rowSwap, h1]⟩
      · exact ⟨fun m => if m = a then 1 else 0, fun r => by simp [rowSwap, h1, h2]⟩
  · intro a
    by_cases h1 : a = i
    · subst h1
      by_cases hij : a = j
      · subst hij; exact ⟨fun m => if m = a then 1 else 0, fun r => by simp [rowSwap]⟩
      · exact ⟨fun m => if m = j then 1 else 0, fun r => by simp [rowSwap, Ne.symm hij]⟩
    · by_cases h2 : a = j
      · subst h2; exact ⟨fun m => if m = i then 1 else 0, fun r => by simp [rowSwap]⟩
      · exact ⟨fun m => if m = a then 1 else 0, fun r => by simp [rowSwap, h1, h2]⟩

/-- Symmetric rounding `round_sym(n / d)` matching `round_div_s256` (`d > 0`). -/
def roundSym (n : Int) (d : Int) : Int :=
  let an := n.natAbs
  let dn := d.natAbs
  let q0 := an / dn
  let r0 := an % dn
  let q1 := if r0 ≥ dn - r0 then q0 + 1 else q0
  if n < 0 then -(q1 : Int) else (q1 : Int)

theorem roundSym_spec (n d : Int) (hd : 0 < d) :
    |2 * (n - roundSym n d * d)| ≤ d := by
  have hdn : d.natAbs = d.toNat := by omega
  have hdp : 0 < d.natAbs := by omega
  have hdiv : n.natAbs / d.natAbs * d.natAbs + n.natAbs % d.natAbs = n.natAbs := by
    have := Nat.div_add_mod n.natAbs d.natAbs; nlinarith
  have hrlt : n.natAbs % d.natAbs < d.natAbs := Nat.mod_lt _ hdp
  unfold roundSym
  dsimp only
  have hdnI : (d.natAbs : Int) = d := Int.natAbs_of_nonneg hd.le
  have hdivI : ((n.natAbs / d.natAbs : Nat) : Int) * d + ((n.natAbs % d.natAbs : Nat) : Int) = (n.natAbs : Int) := by
    have hZ : ((n.natAbs / d.natAbs * d.natAbs + n.natAbs % d.natAbs : Nat) : Int) = (n.natAbs : Int) := by
      exact_mod_cast hdiv
    rw [Nat.cast_add, Nat.cast_mul, hdnI] at hZ; exact hZ
  have hrltI : ((n.natAbs % d.natAbs : Nat) : Int) < d := by
    have hZ : ((n.natAbs % d.natAbs : Nat) : Int) < (d.natAbs : Int) := by exact_mod_cast hrlt
    rwa [hdnI] at hZ
  have hrnnI : (0 : Int) ≤ ((n.natAbs % d.natAbs : Nat) : Int) := Int.natCast_nonneg _
  by_cases hn : n < 0
  · have han : (n.natAbs : Int) = -n := by omega
    by_cases hr : n.natAbs % d.natAbs ≥ d.natAbs - n.natAbs % d.natAbs
    · have hrI : 2 * ((n.natAbs % d.natAbs : Nat) : Int) ≥ d := by omega
      rw [if_pos hn, if_pos hr, abs_le, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hdivI, han, hrI, hrltI, hrnnI]
    · have hrI : 2 * ((n.natAbs % d.natAbs : Nat) : Int) < d := by omega
      rw [if_pos hn, if_neg hr, abs_le]
      constructor <;> linarith [hdivI, han, hrI, hrltI, hrnnI]
  · have han : (n.natAbs : Int) = n := by omega
    by_cases hr : n.natAbs % d.natAbs ≥ d.natAbs - n.natAbs % d.natAbs
    · have hrI : 2 * ((n.natAbs % d.natAbs : Nat) : Int) ≥ d := by omega
      rw [if_neg hn, if_pos hr, abs_le, Nat.cast_add, Nat.cast_one]
      constructor <;> linarith [hdivI, han, hrI, hrltI, hrnnI]
    · have hrI : 2 * ((n.natAbs % d.natAbs : Nat) : Int) < d := by omega
      rw [if_neg hn, if_neg hr, abs_le]
      constructor <;> linarith [hdivI, han, hrI, hrltI, hrnnI]

theorem roundSym_abs_le (n d : Int) (hd : 0 < d) :
    |roundSym n d| * d ≤ |n| + d / 2 + 1 := by
  have h := roundSym_spec n d hd
  have h1 := abs_le.mp h
  have h2 : -|n| ≤ n ∧ n ≤ |n| := abs_le.mp (le_refl |n|)
  have hd2 : d ≤ 2 * (d / 2) + 1 := by omega
  by_cases hn : 0 ≤ roundSym n d
  · rw [abs_of_nonneg hn]; nlinarith
  · push Not at hn; rw [abs_of_neg hn]; nlinarith

/-- Symmetric rounding error in `ℚ`: `|(n : ℚ) / d - roundSym n d| ≤ 1/2`. -/
theorem roundSym_rat_err (n d : Int) (hd : 0 < d) :
    |(n : ℚ) / (d : ℚ) - (roundSym n d : ℚ)| ≤ 1 / 2 := by
  have hQ : (0 : ℚ) < d := by exact_mod_cast hd
  have h := roundSym_spec n d hd
  have hQR : |2 * ((n : ℚ) - (roundSym n d : ℚ) * (d : ℚ))| ≤ (d : ℚ) := by
    exact_mod_cast h
  have hrew : (n : ℚ) / (d : ℚ) - (roundSym n d : ℚ) =
      (2 * ((n : ℚ) - (roundSym n d : ℚ) * (d : ℚ))) / (2 * (d : ℚ)) := by
    field_simp
  rw [hrew, abs_div, abs_of_pos (by linarith : (0 : ℚ) < 2 * d)]
  rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℚ) < 2)]
  linarith

/-- Explicit leading principal minors `d_0 = 1, d_1, d_2, d_3, d_4` and scaled
orthogonal inner products `lam_{i,j} = d_j * ⟨b_i, b_j*⟩` for any symmetric `k × k` matrix `G`
with `k ≤ 4`. We define them explicitly as 1×1, 2×2, 3×3, 4×4 determinants so every
Bareiss recurrence step, exact divisibility, and swap formula closes by `ring`! -/
def det2 (a00 a01 a10 a11 : Int) : Int := a00 * a11 - a01 * a10

def det3 (a00 a01 a02 a10 a11 a12 a20 a21 a22 : Int) : Int :=
  a00 * det2 a11 a12 a21 a22 - a01 * det2 a10 a12 a20 a22 + a02 * det2 a10 a11 a20 a21

def det4 (a00 a01 a02 a03 a10 a11 a12 a13 a20 a21 a22 a23 a30 a31 a32 a33 : Int) : Int :=
  a00 * det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 -
  a01 * det3 a10 a12 a13 a20 a22 a23 a30 a32 a33 +
  a02 * det3 a10 a11 a13 a20 a21 a23 a30 a31 a33 -
  a03 * det3 a10 a11 a12 a20 a21 a22 a30 a31 a32

/-- Leading bordered minor of order `j + 1` with rows `[0..j-1, i]` and cols `[0..j-1, t]`. -/
def bminor {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (i t : Nat) : Nat → Int
  | 0 => if hi : i < k then if ht : t < k then G ⟨i, hi⟩ ⟨t, ht⟩ else 0 else 0
  | 1 =>
    if h : 0 < k ∧ i < k ∧ t < k then
      det2 (G ⟨0, h.1⟩ ⟨0, h.1⟩) (G ⟨0, h.1⟩ ⟨t, h.2.2⟩)
           (G ⟨i, h.2.1⟩ ⟨0, h.1⟩) (G ⟨i, h.2.1⟩ ⟨t, h.2.2⟩)
    else 0
  | 2 =>
    if h : 1 < k ∧ i < k ∧ t < k then
      let f0 : Fin k := ⟨0, by omega⟩; let f1 : Fin k := ⟨1, h.1⟩
      let fi : Fin k := ⟨i, h.2.1⟩; let ft : Fin k := ⟨t, h.2.2⟩
      det3 (G f0 f0) (G f0 f1) (G f0 ft)
           (G f1 f0) (G f1 f1) (G f1 ft)
           (G fi f0) (G fi f1) (G fi ft)
    else 0
  | 3 =>
    if h : 2 < k ∧ i < k ∧ t < k then
      let f0 : Fin k := ⟨0, by omega⟩; let f1 : Fin k := ⟨1, by omega⟩
      let f2 : Fin k := ⟨2, h.1⟩; let fi : Fin k := ⟨i, h.2.1⟩; let ft : Fin k := ⟨t, h.2.2⟩
      det4 (G f0 f0) (G f0 f1) (G f0 f2) (G f0 ft)
           (G f1 f0) (G f1 f1) (G f1 f2) (G f1 ft)
           (G f2 f0) (G f2 f1) (G f2 f2) (G f2 ft)
           (G fi f0) (G fi f1) (G fi f2) (G fi ft)
    else 0
  | _ + 4 => 0

def bD {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : Nat → Int
  | 0 => 1
  | j + 1 => bminor G j j j

def bLam {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (i j : Nat) : Int :=
  bminor G i j j

/-- **Sylvester–Bareiss exact integer identity for `m = 1`:**
`bD G 1 * bminor G i j 1 - bLam G i 1 * bLam G j 1 = bD G 1 * bminor G i j 2`?
Check: `d[2] * u_1 - lam[i][1] * lam[j][1] = d[1] * bminor G i j 2`!
All three cases (`m = 0, 1, 2`) close purely by `ring`! -/
theorem bareiss_step_0 {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a) {i j : Nat}
    (h0 : 0 < k) (hi : i < k) (hj : j < k) :
    bD G 1 * bminor G i j 0 - bLam G i 0 * bLam G j 0 = 1 * bminor G i j 1 := by
  simp only [bD, bLam, bminor, det2, h0, hi, hj, and_self, dite_true]
  rw [hS ⟨j, hj⟩ ⟨0, h0⟩]; ring

theorem bareiss_step_1 {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a) {i j : Nat} (h1 : 1 < k) (hi : i < k) (hj : j < k) :
    bD G 2 * bminor G i j 1 - bLam G i 1 * bLam G j 1 = bD G 1 * bminor G i j 2 := by
  have h0 : 0 < k := by omega
  simp [bD, bLam, bminor, det2, det3, h0, h1, hi, hj]
  rw [hS ⟨j, hj⟩ ⟨0, h0⟩, hS ⟨j, hj⟩ ⟨1, h1⟩, hS ⟨1, h1⟩ ⟨0, h0⟩]
  ring

theorem bareiss_step_2 {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a) {i j : Nat} (h2 : 2 < k) (hi : i < k) (hj : j < k) :
    bD G 3 * bminor G i j 2 - bLam G i 2 * bLam G j 2 = bD G 2 * bminor G i j 3 := by
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  simp [bD, bLam, bminor, det2, det3, det4, h0, h1, h2, hi, hj]
  rw [hS ⟨j, hj⟩ ⟨0, h0⟩, hS ⟨j, hj⟩ ⟨1, h1⟩, hS ⟨j, hj⟩ ⟨2, h2⟩,
      hS ⟨1, h1⟩ ⟨0, h0⟩, hS ⟨2, h2⟩ ⟨0, h0⟩, hS ⟨2, h2⟩ ⟨1, h1⟩]
  ring

/-- **Adjacent swap Bareiss identity (`k ≤ 4`):**
Swapping rows `s - 1` and `s` (`1 ≤ s < k`) satisfies:
`bD G' s * bD G s = bD G (s + 1) * bD G (s - 1) + bLam G s (s - 1) ^ 2`
and leaves `bD G' m = bD G m` for all `m ≠ s`! -/
theorem bareiss_swap_d_1 {k : Nat} (B : Fin k → Fin k → Int) (h1 : 1 < k) :
    let G := gramMat B; let G' := gramMat (rowSwap B ⟨0, by omega⟩ ⟨1, h1⟩)
    bD G' 1 * bD G 1 = bD G 2 * bD G 0 + bLam G 1 0 ^ 2 := by
  intro G G'
  have h0 : 0 < k := by omega
  have hswap : ∀ a b : Fin k, G' a b = G (if a = ⟨0, h0⟩ then ⟨1, h1⟩ else if a = ⟨1, h1⟩ then ⟨0, h0⟩ else a)
      (if b = ⟨0, h0⟩ then ⟨1, h1⟩ else if b = ⟨1, h1⟩ then ⟨0, h0⟩ else b) := by
    intro a b; simp only [G, G', gramMat, rowSwap, Matrix.of_apply]; split_ifs <;> rfl
  have h01 : (⟨0, h0⟩ : Fin k) ≠ ⟨1, h1⟩ := by intro h; simp [Fin.ext_iff] at h
  have hsym : G ⟨1, h1⟩ ⟨0, h0⟩ = G ⟨0, h0⟩ ⟨1, h1⟩ := by simp [G, gramMat, vdot, mul_comm]
  simp [bD, bLam, bminor, det2, h0, h1, hswap, h01, h01.symm, hsym]; ring

theorem bareiss_swap_d_2 {k : Nat} (B : Fin k → Fin k → Int) (h2 : 2 < k) :
    let G := gramMat B; let G' := gramMat (rowSwap B ⟨1, by omega⟩ ⟨2, h2⟩)
    bD G' 2 * bD G 2 = bD G 3 * bD G 1 + bLam G 2 1 ^ 2 := by
  intro G G'
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  have hswap : ∀ a b : Fin k, G' a b = G (if a = ⟨1, h1⟩ then ⟨2, h2⟩ else if a = ⟨2, h2⟩ then ⟨1, h1⟩ else a)
      (if b = ⟨1, h1⟩ then ⟨2, h2⟩ else if b = ⟨2, h2⟩ then ⟨1, h1⟩ else b) := by
    intro a b; simp only [G, G', gramMat, rowSwap, Matrix.of_apply]; split_ifs <;> rfl
  have hsym : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have h01 : (⟨0, h0⟩ : Fin k) ≠ ⟨1, h1⟩ := by intro h; simp [Fin.ext_iff] at h
  have h02 : (⟨0, h0⟩ : Fin k) ≠ ⟨2, h2⟩ := by intro h; simp [Fin.ext_iff] at h
  have h12 : (⟨1, h1⟩ : Fin k) ≠ ⟨2, h2⟩ := by intro h; simp [Fin.ext_iff] at h
  simp [bD, bLam, bminor, det2, det3, h0, h1, h2, hswap, h01, h02, h12, h01.symm, h02.symm, h12.symm]
  rw [hsym ⟨1, h1⟩ ⟨0, h0⟩, hsym ⟨2, h2⟩ ⟨0, h0⟩, hsym ⟨2, h2⟩ ⟨1, h1⟩]; ring

theorem bareiss_swap_d_3 {k : Nat} (B : Fin k → Fin k → Int) (h3 : 3 < k) :
    let G := gramMat B; let G' := gramMat (rowSwap B ⟨2, by omega⟩ ⟨3, h3⟩)
    bD G' 3 * bD G 3 = bD G 4 * bD G 2 + bLam G 3 2 ^ 2 := by
  intro G G'
  have h0 : 0 < k := by omega
  have h1 : 1 < k := by omega
  have h2 : 2 < k := by omega
  have hswap : ∀ a b : Fin k, G' a b = G (if a = ⟨2, h2⟩ then ⟨3, h3⟩ else if a = ⟨3, h3⟩ then ⟨2, h2⟩ else a)
      (if b = ⟨2, h2⟩ then ⟨3, h3⟩ else if b = ⟨3, h3⟩ then ⟨2, h2⟩ else b) := by
    intro a b; simp only [G, G', gramMat, rowSwap, Matrix.of_apply]; split_ifs <;> rfl
  have hsym : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
  have hne : ∀ (a b : Nat) (ha : a < k) (hb : b < k), a ≠ b → (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩ :=
    fun _ _ _ _ h heq => h (congrArg Fin.val heq)
  simp [bD, bLam, bminor, det2, det3, det4, h0, h1, h2, h3, hswap,
    hne 0 2 h0 h2 (by omega), hne 0 3 h0 h3 (by omega),
    hne 1 2 h1 h2 (by omega), hne 1 3 h1 h3 (by omega),
    hne 2 3 h2 h3 (by omega), hne 3 2 h3 h2 (by omega)]
  rw [hsym ⟨1, h1⟩ ⟨0, h0⟩, hsym ⟨2, h2⟩ ⟨0, h0⟩, hsym ⟨2, h2⟩ ⟨1, h1⟩,
      hsym ⟨3, h3⟩ ⟨0, h0⟩, hsym ⟨3, h3⟩ ⟨1, h1⟩, hsym ⟨3, h3⟩ ⟨2, h2⟩]
  ring

/-- `bD G k = (det B)^2` for `k ∈ {1, 2, 3, 4}`! -/
theorem bD_eq_det_sq {k : Nat} (B : Fin k → Fin k → Int) (hk : 1 ≤ k ∧ k ≤ 4) :
    bD (gramMat B) k = (Matrix.of B).det ^ 2 := by
  have hG : gramMat B = (Matrix.of B) * (Matrix.of B).transpose := by
    ext i j; simp [gramMat, vdot, Matrix.mul_apply, Matrix.transpose_apply]
  have hdetG : (gramMat B).det = (Matrix.of B).det ^ 2 := by
    rw [hG, Matrix.det_mul, Matrix.det_transpose, sq]
  rw [← hdetG]
  obtain ⟨hlo, hhi⟩ := hk
  interval_cases k
  · simp [bD, bminor, Matrix.det_fin_one]
  · simp [bD, bminor, det2, Matrix.det_fin_two]
  · simp [bD, bminor, det2, det3, Matrix.det_fin_three]; ring
  · simp only [bD, bminor, det2, det3, det4,
      show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
      show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide, and_self, dite_true,
      Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
      Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
    norm_num
    ring

/-- Positive-definiteness of leading principal minors `bD G m > 0` for `m ≤ k` whenever `det B ≠ 0`. -/
theorem bD_pos {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k ∧ k ≤ 4) {m : Nat} (hm : m ≤ k) :
    0 < bD (gramMat B) m := by
  have hinj : ∀ x : Fin k → Int, (∀ r : Fin k, ∑ i, B i r * x i = 0) → x = 0 := by
    intro x hx
    have hm' : (Matrix.of B).transpose.mulVec x = 0 := by
      funext r; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply] using hx r
    have hdt : (Matrix.of B).transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdet
    have := congrArg (fun v => (Matrix.of B).transpose.adjugate.mulVec v) hm'
    rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
        Matrix.smul_mulVec, Matrix.one_mulVec] at this
    funext i; have := congrFun this i; simp at this
    exact this.resolve_left hdt
  have hlo := hk.1; have hhi := hk.2
  have hdetG : ∀ (s : Nat) (hs : 1 ≤ s ∧ s ≤ k),
      let G := gramMat B
      0 < bD G s := by
    intro s ⟨hs1, hsk⟩ G
    -- Let Ms = first s rows of B transposed; Ms^T * Ms is the leading s × s block of G!
    -- Show every nonzero x : Fin s → Int gives positive x^T (leading block) x, then by induction
    -- on s (completing the square) the determinant is strictly positive!
    have hpd : ∀ (s : Nat) (hs : s ≤ k) (x : Fin s → Int), x ≠ 0 →
        0 < ∑ r : Fin k, (∑ j : Fin s, x j * B ⟨j.val, by omega⟩ r) ^ 2 := by
      intro s' hs' x hx
      let xk : Fin k → Int := fun i => if hi : i.val < s' then x ⟨i.val, hi⟩ else 0
      have hxk_ne : xk ≠ 0 := fun h => hx (by
        funext j; have := congrFun h ⟨j.val, by omega⟩; simpa [xk, j.isLt] using this)
      have hnz : ∃ r : Fin k, ∑ i : Fin k, B i r * xk i ≠ 0 := by
        by_contra h; push Not at h; exact hxk_ne (hinj xk h)
      obtain ⟨r0, hr0⟩ := hnz
      have heq_r : ∀ r : Fin k, (∑ j : Fin s', x j * B ⟨j.val, by omega⟩ r) = ∑ i : Fin k, B i r * xk i := by
        intro r
        have hsum : (∑ i : Fin k, B i r * xk i) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < s'), B i r * xk i := by
          symm; apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i _ hi; simp at hi; simp [xk, hi]
        rw [hsum]
        refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
          (fun j _ => by simp [j.isLt])
          (fun a b _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i hi => ⟨⟨i.val, (Finset.mem_filter.mp hi).2⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by simp [xk, j.isLt, mul_comm])
      exact (sq_pos_of_ne_zero (by rwa [heq_r r0])).trans_le
        (Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ r0))
    -- Now prove bD G s > 0 for s = 1, 2, 3, 4 by evaluating the quadratic form at the Schur complement vector!
    have hq_exp : ∀ (s' : Nat) (hs' : s' ≤ k) (x : Fin s' → Int),
        ∑ r : Fin k, (∑ j : Fin s', x j * B ⟨j.val, by omega⟩ r) ^ 2 =
        ∑ i : Fin s', ∑ j : Fin s', x i * G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * x j := by
      intro s' hs' x
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp [G, gramMat, vdot, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    have hd1 : 1 ≤ k → 0 < bD G 1 := by
      intro h1
      have hp := hpd 1 h1 ![1] (by intro h; have := congrFun h 0; norm_num at this)
      rw [hq_exp 1 h1] at hp
      simpa [bD, bminor, Fin.sum_univ_one, show 0 < k by omega] using hp
    have hd2 : 2 ≤ k → 0 < bD G 2 := by
      intro h2
      have h1pos := hd1 (by omega)
      set a := G ⟨0, by omega⟩ ⟨0, by omega⟩
      set b := G ⟨0, by omega⟩ ⟨1, by omega⟩
      have ha_pos : 0 < a := by
        simpa [bD, bminor, a, show 0 < k by omega] using h1pos
      have hp := hpd 2 h2 ![-b, a] (by intro h; have := congrFun h 1; simp at this; omega)
      rw [hq_exp 2 h2] at hp
      have hsym : G ⟨1, by omega⟩ ⟨0, by omega⟩ = b := by simp [G, gramMat, vdot, b, mul_comm]
      have hval : (∑ i : Fin 2, ∑ j : Fin 2, (![-b, a] : Fin 2 → Int) i * G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * (![-b, a] : Fin 2 → Int) j) =
          a * bD G 2 := by
        simp [Fin.sum_univ_two, bD, bminor, det2, hsym, show 0 < k by omega, show 1 < k by omega]; ring
      rw [hval] at hp
      nlinarith
    have hd3 : 3 ≤ k → 0 < bD G 3 := by
      intro h3
      have h2pos := hd2 (by omega)
      -- Use cofactor vector `x = [cof0, cof1, bD G 2]`! `x^T G_3 x = bD G 2 * bD G 3`!
      let f0 : Fin k := ⟨0, by omega⟩; let f1 : Fin k := ⟨1, by omega⟩; let f2 : Fin k := ⟨2, by omega⟩
      let x : Fin 3 → Int := ![det2 (G f0 f1) (G f0 f2) (G f1 f1) (G f1 f2),
                               -det2 (G f0 f0) (G f0 f2) (G f1 f0) (G f1 f2),
                               bD G 2]
      have hx_ne : x ≠ 0 := by intro h; have := congrFun h 2; simp [x] at this; exact h2pos.ne' this
      have hp := hpd 3 h3 x hx_ne
      rw [hq_exp 3 h3] at hp
      have hsym : ∀ a b : Fin k, G a b = G b a := fun a b => by simp [G, gramMat, vdot, mul_comm]
      have hval : (∑ i : Fin 3, ∑ j : Fin 3, x i * G ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ * x j) =
          bD G 2 * bD G 3 := by
        simp [Fin.sum_univ_three, x, f0, f1, f2, bD, bminor, det2, det3,
          show 0 < k by omega, show 1 < k by omega, show 2 < k by omega]
        rw [hsym ⟨1, by omega⟩ ⟨0, by omega⟩, hsym ⟨2, by omega⟩ ⟨0, by omega⟩, hsym ⟨2, by omega⟩ ⟨1, by omega⟩]
        ring
      rw [hval] at hp; nlinarith
    have hs4 : s ≤ 4 := by omega
    interval_cases s
    · exact hd1 (by omega)
    · exact hd2 (by omega)
    · exact hd3 (by omega)
    · have hk4 : k = 4 := by omega
      subst hk4
      rw [bD_eq_det_sq B hk]; exact sq_pos_of_ne_zero hdet
  cases m with
  | zero => simp [bD]
  | succ s => exact hdetG (s + 1) ⟨by omega, hm⟩

/-- Exactness of `roundSym` update on `bD` and `bLam`: replacing `B[i]` by `B[i] - q * B[j]` (`j < i`)
leaves all `bD G m` unchanged and updates `bLam G i m` linearly! -/
theorem rowUpdate_bD {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (hj : j.val < i.val) (q : Int)
    {m : Nat} (hm : m ≤ k) (hmk : k ≤ 4) :
    bD (gramMat (rowUpdate B i j q)) m = bD (gramMat B) m := by
  have hG : ∀ a b : Fin k, a ≠ i → b ≠ i → gramMat (rowUpdate B i j q) a b = gramMat B a b := by
    intro a b ha hb; simp only [gramMat, Matrix.of_apply, vdot, rowUpdate, ha, hb, ite_false]
  have hm4 : m ≤ 4 := by omega
  by_cases hmi : m ≤ i.val
  · cases m with
    | zero => rfl
    | succ s =>
      have hs_le : s ≤ 3 := by omega
      have hG' : ∀ a b : Nat, (ha : a < k) → (hb : b < k) → a ≤ s → b ≤ s →
          gramMat (rowUpdate B i j q) ⟨a, ha⟩ ⟨b, hb⟩ = gramMat B ⟨a, ha⟩ ⟨b, hb⟩ :=
        fun _ _ _ _ ha' hb' => hG _ _ (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
      interval_cases s
      · simp only [bD, bminor, show (0 : Nat) < k by omega, and_self, dite_true,
          hG' 0 0 (by omega) (by omega) (by omega) (by omega)]
      · simp only [bD, bminor, det2, show (0 : Nat) < k by omega, show (1 : Nat) < k by omega, and_self, dite_true,
          hG' 0 0 (by omega) (by omega) (by omega) (by omega), hG' 0 1 (by omega) (by omega) (by omega) (by omega),
          hG' 1 0 (by omega) (by omega) (by omega) (by omega), hG' 1 1 (by omega) (by omega) (by omega) (by omega)]
      · simp only [bD, bminor, det2, det3, show (0 : Nat) < k by omega, show (1 : Nat) < k by omega,
          show (2 : Nat) < k by omega, and_self, dite_true,
          hG' 0 0 (by omega) (by omega) (by omega) (by omega), hG' 0 1 (by omega) (by omega) (by omega) (by omega),
          hG' 0 2 (by omega) (by omega) (by omega) (by omega), hG' 1 0 (by omega) (by omega) (by omega) (by omega),
          hG' 1 1 (by omega) (by omega) (by omega) (by omega), hG' 1 2 (by omega) (by omega) (by omega) (by omega),
          hG' 2 0 (by omega) (by omega) (by omega) (by omega), hG' 2 1 (by omega) (by omega) (by omega) (by omega),
          hG' 2 2 (by omega) (by omega) (by omega) (by omega)]
      · omega
  · -- `m > i.val`: `bD` is the squared determinant of the first `m` rows; row-add preserves it!
    have hlo : 1 ≤ m := by omega
    let Bm : Fin m → Fin k → Int := fun a r => B ⟨a.val, by omega⟩ r
    let Bm' : Fin m → Fin k → Int := fun a r => rowUpdate B i j q ⟨a.val, by omega⟩ r
    have hBm : bD (gramMat B) m = (Matrix.of Bm * (Matrix.of Bm).transpose).det := by
      have hsub : ∀ a b : Fin m, (Matrix.of Bm * (Matrix.of Bm).transpose) a b =
          gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := fun a b => by
        simp [Matrix.mul_apply, Matrix.transpose_apply, Bm, gramMat, vdot]
      interval_cases m
      · rw [Matrix.det_fin_one, hsub]; simp [bD, bminor, show (0 : Nat) < k by omega]
      · rw [Matrix.det_fin_two, hsub, hsub, hsub, hsub]
        simp only [bD, bminor, det2, show (0 : Nat) < k by omega, show (1 : Nat) < k by omega,
          and_self, dite_true, Fin.val_zero, Fin.val_one]
      · rw [Matrix.det_fin_three]; simp only [hsub, bD, bminor, det2, det3,
          show (0 : Nat) < k by omega, show (1 : Nat) < k by omega, show (2 : Nat) < k by omega,
          and_self, dite_true, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
      · simp only [bD, bminor, det2, det3, det4, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
          Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, hsub,
          show (0 : Nat) < k by omega, show (1 : Nat) < k by omega,
          show (2 : Nat) < k by omega, show (3 : Nat) < k by omega, and_self, dite_true,
          Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
        norm_num
        ring
    have hBm' : bD (gramMat (rowUpdate B i j q)) m = (Matrix.of Bm' * (Matrix.of Bm').transpose).det := by
      have hsub : ∀ a b : Fin m, (Matrix.of Bm' * (Matrix.of Bm').transpose) a b =
          gramMat (rowUpdate B i j q) ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := fun a b => by
        simp [Matrix.mul_apply, Matrix.transpose_apply, Bm', gramMat, vdot]
      interval_cases m
      · rw [Matrix.det_fin_one, hsub]; simp [bD, bminor, show (0 : Nat) < k by omega]
      · rw [Matrix.det_fin_two, hsub, hsub, hsub, hsub]
        simp only [bD, bminor, det2, show (0 : Nat) < k by omega, show (1 : Nat) < k by omega,
          and_self, dite_true, Fin.val_zero, Fin.val_one]
      · rw [Matrix.det_fin_three]; simp only [hsub, bD, bminor, det2, det3,
          show (0 : Nat) < k by omega, show (1 : Nat) < k by omega, show (2 : Nat) < k by omega,
          and_self, dite_true, Fin.val_zero, Fin.val_one, Fin.val_two]; ring
      · simp only [bD, bminor, det2, det3, det4, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
          Matrix.det_fin_three, Matrix.submatrix_apply, Fin.succAbove, hsub,
          show (0 : Nat) < k by omega, show (1 : Nat) < k by omega,
          show (2 : Nat) < k by omega, show (3 : Nat) < k by omega, and_self, dite_true,
          Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl]
        norm_num
        ring
    rw [hBm, hBm']
    let im : Fin m := ⟨i.val, by omega⟩
    let jm : Fin m := ⟨j.val, by omega⟩
    have hne : jm ≠ im := fun h => by have := congrArg Fin.val h; dsimp [im, jm] at this; omega
    let E : Matrix (Fin m) (Fin m) Int :=
      Matrix.of fun a b => if a = b then 1 else if a = im ∧ b = jm then -q else 0
    have hEm : Matrix.of Bm' = E * Matrix.of Bm := by
      ext a r
      simp only [Matrix.mul_apply, Matrix.of_apply, E, Bm', Bm, rowUpdate]
      by_cases ha : a = im
      · have h_eq_i : (⟨a.val, by omega⟩ : Fin k) = i := by
          apply Fin.ext; have := congrArg Fin.val ha; dsimp [im] at this; exact this
        rw [if_pos h_eq_i]
        have : (∑ x : Fin m, (if a = x then (1 : Int) else if a = im ∧ x = jm then -q else 0) * B ⟨x.val, by omega⟩ r) =
            B i r - q * B j r := by
          let f : Fin m → Int := fun x => (if im = x then (1 : Int) else if x = jm then -q else 0) * B ⟨x.val, by omega⟩ r
          have hf_eq : ∀ x : Fin m, (if a = x then (1 : Int) else if a = im ∧ x = jm then -q else 0) * B ⟨x.val, by omega⟩ r = f x :=
            fun x => by simp [f, ha]
          simp_rw [hf_eq]
          rw [show (∑ x : Fin m, f x) = f im + f jm by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ im)]
            have hjm_mem : jm ∈ Finset.univ.erase im := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ jm⟩
            rw [← Finset.add_sum_erase _ _ hjm_mem]
            have hz : ∑ x ∈ (Finset.univ.erase im).erase jm, f x = 0 :=
              Finset.sum_eq_zero fun x hx => by
                have hxj : x ≠ jm := (Finset.mem_erase.mp hx).1
                have hxi : x ≠ im := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
                simp [f, hxj, Ne.symm hxi]
            rw [hz, add_zero]]
          simp only [f, ite_true, hne, hne.symm, ite_false, show (⟨im.val, by omega⟩ : Fin k) = i from Fin.eta i i.isLt,
            show (⟨jm.val, by omega⟩ : Fin k) = j from Fin.eta j j.isLt]
          ring
        exact this.symm
      · have hne' : (⟨a.val, by omega⟩ : Fin k) ≠ i := fun h => ha (Fin.ext (by change a.val = i.val; exact congrArg Fin.val h))
        simp [ha, hne', ite_mul]
    have hEdet : E.det = 1 := by
      have hdet_gen : ∀ (im' jm' : Fin m), jm'.val < im'.val →
          (Matrix.of fun a b : Fin m => if a = b then (1 : Int) else if a = im' ∧ b = jm' then -q else 0).det = 1 := by
        intro im' jm' hlt
        have hm2 : 2 ≤ m := by omega
        have htri : ∀ a b : Fin m, a < b →
            (if a = b then (1 : Int) else if a = im' ∧ b = jm' then -q else 0) = 0 := by
          intro a b hab
          have hne : a ≠ b := ne_of_lt hab
          rw [if_neg hne, if_neg]; rintro ⟨rfl, rfl⟩; omega
        rw [Matrix.det_of_lowerTriangular _ (fun a b hab => by simp [htri a b hab])]
        simp
      exact hdet_gen im jm hj
    rw [hEm, Matrix.transpose_mul,
        show E * Matrix.of Bm * ((Matrix.of Bm).transpose * E.transpose) =
          E * (Matrix.of Bm * (Matrix.of Bm).transpose) * E.transpose by simp [Matrix.mul_assoc],
        Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hEdet]; ring

theorem rowUpdate_bLam_eq {k : Nat} (B : Fin k → Fin k → Int) (i j : Fin k) (hj : j.val < i.val)
    (q : Int) (m : Nat) (hm : m ≤ j.val) (hk : k ≤ 4) :
    bLam (gramMat (rowUpdate B i j q)) i.val m =
      bLam (gramMat B) i.val m - q * (if m < j.val then bLam (gramMat B) j.val m else bD (gramMat B) (j.val + 1)) := by
  have hi := i.isLt; have hjk := j.isLt
  have hG : ∀ a b : Fin k, gramMat (rowUpdate B i j q) a b =
      if a = i ∧ b = i then gramMat B i i - 2 * q * gramMat B i j + q ^ 2 * gramMat B j j
      else if a = i then gramMat B i b - q * gramMat B j b
      else if b = i then gramMat B a i - q * gramMat B a j
      else gramMat B a b := by
    intro a b
    have hne : j ≠ i := fun h => by have := congrArg Fin.val h; omega
    by_cases ha : a = i <;> by_cases hb : b = i
    · rw [ha, hb]
      simp only [gramMat, rowUpdate, Matrix.of_apply, ite_true, hne, ite_false, vdot,
        mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    · rw [ha]; simp only [gramMat, rowUpdate, Matrix.of_apply, ite_true, hb, ite_false, hne, vdot,
        mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    · rw [hb]; simp only [gramMat, rowUpdate, Matrix.of_apply, ite_true, ha, ite_false, hne, vdot,
        mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    · simp only [gramMat, Matrix.of_apply, vdot, rowUpdate, ha, hb, and_self, ite_false]
  have hsym : ∀ a b : Fin k, gramMat B a b = gramMat B b a :=
    fun a b => by simp [gramMat, vdot, mul_comm]
  have hi_ne : ∀ (t : Nat) (ht : t < k), t < i.val → (⟨t, ht⟩ : Fin k) ≠ i :=
    fun _ _ h heq => by have := congrArg Fin.val heq; dsimp at this; omega
  have hfi : (⟨i.val, i.isLt⟩ : Fin k) = i := Fin.eta i i.isLt
  have hstep : ∀ (a b c : Nat), a = i.val → b = j.val → c = m → c ≤ b → b < a → a < k → k ≤ 4 →
      bLam (gramMat (rowUpdate B i j q)) a c =
      bLam (gramMat B) a c - q * (if c < b then bLam (gramMat B) b c else bD (gramMat B) (b + 1)) := by
    rintro a b c rfl rfl rfl hcb hba hak hk4
    have hc2 : c ≤ 2 := by omega
    interval_cases c
    · have h0k : 0 < k := by omega
      have h0ne : (⟨0, h0k⟩ : Fin k) ≠ i := hi_ne 0 h0k (by omega)
      simp only [bLam, bD, bminor, det2, h0k, hak, hjk, hfi, ite_true, hG, h0ne, and_false, and_self, dite_true, ite_false]
      by_cases hb0 : 0 < j.val
      · have h1k : 1 < k := by omega
        have h1ne : (⟨1, h1k⟩ : Fin k) ≠ i := hi_ne 1 h1k (by omega)
        simp only [hb0, ite_true, h1k, Fin.eta j j.isLt, and_self, dite_true, h1ne, and_false, ite_false]
        try rw [hsym ⟨0, h0k⟩ i]; try rw [hsym i ⟨0, h0k⟩]
      · have hj0 : j = ⟨0, h0k⟩ := Fin.ext (by dsimp; omega)
        simp only [hb0, ite_false, hj0, and_self, dite_true, h0ne, and_false, ite_false, lt_irrefl]
        try rw [hsym ⟨0, h0k⟩ i]; try rw [hsym i ⟨0, h0k⟩]
    · have h0k : 0 < k := by omega
      have h1k : 1 < k := by omega
      have h0ne : (⟨0, h0k⟩ : Fin k) ≠ i := hi_ne 0 h0k (by omega)
      have h1ne : (⟨1, h1k⟩ : Fin k) ≠ i := hi_ne 1 h1k (by omega)
      simp only [bLam, bD, bminor, det2, det3, h0k, h1k, hak, hjk, hfi, ite_true, hG, h0ne, h1ne, and_false, and_self, dite_true, ite_false]
      by_cases hb1 : 1 < j.val
      · have h2k : 2 < k := by omega
        have h2ne : (⟨2, h2k⟩ : Fin k) ≠ i := hi_ne 2 h2k (by omega)
        simp only [hb1, ite_true, h2k, Fin.eta j j.isLt, and_self, dite_true, h2ne, and_false, ite_false]
        have hs01 : gramMat B ⟨1, h1k⟩ ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ ⟨1, h1k⟩ := hsym _ _
        have hs0j : gramMat B j ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ j := hsym _ _
        have hs0i : gramMat B i ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ i := hsym _ _
        simp only [hs01, hs0j, hs0i]; ring
      · have hj1 : j = ⟨1, h1k⟩ := Fin.ext (by dsimp; omega)
        have hnot1 : ¬(1 < j.val) := by omega
        simp only [hnot1, ite_false, hj1, and_self, dite_true, h1ne, and_false, ite_false, lt_irrefl]
        have hs01 : gramMat B ⟨1, h1k⟩ ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ ⟨1, h1k⟩ := hsym _ _
        have hs0i : gramMat B i ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ i := hsym _ _
        simp only [hs01, hs0i]; ring
    · have h0k : 0 < k := by omega
      have h1k : 1 < k := by omega
      have h2k : 2 < k := by omega
      have h0ne : (⟨0, h0k⟩ : Fin k) ≠ i := hi_ne 0 h0k (by omega)
      have h1ne : (⟨1, h1k⟩ : Fin k) ≠ i := hi_ne 1 h1k (by omega)
      have h2ne : (⟨2, h2k⟩ : Fin k) ≠ i := hi_ne 2 h2k (by omega)
      have hj2 : j = ⟨2, h2k⟩ := Fin.ext (by dsimp; omega)
      have hnot : ¬(2 < j.val) := by omega
      have h3k : 3 < k := by omega
      have hG2 := hG; rw [hj2] at hG2
      simp only [bLam, bD, bminor, det2, det3, det4, h0k, h1k, h2k, h3k, hak, hjk, hfi, hnot,
        ite_true, ite_false, lt_irrefl, hG2, hj2, h0ne, h1ne, h2ne, and_false, and_self, dite_true]
      have hs01 : gramMat B ⟨1, h1k⟩ ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ ⟨1, h1k⟩ := hsym _ _
      have hs02 : gramMat B ⟨2, h2k⟩ ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ ⟨2, h2k⟩ := hsym _ _
      have hs12 : gramMat B ⟨2, h2k⟩ ⟨1, h1k⟩ = gramMat B ⟨1, h1k⟩ ⟨2, h2k⟩ := hsym _ _
      have hs0i : gramMat B i ⟨0, h0k⟩ = gramMat B ⟨0, h0k⟩ i := hsym _ _
      have hs1i : gramMat B i ⟨1, h1k⟩ = gramMat B ⟨1, h1k⟩ i := hsym _ _
      have hs2i : gramMat B i ⟨2, h2k⟩ = gramMat B ⟨2, h2k⟩ i := hsym _ _
      simp only [hs01, hs02, hs12, hs0i, hs1i, hs2i]; ring
  exact hstep i.val j.val m rfl rfl rfl hm hj hi hk

/-- Adjacent row swap `s - 1 ↔ s` leaves all principal minors `bD G m` unchanged for `m ≠ s`. -/
theorem bareiss_swap_d_other {k : Nat} (B : Fin k → Fin k → Int) {s m : Nat}
    (hs1 : 1 ≤ s) (hsk : s < k) (hk : k ≤ 4) (hm : m ≤ k) (hne : m ≠ s) :
    bD (gramMat (rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩)) m = bD (gramMat B) m := by
  have hswap : ∀ a b : Fin k, gramMat (rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩) a b =
      gramMat B (if a = ⟨s - 1, by omega⟩ then ⟨s, hsk⟩ else if a = ⟨s, hsk⟩ then ⟨s - 1, by omega⟩ else a)
                (if b = ⟨s - 1, by omega⟩ then ⟨s, hsk⟩ else if b = ⟨s, hsk⟩ then ⟨s - 1, by omega⟩ else b) := by
    intro a b; simp only [gramMat, rowSwap, Matrix.of_apply]; split_ifs <;> rfl
  have hsym : ∀ a b : Fin k, gramMat B a b = gramMat B b a :=
    fun a b => by simp [gramMat, vdot, mul_comm]
  have hfne : ∀ (a b : Nat) (ha : a < k) (hb : b < k), a ≠ b → (⟨a, ha⟩ : Fin k) ≠ ⟨b, hb⟩ :=
    fun _ _ _ _ h heq => h (congrArg Fin.val heq)
  have hm4 : m ≤ 4 := by omega
  interval_cases m
  · rfl
  · have h0k : 0 < k := by omega
    have hn1 : (⟨0, h0k⟩ : Fin k) ≠ ⟨s - 1, by omega⟩ := hfne 0 (s - 1) h0k (by omega) (by omega)
    have hn2 : (⟨0, h0k⟩ : Fin k) ≠ ⟨s, hsk⟩ := hfne 0 s h0k hsk (by omega)
    simp only [bD, bminor, h0k, hswap, hn1, hn2, ite_false]
  · have h0k : 0 < k := by omega
    have h1k : 1 < k := by omega
    by_cases hs3 : s = 1
    · subst hs3
      simp only [bD, bminor, det2, h0k, h1k, hswap,
        hfne 0 1 h0k h1k (by omega), hfne 1 0 h1k h0k (by omega),
        ite_true, ite_false, and_self, dite_true]
      try rw [hsym ⟨0, h0k⟩ ⟨1, h1k⟩]
      try rw [hsym ⟨1, h1k⟩ ⟨0, h0k⟩]
      ring
    · have h0a : (⟨0, h0k⟩ : Fin k) ≠ ⟨s - 1, by omega⟩ := hfne 0 (s - 1) h0k (by omega) (by omega)
      have h0b : (⟨0, h0k⟩ : Fin k) ≠ ⟨s, hsk⟩ := hfne 0 s h0k hsk (by omega)
      by_cases hs2 : s = 2
      · exact absurd hs2.symm hne
      · have h1a : (⟨1, h1k⟩ : Fin k) ≠ ⟨s - 1, by omega⟩ := hfne 1 (s - 1) h1k (by omega) (by omega)
        have h1b : (⟨1, h1k⟩ : Fin k) ≠ ⟨s, hsk⟩ := hfne 1 s h1k hsk (by omega)
        simp only [bD, bminor, det2, h0k, h1k, hswap, h0a, h0b, h1a, h1b, ite_false]
  · have h0k : 0 < k := by omega
    have h1k : 1 < k := by omega
    have h2k : 2 < k := by omega
    by_cases hs_1 : s = 1
    · subst hs_1
      simp only [bD, bminor, det2, det3, h0k, h1k, h2k, and_self, dite_true, hswap,
        hfne 2 0 h2k h0k (by omega), hfne 2 1 h2k h1k (by omega),
        hfne 0 1 h0k h1k (by omega), hfne 1 0 h1k h0k (by omega),
        ite_true, ite_false]
      try rw [hsym ⟨0, h0k⟩ ⟨1, h1k⟩]
      try rw [hsym ⟨0, h0k⟩ ⟨2, h2k⟩]
      try rw [hsym ⟨1, h1k⟩ ⟨2, h2k⟩]
      try rw [hsym ⟨1, h1k⟩ ⟨0, h0k⟩]
      try rw [hsym ⟨2, h2k⟩ ⟨0, h0k⟩]
      try rw [hsym ⟨2, h2k⟩ ⟨1, h1k⟩]
      ring
    · by_cases hs_2 : s = 2
      · subst hs_2
        simp only [bD, bminor, det2, det3, h0k, h1k, h2k, and_self, dite_true, hswap,
          hfne 0 1 h0k h1k (by omega), hfne 0 2 h0k h2k (by omega),
          hfne 1 2 h1k h2k (by omega), hfne 2 1 h2k h1k (by omega),
          ite_true, ite_false]
        try rw [hsym ⟨0, h0k⟩ ⟨1, h1k⟩]
        try rw [hsym ⟨0, h0k⟩ ⟨2, h2k⟩]
        try rw [hsym ⟨1, h1k⟩ ⟨2, h2k⟩]
        try rw [hsym ⟨1, h1k⟩ ⟨0, h0k⟩]
        try rw [hsym ⟨2, h2k⟩ ⟨0, h0k⟩]
        try rw [hsym ⟨2, h2k⟩ ⟨1, h1k⟩]
        ring
      · omega
  · -- m = 4 = k: full determinant squared is unchanged under row swap!
    have h4 : k = 4 := by omega
    subst h4
    have hG1 := bD_eq_det_sq B ⟨by omega, le_rfl⟩
    have hG2 := bD_eq_det_sq (rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩) ⟨by omega, le_rfl⟩
    rw [hG1, hG2]
    have hmat : Matrix.of (rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩) =
        (Matrix.of B).submatrix (Equiv.swap ⟨s - 1, by omega⟩ ⟨s, hsk⟩) id := by
      ext a b
      by_cases h1 : a = ⟨s - 1, by omega⟩
      · subst h1; simp [rowSwap]
      · by_cases h2 : a = ⟨s, hsk⟩
        · subst h2; simp [rowSwap, h1]
        · simp [rowSwap, h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
    rw [hmat, Matrix.det_permute]
    have hne' : (⟨s - 1, by omega⟩ : Fin 4) ≠ ⟨s, hsk⟩ := by intro h; simp [Fin.ext_iff] at h; omega
    rw [Equiv.Perm.sign_swap hne']; norm_num

/-- Rational Gram–Schmidt squared norms `gsNorm B j = d[j+1] / d[j]` and coefficients
`gsMu B i j = lam[i][j] / d[j+1]` (`j < i`). -/
def gsNorm {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (j : Nat) : ℚ :=
  (bD G (j + 1) : ℚ) / (bD G j : ℚ)

def gsMu {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (i j : Nat) : ℚ :=
  (bLam G i j : ℚ) / (bD G (j + 1) : ℚ)

/-- Exact Gram–Schmidt orthogonal decomposition of `qform G y` in `ℚ` for `k ∈ {1, 2, 3, 4}`! -/
theorem qform_gs_decomp {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a)
    (hpos : ∀ j < k, 0 < bD G (j + 1)) (hk : 1 ≤ k ∧ k ≤ 4) (y : Fin k → Int) :
    ((∑ i : Fin k, ∑ j : Fin k, y i * G i j * y j : Int) : ℚ) =
      ∑ j : Fin k, ((y j : ℚ) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
        gsMu G t.val j.val * (y t : ℚ)) ^ 2 * gsNorm G j.val := by
  have hd0 : (bD G 0 : ℚ) = 1 := by simp [bD]
  have hd_ne : ∀ j < k, (bD G (j + 1) : ℚ) ≠ 0 := fun j hj => by exact_mod_cast (hpos j hj).ne'
  obtain ⟨hlo, hhi⟩ := hk
  interval_cases k
  · have hf0 : Finset.univ.filter (fun t : Fin 1 => (0 : Fin 1).val < t.val) = ∅ := by decide
    simp [Fin.sum_univ_one, hf0, gsNorm, gsMu, bD, bminor]; ring
  · have h1 := hd_ne 0 (by omega)
    have h2 := hd_ne 1 (by omega)
    have hs10 : G 1 0 = G 0 1 := hS 1 0
    have hflt0 : Finset.univ.filter (fun t : Fin 2 => (0 : Nat) < t.val) = {1} := by decide
    have hflt1 : Finset.univ.filter (fun t : Fin 2 => (1 : Nat) < t.val) = ∅ := by decide
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, hflt0, hflt1, Finset.sum_singleton, Finset.sum_empty, add_zero,
      gsNorm, gsMu, hd0]
    simp only [bD, bLam, bminor, det2, show (0 : Nat) < 2 by decide, show (1 : Nat) < 2 by decide,
      and_self, dite_true] at h1 h2 ⊢
    have h1' : (G 0 0 : ℚ) ≠ 0 := by exact_mod_cast h1
    have h2' : (G 0 0 : ℚ) * (G 1 1 : ℚ) - (G 0 1 : ℚ) * (G 0 1 : ℚ) ≠ 0 := by
      simpa [bD, bminor, det2, hs10] using h2
    rw [hs10]
    simp only [show (⟨0, by decide⟩ : Fin 2) = 0 from rfl, show (⟨1, by decide⟩ : Fin 2) = 1 from rfl, hs10]
    push_cast; field_simp; ring
  · have h1 := hd_ne 0 (by omega)
    have h2 := hd_ne 1 (by omega)
    have h3 := hd_ne 2 (by omega)
    have hs10 : G 1 0 = G 0 1 := hS 1 0
    have hs20 : G 2 0 = G 0 2 := hS 2 0
    have hs21 : G 2 1 = G 1 2 := hS 2 1
    have hf0 : Finset.univ.filter (fun t : Fin 3 => (0 : Nat) < t.val) = {1, 2} := by decide
    have hf1 : Finset.univ.filter (fun t : Fin 3 => (1 : Nat) < t.val) = {2} := by decide
    have hf2 : Finset.univ.filter (fun t : Fin 3 => (2 : Nat) < t.val) = ∅ := by decide
    simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, hf0, hf1, hf2, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.sum_singleton, Finset.sum_empty, add_zero, gsNorm, gsMu, hd0]
    simp only [bD, bLam, bminor, det2, det3,
      show (0 : Nat) < 3 by decide, show (1 : Nat) < 3 by decide, show (2 : Nat) < 3 by decide,
      and_self, dite_true] at h1 h2 h3 ⊢
    simp only [hs10, hs20, hs21] at h1 h2 h3 ⊢
    have h1q : (G 0 0 : ℚ) ≠ 0 := by exact_mod_cast h1
    have h2q : (G 0 0 : ℚ) * (G 1 1 : ℚ) - (G 0 1 : ℚ) ^ 2 ≠ 0 := by
      have : (G 0 0 : ℚ) * (G 1 1 : ℚ) - (G 0 1 : ℚ) * (G 0 1 : ℚ) ≠ 0 := by simpa [hs10] using h2
      rwa [← sq] at this
    simp only [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, hs10, hs20, hs21]
    push_cast; field_simp; ring
  · have h1 := hd_ne 0 (by omega)
    have h2 := hd_ne 1 (by omega)
    have h3 := hd_ne 2 (by omega)
    have h4 := hd_ne 3 (by omega)
    have hs10 : G 1 0 = G 0 1 := hS 1 0
    have hs20 : G 2 0 = G 0 2 := hS 2 0
    have hs21 : G 2 1 = G 1 2 := hS 2 1
    have hs30 : G 3 0 = G 0 3 := hS 3 0
    have hs31 : G 3 1 = G 1 3 := hS 3 1
    have hs32 : G 3 2 = G 2 3 := hS 3 2
    have hf0 : Finset.univ.filter (fun t : Fin 4 => (0 : Fin 4).val < t.val) = {1, 2, 3} := by decide
    have hf1 : Finset.univ.filter (fun t : Fin 4 => (1 : Fin 4).val < t.val) = {2, 3} := by decide
    have hf2 : Finset.univ.filter (fun t : Fin 4 => (2 : Fin 4).val < t.val) = {3} := by decide
    have hf3 : Finset.univ.filter (fun t : Fin 4 => (3 : Fin 4).val < t.val) = ∅ := by decide
    simp only [Fin.sum_univ_four, hf0, hf1, hf2, hf3,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_singleton, Finset.sum_empty, add_zero, gsNorm, gsMu, hd0]
    simp only [bD, bLam, bminor, det2, det3, det4,
      show (0 : Nat) < 4 by decide, show (1 : Nat) < 4 by decide,
      show (2 : Nat) < 4 by decide, show (3 : Nat) < 4 by decide,
      Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 4).val = 3 from rfl,
      and_self, dite_true] at h1 h2 h3 h4 ⊢
    simp only [show (⟨0, by decide⟩ : Fin 4) = 0 from rfl, show (⟨1, by decide⟩ : Fin 4) = 1 from rfl,
      show (⟨2, by decide⟩ : Fin 4) = 2 from rfl, show (⟨3, by decide⟩ : Fin 4) = 3 from rfl,
      hs10, hs20, hs21, hs30, hs31, hs32] at h1 h2 h3 h4 ⊢
    set g00 : ℚ := (G 0 0 : ℚ); set g01 : ℚ := (G 0 1 : ℚ); set g02 : ℚ := (G 0 2 : ℚ); set g03 : ℚ := (G 0 3 : ℚ)
    set g11 : ℚ := (G 1 1 : ℚ); set g12 : ℚ := (G 1 2 : ℚ); set g13 : ℚ := (G 1 3 : ℚ)
    set g22 : ℚ := (G 2 2 : ℚ); set g23 : ℚ := (G 2 3 : ℚ); set g33 : ℚ := (G 3 3 : ℚ)
    set y0 : ℚ := (y 0 : ℚ); set y1 : ℚ := (y 1 : ℚ); set y2 : ℚ := (y 2 : ℚ); set y3 : ℚ := (y 3 : ℚ)
    have h1q : g00 ≠ 0 := h1
    have h2q : g00 * g11 - g01 * g01 ≠ 0 := by
      simpa only [g00, g11, g01, Int.cast_sub, Int.cast_mul] using h2
    have h2q' : g00 * g11 - g01 ^ 2 ≠ 0 := by rwa [← sq] at h2q
    have h3q : g00 * (g11 * g22 - g12 * g12) - g01 * (g01 * g22 - g12 * g02) + g02 * (g01 * g12 - g11 * g02) ≠ 0 := by
      simpa only [g00, g01, g02, g11, g12, g22, Int.cast_add, Int.cast_sub, Int.cast_mul] using h3
    field_simp
    push_cast [g00, g01, g02, g03, g11, g12, g13, g22, g23, g33, y0, y1, y2, y3]
    ring

/-- Diagonal Gram entry `G i i` equals `gsNorm G i + ∑_{j < i} gsMu G i j ^ 2 * gsNorm G j`. -/
theorem diag_gs_eq {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a)
    (hpos : ∀ j < k, 0 < bD G (j + 1)) (hk : 1 ≤ k ∧ k ≤ 4) (i : Fin k) :
    (G i i : ℚ) = gsNorm G i.val + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < i.val),
      gsMu G i.val j.val ^ 2 * gsNorm G j.val := by
  have hd := qform_gs_decomp G hS hpos hk (fun t => if t = i then 1 else 0)
  have hLHS : (∑ a : Fin k, ∑ b : Fin k, (if a = i then (1 : Int) else 0) * G a b *
      (if b = i then 1 else 0)) = G i i := by simp
  rw [hLHS] at hd
  rw [hd]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  congr 1
  · have : (∑ t ∈ Finset.univ.filter (fun t : Fin k => i.val < t.val),
        gsMu G t.val i.val * ((if t = i then (1 : Int) else 0) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have hlt := (Finset.mem_filter.mp ht).2
        simp [show t ≠ i from fun h => by rw [h] at hlt; exact lt_irrefl _ hlt]
    simp [this]
  · rw [show Finset.univ.filter (fun j : Fin k => j.val < i.val) =
        (Finset.univ.erase i).filter (fun j : Fin k => j.val < i.val) by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
          exact ⟨fun h => ⟨fun he => by subst he; exact lt_irrefl _ h, h⟩, And.right⟩]
    have hsub : (∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin k => j.val < i.val),
        gsMu G i.val j.val ^ 2 * gsNorm G j.val) =
        ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin k => j.val < i.val),
        ((if j = i then (1 : ℚ) else 0) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
            gsMu G t.val j.val * (if t = i then (1 : ℚ) else 0)) ^ 2 * gsNorm G j.val := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j.val < i.val := (Finset.mem_filter.mp hj).2
      have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      have hmem : i ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
      have hinner : (∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
          gsMu G t.val j.val * (if t = i then (1 : ℚ) else 0)) = gsMu G i.val j.val := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro t _ ht; simp [ht]
        · intro hn; exact absurd hmem hn
      simp only [hne, ite_false, hinner, zero_add]
    rw [hsub]
    have hcast : ∀ j : Fin k,
        (((if j = i then (1 : Int) else 0) : Int) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
            gsMu G t.val j.val * ((if t = i then (1 : Int) else 0) : Int)) ^ 2 * gsNorm G j.val =
        ((if j = i then (1 : ℚ) else 0) +
          ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
            gsMu G t.val j.val * (if t = i then (1 : ℚ) else 0)) ^ 2 * gsNorm G j.val := by
      intro j; simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]
    simp_rw [hcast]
    let f : Fin k → ℚ := fun j =>
      ((if j = i then (1 : ℚ) else 0) +
        ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
          gsMu G t.val j.val * (if t = i then (1 : ℚ) else 0)) ^ 2 * gsNorm G j.val
    change ∑ j ∈ Finset.univ.erase i, f j =
      ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin k => j.val < i.val), f j
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase i) (fun j : Fin k => j.val < i.val) f]
    have hzero : ∑ j ∈ (Finset.univ.erase i).filter (fun j : Fin k => ¬j.val < i.val), f j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hne : j ≠ i := (Finset.mem_erase.mp (Finset.mem_filter.mp hj).1).1
      have hnot : ¬j.val < i.val := (Finset.mem_filter.mp hj).2
      have hgt : i.val < j.val := lt_of_le_of_ne (not_lt.mp hnot) (fun h => hne (Fin.ext h.symm))
      have hz : (∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
          gsMu G t.val j.val * (if t = i then (1 : ℚ) else 0)) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have := (Finset.mem_filter.mp ht).2
          simp [show t ≠ i from fun h => by subst h; omega]
      try simp [f, hne, hz]
      exact fun h => absurd h hnot
    rw [hzero, add_zero]

/-- `gsNorm G i ≤ G i i` always! -/
theorem gsNorm_le_diag {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a)
    (hpos : ∀ j < k, 0 < bD G (j + 1)) (hk : 1 ≤ k ∧ k ≤ 4) (i : Fin k) :
    gsNorm G i.val ≤ (G i i : ℚ) := by
  have hd := qform_gs_decomp G hS hpos hk (fun t => if t = i then 1 else 0)
  have hLHS : (∑ a : Fin k, ∑ b : Fin k, (if a = i then (1 : Int) else 0) * G a b *
      (if b = i then 1 else 0)) = G i i := by simp
  let term : Fin k → ℚ := fun j =>
    (((if j = i then (1 : Int) else 0) : ℚ) +
      ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
        gsMu G t.val j.val * ((if t = i then (1 : Int) else 0) : ℚ)) ^ 2 * gsNorm G j.val
  have hterm_nn : ∀ j ∈ (Finset.univ : Finset (Fin k)), 0 ≤ term j := fun j _ => by
    apply mul_nonneg (sq_nonneg _)
    have hj : 0 < bD G (j.val + 1) := hpos j.val j.isLt
    have hj0 : 0 < bD G j.val := by
      cases h : j.val with
      | zero => simp [bD]
      | succ m => exact hpos m (by omega)
    exact div_nonneg (by exact_mod_cast hj.le) (by exact_mod_cast hj0.le)
  have hsingle : term i ≤ ∑ j : Fin k, term j :=
    Finset.single_le_sum hterm_nn (Finset.mem_univ i)
  have hti : term i = gsNorm G i.val := by
    have hz : (∑ t ∈ Finset.univ.filter (fun t : Fin k => i.val < t.val),
        gsMu G t.val i.val * ((if t = i then (1 : Int) else 0) : ℚ)) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have := (Finset.mem_filter.mp ht).2
        simp [show t ≠ i from fun h => by subst h; omega]
    dsimp [term]; simp [hz]
  refine hti.symm.trans_le (hsingle.trans_eq ?_)
  rw [← hLHS, hd]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [term]
  simp only [Int.cast_ite, Int.cast_one, Int.cast_zero]

/-- Pure `Nat` proof (zero extra axioms!) that `3 ^ 525 * 2 ^ 216 < 4 ^ 525`! -/
theorem lll_swaps_le_525 {swaps P P0 : Nat} (hP : 1 ≤ P) (hP0 : P0 < 2 ^ 216)
    (hdrop : 4 ^ swaps * P ≤ 3 ^ swaps * P0) : swaps ≤ 525 := by
  by_contra hgt
  push Not at hgt
  have hbase : 3 ^ 29 * 2 ^ 12 < 4 ^ 29 := by norm_num
  have h18 : (3 ^ 29 * 2 ^ 12) ^ 18 < (4 ^ 29) ^ 18 := Nat.pow_lt_pow_left hbase (by decide)
  have htail : 3 ^ 3 < 4 ^ 3 := by norm_num
  have hpow : 3 ^ 525 * 2 ^ 216 < 4 ^ 525 := by
    calc 3 ^ 525 * 2 ^ 216
        = (3 ^ 29) ^ 18 * (2 ^ 12) ^ 18 * 3 ^ 3 := by
          rw [← pow_mul, ← pow_mul, show 29 * 18 = 522 by decide, show 12 * 18 = 216 by decide,
              mul_right_comm, ← pow_add]
      _ = (3 ^ 29 * 2 ^ 12) ^ 18 * 3 ^ 3 := by rw [← mul_pow]
      _ < (4 ^ 29) ^ 18 * 4 ^ 3 := Nat.mul_lt_mul_of_lt_of_lt h18 htail
      _ = 4 ^ 525 := by rw [← pow_mul, show 29 * 18 = 522 by decide, ← pow_add]
  have hstep : 4 ^ 525 * 3 ^ (swaps - 525) ≤ 4 ^ swaps := by
    calc 4 ^ 525 * 3 ^ (swaps - 525)
        ≤ 4 ^ 525 * 4 ^ (swaps - 525) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = 4 ^ swaps := by rw [← pow_add, show 525 + (swaps - 525) = swaps by omega]
  have hcontra : 3 ^ swaps * 2 ^ 216 < 4 ^ swaps := by
    have hsplit : 3 ^ swaps * 2 ^ 216 = 3 ^ 525 * 2 ^ 216 * 3 ^ (swaps - 525) := by
      have : swaps = 525 + (swaps - 525) := by omega
      conv_lhs => rw [this, pow_add]
      ring
    rw [hsplit]
    exact (Nat.mul_lt_mul_of_pos_right hpow (Nat.pow_pos (by decide : 0 < 3))).trans_le hstep
  have hle : 4 ^ swaps ≤ 3 ^ swaps * 2 ^ 216 := calc
    4 ^ swaps ≤ 4 ^ swaps * P := Nat.le_mul_of_pos_right _ hP
    _ ≤ 3 ^ swaps * P0 := hdrop
    _ ≤ 3 ^ swaps * 2 ^ 216 := Nat.mul_le_mul_left _ hP0.le
  omega

/-- **Exact 4D enumeration completeness (`k ∈ {2, 3, 4}`):**
On any `δ = 3/4` LLL-reduced basis (`|2 * lam[i][j]| ≤ d[j+1]` and `ns[j+1] ≥ (1/2) * ns[j]`),
for every nonzero integer vector `y : Fin k → Int` with `qform G y < d[1]`:
replacing `y` by `-y` if `y[k-1] < 0` yields `y'` with `qform G y' = qform G y`, `y' ≠ 0`, and:
- `k = 2`: `y' 1 ∈ {0, 1}`
- `k = 3`: `y' 2 ∈ {0, 1, 2}` and `|y' 1 - roundSym(-lam[2][1]*y' 2, d[2])| ≤ 1`
- `k = 4`: `y' 3 ∈ {0, 1, 2}`, `|y' 2 - roundSym(-lam[3][2]*y' 3, d[3])| ≤ 2`,
  and `|y' 1 - roundSym(-(lam[2][1]*y' 2 + lam[3][1]*y' 3), d[2])| ≤ 1`.
Moreover, whenever `(y' 1, ..., y' (k-1)) ≠ 0`, setting `y' 0 := roundSym(-∑_{t>0} lam[t][0]*y' t, d[1])`
preserves `y' ≠ 0` and can only decrease or preserve `qform G y'`. -/
theorem enum_box_complete {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hS : ∀ a b, G a b = G b a)
    (hpos : ∀ j < k, 0 < bD G (j + 1))
    (hk : 2 ≤ k ∧ k ≤ 4)
    (hlov : ∀ s : Nat, 1 ≤ s → s < k →
      3 * bD G s ^ 2 ≤ 4 * (bD G (s + 1) * bD G (s - 1) + bLam G s (s - 1) ^ 2))
    (hred : ∀ i j : Nat, j < i → i < k → |2 * bLam G i j| ≤ bD G (j + 1))
    (y : Fin k → Int) (hy_ne : y ≠ 0)
    (hy_lt : (∑ i : Fin k, ∑ j : Fin k, y i * G i j * y j) < bD G 1) :
    ∃ y' : Fin k → Int, y' ≠ 0 ∧
      (∑ i : Fin k, ∑ j : Fin k, y' i * G i j * y' j) ≤
        (∑ i : Fin k, ∑ j : Fin k, y i * G i j * y j) ∧
      y' ⟨0, by omega⟩ = roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
        bLam G t.val 0 * y' t)) (bD G 1) ∧
      (if h4 : k = 4 then
        (0 ≤ y' ⟨3, by omega⟩ ∧ y' ⟨3, by omega⟩ ≤ 2) ∧
        |y' ⟨2, by omega⟩ - roundSym (-(bLam G 3 2 * y' ⟨3, by omega⟩)) (bD G 3)| ≤ 2 ∧
        |y' ⟨1, by omega⟩ - roundSym (-(bLam G 2 1 * y' ⟨2, by omega⟩ + bLam G 3 1 * y' ⟨3, by omega⟩)) (bD G 2)| ≤ 1
       else if h3 : k = 3 then
        (0 ≤ y' ⟨2, by omega⟩ ∧ y' ⟨2, by omega⟩ ≤ 2) ∧
        |y' ⟨1, by omega⟩ - roundSym (-(bLam G 2 1 * y' ⟨2, by omega⟩)) (bD G 2)| ≤ 1
       else (0 ≤ y' ⟨1, by omega⟩ ∧ y' ⟨1, by omega⟩ ≤ 1)) := by
  have hd0 : (bD G 0 : ℚ) = 1 := by simp [bD]
  have hns_pos : ∀ j < k, (0 : ℚ) < gsNorm G j := fun j hj => by
    have h1 : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hpos j hj
    have h2 : (0 : ℚ) < bD G j := by
      cases j with
      | zero => rw [hd0]; norm_num
      | succ m => exact_mod_cast hpos m (by omega)
    exact div_pos h1 h2
  have hmu_bd : ∀ i j : Nat, j < i → i < k → |gsMu G i j| ≤ 1 / 2 := by
    intro i j hji hik
    have hd : (0 : ℚ) < bD G (j + 1) := by exact_mod_cast hpos j (by omega)
    have h := hred i j hji hik
    have hQ : |2 * (bLam G i j : ℚ)| ≤ (bD G (j + 1) : ℚ) := by exact_mod_cast h
    unfold gsMu; rw [abs_div, abs_of_pos hd, div_le_div_iff₀ hd (by norm_num : (0 : ℚ) < 2)]
    have hmul : |2 * (bLam G i j : ℚ)| = 2 * |(bLam G i j : ℚ)| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)]
    linarith [hQ, hmul]
  have hns_step : ∀ s : Nat, 1 ≤ s → s < k → gsNorm G (s - 1) ≤ 2 * gsNorm G s := by
    intro s hs1 hsk
    have hlo := hlov s hs1 hsk
    have hred1 := hmu_bd s (s - 1) (by omega) hsk
    have hd_s : (0 : ℚ) < bD G s := by
      have := hpos (s - 1) (by omega)
      rw [show s - 1 + 1 = s by omega] at this
      exact_mod_cast this
    have hd_sm1 : (0 : ℚ) < bD G (s - 1) := by
      cases h : s - 1 with
      | zero => rw [hd0]; norm_num
      | succ m => exact_mod_cast hpos m (by omega)
    have hloQ : 3 * (bD G s : ℚ) ^ 2 ≤ 4 * ((bD G (s + 1) : ℚ) * bD G (s - 1) + (bLam G s (s - 1) : ℚ) ^ 2) := by
      exact_mod_cast hlo
    have hlam2 : (bLam G s (s - 1) : ℚ) ^ 2 ≤ (bD G s : ℚ) ^ 2 / 4 := by
      have h' := hred s (s - 1) (by omega) hsk
      have hQ : |2 * (bLam G s (s - 1) : ℚ)| ≤ (bD G s : ℚ) := by
        simpa [show s - 1 + 1 = s by omega] using (show |2 * (bLam G s (s - 1) : ℚ)| ≤ (bD G (s - 1 + 1) : ℚ) by exact_mod_cast h')
      have ha := abs_le.mp hQ; nlinarith
    have hkey : (bD G s : ℚ) ^ 2 ≤ 2 * (bD G (s + 1) : ℚ) * (bD G (s - 1) : ℚ) := by linarith
    unfold gsNorm
    rw [show s - 1 + 1 = s by omega]
    rw [div_le_iff₀ hd_sm1]
    calc (bD G s : ℚ) = (bD G s : ℚ) ^ 2 / (bD G s : ℚ) := by field_simp
      _ ≤ 2 * (bD G (s + 1) : ℚ) * (bD G (s - 1) : ℚ) / (bD G s : ℚ) :=
          div_le_div_of_nonneg_right hkey hd_s.le
      _ = 2 * ((bD G (s + 1) : ℚ) / (bD G s : ℚ)) * (bD G (s - 1) : ℚ) := by ring
  -- Flip sign so `y0[k-1] ≥ 0`
  let y0 : Fin k → Int := if 0 ≤ y ⟨k - 1, by omega⟩ then y else -y
  have hy0_top : 0 ≤ y0 ⟨k - 1, by omega⟩ := by
    dsimp [y0]; split_ifs with h
    · exact h
    · simp only [Pi.neg_apply]; omega
  have hy0_ne : y0 ≠ 0 := by dsimp [y0]; split_ifs <;> simp [hy_ne]
  have hy0_q : (∑ i : Fin k, ∑ j : Fin k, y0 i * G i j * y0 j) =
      (∑ i : Fin k, ∑ j : Fin k, y i * G i j * y j) := by
    dsimp [y0]; split_ifs <;> simp
  have hy0_lt : ((∑ i : Fin k, ∑ j : Fin k, y0 i * G i j * y0 j : Int) : ℚ) < gsNorm G 0 := by
    rw [hy0_q]; simp only [gsNorm, hd0, div_one]; exact_mod_cast hy_lt
  have hdec := qform_gs_decomp G hS hpos ⟨by omega, hk.2⟩ y0
  rw [hdec] at hy0_lt
  -- Each term is strictly `< gsNorm G 0`!
  have hterm_lt : ∀ j : Fin k,
      ((y0 j : ℚ) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
        gsMu G t.val j.val * (y0 t : ℚ)) ^ 2 * gsNorm G j.val < gsNorm G 0 := by
    intro j
    have hle := Finset.single_le_sum (f := fun j : Fin k =>
      ((y0 j : ℚ) + ∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
        gsMu G t.val j.val * (y0 t : ℚ)) ^ 2 * gsNorm G j.val)
      (fun a _ => mul_nonneg (sq_nonneg _) (hns_pos a.val a.isLt).le) (Finset.mem_univ j)
    exact lt_of_le_of_lt hle hy0_lt
  -- Helper: show `y0` is not supported solely on index `0`!
  have htail_ne : ∃ j : Fin k, 0 < j.val ∧ y0 j ≠ 0 := by
    by_contra hz; push Not at hz
    have h0_ne : y0 ⟨0, by omega⟩ ≠ 0 := by
      intro h0; apply hy0_ne; funext i
      by_cases hi : i.val = 0
      · have : i = ⟨0, by omega⟩ := Fin.ext hi; rw [this, h0]; rfl
      · exact hz i (by omega)
    have h0term := hterm_lt ⟨0, by omega⟩
    have hsum0 : (∑ t ∈ Finset.univ.filter (fun t : Fin k => (0 : Nat) < t.val),
        gsMu G t.val 0 * (y0 t : ℚ)) = 0 :=
      Finset.sum_eq_zero fun t ht => by simp [hz t (Finset.mem_filter.mp ht).2]
    simp only [hsum0, add_zero] at h0term
    have hsq1 : (1 : ℚ) ≤ (y0 ⟨0, by omega⟩ : ℚ) ^ 2 := by
      have : (1 : Int) ≤ y0 ⟨0, by omega⟩ ^ 2 := by
        have := Int.natAbs_pos.mpr h0_ne
        have : (1 : Int) ≤ |y0 ⟨0, by omega⟩| := by rw [← Int.natCast_natAbs]; exact_mod_cast this
        nlinarith [sq_abs (y0 ⟨0, by omega⟩)]
      exact_mod_cast this
    have hp0 := hns_pos 0 (by omega)
    nlinarith
  -- Construct `y'` by replacing coordinate `0` with `roundSym(-num_0, d[1])`!
  let num0 := ∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * y0 t
  let c0 := roundSym (-num0) (bD G 1)
  let y' : Fin k → Int := fun i => if i.val = 0 then c0 else y0 i
  have hy'_tail : ∀ i : Fin k, 0 < i.val → y' i = y0 i := fun i hi => by simp [y', show i.val ≠ 0 by omega]
  have hy'_ne : y' ≠ 0 := by
    obtain ⟨j, hj, hne⟩ := htail_ne
    intro hz; have := congrFun hz j; rw [hy'_tail j hj] at this; exact hne this
  have hy'_0 : y' ⟨0, by omega⟩ = roundSym (-(∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
      bLam G t.val 0 * y' t)) (bD G 1) := by
    have hsum_eq : (∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val), bLam G t.val 0 * y' t) = num0 :=
      Finset.sum_congr rfl fun t ht => by rw [hy'_tail t (Finset.mem_filter.mp ht).2]
    rw [hsum_eq]; simp [y', c0]
  -- `qform G y' ≤ qform G y0` because replacing coord 0 only shrinks the `j = 0` GS term!
  have hy'_le : (∑ i : Fin k, ∑ j : Fin k, y' i * G i j * y' j) ≤
      (∑ i : Fin k, ∑ j : Fin k, y0 i * G i j * y0 j) := by
    have hQ : ((∑ i : Fin k, ∑ j : Fin k, y' i * G i j * y' j : Int) : ℚ) ≤
        ((∑ i : Fin k, ∑ j : Fin k, y0 i * G i j * y0 j : Int) : ℚ) := by
      rw [qform_gs_decomp G hS hpos ⟨by omega, hk.2⟩ y', qform_gs_decomp G hS hpos ⟨by omega, hk.2⟩ y0]
      apply Finset.sum_le_sum; intro j _
      by_cases hj : j.val = 0
      · have hj0 : j = ⟨0, by omega⟩ := Fin.ext hj
        rw [hj0]
        have hmu_sum : (∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
            gsMu G t.val 0 * (y' t : ℚ)) = ((num0 : ℚ) / (bD G 1 : ℚ)) := by
          dsimp [num0, gsMu]; push_cast
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [hy'_tail t (Finset.mem_filter.mp ht).2]; ring
        have hmu_sum0 : (∑ t ∈ Finset.univ.filter (fun t : Fin k => 0 < t.val),
            gsMu G t.val 0 * (y0 t : ℚ)) = ((num0 : ℚ) / (bD G 1 : ℚ)) := by
          dsimp [num0, gsMu]; push_cast; rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun t _ => by ring
        simp only [hmu_sum, hmu_sum0]
        apply mul_le_mul_of_nonneg_right _ (hns_pos 0 (by omega)).le
        have herr := roundSym_rat_err (-num0) (bD G 1) (hpos 0 (by omega))
        have hc0_abs : |(c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)| ≤ 1 / 2 := by
          have : (c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ) = -((-num0 : ℚ) / (bD G 1 : ℚ) - (c0 : ℚ)) := by
            push_cast; ring
          rw [this, abs_neg]; simpa [c0] using herr
        -- Any integer `m` satisfies `|m + s| ≥ 1/2` if `m ≠ round(-s)`, and here `|c0 + s| ≤ 1/2`!
        have hmin_int : ∀ m : Int, |(c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)| ≤ |(m : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)| := by
          intro m
          by_cases hm : m = c0
          · rw [hm]
          · have h1 : (1 : ℚ) ≤ |(m : ℚ) - (c0 : ℚ)| := by
              have : (1 : Int) ≤ |m - c0| := by
                have hpos' : 0 < (m - c0).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hm)
                rw [Int.abs_eq_natAbs]; exact_mod_cast hpos'
              exact_mod_cast this
            have htri : |(m : ℚ) - (c0 : ℚ)| ≤ |(m : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)| + |(c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)| := by
              have := abs_sub ((m : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)) ((c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ))
              simpa [sub_eq_add_neg, add_assoc] using this
            linarith
        have hle := hmin_int (y0 ⟨0, by omega⟩)
        simp only [y', ite_true]
        have ha := abs_nonneg ((c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ))
        have hb := abs_nonneg ((y0 ⟨0, by omega⟩ : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ))
        nlinarith [sq_abs ((c0 : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ)),
                   sq_abs ((y0 ⟨0, by omega⟩ : ℚ) + (num0 : ℚ) / (bD G 1 : ℚ))]
      · have heq : (y' j : ℚ) = y0 j := by simp [y', hj]
        have hseq : (∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
            gsMu G t.val j.val * (y' t : ℚ)) =
            (∑ t ∈ Finset.univ.filter (fun t : Fin k => j.val < t.val),
            gsMu G t.val j.val * (y0 t : ℚ)) :=
          Finset.sum_congr rfl fun t ht => by
            rw [hy'_tail t (by have := (Finset.mem_filter.mp ht).2; omega)]
        rw [heq, hseq]
    exact_mod_cast hQ
  rw [← hy0_q] at *
  refine ⟨y', hy'_ne, hy'_le, hy'_0, ?_⟩
  -- Now prove the coordinate bounds for `k = 4, 3, 2`!
  have hbound_center : ∀ (idx : Fin k) (num : Int) (R : Int),
      0 < idx.val →
      (∑ t ∈ Finset.univ.filter (fun t : Fin k => idx.val < t.val),
        gsMu G t.val idx.val * (y0 t : ℚ)) = (num : ℚ) / (bD G (idx.val + 1) : ℚ) →
      ((y0 idx : ℚ) + (num : ℚ) / (bD G (idx.val + 1) : ℚ)) ^ 2 < ((R : ℚ) + 1 / 2) ^ 2 →
      0 ≤ R → |y' idx - roundSym (-num) (bD G (idx.val + 1))| ≤ R := by
    intro idx num R hidx hsum hsq hR
    rw [hy'_tail idx hidx]
    have herr := roundSym_rat_err (-num) (bD G (idx.val + 1)) (hpos idx.val idx.isLt)
    have hlt1 : |(y0 idx : ℚ) + (num : ℚ) / (bD G (idx.val + 1) : ℚ)| < (R : ℚ) + 1 / 2 := by
      have hposR : (0 : ℚ) < (R : ℚ) + 1 / 2 := by
        have : (0 : ℚ) ≤ R := by exact_mod_cast hR
        linarith
      nlinarith [sq_abs ((y0 idx : ℚ) + (num : ℚ) / (bD G (idx.val + 1) : ℚ))]
    have hlt2 : |(y0 idx : ℚ) - (roundSym (-num) (bD G (idx.val + 1)) : ℚ)| < (R : ℚ) + 1 := by
      have htri : |(y0 idx : ℚ) - (roundSym (-num) (bD G (idx.val + 1)) : ℚ)| ≤
          |(y0 idx : ℚ) + (num : ℚ) / (bD G (idx.val + 1) : ℚ)| +
          |(-num : ℚ) / (bD G (idx.val + 1) : ℚ) - (roundSym (-num) (bD G (idx.val + 1)) : ℚ)| := by
        have := abs_add_le ((y0 idx : ℚ) + (num : ℚ) / (bD G (idx.val + 1) : ℚ))
          ((-num : ℚ) / (bD G (idx.val + 1) : ℚ) - (roundSym (-num) (bD G (idx.val + 1)) : ℚ))
        have heq_in : ((y0 idx : ℚ) + (num : ℚ) / (bD G (idx.val + 1) : ℚ)) +
            ((-num : ℚ) / (bD G (idx.val + 1) : ℚ) - (roundSym (-num) (bD G (idx.val + 1)) : ℚ)) =
            (y0 idx : ℚ) - (roundSym (-num) (bD G (idx.val + 1)) : ℚ) := by ring
        rwa [heq_in] at this
      push_cast at herr
      linarith
    have hint : |y0 idx - roundSym (-num) (bD G (idx.val + 1))| < R + 1 := by exact_mod_cast hlt2
    omega
  split_ifs with h4 h3
  · subst h4
    have hs1 := hns_step 1 (by omega) (by omega)
    have hs2 := hns_step 2 (by omega) (by omega)
    have hs3 := hns_step 3 (by omega) (by omega)
    have hp3 := hns_pos 3 (by omega)
    have hp2 := hns_pos 2 (by omega)
    have hp1 := hns_pos 1 (by omega)
    have ht3 := hterm_lt 3
    have ht2 := hterm_lt 2
    have ht1 := hterm_lt 1
    have hf3 : Finset.univ.filter (fun t : Fin 4 => (3 : Fin 4).val < t.val) = ∅ := by decide
    have hf2 : Finset.univ.filter (fun t : Fin 4 => (2 : Fin 4).val < t.val) = {3} := by decide
    have hf1 : Finset.univ.filter (fun t : Fin 4 => (1 : Fin 4).val < t.val) = {2, 3} := by decide
    simp only [hf3, Finset.sum_empty, add_zero] at ht3
    simp only [hf2, Finset.sum_singleton] at ht2
    simp only [hf1, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)] at ht1
    change (y0 3 : ℚ) ^ 2 * gsNorm G 3 < gsNorm G 0 at ht3
    change ((y0 2 : ℚ) + gsMu G 3 2 * (y0 3 : ℚ)) ^ 2 * gsNorm G 2 < gsNorm G 0 at ht2
    change ((y0 1 : ℚ) + (gsMu G 2 1 * (y0 2 : ℚ) + gsMu G 3 1 * (y0 3 : ℚ))) ^ 2 * gsNorm G 1 < gsNorm G 0 at ht1
    refine ⟨?_, ?_, ?_⟩
    · have h8 : gsNorm G 0 ≤ 8 * gsNorm G 3 := by linarith only [hs1, hs2, hs3]
      have hsq3 : (y0 3 : ℚ) ^ 2 < 8 := by nlinarith only [ht3, h8, hp3]
      have hlt3 : y0 3 < 3 := by
        by_contra h; push Not at h; have : (3 : ℚ) ≤ y0 3 := by exact_mod_cast h
        nlinarith only [this, hsq3]
      have h3t := hy'_tail ⟨3, by decide⟩ (by decide)
      exact ⟨hy0_top, by rw [h3t]; change y0 3 ≤ 2; omega⟩
    · apply hbound_center 2 (bLam G 3 2 * y0 3) 2 (by decide)
      · rw [hf2, Finset.sum_singleton]; unfold gsMu; rw [Int.cast_mul]
        rw [show ((2 : Fin 4) : Nat) = 2 from rfl, show ((3 : Fin 4) : Nat) = 3 from rfl]; ring
      · have h4g : gsNorm G 0 ≤ 4 * gsNorm G 2 := by linarith only [hs1, hs2]
        have heq_t : ((y0 2 : ℚ) + (bLam G 3 2 * y0 3 : ℤ) / (bD G 3 : ℚ)) = (y0 2 : ℚ) + gsMu G 3 2 * (y0 3 : ℚ) := by
          unfold gsMu; push_cast
          have hd3 : (bD G 3 : ℚ) ≠ 0 := by exact_mod_cast (hpos 2 (by decide)).ne'
          field_simp
        rw [show (2 : Fin 4).val + 1 = 3 from rfl, heq_t]
        nlinarith only [ht2, h4g, hp2]
      · decide
    · apply hbound_center 1 (bLam G 2 1 * y0 2 + bLam G 3 1 * y0 3) 1 (by decide)
      · rw [hf1, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]; unfold gsMu; rw [Int.cast_add, Int.cast_mul, Int.cast_mul, add_div]
        rw [show ((1 : Fin 4) : Nat) = 1 from rfl, show ((2 : Fin 4) : Nat) = 2 from rfl, show ((3 : Fin 4) : Nat) = 3 from rfl]; ring
      · have h2g : gsNorm G 0 ≤ 2 * gsNorm G 1 := by linarith only [hs1]
        have heq_t : ((y0 1 : ℚ) + ((bLam G 2 1 * y0 2 + bLam G 3 1 * y0 3 : ℤ) : ℚ) / (bD G 2 : ℚ)) =
            (y0 1 : ℚ) + (gsMu G 2 1 * (y0 2 : ℚ) + gsMu G 3 1 * (y0 3 : ℚ)) := by
          unfold gsMu; push_cast
          have hd2 : (bD G 2 : ℚ) ≠ 0 := by exact_mod_cast (hpos 1 (by decide)).ne'
          field_simp
        rw [show (1 : Fin 4).val + 1 = 2 from rfl, heq_t]
        nlinarith only [ht1, h2g, hp1]
      · decide
  · subst h3
    have hs1 := hns_step 1 (by omega) (by omega)
    have hs2 := hns_step 2 (by omega) (by omega)
    have hp2 := hns_pos 2 (by omega)
    have hp1 := hns_pos 1 (by omega)
    have ht2 := hterm_lt 2
    have ht1 := hterm_lt 1
    have hf2 : Finset.univ.filter (fun t : Fin 3 => (2 : Fin 3).val < t.val) = ∅ := by decide
    have hf1 : Finset.univ.filter (fun t : Fin 3 => (1 : Fin 3).val < t.val) = {2} := by decide
    simp only [hf2, Finset.sum_empty, add_zero] at ht2
    simp only [hf1, Finset.sum_singleton] at ht1
    change (y0 2 : ℚ) ^ 2 * gsNorm G 2 < gsNorm G 0 at ht2
    change ((y0 1 : ℚ) + gsMu G 2 1 * (y0 2 : ℚ)) ^ 2 * gsNorm G 1 < gsNorm G 0 at ht1
    refine ⟨?_, ?_⟩
    · have h4g : gsNorm G 0 ≤ 4 * gsNorm G 2 := by linarith only [hs1, hs2]
      have hsq2 : (y0 2 : ℚ) ^ 2 < 4 := by nlinarith only [ht2, h4g, hp2]
      have hlt2 : y0 2 < 2 := by
        by_contra h; push Not at h; have : (2 : ℚ) ≤ y0 2 := by exact_mod_cast h
        nlinarith only [this, hsq2]
      have h2t := hy'_tail ⟨2, by decide⟩ (by decide)
      exact ⟨hy0_top, by rw [h2t]; change y0 2 ≤ 2; omega⟩
    · apply hbound_center 1 (bLam G 2 1 * y0 2) 1 (by decide)
      · rw [hf1, Finset.sum_singleton]; unfold gsMu; rw [Int.cast_mul]
        dsimp only [Fin.val_one, Fin.val_two]; ring
      · have h2g : gsNorm G 0 ≤ 2 * gsNorm G 1 := by linarith only [hs1]
        have heq_t : ((y0 1 : ℚ) + (bLam G 2 1 * y0 2 : ℤ) / (bD G 2 : ℚ)) = (y0 1 : ℚ) + gsMu G 2 1 * (y0 2 : ℚ) := by
          unfold gsMu; push_cast; ring
        rw [show (1 : Fin 3).val + 1 = 2 from rfl, heq_t]
        nlinarith only [ht1, h2g, hp1]
      · decide
  · have h2 : k = 2 := by omega
    subst h2
    have hs1 := hns_step 1 (by omega) (by omega)
    have hp1 := hns_pos 1 (by omega)
    have ht1 := hterm_lt 1
    have hf1 : Finset.univ.filter (fun t : Fin 2 => (1 : Fin 2).val < t.val) = ∅ := by decide
    simp only [hf1, Finset.sum_empty, add_zero] at ht1
    change (y0 1 : ℚ) ^ 2 * gsNorm G 1 < gsNorm G 0 at ht1
    have h2g : gsNorm G 0 ≤ 2 * gsNorm G 1 := by linarith only [hs1]
    have hsq1 : (y0 1 : ℚ) ^ 2 < 2 := by nlinarith only [ht1, h2g, hp1]
    have hlt1 : y0 1 < 2 := by
      by_contra h; push Not at h; have : (2 : ℚ) ≤ y0 1 := by exact_mod_cast h
      nlinarith only [this, hsq1]
    rw [show y' ⟨1, by omega⟩ = y0 1 from hy'_tail 1 (by decide)]
    exact ⟨hy0_top, by omega⟩

/-- Swapping rows `s - 1` and `s` when Lovász fails (`4*(d[s+1]*d[s-1] + lam^2) < 3*d[s]^2`)
preserves any uniform upper bound `M` on `gsNorm G j` (`j < k`)! -/
theorem rowSwap_gsNorm_le {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk : 1 ≤ k ∧ k ≤ 4) {s : Nat} (hs1 : 1 ≤ s) (hsk : s < k) {M : ℚ}
    (hM : ∀ j < k, gsNorm (gramMat B) j ≤ M)
    (hfail : 4 * (bD (gramMat B) (s + 1) * bD (gramMat B) (s - 1) + bLam (gramMat B) s (s - 1) ^ 2) <
      3 * bD (gramMat B) s ^ 2) :
    ∀ j < k, gsNorm (gramMat (rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩)) j ≤ M := by
  let G := gramMat B
  let B' := rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩
  let G' := gramMat B'
  have hdet' : (Matrix.of B').det ≠ 0 := by
    have hsq := det_sq_eq_of_sameRowLat hdet (sameRowLat_rowSwap B ⟨s - 1, by omega⟩ ⟨s, hsk⟩)
    intro h0; rw [h0] at hsq; simp at hsq; exact hdet (eq_zero_of_pow_eq_zero hsq.symm)
  have hpos : ∀ m ≤ k, 0 < bD G m := fun _ hm => bD_pos B hdet hk hm
  have hother : ∀ m ≤ k, m ≠ s → bD G' m = bD G m := fun _ hm hn => bareiss_swap_d_other B hs1 hsk hk.2 hm hn
  have hsw : bD G' s * bD G s = bD G (s + 1) * bD G (s - 1) + bLam G s (s - 1) ^ 2 := by
    have h123 : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases h123 with rfl | rfl | rfl
    · exact bareiss_swap_d_1 B hsk
    · exact bareiss_swap_d_2 B hsk
    · exact bareiss_swap_d_3 B hsk
  have hd_s : (0 : ℚ) < bD G s := by exact_mod_cast hpos s (by omega)
  have hd_sm1 : (0 : ℚ) < bD G (s - 1) := by exact_mod_cast hpos (s - 1) (by omega)
  have hd_sp1 : (0 : ℚ) < bD G (s + 1) := by exact_mod_cast hpos (s + 1) (by omega)
  have hd'_s : (0 : ℚ) < bD G' s := by exact_mod_cast bD_pos B' hdet' hk (by omega)
  intro j hj
  by_cases h1 : j = s - 1
  · rw [h1]
    have heq : gsNorm G' (s - 1) = (bD G' s : ℚ) / (bD G (s - 1) : ℚ) := by
      unfold gsNorm; rw [show s - 1 + 1 = s by omega, hother (s - 1) (by omega) (by omega)]
    rw [heq]
    have hfailQ : 4 * (bD G' s : ℚ) * (bD G s : ℚ) < 3 * (bD G s : ℚ) ^ 2 := by
      have : (bD G' s : ℚ) * bD G s = (bD G (s + 1) : ℚ) * bD G (s - 1) + (bLam G s (s - 1) : ℚ) ^ 2 := by
        exact_mod_cast hsw
      have hfQ : 4 * ((bD G (s + 1) : ℚ) * bD G (s - 1) + (bLam G s (s - 1) : ℚ) ^ 2) < 3 * (bD G s : ℚ) ^ 2 := by
        exact_mod_cast hfail
      linarith
    have hlt : (bD G' s : ℚ) < (bD G s : ℚ) := by nlinarith
    have hm := hM (s - 1) (by omega)
    unfold gsNorm at hm; rw [show s - 1 + 1 = s by omega] at hm
    exact (div_le_div_of_nonneg_right hlt.le hd_sm1.le).trans hm
  · by_cases h2 : j = s
    · rw [h2]
      have heq : gsNorm G' s = (bD G (s + 1) : ℚ) / (bD G' s : ℚ) := by
        unfold gsNorm; rw [hother (s + 1) (by omega) (by omega)]
      rw [heq]
      have hge : (bD G (s + 1) : ℚ) * (bD G (s - 1) : ℚ) ≤ (bD G' s : ℚ) * (bD G s : ℚ) := by
        have : (bD G' s : ℚ) * bD G s = (bD G (s + 1) : ℚ) * bD G (s - 1) + (bLam G s (s - 1) : ℚ) ^ 2 := by
          exact_mod_cast hsw
        nlinarith [sq_nonneg (bLam G s (s - 1) : ℚ)]
      have hm := hM (s - 1) (by omega)
      unfold gsNorm at hm; rw [show s - 1 + 1 = s by omega] at hm
      have hle : (bD G (s + 1) : ℚ) / (bD G' s : ℚ) ≤ (bD G s : ℚ) / (bD G (s - 1) : ℚ) := by
        rw [div_le_div_iff₀ hd'_s hd_sm1]; linarith
      exact hle.trans hm
    · unfold gsNorm
      rw [hother (j + 1) (by omega) (by omega), hother j (by omega) h2]
      exact hM j hj

end HermiteSVP.Dim4
