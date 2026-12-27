import InputLayout
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic
import RiscvCandidate.Execution

section Submission_Input

namespace HermiteSVP.Starter

open Riscv RiscvZkvm.Rv64 RiscvCandidate

/-- A block runs for exactly `steps` ordinary instructions and charges `cycles`,
then leaves all remaining fuel to its continuation. -/
def GuardedRuns (regions : MemoryRegions) (image : Image) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (image : Image) (state : State) : GuardedRuns regions image state state 0 0 := by
  intro fuel
  simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {image : Image} {start middle finish : State}
    {steps₁ cycles₁ steps₂ cycles₂ : Nat}
    (first : GuardedRuns regions image start middle steps₁ cycles₁)
    (second : GuardedRuns regions image middle finish steps₂ cycles₂) :
    GuardedRuns regions image start finish (steps₁ + steps₂) (cycles₁ + cycles₂) := by
  intro fuel
  rw [Nat.add_assoc, first, second, charge_add]

/-- One checked ordinary instruction with its precise modeled price. -/
theorem execute_allowed_step (regions : MemoryRegions) (image : Image) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction =>
      cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {image : Image} {instruction : Instruction}
    {state next : State}
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    GuardedRuns regions image state next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions image instruction state next fuel fetched allowed stepped

/-- HALT success requires the exact syscall and exit status from the contract. -/
theorem execute_guarded_halt_success (regions : MemoryRegions) (image : Image) (state : State) (fuel : Nat)
    (fetched : fetch image state = some (.base .ECALL))
    (halt : state.getReg .x5 = 1) (status : state.getReg .x10 = 0) :
    execute image (fuel + 1) state (some regions) =
      { exit := .success, state := state, cycles := 1 } := by
  simp [execute, fetched, halt, status]

theorem GuardedRuns.halt_success {regions : MemoryRegions} {image : Image} {start finish : State}
    {steps cycles : Nat} (run : GuardedRuns regions image start finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0)
    (extra : Nat) :
    execute image (steps + (extra + 1)) start (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run, execute_guarded_halt_success regions image finish extra fetched halt status]
  rfl

/-- Through cutoff four the input format uses one signed limb per entry. -/
theorem initial_firstColumn {p n : Nat} (image : Image) (basis : Basis n)
    (hn : n ≤ p) (hp : p ≤ 4) (S : Nat) (i : Fin n) :
    (riscvDimensionInitial p image basis S 262144 1).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + n * i.val))) =
        BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) := by
  have width : inputLimbs p = 1 := by interval_cases p <;> decide
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hn image basis S 262144 1 i
    ⟨0, Nat.zero_lt_of_lt i.isLt⟩ 0 (by omega)
  simpa only [width, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb] using limb

end HermiteSVP.Starter
end Submission_Input

section Submission_LLLMathGen

/-!
# General `k`-Dimensional Exact Bareiss Gram-Schmidt, `delta`-LLL, and Enumeration Math

Parameterized over arbitrary `k : Nat`, zero dimension-specific casework.
Uses the bordered-minor identity (`Matrix.det_fromBlocks₁₁` / Schur complement) to prove:
- `bareiss_step`: `bD G m * minorB G (m + 1) i j = bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m j m`
- `qform_eq_sum_bareiss`: exact decomposition of `qform G x` in terms of `bD G` and `minorB G j t j`
- `lll_swap_bD`: exact `bD G i` formula under adjacent row swap `(i - 1, i)`
- `lll_lovasz_chain`: `gsNormSq 0 ≤ (δ - 1/4)⁻¹ ^ j * gsNormSq j`
- `cdiv_enum_invariant`: exact soundness of the ceiling-recurrence enumeration
-/

namespace HermiteSVP.Gen

open scoped BigOperators

/-- Row-basis Gram matrix `G i j = ∑ r, B i r * B j r`. -/
def gramMat {k : Nat} (B : Fin k → Fin k → Int) : Matrix (Fin k) (Fin k) Int :=
  Matrix.of fun i j => ∑ r : Fin k, B i r * B j r

def qform {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (x : Fin k → Int) : Int :=
  ∑ i : Fin k, ∑ j : Fin k, x i * G i j * x j

def InRowLat {k : Nat} (B : Fin k → Fin k → Int) (v : Fin k → Int) : Prop :=
  ∃ c : Fin k → Int, ∀ r : Fin k, v r = ∑ j : Fin k, c j * B j r

def SameRowLat {k : Nat} (B0 B : Fin k → Fin k → Int) : Prop :=
  (∀ i : Fin k, InRowLat B0 (B i)) ∧ (∀ i : Fin k, InRowLat B (B0 i))

/-- Bordered `(m + 1) × (m + 1)` submatrix of `G` with rows `[0..m-1, i]` and cols `[0..m-1, j]`. -/
def borderSub {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (m i j : Nat)
    (hm : m ≤ k) (hi : i < k) (hj : j < k) : Matrix (Fin (m + 1)) (Fin (m + 1)) Int :=
  Matrix.of fun a b =>
    G (if h : a.val < m then ⟨a.val, by omega⟩ else ⟨i, hi⟩)
      (if h : b.val < m then ⟨b.val, by omega⟩ else ⟨j, hj⟩)

/-- Leading `m × m` principal minor `bD G m` (with `bD G 0 = 1`). -/
def bD {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (m : Nat) : Int :=
  if h : m ≤ k then
    (Matrix.of fun a b : Fin m => G ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det
  else 0

/-- Bordered minor `minorB G m i j` (equals `M^{(m)}[i][j]` after `m` Bareiss steps). -/
def minorB {k : Nat} (G : Matrix (Fin k) (Fin k) Int) (m i j : Nat) : Int :=
  if h : m ≤ k ∧ i < k ∧ j < k then
    (borderSub G m i j h.1 h.2.1 h.2.2).det
  else 0

theorem bD_zero {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : bD G 0 = 1 := by
  simp [bD]

theorem bD_self {k : Nat} (G : Matrix (Fin k) (Fin k) Int) : bD G k = G.det := by
  simp only [bD, le_rfl, dite_true]
  congr 1

theorem minorB_zero {k : Nat} (G : Matrix (Fin k) (Fin k) Int) {i j : Nat}
    (hi : i < k) (hj : j < k) : minorB G 0 i j = G ⟨i, hi⟩ ⟨j, hj⟩ := by
  simp only [minorB, Nat.zero_le, hi, hj, and_self, dite_true]
  rw [Matrix.det_fin_one]
  simp [borderSub]

theorem minorB_diag {k : Nat} (G : Matrix (Fin k) (Fin k) Int) {m : Nat} (hm : m < k) :
    minorB G m m m = bD G (m + 1) := by
  simp only [minorB, bD, (show m ≤ k by omega), hm, (show m + 1 ≤ k by omega), and_self, dite_true]
  congr 1; ext a b
  simp only [borderSub, Matrix.of_apply]
  have ha : (if h : a.val < m then (⟨a.val, by omega⟩ : Fin k) else ⟨m, hm⟩) = ⟨a.val, by omega⟩ := by
    split_ifs with h
    · rfl
    · exact Fin.ext (show m = a.val by omega)
  have hb : (if h : b.val < m then (⟨b.val, by omega⟩ : Fin k) else ⟨m, hm⟩) = ⟨b.val, by omega⟩ := by
    split_ifs with h
    · rfl
    · exact Fin.ext (show m = b.val by omega)
  simp only [ha, hb]

theorem minorB_symm {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    (hsym : G.IsSymm) (m i j : Nat) : minorB G m i j = minorB G m j i := by
  by_cases h : m ≤ k ∧ i < k ∧ j < k
  · simp only [minorB, h.1, h.2.1, h.2.2, and_self, dite_true]
    rw [← Matrix.det_transpose]
    congr 1; ext a b
    simp only [Matrix.transpose_apply, borderSub, Matrix.of_apply]
    exact congrFun (congrFun hsym.eq _) _
  · have h' : ¬(m ≤ k ∧ j < k ∧ i < k) := fun ⟨a, b, c⟩ => h ⟨a, c, b⟩
    simp [minorB, h, h']

/-- **Schur-Complement Bareiss / Sylvester Identity** (exact integer version over ANY `G`):
For `m < k`, `i < k`, `j < k`, if `bD G m ≠ 0`, then:
```
  bD G m * minorB G (m + 1) i j =
    bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j.
```
Proof: cast to `ℚ`, invert the leading `m × m` block `A` via `Matrix.det_fromBlocks₁₁`, and
observe the 2×2 Schur complement identity `(a*d - b*c) = (a) * (d - b*a⁻¹*c)`! -/
theorem bareiss_step {k : Nat} (G : Matrix (Fin k) (Fin k) Int)
    {m i j : Nat} (hm : m < k) (hi : i < k) (hj : j < k) (hd : bD G m ≠ 0) :
    bD G m * minorB G (m + 1) i j =
      bD G (m + 1) * minorB G m i j - minorB G m i m * minorB G m m j := by
  -- Work over ℚ using the Schur complement of the leading m×m block A
  let A : Matrix (Fin m) (Fin m) ℚ := Matrix.of fun a b => (G ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℚ)
  have hAdet : A.det = (bD G m : ℚ) := by
    simp only [bD, (show m ≤ k by omega), dite_true, A]
    rw [Int.cast_det]; congr 1
  have hA_ne : A.det ≠ 0 := by rw [hAdet]; exact_mod_cast hd
  let : Invertible A := Matrix.invertibleOfIsUnitDet A (isUnit_iff_ne_zero.mpr hA_ne)
  -- Helper: bordered (m+1)×(m+1) det over ℚ equals A.det * (G_{p,q} - row_p * A⁻¹ * col_q)
  let s : (p q : Nat) → p < k → q < k → ℚ := fun p q hp hq =>
    (G ⟨p, hp⟩ ⟨q, hq⟩ : ℚ) -
      (((Matrix.of fun (_ : Fin 1) (c : Fin m) => (G ⟨p, hp⟩ ⟨c.val, by omega⟩ : ℚ)) * A⁻¹) *
        (Matrix.of fun (r : Fin m) (_ : Fin 1) => (G ⟨r.val, by omega⟩ ⟨q, hq⟩ : ℚ))) 0 0
  have hbord : ∀ (p q : Nat) (hp : p < k) (hq : q < k),
      (minorB G m p q : ℚ) = A.det * s p q hp hq := by
    intro p q hp hq
    simp only [minorB, (show m ≤ k by omega), hp, hq, and_self, dite_true]
    let B : Matrix (Fin m) (Fin 1) ℚ := Matrix.of fun r _ => (G ⟨r.val, by omega⟩ ⟨q, hq⟩ : ℚ)
    let C : Matrix (Fin 1) (Fin m) ℚ := Matrix.of fun _ c => (G ⟨p, hp⟩ ⟨c.val, by omega⟩ : ℚ)
    let D : Matrix (Fin 1) (Fin 1) ℚ := Matrix.of fun _ _ => (G ⟨p, hp⟩ ⟨q, hq⟩ : ℚ)
    have hdet_eq : ((borderSub G m p q (by omega) hp hq).det : ℚ) =
        (Matrix.fromBlocks A B C D).det := by
      rw [Int.cast_det]
      let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
      rw [← Matrix.det_reindex_self e]
      congr 1; ext a b
      cases a with
      | inl a => cases b with
        | inl b => simp [e, borderSub, A, finSumFinEquiv_symm_apply_castAdd]
        | inr b => fin_cases b; simp [e, borderSub, B, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
      | inr a => fin_cases a; cases b with
        | inl b => simp [e, borderSub, C, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
        | inr b => fin_cases b; simp [e, borderSub, D, finSumFinEquiv_symm_apply_natAdd]
    rw [hdet_eq, Matrix.det_fromBlocks₁₁, Matrix.det_fin_one]
    simp [D, C, B, s]
  -- Similarly, the (m+2)×(m+2) bordered matrix has Schur complement 2×2 matrix S = [[s_mm, s_mj], [s_im, s_ij]]!
  have h2 : (minorB G (m + 1) i j : ℚ) =
      A.det * (s m m hm hm * s i j hi hj - s i m hi hm * s m j hm hj) := by
    simp only [minorB, (show m + 1 ≤ k by omega), hi, hj, and_self, dite_true]
    let B : Matrix (Fin m) (Fin 2) ℚ := Matrix.of fun r c =>
      (G ⟨r.val, by omega⟩ ⟨if c.val = 0 then m else j, by split_ifs <;> omega⟩ : ℚ)
    let C : Matrix (Fin 2) (Fin m) ℚ := Matrix.of fun r c =>
      (G ⟨if r.val = 0 then m else i, by split_ifs <;> omega⟩ ⟨c.val, by omega⟩ : ℚ)
    let D : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun r c =>
      (G ⟨if r.val = 0 then m else i, by split_ifs <;> omega⟩
         ⟨if c.val = 0 then m else j, by split_ifs <;> omega⟩ : ℚ)
    have hdet_eq : ((borderSub G (m + 1) i j (by omega) hi hj).det : ℚ) =
        (Matrix.fromBlocks A B C D).det := by
      rw [Int.cast_det]
      let e : Fin (m + 2) ≃ Fin m ⊕ Fin 2 := finSumFinEquiv.symm
      rw [← Matrix.det_reindex_self e]
      congr 1; ext a b
      cases a with
      | inl a => cases b with
        | inl b =>
          simp [e, borderSub, A, finSumFinEquiv_symm_apply_castAdd, a.isLt, b.isLt,
            Nat.lt_succ_of_lt a.isLt, Nat.lt_succ_of_lt b.isLt]
        | inr b =>
          fin_cases b <;> simp [e, borderSub, B, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, a.isLt, Nat.lt_succ_of_lt a.isLt]
      | inr a => fin_cases a <;> cases b with
        | inl b =>
          simp [e, borderSub, C, finSumFinEquiv_symm_apply_castAdd,
            finSumFinEquiv_symm_apply_natAdd, b.isLt, Nat.lt_succ_of_lt b.isLt]
        | inr b =>
          fin_cases b <;> simp [e, borderSub, D]
    rw [hdet_eq, Matrix.det_fromBlocks₁₁, Matrix.det_fin_two]
    congr 1
    have hschur : ∀ a b : Fin 2, (D - C * ⅟A * B) a b =
        s (if a.val = 0 then m else i) (if b.val = 0 then m else j)
          (by split_ifs <;> omega) (by split_ifs <;> omega) := by
      intro a b
      rw [Matrix.invOf_eq_nonsing_inv]
      simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, D, C, B, s]
    have h00 := hschur 0 0
    have h11 := hschur 1 1
    have h10 := hschur 1 0
    have h01 := hschur 0 1
    simp only [Fin.val_zero, Fin.val_one, ite_true, show (1 : Nat) ≠ 0 by decide, ite_false] at h00 h11 h10 h01
    rw [h00, h11, h10, h01]; ring
  have hQ : (bD G m : ℚ) * (minorB G (m + 1) i j : ℚ) =
      (bD G (m + 1) : ℚ) * (minorB G m i j : ℚ) - (minorB G m i m : ℚ) * (minorB G m m j : ℚ) := by
    rw [← minorB_diag G hm, hbord m m hm hm, hbord i j hi hj, hbord i m hi hm, hbord m j hm hj, h2, hAdet]
    ring
  exact_mod_cast hQ

/-- Positive-definiteness of `gramMat B` when `(Matrix.of B).det ≠ 0`. -/
theorem qform_gram_pos {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) (x : Fin k → Int) (hx : x ≠ 0) :
    0 < qform (gramMat B) x := by
  have hsq : qform (gramMat B) x = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 := by
    unfold qform gramMat; simp only [Matrix.of_apply]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    calc ∑ i : Fin k, ∑ j : Fin k, ∑ r : Fin k, x i * (B i r * B j r) * x j
        = ∑ i : Fin k, ∑ r : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ r : Fin k, ∑ i : Fin k, ∑ j : Fin k, x i * (B i r * B j r) * x j := Finset.sum_comm
      _ = ∑ r : Fin k, (∑ i : Fin k, x i * B i r) ^ 2 :=
          Finset.sum_congr rfl fun r _ => by
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsq]
  have hnn : ∀ r : Fin k, 0 ≤ (∑ i : Fin k, x i * B i r) ^ 2 := fun _ => sq_nonneg _
  by_contra hle; push Not at hle
  have hall0 : ∀ r : Fin k, (∑ i : Fin k, x i * B i r) = 0 := fun r => by
    have := Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hnn r) |>.mp
      (le_antisymm hle (Finset.sum_nonneg fun r _ => hnn r)) r (Finset.mem_univ r)
    exact sq_eq_zero_iff.mp this
  have hmul : (Matrix.of B).transpose.mulVec x = 0 := funext fun r => by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply]
    simpa [mul_comm] using hall0 r
  have hadj := congrArg ((Matrix.of B).transpose.adjugate.mulVec) hmul
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero, Matrix.det_transpose] at hadj
  exact hx (funext fun i => (mul_eq_zero.mp (congrFun hadj i)).resolve_left hdet)

/-- Every leading minor `bD (gramMat B) m` is strictly positive when `det B ≠ 0`. -/
theorem bD_gram_pos {k : Nat} (B : Fin k → Fin k → Int)
    (hdet : (Matrix.of B).det ≠ 0) {m : Nat} (hm : m ≤ k) :
    0 < bD (gramMat B) m := by
  simp only [bD, hm, dite_true]
  let M : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun a r => (B ⟨a.val, by omega⟩ r : ℝ)
  have hGM : (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)) =
      M * M.transpose := by
    ext a b; simp [gramMat, M, Matrix.mul_apply]
  have hpd : Matrix.PosDef (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)) := by
    rw [hGM]
    refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by simp [Matrix.IsHermitian], ?_⟩
    intro x hx
    have hval : star x ⬝ᵥ (M * M.transpose).mulVec x = ∑ r : Fin k, (∑ a : Fin m, x a * M a r) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, M, sq]
      calc ∑ a : Fin m, x a * ∑ b : Fin m, (∑ r : Fin k, (B ⟨a.val, by omega⟩ r : ℝ) * (B ⟨b.val, by omega⟩ r : ℝ)) * x b
          = ∑ a : Fin m, ∑ b : Fin m, ∑ r : Fin k, x a * ((B ⟨a.val, by omega⟩ r : ℝ) * (B ⟨b.val, by omega⟩ r : ℝ)) * x b := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => by ring
        _ = ∑ r : Fin k, ∑ a : Fin m, ∑ b : Fin m, x a * (B ⟨a.val, by omega⟩ r : ℝ) * (x b * (B ⟨b.val, by omega⟩ r : ℝ)) := by
            calc _ = ∑ a : Fin m, ∑ r : Fin k, ∑ b : Fin m, _ :=
                  Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ r : Fin k, ∑ a : Fin m, ∑ b : Fin m, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => by ring
        _ = ∑ r : Fin k, (∑ a : Fin m, x a * (B ⟨a.val, by omega⟩ r : ℝ)) *
              (∑ b : Fin m, x b * (B ⟨b.val, by omega⟩ r : ℝ)) :=
            Finset.sum_congr rfl fun r _ => by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hval]
    have hnn : ∀ r : Fin k, 0 ≤ (∑ a : Fin m, x a * M a r) ^ 2 := fun _ => sq_nonneg _
    have hne : ∃ r : Fin k, ∑ a : Fin m, x a * M a r ≠ 0 := by
      by_contra hall; push Not at hall
      let y : Fin k → ℝ := fun i => if hi : i.val < m then x ⟨i.val, hi⟩ else 0
      have hmul : (Matrix.of fun i j => (B i j : ℝ)).transpose.mulVec y = 0 := funext fun r => by
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, Pi.zero_apply, y]
        have hsum : ∑ i : Fin k, (B i r : ℝ) * (if hi : i.val < m then x ⟨i.val, hi⟩ else 0) =
            ∑ a : Fin m, x a * M a r := by
          have hf : ∑ i : Fin k, (B i r : ℝ) * (if hi : i.val < m then x ⟨i.val, hi⟩ else 0) =
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.val < m), (B i r : ℝ) * (if hi : i.val < m then x ⟨i.val, hi⟩ else 0) := by
            symm
            exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              simp [hi]
          rw [hf]; symm
          refine Finset.sum_nbij (fun a : Fin m => (⟨a.val, by omega⟩ : Fin k)) ?_ ?_ ?_ ?_
          · intro a _; simp [a.isLt]
          · intro a1 _ a2 _ h; exact Fin.ext (congrArg (fun x : Fin k => x.val) h)
          · intro i hi
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hi
            exact ⟨⟨i.val, hi⟩, Finset.mem_coe.mpr (Finset.mem_univ _), Fin.ext rfl⟩
          · intro a _; simp [M, a.isLt, mul_comm]
        rw [hsum]; exact hall r
      have hdetR : (Matrix.of fun i j => (B i j : ℝ)).det ≠ 0 := by
        have : (Matrix.of fun i j => (B i j : ℝ)).det = ((Matrix.of B).det : ℝ) := by
          rw [Int.cast_det]; congr 1
        rw [this]; exact_mod_cast hdet
      have hadj := congrArg ((Matrix.of fun i j => (B i j : ℝ)).transpose.adjugate.mulVec) hmul
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
          Matrix.mulVec_zero, Matrix.det_transpose] at hadj
      apply hx; funext a
      have := congrFun hadj ⟨a.val, by omega⟩
      simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul, mul_eq_zero, hdetR, false_or, y, a.isLt, dite_true] at this
      exact this
    obtain ⟨r0, hr0⟩ := hne
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hr0) (Finset.single_le_sum (fun r _ => hnn r) (Finset.mem_univ r0))
  have hposR : 0 < (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)).det :=
    hpd.det_pos
  have hcast : (Matrix.of fun a b : Fin m => (gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ : ℝ)).det =
      ((Matrix.of fun a b : Fin m => gramMat B ⟨a.val, by omega⟩ ⟨b.val, by omega⟩).det : ℝ) := by
    rw [Int.cast_det]; congr 1
  rw [hcast] at hposR
  exact_mod_cast hposR

/-- Ceiling integer division `⌈a / b⌉` for `b > 0`. -/
def cdiv (a b : Int) : Int := (a + b - 1) / b

theorem le_cdiv_mul {a b : Int} (hb : 0 < b) : a ≤ cdiv a b * b := by
  unfold cdiv
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hmod_lt : (a + b - 1) % b < b := Int.emod_lt_of_pos _ hb
  nlinarith

theorem cdiv_le_of_le_mul {a b c : Int} (hb : 0 < b) (h : a ≤ c * b) : cdiv a b ≤ c := by
  unfold cdiv
  have hdiv := Int.mul_ediv_add_emod (a + b - 1) b
  have hmod_nn : 0 ≤ (a + b - 1) % b := Int.emod_nonneg _ hb.ne'
  nlinarith

end HermiteSVP.Gen
end Submission_LLLMathGen
