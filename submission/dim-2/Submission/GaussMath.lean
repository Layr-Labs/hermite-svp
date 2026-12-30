import Challenge
import DeterministicCertificate
import InputLayout
import OutputCapacity

/-!
# Hermite-SVP dim-2 Step 1: validated arithmetic, layout and reduction lemmas

Target claim: `n = 2`, `W ≤ 300` (hard cap `333`), `S = 3520`,
`gamma = 107457 / 100000`.

This module carries the kernel-independent mathematics of the Step-1 submission:
the exact integer certificate for `gamma`, the limb / space arithmetic at
`S = 3520`, the input-entry and memory-region access obligations, and the
Gram / Gauss reduction inequalities. It has no dependency on the concrete
RV64IM image (`programs.json`).
-/

namespace HermiteSVP.Step1

open HermiteSVP Riscv

/-! ## 1. Exact gamma certificate -/

/-- Exact integer certificate: `3 * 107457^4 - 4 * 100000^4 = 101512558726403`. -/
theorem gamma_certificate :
    3 * (107457 : ℕ) ^ 4 = 4 * (100000 : ℕ) ^ 4 + 101512558726403 := by
  norm_num

theorem gamma_certificate_lt :
    4 * (100000 : ℕ) ^ 4 < 3 * (107457 : ℕ) ^ 4 := by
  have h := gamma_certificate
  omega

theorem gamma_ceil : 107457 ⌈/⌉ 100000 = 2 := by decide

theorem gamma_ceil_log2 : (107457 ⌈/⌉ 100000).log2 = 1 := by decide

/-! ## 2. Limb and space arithmetic at `S = 3520` -/

theorem entryBits_one : riscvDimensionEntryBits 1 = 17 := by decide
theorem entryBits_two : riscvDimensionEntryBits 2 = 17 := by decide

theorem inputLimbs_step1 {p : ℕ} (hp0 : 0 < p) (hp : p ≤ 2) : inputLimbs p = 1 := by
  interval_cases p <;> decide

theorem outputLimbs_step1 {p : ℕ} (hp0 : 0 < p) (hp : p ≤ 2) :
    outputLimbs p 107457 100000 = 1 := by
  interval_cases p <;> decide

theorem inputBytes_step1 {p k : ℕ} (hp0 : 0 < p) (hp : p ≤ 2)
    (hk : 0 < k) (hkp : k ≤ p) :
    inputBytes p k = 8 * (1 + k * k) := by
  have hk2 : k ≤ 2 := le_trans hkp hp
  interval_cases p <;> interval_cases k <;> decide

theorem outputBytes_step1 {p k : ℕ} (hp0 : 0 < p) (hp : p ≤ 2)
    (hk : 0 < k) (hkp : k ≤ p) :
    outputBytes p k 107457 100000 = 8 * k := by
  have hk2 : k ≤ 2 := le_trans hkp hp
  interval_cases p <;> interval_cases k <;> decide

/-- At `S = 3520`, any image with at most 120 code+data bytes fits every
covered layout. `image.byteSize = 4 * code.length + data.length`. -/
theorem fixedSpaceBits_step1 (image : Riscv.Image)
    (hbytes : image.byteSize ≤ 120) {p k : ℕ}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2) :
    fixedSpaceBits p k image 107457 100000 ≤ 3520 := by
  have hp0 : 0 < p := by omega
  rw [fixedSpaceBits, inputBytes_step1 hp0 hp hk hkp, outputBytes_step1 hp0 hp hk hkp]
  have hk' : k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl <;>
    simp only [WORD_BITS, mul_one] <;> omega

/-- The full `DimensionLayoutValid` obligation at `S = 3520` for an image with
empty embedded data and at most 120 code+data bytes. -/
theorem layoutValid_step1 (image : Riscv.Image)
    (hdata : image.data = [])
    (hbytes : image.byteSize ≤ 120) {p k : ℕ}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2) :
    DimensionLayoutValid p k image 3520 107457 100000 := by
  have hp0 : 0 < p := by omega
  have hk2 : k ≤ 2 := le_trans hkp hp
  have hbytes' : image.byteSize < Riscv.MAX_PROGRAM_BYTES := by
    unfold Riscv.MAX_PROGRAM_BYTES
    omega
  have hfix := fixedSpaceBits_step1 image hbytes hk hkp hp
  have hdataBase : Riscv.dataBase image = Riscv.MEMORY_BYTES := by
    unfold Riscv.dataBase
    rw [hdata]
    simp only [List.length_nil, Nat.sub_zero]
    unfold Riscv.MEMORY_BYTES
    norm_num
  have hbase : riscvDimensionOutputBase p k ≤ DIMENSION_INPUT_BASE + 40 := by
    unfold riscvDimensionOutputBase
    rw [inputBytes_step1 hp0 hp hk hkp]
    nlinarith
  have hout : outputBytes p k 107457 100000 ≤ 16 := by
    rw [outputBytes_step1 hp0 hp hk hkp]
    omega
  have hfix0 : 33 * 64 ≤ fixedSpaceBits p k image 107457 100000 := by
    unfold fixedSpaceBits
    simp only [WORD_BITS]
    omega
  have hscratch :
      (3520 - fixedSpaceBits p k image 107457 100000) / 8 ≤ 176 := by
    have hdiff : 3520 - fixedSpaceBits p k image 107457 100000 ≤ 3520 - 33 * 64 :=
      Nat.sub_le_sub_left hfix0 3520
    have := Nat.div_le_div_right hdiff (c := 8)
    norm_num at this ⊢
    exact this
  have hscratchEnd :
      riscvDimensionOutputBase p k + outputBytes p k 107457 100000 +
        (3520 - fixedSpaceBits p k image 107457 100000) / 8 ≤ Riscv.dataBase image := by
    have hle : riscvDimensionOutputBase p k + outputBytes p k 107457 100000 +
        (3520 - fixedSpaceBits p k image 107457 100000) / 8 ≤
        DIMENSION_INPUT_BASE + 40 + 16 + 176 := by omega
    have hmem : DIMENSION_INPUT_BASE + 40 + 16 + 176 ≤ Riscv.dataBase image := by
      rw [hdataBase]
      unfold Riscv.MEMORY_BYTES DIMENSION_INPUT_BASE
      norm_num
    exact hle.trans hmem
  unfold DimensionLayoutValid
  refine ⟨hbytes', hfix, ?_⟩
  simpa only [dimensionRegions] using hscratchEnd

/-! ## 3. Two-dimensional Gram / Gauss mathematics -/

/-- Dot product of two integer 2-vectors. -/
def pairDot (u v : Vector 2) : ℤ := u 0 * v 0 + u 1 * v 1

/-- Oriented determinant of two integer 2-vectors. -/
def pairDet (u v : Vector 2) : ℤ := u 0 * v 1 - u 1 * v 0

theorem squaredNorm_two (v : Vector 2) : squaredNorm v = v 0 ^ 2 + v 1 ^ 2 := by
  simp [squaredNorm, Fin.sum_univ_two]

theorem squaredNorm_one (v : Vector 1) : squaredNorm v = v 0 ^ 2 := by
  simp [squaredNorm]

theorem squaredNorm_nonneg_two (v : Vector 2) : 0 ≤ squaredNorm v := by
  rw [squaredNorm_two]
  positivity

theorem coord_sq_le_squaredNorm_two (v : Vector 2) (i : Fin 2) :
    v i ^ 2 ≤ squaredNorm v := by
  rw [squaredNorm_two]
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

/-- Lagrange identity in dimension two:
`||u||^2 ||v||^2 - <u,v>^2 = det(u,v)^2`. -/
theorem gram_det_two (u v : Vector 2) :
    squaredNorm u * squaredNorm v - pairDot u v ^ 2 = pairDet u v ^ 2 := by
  simp [squaredNorm, Fin.sum_univ_two, pairDot, pairDet]
  ring

/-- The Gauss stopping/ordering conditions imply the sharp two-dimensional
Hermite-Lagrange inequality `3 A^2 ≤ 4 det^2`, where `A = ||u||^2`. -/
theorem gauss_hermite_inequality (u v : Vector 2)
    (order : squaredNorm u ≤ squaredNorm v)
    (angle : 0 ≤ 2 * pairDot u v)
    (stopped : 2 * pairDot u v ≤ squaredNorm u) :
    3 * squaredNorm u ^ 2 ≤ 4 * pairDet u v ^ 2 := by
  have hgram := gram_det_two u v
  have hA : 0 ≤ squaredNorm u := squaredNorm_nonneg_two u
  have hprod : squaredNorm u * squaredNorm u ≤ squaredNorm u * squaredNorm v :=
    mul_le_mul_of_nonneg_left order hA
  have hD2 : (2 * pairDot u v) ^ 2 ≤ squaredNorm u ^ 2 :=
    pow_le_pow_left₀ angle stopped 2
  nlinarith

/-- Integer scale step: from `3 A^2 ≤ 4 D^2` and
`4 * 100000^4 < 3 * 107457^4` conclude
`100000^2 * A ≤ 107457^2 * D`. -/
theorem scale_step1_int {A D : ℤ} (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hgram : 3 * A ^ 2 ≤ 4 * D ^ 2) :
    (100000 : ℤ) ^ 2 * A ≤ (107457 : ℤ) ^ 2 * D := by
  rcases eq_or_lt_of_le hD with hDz | hDpos
  · have hD0 : D = 0 := hDz.symm
    subst hD0
    have hA0 : A = 0 := by
      nlinarith [sq_nonneg A]
    subst hA0
    norm_num
  · have hcert : 4 * (100000 : ℤ) ^ 4 < 3 * (107457 : ℤ) ^ 4 := by norm_num
    have hsq : ((100000 : ℤ) ^ 2 * A) ^ 2 < ((107457 : ℤ) ^ 2 * D) ^ 2 := by
      have h1 : (100000 : ℤ) ^ 4 * (3 * A ^ 2) ≤
          (100000 : ℤ) ^ 4 * (4 * D ^ 2) :=
        mul_le_mul_of_nonneg_left hgram (by positivity)
      have h2 : (100000 : ℤ) ^ 4 * (4 * D ^ 2) <
          (107457 : ℤ) ^ 4 * (4 * D ^ 2) := by
        have := mul_lt_mul_of_pos_right hcert (pow_pos hDpos 2)
        nlinarith
      nlinarith
    have h1 : 0 ≤ (100000 : ℤ) ^ 2 * A := by positivity
    have h2 : 0 ≤ (107457 : ℤ) ^ 2 * D := by positivity
    have habs : |(100000 : ℤ) ^ 2 * A| < |(107457 : ℤ) ^ 2 * D| := sq_lt_sq.mp hsq
    rw [abs_of_nonneg h1, abs_of_nonneg h2] at habs
    exact habs.le

/-- Connect the Gauss determinant inequality to the scored
`HermiteLengthBound 107457 100000` at `k = 2`. -/
theorem hermiteLengthBound_step1 (basis : Basis 2) (v : Vector 2)
    (hgram : 3 * squaredNorm v ^ 2 ≤ 4 * (|basis.det|) ^ 2) :
    HermiteLengthBound 107457 100000 basis v := by
  have hA : 0 ≤ squaredNorm v := squaredNorm_nonneg_two v
  have hD : 0 ≤ |basis.det| := abs_nonneg _
  have hDr : (0 : ℝ) ≤ (|basis.det| : ℝ) := by exact_mod_cast hD
  have hscale := scale_step1_int hA hD hgram
  have hscaleR :
      (100000 : ℝ) ^ 2 * (squaredNorm v : ℝ) ≤
        (107457 : ℝ) ^ 2 * (|basis.det| : ℝ) := by
    exact_mod_cast hscale
  unfold HermiteLengthBound
  rw [show ((2 : ℕ) : ℝ)⁻¹ = (1 : ℝ) / 2 by norm_num,
    ← Real.sqrt_eq_rpow]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have hsqr : (((107457 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) *
        Real.sqrt (|basis.det| : ℝ)) ^ 2 =
      (((107457 : ℕ) : ℝ) ^ 2 / ((100000 : ℕ) : ℝ) ^ 2) *
        (|basis.det| : ℝ) := by
    rw [mul_pow, Real.sq_sqrt hDr]
    norm_num
  rw [hsqr]
  nlinarith

/-- Full reduction statement for a Gauss-reduced pair whose determinant is
`± basis.det`. -/
theorem gauss_output_short (basis : Basis 2) (u v : Vector 2)
    (hnonzero : u ≠ 0)
    (hL : InLattice basis u)
    (hdet : |pairDet u v| = |basis.det|)
    (order : squaredNorm u ≤ squaredNorm v)
    (angle : 0 ≤ 2 * pairDot u v)
    (stopped : 2 * pairDot u v ≤ squaredNorm u) :
    HermiteShortVector 107457 100000 basis u := by
  have hgram := gauss_hermite_inequality u v order angle stopped
  have hgram' : 3 * squaredNorm u ^ 2 ≤ 4 * (|basis.det|) ^ 2 := by
    rw [← hdet]
    simpa only [sq_abs] using hgram
  exact ⟨hnonzero, hL, hermiteLengthBound_step1 basis u hgram'⟩

/-! ## 4. Dimension-one branch -/

/-- At `k = 1` the first column itself satisfies the Step-1 bound
`gamma = 107457 / 100000`. -/
theorem firstColumn_short_step1 {p : ℕ} (basis : Basis 1)
    (input : RiscvDimensionInput p basis) :
    HermiteShortVector 107457 100000 basis (fun i => basis i ⟨0, by decide⟩) := by
  let column : Vector 1 := fun i => basis i ⟨0, by decide⟩
  have hdet_ne : basis.det ≠ 0 := input.1
  have hcol_ne : column ≠ 0 := by
    intro hzero
    apply hdet_ne
    have hdet_eq : basis.det = basis 0 0 := by
      simp
    rw [hdet_eq]
    exact congrFun hzero ⟨0, by decide⟩
  refine ⟨hcol_ne, ?_, ?_⟩
  · refine ⟨fun _ => 1, fun i => ?_⟩
    simp
  · have hsq : squaredNorm column = (basis 0 0) ^ 2 := by
      rw [squaredNorm_one]
      rfl
    unfold HermiteLengthBound
    have hdetR : (basis.det : ℝ) = ((basis 0 0 : ℤ) : ℝ) := by
      have hdet_eq : basis.det = basis 0 0 := by
        simp
      rw [hdet_eq]
    rw [hsq, hdetR, show ((1 : ℕ) : ℝ)⁻¹ = (1 : ℝ) by norm_num, Real.rpow_one]
    have hle : Real.sqrt (((basis 0 0 : ℤ) ^ 2 : ℤ) : ℝ) ≤
        |((basis 0 0 : ℤ) : ℝ)| := by
      rw [show (((basis 0 0 : ℤ) ^ 2 : ℤ) : ℝ) =
        (((basis 0 0 : ℤ) : ℝ)) ^ 2 by push_cast; ring]
      exact (Real.sqrt_sq_eq_abs _).le
    refine hle.trans ?_
    have hnonneg : (0 : ℝ) ≤ |((basis 0 0 : ℤ) : ℝ)| := abs_nonneg _
    have hcoef : (1 : ℝ) ≤ ((107457 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ) := by norm_num
    calc |((basis 0 0 : ℤ) : ℝ)|
        = 1 * |((basis 0 0 : ℤ) : ℝ)| := by ring
      _ ≤ (((107457 : ℕ) : ℝ) / ((100000 : ℕ) : ℝ)) *
            |((basis 0 0 : ℤ) : ℝ)| :=
          mul_le_mul_of_nonneg_right hcoef hnonneg

/-! ## 5. Input entry and memory-region access -/

/-- General single-limb input entry: for `p ≤ 2`, the initial memory word at
`DIMENSION_INPUT_BASE + 8 * (1 + k * i + j)` is `basis i j` sign-extended from
one 64-bit limb. -/
theorem initial_entry {p n : Nat} (image : Riscv.Image) (basis : Basis n)
    (hn : 0 < n) (hkn : n ≤ p) (hp : p ≤ 2) (S : Nat) (i j : Fin n) :
    (riscvDimensionInitial p image basis S 107457 100000).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (1 + n * i.val + j.val))) =
        BitVec.ofInt 64 (basis i j) := by
  have hp0 : 0 < p := by omega
  have width : inputLimbs p = 1 := inputLimbs_step1 hp0 hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkn image basis S
    107457 100000 i j 0 (by omega)
  have hidx : (n * i.val + j.val) * inputLimbs p + 0 + 1 =
      1 + n * i.val + j.val := by
    rw [width]
    omega
  rw [← hidx]
  simpa only [signedLimb] using limb

/-- Input word address of entry `(i, j)` when `p ≤ 2` (`inputLimbs p = 1`). -/
def inputAddr (_p k i j : Nat) : Nat :=
  DIMENSION_INPUT_BASE + 8 * (1 + k * i + j)

/-- Output word address of coordinate `i` when `p ≤ 2` (`outputLimbs = 1`). -/
def outputAddr (p k i : Nat) : Nat :=
  riscvDimensionOutputBase p k + 8 * i

/-- Every memory address touched by the Gauss kernel:
`k^2` input entry loads and `k` output coordinate stores. No scratch is used. -/
structure GaussAccess (image : Riscv.Image) (p k : Nat) (regions : Riscv.MemoryRegions) : Prop where
  load : ∀ i < k, ∀ j < k,
    regions.permits image (BitVec.ofNat 64 (inputAddr p k i j)).toNat 8 false = true
  store : ∀ i < k,
    regions.permits image (BitVec.ofNat 64 (outputAddr p k i)).toNat 8 true = true

theorem gaussAccess_step1 (image : Riscv.Image) {p k : Nat}
    (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 2) :
    GaussAccess image p k (dimensionRegions p k image 3520 107457 100000) := by
  have hp0 : 0 < p := by omega
  have hk2 : k ≤ 2 := le_trans hkp hp
  have hkk : k * k ≤ 4 := by nlinarith
  have hib := inputBytes_step1 hp0 hp hk hkp
  constructor
  · intro i hi j hj
    have hrow : k * i + j < k * k := by
      have hip : i + 1 ≤ k := hi
      have h1 : k * (i + 1) ≤ k * k := Nat.mul_le_mul_left k hip
      have h2 : k * (i + 1) = k * i + k := by ring
      omega
    have hbound : inputAddr p k i j + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := by
      unfold inputAddr
      rw [hib]
      omega
    have hlt : inputAddr p k i j < 2 ^ 64 := by
      have : inputAddr p k i j + 8 ≤ DIMENSION_INPUT_BASE + inputBytes p k := hbound
      have hsmall : DIMENSION_INPUT_BASE + inputBytes p k ≤ 2 ^ 64 := by
        rw [hib]
        unfold DIMENSION_INPUT_BASE
        omega
      omega
    have htoNat : (BitVec.ofNat 64 (inputAddr p k i j)).toNat = inputAddr p k i j := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
        (inputAddr p k i j) 8 = true := by
      unfold regionContains
      simp only [decide_eq_true_eq]
      unfold inputAddr
      rw [hib]
      omega
    simp only [htoNat]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    have hbound : outputAddr p k i + 8 ≤ riscvDimensionOutputBase p k + outputBytes p k 107457 100000 := by
      unfold outputAddr
      have hout := outputBytes_step1 hp0 hp hk hkp
      rw [hout]
      omega
    have hlt : outputAddr p k i < 2 ^ 64 := by
      have hsmall : riscvDimensionOutputBase p k + outputBytes p k 107457 100000 ≤ 2 ^ 64 := by
        have hbase : riscvDimensionOutputBase p k ≤ DIMENSION_INPUT_BASE + 40 := by
          unfold riscvDimensionOutputBase
          rw [hib]
          omega
        have hout := outputBytes_step1 hp0 hp hk hkp
        rw [hout]
        have hD : DIMENSION_INPUT_BASE + 40 + 16 ≤ 2 ^ 64 := by
          unfold DIMENSION_INPUT_BASE
          norm_num
        omega
      omega
    have htoNat : (BitVec.ofNat 64 (outputAddr p k i)).toNat = outputAddr p k i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k 107457 100000)
        (outputAddr p k i) 8 = true := by
      unfold regionContains
      simp only [decide_eq_true_eq]
      unfold outputAddr
      have hout := outputBytes_step1 hp0 hp hk hkp
      rw [hout]
      omega
    simp only [htoNat]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-! ## 6. Gauss update algebra and termination arithmetic -/

/-- `v ← v - q u` preserves the determinant with `u`. -/
theorem pairDet_update_v (u v : Vector 2) (q : ℤ) :
    pairDet u (fun i => v i - q * u i) = pairDet u v := by
  simp [pairDet]
  ring

/-- Swapping the two vectors negates the oriented determinant. -/
theorem pairDet_swap (u v : Vector 2) : pairDet v u = - pairDet u v := by
  simp [pairDet]
  ring

/-- Negating the second vector negates the oriented determinant. -/
theorem pairDet_neg_right (u v : Vector 2) :
    pairDet u (fun i => -v i) = - pairDet u v := by
  simp [pairDet]
  ring

/-- Integer Gaussian updates keep vectors in the input column lattice. -/
theorem InLattice.update_v {n : Nat} {basis : Basis n} {u v : Vector n}
    (hu : InLattice basis u) (hv : InLattice basis v) (q : ℤ) :
    InLattice basis (fun i => v i - q * u i) := by
  obtain ⟨cu, hcu⟩ := hu
  obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => cv j - q * cu j, fun i => ?_⟩
  simp only
  rw [hcu i, hcv i, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Negation keeps a vector in the input column lattice. -/
theorem InLattice.neg {n : Nat} {basis : Basis n} {v : Vector n}
    (hv : InLattice basis v) : InLattice basis (fun i => -v i) := by
  obtain ⟨cv, hcv⟩ := hv
  refine ⟨fun j => -cv j, fun i => ?_⟩
  simp only
  rw [hcv i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The columns of a `2 × 2` basis have oriented determinant `basis.det`. -/
theorem pairDet_columns_eq_det (basis : Basis 2) :
    pairDet (fun i => basis i 0) (fun i => basis i 1) = basis.det := by
  simp [pairDet, Matrix.det_fin_two]
  ring

/-- Exact squared-norm update for `v ← v - q u`. -/
theorem squaredNorm_update_v (u v : Vector 2) (q : ℤ) :
    squaredNorm (fun i => v i - q * u i) =
      squaredNorm v - 2 * q * pairDot u v + q ^ 2 * squaredNorm u := by
  simp [squaredNorm, Fin.sum_univ_two, pairDot]
  ring

/-- Exact dot-product update for `v ← v - q u`. -/
theorem pairDot_update_v (u v : Vector 2) (q : ℤ) :
    pairDot u (fun i => v i - q * u i) = pairDot u v - q * squaredNorm u := by
  simp [squaredNorm, Fin.sum_univ_two, pairDot]
  ring

/-- Pell lower-bound sequence used by the sharp 15-round termination proof:
`1, 2, 13, 74, 433, ...`. -/
def pellN : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 13
  | k + 3 => 5 * pellN (k + 2) + 5 * pellN (k + 1) - pellN k

theorem pellN_0 : pellN 0 = 1 := rfl
theorem pellN_1 : pellN 1 = 2 := rfl
theorem pellN_2 : pellN 2 = 13 := rfl
theorem pellN_13 : pellN 13 = 3358915562 := by decide
theorem pellN_14 : pellN 14 = 19577194573 := by decide
theorem pellN_15 : pellN 15 = 114104251874 := by decide

/-- Every eligible 2-D coordinate has magnitude at most `131071 = 2^17 - 1`,
hence every initial squared norm is at most `2 * 131071^2 < 2^35`. -/
theorem initial_squaredNorm_bound : 2 * (131071 : ℤ) ^ 2 < (2 : ℤ) ^ 35 := by
  norm_num

/-- The exact certificate and the entry bound are consistent with
`outputLimbs = 1`: one signed 64-bit limb has range
`[-2^63, 2^63 - 1]`. -/
theorem output_slot_room : 17 + 10 + ((2 : Nat).log2 + 1) + 1 ≤ 64 := by decide

theorem output_slot_bits : 17 + 10 + ((2 : Nat).log2 + 1) + 1 = 30 := by decide

theorem output_word_step1 {p : Nat} (hp0 : 0 < p) (hp : p ≤ 2)
    (state : Riscv.State) (i : Fin 2) :
    riscvDimensionOutput p 2 107457 100000 state i =
      (state.getMem (BitVec.ofNat 64
        (riscvDimensionOutputBase p 2 + 8 * i.val))).toInt := by
  have ow := outputLimbs_step1 hp0 hp
  simp [riscvDimensionOutput, ow, decodeSigned]

/-- A nonzero determinant with full rank rules out a zero output vector. -/
theorem u_ne_zero_of_pairDet_abs_eq {basis : Basis 2} {u v : Vector 2}
    (hdet : |pairDet u v| = |basis.det|) (hb : basis.det ≠ 0) : u ≠ 0 := by
  intro hu
  have h0 : pairDet u v = 0 := by
    simp [pairDet, hu]
  rw [h0] at hdet
  simp only [abs_zero] at hdet
  exact hb (abs_eq_zero.mp hdet.symm)

end HermiteSVP.Step1
