import Challenge
import InputLayout
import Submission.Math3D
import Submission.Program

/-!
# ABI, Memory Confinement, Lattice Membership, and Real Hermite Bound Bridge (`dim-3`)

Connects our pure-integer 3D theorems to `HermiteSVP.Challenge`:
- Exact rational constants `gammaNum = 371285106`, `gammaDen = 330777425`.
- Exact integer-to-`Real` bridge for `k ∈ {1, 2, 3}` (`HermiteLengthBound`).
- Matrix determinant and lattice membership bridges for `k ∈ {1, 2, 3}`.
- Aligned memory access and `MemoryRegions.permits` lemmas for all `1 ≤ k ≤ p ≤ 3`.
-/

namespace HermiteSVP.Dim3

open Riscv RiscvZkvm.Rv64

def gammaNum : Nat := 371285106
def gammaDen : Nat := 330777425
def spaceBoundVal : Nat := 8768
def cycleBoundVal : Nat := 35206

theorem gamma_k1_int : gammaDen ≤ gammaNum := by decide
theorem gamma_k2_int : 4 * (gammaDen : Int) ^ 4 ≤ 3 * (gammaNum : Int) ^ 4 := by decide
theorem gamma_k3_int : 2 * (gammaDen : Int) ^ 6 ≤ (gammaNum : Int) ^ 6 := by decide

theorem entry_bits_le3 {p : Nat} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) :
    riscvDimensionEntryBits p = 17 := by
  interval_cases p <;> rfl

theorem input_limbs_le3 {p : Nat} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) :
    inputLimbs p = 1 := by
  interval_cases p <;> decide

theorem output_limbs_le3 {p : Nat} (hp1 : 1 ≤ p) (hp3 : p ≤ 3) :
    outputLimbs p gammaNum gammaDen = 1 := by
  interval_cases p <;> decide

set_option maxRecDepth 1024 in
theorem image_code_length : image.code.length = 182 := rfl

theorem image_byteSize : image.byteSize = 728 := by
  unfold Riscv.Image.byteSize
  rw [image_code_length]
  rfl

theorem layout_valid_le3 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3) :
    DimensionLayoutValid p k image spaceBoundVal gammaNum gammaDen := by
  have iw := input_limbs_le3 (by omega : 1 ≤ p) hp
  have ow := output_limbs_le3 (by omega : 1 ≤ p) hp
  have hsz := image_byteSize
  have hdb : Riscv.dataBase image = 2 ^ 64 := rfl
  unfold DimensionLayoutValid dimensionRegions fixedSpaceBits riscvDimensionOutputBase
    inputBytes outputBytes Riscv.MAX_PROGRAM_BYTES DIMENSION_INPUT_BASE WORD_BITS spaceBoundVal
  rw [iw, ow, hsz, hdb]
  dsimp only
  interval_cases p <;> interval_cases k <;> omega

/-! ## Real-Valued Hermite Length Bound Bridge (`k ∈ {1, 2, 3}`) -/

theorem hermiteLengthBound_of_int {k : Nat} (hk : 0 < k)
    {basis : Basis k} {v : Vector k}
    (hsq_nonneg : 0 ≤ squaredNorm v)
    (hpow : (squaredNorm v : Int) ^ k * (gammaDen : Int) ^ (2 * k) ≤
      (gammaNum : Int) ^ (2 * k) * basis.det ^ 2) :
    HermiteLengthBound gammaNum gammaDen basis v := by
  unfold HermiteLengthBound
  have hsnR : (0 : ℝ) ≤ (squaredNorm v : ℝ) := by exact_mod_cast hsq_nonneg
  have hdet_nonneg : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
  have hbpos : (0 : ℝ) < (gammaDen : ℝ) := by unfold gammaDen; positivity
  have hapos : (0 : ℝ) ≤ (gammaNum : ℝ) := by unfold gammaNum; positivity
  have hrhs_nonneg : (0 : ℝ) ≤ (gammaNum : ℝ) / (gammaDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) :=
    mul_nonneg (div_nonneg hapos hbpos.le) (Real.rpow_nonneg hdet_nonneg _)
  -- Raise both sides to the `(2 * k)`-th power!
  have hpowR : ((squaredNorm v : ℝ)) ^ k * (gammaDen : ℝ) ^ (2 * k) ≤
      (gammaNum : ℝ) ^ (2 * k) * (|basis.det| : ℝ) ^ 2 := by
    have hdet2 : (|basis.det| : ℝ) ^ 2 = ((basis.det ^ 2 : Int) : ℝ) := by
      have : (|basis.det| : Int) ^ 2 = basis.det ^ 2 := sq_abs basis.det
      exact_mod_cast this
    rw [hdet2]
    exact_mod_cast hpow
  have hlhs_pow : (Real.sqrt (squaredNorm v : ℝ)) ^ (2 * k) = (squaredNorm v : ℝ) ^ k := by
    rw [pow_mul, Real.sq_sqrt hsnR]
  have hdet_rpow : ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (2 * k) = (|basis.det| : ℝ) ^ 2 := by
    rw [mul_comm 2 k, pow_mul, Real.rpow_inv_natCast_pow hdet_nonneg (by omega : k ≠ 0)]
  have hrhs_pow : ((gammaNum : ℝ) / (gammaDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (2 * k) =
      ((gammaNum : ℝ) ^ (2 * k) / (gammaDen : ℝ) ^ (2 * k)) * (|basis.det| : ℝ) ^ 2 := by
    rw [mul_pow, div_pow, hdet_rpow]
  have h2k_le : (Real.sqrt (squaredNorm v : ℝ)) ^ (2 * k) ≤
      ((gammaNum : ℝ) / (gammaDen : ℝ) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ (2 * k) := by
    rw [hlhs_pow, hrhs_pow]
    have hden_pow_pos : (0 : ℝ) < (gammaDen : ℝ) ^ (2 * k) := pow_pos hbpos (2 * k)
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pow_pos]
    exact hpowR
  exact le_of_pow_le_pow_left₀ (by omega : 2 * k ≠ 0) hrhs_nonneg h2k_le

theorem hermiteLengthBound_k1 {basis : Basis 1} {v : Vector 1}
    (hnorm : squaredNorm v ≤ basis.det ^ 2) :
    HermiteLengthBound gammaNum gammaDen basis v := by
  have hsn : 0 ≤ squaredNorm v := by
    unfold squaredNorm; exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  apply hermiteLengthBound_of_int (by decide) hsn
  have hgb : (gammaDen : Int) ^ 2 ≤ (gammaNum : Int) ^ 2 := by decide
  norm_num only [pow_one]
  nlinarith [sq_nonneg basis.det]

theorem hermiteLengthBound_k2 {basis : Basis 2} {v : Vector 2}
    (hnorm : 3 * squaredNorm v ^ 2 ≤ 4 * basis.det ^ 2) :
    HermiteLengthBound gammaNum gammaDen basis v := by
  have hsn : 0 ≤ squaredNorm v := by
    unfold squaredNorm; exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  apply hermiteLengthBound_of_int (by decide) hsn
  have hgb : 4 * (gammaDen : Int) ^ 4 ≤ 3 * (gammaNum : Int) ^ 4 := gamma_k2_int
  have h1 : (3 * squaredNorm v ^ 2) * (gammaDen : Int) ^ 4 ≤ (4 * basis.det ^ 2) * (gammaDen : Int) ^ 4 :=
    mul_le_mul_of_nonneg_right hnorm (by positivity)
  have h2 : (4 * (gammaDen : Int) ^ 4) * basis.det ^ 2 ≤ (3 * (gammaNum : Int) ^ 4) * basis.det ^ 2 :=
    mul_le_mul_of_nonneg_right hgb (sq_nonneg basis.det)
  norm_num only
  linarith

theorem hermiteLengthBound_k3 {basis : Basis 3} {v : Vector 3}
    (hnorm : squaredNorm v ^ 3 ≤ 2 * basis.det ^ 2) :
    HermiteLengthBound gammaNum gammaDen basis v := by
  have hsn : 0 ≤ squaredNorm v := by
    unfold squaredNorm; exact Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  apply hermiteLengthBound_of_int (by decide) hsn
  have hgb : 2 * (gammaDen : Int) ^ 6 ≤ (gammaNum : Int) ^ 6 := gamma_k3_int
  have h1 : squaredNorm v ^ 3 * (gammaDen : Int) ^ 6 ≤ (2 * basis.det ^ 2) * (gammaDen : Int) ^ 6 :=
    mul_le_mul_of_nonneg_right hnorm (by positivity)
  have h2 : (2 * (gammaDen : Int) ^ 6) * basis.det ^ 2 ≤ (gammaNum : Int) ^ 6 * basis.det ^ 2 :=
    mul_le_mul_of_nonneg_right hgb (sq_nonneg basis.det)
  norm_num only
  linarith

/-! ## Matrix Determinant & Vector Bridges (`k = 1, 2, 3`) -/

def col1 (B : Basis 1) : Int := B 0 0

def col2 (B : Basis 2) (j : Fin 2) : Vec3 := (B 0 j, B 1 j, 0)

def col3 (B : Basis 3) (j : Fin 3) : Vec3 := (B 0 j, B 1 j, B 2 j)

theorem det_fin1 (B : Basis 1) : B.det = B 0 0 := by simp

theorem det_fin2 (B : Basis 2) : B.det = B 0 0 * B 1 1 - B 0 1 * B 1 0 := by
  simp [Matrix.det_fin_two]

theorem det_fin3_eq_det3 (B : Basis 3) : B.det = det3 (col3 B 0) (col3 B 1) (col3 B 2) := by
  simp [Matrix.det_fin_three, det3, col3]; ring

theorem gram2_eq_det2_sq (B : Basis 2) :
    norm3 (col2 B 0) * norm3 (col2 B 1) - dot3 (col2 B 0) (col2 B 1) ^ 2 = B.det ^ 2 := by
  rw [det_fin2]; simp [col2, norm3, dot3]; ring

/-- Helper: `InLattice` in dimension 2 from `Vec3` integer combination with `z = 0`. -/
def vec2OfVec3 (v : Vec3) : Vector 2
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1

/-- Helper: `InLattice` in dimension 3 from `Vec3`. -/
def vec3OfVec3 (v : Vec3) : Vector 3
  | ⟨0, _⟩ => v.1
  | ⟨1, _⟩ => v.2.1
  | ⟨2, _⟩ => v.2.2

theorem squaredNorm_vec2OfVec3 {v : Vec3} (hz : v.2.2 = 0) :
    squaredNorm (vec2OfVec3 v) = norm3 v := by
  simp only [squaredNorm, Fin.sum_univ_two, vec2OfVec3, norm3, dot3, hz]; ring

theorem squaredNorm_vec3OfVec3 (v : Vec3) :
    squaredNorm (vec3OfVec3 v) = norm3 v := by
  simp only [squaredNorm, Fin.sum_univ_three, vec3OfVec3, norm3, dot3]; ring

theorem vec2_ne_zero_of_norm3_pos {v : Vec3} (hz : v.2.2 = 0) (h : 0 < norm3 v) :
    vec2OfVec3 v ≠ 0 := by
  intro h0
  have hsn : squaredNorm (vec2OfVec3 v) = 0 := by simp [squaredNorm, h0]
  rw [squaredNorm_vec2OfVec3 hz] at hsn
  omega

theorem vec3_ne_zero_of_norm3_pos {v : Vec3} (h : 0 < norm3 v) :
    vec3OfVec3 v ≠ 0 := by
  intro h0
  have hsn : squaredNorm (vec3OfVec3 v) = 0 := by simp [squaredNorm, h0]
  rw [squaredNorm_vec3OfVec3] at hsn
  omega

/-- Lattice membership predicate on `Vec3` relative to a 2D basis (with `z = 0`). -/
def InLat2 (B : Basis 2) (v : Vec3) : Prop :=
  v.2.2 = 0 ∧ ∃ c0 c1 : Int,
    v.1 = B 0 0 * c0 + B 0 1 * c1 ∧ v.2.1 = B 1 0 * c0 + B 1 1 * c1

theorem inLat2_col0 (B : Basis 2) : InLat2 B (col2 B 0) :=
  ⟨rfl, 1, 0, by simp [col2], by simp [col2]⟩

theorem inLat2_col1 (B : Basis 2) : InLat2 B (col2 B 1) :=
  ⟨rfl, 0, 1, by simp [col2], by simp [col2]⟩

theorem inLat2_subMul3 {B : Basis 2} {u v : Vec3} (q : Int)
    (hu : InLat2 B u) (hv : InLat2 B v) : InLat2 B (subMul3 u q v) := by
  rcases hu with ⟨huz, a0, a1, ha0, ha1⟩
  rcases hv with ⟨hvz, b0, b1, hb0, hb1⟩
  refine ⟨by simp [subMul3, huz, hvz], a0 - q * b0, a1 - q * b1, ?_, ?_⟩ <;>
    simp only [subMul3, ha0, ha1, hb0, hb1] <;> ring

theorem inLattice2_of_inLat2 {B : Basis 2} {v : Vec3} (h : InLat2 B v) :
    InLattice B (vec2OfVec3 v) := by
  rcases h with ⟨_, c0, c1, h0, h1⟩
  refine ⟨fun | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1, fun i => ?_⟩
  fin_cases i
  · simpa [Fin.sum_univ_two, vec2OfVec3] using h0
  · simpa [Fin.sum_univ_two, vec2OfVec3] using h1

/-- Lattice membership predicate on `Vec3` relative to a 3D basis. -/
def InLat3 (B : Basis 3) (v : Vec3) : Prop :=
  ∃ c0 c1 c2 : Int,
    v.1 = B 0 0 * c0 + B 0 1 * c1 + B 0 2 * c2 ∧
    v.2.1 = B 1 0 * c0 + B 1 1 * c1 + B 1 2 * c2 ∧
    v.2.2 = B 2 0 * c0 + B 2 1 * c1 + B 2 2 * c2

theorem inLat3_col0 (B : Basis 3) : InLat3 B (col3 B 0) :=
  ⟨1, 0, 0, by simp [col3], by simp [col3], by simp [col3]⟩

theorem inLat3_col1 (B : Basis 3) : InLat3 B (col3 B 1) :=
  ⟨0, 1, 0, by simp [col3], by simp [col3], by simp [col3]⟩

theorem inLat3_col2 (B : Basis 3) : InLat3 B (col3 B 2) :=
  ⟨0, 0, 1, by simp [col3], by simp [col3], by simp [col3]⟩

theorem inLat3_subMul3 {B : Basis 3} {u v : Vec3} (q : Int)
    (hu : InLat3 B u) (hv : InLat3 B v) : InLat3 B (subMul3 u q v) := by
  rcases hu with ⟨a0, a1, a2, ha0, ha1, ha2⟩
  rcases hv with ⟨b0, b1, b2, hb0, hb1, hb2⟩
  refine ⟨a0 - q * b0, a1 - q * b1, a2 - q * b2, ?_, ?_, ?_⟩ <;>
    simp only [subMul3, ha0, ha1, ha2, hb0, hb1, hb2] <;> ring

theorem inLat3_add_comb {B : Basis 3} {v3 v1 v2 : Vec3} (c1 c2 : Int)
    (h3 : InLat3 B v3) (h1 : InLat3 B v1) (h2 : InLat3 B v2) :
    InLat3 B (vadd v3 (vadd (vsmul c1 v1) (vsmul c2 v2))) := by
  rcases h3 with ⟨a0, a1, a2, ha0, ha1, ha2⟩
  rcases h1 with ⟨b0, b1, b2, hb0, hb1, hb2⟩
  rcases h2 with ⟨d0, d1, d2, hd0, hd1, hd2⟩
  refine ⟨a0 + c1 * b0 + c2 * d0, a1 + c1 * b1 + c2 * d1, a2 + c1 * b2 + c2 * d2, ?_, ?_, ?_⟩ <;>
    simp only [vadd, vsmul, ha0, ha1, ha2, hb0, hb1, hb2, hd0, hd1, hd2] <;> ring

theorem inLattice3_of_inLat3 {B : Basis 3} {v : Vec3} (h : InLat3 B v) :
    InLattice B (vec3OfVec3 v) := by
  rcases h with ⟨c0, c1, c2, h0, h1, h2⟩
  refine ⟨fun | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2, fun i => ?_⟩
  fin_cases i
  · simpa [Fin.sum_univ_three, vec3OfVec3] using h0
  · simpa [Fin.sum_univ_three, vec3OfVec3] using h1
  · simpa [Fin.sum_univ_three, vec3OfVec3] using h2

/-! ## Initial Basis Entry & Norm Bounds for `p ≤ 3` -/

theorem entry_abs_le_131071 {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    {B : Basis k} (hB : RiscvDimensionInput p B) (i j : Fin k) :
    |B i j| ≤ 131071 := by
  have hbits := entry_bits_le3 (by omega : 1 ≤ p) hp
  have hfit := hB.2 i j
  rw [hbits] at hfit
  have : (B i j).natAbs ≤ 131071 := by omega
  rw [← Int.natCast_natAbs]
  exact_mod_cast this

theorem norm3_col2_le_M0 {p : Nat} (hp2 : 2 ≤ p) (hp3 : p ≤ 3)
    {B : Basis 2} (hB : RiscvDimensionInput p B) (j : Fin 2) :
    norm3 (col2 B j) ≤ M0_max := by
  have h0 := abs_le.mp (entry_abs_le_131071 (by decide) hp2 hp3 hB 0 j)
  have h1 := abs_le.mp (entry_abs_le_131071 (by decide) hp2 hp3 hB 1 j)
  simp only [norm3, dot3, col2, M0_max]; nlinarith

theorem norm3_col3_le_M0 {p : Nat} (hp3 : p = 3)
    {B : Basis 3} (hB : RiscvDimensionInput p B) (j : Fin 3) :
    norm3 (col3 B j) ≤ M0_max := by
  subst hp3
  have h0 := abs_le.mp (entry_abs_le_131071 (by decide) le_rfl le_rfl hB 0 j)
  have h1 := abs_le.mp (entry_abs_le_131071 (by decide) le_rfl le_rfl hB 1 j)
  have h2 := abs_le.mp (entry_abs_le_131071 (by decide) le_rfl le_rfl hB 2 j)
  simp only [norm3, dot3, col3, M0_max]; nlinarith

/-! ## Memory Region Permits & Aligned Word Access (`k ∈ {1, 2, 3}`, `p ≤ 3`) -/

theorem initial_entry_mem {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (B : Basis k) (i j : Fin k) :
    (riscvDimensionInitial p image B spaceBoundVal gammaNum gammaDen).getMem
      (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (k * i.val + j.val + 1))) =
      BitVec.ofInt 64 (B i j) := by
  have iw := input_limbs_le3 (by omega : 1 ≤ p) hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkp image B
    spaceBoundVal gammaNum gammaDen i j 0 (by omega)
  simpa only [iw, Nat.mul_one, Nat.add_zero, signedLimb] using limb

theorem input_load_ok {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (off : Nat) (hoff : off < k * k) :
    let addr := BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (off + 1))
    (dimensionRegions p k image spaceBoundVal gammaNum gammaDen).permits image addr.toNat 8 false = true ∧
    accessValid addr 8 = true := by
  have iw := input_limbs_le3 (by omega : 1 ≤ p) hp
  have haddr_lt : DIMENSION_INPUT_BASE + 8 * (off + 1) < 2 ^ 64 := by
    unfold DIMENSION_INPUT_BASE; have : k * k ≤ 9 := by nlinarith
    omega
  have htoNat : (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 * (off + 1))).toNat =
      DIMENSION_INPUT_BASE + 8 * (off + 1) :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr_lt)
  constructor
  · rw [htoNat]
    have hcont : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
        (DIMENSION_INPUT_BASE + 8 * (off + 1)) 8 = true := by
      simp only [regionContains, inputBytes, iw, Nat.mul_one, decide_eq_true_eq]
      omega
    simp [MemoryRegions.permits, dimensionRegions, hcont]
  · simp only [accessValid, rangeValid, htoNat, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq]
    unfold DIMENSION_INPUT_BASE at haddr_lt ⊢
    omega

theorem output_store_ok {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 3)
    (idx : Nat) (hidx : idx < k) :
    let base := riscvDimensionOutputBase p k
    let addr := BitVec.ofNat 64 (base + 8 * idx)
    (dimensionRegions p k image spaceBoundVal gammaNum gammaDen).permits image addr.toNat 8 true = true ∧
    accessValid addr 8 = true := by
  have iw := input_limbs_le3 (by omega : 1 ≤ p) hp
  have ow := output_limbs_le3 (by omega : 1 ≤ p) hp
  have hbase_le : riscvDimensionOutputBase p k ≤ DIMENSION_INPUT_BASE + 8 * 10 := by
    unfold riscvDimensionOutputBase inputBytes
    rw [iw]; have : k * k ≤ 9 := by nlinarith
    omega
  have haddr_lt : riscvDimensionOutputBase p k + 8 * idx < 2 ^ 64 := by
    unfold DIMENSION_INPUT_BASE at hbase_le; omega
  have htoNat : (BitVec.ofNat 64 (riscvDimensionOutputBase p k + 8 * idx)).toNat =
      riscvDimensionOutputBase p k + 8 * idx :=
    (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt haddr_lt)
  have halign : (riscvDimensionOutputBase p k + 8 * idx) % 8 = 0 := by
    unfold riscvDimensionOutputBase inputBytes DIMENSION_INPUT_BASE; omega
  constructor
  · rw [htoNat]
    have hcont : regionContains (riscvDimensionOutputBase p k, outputBytes p k gammaNum gammaDen)
        (riscvDimensionOutputBase p k + 8 * idx) 8 = true := by
      simp only [regionContains, outputBytes, ow, Nat.mul_one, decide_eq_true_eq]
      omega
    simp [MemoryRegions.permits, dimensionRegions, hcont]
  · simp only [accessValid, rangeValid, htoNat, MEMORY_BYTES, Bool.and_eq_true, decide_eq_true_eq]
    unfold DIMENSION_INPUT_BASE at hbase_le
    exact ⟨by omega, halign⟩

end HermiteSVP.Dim3
