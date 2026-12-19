import Submission.Dim4MulDiv

/-! Memory layout, permissions, disjointness, and logical state views for `dim-4`.

Scratch layout (base `s11 = scratchBase`, `SCRATCH_BYTES = 640`):
- `G[0..15]` at `s11 + 0`   (4×4 × 8 B = 128 B, `i64`)
- `D[0..4]`  at `s11 + 128` (5 × 32 B = 160 B, `i256`)
- `LAM[0..5]` at `s11 + 288` (6 × 32 B = 192 B, `i256`, idx `i*(i-1)/2 + j`)
- `X[0..3]`  at `s11 + 480` (4 × 8 B = 32 B, `i64`)
- `BESTX[0..3]` at `s11 + 512` (4 × 8 B = 32 B, `i64`)
- `T0`       at `s11 + 544` (32 B, `i256`)
- `T1`       at `s11 + 576` (32 B, `i256`)
- `SAVE`     at `s11 + 608` (32 B: `+0=ra`, `+8=s3/x2_hi`, `+16=s4`, `+24=s4_saved`)

Notice we write B in-place inside `input + 8` (`DIMENSION_INPUT_BASE + 8`) — allowed by
`MemoryRegions.permits`? WAIT: check `dimensionRegions` in `theorem/RiscvMachine.lean`!
If `input` is read-only in `dimensionRegions`, we will spot it immediately here!
-/

namespace HermiteSVP.Dim4

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def GAMMA_NUM : Nat := 1189208
def GAMMA_DEN : Nat := 1000000
def SPACE_BITS : Nat := 35840
def SCRATCH_BYTES : Nat := 640

def BBase : Nat := DIMENSION_INPUT_BASE + 8
def bAddr (k i j : Nat) : Nat := BBase + 8 * (k * i + j)
def outBase (p k : Nat) : Nat := riscvDimensionOutputBase p k
def outAddr (p k r : Nat) : Nat := outBase p k + 8 * r
def scratchBase (p k : Nat) : Nat :=
  riscvDimensionOutputBase p k + outputBytes p k GAMMA_NUM GAMMA_DEN
def gAddr (sb i j : Nat) : Nat := sb + 8 * (4 * i + j)
def dAddr (sb m limb : Nat) : Nat := sb + 128 + 32 * m + 8 * limb
def lamIdx (i j : Nat) : Nat := i * (i - 1) / 2 + j
def lamAddr (sb i j limb : Nat) : Nat := sb + 288 + 32 * lamIdx i j + 8 * limb
def xAddr (sb j : Nat) : Nat := sb + 480 + 8 * j
def bestxAddr (sb j : Nat) : Nat := sb + 512 + 8 * j
def t0Addr (sb limb : Nat) : Nat := sb + 544 + 8 * limb
def t1Addr (sb limb : Nat) : Nat := sb + 576 + 8 * limb
def saveAddr (sb slot : Nat) : Nat := sb + 608 + 8 * slot

/-- Memory read/write helpers for `BitVec.ofNat 64`. -/
def rdW (s : State) (addr : Nat) : Limb := s.getMem (BitVec.ofNat 64 addr)

def readI256 (s : State) (base : Nat) : Int :=
  toI256 (rdW s base) (rdW s (base + 8)) (rdW s (base + 16)) (rdW s (base + 24))

def readU256 (s : State) (base : Nat) : Nat :=
  toU256 (rdW s base) (rdW s (base + 8)) (rdW s (base + 16)) (rdW s (base + 24))

theorem rdW_setMem (s : State) (a b : Nat) (v : Limb)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rdW (s.setMem (BitVec.ofNat 64 a) v) b = if b = a then v else rdW s b := by
  simp only [rdW, MachineState.getMem, MachineState.setMem, beq_iff_eq]
  by_cases h : b = a
  · simp [h]
  · have hne : BitVec.ofNat 64 b ≠ BitVec.ofNat 64 a := fun heq => by
      have := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
      exact h this
    simp [h, hne]

theorem rdW_exec_sd (s : State) (rs1 rs2 : Reg) (off : BitVec 12) (a b : Nat)
    (haddr : s.getReg rs1 + signExtend12 off = BitVec.ofNat 64 a)
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    rdW (execInstrBr s (.SD rs1 rs2 off)) b = if b = a then s.getReg rs2 else rdW s b := by
  change rdW (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2) |>.setPC (s.pc + 4)) b = _
  rw [show ∀ (st : State) (p : Word), rdW (st.setPC p) b = rdW st b from fun _ _ => rfl]
  rw [haddr]
  exact rdW_setMem s a b (s.getReg rs2) ha hb

theorem rdW_exec_pure (s : State) (instr : Instr) (b : Nat)
    (hmem : (execInstrBr s instr).mem = s.mem) :
    rdW (execInstrBr s instr) b = rdW s b := by
  simp [rdW, MachineState.getMem, hmem]

/-- Helper for 64-bit address arithmetic when all addresses are `< 2^64`. -/
theorem bv64_add_off (a off : Nat) (h : a + off < 2 ^ 64) (hoff : off < 2048) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (a + off) := by
  have hse : signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    have hmsb : (BitVec.ofNat 12 off).msb = false := by
      rw [BitVec.msb_eq_toNat, BitVec.toNat_ofNat]
      exact decide_eq_false (by omega)
    simp only [signExtend12, BitVec.toNat_signExtend, hmsb, Bool.false_eq_true, ↓reduceIte,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hse, ← BitVec.ofNat_add]

theorem bv64_add_nat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  (BitVec.ofNat_add a b).symm

theorem bv64_sub_nat {a b : Nat} (h : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem bv64_mul_nat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) :=
  (BitVec.ofNat_mul a b).symm

theorem bv64_slli (a n : Nat) (hn : n < 64) :
    BitVec.ofNat 64 a <<< n = BitVec.ofNat 64 (a * 2 ^ n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show (BitVec.twoPow 64 n) = BitVec.ofNat 64 (2 ^ n) by
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hn)]]
  exact (BitVec.ofNat_mul a (2 ^ n)).symm

/-- Address-range permission helper for `dimensionRegions`. -/
structure DimPerms (p k : Nat) (regions : MemoryRegions) : Prop where
  b_r : ∀ i < k, ∀ j < k, regions.permits image (bAddr k i j) 8 false = true
  b_w : ∀ i < k, ∀ j < k, regions.permits image (bAddr k i j) 8 true = true
  out_w : ∀ r < k, regions.permits image (outAddr p k r) 8 true = true
  scr_r : ∀ off, off + 8 ≤ SCRATCH_BYTES → off % 8 = 0 →
    regions.permits image (scratchBase p k + off) 8 false = true
  scr_w : ∀ off, off + 8 ≤ SCRATCH_BYTES → off % 8 = 0 →
    regions.permits image (scratchBase p k + off) 8 true = true

theorem dimPerms_of_layout {p k : Nat} (hk : 0 < k) (hkp : k ≤ p) (hp : p ≤ 4) :
    DimPerms p k (dimensionRegions p k image SPACE_BITS GAMMA_NUM GAMMA_DEN) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := by
    unfold outputLimbs GAMMA_NUM GAMMA_DEN; interval_cases p <;> decide
  have hbyte : image.byteSize = 3408 := by
    rw [Riscv.Image.byteSize, image_code_len]; rfl
  have hk_sq : k * k ≤ 16 := Nat.mul_le_mul (show k ≤ 4 by omega) (show k ≤ 4 by omega)
  have hfix : fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN + 8 * SCRATCH_BYTES ≤ SPACE_BITS := by
    simp [fixedSpaceBits, inputBytes, outputBytes, iw, ow, hbyte, WORD_BITS, SCRATCH_BYTES, SPACE_BITS]
    omega
  constructor
  · intro i hi j hj
    have hrow : k * i + j < k * k := by
      have := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega)
      rw [Nat.mul_succ] at this; omega
    have hok : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (bAddr k i j) 8 = true := by
      simp [regionContains, bAddr, BBase, inputBytes, iw]; omega
    simp [MemoryRegions.permits, dimensionRegions, hok]
  · intro i hi j hj
    have hrow : k * i + j < k * k := by
      have := Nat.mul_le_mul_left k (show i + 1 ≤ k by omega)
      rw [Nat.mul_succ] at this; omega
    have hok : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (bAddr k i j) 8 = true := by
      simp [regionContains, bAddr, BBase, inputBytes, iw]; omega
    simp [MemoryRegions.permits, dimensionRegions, hok]
  · intro r hr
    have hok : regionContains (riscvDimensionOutputBase p k, outputBytes p k GAMMA_NUM GAMMA_DEN)
        (outAddr p k r) 8 = true := by
      simp [regionContains, outAddr, outBase, outputBytes, ow]; omega
    simp [MemoryRegions.permits, dimensionRegions, hok]
  · intro off hoff _
    have hsc : SCRATCH_BYTES ≤ (SPACE_BITS - fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN) / 8 := by omega
    have hok : regionContains (scratchBase p k,
        (SPACE_BITS - fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN) / 8) (scratchBase p k + off) 8 = true := by
      simp [regionContains]; omega
    simp only [MemoryRegions.permits, dimensionRegions, Bool.or_eq_true]
    exact Or.inl (Or.inr (by simpa [scratchBase] using hok))
  · intro off hoff _
    have hsc : SCRATCH_BYTES ≤ (SPACE_BITS - fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN) / 8 := by omega
    have hok : regionContains (scratchBase p k,
        (SPACE_BITS - fixedSpaceBits p k image GAMMA_NUM GAMMA_DEN) / 8) (scratchBase p k + off) 8 = true := by
      simp [regionContains]; omega
    simp only [MemoryRegions.permits, dimensionRegions, Bool.or_eq_true]
    exact Or.inl (Or.inr (by simpa [scratchBase] using hok))

end HermiteSVP.Dim4
