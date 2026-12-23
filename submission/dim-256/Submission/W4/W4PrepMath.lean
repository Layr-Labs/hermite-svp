import Submission.W4.W4ExecutionEscape
import Submission.W4Math.W4CleanD

/-!
# Wave-4 Birthday Prep Execution (`Submission/W4/W4ExecutionPrep.lean`)

Verified RV64IM execution of the complete Wave-4 Prep block (`blkW4_PREP`):
`IDX_W4_PREP → PREP_LOG_LOOP → PREP_ARGMIN_LOOP → (m* < esc.mDetMin → IDX_W4_DONE_EXIT |`
`  PREP_DIFF_LOOP → PREP_GP_* → PREP_GE_* → PREP_HALF_* → PREP_MU_* → IDX_W4_TABLE_FILL)`.

Produces `W4PrepState` containing:
1. Exact prefix dimension `m* ∈ [esc.mDetMin, k]` with `log2_16` argmin prefix slack
   `((r/m*) log D[m*] - log D[r]) ≤ 512 / W4_SCALE` for all `r ≤ m*` AND
   `D[m*]^{1/m*} ≤ 2^{2 / (65536 * m*)} · D[k]^{1/k}`.
2. Greedy water-filled bit budgets `p : Fin m* → Nat` (`∑ p_i = w4.bBits`) and
   `e : Fin m* → Nat` (`∑ e_i = w4.eBits`) with proved water levels `t > 0`, `s > 0`
   satisfying `hpHi`, `hpLo`, `heLo`, `heHi` with `epsNum = 1024` (ready for
   `W4CleanD.checkW4PrefixCert_sound`!).
3. Fixed-point Gram-Schmidt table `w4MuTilde[j * maxDim + i] = ⌊nu[j,i] · 2^{32·wMuDigits} / D[i+1]⌋`
   for all `0 ≤ i < j < m*`, satisfying `|μTilde j i| ≤ 1/2` and `|μ j i - μTilde j i| ≤ 2^{-32·wMuDigits}`,
   plus `w4Work[14] = 1` and `w4Work[15] = 2^{32·wMuDigits - 1}`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionPrep

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory LimbMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout
  HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
  HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3ControlBlocks
  HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.SlideDualBridge
  HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape HermiteSVP.W4.Log2DrawMath
  HermiteSVP.W4.FarkasVerifier HermiteSVP.W4.PolyBridge HermiteSVP.W4.CleanD
  HermiteSVP.W4.StrassenCertCheck

/-! ## Section 1: Prep Parameters, Cycle Cap, & Output State `W4PrepState` -/

/-- Valid Wave-4 Prep configuration bounds. -/
structure W4PrepParams (w4 : W4Config) (esc : W4EscParams) : Prop where
  hmaxDim8    : 8 ≤ w4.bkzCfg.maxDim
  hwMu1       : 1 ≤ w4.wMuDigits
  hwMu_le     : w4.wMuDigits ≤ 64
  hwMu_cap    : w4.wMuDigits + 2 ≤ w4.w4WorkCap
  hbBits_le   : w4.bBits ≤ 320
  heBits_le   : w4.eBits ≤ 384
  hmDetMin_le : esc.mDetMin ≤ 1024

/-- Total cycle cap for `blkW4_prep_at` (`IDX_W4_PREP → IDX_W4_DONE_EXIT ∨ IDX_W4_TABLE_FILL`). -/
def w4PrepCap (w4 : W4Config) (maxDim : Nat) : Nat :=
  maxDim * 700 + (w4.bBits + w4.eBits) * (maxDim * 38 + 70) +
    maxDim * maxDim * (Digit32Floor.budget (35137 + w4.wMuDigits) 35137 + 12 * 35137 + 12 * w4.wMuDigits + 300) +
    2000

/-- Exact postcondition produced by `blkW4_prep_at` upon reaching `IDX_W4_TABLE_FILL`. -/
structure W4PrepState {k : Nat} (w4 : W4Config) (esc : W4EscParams)
    (bMat : Hex.Matrix Int k k) (mStar : Nat) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (w4Live : W4Cell → Prop) (w4Cells : W4Cell → Int) (w4Words : W4Word → Word)
    (pAlloc eAlloc : Fin mStar → Nat) (muInt : Fin mStar → Fin mStar → Int) : Prop where
  hmDet     : esc.mDetMin ≤ mStar
  mPersist  : w4Words ⟨.w4Persist, 5⟩ = BitVec.ofNat 64 mStar
  mZRaw     : w4Words ⟨.w4ZRaw, 7⟩ = BitVec.ofNat 64 mStar
  hsumP     : (∑ i : Fin mStar, pAlloc i) = w4.bBits
  hsumE     : (∑ i : Fin mStar, eAlloc i) = w4.eBits
  w4P_eq    : ∀ i : Fin mStar, w4Words ⟨.w4P, i.val⟩ = BitVec.ofNat 64 (pAlloc i)
  w4E_eq    : ∀ i : Fin mStar, w4Words ⟨.w4E, i.val⟩ = BitVec.ofNat 64 (eAlloc i)
  work14_l  : w4Live ⟨.w4Work, 14⟩
  work14_v  : w4Cells ⟨.w4Work, 14⟩ = 1
  work15_l  : w4Live ⟨.w4Work, 15⟩
  work15_v  : w4Cells ⟨.w4Work, 15⟩ = (2 : Int) ^ (32 * w4.wMuDigits - 1)
  muLive    : ∀ (i j : Fin mStar), i.val < j.val → w4Live ⟨.w4MuTilde, j.val * w4.bkzCfg.maxDim + i.val⟩
  muVal     : ∀ (i j : Fin mStar), i.val < j.val →
    w4Cells ⟨.w4MuTilde, j.val * w4.bkzCfg.maxDim + i.val⟩ = muInt j i
  muAbsLe   : ∀ (i j : Fin mStar), i.val < j.val → |muInt j i| ≤ (2 : Int) ^ (32 * w4.wMuDigits - 1)
  muErr     : ∀ (i j : Fin mStar), i.val < j.val →
    |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ) -
      (muInt j i : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits)| ≤ (1 : ℝ) / (2 : ℝ) ^ (32 * w4.wMuDigits)
  prefSlack : ∀ r : Nat, (hr : r ≤ mStar) →
    ((r : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet bMat r (by omega) : ℝ) ≤ (512 : ℝ) / (W4_SCALE : ℝ)
  detRatio  : (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤
    (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) *
      (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  greedyP   : ∃ t : ℝ, 0 < t ∧
    (∀ i : Fin mStar, dVec bMat mStar hmk i - 2 * (pAlloc i : ℝ) * Real.log 2 ≤ 2 * Real.log t) ∧
    (∀ i : Fin mStar, 0 < pAlloc i →
      2 * Real.log t - 2 * ((1024 : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
        dVec bMat mStar hmk i - 2 * ((pAlloc i : ℝ) - 1) * Real.log 2)
  greedyE   : ∃ s : ℝ, 0 < s ∧
    (∀ i : Fin mStar,
      2 * Real.log s - 2 * ((1024 : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
        dVec bMat mStar hmk i + 2 * ((eAlloc i : ℝ) + 1) * Real.log 2) ∧
    (∀ i : Fin mStar, 0 < eAlloc i →
      dVec bMat mStar hmk i + 2 * (eAlloc i : ℝ) * Real.log 2 ≤ 2 * Real.log s)

/-! ## Section 2: Compact Helper Lemmas & Pure Analytic Bounds -/

theorem bv_add_one {n : Nat} :
    BitVec.ofNat 64 n + signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 (n + 1) := by
  rw [show signExtend12 (1 : BitVec 12) = BitVec.ofNat 64 1 by decide, ← BitVec.ofNat_add]

theorem bv_sub_one {n : Nat} (h1 : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (n - 1) := by
  have hm1 : signExtend12 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm1, ← BitVec.ofNat_add]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; omega

theorem bv_shl17_ofNat {n : Nat} (h : n < 2 ^ 47) :
    BitVec.ofNat 64 n <<< (17#6).toNat = BitVec.ofNat 64 (131072 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 2 ^ (17 % 2 ^ 6) = 131072 by decide]; omega

theorem bv_sub_ofNat {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem ex_load_mem {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd baseReg : Reg) (hrd : rd ≠ .x0) (off : BitVec 12)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.LD rd baseReg off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hvalid : NormalizedQuotientSafety.ReadWrite ext regions (s.getReg baseReg + signExtend12 off)) :
    ∃ t, Cps ext regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = s.getMem (s.getReg baseReg + signExtend12 off) ∧
      (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have hc := load_step_at (whole := ext) (regions := regions) hb rd baseReg off hcode s hpc hvalid
  refine ⟨_, hc, ?_, by simp [execInstrBr], ?_, fun r hne => by
    simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd]

theorem ex_store_mem {ext : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (baseReg rs : Reg) (off : BitVec 12)
    (hcode : (ext.code[idx]?).bind decodeInstruction = some (.base (.SD baseReg rs off)))
    (s : State) (hpc : s.pc = pcAt idx)
    (hvalid : NormalizedQuotientSafety.ReadWrite ext regions (s.getReg baseReg + signExtend12 off)) :
    ∃ t, Cps ext regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧
      t.getMem (s.getReg baseReg + signExtend12 off) = s.getReg rs ∧
      (∀ addr, addr ≠ s.getReg baseReg + signExtend12 off → t.getMem addr = s.getMem addr) ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have hc := store_step_at (whole := ext) (regions := regions) hb baseReg rs off hcode s hpc hvalid
  refine ⟨_, hc, ?_, ?_, ?_, fun _ => by simp [execInstrBr, MachineState.getReg, MachineState.setPC, MachineState.setMem]⟩
  · change s.pc + 4 = pcAt (idx + 1); rw [hpc]; exact pc_add idx 1
  · simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem]
  · intro addr hne
    simp [execInstrBr, MachineState.getMem, MachineState.setPC, MachineState.setMem, hne]

/-- Preserves `W4CoreInv` when updating only `.wide` or `.activeBasis` base scratch cells! -/
theorem W4CoreInv.of_base_scratch_step {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    {basis : Basis k} {bMat : Hex.Matrix Int k k} {s t : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live w4Live' : W4Cell → Prop}
    {cells cells' : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells w4Cells' : W4Cell → Int}
    {words : BkzWord → Word} {w3Words w3Words' : W3Word → Word} {w4Words w4Words' : W4Word → Word}
    (core : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (h29 : t.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b))
    (h30 : t.getReg .x30 = BitVec.ofNat 64 k)
    (hcf : ControlFrame s t (bkzHeap p k a b))
    (hreal : W4Realizes w4 t (bkzHeap p k a b) live w3Live w4Live' cells' w3Cells w4Cells' words w3Words' w4Words')
    (hkeep : ∀ c : Cell, c.kind ≠ .wide → c.kind ≠ .activeBasis → cells' (.base c) = cells (.base c)) :
    W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
      live w3Live w4Live' cells' w3Cells w4Cells' words w3Words' w4Words' := by
  have hconsts : CellLovasz64.Constants (fun c => cells' (.base c)) := by
    unfold CellLovasz64.Constants; dsimp only
    rw [hkeep CellLovasz64.constantThree (by decide) (by decide),
      hkeep CellLovasz64.constantFifty (by decide) (by decide)]
    exact core.w3.consts
  have hconstOne : cells' (.base constantOne) = 1 :=
    (hkeep constantOne (by decide) (by decide)).trans core.w3.constOne
  have hnat : ∃ sState : Hex.Internal.LLLState k k,
      sState.b = bMat ∧ TargetBounds.Boundary sState ∧
      Hex.isLLLReduced bMat (99 / 100) (1 / 2) ∧
      Controller64.NativeView (CellPlan64.project (fun c => cells' (.base c))) sState := by
    obtain ⟨sState, hb, hbd, hlll, hnv⟩ := core.w3.nativeState
    refine ⟨sState, hb, hbd, hlll, ⟨fun i j => ?_, fun i j hji => ?_, fun i => ?_⟩⟩
    · have h1 := hnv.basis i j
      simpa only [CellPlan64.project, Initializer64.Cell.toLayout] using
        (hkeep ⟨.basis, 1024 * i.val + j.val⟩ (fun h => by cases h) (fun h => by cases h)).trans h1
    · have h1 := hnv.coefficient i j hji
      simpa only [CellPlan64.project, Initializer64.Cell.toLayout] using
        (hkeep ⟨.nu, 1024 * i.val + j.val⟩ (fun h => by cases h) (fun h => by cases h)).trans h1
    · have h1 := hnv.determinant i
      simpa only [CellPlan64.project, Initializer64.Cell.toLayout] using
        (hkeep ⟨.determinant, i.val⟩ (fun h => by cases h) (fun h => by cases h)).trans h1
  exact ⟨⟨h29, h30, (hcf 1 (by decide)).trans core.w3.slotDest, (hcf 2 (by decide)).trans core.w3.slotDim,
    hreal.w3, hconsts, hconstOne, hnat, core.w3.memLattice, core.w3.fullDet⟩, hreal⟩

theorem detCell_placed {w4 : W4Config} (r : Nat) (hr : r ≤ 1024) :
    (W4AnyCell.ofBase ⟨.determinant, r⟩).placed w4 := by
  unfold W4AnyCell.ofBase W4AnyCell.placed W3AnyCell.placed AnyCell.placed Cell.placed Kind.count
  dsimp only; omega

theorem detCell_cap_lt (w4 : W4Config) (r : Nat) :
    (W4AnyCell.ofBase ⟨.determinant, r⟩).capacity w4 < 2 ^ 25 := by
  unfold W4AnyCell.ofBase W4AnyCell.capacity W3AnyCell.capacity AnyCell.capacity Kind.capacity
  dsimp only; decide

theorem det_ptr_eq (w4 : W4Config) (heap r : Nat) :
    BitVec.ofNat 64 (heap + (Kind.determinant.base + Kind.determinant.stride * r) + 16) =
      (W4AnyCell.ofBase ⟨.determinant, r⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

theorem nu_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (Kind.nu.base + Kind.nu.stride * idx) + 16) =
      (W4AnyCell.ofBase ⟨.nu, idx⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

theorem wide_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (Kind.wide.base + Kind.wide.stride * idx) + 16) =
      (W4AnyCell.ofBase ⟨.wide, idx⟩).pointer w4 heap := by
  unfold W4AnyCell.ofBase W4AnyCell.pointer W3AnyCell.pointer AnyCell.pointer Cell.pointer Cell.offset
  dsimp only

theorem w4Work_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4Work.base w4 + W4Region.w4Work.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4Work, idx⟩).pointer w4 heap :=
  congrArg (BitVec.ofNat 64) (by
    change heap + (W4Region.w4Work.base w4 + W4Region.w4Work.stride w4 * idx) + 16 =
      heap + (W4Region.w4Work.base w4 + idx * W4Region.w4Work.stride w4) + 16
    rw [Nat.mul_comm])

theorem w4MuTilde_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4MuTilde.base w4 + W4Region.w4MuTilde.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4MuTilde, idx⟩).pointer w4 heap :=
  congrArg (BitVec.ofNat 64) (by
    change heap + (W4Region.w4MuTilde.base w4 + W4Region.w4MuTilde.stride w4 * idx) + 16 =
      heap + (W4Region.w4MuTilde.base w4 + idx * W4Region.w4MuTilde.stride w4) + 16
    rw [Nat.mul_comm])

theorem w4Work_base16_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) :
    W4Region.w4Work.base w4 + 16 < 2 ^ 44 ∧ W4Region.w4Work.stride w4 < 2 ^ 33 := by
  have hlim := hs.region_limit_lt_44 .w4Work (by decide)
  have hst : W4Region.w4Work.stride w4 = 16 + 8 * w4.w4WorkCap := rfl
  have hsz : W4Region.w4Work.size w4 = (16 + 8 * w4.w4WorkCap) * 16 := rfl
  have hcap := hs.w4_workCap_lt
  unfold W4Region.limit at hlim; rw [hsz] at hlim; rw [hst]; omega

theorem w4MuTilde_base16_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (pp : W4PrepParams w4 esc) :
    W4Region.w4MuTilde.base w4 + 16 < 2 ^ 44 ∧ W4Region.w4MuTilde.stride w4 < 2 ^ 33 := by
  have hlim := hs.region_limit_lt_44 .w4MuTilde (by decide)
  have hst : W4Region.w4MuTilde.stride w4 = 16 + 8 * (w4.wMuDigits + 2) := rfl
  have hsz : W4Region.w4MuTilde.size w4 = (16 + 8 * (w4.wMuDigits + 2)) * (w4.bkzCfg.maxDim * w4.bkzCfg.maxDim) := rfl
  have hmd := pp.hmaxDim8
  have hmu := pp.hwMu_le
  have hprod : 1 ≤ w4.bkzCfg.maxDim * w4.bkzCfg.maxDim := Nat.mul_pos (by omega) (by omega)
  have hle : 16 + 8 * (w4.wMuDigits + 2) ≤ (16 + 8 * (w4.wMuDigits + 2)) * (w4.bkzCfg.maxDim * w4.bkzCfg.maxDim) :=
    Nat.le_mul_of_pos_right _ hprod
  unfold W4Region.limit at hlim; rw [hsz] at hlim; rw [hst]; omega

theorem log2SqStep_lt_bound : ∀ (c m f : Nat), log2SqStep c m f < (f + 1) * 2 ^ c
  | 0, _, f => by simp [log2SqStep]
  | j + 1, m, f => by
    unfold log2SqStep; dsimp only
    split_ifs
    · have h1 := log2SqStep_lt_bound j ((m * m) / 2 ^ 31) (2 * f)
      have h2 : (2 * f + 1) * 2 ^ j ≤ (f + 1) * 2 ^ (j + 1) := by
        rw [pow_succ, show (f + 1) * (2 ^ j * 2) = (2 * f + 2) * 2 ^ j by ring]
        exact Nat.mul_le_mul_right _ (by omega)
      omega
    · have h1 := log2SqStep_lt_bound j ((m * m) / 2 ^ 31 / 2) (2 * f + 1)
      have h2 : (2 * f + 1 + 1) * 2 ^ j = (f + 1) * 2 ^ (j + 1) := by rw [pow_succ]; ring
      omega

theorem log2_16_words_lt_bound (ws : List Word) (hlen : ws.length < 2 ^ 25) :
    log2_16_words ws < 2 ^ 46 := by
  unfold log2_16_words; dsimp only
  set sh := (log2NormStep 32 (ws.getD (ws.length - 1) 0).toNat 0).2
  set m := if sh == 0 then (log2NormStep 32 (ws.getD (ws.length - 1) 0).toNat 0).1
           else (log2NormStep 32 (ws.getD (ws.length - 1) 0).toNat 0).1 |||
                ((if ws.length < 2 then 0 else (ws.getD (ws.length - 2) 0).toNat) / 2 ^ (32 - sh))
  have hsq : log2SqStep 16 m 0 < 65536 := by have h := log2SqStep_lt_bound 16 m 0; simpa using h
  have hip : 32 * ws.length - sh - 1 < 2 ^ 30 := by omega
  omega

theorem digit32Cell_pos_value_eq {s : State} {ptr : Word} {cap : Nat} {n : Nat}
    (vc : Digit32Cell.Valid s ptr cap) (hval : Digit32Cell.value s ptr = (n : Int)) (hn : 0 < n) :
    Digit32.value (Digit32Cell.words s ptr) = n := by
  have hpos : 0 < Digit32Cell.value s ptr := by rw [hval]; exact_mod_cast hn
  have hs0 : s.getMem (ptr - 8) = 0 := by
    rcases vc.signBit with h0 | h1
    · exact h0
    · exfalso; unfold Digit32Cell.value Digit32Cell.signedValue at hpos
      have hs1 : Digit32Cell.sign s ptr = true := by unfold Digit32Cell.sign; rw [h1]; decide
      rw [hs1] at hpos; simp only [↓reduceIte] at hpos
      have : (0 : Int) ≤ (Digit32.value (Digit32Cell.words s ptr) : Int) := Int.natCast_nonneg _
      omega
  unfold Digit32Cell.value Digit32Cell.signedValue at hval
  have hs0' : Digit32Cell.sign s ptr = false := by unfold Digit32Cell.sign; rw [hs0]; decide
  rw [hs0'] at hval; simp only [Bool.false_eq_true, ↓reduceIte] at hval
  exact_mod_cast hval

/-- Pure `Digit32` left-shift value lemma: prepending `w` zero limbs multiplies value by `2^{32*w}`! -/
theorem digit32_value_replicate_zero_append (w : Nat) (ws : List Word) :
    Digit32.value (List.replicate w (0#64) ++ ws) = Digit32.value ws * 2 ^ (32 * w) := by
  induction w with
  | zero => simp
  | succ w ih =>
    rw [List.replicate_succ, List.cons_append, Digit32.value, ih]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add, Digit32.base]
    rw [show 32 * (w + 1) = 32 * w + 32 by omega, Nat.pow_add]
    ring

/-- Pure `readWords` characterization when memory matches a function `f : Nat → Word`. -/
theorem readWords_eq_ofFn (s : State) (ptr : Word) (n : Nat) (f : Nat → Word)
    (h : ∀ i < n, s.getMem (atOffset ptr i) = f i) :
    s.readWords ptr n = (List.range n).map f := by
  apply List.ext_getElem
  · rw [LimbMemory.readWords_length, List.length_map, List.length_range]
  · intro i h1 h2
    rw [LimbMemory.readWords_length] at h1
    rw [readWords_getElem_eq s ptr n i h1, h i h1, List.getElem_map, List.getElem_range]

/-- Pure analytic lemma: `log2_16` integer argmin implies BOTH `W4CleanD` prefix slack `≤ 512/W4_SCALE`
AND `D[m*]^{1/m*} ≤ 2^{2/(65536*m*)} * D[k]^{1/k}`! -/
theorem w4_argmin_analytic {k mStar : Nat} {bMat : Hex.Matrix Int k k} (hind : bMat.independent)
    (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (L : Nat → Nat)
    (hLb : ∀ r (hr : r ≤ k),
      (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hr : ℝ) / Real.log 2) - 2 < (L r : ℝ) ∧
      (L r : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hr : ℝ) / Real.log 2))
    (hmin : ∀ r, 1 ≤ r → r ≤ k → L mStar * r ≤ L r * mStar) :
    (∀ r (hr : r ≤ mStar),
      ((r : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet bMat r (by omega) : ℝ) ≤ (512 : ℝ) / (W4_SCALE : ℝ)) ∧
    (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤
      (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) *
        (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by
  have hln2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lt1 : Real.log 2 < 1 := by
    have := two_log_two_bounds.2; norm_num [S_NAT] at this ⊢; linarith
  have hmR : (0 : ℝ) < (mStar : ℝ) := by exact_mod_cast (show 0 < mStar by omega)
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hkey : ∀ r (hr1 : 1 ≤ r) (hrk : r ≤ k),
      ((r : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
        Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) ≤
      ((r : ℝ) / (mStar : ℝ)) * ((2 : ℝ) / 65536) * Real.log 2 := by
    intro r hr1 hrk
    have hL1 := (hLb mStar hmk).1
    have hL2 := (hLb r hrk).2
    have hmr : (L mStar : ℝ) * (r : ℝ) ≤ (L r : ℝ) * (mStar : ℝ) := by exact_mod_cast hmin r hr1 hrk
    have hrR : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have h1 : ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) / Real.log 2) - 2) * (r : ℝ) ≤
        ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) / Real.log 2)) * (mStar : ℝ) := by
      have ha : ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) / Real.log 2) - 2) * (r : ℝ) ≤
          (L mStar : ℝ) * (r : ℝ) := mul_le_mul_of_nonneg_right hL1.le hrR.le
      have hb : (L r : ℝ) * (mStar : ℝ) ≤
          ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) / Real.log 2)) * (mStar : ℝ) :=
        mul_le_mul_of_nonneg_right hL2 hmR.le
      linarith
    have h2 : (65536 : ℝ) * (r : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
        2 * (r : ℝ) * Real.log 2 ≤
        (65536 : ℝ) * (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right h1 hln2_pos.le
      have hrewL : ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) / Real.log 2) - 2) * (r : ℝ) * Real.log 2 =
          (65536 : ℝ) * (r : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) - 2 * (r : ℝ) * Real.log 2 := by
        field_simp [hln2_pos.ne']
      have hrewR : ((65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) / Real.log 2)) * (mStar : ℝ) * Real.log 2 =
          (65536 : ℝ) * (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) := by
        field_simp [hln2_pos.ne']
      linarith
    have hdiv := div_le_div_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 65536 * (mStar : ℝ))
    have hrew1 : ((65536 : ℝ) * (r : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
        2 * (r : ℝ) * Real.log 2) / (65536 * (mStar : ℝ)) =
        ((r : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
        ((r : ℝ) / (mStar : ℝ)) * ((2 : ℝ) / 65536) * Real.log 2 := by field_simp [hmR.ne']
    have hrew2 : ((65536 : ℝ) * (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ)) / (65536 * (mStar : ℝ)) =
        Real.log (Hex.GramSchmidt.Int.gramDet bMat r hrk : ℝ) := by field_simp [hmR.ne']
    rw [hrew1, hrew2] at hdiv; linarith
  constructor
  · intro r hr
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp only [Nat.cast_zero, zero_div, zero_mul, Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one,
        Real.log_one, sub_zero]
      unfold W4_SCALE; norm_num
    · have hk' := hkey r hrpos (by omega)
      have hrm : (r : ℝ) / (mStar : ℝ) ≤ 1 := by
        rw [div_le_one hmR]; exact_mod_cast hr
      have h512 : ((2 : ℝ) / 65536) = (512 : ℝ) / (W4_SCALE : ℝ) := by unfold W4_SCALE; norm_num
      have hprod : ((r : ℝ) / (mStar : ℝ)) * ((2 : ℝ) / 65536) * Real.log 2 ≤ (2 : ℝ) / 65536 := by
        have h1 : ((r : ℝ) / (mStar : ℝ)) * ((2 : ℝ) / 65536) ≤ 1 * ((2 : ℝ) / 65536) :=
          mul_le_mul_of_nonneg_right hrm (by norm_num)
        nlinarith
      linarith
  · have hdm_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) := by
      exact_mod_cast gramDet_pos_all bMat hind mStar hmk
    have hdk_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) := by
      exact_mod_cast gramDet_pos_all bMat hind k le_rfl
    have hk' := hkey k (by omega) le_rfl
    have hlog_le : ((1 : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ≤
        ((2 : ℝ) / (65536 * (mStar : ℝ))) * Real.log 2 +
        ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) := by
      have hdiv := div_le_div_of_nonneg_right hk' hkR.le
      have h1 : (((k : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
          Real.log (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ)) / (k : ℝ) =
          ((1 : ℝ) / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) -
          ((1 : ℝ) / (k : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) := by
        field_simp [hkR.ne', hmR.ne']
      have h2 : (((k : ℝ) / (mStar : ℝ)) * ((2 : ℝ) / 65536) * Real.log 2) / (k : ℝ) =
          ((2 : ℝ) / (65536 * (mStar : ℝ))) * Real.log 2 := by
        field_simp [hkR.ne', hmR.ne']
      rw [h1, h2] at hdiv; linarith
    rw [Real.rpow_def_of_pos hdm_pos, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hdk_pos, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Pure analytic lemma: `W[i] = 2^40 + L[i+1] - L[i]` satisfies exact error bound `< 2` against `65536 * log2(‖b*_i‖²)`. -/
theorem w4_diff_log_bounds {k mStar : Nat} {bMat : Hex.Matrix Int k k} (hind : bMat.independent)
    (hmk : mStar ≤ k) (L W : Nat → Nat)
    (hLb : ∀ r (hr : r ≤ k),
      (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hr : ℝ) / Real.log 2) - 2 < (L r : ℝ) ∧
      (L r : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hr : ℝ) / Real.log 2))
    (hW : ∀ i < mStar, (W i : ℝ) = (2 ^ 40 : ℝ) + (L (i + 1) : ℝ) - (L i : ℝ)) :
    ∀ i : Fin mStar,
      |(((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536)) - Real.log (gsoNormR bMat i.val)| ≤
        2 * Real.log 2 / 65536 := by
  intro i
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hd0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bMat hind i.val (by omega)
  have hd1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bMat hind (i.val + 1) (by omega)
  have hgs_eq : Real.log (gsoNormR bMat i.val) =
      Real.log (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ) := by
    unfold gsoNormR
    simp only [show i.val < k by omega, ↓reduceDIte]
    have hq := gso_normSq_eq_div_gramDet bMat hind ⟨i.val, by omega⟩
    have hR : ((((Hex.GramSchmidt.Int.basis bMat).row ⟨i.val, by omega⟩).normSq : ℚ) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) hq; simpa [Rat.cast_div] using this
    rw [hR, Real.log_div hd1.ne' hd0.ne']
  have h1 := hLb (i.val + 1) (by omega)
  have h0 := hLb i.val (by omega)
  have hWi := hW i.val i.isLt
  have hdiff : ((W i.val : ℝ) - (2 ^ 40 : ℝ)) = (L (i.val + 1) : ℝ) - (L i.val : ℝ) := by linarith
  rw [hdiff, hgs_eq, abs_le]
  have hrew : (Real.log (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ)) =
      (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) / Real.log 2 -
        Real.log (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ) / Real.log 2) * (Real.log 2 / 65536) := by
    field_simp [hln2.ne']
  rw [hrew]
  constructor
  · have hlo : -2 < ((L (i.val + 1) : ℝ) - (L i.val : ℝ)) -
        65536 * (Real.log (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) / Real.log 2 -
          Real.log (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ) / Real.log 2) := by linarith
    have hm := mul_le_mul_of_nonneg_right hlo.le (by positivity : (0 : ℝ) ≤ Real.log 2 / 65536)
    linarith
  · have hhi : ((L (i.val + 1) : ℝ) - (L i.val : ℝ)) -
        65536 * (Real.log (Hex.GramSchmidt.Int.gramDet bMat (i.val + 1) (by omega) : ℝ) / Real.log 2 -
          Real.log (Hex.GramSchmidt.Int.gramDet bMat i.val (by omega) : ℝ) / Real.log 2) < 2 := by linarith
    have hm := mul_le_mul_of_nonneg_right hhi.le (by positivity : (0 : ℝ) ≤ Real.log 2 / 65536)
    linarith

/-- Greedy `p` water-filling → `W4CleanD` `(hpHi, hpLo)` with `epsNum = 1024`. -/
theorem w4_greedyP_water_level {k mStar : Nat} {bMat : Hex.Matrix Int k k}
    (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (W : Nat → Nat) (p : Fin mStar → Nat)
    (hWerr : ∀ i : Fin mStar,
      |(((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536)) - Real.log (gsoNormR bMat i.val)| ≤
        2 * Real.log 2 / 65536)
    (hWge : ∀ i : Fin mStar, 131072 * p i ≤ W i.val)
    (hinv : ∀ i j : Fin mStar, 0 < p i → W j.val - 131072 * p j ≤ W i.val - 131072 * (p i - 1)) :
    ∃ t : ℝ, 0 < t ∧
      (∀ i : Fin mStar, dVec bMat mStar hmk i - 2 * (p i : ℝ) * Real.log 2 ≤ 2 * Real.log t) ∧
      (∀ i : Fin mStar, 0 < p i →
        2 * Real.log t - 2 * ((1024 : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
          dVec bMat mStar hmk i - 2 * ((p i : ℝ) - 1) * Real.log 2) := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hne : (Finset.univ : Finset (Fin mStar)).Nonempty := ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  obtain ⟨jMax, _, hjMax⟩ := Finset.exists_max_image Finset.univ (fun j : Fin mStar => W j.val - 131072 * p j) hne
  set M : Nat := W jMax.val - 131072 * p jMax
  set c0 : ℝ := (1 / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ)
  set log2t : ℝ := ((M : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) - c0 + 2 * Real.log 2 / 65536
  refine ⟨Real.exp (log2t / 2), Real.exp_pos _, ?_, ?_⟩
  · intro i
    rw [Real.log_exp, show 2 * (log2t / 2) = log2t by ring]
    have hM : (W i.val : ℝ) - 131072 * (p i : ℝ) ≤ (M : ℝ) := by
      have hnat : W i.val - 131072 * p i ≤ M := hjMax i (Finset.mem_univ _)
      have hcast : ((W i.val - 131072 * p i : Nat) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub (hWge i), Nat.cast_mul] at hcast; push_cast at hcast; linarith
    have herr := (abs_le.mp (hWerr i)).1
    have hd : dVec bMat mStar hmk i = Real.log (gsoNormR bMat i.val) - c0 := rfl
    rw [hd]
    have hscale : (((W i.val : ℝ) - 131072 * (p i : ℝ)) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) =
        ((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) - 2 * (p i : ℝ) * Real.log 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right (show ((W i.val : ℝ) - 131072 * (p i : ℝ)) - (2 ^ 40 : ℝ) ≤ (M : ℝ) - (2 ^ 40 : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ Real.log 2 / 65536)
    dsimp only [log2t]; linarith
  · intro i hpi
    rw [Real.log_exp, show 2 * (log2t / 2) = log2t by ring]
    have hM : (M : ℝ) ≤ (W i.val : ℝ) - 131072 * ((p i : ℝ) - 1) := by
      have hnat : M ≤ W i.val - 131072 * (p i - 1) := hinv i jMax hpi
      have hle : 131072 * (p i - 1) ≤ W i.val := le_trans (Nat.mul_le_mul_left _ (by omega)) (hWge i)
      have hcast : (M : ℝ) ≤ ((W i.val - 131072 * (p i - 1) : Nat) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hle, Nat.cast_mul, Nat.cast_sub hpi] at hcast; push_cast at hcast; linarith
    have herr := (abs_le.mp (hWerr i)).2
    have hd : dVec bMat mStar hmk i = Real.log (gsoNormR bMat i.val) - c0 := rfl
    rw [hd]
    have hscale : (((W i.val : ℝ) - 131072 * ((p i : ℝ) - 1)) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) =
        ((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) - 2 * ((p i : ℝ) - 1) * Real.log 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right (show (M : ℝ) - (2 ^ 40 : ℝ) ≤ ((W i.val : ℝ) - 131072 * ((p i : ℝ) - 1)) - (2 ^ 40 : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ Real.log 2 / 65536)
    have heps : 4 * Real.log 2 / 65536 ≤ 2 * ((1024 : ℝ) / (S_NAT : ℝ)) * Real.log 2 := by
      unfold S_NAT; nlinarith
    dsimp only [log2t]; linarith

/-- Greedy `e` water-filling → `W4CleanD` `(heLo, heHi)` with `epsNum = 1024`. -/
theorem w4_greedyE_water_level {k mStar : Nat} {bMat : Hex.Matrix Int k k}
    (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    (W : Nat → Nat) (e : Fin mStar → Nat)
    (hWerr : ∀ i : Fin mStar,
      |(((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536)) - Real.log (gsoNormR bMat i.val)| ≤
        2 * Real.log 2 / 65536)
    (hinv : ∀ i j : Fin mStar, 0 < e i → W i.val + 131072 * e i ≤ W j.val + 131072 * (e j + 1)) :
    ∃ s : ℝ, 0 < s ∧
      (∀ i : Fin mStar,
        2 * Real.log s - 2 * ((1024 : ℝ) / (S_NAT : ℝ)) * Real.log 2 ≤
          dVec bMat mStar hmk i + 2 * ((e i : ℝ) + 1) * Real.log 2) ∧
      (∀ i : Fin mStar, 0 < e i →
        dVec bMat mStar hmk i + 2 * (e i : ℝ) * Real.log 2 ≤ 2 * Real.log s) := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hne : (Finset.univ : Finset (Fin mStar)).Nonempty := ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
  obtain ⟨jMin, _, hjMin⟩ := Finset.exists_min_image Finset.univ (fun j : Fin mStar => W j.val + 131072 * (e j + 1)) hne
  set M : Nat := W jMin.val + 131072 * (e jMin + 1)
  set c0 : ℝ := (1 / (mStar : ℝ)) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ)
  set log2s : ℝ := ((M : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) - c0 + 2 * Real.log 2 / 65536
  refine ⟨Real.exp (log2s / 2), Real.exp_pos _, ?_, ?_⟩
  · intro i
    rw [Real.log_exp, show 2 * (log2s / 2) = log2s by ring]
    have hM : (M : ℝ) ≤ (W i.val : ℝ) + 131072 * ((e i : ℝ) + 1) := by
      have hnat : M ≤ W i.val + 131072 * (e i + 1) := hjMin i (Finset.mem_univ _)
      have hcast : (M : ℝ) ≤ ((W i.val + 131072 * (e i + 1) : Nat) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; exact hcast
    have herr := (abs_le.mp (hWerr i)).2
    have hd : dVec bMat mStar hmk i = Real.log (gsoNormR bMat i.val) - c0 := rfl
    rw [hd]
    have hscale : (((W i.val : ℝ) + 131072 * ((e i : ℝ) + 1)) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) =
        ((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) + 2 * ((e i : ℝ) + 1) * Real.log 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right (show (M : ℝ) - (2 ^ 40 : ℝ) ≤ ((W i.val : ℝ) + 131072 * ((e i : ℝ) + 1)) - (2 ^ 40 : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ Real.log 2 / 65536)
    have heps : 4 * Real.log 2 / 65536 ≤ 2 * ((1024 : ℝ) / (S_NAT : ℝ)) * Real.log 2 := by
      unfold S_NAT; nlinarith
    dsimp only [log2s]; linarith
  · intro i hei
    rw [Real.log_exp, show 2 * (log2s / 2) = log2s by ring]
    have hM : (W i.val : ℝ) + 131072 * (e i : ℝ) ≤ (M : ℝ) := by
      have hnat : W i.val + 131072 * e i ≤ M := hinv i jMin hei
      have hcast : ((W i.val + 131072 * e i : Nat) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hnat
      push_cast at hcast; exact hcast
    have herr := (abs_le.mp (hWerr i)).1
    have hd : dVec bMat mStar hmk i = Real.log (gsoNormR bMat i.val) - c0 := rfl
    rw [hd]
    have hscale : (((W i.val : ℝ) + 131072 * (e i : ℝ)) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) =
        ((W i.val : ℝ) - (2 ^ 40 : ℝ)) * (Real.log 2 / 65536) + 2 * (e i : ℝ) * Real.log 2 := by ring
    have hmul := mul_le_mul_of_nonneg_right (show ((W i.val : ℝ) + 131072 * (e i : ℝ)) - (2 ^ 40 : ℝ) ≤ (M : ℝ) - (2 ^ 40 : ℝ) by linarith)
      (by positivity : (0 : ℝ) ≤ Real.log 2 / 65536)
    dsimp only [log2s]; linarith

/-- Fixed-point `μTildeInt = (nu * 2^{32*w}).fdiv D` satisfies `|μTildeInt| ≤ 2^{32*w - 1}`
AND `|μ - μTildeInt / 2^{32*w}| ≤ 1 / 2^{32*w}` for LLL-reduced `bMat`! -/
theorem w4_muTilde_bounds {k : Nat} {bMat : Hex.Matrix Int k k} (hind : bMat.independent)
    (hlll : Hex.isLLLReduced bMat (99 / 100) (1 / 2)) (w : Nat) (hw1 : 1 ≤ w)
    (i j : Nat) (hij : i < j) (hjk : j < k) :
    let nu : Int := Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩
    let D : Nat := Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega)
    let muInt : Int := (nu * (2 : Int) ^ (32 * w)).fdiv (D : Int)
    |muInt| ≤ (2 : Int) ^ (32 * w - 1) ∧
    |((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩ : ℚ) : ℝ) -
      (muInt : ℝ) / (2 : ℝ) ^ (32 * w)| ≤ (1 : ℝ) / (2 : ℝ) ^ (32 * w) := by
  intro nu D muInt
  have hDpos : 0 < D := gramDet_pos_all bMat hind (i + 1) (by omega)
  have hDIpos : (0 : Int) < (D : Int) := by exact_mod_cast hDpos
  have hDRpos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hDpos
  have hDQne : ((D : Nat) : ℚ) ≠ 0 := by exact_mod_cast hDpos.ne'
  have hsc := Hex.GramSchmidt.Int.scaledCoeffs_eq bMat j i hjk (by omega)
  have hmu_eq : ((nu : Int) : ℚ) / (D : ℚ) = Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩ := by
    change ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.scaledCoeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩ : Int) : ℚ) / (D : ℚ) = _
    rw [hsc, mul_div_cancel_left₀ _ hDQne]
  have hsr : |((nu : Int) : ℚ) / (D : ℚ)| ≤ 1 / 2 := by
    rw [hmu_eq]
    have hsq := hlll.1 j i hjk hij
    have hsq' : |Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩| ^ 2 ≤ ((1 : ℚ) / 2) ^ 2 := by
      rw [sq_abs, sq, sq]; exact hsq
    nlinarith [abs_nonneg (Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩)]
  have h2nu : 2 * |nu| ≤ (D : Int) := by
    have hDQpos : (0 : ℚ) < (D : ℚ) := by exact_mod_cast hDpos
    rw [abs_div, abs_of_pos hDQpos, div_le_iff₀ hDQpos] at hsr
    have h2q : (2 : ℚ) * |(nu : ℚ)| ≤ (D : ℚ) := by linarith
    have : ((2 * |nu| : Int) : ℚ) ≤ ((D : Int) : ℚ) := by simpa [Int.cast_abs] using h2q
    exact_mod_cast this
  have hpow_split : (2 : Int) ^ (32 * w) = 2 * (2 : Int) ^ (32 * w - 1) := by
    rw [← pow_succ', show 32 * w - 1 + 1 = 32 * w by omega]
  have hf_le : muInt * (D : Int) ≤ nu * (2 : Int) ^ (32 * w) := by
    have := Int.fdiv_mul_add_fmod (nu * (2 : Int) ^ (32 * w)) (D : Int)
    have hrem := Int.fmod_nonneg_of_pos (nu * (2 : Int) ^ (32 * w)) hDIpos
    nlinarith
  have hf_gt : nu * (2 : Int) ^ (32 * w) < (muInt + 1) * (D : Int) := by
    have := Int.fdiv_mul_add_fmod (nu * (2 : Int) ^ (32 * w)) (D : Int)
    have hrem := Int.fmod_lt_of_pos (nu * (2 : Int) ^ (32 * w)) hDIpos
    nlinarith
  constructor
  · have hpos2 : (0 : Int) ≤ (2 : Int) ^ (32 * w - 1) := by positivity
    rw [abs_le]
    have h2nu_b : -(D : Int) ≤ 2 * nu ∧ 2 * nu ≤ (D : Int) := by
      rcases le_or_gt 0 nu with h | h
      · rw [abs_of_nonneg h] at h2nu; omega
      · rw [abs_of_neg h] at h2nu; omega
    have hub : nu * (2 : Int) ^ (32 * w) ≤ (2 : Int) ^ (32 * w - 1) * (D : Int) := by
      rw [hpow_split]; nlinarith
    have hlb : -((2 : Int) ^ (32 * w - 1) * (D : Int)) ≤ nu * (2 : Int) ^ (32 * w) := by
      rw [hpow_split]; nlinarith
    constructor
    · by_contra hlt; push Not at hlt
      have h1 : muInt + 1 ≤ -(2 : Int) ^ (32 * w - 1) := by omega
      have h2 : (muInt + 1) * (D : Int) ≤ -(2 : Int) ^ (32 * w - 1) * (D : Int) :=
        mul_le_mul_of_nonneg_right h1 hDIpos.le
      linarith
    · by_contra hgt; push Not at hgt
      have h1 : (2 : Int) ^ (32 * w - 1) + 1 ≤ muInt := by omega
      have h2 : ((2 : Int) ^ (32 * w - 1) + 1) * (D : Int) ≤ muInt * (D : Int) :=
        mul_le_mul_of_nonneg_right h1 hDIpos.le
      nlinarith
  · have hmu_R : ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j, hjk⟩ ⟨i, by omega⟩ : ℚ) : ℝ) = (nu : ℝ) / (D : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) hmu_eq.symm; simpa [Rat.cast_div] using this
    rw [hmu_R]
    have hWpos : (0 : ℝ) < (2 : ℝ) ^ (32 * w) := by positivity
    have hf1R : (muInt : ℝ) * (D : ℝ) ≤ (nu : ℝ) * (2 : ℝ) ^ (32 * w) := by exact_mod_cast hf_le
    have hf2R : (nu : ℝ) * (2 : ℝ) ^ (32 * w) < ((muInt : ℝ) + 1) * (D : ℝ) := by exact_mod_cast hf_gt
    have hdiff_eq : (nu : ℝ) / (D : ℝ) - (muInt : ℝ) / (2 : ℝ) ^ (32 * w) =
        ((nu : ℝ) * (2 : ℝ) ^ (32 * w) - (muInt : ℝ) * (D : ℝ)) / ((D : ℝ) * (2 : ℝ) ^ (32 * w)) := by
      field_simp [hDRpos.ne', hWpos.ne']
    rw [hdiff_eq, abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
        div_le_div_iff₀ (by positivity) hWpos]
    nlinarith

/-- Lower bound `2^40 + L[i+1] - L[i] ≥ 2^39` for LLL-reduced `bMat` (`k ≤ 1024`). -/
theorem lll_diff_no_underflow {k : Nat} {bMat : Hex.Matrix Int k k} (hind : bMat.independent)
    (hlll : Hex.isLLLReduced bMat (99 / 100) (1 / 2)) (hk1024 : k ≤ 1024)
    (L : Nat → Nat)
    (hLb : ∀ r (hr : r ≤ k),
      (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hr : ℝ) / Real.log 2) - 2 < (L r : ℝ) ∧
      (L r : ℝ) ≤ (65536 : ℝ) * (Real.log (Hex.GramSchmidt.Int.gramDet bMat r hr : ℝ) / Real.log 2))
    (i : Nat) (hi : i < k) :
    L i < L (i + 1) + 2 ^ 39 := by
  have hln2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- `gsoNormR bMat 0 = ‖b_0‖² ≥ 1` and `gsoNormR (j+1) ≥ (37/50) * gsoNormR j ≥ (1/2) * gsoNormR j`,
  -- so `gsoNormR bMat i ≥ (1/2)^i ≥ 2^{-1024}`!
  have hstep : ∀ j (hj : j + 1 < k), (1 / 2 : ℝ) * gsoNormR bMat j ≤ gsoNormR bMat (j + 1) := by
    intro j hj
    have hlov := hlll.2 j hj
    have hmu := hlll.1 (j + 1) j hj (Nat.lt_succ_self j)
    have hbn_nn : (0 : ℚ) ≤ Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j, by omega⟩ :=
      Hex.Internal.LLLCore.basisNormSq_nonneg _ _
    have hq : ((1 : ℚ) / 2) * Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j, by omega⟩ ≤
        Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j + 1, hj⟩ := by
      have : (99 / 100 - 1 / 4 : ℚ) * Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j, by omega⟩ ≤
          Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j + 1, hj⟩ := by
        nlinarith [mul_le_mul_of_nonneg_right hmu hbn_nn]
      linarith
    have hR : ((1 : ℝ) / 2) * ((Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j, by omega⟩ : ℚ) : ℝ) ≤
        ((Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j + 1, hj⟩ : ℚ) : ℝ) := by
      have hR' : ((((1 : ℚ) / 2) * Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j, by omega⟩ : ℚ) : ℝ) ≤
          ((Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨j + 1, hj⟩ : ℚ) : ℝ) := by
        exact_mod_cast hq
      simpa [Rat.cast_mul, Rat.cast_div] using hR'
    have heq : ∀ u (hu : u < k), gsoNormR bMat u =
        ((Hex.Internal.LLLCore.basisNormSq (Hex.GramSchmidt.Int.basis bMat) ⟨u, hu⟩ : ℚ) : ℝ) := fun u hu => by
      unfold gsoNormR; simp only [hu, ↓reduceDIte]; rfl
    rw [heq j (by omega), heq (j + 1) hj]; exact hR
  have hgs0 : (1 : ℝ) ≤ gsoNormR bMat 0 := by
    have hq := gso_normSq_eq_div_gramDet bMat hind ⟨0, by omega⟩
    have hd1 : 1 ≤ Hex.GramSchmidt.Int.gramDet bMat 1 (by omega) := gramDet_pos_all bMat hind 1 (by omega)
    unfold gsoNormR; simp only [show 0 < k by omega, ↓reduceDIte]
    have hR : ((((Hex.GramSchmidt.Int.basis bMat).row ⟨0, by omega⟩).normSq : ℚ) : ℝ) =
        (Hex.GramSchmidt.Int.gramDet bMat 1 (by omega) : ℝ) /
        (Hex.GramSchmidt.Int.gramDet bMat 0 (by omega) : ℝ) := by
      have := congrArg (Rat.cast (K := ℝ)) hq; simpa [Rat.cast_div] using this
    rw [hR, Hex.GramSchmidt.Int.gramDet_zero]; simp only [Nat.cast_one, div_one]; exact_mod_cast hd1
  have hgs_ge : ∀ u (hu : u < k), (1 / 2 : ℝ) ^ u ≤ gsoNormR bMat u := by
    intro u
    induction u with
    | zero => intro _; simpa using hgs0
    | succ u ih =>
      intro hu
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by norm_num)) (hstep u hu)
  have hgi := hgs_ge i hi
  have hd0 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat i (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bMat hind i (by omega)
  have hd1 : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega) : ℝ) := by
    exact_mod_cast gramDet_pos_all bMat hind (i + 1) (by omega)
  have hq := gso_normSq_eq_div_gramDet bMat hind ⟨i, hi⟩
  have hgs_div : gsoNormR bMat i =
      (Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega) : ℝ) /
      (Hex.GramSchmidt.Int.gramDet bMat i (by omega) : ℝ) := by
    unfold gsoNormR; simp only [hi, ↓reduceDIte]
    have := congrArg (Rat.cast (K := ℝ)) hq; simpa [Rat.cast_div] using this
  have hlog : -(i : ℝ) * Real.log 2 ≤
      Real.log (Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega) : ℝ) -
      Real.log (Hex.GramSchmidt.Int.gramDet bMat i (by omega) : ℝ) := by
    rw [← Real.log_div hd1.ne' hd0.ne', ← hgs_div]
    have h1 := Real.log_le_log (by positivity) hgi
    rw [Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
    linarith
  have h1 := (hLb (i + 1) (by omega)).1
  have h0 := (hLb i (by omega)).2
  have hdiv : -(i : ℝ) ≤
      Real.log (Hex.GramSchmidt.Int.gramDet bMat (i + 1) (by omega) : ℝ) / Real.log 2 -
      Real.log (Hex.GramSchmidt.Int.gramDet bMat i (by omega) : ℝ) / Real.log 2 := by
    rw [← sub_div, le_div_iff₀ hln2]; exact hlog
  have hR : (L i : ℝ) < (L (i + 1) : ℝ) + (2 ^ 39 : ℝ) := by
    have hiR : (i : ℝ) ≤ 1024 := by exact_mod_cast (show i ≤ 1024 by omega)
    linarith
  exact_mod_cast hR

/-! ## Section 3: `PREP_LOG_LOOP` & `PREP_ARGMIN_LOOP` Execution -/

end HermiteSVP.W4.ExecutionPrep
