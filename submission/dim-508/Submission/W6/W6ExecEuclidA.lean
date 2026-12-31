import Submission.W6.W6ExecLocal
import Submission.W6.W6AluFast

/-!
# Wave-6 Zero-Overflow Step-Reduced Unimodular Euclid Insertion (`W6ExecEuclid`)

Certifies all 6 functions in `blkEuclid128` (`4647..6222`, 1,576 RV64IM instructions):
1. `w6_write_s64_to_wide0_at` (`4647..4669`): canonical 1- or 2-limb signed 64-bit write to `wide 0`.
2. `w6_bezout_64_at` (`4670..4700`): exact 64-bit GCD + Bézout `(g, α, β, c, d)` with `0 ≤ d < β`, `α·d - β·c = 1`.
3. `w6_swap_row_and_nu_at` (`4701..4899`): swaps `basis[r1/r2, 0..n-1]` and `nu[r1/r2, 0..nu_len-1]`.
4. `w6_lincomb_pair_at` (`4900..5425`): applies `(α β; c d)` unimodular row transform to `basis` and `nu`.
5. `w6_reduce_row_with_z_at` (`5426..6057`): exact size-reduction of `row` against `0..k_lim-1` with
   simultaneous 128-bit `z[j - pos] += g_val * q_j` update for `j ≥ pos`.
6. `w6_euclid128_at` (`6058..6222`): full backward step-reduced unimodular insertion + `fn_call_init` +
   global size-reduction restoring `TargetBounds.Boundary`, `PrefixSizeReduced n`, exact `gramDet`,
   `memLattice`, and strict `D'_{pos+1} = D_{pos} * ‖π_{pos}(v)‖^2 / g_0^2`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEuclid

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal
open NormalizedQuotientSafety (ReadWrite)

/-! ## Section 0: Euclid Scratch Constants, `ld_es`/`sd_es`, Pointer Gadgets, & Leaf Wrappers -/

def W6_EU_SCR : Nat := W6_EUCLID_OFF + 192 * 16  -- 620728

def ES_ALPHA : Nat := 0
def ES_BETA  : Nat := 8
def ES_C     : Nat := 16
def ES_D     : Nat := 24
def ES_G     : Nat := 32
def ES_I     : Nat := 40
def ES_RA1   : Nat := 48
def ES_RA2   : Nat := 56
def ES_ROW   : Nat := 64
def ES_KLIM  : Nat := 72
def ES_GVAL  : Nat := 80
def ES_J     : Nat := 88
def ES_K2    : Nat := 96
def ES_R1    : Nat := 104
def ES_R2    : Nat := 112
def ES_NULEN : Nat := 120

def w6EuScrAddr (heap off : Nat) : Word := w6Addr heap (W6_EU_SCR + off)
def w6EuZAddr (heap idx w : Nat) : Word := w6Addr heap (W6_EUCLID_OFF + idx * 16 + w * 8)
def w6BestXAddr (heap idx w : Nat) : Word := w6Addr heap (W6_BESTX_OFF + idx * 16 + w * 8)

/-- Read signed 128-bit integer from `(w6EuZAddr heap idx 0, w6EuZAddr heap idx 1)`. -/
def readEuZ128 (s : State) (heap idx : Nat) : Int :=
  AluFast.s128 (s.getMem (w6EuZAddr heap idx 1)) (s.getMem (w6EuZAddr heap idx 0))

/-- Read signed 128-bit integer from `W6_BESTX_OFF[idx]`. -/
def readBestX128 (s : State) (heap idx : Nat) : Int :=
  AluFast.s128 (s.getMem (w6BestXAddr heap idx 1)) (s.getMem (w6BestXAddr heap idx 0))

theorem w6_eu_scr_val : W6_EU_SCR = 620728 := by decide
private theorem w6_eu_scr_ok {d : Nat} (hd : d ≤ 200) : W6_EU_SCR + d + 8 ≤ W6_EXTRA_BYTES := by
  have := w6_eu_scr_val; have := w6_extra_bytes_val; omega
private theorem w6_eu_scr_le512 {d : Nat} (hd : d + 8 ≤ 512) : W6_EU_SCR + d + 8 ≤ W6_EXTRA_BYTES := by
  have := w6_eu_scr_val; have := w6_extra_bytes_val; omega
theorem w6_eu_scr_const :
    ((BitVec.ofNat 20 152).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2232) =
      BitVec.ofNat 64 W6_EU_SCR := by decide
theorem w6_euclid_off_const :
    ((BitVec.ofNat 20 151).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3256) =
      BitVec.ofNat 64 W6_EUCLID_OFF := by decide
theorem w6_bestx_off_const :
    ((BitVec.ofNat 20 148).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3248) =
      BitVec.ofNat 64 W6_BESTX_OFF := by decide
theorem basis_base_const :
    ((BitVec.ofNat 20 105600).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 672) =
      BitVec.ofNat 64 (Kind.basis.base + 16) := by decide
theorem nu_base_const :
    ((BitVec.ofNat 20 148608).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 672) =
      BitVec.ofNat 64 (Kind.nu.base + 16) := by decide
theorem det_stride_const :
    ((BitVec.ofNat 20 69).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2584) =
      BitVec.ofNat 64 Kind.determinant.stride := by decide
theorem det_base_const :
    (((BitVec.ofNat 20 17606).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3328)) <<< 12 =
      BitVec.ofNat 64 (Kind.determinant.base + 16) := by decide
theorem act_basis_stride_const :
    ((BitVec.ofNat 20 34).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 1696) =
      BitVec.ofNat 64 Kind.activeBasis.stride := by decide
theorem act_basis_base_const :
    (((BitVec.ofNat 20 17642).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2048)) <<< 12 =
      BitVec.ofNat 64 (Kind.activeBasis.base + 16) := by decide
theorem act_nu_stride_const :
    ((BitVec.ofNat 20 103).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 24) =
      BitVec.ofNat 64 Kind.activeNu.stride := by decide
theorem act_nu_base_const :
    (((BitVec.ofNat 20 17650).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 512)) <<< 12 =
      BitVec.ofNat 64 (Kind.activeNu.base + 16) := by decide
theorem wide0_const :
    (((BitVec.ofNat 20 17676).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 3712)) <<< 12 =
      BitVec.ofNat 64 ((CellReduction64.wide 0).offset + 16) := by decide
theorem wide1_const :
    ((((BitVec.ofNat 20 17685).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2048)) <<< 12) +
      signExtend12 (BitVec.ofNat 12 16) = BitVec.ofNat 64 ((CellReduction64.wide 1).offset + 16) := by decide
theorem wide2_const :
    ((((BitVec.ofNat 20 17693).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 384)) <<< 12) +
      signExtend12 (BitVec.ofNat 12 32) = BitVec.ofNat 64 ((CellReduction64.wide 2).offset + 16) := by decide
theorem wide3_const :
    ((((BitVec.ofNat 20 17702).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 2816)) <<< 12) +
      signExtend12 (BitVec.ofNat 12 48) = BitVec.ofNat 64 ((CellReduction64.wide 3).offset + 16) := by decide
theorem quot_const :
    (((BitVec.ofNat 20 17710).zeroExtend 32 <<< 12).signExtend 64 + signExtend12 (BitVec.ofNat 12 1280)) <<< 12 =
      BitVec.ofNat 64 ((CellReduction64.quotient).offset + 16) := by decide
theorem mask32_const :
    (((BitVec.ofNat 20 256).zeroExtend 32 <<< 12).signExtend 64 <<< 12) + signExtend12 (BitVec.ofNat 12 4095) =
      BitVec.ofNat 64 0xffffffff := by decide

theorem w6_eu_scr_addr_eq (heap off : Nat) (hoff : off < 2048) :
    BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR + signExtend12 (BitVec.ofNat 12 off) =
      w6EuScrAddr heap off := by
  rw [signExtend12_ofNat_small hoff, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold w6EuScrAddr w6Addr; congr 1; omega

/-- Generic 4-instruction `ld_es(rd, off)` execution: loads `w6EuScrAddr heap off` into `rd`. -/
theorem w6_eu_ld_es {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (idx off : Nat) (rd : Reg) (hrd0 : rd ≠ .x0) (hrd28 : rd ≠ .x28)
    (hidx : idx + 4 < 2 ^ 40) (hoff : off + 8 ≤ 512) (hal : off % 8 = 0)
    (h0 : ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base (.LUI rd (BitVec.ofNat 20 152))))
    (h1 : ((w6Image cfg).code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI rd rd (BitVec.ofNat 12 2232))))
    (h2 : ((w6Image cfg).code[idx + 2]?).bind decodeInstruction = some (.base (.ADD rd .x28 rd)))
    (h3 : ((w6Image cfg).code[idx + 3]?).bind decodeInstruction = some (.base (.LD rd rd (BitVec.ofNat 12 off))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (val : Word) (hval : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) off) = val) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      ((s.setReg rd val).setPC (pcAt (idx + 4))) 4 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let v0 : Word := ((BitVec.ofNat 20 152).zeroExtend 32 <<< 12).signExtend 64
  have c0 := w6_step_lui (regions := regs) (by omega) rd _ h0 s hpc (val := v0) rfl
  have c1 := w6_step_addi (regions := regs) (by omega) rd rd _ h1 ((s.setReg rd v0).setPC (pcAt (idx + 1))) rfl
    (val := BitVec.ofNat 64 W6_EU_SCR) (by rw [getReg_setPC, getReg_setReg_self _ _ hrd0]; exact w6_eu_scr_const)
  have c2 := w6_step_add (regions := regs) (by omega) rd .x28 rd h2
    ((s.setReg rd (BitVec.ofNat 64 W6_EU_SCR)).setPC (pcAt (idx + 2))) rfl
    (val := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ hrd28, hx28, getReg_setPC, getReg_setReg_self _ _ hrd0])
  have hrw : ReadWrite (w6Image cfg) regs (w6EuScrAddr heap off) := by
    unfold w6EuScrAddr
    exact hs.w6_rw hkp hp (off := W6_EU_SCR + off) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; omega)
      (by have := w6_eu_scr_val; omega)
  have c3 := w6_step_ld (regions := regs) (by omega) rd rd _ h3
    ((s.setReg rd (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)).setPC (pcAt (idx + 3))) rfl
    (addr := w6EuScrAddr heap off) (val := val)
    (by rw [getReg_setPC, getReg_setReg_self _ _ hrd0]; exact w6_eu_scr_addr_eq heap off (by omega))
    hrw (by rw [getMem_setPC, getMem_setReg]; exact hval)
  have p1 := cps_chain c0 c1 rfl
  have p2 := cps_chain p1 c2 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  exact cps_finish (cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
    (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]) rfl rfl

/-- Generic 4-instruction `sd_es(rs, off)` execution: stores `rs` into `w6EuScrAddr heap off` using `x31`. -/
theorem w6_eu_sd_es {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (idx off : Nat) (rs : Reg) (hrs31 : rs ≠ .x31)
    (hidx : idx + 4 < 2 ^ 40) (hoff : off + 8 ≤ 512) (hal : off % 8 = 0)
    (h0 : ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base (.LUI .x31 (BitVec.ofNat 20 152))))
    (h1 : ((w6Image cfg).code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x31 .x31 (BitVec.ofNat 12 2232))))
    (h2 : ((w6Image cfg).code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x31 .x28 .x31)))
    (h3 : ((w6Image cfg).code[idx + 3]?).bind decodeInstruction = some (.base (.SD .x31 rs (BitVec.ofNat 12 off))))
    (s : State) (hpc : s.pc = pcAt idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (val : Word) (hval : s.getReg rs = val) :
    Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s
      (((s.setReg .x31 (BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)).setMem
        (w6EuScrAddr (w6Heap cfg p k a b) off) val).setPC (pcAt (idx + 4))) 4 4 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let v0 : Word := ((BitVec.ofNat 20 152).zeroExtend 32 <<< 12).signExtend 64
  let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
  have c0 := w6_step_lui (regions := regs) (by omega) .x31 _ h0 s hpc (val := v0) rfl
  have c1 := w6_step_addi (regions := regs) (by omega) .x31 .x31 _ h1 ((s.setReg .x31 v0).setPC (pcAt (idx + 1))) rfl
    (val := BitVec.ofNat 64 W6_EU_SCR) (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact w6_eu_scr_const)
  have c2 := w6_step_add (regions := regs) (by omega) .x31 .x28 .x31 h2
    ((s.setReg .x31 (BitVec.ofNat 64 W6_EU_SCR)).setPC (pcAt (idx + 2))) rfl (val := baseAddr)
    (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide), hx28, getReg_setPC, getReg_setReg_self _ _ (by decide)])
  have hrw : ReadWrite (w6Image cfg) regs (w6EuScrAddr heap off) := by
    unfold w6EuScrAddr
    exact hs.w6_rw hkp hp (off := W6_EU_SCR + off) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; omega)
      (by have := w6_eu_scr_val; omega)
  have c3 := w6_step_sd (regions := regs) (by omega) .x31 rs _ h3
    ((s.setReg .x31 baseAddr).setPC (pcAt (idx + 3))) rfl
    (addr := w6EuScrAddr heap off) (val := val)
    (by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)]; exact w6_eu_scr_addr_eq heap off (by omega))
    hrw (by rw [getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm hrs31)]; exact hval)
  have p1 := cps_chain c0 c1 rfl
  have p2 := cps_chain p1 c2 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite])
  exact cps_finish (cps_chain p2 c3 (by rw [setPC_setReg_comm, setPC_overwrite, setReg_overwrite]))
    (by rw [setPC_setMem_comm, setPC_overwrite]) rfl rfl

/-- Lifted `CellInvoke64.copy` (`LEAF_COPY = 3052`) on `w6ExtRegs`, ALSO preserving `.x28`! -/
theorem w6_eu_copy {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (s : State) (vals : Heap) (src dst : Cell)
    (hcb : caller < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hpc : s.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt 3052)
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hsp : src.placed) (hdp : dst.placed)
    (h18 : s.getReg .x18 = src.pointer (w6Heap cfg p k a b))
    (h20 : s.getReg .x20 = dst.pointer (w6Heap cfg p k a b))
    (hfits : Digit32Cell.usedLength s (src.pointer (w6Heap cfg p k a b)) ≤ dst.kind.capacity) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (caller + 1) ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign vals dst (vals src)) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st = 6 * Digit32Cell.usedLength s (src.pointer (w6Heap cfg p k a b)) + 8 ∧
      cy = 6 * Digit32Cell.usedLength s (src.pointer (w6Heap cfg p k a b)) + 8 := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  have hcp := CellInvoke64.copy (w6Image cfg) tregs caller 3052 heap hcb (by decide) off hcw
    (w6_leaf_copy_return cfg) (w6_leaf_copy_placed cfg) s hpc hlands vals hreal hf.2.2.2.2
    (w6_ports_tight hs hkp hp) src dst hsp hdp h18 h20 _ rfl hfits
  obtain ⟨hCps, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hcp.execution
  refine ⟨_, _, _, hCps, hcp.pc, hcp.realizes, hcp.controls, ?_, hFr, rfl, rfl⟩
  intro r hr
  have hne1 : r ≠ .x1 := by rcases hr with rfl | rfl | rfl <;> decide
  exact CallExecution.call_preserved_register off s (Digit32CellCopy.run (Digit32Cell.usedLength s (src.pointer heap)) (CallExecution.callState off s)) r hne1
    (Digit32CellCopy.run_register (Digit32Cell.usedLength s (src.pointer heap)) (CallExecution.callState off s) r
      (by rcases hr with rfl | rfl | rfl <;> decide))

/-- Lifted `CellInvoke64.multiply` (`LEAF_MUL = 3065`) + 5-instr `loadW6Base`! -/
theorem w6_eu_mul_base {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (s : State) (vals : Heap) (ca cb ct : Cell) (ma mb : Nat)
    (hcb : caller + 6 < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hb0 : ((w6Image cfg).code[caller + 1]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hb1 : ((w6Image cfg).code[caller + 2]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hb2 : ((w6Image cfg).code[caller + 3]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hb3 : ((w6Image cfg).code[caller + 4]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hb4 : ((w6Image cfg).code[caller + 5]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hpc : s.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt 3065)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hpa : ca.placed) (hpb : cb.placed) (hpt : ct.placed) (hda : ct ≠ ca) (hdb : ct ≠ cb)
    (h18 : s.getReg .x18 = ca.pointer (w6Heap cfg p k a b))
    (h19 : s.getReg .x19 = cb.pointer (w6Heap cfg p k a b))
    (h20 : s.getReg .x20 = ct.pointer (w6Heap cfg p k a b))
    (hma : Digit32Cell.usedLength s (ca.pointer (w6Heap cfg p k a b)) ≤ ma)
    (hmb : Digit32Cell.usedLength s (cb.pointer (w6Heap cfg p k a b)) ≤ mb)
    (hfits : ma + mb ≤ ct.kind.capacity) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (caller + 6) ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign vals ct (vals ca * vals cb)) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ 14 * ma * mb + 24 * ma + 34 * mb + 64 ∧
      cy ≤ 14 * ma * mb + 24 * ma + 34 * mb + 64 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  change Digit32Cell.usedLength s (ca.pointer heap) ≤ ma at hma
  change Digit32Cell.usedLength s (cb.pointer heap) ≤ mb at hmb
  have hmul := CellInvoke64.multiply (w6Image cfg) tregs caller 3065 heap (by omega) (by decide) off hcw
    (w6_leaf_mul_return cfg) (w6_leaf_mul_placed cfg) s hpc hlands vals hreal hf.2.2.2.2
    (w6_ports_tight hs hkp hp) ca cb ct hpa hpb hpt hda hdb h18 h19 h20 _ _ rfl rfl (by omega)
  obtain ⟨cM, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hmul.1.execution
  have hm29 : (CallExecution.returnState _).getReg .x29 = BitVec.ofNat 64 heap :=
    (hmul.1.registers .x29 (Or.inl rfl)).trans hx29
  have cB := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := caller + 1) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by omega) hb0 hb1 hb2 hb3 hb4 _ hmul.1.pc hm29
  have hprod : Digit32Cell.usedLength s (ca.pointer heap) * Digit32Cell.usedLength s (cb.pointer heap) ≤ ma * mb :=
    Nat.mul_le_mul hma hmb
  have hmul14 : 14 * Digit32Cell.usedLength s (ca.pointer heap) * Digit32Cell.usedLength s (cb.pointer heap) ≤ 14 * ma * mb := by
    rw [Nat.mul_assoc, Nat.mul_assoc]; exact Nat.mul_le_mul_left 14 hprod
  have hcyc : Digit32FullMultiply.runCycles (Digit32Cell.usedLength s (ca.pointer heap)) (Digit32Cell.usedLength s (cb.pointer heap))
      (CallExecution.callState off s) + 2 + 5 ≤ 14 * ma * mb + 24 * ma + 34 * mb + 64 := by
    have := hmul.2; omega
  have hle_cps : ∀ {s1 s2 : State} {st cy : Nat}, Cps (w6Image cfg) regs s1 s2 st cy → st ≤ cy := by
    intro s1 s2 st
    induction st generalizing s1 with
    | zero => intro cy _; omega
    | succ k ih =>
      intro cy hc
      obtain ⟨instr, next, cy', _, _, _, _, rfl, hrest⟩ := cps_peel_step hc
      have h1 : 1 ≤ instructionCycles instr := by
        cases instr with
        | base op => cases op <;> simp [instructionCycles]
        | word op => cases op <;> simp [instructionCycles]
        | sraiw _ _ _ => simp [instructionCycles]
      have := ih hrest; omega
  have hsc := hle_cps (cM.trans cB)
  refine ⟨_, _, _, cM.trans cB, congrArg pcAt (by omega),
    realizes_of_memory hmul.1.realizes (by simp [mem_setPC, mem_setReg_eq]),
    fun slot hsl => by rw [getMem_setPC, getMem_setReg]; exact hmul.1.controls slot hsl,
    by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hm29,
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hmul.1.registers .x30 (Or.inr rfl),
    fun target hout => by rw [getMem_setPC, getMem_setReg]; exact hFr target hout,
    by omega, hcyc⟩

/-- Lifted `CellInvoke64.signed_add_sub` (`LEAF_ADD = 3119`, `LEAF_SUB = 3121`) + 5-instr `loadW6Base`! -/
theorem w6_eu_addsub_base {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (sub : Bool) (s : State) (vals : Heap) (ca cb ct : Cell) (m : Nat)
    (hcb : caller + 6 < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hb0 : ((w6Image cfg).code[caller + 1]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hb1 : ((w6Image cfg).code[caller + 2]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hb2 : ((w6Image cfg).code[caller + 3]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hb3 : ((w6Image cfg).code[caller + 4]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hb4 : ((w6Image cfg).code[caller + 5]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hpc : s.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt (3119 + Digit32SignedAdd.Dispatch.entryIndex sub))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hpa : ca.placed) (hpb : cb.placed) (hpt : ct.placed) (hda : ct ≠ ca) (hdb : ct ≠ cb)
    (h18 : s.getReg .x18 = ca.pointer (w6Heap cfg p k a b))
    (h19 : s.getReg .x19 = cb.pointer (w6Heap cfg p k a b))
    (h20 : s.getReg .x20 = ct.pointer (w6Heap cfg p k a b))
    (hma : Digit32Cell.usedLength s (ca.pointer (w6Heap cfg p k a b)) ≤ m)
    (hmb : Digit32Cell.usedLength s (cb.pointer (w6Heap cfg p k a b)) ≤ m)
    (hfits : m + 1 ≤ ct.kind.capacity) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (caller + 6) ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign vals ct (if sub then vals ca - vals cb else vals ca + vals cb)) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ 26 * m + 87 ∧ cy ≤ 26 * m + 87 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  change Digit32Cell.usedLength s (ca.pointer heap) ≤ m at hma
  change Digit32Cell.usedLength s (cb.pointer heap) ≤ m at hmb
  obtain ⟨v, sv, cv, hres, hseq, hcbnd⟩ := CellInvoke64.signed_add_sub (w6Image cfg) tregs caller 3119 heap
    (by omega) (by decide) off sub hcw (w6_leaf_add_return cfg) (w6_leaf_add_placed cfg) s hpc hlands
    vals hreal hf.2.2.2.2 (w6_ports_tight hs hkp hp) ca cb ct hpa hpb hpt hda hdb h18 h19 h20 _ _ rfl rfl (by omega)
  obtain ⟨cA, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hres.execution
  have hv29 : v.getReg .x29 = BitVec.ofNat 64 heap := (hres.registers .x29 (Or.inl rfl)).trans hx29
  have cB := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := caller + 1) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by omega) hb0 hb1 hb2 hb3 hb4 v hres.pc hv29
  refine ⟨_, _, _, cA.trans cB, congrArg pcAt (by omega),
    realizes_of_memory hres.realizes (by simp [mem_setPC, mem_setReg_eq]),
    fun slot hsl => by rw [getMem_setPC, getMem_setReg]; exact hres.controls slot hsl,
    by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hv29,
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hres.registers .x30 (Or.inr rfl),
    fun target hout => by rw [getMem_setPC, getMem_setReg]; exact hFr target hout,
    by omega, by omega⟩

/-- Lifted `CellInvoke64.floor` (`LEAF_FLOOR = 3241`) + 5-instr `loadW6Base`! -/
theorem w6_eu_floor_base {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (s : State) (vals : Heap) (ca cb ct : Cell) (na mb : Nat)
    (hcb : caller + 6 < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hb0 : ((w6Image cfg).code[caller + 1]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hb1 : ((w6Image cfg).code[caller + 2]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hb2 : ((w6Image cfg).code[caller + 3]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hb3 : ((w6Image cfg).code[caller + 4]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hb4 : ((w6Image cfg).code[caller + 5]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hpc : s.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt 3241)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hpa : ca.placed) (hpb : cb.placed) (hpt : ct.placed) (hda : ct ≠ ca) (hdb : ct ≠ cb)
    (h18 : s.getReg .x18 = ca.pointer (w6Heap cfg p k a b))
    (h19 : s.getReg .x19 = cb.pointer (w6Heap cfg p k a b))
    (h20 : s.getReg .x20 = ct.pointer (w6Heap cfg p k a b))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (w6Heap cfg p k a b + 512))
    (hna : Digit32Cell.usedLength s (ca.pointer (w6Heap cfg p k a b)) = na)
    (hmb : Digit32Cell.usedLength s (cb.pointer (w6Heap cfg p k a b)) = mb)
    (hfits : na ≤ ct.kind.capacity) (hpos : 0 < vals cb) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (caller + 6) ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign vals ct ((vals ca).fdiv (vals cb))) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ Digit32Floor.budget na mb + 7 ∧ cy ≤ Digit32Floor.budget na mb + 7 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  obtain ⟨v, sv, cv, hres, hsb, hcbnd⟩ := CellInvoke64.floor (w6Image cfg) tregs caller 3241 heap
    (by omega) (by decide) off hcw (w6_leaf_floor_return cfg) (w6_leaf_floor_placed cfg) s hpc hlands
    vals hreal hf.2.2.2.2 (w6_ports_tight hs hkp hp) ca cb ct hpa hpb hpt hda hdb h18 h19 h20 h17 na mb hna hmb hfits hpos
  obtain ⟨cF, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hres.execution
  have hv29 : v.getReg .x29 = BitVec.ofNat 64 heap := (hres.registers .x29 (Or.inl rfl)).trans hx29
  have cB := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := caller + 1) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by omega) hb0 hb1 hb2 hb3 hb4 v hres.pc hv29
  refine ⟨_, _, _, cF.trans cB, congrArg pcAt (by omega),
    realizes_of_memory hres.realizes (by simp [mem_setPC, mem_setReg_eq]),
    fun slot hsl => by rw [getMem_setPC, getMem_setReg]; exact hres.controls slot hsl,
    by rw [getReg_setPC, getReg_setReg_self _ _ (by decide)],
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hv29,
    by rw [getReg_setPC, getReg_setReg_ne _ _ _ (by decide)]; exact hres.registers .x30 (Or.inr rfl),
    fun target hout => by rw [getMem_setPC, getMem_setReg]; exact hFr target hout,
    by omega, by omega⟩

/-- Helper: bound `Digit32Cell.usedLength` from `|vals c| < 2^(32*m)`. -/
theorem eu_usedLength_le_of_abs {s : State} {heap : Nat} {vals : Heap} {c : Cell} {m : Nat}
    (hreal : Realizes s heap vals) (hpl : c.placed) (hm : 1 ≤ m) (habs : |vals c| < (2 : Int) ^ (32 * m)) :
    Digit32Cell.usedLength s (c.pointer heap) ≤ m := by
  have hv := (hreal c hpl).1
  have hve := (hreal c hpl).2
  by_contra hgt
  have hlen_eq : (Digit32Cell.words s (c.pointer heap)).length = Digit32Cell.usedLength s (c.pointer heap) := by
    unfold Digit32Cell.words; exact LimbMemory.readWords_length _ _ _
  have hne_nil : Digit32Cell.words s (c.pointer heap) ≠ [] := by
    intro h; rw [h] at hlen_eq; simp at hlen_eq; omega
  have hlast_ne : (Digit32Cell.words s (c.pointer heap)).getLast? ≠ some 0 := by
    rcases hv.canonical with h1 | ⟨_, h2⟩
    · rw [h1] at hlen_eq; simp at hlen_eq; omega
    · exact h2
  have hlow := Digit32CompareMath.nonzero_last_lower (Digit32Cell.words s (c.pointer heap)) hne_nil hlast_ne
  have hmag_ge : (2 : Nat) ^ (32 * m) ≤ Digit32.value (Digit32Cell.words s (c.pointer heap)) := by
    have hpow : (2 : Nat) ^ (32 * m) ≤ Digit32.base ^ ((Digit32Cell.words s (c.pointer heap)).length - 1) := by
      rw [hlen_eq, Digit32.base, ← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
    exact hpow.trans hlow
  have habs_eq : |vals c| = (Digit32.value (Digit32Cell.words s (c.pointer heap)) : Int) := by
    rw [← hve]; unfold CellHeap64.value Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign s (c.pointer heap) <;> simp
  rw [habs_eq] at habs
  have : (2 : Int) ^ (32 * m) ≤ (Digit32.value (Digit32Cell.words s (c.pointer heap)) : Int) := by exact_mod_cast hmag_ge
  omega

private theorem getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by
  simp only [MachineState.getMem, h]

/-! ## Section 1: `w6_write_s64_to_wide0_at` (`LBL_fn_write_s64_to_wide0 = 4647`) -/

/-! ### Fast O(1) 3-level code-lookup table for `blkEuclid128[0..778]` -/

private def euABlk0 : Nat → Instr
  | 0 => .LUI .x2 (BitVec.ofNat 20 17676)
  | 1 => .ADDI .x2 .x2 (BitVec.ofNat 12 3712)
  | 2 => .SLLI .x2 .x2 (BitVec.ofNat 6 12)
  | 3 => .ADD .x2 .x29 .x2
  | 4 => .ADDI .x3 .x0 (BitVec.ofNat 12 0)
  | 5 => .BGE .x10 .x0 (BitVec.ofNat 13 12)
  | 6 => .ADDI .x3 .x0 (BitVec.ofNat 12 1)
  | 7 => .SUB .x10 .x0 .x10
  | 8 => .SD .x2 .x3 (BitVec.ofNat 12 4088)
  | 9 => .LUI .x4 (BitVec.ofNat 20 256)
  | 10 => .SLLI .x4 .x4 (BitVec.ofNat 6 12)
  | 11 => .ADDI .x4 .x4 (BitVec.ofNat 12 4095)
  | 12 => .AND .x5 .x10 .x4
  | 13 => .SD .x2 .x5 (BitVec.ofNat 12 0)
  | 14 => .SRLI .x6 .x10 (BitVec.ofNat 6 32)
  | 15 => .SD .x2 .x6 (BitVec.ofNat 12 8)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk1 : Nat → Instr
  | 0 => .ADDI .x7 .x0 (BitVec.ofNat 12 2)
  | 1 => .BNE .x6 .x0 (BitVec.ofNat 13 16)
  | 2 => .ADDI .x7 .x0 (BitVec.ofNat 12 1)
  | 3 => .BNE .x5 .x0 (BitVec.ofNat 13 8)
  | 4 => .SD .x2 .x0 (BitVec.ofNat 12 4088)
  | 5 => .SD .x2 .x7 (BitVec.ofNat 12 4080)
  | 6 => .JALR .x0 .x1 (BitVec.ofNat 12 0)
  | 7 => .ADDI .x2 .x10 (BitVec.ofNat 12 0)
  | 8 => .BGE .x2 .x0 (BitVec.ofNat 13 8)
  | 9 => .SUB .x2 .x0 .x2
  | 10 => .ADDI .x3 .x11 (BitVec.ofNat 12 0)
  | 11 => .BEQ .x3 .x0 (BitVec.ofNat 13 20)
  | 12 => .REM .x4 .x2 .x3
  | 13 => .ADDI .x2 .x3 (BitVec.ofNat 12 0)
  | 14 => .ADDI .x3 .x4 (BitVec.ofNat 12 0)
  | 15 => .JAL .x0 (BitVec.ofNat 21 2097136)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk2 : Nat → Instr
  | 0 => .DIV .x5 .x10 .x2
  | 1 => .DIV .x6 .x11 .x2
  | 2 => .ADDI .x7 .x0 (BitVec.ofNat 12 1)
  | 3 => .BNE .x6 .x7 (BitVec.ofNat 13 28)
  | 4 => .ADDI .x10 .x2 (BitVec.ofNat 12 0)
  | 5 => .ADDI .x11 .x5 (BitVec.ofNat 12 0)
  | 6 => .ADDI .x12 .x6 (BitVec.ofNat 12 0)
  | 7 => .ADDI .x13 .x0 (BitVec.ofNat 12 4095)
  | 8 => .ADDI .x14 .x0 (BitVec.ofNat 12 0)
  | 9 => .JALR .x0 .x1 (BitVec.ofNat 12 0)
  | 10 => .ADDI .x14 .x0 (BitVec.ofNat 12 1)
  | 11 => .MUL .x8 .x5 .x14
  | 12 => .ADDI .x8 .x8 (BitVec.ofNat 12 4095)
  | 13 => .REM .x9 .x8 .x6
  | 14 => .BEQ .x9 .x0 (BitVec.ofNat 13 12)
  | 15 => .ADDI .x14 .x14 (BitVec.ofNat 12 1)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk3 : Nat → Instr
  | 0 => .JAL .x0 (BitVec.ofNat 21 2097132)
  | 1 => .DIV .x13 .x8 .x6
  | 2 => .ADDI .x10 .x2 (BitVec.ofNat 12 0)
  | 3 => .ADDI .x11 .x5 (BitVec.ofNat 12 0)
  | 4 => .ADDI .x12 .x6 (BitVec.ofNat 12 0)
  | 5 => .JALR .x0 .x1 (BitVec.ofNat 12 0)
  | 6 => .LUI .x31 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x31 .x28 .x31
  | 9 => .SD .x31 .x1 (BitVec.ofNat 12 48)
  | 10 => .LUI .x31 (BitVec.ofNat 20 152)
  | 11 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 12 => .ADD .x31 .x28 .x31
  | 13 => .SD .x31 .x10 (BitVec.ofNat 12 104)
  | 14 => .LUI .x31 (BitVec.ofNat 20 152)
  | 15 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk4 : Nat → Instr
  | 0 => .ADD .x31 .x28 .x31
  | 1 => .SD .x31 .x11 (BitVec.ofNat 12 112)
  | 2 => .LUI .x31 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x31 .x28 .x31
  | 5 => .SD .x31 .x12 (BitVec.ofNat 12 120)
  | 6 => .LUI .x31 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x31 .x28 .x31
  | 9 => .SD .x31 .x0 (BitVec.ofNat 12 96)
  | 10 => .LUI .x2 (BitVec.ofNat 20 152)
  | 11 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 12 => .ADD .x2 .x28 .x2
  | 13 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 14 => .LD .x3 .x28 (BitVec.ofNat 12 48)
  | 15 => .BGE .x2 .x3 (BitVec.ofNat 13 308)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk5 : Nat → Instr
  | 0 => .LUI .x4 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x4 .x28 .x4
  | 3 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 4 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 5 => .ADD .x4 .x4 .x2
  | 6 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 7 => .MUL .x4 .x4 .x5
  | 8 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 9 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 10 => .ADD .x18 .x29 .x6
  | 11 => .ADD .x18 .x18 .x4
  | 12 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 13 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 14 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 15 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk6 : Nat → Instr
  | 0 => .ADD .x20 .x29 .x7
  | 1 => .JAL .x1 (BitVec.ofNat 21 2090384)
  | 2 => .LUI .x2 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x2 .x28 .x2
  | 5 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 6 => .LUI .x4 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x4 .x28 .x4
  | 9 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 10 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 11 => .ADD .x4 .x4 .x2
  | 12 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 13 => .MUL .x4 .x4 .x5
  | 14 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 15 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk7 : Nat → Instr
  | 0 => .ADD .x18 .x29 .x6
  | 1 => .ADD .x18 .x18 .x4
  | 2 => .LUI .x4 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x4 .x28 .x4
  | 5 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 6 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 7 => .ADD .x4 .x4 .x2
  | 8 => .MUL .x4 .x4 .x5
  | 9 => .ADD .x20 .x29 .x6
  | 10 => .ADD .x20 .x20 .x4
  | 11 => .JAL .x1 (BitVec.ofNat 21 2090280)
  | 12 => .LUI .x2 (BitVec.ofNat 20 152)
  | 13 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 14 => .ADD .x2 .x28 .x2
  | 15 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk8 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 4 => .ADD .x18 .x29 .x7
  | 5 => .LUI .x4 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x4 .x28 .x4
  | 8 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 9 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 10 => .ADD .x4 .x4 .x2
  | 11 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 12 => .MUL .x4 .x4 .x5
  | 13 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 14 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 15 => .ADD .x20 .x29 .x6
  | _ => .ADDI .x0 .x0 0#12

private def euABlk9 : Nat → Instr
  | 0 => .ADD .x20 .x20 .x4
  | 1 => .JAL .x1 (BitVec.ofNat 21 2090192)
  | 2 => .LUI .x2 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x2 .x28 .x2
  | 5 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 6 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 7 => .LUI .x31 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x31 .x28 .x31
  | 10 => .SD .x31 .x2 (BitVec.ofNat 12 96)
  | 11 => .JAL .x0 (BitVec.ofNat 21 2096828)
  | 12 => .LUI .x31 (BitVec.ofNat 20 152)
  | 13 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 14 => .ADD .x31 .x28 .x31
  | 15 => .SD .x31 .x0 (BitVec.ofNat 12 96)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk10 : Nat → Instr
  | 0 => .LUI .x2 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x2 .x28 .x2
  | 3 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 4 => .LUI .x3 (BitVec.ofNat 20 152)
  | 5 => .ADDI .x3 .x3 (BitVec.ofNat 12 2232)
  | 6 => .ADD .x3 .x28 .x3
  | 7 => .LD .x3 .x3 (BitVec.ofNat 12 120)
  | 8 => .BGE .x2 .x3 (BitVec.ofNat 13 320)
  | 9 => .LUI .x4 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x4 .x28 .x4
  | 12 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 13 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 14 => .ADD .x4 .x4 .x2
  | 15 => .LUI .x5 (BitVec.ofNat 20 69)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk11 : Nat → Instr
  | 0 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 1 => .MUL .x4 .x4 .x5
  | 2 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 3 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 4 => .ADD .x18 .x29 .x6
  | 5 => .ADD .x18 .x18 .x4
  | 6 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 8 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 9 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 10 => .ADD .x20 .x29 .x7
  | 11 => .JAL .x1 (BitVec.ofNat 21 2090024)
  | 12 => .LUI .x2 (BitVec.ofNat 20 152)
  | 13 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 14 => .ADD .x2 .x28 .x2
  | 15 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk12 : Nat → Instr
  | 0 => .LUI .x4 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x4 .x28 .x4
  | 3 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 4 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 5 => .ADD .x4 .x4 .x2
  | 6 => .LUI .x5 (BitVec.ofNat 20 69)
  | 7 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 8 => .MUL .x4 .x4 .x5
  | 9 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 10 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 11 => .ADD .x18 .x29 .x6
  | 12 => .ADD .x18 .x18 .x4
  | 13 => .LUI .x4 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x4 .x28 .x4
  | _ => .ADDI .x0 .x0 0#12

private def euABlk13 : Nat → Instr
  | 0 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 1 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 2 => .ADD .x4 .x4 .x2
  | 3 => .MUL .x4 .x4 .x5
  | 4 => .ADD .x20 .x29 .x6
  | 5 => .ADD .x20 .x20 .x4
  | 6 => .JAL .x1 (BitVec.ofNat 21 2089916)
  | 7 => .LUI .x2 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x2 .x28 .x2
  | 10 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 11 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 12 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 13 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 15 => .ADD .x18 .x29 .x7
  | _ => .ADDI .x0 .x0 0#12

private def euABlk14 : Nat → Instr
  | 0 => .LUI .x4 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x4 .x28 .x4
  | 3 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 4 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 5 => .ADD .x4 .x4 .x2
  | 6 => .LUI .x5 (BitVec.ofNat 20 69)
  | 7 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 8 => .MUL .x4 .x4 .x5
  | 9 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 10 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 11 => .ADD .x20 .x29 .x6
  | 12 => .ADD .x20 .x20 .x4
  | 13 => .JAL .x1 (BitVec.ofNat 21 2089824)
  | 14 => .LUI .x2 (BitVec.ofNat 20 152)
  | 15 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk15 : Nat → Instr
  | 0 => .ADD .x2 .x28 .x2
  | 1 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 2 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 3 => .LUI .x31 (BitVec.ofNat 20 152)
  | 4 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 5 => .ADD .x31 .x28 .x31
  | 6 => .SD .x31 .x2 (BitVec.ofNat 12 96)
  | 7 => .JAL .x0 (BitVec.ofNat 21 2096804)
  | 8 => .LUI .x1 (BitVec.ofNat 20 152)
  | 9 => .ADDI .x1 .x1 (BitVec.ofNat 12 2232)
  | 10 => .ADD .x1 .x28 .x1
  | 11 => .LD .x1 .x1 (BitVec.ofNat 12 48)
  | 12 => .JALR .x0 .x1 (BitVec.ofNat 12 0)
  | 13 => .LUI .x31 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x31 .x28 .x31
  | _ => .ADDI .x0 .x0 0#12

private def euABlk16 : Nat → Instr
  | 0 => .SD .x31 .x1 (BitVec.ofNat 12 48)
  | 1 => .LUI .x31 (BitVec.ofNat 20 152)
  | 2 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 3 => .ADD .x31 .x28 .x31
  | 4 => .SD .x31 .x10 (BitVec.ofNat 12 104)
  | 5 => .LUI .x31 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x31 .x28 .x31
  | 8 => .SD .x31 .x11 (BitVec.ofNat 12 112)
  | 9 => .LUI .x31 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x31 .x28 .x31
  | 12 => .SD .x31 .x12 (BitVec.ofNat 12 120)
  | 13 => .LUI .x31 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x31 .x28 .x31
  | _ => .ADDI .x0 .x0 0#12

private def euABlk17 : Nat → Instr
  | 0 => .SD .x31 .x0 (BitVec.ofNat 12 96)
  | 1 => .LUI .x2 (BitVec.ofNat 20 152)
  | 2 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 3 => .ADD .x2 .x28 .x2
  | 4 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 5 => .LD .x3 .x28 (BitVec.ofNat 12 48)
  | 6 => .BGE .x2 .x3 (BitVec.ofNat 13 956)
  | 7 => .LUI .x10 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x10 .x28 .x10
  | 10 => .LD .x10 .x10 (BitVec.ofNat 12 16)
  | 11 => .JAL .x1 (BitVec.ofNat 21 2096020)
  | 12 => .LUI .x2 (BitVec.ofNat 20 152)
  | 13 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 14 => .ADD .x2 .x28 .x2
  | 15 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk18 : Nat → Instr
  | 0 => .LUI .x4 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x4 .x28 .x4
  | 3 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 4 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 5 => .ADD .x4 .x4 .x2
  | 6 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 7 => .MUL .x4 .x4 .x5
  | 8 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 9 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 10 => .ADD .x19 .x29 .x6
  | 11 => .ADD .x19 .x19 .x4
  | 12 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 13 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 14 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 15 => .ADD .x18 .x29 .x7
  | _ => .ADDI .x0 .x0 0#12

private def euABlk19 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 4 => .ADD .x20 .x29 .x7
  | 5 => .JAL .x1 (BitVec.ofNat 21 2089588)
  | 6 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 7 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 8 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 9 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 10 => .ADD .x28 .x29 .x28
  | 11 => .LUI .x10 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x10 .x28 .x10
  | 14 => .LD .x10 .x10 (BitVec.ofNat 12 24)
  | 15 => .JAL .x1 (BitVec.ofNat 21 2095876)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk20 : Nat → Instr
  | 0 => .LUI .x2 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x2 .x28 .x2
  | 3 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 4 => .LUI .x4 (BitVec.ofNat 20 152)
  | 5 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 6 => .ADD .x4 .x28 .x4
  | 7 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 8 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 9 => .ADD .x4 .x4 .x2
  | 10 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 11 => .MUL .x4 .x4 .x5
  | 12 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 13 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 14 => .ADD .x19 .x29 .x6
  | 15 => .ADD .x19 .x19 .x4
  | _ => .ADDI .x0 .x0 0#12

private def euABlk21 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADD .x18 .x29 .x7
  | 4 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 5 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 6 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 8 => .ADD .x20 .x29 .x7
  | 9 => .JAL .x1 (BitVec.ofNat 21 2089444)
  | 10 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 11 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 12 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 13 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 14 => .ADD .x28 .x29 .x28
  | 15 => .LUI .x7 (BitVec.ofNat 20 17685)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk22 : Nat → Instr
  | 0 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 1 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 2 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 3 => .ADD .x18 .x29 .x7
  | 4 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 5 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 6 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 8 => .ADD .x19 .x29 .x7
  | 9 => .LUI .x7 (BitVec.ofNat 20 17702)
  | 10 => .ADDI .x7 .x7 (BitVec.ofNat 12 2816)
  | 11 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 12 => .ADDI .x7 .x7 (BitVec.ofNat 12 48)
  | 13 => .ADD .x20 .x29 .x7
  | 14 => .JAL .x1 (BitVec.ofNat 21 2089576)
  | 15 => .LUI .x28 (BitVec.ofNat 20 17710)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk23 : Nat → Instr
  | 0 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 1 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 2 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 3 => .ADD .x28 .x29 .x28
  | 4 => .LUI .x10 (BitVec.ofNat 20 152)
  | 5 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 6 => .ADD .x10 .x28 .x10
  | 7 => .LD .x10 .x10 (BitVec.ofNat 12 0)
  | 8 => .JAL .x1 (BitVec.ofNat 21 2095648)
  | 9 => .LUI .x2 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x2 .x28 .x2
  | 12 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 13 => .LUI .x4 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x4 .x28 .x4
  | _ => .ADDI .x0 .x0 0#12

private def euABlk24 : Nat → Instr
  | 0 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 1 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 2 => .ADD .x4 .x4 .x2
  | 3 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 4 => .MUL .x4 .x4 .x5
  | 5 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 6 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 7 => .ADD .x19 .x29 .x6
  | 8 => .ADD .x19 .x19 .x4
  | 9 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 10 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 11 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 12 => .ADD .x18 .x29 .x7
  | 13 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 15 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk25 : Nat → Instr
  | 0 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 1 => .ADD .x20 .x29 .x7
  | 2 => .JAL .x1 (BitVec.ofNat 21 2089216)
  | 3 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 4 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 5 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 6 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 7 => .ADD .x28 .x29 .x28
  | 8 => .LUI .x10 (BitVec.ofNat 20 152)
  | 9 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 10 => .ADD .x10 .x28 .x10
  | 11 => .LD .x10 .x10 (BitVec.ofNat 12 8)
  | 12 => .JAL .x1 (BitVec.ofNat 21 2095504)
  | 13 => .LUI .x2 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x2 .x28 .x2
  | _ => .ADDI .x0 .x0 0#12

private def euABlk26 : Nat → Instr
  | 0 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 1 => .LUI .x4 (BitVec.ofNat 20 152)
  | 2 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 3 => .ADD .x4 .x28 .x4
  | 4 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 5 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 6 => .ADD .x4 .x4 .x2
  | 7 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 8 => .MUL .x4 .x4 .x5
  | 9 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 10 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 11 => .ADD .x19 .x29 .x6
  | 12 => .ADD .x19 .x19 .x4
  | 13 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 15 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk27 : Nat → Instr
  | 0 => .ADD .x18 .x29 .x7
  | 1 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 2 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 3 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 4 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 5 => .ADD .x20 .x29 .x7
  | 6 => .JAL .x1 (BitVec.ofNat 21 2089072)
  | 7 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 8 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 9 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 10 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 11 => .ADD .x28 .x29 .x28
  | 12 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 13 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 14 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 15 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk28 : Nat → Instr
  | 0 => .ADD .x18 .x29 .x7
  | 1 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 2 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 3 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 4 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 5 => .ADD .x19 .x29 .x7
  | 6 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 8 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 9 => .ADD .x20 .x29 .x7
  | 10 => .JAL .x1 (BitVec.ofNat 21 2089208)
  | 11 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 12 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 13 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 14 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 15 => .ADD .x28 .x29 .x28
  | _ => .ADDI .x0 .x0 0#12

private def euABlk29 : Nat → Instr
  | 0 => .LUI .x2 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x2 .x28 .x2
  | 3 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 4 => .LUI .x4 (BitVec.ofNat 20 152)
  | 5 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 6 => .ADD .x4 .x28 .x4
  | 7 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 8 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 9 => .ADD .x4 .x4 .x2
  | 10 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 11 => .MUL .x4 .x4 .x5
  | 12 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 13 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 14 => .ADD .x20 .x29 .x6
  | 15 => .ADD .x20 .x20 .x4
  | _ => .ADDI .x0 .x0 0#12

private def euABlk30 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADD .x18 .x29 .x7
  | 4 => .JAL .x1 (BitVec.ofNat 21 2088836)
  | 5 => .LUI .x2 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x2 .x28 .x2
  | 8 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 9 => .LUI .x4 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x4 .x28 .x4
  | 12 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 13 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 14 => .ADD .x4 .x4 .x2
  | 15 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk31 : Nat → Instr
  | 0 => .MUL .x4 .x4 .x5
  | 1 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 2 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 3 => .ADD .x20 .x29 .x6
  | 4 => .ADD .x20 .x20 .x4
  | 5 => .LUI .x7 (BitVec.ofNat 20 17702)
  | 6 => .ADDI .x7 .x7 (BitVec.ofNat 12 2816)
  | 7 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 8 => .ADDI .x7 .x7 (BitVec.ofNat 12 48)
  | 9 => .ADD .x18 .x29 .x7
  | 10 => .JAL .x1 (BitVec.ofNat 21 2088748)
  | 11 => .LUI .x2 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x2 .x28 .x2
  | 14 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 15 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk32 : Nat → Instr
  | 0 => .LUI .x31 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x31 .x28 .x31
  | 3 => .SD .x31 .x2 (BitVec.ofNat 12 96)
  | 4 => .JAL .x0 (BitVec.ofNat 21 2096180)
  | 5 => .LUI .x31 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x31 .x28 .x31
  | 8 => .SD .x31 .x0 (BitVec.ofNat 12 96)
  | 9 => .LUI .x2 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x2 .x28 .x2
  | 12 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 13 => .LUI .x3 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x3 .x3 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x3 .x28 .x3
  | _ => .ADDI .x0 .x0 0#12

private def euABlk33 : Nat → Instr
  | 0 => .LD .x3 .x3 (BitVec.ofNat 12 120)
  | 1 => .BGE .x2 .x3 (BitVec.ofNat 13 980)
  | 2 => .LUI .x10 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x10 .x28 .x10
  | 5 => .LD .x10 .x10 (BitVec.ofNat 12 16)
  | 6 => .JAL .x1 (BitVec.ofNat 21 2095016)
  | 7 => .LUI .x2 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x2 .x28 .x2
  | 10 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 11 => .LUI .x4 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x4 .x28 .x4
  | 14 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 15 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk34 : Nat → Instr
  | 0 => .ADD .x4 .x4 .x2
  | 1 => .LUI .x5 (BitVec.ofNat 20 69)
  | 2 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 3 => .MUL .x4 .x4 .x5
  | 4 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 5 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 6 => .ADD .x19 .x29 .x6
  | 7 => .ADD .x19 .x19 .x4
  | 8 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 9 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 10 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 11 => .ADD .x18 .x29 .x7
  | 12 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 13 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 14 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 15 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk35 : Nat → Instr
  | 0 => .ADD .x20 .x29 .x7
  | 1 => .JAL .x1 (BitVec.ofNat 21 2088580)
  | 2 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 3 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 4 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 5 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 6 => .ADD .x28 .x29 .x28
  | 7 => .LUI .x10 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x10 .x28 .x10
  | 10 => .LD .x10 .x10 (BitVec.ofNat 12 24)
  | 11 => .JAL .x1 (BitVec.ofNat 21 2094868)
  | 12 => .LUI .x2 (BitVec.ofNat 20 152)
  | 13 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 14 => .ADD .x2 .x28 .x2
  | 15 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk36 : Nat → Instr
  | 0 => .LUI .x4 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x4 .x28 .x4
  | 3 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 4 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 5 => .ADD .x4 .x4 .x2
  | 6 => .LUI .x5 (BitVec.ofNat 20 69)
  | 7 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 8 => .MUL .x4 .x4 .x5
  | 9 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 10 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 11 => .ADD .x19 .x29 .x6
  | 12 => .ADD .x19 .x19 .x4
  | 13 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 15 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk37 : Nat → Instr
  | 0 => .ADD .x18 .x29 .x7
  | 1 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 2 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 3 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 4 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 5 => .ADD .x20 .x29 .x7
  | 6 => .JAL .x1 (BitVec.ofNat 21 2088432)
  | 7 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 8 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 9 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 10 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 11 => .ADD .x28 .x29 .x28
  | 12 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 13 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 14 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 15 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk38 : Nat → Instr
  | 0 => .ADD .x18 .x29 .x7
  | 1 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 2 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 3 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 4 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 5 => .ADD .x19 .x29 .x7
  | 6 => .LUI .x7 (BitVec.ofNat 20 17702)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 2816)
  | 8 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 9 => .ADDI .x7 .x7 (BitVec.ofNat 12 48)
  | 10 => .ADD .x20 .x29 .x7
  | 11 => .JAL .x1 (BitVec.ofNat 21 2088564)
  | 12 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 13 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 14 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 15 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk39 : Nat → Instr
  | 0 => .ADD .x28 .x29 .x28
  | 1 => .LUI .x10 (BitVec.ofNat 20 152)
  | 2 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 3 => .ADD .x10 .x28 .x10
  | 4 => .LD .x10 .x10 (BitVec.ofNat 12 0)
  | 5 => .JAL .x1 (BitVec.ofNat 21 2094636)
  | 6 => .LUI .x2 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x2 .x28 .x2
  | 9 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 10 => .LUI .x4 (BitVec.ofNat 20 152)
  | 11 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 12 => .ADD .x4 .x28 .x4
  | 13 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 14 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 15 => .ADD .x4 .x4 .x2
  | _ => .ADDI .x0 .x0 0#12

private def euABlk40 : Nat → Instr
  | 0 => .LUI .x5 (BitVec.ofNat 20 69)
  | 1 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 2 => .MUL .x4 .x4 .x5
  | 3 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 4 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 5 => .ADD .x19 .x29 .x6
  | 6 => .ADD .x19 .x19 .x4
  | 7 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 8 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 9 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 10 => .ADD .x18 .x29 .x7
  | 11 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 12 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 13 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 15 => .ADD .x20 .x29 .x7
  | _ => .ADDI .x0 .x0 0#12

private def euABlk41 : Nat → Instr
  | 0 => .JAL .x1 (BitVec.ofNat 21 2088200)
  | 1 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 2 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 3 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 4 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 5 => .ADD .x28 .x29 .x28
  | 6 => .LUI .x10 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x10 .x10 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x10 .x28 .x10
  | 9 => .LD .x10 .x10 (BitVec.ofNat 12 8)
  | 10 => .JAL .x1 (BitVec.ofNat 21 2094488)
  | 11 => .LUI .x2 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x2 .x28 .x2
  | 14 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 15 => .LUI .x4 (BitVec.ofNat 20 152)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk42 : Nat → Instr
  | 0 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 1 => .ADD .x4 .x28 .x4
  | 2 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 3 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 4 => .ADD .x4 .x4 .x2
  | 5 => .LUI .x5 (BitVec.ofNat 20 69)
  | 6 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 7 => .MUL .x4 .x4 .x5
  | 8 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 9 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 10 => .ADD .x19 .x29 .x6
  | 11 => .ADD .x19 .x19 .x4
  | 12 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 13 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 14 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 15 => .ADD .x18 .x29 .x7
  | _ => .ADDI .x0 .x0 0#12

private def euABlk43 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 4 => .ADD .x20 .x29 .x7
  | 5 => .JAL .x1 (BitVec.ofNat 21 2088052)
  | 6 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 7 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 8 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 9 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 10 => .ADD .x28 .x29 .x28
  | 11 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 12 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 13 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 15 => .ADD .x18 .x29 .x7
  | _ => .ADDI .x0 .x0 0#12

private def euABlk44 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 4 => .ADD .x19 .x29 .x7
  | 5 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 6 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 7 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 8 => .ADD .x20 .x29 .x7
  | 9 => .JAL .x1 (BitVec.ofNat 21 2088188)
  | 10 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 11 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 12 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 13 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 14 => .ADD .x28 .x29 .x28
  | 15 => .LUI .x2 (BitVec.ofNat 20 152)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk45 : Nat → Instr
  | 0 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 1 => .ADD .x2 .x28 .x2
  | 2 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 3 => .LUI .x4 (BitVec.ofNat 20 152)
  | 4 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 5 => .ADD .x4 .x28 .x4
  | 6 => .LD .x4 .x4 (BitVec.ofNat 12 104)
  | 7 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 8 => .ADD .x4 .x4 .x2
  | 9 => .LUI .x5 (BitVec.ofNat 20 69)
  | 10 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 11 => .MUL .x4 .x4 .x5
  | 12 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 13 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 14 => .ADD .x20 .x29 .x6
  | 15 => .ADD .x20 .x20 .x4
  | _ => .ADDI .x0 .x0 0#12

private def euABlk46 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADD .x18 .x29 .x7
  | 4 => .JAL .x1 (BitVec.ofNat 21 2087812)
  | 5 => .LUI .x2 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x2 .x28 .x2
  | 8 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 9 => .LUI .x4 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x4 .x28 .x4
  | 12 => .LD .x4 .x4 (BitVec.ofNat 12 112)
  | 13 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 14 => .ADD .x4 .x4 .x2
  | 15 => .LUI .x5 (BitVec.ofNat 20 69)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk47 : Nat → Instr
  | 0 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 1 => .MUL .x4 .x4 .x5
  | 2 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 3 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 4 => .ADD .x20 .x29 .x6
  | 5 => .ADD .x20 .x20 .x4
  | 6 => .LUI .x7 (BitVec.ofNat 20 17702)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 2816)
  | 8 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 9 => .ADDI .x7 .x7 (BitVec.ofNat 12 48)
  | 10 => .ADD .x18 .x29 .x7
  | 11 => .JAL .x1 (BitVec.ofNat 21 2087720)
  | 12 => .LUI .x2 (BitVec.ofNat 20 152)
  | 13 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 14 => .ADD .x2 .x28 .x2
  | 15 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | _ => .ADDI .x0 .x0 0#12

private def euABlk48 : Nat → Instr
  | 0 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 1 => .LUI .x31 (BitVec.ofNat 20 152)
  | 2 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 3 => .ADD .x31 .x28 .x31
  | 4 => .SD .x31 .x2 (BitVec.ofNat 12 96)
  | 5 => .JAL .x0 (BitVec.ofNat 21 2096144)
  | 6 => .LUI .x1 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x1 .x1 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x1 .x28 .x1
  | 9 => .LD .x1 .x1 (BitVec.ofNat 12 48)
  | 10 => .JALR .x0 .x1 (BitVec.ofNat 12 0)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp0 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk0 (k % 16)
  | 1 => euABlk1 (k % 16)
  | 2 => euABlk2 (k % 16)
  | 3 => euABlk3 (k % 16)
  | 4 => euABlk4 (k % 16)
  | 5 => euABlk5 (k % 16)
  | 6 => euABlk6 (k % 16)
  | 7 => euABlk7 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp1 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk8 (k % 16)
  | 1 => euABlk9 (k % 16)
  | 2 => euABlk10 (k % 16)
  | 3 => euABlk11 (k % 16)
  | 4 => euABlk12 (k % 16)
  | 5 => euABlk13 (k % 16)
  | 6 => euABlk14 (k % 16)
  | 7 => euABlk15 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp2 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk16 (k % 16)
  | 1 => euABlk17 (k % 16)
  | 2 => euABlk18 (k % 16)
  | 3 => euABlk19 (k % 16)
  | 4 => euABlk20 (k % 16)
  | 5 => euABlk21 (k % 16)
  | 6 => euABlk22 (k % 16)
  | 7 => euABlk23 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp3 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk24 (k % 16)
  | 1 => euABlk25 (k % 16)
  | 2 => euABlk26 (k % 16)
  | 3 => euABlk27 (k % 16)
  | 4 => euABlk28 (k % 16)
  | 5 => euABlk29 (k % 16)
  | 6 => euABlk30 (k % 16)
  | 7 => euABlk31 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp4 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk32 (k % 16)
  | 1 => euABlk33 (k % 16)
  | 2 => euABlk34 (k % 16)
  | 3 => euABlk35 (k % 16)
  | 4 => euABlk36 (k % 16)
  | 5 => euABlk37 (k % 16)
  | 6 => euABlk38 (k % 16)
  | 7 => euABlk39 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp5 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk40 (k % 16)
  | 1 => euABlk41 (k % 16)
  | 2 => euABlk42 (k % 16)
  | 3 => euABlk43 (k % 16)
  | 4 => euABlk44 (k % 16)
  | 5 => euABlk45 (k % 16)
  | 6 => euABlk46 (k % 16)
  | 7 => euABlk47 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAGrp6 (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euABlk48 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private def euAInstr (k : Nat) : Instr :=
  match k / 128 with
  | 0 => euAGrp0 (k % 128)
  | 1 => euAGrp1 (k % 128)
  | 2 => euAGrp2 (k % 128)
  | 3 => euAGrp3 (k % 128)
  | 4 => euAGrp4 (k % 128)
  | 5 => euAGrp5 (k % 128)
  | 6 => euAGrp6 (k % 128)
  | _ => .ADDI .x0 .x0 0#12

private theorem euA_blkLen : blkEuclid128.length = 1587 := rfl

private theorem euA_slice_eq :
    (blkEuclid128.drop 0).take 779 = List.ofFn (fun i : Fin 779 => euAInstr i.1) := rfl

private theorem euA_code_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 4647 + k)
    (hk : k < 779) (op : Instr) (hop : euAInstr k = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  have hk2 : 0 + k < blkEuclid128.length := by rw [euA_blkLen]; omega
  refine w6_code_euclid128_at cfg idx (0 + k) (by omega) hk2 op ?_
  have hdrop := congrArg (fun l => l[k]?) euA_slice_eq
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_eq_getElem hk2,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn] at hdrop
  exact (Option.some.inj hdrop).trans hop

private theorem euA_code_slice (cfg : W6Config) (k len : Nat) (hlen : k + len ≤ 779)
    (ops : List Instr) (hops : List.ofFn (fun i : Fin len => euAInstr (k + i.1)) = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(4647 + k) + j]?).bind decodeInstruction = some (.base ops[j]) := by
  intro j hj
  subst hops
  have hj' : j < len := by simpa only [List.length_ofFn] using hj
  simpa only [List.getElem_ofFn] using
    euA_code_at cfg ((4647 + k) + j) (k + j) (by omega) (by omega) (euAInstr (k + j)) rfl

private def eu_ws64_0_5 : List Instr := [
  .LUI .x2 (BitVec.ofNat 20 17676),
  .ADDI .x2 .x2 (BitVec.ofNat 12 3712),
  .SLLI .x2 .x2 (BitVec.ofNat 6 12),
  .ADD .x2 .x29 .x2,
  .ADDI .x3 .x0 (BitVec.ofNat 12 0)]
private theorem eu_ws64_0_5_eq : List.ofFn (fun i : Fin 5 => euAInstr (0 + i.1)) = eu_ws64_0_5 := rfl

private def eu_ws64_9_4 : List Instr := [
  .LUI .x4 (BitVec.ofNat 20 256),
  .SLLI .x4 .x4 (BitVec.ofNat 6 12),
  .ADDI .x4 .x4 (BitVec.ofNat 12 4095),
  .AND .x5 .x10 .x4]
private theorem eu_ws64_9_4_eq : List.ofFn (fun i : Fin 4 => euAInstr (9 + i.1)) = eu_ws64_9_4 := rfl

private theorem cell_ptr_sub8_eq (cell : CellLayout64.Cell) (heap : Nat) :
    cell.pointer heap - 8 = cell.wordAddress heap 1 := by
  rw [← cell.word_header, Digit32MemorySplice.atOffset, cell.header_pointer, Cell.pointer]
  have hsum : heap + cell.offset + 16 = (heap + cell.offset + 8) + 8 := by omega
  rw [hsum, BitVec.ofNat_add, BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : Word) from rfl, add_sub_cancel_right]

private theorem cell_ptr_sub16_eq (cell : CellLayout64.Cell) (heap : Nat) :
    cell.pointer heap - 16 = cell.wordAddress heap 0 := by
  rw [← cell.word_header]; simp [Digit32MemorySplice.atOffset]

private theorem cell_ptr_d0_eq (cell : CellLayout64.Cell) (heap : Nat) :
    cell.pointer heap = cell.wordAddress heap 2 := by
  rw [← cell.word_digit heap 0, Digit32MemorySplice.atOffset, Nat.mul_zero, BitVec.add_zero]

private theorem cell_ptr_d1_eq (cell : CellLayout64.Cell) (heap : Nat) :
    cell.pointer heap + 8 = cell.wordAddress heap 3 := by
  rw [← cell.word_digit heap 1, Digit32MemorySplice.atOffset]; rfl

private theorem mem_setMem_eq_update (s : State) (addr val : Word) :
    (s.setMem addr val).mem = Function.update s.mem addr val := by
  funext a; unfold MachineState.setMem Function.update; simp [beq_iff_eq]

private theorem word_and_mask7_of_mod8 (w : Word) (h : w.toNat % 8 = 0) :
    w &&& ~~~7#64 = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and]
  by_cases hi : i < 3
  · have h0 : w.toNat.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_false_iff_not]
      interval_cases i <;> omega
    rw [h0, Bool.false_and]
  · by_cases hi64 : i < 64
    · have h1 : (~~~7#64 : Word).toNat.testBit i = true := by
        have hm : (~~~7#64 : Word).toNat = 2 ^ 64 - 8 := by decide
        rw [hm, Nat.testBit_eq_decide_div_mod_eq]; simp only [decide_eq_true_eq]
        have h8 : 8 ≤ 2 ^ i := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
        have hpow : 2 ^ i * 2 ^ (64 - i) = 2 ^ 64 := by rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
        have hpos_i : 0 < 2 ^ i := Nat.two_pow_pos i
        have hpos_r : 1 ≤ 2 ^ (64 - i) := Nat.one_le_pow _ _ (by decide)
        have hmul_sub : (2 ^ (64 - i) - 1) * 2 ^ i = 2 ^ 64 - 2 ^ i := by
          rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, hpow]
        have hdiv : (2 ^ 64 - 8) / 2 ^ i = 2 ^ (64 - i) - 1 := by
          apply Nat.div_eq_of_lt_le
          · rw [hmul_sub]; omega
          · rw [Nat.sub_add_cancel hpos_r, Nat.mul_comm, hpow]; omega
        rw [hdiv]
        have h2 : 2 ^ (64 - i) = 2 * 2 ^ (64 - i - 1) := by rw [← Nat.pow_succ']; congr 1; omega
        have hpos2 : 0 < 2 ^ (64 - i - 1) := Nat.two_pow_pos _
        omega
      rw [h1, Bool.and_true]
    · have h0 : w.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [h0, Bool.false_and]

/-- Tail canonicalization (`4664..4669`) of `fn_write_s64_to_wide0`: split out to keep kernel recursion shallow. -/
private theorem w6_ws64_tail_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s sH : State) (w retPC : Word)
    (hret_even : retPC &&& ~~~1#64 = retPC) (hx1 : s.getReg .x1 = retPC)
    (hw_ne_min : |w.toInt| < 2 ^ 63)
    (hsH_pc : sH.pc = pcAt 4664)
    (hsH_mem : sH.mem = Function.update (Function.update (Function.update s.mem ((wide 0).pointer (w6Heap cfg p k a b) - 8) (if w.toInt < 0 then 1#64 else 0#64)) ((wide 0).pointer (w6Heap cfg p k a b)) (BitVec.ofNat 64 (w.toInt.natAbs % 2 ^ 32))) ((wide 0).pointer (w6Heap cfg p k a b) + 8) (BitVec.ofNat 64 (w.toInt.natAbs / 2 ^ 32)))
    (hsH_2 : sH.getReg .x2 = (wide 0).pointer (w6Heap cfg p k a b))
    (hsH_5 : sH.getReg .x5 = BitVec.ofNat 64 (w.toInt.natAbs % 2 ^ 32))
    (hsH_6 : sH.getReg .x6 = BitVec.ofNat 64 (w.toInt.natAbs / 2 ^ 32))
    (hsH_7 : sH.getReg .x7 = 2#64)
    (hsH_keep : ∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sH.getReg r = s.getReg r) :
    let heap := w6Heap cfg p k a b
    let ptr := (wide 0).pointer heap
    let mag : Nat := w.toInt.natAbs
    let sgnW : Word := if w.toInt < 0 then 1#64 else 0#64
    let lo32 : Word := BitVec.ofNat 64 (mag % 2 ^ 32)
    let hi32 : Word := BitVec.ofNat 64 (mag / 2 ^ 32)
    let len : Nat := if hi32 ≠ 0#64 then 2 else 1
    let finalSgn : Word := if mag = 0 then 0#64 else sgnW
    ∃ sFin stT, Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sH sFin stT stT ∧ sFin.pc = retPC ∧
      sFin.mem = Function.update (Function.update (Function.update (Function.update s.mem (ptr - 8) finalSgn) ptr lo32) (ptr + 8) hi32) (ptr - 16) (BitVec.ofNat 64 len) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → sFin.getReg r = s.getReg r) ∧ stT ≤ 6 := by
  intro heap ptr mag sgnW lo32 hi32 len finalSgn
  let regs := some (w6ExtRegs cfg p k S a b)
  have hmag_lt : mag < 2 ^ 63 := by dsimp only [mag]; have := abs_lt.mp hw_ne_min; omega
  have hf := hs.layout_facts hkp hp
  have hsp : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have hw0_pl : (wide 0).placed := by change 0 < 4; decide
  have hports := hs.ext_ports hkp hp
  have hw_m8 : ptr - 8 = (wide 0).wordAddress heap 1 := cell_ptr_sub8_eq (wide 0) heap
  have hw_d0 : ptr = (wide 0).wordAddress heap 2 := cell_ptr_d0_eq (wide 0) heap
  have hw_d1 : ptr + 8 = (wide 0).wordAddress heap 3 := cell_ptr_d1_eq (wide 0) heap
  have hrw_m16 : ReadWrite (w6Image cfg) regs (ptr - 16) := by
    have h := hports.length (wide 0) hw0_pl; exact ⟨h.1, h.2.1, h.2.2⟩
  have hrw_m8 : ReadWrite (w6Image cfg) regs (ptr - 8) := by
    have h := hports.sign (wide 0) hw0_pl; exact ⟨h.1, h.2.1, h.2.2⟩
  have hm8_add : ptr + signExtend12 (BitVec.ofNat 12 4088) = ptr - 8 := by
    rw [show signExtend12 (BitVec.ofNat 12 4088) = -(8#64) by decide, ← BitVec.sub_eq_add_neg]; rfl
  have hm16_add : ptr + signExtend12 (BitVec.ofNat 12 4080) = ptr - 16 := by
    rw [show signExtend12 (BitVec.ofNat 12 4080) = -(16#64) by decide, ← BitVec.sub_eq_add_neg]; rfl
  have hne_pair : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      (wide 0).wordAddress heap i ≠ (wide 0).wordAddress heap j := fun i j hi hj hne h => by
    have hwc : 4 ≤ (wide 0).kind.capacity := by decide
    have h1 := (wide 0).word_nat heap hw0_pl hsp i (by omega)
    have h2 := (wide 0).word_nat heap hw0_pl hsp j (by omega)
    have hto := congrArg BitVec.toNat h; rw [h1, h2] at hto; omega
  have hne_m8_0 : ptr - 8 ≠ ptr := by
    rw [hw_m8, hw_d0]; exact hne_pair 1 2 (by decide) (by decide) (by decide)
  have hne_m8_1 : ptr - 8 ≠ ptr + 8 := by
    rw [hw_m8, hw_d1]; exact hne_pair 1 3 (by decide) (by decide) (by decide)
  by_cases hhi : hi32 ≠ 0#64
  · have hmag_ne : mag ≠ 0 := by intro hz; apply hhi; simp [hi32, hz]
    have hlen2 : len = 2 := if_pos hhi
    have hfs : finalSgn = sgnW := if_neg hmag_ne
    have cb := w6_step_bne_ne (regions := regs) (target := 4668) (by decide) .x6 .x0 _
      (euA_code_at cfg 4664 17 rfl (by decide) _ rfl) sH hsH_pc (by rw [hsH_6, getReg_x0]; exact hhi) (by decide)
    have csl := w6_step_sd (regions := regs) (by decide) .x2 .x7 _ (euA_code_at cfg 4668 21 rfl (by decide) _ rfl)
      (sH.setPC (pcAt 4668)) rfl (addr := ptr - 16) (val := 2#64)
      (by rw [getReg_setPC, hsH_2]; exact hm16_add) hrw_m16 (by rw [getReg_setPC]; exact hsH_7)
    have cret := w6_step_jalr_x0 (regions := regs) (by decide) .x1 (euA_code_at cfg 4669 22 rfl (by decide) _ rfl)
      (((sH.setPC (pcAt 4668)).setMem (ptr - 16) 2#64).setPC (pcAt 4669)) rfl
      (by rw [getReg_setPC, getReg_setMem, getReg_setPC, hsH_keep .x1 (Or.inl rfl), hx1]) hret_even
    refine ⟨_, 3, (cb.trans csl).trans cret, rfl, ?_, fun r hr => by
      rw [getReg_setPC, getReg_setPC, getReg_setMem, getReg_setPC]; exact hsH_keep r (Or.inr hr), by omega⟩
    rw [hlen2, hfs]; simp only [mem_setPC, mem_setMem_eq_update, hsH_mem]; rfl
  · push_neg at hhi
    have hlen1 : len = 1 := if_neg (not_not.mpr hhi)
    have cb1 := w6_step_bne_eq (regions := regs) (by decide) .x6 .x0 _
      (euA_code_at cfg 4664 17 rfl (by decide) _ rfl) sH hsH_pc (by rw [hsH_6, getReg_x0]; exact hhi)
    have cl1 := w6_step_addi (regions := regs) (by decide) .x7 .x0 _ (euA_code_at cfg 4665 18 rfl (by decide) _ rfl)
      (sH.setPC (pcAt 4665)) rfl (val := 1#64) (by rw [getReg_x0]; decide)
    let sI := (sH.setReg .x7 1#64).setPC (pcAt 4666)
    have c12 : Cps (w6Image cfg) regs sH sI 2 2 :=
      cps_finish (cb1.trans cl1) (by simp only [sI, setPC_setReg_comm, setPC_overwrite]) rfl rfl
    by_cases hlo : lo32 ≠ 0#64
    · have hmag_ne : mag ≠ 0 := by intro hz; apply hlo; simp [lo32, hz]
      have hfs : finalSgn = sgnW := if_neg hmag_ne
      have cb2 := w6_step_bne_ne (regions := regs) (target := 4668) (by decide) .x5 .x0 _
        (euA_code_at cfg 4666 19 rfl (by decide) _ rfl) sI rfl
        (by simp only [sI, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_5, getReg_x0]; exact hlo) (by decide)
      have csl := w6_step_sd (regions := regs) (by decide) .x2 .x7 _ (euA_code_at cfg 4668 21 rfl (by decide) _ rfl)
        (sI.setPC (pcAt 4668)) rfl (addr := ptr - 16) (val := 1#64)
        (by simp only [sI, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_2]; exact hm16_add)
        hrw_m16 (by simp only [sI, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      have cret := w6_step_jalr_x0 (regions := regs) (by decide) .x1 (euA_code_at cfg 4669 22 rfl (by decide) _ rfl)
        (((sI.setPC (pcAt 4668)).setMem (ptr - 16) 1#64).setPC (pcAt 4669)) rfl
        (by simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_keep .x1 (Or.inl rfl), hx1]) hret_even
      refine ⟨_, 5, ((c12.trans cb2).trans csl).trans cret, rfl, ?_, fun r hr => by
        rcases hr with rfl|rfl|rfl
        · simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsH_keep .x28 (Or.inr (Or.inl rfl))
        · simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsH_keep .x29 (Or.inr (Or.inr (Or.inl rfl)))
        · simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsH_keep .x30 (Or.inr (Or.inr (Or.inr rfl))), by decide⟩
      rw [hlen1, hfs]; simp only [sI, mem_setPC, mem_setReg_eq, mem_setMem_eq_update, hsH_mem]; rfl
    · push_neg at hlo
      have hmag0 : mag = 0 := by
        have h1 := congrArg BitVec.toNat hhi; have h2 := congrArg BitVec.toNat hlo
        simp only [hi32, lo32, BitVec.toNat_ofNat, BitVec.toNat_zero,
          Nat.mod_eq_of_lt (by omega : mag / 2 ^ 32 < 2 ^ 64),
          Nat.mod_eq_of_lt (by omega : mag % 2 ^ 32 < 2 ^ 64)] at h1 h2
        omega
      have hfs : finalSgn = 0#64 := if_pos hmag0
      have cb2 := w6_step_bne_eq (regions := regs) (by decide) .x5 .x0 _
        (euA_code_at cfg 4666 19 rfl (by decide) _ rfl) sI rfl
        (by simp only [sI, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_5, getReg_x0]; exact hlo)
      have cs0 := w6_step_sd (regions := regs) (by decide) .x2 .x0 _ (euA_code_at cfg 4667 20 rfl (by decide) _ rfl)
        (sI.setPC (pcAt 4667)) rfl (addr := ptr - 8) (val := 0#64)
        (by simp only [sI, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_2]; exact hm8_add)
        hrw_m8 (by rw [getReg_x0])
      have csl := w6_step_sd (regions := regs) (by decide) .x2 .x7 _ (euA_code_at cfg 4668 21 rfl (by decide) _ rfl)
        (((sI.setPC (pcAt 4667)).setMem (ptr - 8) 0#64).setPC (pcAt 4668)) rfl (addr := ptr - 16) (val := 1#64)
        (by simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_2]; exact hm16_add)
        hrw_m16 (by simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      have cret := w6_step_jalr_x0 (regions := regs) (by decide) .x1 (euA_code_at cfg 4669 22 rfl (by decide) _ rfl)
        (((((sI.setPC (pcAt 4667)).setMem (ptr - 8) 0#64).setPC (pcAt 4668)).setMem (ptr - 16) 1#64).setPC (pcAt 4669)) rfl
        (by simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsH_keep .x1 (Or.inl rfl), hx1]) hret_even
      refine ⟨_, 6, (((c12.trans cb2).trans cs0).trans csl).trans cret, rfl, ?_, fun r hr => by
        rcases hr with rfl|rfl|rfl
        · simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsH_keep .x28 (Or.inr (Or.inl rfl))
        · simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsH_keep .x29 (Or.inr (Or.inr (Or.inl rfl)))
        · simp only [sI, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsH_keep .x30 (Or.inr (Or.inr (Or.inr rfl))), by decide⟩
      rw [hlen1, hfs]; simp only [sI, mem_setPC, mem_setReg_eq, mem_setMem_eq_update, hsH_mem]
      funext a
      by_cases ha1 : a = ptr - 16
      · subst ha1; rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne ha1, Function.update_of_ne ha1]
        by_cases ha2 : a = ptr - 8
        · subst ha2
          rw [Function.update_self, Function.update_of_ne hne_m8_1, Function.update_of_ne hne_m8_0, Function.update_self]
        · rw [Function.update_of_ne ha2]
          by_cases ha3 : a = ptr + 8
          · subst ha3; rw [Function.update_self, Function.update_self]
          · rw [Function.update_of_ne ha3, Function.update_of_ne ha3]
            by_cases ha4 : a = ptr
            · subst ha4; rw [Function.update_self, Function.update_self]
            · rw [Function.update_of_ne ha4, Function.update_of_ne ha4, Function.update_of_ne ha2, Function.update_of_ne ha2]

private theorem ws64_st_le {a b : Nat} (ha : a ≤ 3) (hb : b ≤ 6) :
    (((((((5 + a) + 1) + 4) + 1) + 1) + 1) + 1) + b ≤ 23 := by omega

/-- Head (`4647..4655`) of `fn_write_s64_to_wide0`: sets `x2 = ptr`, `x3 = sgnW`, `x10 = mag`. -/
private theorem w6_ws64_head_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (w : Word)
    (hpc : s.pc = pcAt LBL_fn_write_s64_to_wide0)
    (hx10 : s.getReg .x10 = w) (hw_ne_min : |w.toInt| < 2 ^ 63)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b)) :
    let heap := w6Heap cfg p k a b
    let ptr := (wide 0).pointer heap
    let mag : Nat := w.toInt.natAbs
    let sgnW : Word := if w.toInt < 0 then 1#64 else 0#64
    ∃ sB stB,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s sB (5 + stB) (5 + stB) ∧
      sB.pc = pcAt 4655 ∧ sB.mem = s.mem ∧
      sB.getReg .x2 = ptr ∧ sB.getReg .x3 = sgnW ∧ sB.getReg .x10 = BitVec.ofNat 64 mag ∧
      (∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sB.getReg r = s.getReg r) ∧ stB ≤ 3 := by
  intro heap ptr mag sgnW
  let regs := some (w6ExtRegs cfg p k S a b)
  have cA0 := AluFast.w6_cps_alu_slice (regions := regs) eu_ws64_0_5 (by decide)
    (euA_code_slice cfg 0 5 (by decide) eu_ws64_0_5 eu_ws64_0_5_eq) (by decide) s hpc
  obtain ⟨sA, hsA_def⟩ : ∃ sA : State, sA = (AluFast.execAluList s eu_ws64_0_5).setPC (pcAt 4652) := ⟨_, rfl⟩
  have hlenA : eu_ws64_0_5.length = 5 := rfl
  have hcyA : AluFast.aluCycles eu_ws64_0_5 = 5 := rfl
  have cA : Cps (w6Image cfg) regs s sA 5 5 :=
    cps_finish cA0 (by rw [hsA_def, hlenA]) hlenA hcyA
  have hsA_pc : sA.pc = pcAt 4652 := by rw [hsA_def, pc_setPC]
  have hsA_mem : sA.mem = s.mem := by rw [hsA_def, mem_setPC, AluFast.mem_execAluList]
  have hsA_2 : sA.getReg .x2 = ptr := by
    rw [hsA_def]
    simp only [eu_ws64_0_5, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
    rw [show (BitVec.ofNat 6 12).toNat = 12 from rfl, hx29, wide0_const, ← BitVec.ofNat_add]
    dsimp only [ptr]; unfold Cell.pointer; rw [Nat.add_assoc]
  have hsA_3 : sA.getReg .x3 = 0#64 := by
    rw [hsA_def]
    simp only [eu_ws64_0_5, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; rfl
  have hsA_10 : sA.getReg .x10 = w := by
    rw [hsA_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x10 (by decide)]; exact hx10
  have hsA_keep : ∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sA.getReg r = s.getReg r := fun r hr => by
    rw [hsA_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)]
  have hmag_lt : mag < 2 ^ 63 := by dsimp only [mag]; have := abs_lt.mp hw_ne_min; omega
  by_cases hneg : w.toInt < 0
  · have hslt : BitVec.slt w 0#64 = true := by rw [BitVec.slt_iff_toInt_lt]; simpa using hneg
    have c0 := w6_step_bge_lt (regions := regs) (by decide) .x10 .x0 _
      (euA_code_at cfg 4652 5 rfl (by decide) _ rfl) sA hsA_pc (by rw [hsA_10, getReg_x0]; exact hslt)
    have c1 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
      (euA_code_at cfg 4653 6 rfl (by decide) _ rfl) (sA.setPC (pcAt 4653)) rfl (val := 1#64) (by rw [getReg_x0]; decide)
    have hsub_eq : 0#64 - w = BitVec.ofNat 64 mag := by
      apply BitVec.eq_of_toNat_eq
      have hwi := BitVec.toInt_eq_toNat_cond w
      rw [if_neg (by omega : ¬ 2 * w.toNat < 2 ^ 64)] at hwi
      have hwn : w.toNat = 2 ^ 64 - mag := by omega
      simp [BitVec.toNat_sub, hwn, Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64)]
      omega
    have c2 := w6_step_sub (regions := regs) (by decide) .x10 .x0 .x10
      (euA_code_at cfg 4654 7 rfl (by decide) _ rfl)
      (((sA.setPC (pcAt 4653)).setReg .x3 1#64).setPC (pcAt 4654)) rfl (val := BitVec.ofNat 64 mag)
      (by rw [getReg_x0, getReg_setPC, getReg_setReg_ne _ _ _ (by decide), getReg_setPC, hsA_10]; exact hsub_eq)
    let sB := ((sA.setReg .x3 1#64).setReg .x10 (BitVec.ofNat 64 mag)).setPC (pcAt 4655)
    have cB : Cps (w6Image cfg) regs sA sB 3 3 :=
      cps_finish ((c0.trans c1).trans c2) (by simp only [sB, setPC_setReg_comm, setPC_overwrite]) rfl rfl
    refine ⟨sB, 3, cA.trans cB, rfl, by simp only [sB, mem_setPC, mem_setReg_eq, hsA_mem],
      by simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsA_2],
      by simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, sgnW, if_pos hneg],
      by simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun r hr => by
        rcases hr with rfl|rfl|rfl|rfl
        · simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsA_keep .x1 (Or.inl rfl)
        · simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsA_keep .x28 (Or.inr (Or.inl rfl))
        · simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsA_keep .x29 (Or.inr (Or.inr (Or.inl rfl)))
        · simp only [sB, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hsA_keep .x30 (Or.inr (Or.inr (Or.inr rfl))),
      by decide⟩
  · have hslt : BitVec.slt w 0#64 = false := by rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; simpa using hneg
    have c0 := w6_step_bge_ge (regions := regs) (target := 4655) (by decide) .x10 .x0 _
      (euA_code_at cfg 4652 5 rfl (by decide) _ rfl) sA hsA_pc (by rw [hsA_10, getReg_x0]; exact hslt) (by decide)
    have hw_eq : w = BitVec.ofNat 64 mag := by
      apply BitVec.eq_of_toNat_eq
      have hwi := BitVec.toInt_eq_toNat_cond w
      have hlt2 : 2 * w.toNat < 2 ^ 64 := by by_contra hge; rw [if_neg hge] at hwi; omega
      rw [if_pos hlt2] at hwi
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64)]; omega
    refine ⟨sA.setPC (pcAt 4655), 1, cA.trans c0, rfl, by rw [mem_setPC]; exact hsA_mem,
      by rw [getReg_setPC]; exact hsA_2, by rw [getReg_setPC, hsA_3]; simp [sgnW, hneg],
      by rw [getReg_setPC, hsA_10]; exact hw_eq, fun r hr => by rw [getReg_setPC]; exact hsA_keep r hr, by omega⟩

/-- Middle (`4655..4664`) of `fn_write_s64_to_wide0`: writes `sgnW`, `lo32`, `hi32` and sets `x7 = 2`. -/
private theorem w6_ws64_mid_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s sB : State) (w : Word)
    (hw_ne_min : |w.toInt| < 2 ^ 63)
    (hsB_pc : sB.pc = pcAt 4655) (hsB_mem : sB.mem = s.mem)
    (hsB_2 : sB.getReg .x2 = (wide 0).pointer (w6Heap cfg p k a b))
    (hsB_3 : sB.getReg .x3 = if w.toInt < 0 then 1#64 else 0#64)
    (hsB_10 : sB.getReg .x10 = BitVec.ofNat 64 w.toInt.natAbs)
    (hsB_keep : ∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sB.getReg r = s.getReg r) :
    let heap := w6Heap cfg p k a b
    let ptr := (wide 0).pointer heap
    let mag : Nat := w.toInt.natAbs
    let sgnW : Word := if w.toInt < 0 then 1#64 else 0#64
    let lo32 : Word := BitVec.ofNat 64 (mag % 2 ^ 32)
    let hi32 : Word := BitVec.ofNat 64 (mag / 2 ^ 32)
    ∃ sH,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) sB sH 9 9 ∧
      sH.pc = pcAt 4664 ∧
      sH.mem = Function.update (Function.update (Function.update s.mem (ptr - 8) sgnW) ptr lo32) (ptr + 8) hi32 ∧
      sH.getReg .x2 = ptr ∧ sH.getReg .x5 = lo32 ∧ sH.getReg .x6 = hi32 ∧ sH.getReg .x7 = 2#64 ∧
      (∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sH.getReg r = s.getReg r) := by
  intro heap ptr mag sgnW lo32 hi32
  let regs := some (w6ExtRegs cfg p k S a b)
  have hmag_lt : mag < 2 ^ 63 := by dsimp only [mag]; have := abs_lt.mp hw_ne_min; omega
  have hw0_pl : (wide 0).placed := by change 0 < 4; decide
  have hports := hs.ext_ports hkp hp
  have hrw_m8 : ReadWrite (w6Image cfg) regs (ptr - 8) := by
    have h := hports.sign (wide 0) hw0_pl; exact ⟨h.1, h.2.1, h.2.2⟩
  have hrw_d0 : ReadWrite (w6Image cfg) regs ptr := by
    have h := hports.digit (wide 0) hw0_pl 0 (by decide)
    simpa [Digit32MemorySplice.atOffset] using
      (show ReadWrite (w6Image cfg) regs (Digit32MemorySplice.atOffset ptr 0) from ⟨h.1, h.2.1, h.2.2⟩)
  have hrw_d1 : ReadWrite (w6Image cfg) regs (ptr + 8) := by
    have h := hports.digit (wide 0) hw0_pl 1 (by decide)
    simpa [Digit32MemorySplice.atOffset] using
      (show ReadWrite (w6Image cfg) regs (Digit32MemorySplice.atOffset ptr 1) from ⟨h.1, h.2.1, h.2.2⟩)
  have hm8_add : ptr + signExtend12 (BitVec.ofNat 12 4088) = ptr - 8 := by
    rw [show signExtend12 (BitVec.ofNat 12 4088) = -(8#64) by decide, ← BitVec.sub_eq_add_neg]; rfl
  have cSgn := w6_step_sd (regions := regs) (by decide) .x2 .x3 _ (euA_code_at cfg 4655 8 rfl (by decide) _ rfl)
    sB hsB_pc (addr := ptr - 8) (val := sgnW) (by rw [hsB_2]; exact hm8_add) hrw_m8 hsB_3
  let sC := (sB.setMem (ptr - 8) sgnW).setPC (pcAt 4656)
  have cLoA0 := AluFast.w6_cps_alu_slice (regions := regs) eu_ws64_9_4 (by decide)
    (euA_code_slice cfg 9 4 (by decide) eu_ws64_9_4 eu_ws64_9_4_eq) (by decide) sC rfl
  obtain ⟨sD, hsD_def⟩ : ∃ sD : State, sD = (AluFast.execAluList sC eu_ws64_9_4).setPC (pcAt 4660) := ⟨_, rfl⟩
  have hlenD : eu_ws64_9_4.length = 4 := rfl
  have hcyD : AluFast.aluCycles eu_ws64_9_4 = 4 := rfl
  have cLoA : Cps (w6Image cfg) regs sC sD 4 4 :=
    cps_finish cLoA0 (by rw [hsD_def, hlenD]) hlenD hcyD
  have hsD_pc : sD.pc = pcAt 4660 := by rw [hsD_def, pc_setPC]
  have hsD_mem : sD.mem = Function.update s.mem (ptr - 8) sgnW := by
    rw [hsD_def, mem_setPC, AluFast.mem_execAluList]; simp only [sC, mem_setPC, mem_setMem_eq_update, hsB_mem]
  have hsD_5 : sD.getReg .x5 = lo32 := by
    rw [hsD_def]
    simp only [eu_ws64_9_4, getReg_setPC, AluFast.execAluList, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
    rw [show (BitVec.ofNat 6 12).toNat = 12 from rfl, mask32_const]
    have h10 : sC.getReg .x10 = BitVec.ofNat 64 mag := by simp only [sC, getReg_setPC, getReg_setMem]; exact hsB_10
    rw [h10]; apply BitVec.eq_of_toNat_eq
    have hand : (BitVec.ofNat 64 mag &&& BitVec.ofNat 64 0xffffffff).toNat = mag % 2 ^ 32 := by
      have : (BitVec.ofNat 64 0xffffffff : Word) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
      rw [this, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64), Nat.mod_eq_of_lt (by decide : 2 ^ 32 - 1 < 2 ^ 64),
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hand, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag % 2 ^ 32 < 2 ^ 64)]
  have hsD_2 : sD.getReg .x2 = ptr := by
    rw [hsD_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)]; simp only [sC, getReg_setPC, getReg_setMem]; exact hsB_2
  have hsD_10 : sD.getReg .x10 = BitVec.ofNat 64 mag := by
    rw [hsD_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x10 (by decide)]; simp only [sC, getReg_setPC, getReg_setMem]; exact hsB_10
  have hsD_keep : ∀ r, r = .x1 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → sD.getReg r = s.getReg r := fun r hr => by
    rw [hsD_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl|rfl <;> decide)]
    simp only [sC, getReg_setPC, getReg_setMem]; exact hsB_keep r hr
  have cSd0 := w6_step_sd (regions := regs) (by decide) .x2 .x5 _ (euA_code_at cfg 4660 13 rfl (by decide) _ rfl)
    sD hsD_pc (addr := ptr) (val := lo32) (by rw [hsD_2, signExtend12_ofNat_small (v := 0) (by decide), BitVec.add_zero]) hrw_d0 hsD_5
  let sE := (sD.setMem ptr lo32).setPC (pcAt 4661)
  have hhi_eq : BitVec.ofNat 64 mag >>> 32 = hi32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : mag < 2 ^ 64), Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega : mag / 2 ^ 32 < 2 ^ 64)]
  have cHi := w6_step_srli (regions := regs) (by decide) .x6 .x10 _ (euA_code_at cfg 4661 14 rfl (by decide) _ rfl)
    sE rfl (val := hi32) (by simp only [sE, getReg_setPC, getReg_setMem, hsD_10]; exact hhi_eq)
  let sF := (sE.setReg .x6 hi32).setPC (pcAt 4662)
  have cSd1 := w6_step_sd (regions := regs) (by decide) .x2 .x6 _ (euA_code_at cfg 4662 15 rfl (by decide) _ rfl)
    sF rfl (addr := ptr + 8) (val := hi32)
    (by simp only [sF, sE, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte, hsD_2, signExtend12_ofNat_small (v := 8) (by decide)]; rfl)
    hrw_d1 (by simp only [sF, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let sG := (sF.setMem (ptr + 8) hi32).setPC (pcAt 4663)
  have cL2 := w6_step_addi (regions := regs) (by decide) .x7 .x0 _ (euA_code_at cfg 4663 16 rfl (by decide) _ rfl)
    sG rfl (val := 2#64) (by rw [getReg_x0]; decide)
  let sH := (sG.setReg .x7 2#64).setPC (pcAt 4664)
  refine ⟨sH, (((((cSgn.trans cLoA).trans cSd0).trans cHi).trans cSd1).trans cL2), rfl,
    by simp only [sH, sG, sF, sE, mem_setPC, mem_setReg_eq, mem_setMem_eq_update, hsD_mem],
    by simp only [sH, sG, sF, sE, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte, hsD_2],
    by simp only [sH, sG, sF, sE, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte, hsD_5],
    by simp only [sH, sG, sF, sE, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte],
    by simp only [sH, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
    fun r hr => by
      rcases hr with rfl|rfl|rfl|rfl <;>
        (simp only [sH, sG, sF, sE, getReg_setPC, getReg_setReg_ite, getReg_setMem, reduceCtorEq, ↓reduceIte]; exact hsD_keep _ (by simp))⟩

/-- Low-level execution of `fn_write_s64_to_wide0` (`4647..4669`): pure CPS + exact memory updates. -/
private theorem w6_ws64_exec_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (w retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_write_s64_to_wide0)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = w) (hw_ne_min : |w.toInt| < 2 ^ 63)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b)) :
    let heap := w6Heap cfg p k a b
    let ptr := (wide 0).pointer heap
    let mag : Nat := w.toInt.natAbs
    let sgnW : Word := if w.toInt < 0 then 1#64 else 0#64
    let lo32 : Word := BitVec.ofNat 64 (mag % 2 ^ 32)
    let hi32 : Word := BitVec.ofNat 64 (mag / 2 ^ 32)
    let len : Nat := if hi32 ≠ 0#64 then 2 else 1
    let finalSgn : Word := if mag = 0 then 0#64 else sgnW
    ∃ sFin st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s sFin st cy ∧
      sFin.pc = retPC ∧
      sFin.mem = Function.update (Function.update (Function.update (Function.update s.mem (ptr - 8) finalSgn) ptr lo32) (ptr + 8) hi32) (ptr - 16) (BitVec.ofNat 64 len) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → sFin.getReg r = s.getReg r) ∧
      st ≤ 23 ∧ cy ≤ 23 := by
  intro heap ptr mag sgnW lo32 hi32 len finalSgn
  obtain ⟨sB, stB, cHead, hsB_pc, hsB_mem, hsB_2, hsB_3, hsB_10, hsB_keep, hstB⟩ :=
    w6_ws64_head_at hs hkp hp s w hpc hx10 hw_ne_min hx29
  obtain ⟨sH, cMid, hsH_pc, hsH_mem, hsH_2, hsH_5, hsH_6, hsH_7, hsH_keep⟩ :=
    w6_ws64_mid_at hs hkp hp s sB w hw_ne_min hsB_pc hsB_mem hsB_2 hsB_3 hsB_10 hsB_keep
  obtain ⟨sFin, stT, cTail, hsFin_pc, hsFin_mem, hsFin_keep, hstT⟩ :=
    w6_ws64_tail_at hs hkp hp s sH w retPC hret_even hx1 hw_ne_min hsH_pc hsH_mem hsH_2 hsH_5 hsH_6 hsH_7 hsH_keep
  exact ⟨sFin, _, _, (cHead.trans cMid).trans cTail, hsFin_pc, hsFin_mem, hsFin_keep, by omega, by omega⟩

/-- Canonical signed 64-bit write to `wide 0` (`4647..4669`). -/
theorem w6_write_s64_to_wide0_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (values : Heap) (w retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_write_s64_to_wide0)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = w) (hw_ne_min : |w.toInt| < 2 ^ 63)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) values) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = retPC ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign values (wide 0) w.toInt) ∧
      Digit32Cell.usedLength t ((wide 0).pointer (w6Heap cfg p k a b)) ≤ 2 ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ 23 ∧ cy ≤ 23 := by
  let heap := w6Heap cfg p k a b
  let ptr := (wide 0).pointer heap
  let mag : Nat := w.toInt.natAbs
  let sgnW : Word := if w.toInt < 0 then 1#64 else 0#64
  let lo32 : Word := BitVec.ofNat 64 (mag % 2 ^ 32)
  let hi32 : Word := BitVec.ofNat 64 (mag / 2 ^ 32)
  let len : Nat := if hi32 ≠ 0#64 then 2 else 1
  let finalSgn : Word := if mag = 0 then 0#64 else sgnW
  have hmag_lt : mag < 2 ^ 63 := by dsimp only [mag]; have := abs_lt.mp hw_ne_min; omega
  have hf := hs.layout_facts hkp hp
  have hsp : heap + scratchBytes ≤ 2 ^ 64 := hf.2.2.2.2
  have hw0_pl : (wide 0).placed := by change 0 < 4; decide
  have hw_m16 : ptr - 16 = (wide 0).wordAddress heap 0 := cell_ptr_sub16_eq (wide 0) heap
  have hw_m8 : ptr - 8 = (wide 0).wordAddress heap 1 := cell_ptr_sub8_eq (wide 0) heap
  have hw_d0 : ptr = (wide 0).wordAddress heap 2 := cell_ptr_d0_eq (wide 0) heap
  have hw_d1 : ptr + 8 = (wide 0).wordAddress heap 3 := cell_ptr_d1_eq (wide 0) heap
  obtain ⟨sFin, st, cy, cTot, hsFin_pc, hsFin_mem, hsFin_keep, hst, hcy⟩ :=
    w6_ws64_exec_at hs hkp hp s w retPC hpc hx1 hret_even hx10 hw_ne_min hx29
  have hmem_outside : ∀ addr, addr ≠ ptr - 16 → addr ≠ ptr - 8 → addr ≠ ptr → addr ≠ ptr + 8 →
      sFin.getMem addr = s.getMem addr := fun addr h1 h2 h3 h4 => by
    change sFin.mem addr = s.mem addr; rw [hsFin_mem]
    rw [Function.update_of_ne h1, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2]
  have hne_pair : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j →
      (wide 0).wordAddress heap i ≠ (wide 0).wordAddress heap j := fun i j hi hj hne h => by
    have hwc : 4 ≤ (wide 0).kind.capacity := by decide
    have h1 := (wide 0).word_nat heap hw0_pl hsp i (by omega)
    have h2 := (wide 0).word_nat heap hw0_pl hsp j (by omega)
    have hto := congrArg BitVec.toNat h; rw [h1, h2] at hto; omega
  have hm_m16 : sFin.getMem (ptr - 16) = BitVec.ofNat 64 len := by
    change sFin.mem (ptr - 16) = _; rw [hsFin_mem, Function.update_self]
  have hm_d1 : sFin.getMem (ptr + 8) = hi32 := by
    change sFin.mem (ptr + 8) = _; rw [hsFin_mem]
    have hne : ptr + 8 ≠ ptr - 16 := by rw [hw_d1, hw_m16]; exact hne_pair 3 0 (by decide) (by decide) (by decide)
    rw [Function.update_of_ne hne, Function.update_self]
  have hm_d0 : sFin.getMem ptr = lo32 := by
    change sFin.mem ptr = _; rw [hsFin_mem]
    have hne1 : ptr ≠ ptr - 16 := by rw [hw_m16, hw_d0]; exact hne_pair 2 0 (by decide) (by decide) (by decide)
    have hne2 : ptr ≠ ptr + 8 := by rw [hw_d1, hw_d0]; exact hne_pair 2 3 (by decide) (by decide) (by decide)
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_self]
  have hm_m8 : sFin.getMem (ptr - 8) = finalSgn := by
    change sFin.mem (ptr - 8) = _; rw [hsFin_mem]
    have hne1 : ptr - 8 ≠ ptr - 16 := by rw [hw_m8, hw_m16]; exact hne_pair 1 0 (by decide) (by decide) (by decide)
    have hne2 : ptr - 8 ≠ ptr + 8 := by rw [hw_m8, hw_d1]; exact hne_pair 1 3 (by decide) (by decide) (by decide)
    have hne3 : ptr - 8 ≠ ptr := by rw [hw_m8, hw_d0]; exact hne_pair 1 2 (by decide) (by decide) (by decide)
    rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3, Function.update_self]
  have hused : Digit32Cell.usedLength sFin ptr = len := by
    unfold Digit32Cell.usedLength; rw [hm_m16, BitVec.toNat_ofNat]
    have hlen_le : len ≤ 2 := by dsimp only [len]; split_ifs <;> omega
    exact Nat.mod_eq_of_lt (by omega)
  have hreal_fin : Realizes sFin heap (CellHeap64.assign values (wide 0) w.toInt) := by
    intro cell hpl
    by_cases heq : cell = wide 0
    · subst heq
      simp only [CellHeap64.assign, ite_true]
      have hlen_pos : 0 < len := by dsimp only [len]; split_ifs <;> omega
      have hlen_le : len ≤ 2 := by dsimp only [len]; split_ifs <;> omega
      have hwords : Digit32Cell.words sFin ptr = if hi32 ≠ 0#64 then [lo32, hi32] else [lo32] := by
        unfold Digit32Cell.words; rw [hused]
        dsimp only [len]; split_ifs with hhi
        · change sFin.getMem ptr :: sFin.getMem (ptr + 8) :: [] = [lo32, hi32]; rw [hm_d0, hm_d1]
        · change sFin.getMem ptr :: [] = [lo32]; rw [hm_d0]
      have hlo_lt : lo32.toNat < 2 ^ 32 := by
        simp only [lo32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag % 2 ^ 32 < 2 ^ 64)]; omega
      have hhi_lt : hi32.toNat < 2 ^ 32 := by
        simp only [hi32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag / 2 ^ 32 < 2 ^ 64)]; omega
      have hval_mag : Digit32.value (Digit32Cell.words sFin ptr) = mag := by
        rw [hwords]; split_ifs with hhi
        · simp only [Digit32.value, Digit32.base, Nat.mul_zero, Nat.add_zero]
          simp only [lo32, hi32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mag % 2 ^ 32 < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : mag / 2 ^ 32 < 2 ^ 64)]; omega
        · push_neg at hhi
          have hhi0 : mag / 2 ^ 32 = 0 := by
            have := congrArg BitVec.toNat hhi
            simpa only [hi32, BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : mag / 2 ^ 32 < 2 ^ 64)] using this
          simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, lo32, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : mag % 2 ^ 32 < 2 ^ 64)]; omega
      refine ⟨⟨by rw [hused]; exact hlen_pos, by rw [hused]; exact hlen_le.trans (by decide), ?_, ?_, ?_⟩, ?_⟩
      · intro d hd; rw [hwords] at hd; split_ifs at hd <;> simp at hd <;> rcases hd with rfl | rfl <;> assumption
      · rw [hwords]; split_ifs with hhi
        · exact Or.inr ⟨by simp, by simp [hhi]⟩
        · by_cases hlo : lo32 = 0#64
          · exact Or.inl (by simp [hlo])
          · exact Or.inr ⟨by simp, by simp [hlo]⟩
      · rw [hm_m8]; dsimp only [finalSgn, sgnW]; split_ifs <;> simp
      · unfold CellHeap64.value Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign
        rw [hval_mag, hm_m8]
        dsimp only [finalSgn, sgnW]
        by_cases hm0 : mag = 0
        · simp only [if_pos hm0]; simp; omega
        · simp only [if_neg hm0]
          by_cases hneg : w.toInt < 0
          · simp only [if_pos hneg]; simp; omega
          · simp only [if_neg hneg]; simp; omega
    · simp only [CellHeap64.assign, if_neg heq]
      have hdisj : ∀ idx, idx < cell.kind.capacity + 2 → ∀ j < 4,
          cell.wordAddress heap idx ≠ (wide 0).wordAddress heap j := fun idx hidx j hj => by
        intro heqw
        have hwc : 4 ≤ (wide 0).kind.capacity := by decide
        have h1 := cell.word_nat heap hpl hsp idx hidx
        have h2 := (wide 0).word_nat heap hw0_pl hsp j (by omega)
        have hto := congrArg BitVec.toNat heqw
        rw [h1, h2] at hto
        have hap := Cell.apart cell (wide 0) hpl hw0_pl heq
        unfold Cell.finish Kind.stride at hap; omega
      have hmem_c : ∀ idx, idx < cell.kind.capacity + 2 →
          sFin.getMem (cell.wordAddress heap idx) = s.getMem (cell.wordAddress heap idx) := fun idx hidx =>
        hmem_outside _ (by rw [hw_m16]; exact hdisj idx hidx 0 (by decide))
          (by rw [hw_m8]; exact hdisj idx hidx 1 (by decide))
          (by rw [hw_d0]; exact hdisj idx hidx 2 (by decide))
          (by rw [hw_d1]; exact hdisj idx hidx 3 (by decide))
      have hcell := hreal cell hpl
      have hlen_c : sFin.getMem (cell.pointer heap - 16) = s.getMem (cell.pointer heap - 16) := by
        have h0 : cell.pointer heap - 16 = cell.wordAddress heap 0 := by
          rw [← cell.word_header]; simp [Digit32MemorySplice.atOffset]
        rw [h0]; exact hmem_c 0 (by omega)
      have hsgn_c : sFin.getMem (cell.pointer heap - 8) = s.getMem (cell.pointer heap - 8) := by
        rw [cell_ptr_sub8_eq]; exact hmem_c 1 (by omega)
      have hused_c : Digit32Cell.usedLength sFin (cell.pointer heap) = Digit32Cell.usedLength s (cell.pointer heap) := by
        unfold Digit32Cell.usedLength; rw [hlen_c]
      have hsgn_b : Digit32Cell.sign sFin (cell.pointer heap) = Digit32Cell.sign s (cell.pointer heap) := by
        unfold Digit32Cell.sign; rw [hsgn_c]
      have hread_c : ∀ cnt bo, bo + cnt ≤ cell.kind.capacity →
          sFin.readWords (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) cnt =
          s.readWords (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) cnt := by
        intro cnt; induction cnt with
        | zero => intro _ _; rfl
        | succ cnt ih =>
          intro bo hle; unfold MachineState.readWords
          have hd : sFin.getMem (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) =
              s.getMem (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) := by
            have hw := cell.word_digit heap bo
            have h1 : cell.pointer heap + BitVec.ofNat 64 (8 * bo) = cell.wordAddress heap (bo + 2) := by
              simpa only [Digit32MemorySplice.atOffset, Nat.mul_comm 8 bo] using hw
            rw [h1]; exact hmem_c (bo + 2) (by omega)
          rw [hd]; congr 1
          have hnxt : cell.pointer heap + BitVec.ofNat 64 (8 * bo) + 8 = cell.pointer heap + BitVec.ofNat 64 (8 * (bo + 1)) := by
            rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
            have h8 : 8 * bo + 8 = 8 * (bo + 1) := by omega
            rw [h8]
          rw [hnxt]; exact ih (bo + 1) (by omega)
      have hws_c : Digit32Cell.words sFin (cell.pointer heap) = Digit32Cell.words s (cell.pointer heap) := by
        unfold Digit32Cell.words; rw [hused_c]
        have h0 : cell.pointer heap = cell.pointer heap + BitVec.ofNat 64 (8 * 0) := by simp
        conv_lhs => rw [h0]
        conv_rhs => rw [h0]
        exact hread_c _ 0 (by simpa using hcell.1.fits)
      refine ⟨⟨by rw [hused_c]; exact hcell.1.positive, by rw [hused_c]; exact hcell.1.fits,
        by rw [hws_c]; exact hcell.1.digits, by rw [hws_c]; exact hcell.1.canonical,
        by rw [hsgn_c]; exact hcell.1.signBit⟩,
        by unfold CellHeap64.value Digit32Cell.value; rw [hsgn_b, hws_c]; exact hcell.2⟩
  have hslot_ne : ∀ slot < 64, ∀ j < 4, slotAddress heap slot ≠ (wide 0).wordAddress heap j := fun slot hsl j hj h => by
    have hwc : 4 ≤ (wide 0).kind.capacity := by decide
    have hwo_ge : 512 ≤ (wide 0).offset := by decide
    have hsc_ge : 512 ≤ scratchBytes := by decide
    have h1 : (slotAddress heap slot).toNat = heap + 8 * slot := by
      unfold slotAddress; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have h2 := (wide 0).word_nat heap hw0_pl hsp j (by omega)
    have hto := congrArg BitVec.toNat h; rw [h1, h2] at hto; omega
  have hout_ne : ∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → ∀ j < 4,
      target ≠ (wide 0).wordAddress heap j := fun target hout j hj heq => by
    subst heq
    have hwc : 4 ≤ (wide 0).kind.capacity := by decide
    have hwo_mod : (wide 0).offset % 8 = 0 := by decide
    have hwo_fin : (wide 0).offset + 32 ≤ scratchBytes := by decide
    have hwd := (wide 0).word_nat heap hw0_pl hsp j (by omega)
    have hal : ((wide 0).wordAddress heap j).toNat % 8 = 0 := by
      have hh : heap % 8 = 0 := w6Heap_aligned cfg hs.cfg_valid.2.2.2.2.2.2.2.2.2.2.2.2.1 p k a b
      rw [hwd]; omega
    have hperm : (regionContains (w6TightRegs cfg p k a b).input ((wide 0).wordAddress heap j).toNat 8 ||
        regionContains (w6TightRegs cfg p k a b).output ((wide 0).wordAddress heap j).toNat 8 ||
        regionContains (w6TightRegs cfg p k a b).scratch ((wide 0).wordAddress heap j).toNat 8) = true := by
      simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq]
      right
      show w6Heap cfg p k a b ≤ ((wide 0).wordAddress heap j).toNat ∧
        ((wide 0).wordAddress heap j).toNat + 8 ≤ w6Heap cfg p k a b + scratchBytes
      rw [hwd]; change heap ≤ heap + (wide 0).offset + 8 * j ∧ heap + (wide 0).offset + 8 * j + 8 ≤ heap + scratchBytes; omega
    have hne := hout ((wide 0).wordAddress heap j).toNat 8 hperm (by decide) hal (by decide)
    apply hne
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact word_and_mask7_of_mod8 _ hal
  have hlen_le2 : len ≤ 2 := by dsimp only [len]; split_ifs <;> omega
  refine ⟨sFin, st, cy, cTot, hsFin_pc, hreal_fin, by rw [hused]; exact hlen_le2,
    fun slot hsl => hmem_outside _ (by rw [hw_m16]; exact hslot_ne slot hsl 0 (by decide))
      (by rw [hw_m8]; exact hslot_ne slot hsl 1 (by decide))
      (by rw [hw_d0]; exact hslot_ne slot hsl 2 (by decide))
      (by rw [hw_d1]; exact hslot_ne slot hsl 3 (by decide)),
    hsFin_keep,
    fun target hout => hmem_outside _ (by rw [hw_m16]; exact hout_ne target hout 0 (by decide))
      (by rw [hw_m8]; exact hout_ne target hout 1 (by decide))
      (by rw [hw_d0]; exact hout_ne target hout 2 (by decide))
      (by rw [hw_d1]; exact hout_ne target hout 3 (by decide)),
    hst, hcy⟩

/-! ## Section 1B: O(1) W6 Memory-Framing & Pointer-Arithmetic Helpers -/

theorem w6Addr_outside_tightRegions {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {off : Nat} (hoff : off + 8 ≤ W6_EXTRA_BYTES) :
    OutsideRegions (w6TightRegs cfg p k a b) (w6Addr (w6Heap cfg p k a b) off) := by
  have hf := hs.layout_facts hkp hp
  have hlt : w6Heap cfg p k a b + scratchBytes + off < 2 ^ 64 := by
    unfold w6TotalScratchBytes at *; omega
  apply w6TightRegs_outside_above
  unfold w6Addr W6_BASE_OFF
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]; omega

theorem w6Addr_ne_of_ne {heap off1 off2 : Nat}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (h1 : off1 + 8 ≤ W6_EXTRA_BYTES) (h2 : off2 + 8 ≤ W6_EXTRA_BYTES) (hne : off1 ≠ off2) :
    w6Addr heap off1 ≠ w6Addr heap off2 := by
  intro heq
  have hlt1 : heap + W6_BASE_OFF + off1 < 2 ^ 64 := by unfold W6_BASE_OFF w6TotalScratchBytes at *; omega
  have hlt2 : heap + W6_BASE_OFF + off2 < 2 ^ 64 := by unfold W6_BASE_OFF w6TotalScratchBytes at *; omega
  have hto := congrArg BitVec.toNat heq
  unfold w6Addr at hto
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hto
  omega

theorem w6Addr_ne_slot {heap off slot : Nat}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hsl : slot < 64) :
    slotAddress heap slot ≠ w6Addr heap off := by
  intro heq
  have hlt1 : heap + 8 * slot < 2 ^ 64 := by unfold w6TotalScratchBytes scratchBytes at *; omega
  have hlt2 : heap + W6_BASE_OFF + off < 2 ^ 64 := by unfold W6_BASE_OFF w6TotalScratchBytes at *; omega
  have hto := congrArg BitVec.toNat heq
  unfold slotAddress w6Addr at hto
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hto
  unfold W6_BASE_OFF scratchBytes at hto; omega

theorem w6Addr_ne_cell_word {heap off : Nat} {cell : Cell} {j : Nat}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (hoff : off + 8 ≤ W6_EXTRA_BYTES) (hpl : cell.placed) (hj : j < cell.kind.capacity + 2) :
    cell.wordAddress heap j ≠ w6Addr heap off := by
  intro heq
  have hsp0 : heap + scratchBytes ≤ 2 ^ 64 := by unfold w6TotalScratchBytes at hsp; omega
  have hwd := cell.word_nat heap hpl hsp0 j hj
  have hb := cell.bounds hpl
  have hlt2 : heap + W6_BASE_OFF + off < 2 ^ 64 := by unfold W6_BASE_OFF w6TotalScratchBytes at *; omega
  have hto := congrArg BitVec.toNat heq
  unfold w6Addr at hto
  rw [hwd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt2] at hto
  unfold W6_BASE_OFF at hto; unfold Cell.finish Kind.stride at hb; omega

theorem realizes_of_setMem_w6Addr {s : State} {heap off : Nat} {v : Word} {vals : Heap}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64) (hoff : off + 8 ≤ W6_EXTRA_BYTES)
    (hreal : Realizes s heap vals) :
    Realizes (s.setMem (w6Addr heap off) v) heap vals := by
  have hsp0 : heap + scratchBytes ≤ 2 ^ 64 := by unfold w6TotalScratchBytes at hsp; omega
  intro cell hpl
  have hcell := hreal cell hpl
  have hmem_c : ∀ idx < cell.kind.capacity + 2,
      (s.setMem (w6Addr heap off) v).getMem (cell.wordAddress heap idx) = s.getMem (cell.wordAddress heap idx) :=
    fun idx hidx => getMem_setMem_ne s (w6Addr heap off) (cell.wordAddress heap idx) v
      (w6Addr_ne_cell_word hsp hoff hpl hidx)
  have hlen_c : (s.setMem (w6Addr heap off) v).getMem (cell.pointer heap - 16) = s.getMem (cell.pointer heap - 16) := by
    have h0 : cell.pointer heap - 16 = cell.wordAddress heap 0 := by
      rw [← cell.word_header]; simp [Digit32MemorySplice.atOffset]
    rw [h0]; exact hmem_c 0 (by omega)
  have hsgn_c : (s.setMem (w6Addr heap off) v).getMem (cell.pointer heap - 8) = s.getMem (cell.pointer heap - 8) := by
    rw [cell_ptr_sub8_eq]; exact hmem_c 1 (by omega)
  have hused_c : Digit32Cell.usedLength (s.setMem (w6Addr heap off) v) (cell.pointer heap) =
      Digit32Cell.usedLength s (cell.pointer heap) := by unfold Digit32Cell.usedLength; rw [hlen_c]
  have hsgn_b : Digit32Cell.sign (s.setMem (w6Addr heap off) v) (cell.pointer heap) =
      Digit32Cell.sign s (cell.pointer heap) := by unfold Digit32Cell.sign; rw [hsgn_c]
  have hread_c : ∀ cnt bo, bo + cnt ≤ cell.kind.capacity →
      (s.setMem (w6Addr heap off) v).readWords (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) cnt =
      s.readWords (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) cnt := by
    intro cnt; induction cnt with
    | zero => intro _ _; rfl
    | succ cnt ih =>
      intro bo hle; unfold MachineState.readWords
      have hd : (s.setMem (w6Addr heap off) v).getMem (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) =
          s.getMem (cell.pointer heap + BitVec.ofNat 64 (8 * bo)) := by
        have hw := cell.word_digit heap bo
        have h1 : cell.pointer heap + BitVec.ofNat 64 (8 * bo) = cell.wordAddress heap (bo + 2) := by
          simpa only [Digit32MemorySplice.atOffset, Nat.mul_comm 8 bo] using hw
        rw [h1]; exact hmem_c (bo + 2) (by omega)
      rw [hd]; congr 1
      have hnxt : cell.pointer heap + BitVec.ofNat 64 (8 * bo) + 8 = cell.pointer heap + BitVec.ofNat 64 (8 * (bo + 1)) := by
        rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 * bo + 8 = 8 * (bo + 1) by omega]
      rw [hnxt]; exact ih (bo + 1) (by omega)
  have hws_c : Digit32Cell.words (s.setMem (w6Addr heap off) v) (cell.pointer heap) =
      Digit32Cell.words s (cell.pointer heap) := by
    unfold Digit32Cell.words; rw [hused_c]
    have h0 : cell.pointer heap = cell.pointer heap + BitVec.ofNat 64 (8 * 0) := by simp
    conv_lhs => rw [h0]
    conv_rhs => rw [h0]
    exact hread_c _ 0 (by simpa using hcell.1.fits)
  refine ⟨⟨by rw [hused_c]; exact hcell.1.positive, by rw [hused_c]; exact hcell.1.fits,
    by rw [hws_c]; exact hcell.1.digits, by rw [hws_c]; exact hcell.1.canonical,
    by rw [hsgn_c]; exact hcell.1.signBit⟩,
    by unfold CellHeap64.value Digit32Cell.value; rw [hsgn_b, hws_c]; exact hcell.2⟩

theorem controlFrame_of_setMem_w6Addr {s : State} {heap off : Nat} {v : Word}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64) (hoff : off + 8 ≤ W6_EXTRA_BYTES) :
    ControlFrame s (s.setMem (w6Addr heap off) v) heap :=
  fun slot hsl => getMem_setMem_ne s (w6Addr heap off) (slotAddress heap slot) v
    (w6Addr_ne_slot hsp hoff hsl)

private theorem digit32_value_lt_pow (ws : List Word) (hd : ∀ w ∈ ws, w.toNat < Digit32.base) :
    Digit32.value ws < (2 : Nat) ^ (32 * ws.length) := by
  induction ws with
  | nil => simp [Digit32.value]
  | cons w rest ih =>
    simp only [Digit32.value, List.length_cons]
    have hw : w.toNat < 2 ^ 32 := hd w (List.mem_cons_self ..)
    have hr := ih (fun x hx => hd x (List.mem_cons_of_mem _ hx))
    have hmul : 32 * (rest.length + 1) = 32 + 32 * rest.length := by omega
    rw [hmul, Nat.pow_add, Digit32.base]
    have hstep : w.toNat + 2 ^ 32 * Digit32.value rest ≤ (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ (32 * rest.length) - 1) := by
      have h1 : Digit32.value rest ≤ 2 ^ (32 * rest.length) - 1 := Nat.le_sub_one_of_lt hr
      have h2 := Nat.mul_le_mul_left (2 ^ 32) h1
      omega
    have hpos : 1 ≤ 2 ^ (32 * rest.length) := Nat.one_le_pow _ _ (by decide)
    have heq : (2 ^ 32 - 1) + 2 ^ 32 * (2 ^ (32 * rest.length) - 1) + 1 = 2 ^ 32 * 2 ^ (32 * rest.length) := by
      have hmul_sub := Nat.mul_sub_left_distrib (2 ^ 32) (2 ^ (32 * rest.length)) 1
      rw [Nat.mul_one] at hmul_sub
      have hge : 2 ^ 32 ≤ 2 ^ 32 * 2 ^ (32 * rest.length) := Nat.le_mul_of_pos_right _ hpos
      omega
    omega

theorem eu_abs_lt_of_realizes {s : State} {heap : Nat} {vals : Heap} {cell : Cell}
    (hreal : Realizes s heap vals) (hpl : cell.placed) :
    |vals cell| < (2 : Int) ^ (32 * cell.kind.capacity) := by
  have hcell := hreal cell hpl
  have hv_lt := digit32_value_lt_pow (Digit32Cell.words s (cell.pointer heap)) hcell.1.digits
  have hlen : (Digit32Cell.words s (cell.pointer heap)).length = Digit32Cell.usedLength s (cell.pointer heap) := by
    unfold Digit32Cell.words; exact LimbMemory.readWords_length _ _ _
  have hpow_le : (2 : Nat) ^ (32 * (Digit32Cell.words s (cell.pointer heap)).length) ≤
      (2 : Nat) ^ (32 * cell.kind.capacity) :=
    Nat.pow_le_pow_right (by decide) (by rw [hlen]; have := hcell.1.fits; omega)
  have hnat : Digit32.value (Digit32Cell.words s (cell.pointer heap)) < (2 : Nat) ^ (32 * cell.kind.capacity) :=
    lt_of_lt_of_le hv_lt hpow_le
  have habs_eq : |vals cell| = (Digit32.value (Digit32Cell.words s (cell.pointer heap)) : Int) := by
    rw [← hcell.2]; unfold CellHeap64.value Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign s (cell.pointer heap) <;> simp
  rw [habs_eq]; exact_mod_cast hnat

theorem eu_ptr_basis_bv (heap r c : Nat) (hr : r < 1024) (hc : c < 1024) :
    (BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.basis.base + 16)) +
      (((BitVec.ofNat 64 r <<< 10) + BitVec.ofNat 64 c) * BitVec.ofNat 64 168) =
      (CellStaging64.basis r c).pointer heap := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 10 = BitVec.ofNat 64 1024 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add (n := 64) (r * 1024) c, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Cell.pointer CellStaging64.basis Cell.offset
  apply congrArg (BitVec.ofNat 64)
  change heap + (Kind.basis.base + 16) + (r * 1024 + c) * 168 =
    heap + (Kind.basis.base + Kind.basis.stride * (1024 * r + c)) + 16
  have : Kind.basis.stride = 168 := by decide
  rw [this]; omega

theorem eu_ptr_nu_bv (heap r c : Nat) (hr : r < 1024) (hc : c < 1024) :
    (BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.nu.base + 16)) +
      (((BitVec.ofNat 64 r <<< 10) + BitVec.ofNat 64 c) * BitVec.ofNat 64 Kind.determinant.stride) =
      (CellStaging64.nu r c).pointer heap := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, show BitVec.twoPow 64 10 = BitVec.ofNat 64 1024 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add (n := 64) (r * 1024) c, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Cell.pointer CellStaging64.nu Cell.offset
  apply congrArg (BitVec.ofNat 64)
  change heap + (Kind.nu.base + 16) + (r * 1024 + c) * Kind.determinant.stride =
    heap + (Kind.nu.base + Kind.nu.stride * (1024 * r + c)) + 16
  have h1 : Kind.nu.stride = Kind.determinant.stride := by decide
  rw [h1, Nat.mul_comm (r * 1024 + c) _, Nat.mul_comm r 1024]; omega

theorem eu_ptr_det_bv (heap j : Nat) :
    (BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.determinant.base + 16)) +
      ((BitVec.ofNat 64 j + BitVec.ofNat 64 1) * BitVec.ofNat 64 Kind.determinant.stride) =
      (CellReduction64.determinant (j + 1)).pointer heap := by
  rw [← BitVec.ofNat_add (n := 64) j 1, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Cell.pointer CellReduction64.determinant Cell.offset
  apply congrArg (BitVec.ofNat 64); dsimp only; rw [Nat.mul_comm (j + 1) Kind.determinant.stride]; omega

theorem eu_ptr_act_basis_bv (heap c : Nat) :
    (BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.activeBasis.base + 16)) +
      (BitVec.ofNat 64 c * BitVec.ofNat 64 Kind.activeBasis.stride) =
      (CellStaging64.activeBasis c).pointer heap := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Cell.pointer CellStaging64.activeBasis Cell.offset
  apply congrArg (BitVec.ofNat 64); dsimp only; rw [Nat.mul_comm c Kind.activeBasis.stride]; omega

theorem eu_ptr_act_nu_bv (heap j : Nat) :
    (BitVec.ofNat 64 heap + BitVec.ofNat 64 (Kind.activeNu.base + 16)) +
      (BitVec.ofNat 64 j * BitVec.ofNat 64 Kind.activeNu.stride) =
      (CellStaging64.activeNu j).pointer heap := by
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Cell.pointer CellStaging64.activeNu Cell.offset
  apply congrArg (BitVec.ofNat 64); dsimp only; rw [Nat.mul_comm j Kind.activeNu.stride]; omega

theorem eu_ptr_wide_bv (heap k : Nat) :
    BitVec.ofNat 64 heap + BitVec.ofNat 64 ((CellReduction64.wide k).offset + 16) =
      (CellReduction64.wide k).pointer heap := by
  rw [← BitVec.ofNat_add]; unfold Cell.pointer; apply congrArg (BitVec.ofNat 64); omega

theorem eu_ptr_quot_bv (heap : Nat) :
    BitVec.ofNat 64 heap + BitVec.ofNat 64 (CellReduction64.quotient.offset + 16) =
      CellReduction64.quotient.pointer heap := by
  rw [← BitVec.ofNat_add]; unfold Cell.pointer; apply congrArg (BitVec.ofNat 64); omega

/-! ## Section 2: `w6_bezout_64_at` (`LBL_fn_bezout_64 = 4670`) -/

private theorem rv64_rem_nat (u v : Nat) (hu : u < 2 ^ 62) (hv1 : 0 < v) (hv2 : v < 2 ^ 62) :
    rv64_rem (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) = BitVec.ofNat 64 (u % v) := by
  have hv_ne : BitVec.ofNat 64 v ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)] at this; omega
  have hu_int : (BitVec.ofNat 64 u).toInt = (u : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hv_int : (BitVec.ofNat 64 v).toInt = (v : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hmod_lt : u % v < 2 ^ 62 := lt_trans (Nat.mod_lt u hv1) hv2
  apply BitVec.eq_of_toInt_eq
  rw [show rv64_rem (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) = BitVec.srem (BitVec.ofNat 64 u) (BitVec.ofNat 64 v) by
    unfold rv64_rem; simp [beq_iff_eq, hv_ne]]
  rw [BitVec.toInt_srem, hu_int, hv_int, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rfl

private theorem rv64_div_exact_int (a : Word) (g : Nat) (ha : |a.toInt| < 2 ^ 62)
    (hg1 : 0 < g) (hg2 : g < 2 ^ 62) (hdvd : (g : Int) ∣ a.toInt) :
    (rv64_div a (BitVec.ofNat 64 g)).toInt = a.toInt / (g : Int) ∧
      (g : Int) * (rv64_div a (BitVec.ofNat 64 g)).toInt = a.toInt := by
  rcases hdvd with ⟨q, hq⟩
  have hg_ne : BitVec.ofNat 64 g ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : g < 2 ^ 64)] at this; omega
  have hg_int : (BitVec.ofNat 64 g).toInt = (g : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  have hq_abs : |q| < 2 ^ 62 := by
    have ha_b := abs_lt.mp ha
    have hmul : |(g : Int) * q| < 2 ^ 62 := by rw [← hq]; exact ha
    rw [abs_mul, abs_of_pos (by omega : (0 : Int) < (g : Int))] at hmul
    have h1 : (1 : Int) ≤ (g : Int) := by omega
    have hq_nn := abs_nonneg q
    nlinarith only [hmul, h1, hq_nn]
  have htdiv : a.toInt.tdiv (g : Int) = q := by
    rw [hq, Int.mul_comm, Int.mul_tdiv_cancel _ (by omega : (g : Int) ≠ 0)]
  have hed : a.toInt / (g : Int) = q := by
    rw [hq, Int.mul_ediv_cancel_left _ (by omega : (g : Int) ≠ 0)]
  have hdiv_eq : (rv64_div a (BitVec.ofNat 64 g)).toInt = q := by
    rw [show rv64_div a (BitVec.ofNat 64 g) = BitVec.sdiv a (BitVec.ofNat 64 g) by
      unfold rv64_div; simp [beq_iff_eq, hg_ne]]
    rw [BitVec.toInt_sdiv, hg_int, htdiv]
    have := abs_lt.mp hq_abs
    exact Int.bmod_eq_of_le_mul_two (by omega) (by omega)
  exact ⟨by rw [hdiv_eq, hed], by rw [hdiv_eq, ← hq]⟩

private theorem rv64_rem_eq_zero_iff (a : Word) (b : Nat) (hb1 : 0 < b) (hb2 : b < 2 ^ 62) :
    rv64_rem a (BitVec.ofNat 64 b) = 0#64 ↔ (b : Int) ∣ a.toInt := by
  have hb_ne : BitVec.ofNat 64 b ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)] at this; omega
  have hb_int : (BitVec.ofNat 64 b).toInt = (b : Int) := by
    rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
  rw [show rv64_rem a (BitVec.ofNat 64 b) = BitVec.srem a (BitVec.ofNat 64 b) by
    unfold rv64_rem; simp [beq_iff_eq, hb_ne]]
  constructor
  · intro h0
    have hi : (BitVec.srem a (BitVec.ofNat 64 b)).toInt = 0 := by rw [h0]; rfl
    rw [BitVec.toInt_srem, hb_int] at hi
    exact Int.dvd_of_tmod_eq_zero hi
  · intro ⟨q, hq⟩
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_srem, hb_int, BitVec.toInt_zero, hq]
    exact Int.tmod_eq_zero_of_dvd (dvd_mul_right _ _)

private theorem exists_bezout_d (α : Int) (β : Nat) (hβ : 1 < β) (hcop : Nat.Coprime α.natAbs β) :
    ∃ d0 : Nat, 1 ≤ d0 ∧ d0 < β ∧ (β : Int) ∣ (α * (d0 : Int) - 1) := by
  have hgcd : Int.gcd α (β : Int) = 1 := by
    unfold Int.gcd; simpa using hcop
  have hbez := Int.gcd_eq_gcd_ab α (β : Int)
  rw [hgcd] at hbez
  let r : Int := Int.gcdA α (β : Int) % (β : Int)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr_lt : r < (β : Int) := Int.emod_lt_of_pos _ (by omega)
  let d0 : Nat := r.toNat
  have hd0_int : (d0 : Int) = r := Int.toNat_of_nonneg hr_nn
  have hdvd : (β : Int) ∣ (α * (d0 : Int) - 1) := by
    have hdm := Int.mul_ediv_add_emod (Int.gcdA α (β : Int)) (β : Int)
    refine ⟨-(α * (Int.gcdA α (β : Int) / (β : Int)) + Int.gcdB α (β : Int)), ?_⟩
    have : (d0 : Int) = Int.gcdA α (β : Int) - (β : Int) * (Int.gcdA α (β : Int) / (β : Int)) := by omega
    rw [this]
    have hring : α * (Int.gcdA α (β : Int) - (β : Int) * (Int.gcdA α (β : Int) / (β : Int))) - 1 =
        (α * Int.gcdA α (β : Int) + (β : Int) * Int.gcdB α (β : Int) - 1) +
        (β : Int) * -(α * (Int.gcdA α (β : Int) / (β : Int)) + Int.gcdB α (β : Int)) := by ring
    push_cast at hbez; linarith only [hring, hbez]
  have hd0_ne0 : d0 ≠ 0 := by
    intro h0; rw [h0] at hdvd; simp only [Nat.cast_zero, mul_zero, zero_sub] at hdvd
    rcases hdvd with ⟨k, hk⟩
    have : (β : Int) * (-k) = 1 := by linarith
    have habs := congrArg Int.natAbs this
    rw [Int.natAbs_mul] at habs
    have h1 : β ∣ 1 := ⟨(-k).natAbs, by simpa using habs.symm⟩
    have := Nat.le_of_dvd (by decide) h1; omega
  exact ⟨d0, by omega, by omega, hdvd⟩

private def eu_bz_gcd_body : List Instr := [
  .REM .x4 .x2 .x3,
  .ADDI .x2 .x3 (BitVec.ofNat 12 0),
  .ADDI .x3 .x4 (BitVec.ofNat 12 0)]
private theorem eu_bz_gcd_body_eq : List.ofFn (fun i : Fin 3 => euAInstr (28 + i.1)) = eu_bz_gcd_body := rfl

private theorem bz_gcd_loop_at {cfg : W6Config} {regs : Option MemoryRegions}
    (u v : Nat) (hu : u < 2 ^ 62) (hv : v < 2 ^ 62) (hpos : 0 < u ∨ 0 < v)
    (s : State) (hpc : s.pc = pcAt 4674)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 u) (hx3 : s.getReg .x3 = BitVec.ofNat 64 v) :
    ∃ t st cy,
      Cps (w6Image cfg) regs s t st cy ∧
      t.pc = pcAt 4679 ∧
      t.mem = s.mem ∧
      t.getReg .x2 = BitVec.ofNat 64 (Nat.gcd u v) ∧
      t.getReg .x3 = 0#64 ∧
      (∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → t.getReg r = s.getReg r) ∧
      st ≤ 5 * v + 1 ∧ cy ≤ 8 * v + 1 := by
  induction v using Nat.strong_induction_on generalizing u s with
  | ind v ih =>
    by_cases hv0 : v = 0
    · subst hv0
      have cBr := w6_step_beq_eq (regions := regs) (by decide) .x3 .x0 _
        (euA_code_at cfg 4674 27 rfl (by decide) _ rfl) s hpc
        (by rw [hx3, getReg_x0]) (by decide : pcAt 4674 + signExtend13 (BitVec.ofNat 13 20) = pcAt 4679)
      exact ⟨s.setPC (pcAt 4679), 1, 1, cBr, rfl, rfl,
        by rw [getReg_setPC, hx2, Nat.gcd_zero_right],
        by rw [getReg_setPC, hx3],
        fun r _ _ _ => getReg_setPC s (pcAt 4679) r, by omega, by omega⟩
    · have hv_pos : 0 < v := Nat.pos_of_ne_zero hv0
      have hv_ne0 : BitVec.ofNat 64 v ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega : v < 2 ^ 64)] at this; omega
      have cBr := w6_step_beq_ne (regions := regs) (by decide) .x3 .x0 _
        (euA_code_at cfg 4674 27 rfl (by decide) _ rfl) s hpc
        (by rw [hx3, getReg_x0]; exact hv_ne0)
      have cBody := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4675)
        eu_bz_gcd_body (by decide)
        (euA_code_slice cfg 28 3 (by decide) _ eu_bz_gcd_body_eq) (by decide)
        (s.setPC (pcAt 4675)) rfl
      let s1 := (AluFast.execAluList (s.setPC (pcAt 4675)) eu_bz_gcd_body).setPC (pcAt 4678)
      have cJ := w6_step_jal_x0 (regions := regs) (by decide) _
        (euA_code_at cfg 4678 31 rfl (by decide) _ rfl) s1 rfl
        (by decide : pcAt 4678 + signExtend21 (BitVec.ofNat 21 2097136) = pcAt 4674)
      have hs1_x2 : s1.getReg .x2 = BitVec.ofNat 64 v := by
        simp only [s1, eu_bz_gcd_body, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
          AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
          BitVec.add_zero, hx3]
      have hs1_x3 : s1.getReg .x3 = BitVec.ofNat 64 (u % v) := by
        simp only [s1, eu_bz_gcd_body, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
          AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
          BitVec.add_zero, hx2, hx3]
        exact rv64_rem_nat u v hu hv_pos hv
      have hs1_oth : ∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → s1.getReg r = s.getReg r := fun r h2 h3 h4 => by
        have hnm : r ∉ eu_bz_gcd_body.filterMap AluFast.aluDestReg := by
          simp [eu_bz_gcd_body, AluFast.aluDestReg, h2, h3, h4]
        rw [show s1.getReg r = (AluFast.execAluList (s.setPC (pcAt 4675)) eu_bz_gcd_body).getReg r from getReg_setPC _ _ r,
          AluFast.getReg_execAluList_not_mem _ _ r hnm, getReg_setPC]
      have hs1_mem : s1.mem = s.mem := by
        simp only [s1, mem_setPC, AluFast.mem_execAluList]
      have hrem_lt : u % v < v := Nat.mod_lt u hv_pos
      obtain ⟨t, st', cy', cRest, ht_pc, ht_mem, ht_x2, ht_x3, ht_oth, hst', hcy'⟩ :=
        ih (u % v) hrem_lt v hv (lt_trans hrem_lt hv) (Or.inl hv_pos) (s1.setPC (pcAt 4674)) rfl
          (by rw [getReg_setPC]; exact hs1_x2) (by rw [getReg_setPC]; exact hs1_x3)
      have hgcd_eq : Nat.gcd v (u % v) = Nat.gcd u v := by
        rw [Nat.gcd_comm v (u % v), ← Nat.gcd_rec v u, Nat.gcd_comm]
      refine ⟨t, _, _, ((cBr.trans cBody).trans cJ).trans cRest, ht_pc,
        ht_mem.trans (by simp [mem_setPC, hs1_mem]),
        by rw [ht_x2, hgcd_eq], ht_x3,
        fun r h2 h3 h4 => (ht_oth r h2 h3 h4).trans (by rw [getReg_setPC]; exact hs1_oth r h2 h3 h4),
        by simp only [eu_bz_gcd_body, List.length_cons, List.length_nil]; omega,
        by simp only [eu_bz_gcd_body, AluFast.aluCycles, AluFast.aluCycles1]; omega⟩

private def eu_bz_div : List Instr := [
  .DIV .x5 .x10 .x2,
  .DIV .x6 .x11 .x2,
  .ADDI .x7 .x0 (BitVec.ofNat 12 1)]
private theorem eu_bz_div_eq : List.ofFn (fun i : Fin 3 => euAInstr (32 + i.1)) = eu_bz_div := rfl

private def eu_bz_b1 : List Instr := [
  .ADDI .x10 .x2 (BitVec.ofNat 12 0),
  .ADDI .x11 .x5 (BitVec.ofNat 12 0),
  .ADDI .x12 .x6 (BitVec.ofNat 12 0),
  .ADDI .x13 .x0 (BitVec.ofNat 12 4095),
  .ADDI .x14 .x0 (BitVec.ofNat 12 0)]
private theorem eu_bz_b1_eq : List.ofFn (fun i : Fin 5 => euAInstr (36 + i.1)) = eu_bz_b1 := rfl

private def eu_bz_dstep : List Instr := [
  .MUL .x8 .x5 .x14,
  .ADDI .x8 .x8 (BitVec.ofNat 12 4095),
  .REM .x9 .x8 .x6]
private theorem eu_bz_dstep_eq : List.ofFn (fun i : Fin 3 => euAInstr (43 + i.1)) = eu_bz_dstep := rfl

private def eu_bz_epi : List Instr := [
  .DIV .x13 .x8 .x6,
  .ADDI .x10 .x2 (BitVec.ofNat 12 0),
  .ADDI .x11 .x5 (BitVec.ofNat 12 0),
  .ADDI .x12 .x6 (BitVec.ofNat 12 0)]
private theorem eu_bz_epi_eq : List.ofFn (fun i : Fin 4 => euAInstr (49 + i.1)) = eu_bz_epi := rfl

private theorem bz_d_loop_at {cfg : W6Config} {regs : Option MemoryRegions}
    (αw : Word) (β d d0 : Nat) (hα : |αw.toInt| < 2 ^ 30) (hβ1 : 1 < β) (hβ2 : β < 2 ^ 30)
    (hd1 : 1 ≤ d) (hd0 : d ≤ d0) (hd0_lt : d0 < β) (hdvd0 : (β : Int) ∣ (αw.toInt * (d0 : Int) - 1))
    (s : State) (hpc : s.pc = pcAt 4690)
    (hx5 : s.getReg .x5 = αw) (hx6 : s.getReg .x6 = BitVec.ofNat 64 β)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 d) :
    ∃ t st cy dStar,
      Cps (w6Image cfg) regs s t st cy ∧
      t.pc = pcAt 4696 ∧
      t.mem = s.mem ∧
      1 ≤ dStar ∧ dStar < β ∧
      (β : Int) ∣ (αw.toInt * (dStar : Int) - 1) ∧
      (t.getReg .x8).toInt = αw.toInt * (dStar : Int) - 1 ∧
      t.getReg .x14 = BitVec.ofNat 64 dStar ∧
      (∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x14 → t.getReg r = s.getReg r) ∧
      st ≤ 6 * (d0 - d) + 4 ∧ cy ≤ 10 * (d0 - d) + 8 := by
  generalize hk_eq : d0 - d = rem
  induction rem generalizing d s with
  | zero =>
    have hdd : d = d0 := by omega
    subst d
    have cStep := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4690)
      eu_bz_dstep (by decide)
      (euA_code_slice cfg 43 3 (by decide) _ eu_bz_dstep_eq) (by decide) s hpc
    let s1 := (AluFast.execAluList s eu_bz_dstep).setPC (pcAt 4693)
    have hs1_x8_raw : s1.getReg .x8 = αw * BitVec.ofNat 64 d0 + signExtend12 (BitVec.ofNat 12 4095) := by
      simp only [s1, eu_bz_dstep, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hx5, hx14]
    have hd0_int : (BitVec.ofNat 64 d0).toInt = (d0 : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
    have hprod_bd : |αw.toInt * (d0 : Int)| < 2 ^ 60 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 : |αw.toInt| < 2 ^ 30 := hα
      have h2 : (d0 : Int) < 2 ^ 30 := by omega
      have h3 : (0 : Int) ≤ (d0 : Int) := Int.natCast_nonneg _
      have h4 := abs_nonneg αw.toInt
      nlinarith only [h1, h2, h3, h4]
    have hs1_x8_int : (s1.getReg .x8).toInt = αw.toInt * (d0 : Int) - 1 := by
      rw [hs1_x8_raw, BitVec.toInt_add, BitVec.toInt_mul, hd0_int,
        show (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 by decide]
      have hpb := abs_lt.mp hprod_bd
      have hb1 : (αw.toInt * (d0 : Int)).bmod (2 ^ 64) = αw.toInt * (d0 : Int) :=
        Int.bmod_eq_of_le_mul_two (by omega) (by omega)
      rw [hb1, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
    have hs1_x9 : s1.getReg .x9 = 0#64 := by
      have h9 : s1.getReg .x9 = rv64_rem (s1.getReg .x8) (BitVec.ofNat 64 β) := by
        simp only [s1, eu_bz_dstep, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
          AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hx5, hx6, hx14]
      rw [h9, rv64_rem_eq_zero_iff _ β (by omega) (by omega), hs1_x8_int]
      exact hdvd0
    have cBr := w6_step_beq_eq (regions := regs) (by decide) .x9 .x0 _
      (euA_code_at cfg 4693 46 rfl (by decide) _ rfl) s1 rfl
      (by rw [hs1_x9, getReg_x0]) (by decide : pcAt 4693 + signExtend13 (BitVec.ofNat 13 12) = pcAt 4696)
    have hs1_oth : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x14 → s1.getReg r = s.getReg r := fun r h8 h9 _ => by
      have hnm : r ∉ eu_bz_dstep.filterMap AluFast.aluDestReg := by simp [eu_bz_dstep, AluFast.aluDestReg, h8, h9]
      rw [show s1.getReg r = (AluFast.execAluList s eu_bz_dstep).getReg r from getReg_setPC _ _ r,
        AluFast.getReg_execAluList_not_mem _ _ r hnm]
    refine ⟨s1.setPC (pcAt 4696), _, _, d0, cStep.trans cBr, rfl,
      by simp [s1, mem_setPC, AluFast.mem_execAluList], hd1, hd0_lt, hdvd0,
      by rw [getReg_setPC]; exact hs1_x8_int,
      by simp only [s1, getReg_setPC]; exact (AluFast.getReg_execAluList_not_mem s eu_bz_dstep .x14 (by decide)).trans hx14,
      fun r h8 h9 h14 => by rw [getReg_setPC]; exact hs1_oth r h8 h9 h14,
      by simp [eu_bz_dstep], by simp [eu_bz_dstep, AluFast.aluCycles, AluFast.aluCycles1]⟩
  | succ rem ih =>
    have cStep := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4690)
      eu_bz_dstep (by decide)
      (euA_code_slice cfg 43 3 (by decide) _ eu_bz_dstep_eq) (by decide) s hpc
    let s1 := (AluFast.execAluList s eu_bz_dstep).setPC (pcAt 4693)
    have hs1_x8_raw : s1.getReg .x8 = αw * BitVec.ofNat 64 d + signExtend12 (BitVec.ofNat 12 4095) := by
      simp only [s1, eu_bz_dstep, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hx5, hx14]
    have hd_int : (BitVec.ofNat 64 d).toInt = (d : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
    have hprod_bd : |αw.toInt * (d : Int)| < 2 ^ 60 := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      have h1 : |αw.toInt| < 2 ^ 30 := hα
      have h2 : (d : Int) < 2 ^ 30 := by omega
      have h3 : (0 : Int) ≤ (d : Int) := Int.natCast_nonneg _
      have h4 := abs_nonneg αw.toInt
      nlinarith only [h1, h2, h3, h4]
    have hs1_x8_int : (s1.getReg .x8).toInt = αw.toInt * (d : Int) - 1 := by
      rw [hs1_x8_raw, BitVec.toInt_add, BitVec.toInt_mul, hd_int,
        show (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 by decide]
      have hpb := abs_lt.mp hprod_bd
      have hb1 : (αw.toInt * (d : Int)).bmod (2 ^ 64) = αw.toInt * (d : Int) :=
        Int.bmod_eq_of_le_mul_two (by omega) (by omega)
      rw [hb1, Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; ring
    have hs1_x9_eq : s1.getReg .x9 = rv64_rem (s1.getReg .x8) (BitVec.ofNat 64 β) := by
      simp only [s1, eu_bz_dstep, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hx5, hx6, hx14]
    have hs1_oth : ∀ r, r ≠ .x8 → r ≠ .x9 → r ≠ .x14 → s1.getReg r = s.getReg r := fun r h8 h9 _ => by
      have hnm : r ∉ eu_bz_dstep.filterMap AluFast.aluDestReg := by simp [eu_bz_dstep, AluFast.aluDestReg, h8, h9]
      rw [show s1.getReg r = (AluFast.execAluList s eu_bz_dstep).getReg r from getReg_setPC _ _ r,
        AluFast.getReg_execAluList_not_mem _ _ r hnm]
    by_cases hhit : (β : Int) ∣ (αw.toInt * (d : Int) - 1)
    · have hs1_x9 : s1.getReg .x9 = 0#64 := by
        rw [hs1_x9_eq, rv64_rem_eq_zero_iff _ β (by omega) (by omega), hs1_x8_int]; exact hhit
      have cBr := w6_step_beq_eq (regions := regs) (by decide) .x9 .x0 _
        (euA_code_at cfg 4693 46 rfl (by decide) _ rfl) s1 rfl
        (by rw [hs1_x9, getReg_x0]) (by decide : pcAt 4693 + signExtend13 (BitVec.ofNat 13 12) = pcAt 4696)
      refine ⟨s1.setPC (pcAt 4696), _, _, d, cStep.trans cBr, rfl,
        by simp [s1, mem_setPC, AluFast.mem_execAluList], hd1, by omega, hhit,
        by rw [getReg_setPC]; exact hs1_x8_int,
        by simp only [s1, getReg_setPC]; exact (AluFast.getReg_execAluList_not_mem s eu_bz_dstep .x14 (by decide)).trans hx14,
        fun r h8 h9 h14 => by rw [getReg_setPC]; exact hs1_oth r h8 h9 h14,
        by simp [eu_bz_dstep]; try omega, by simp [eu_bz_dstep, AluFast.aluCycles, AluFast.aluCycles1]; try omega⟩
    · have hs1_x9_ne : s1.getReg .x9 ≠ 0#64 := by
        rw [hs1_x9_eq, ne_eq, rv64_rem_eq_zero_iff _ β (by omega) (by omega), hs1_x8_int]; exact hhit
      have cBr := w6_step_beq_ne (regions := regs) (by decide) .x9 .x0 _
        (euA_code_at cfg 4693 46 rfl (by decide) _ rfl) s1 rfl
        (by rw [getReg_x0]; exact hs1_x9_ne)
      have hs1_14 : s1.getReg .x14 = BitVec.ofNat 64 d := by
        rw [show s1.getReg .x14 = (AluFast.execAluList s eu_bz_dstep).getReg .x14 from getReg_setPC _ _ .x14,
          AluFast.getReg_execAluList_not_mem _ _ .x14 (by decide)]; exact hx14
      have cInc := w6_step_addi (regions := regs) (by decide) .x14 .x14 _
        (euA_code_at cfg 4694 47 rfl (by decide) _ rfl) (s1.setPC (pcAt 4694)) rfl
        (val := BitVec.ofNat 64 (d + 1)) (by
          rw [getReg_setPC, hs1_14, signExtend12_ofNat_small (v := 1) (by decide), ← BitVec.ofNat_add])
      let s2 := ((s1.setPC (pcAt 4694)).setReg .x14 (BitVec.ofNat 64 (d + 1))).setPC (pcAt 4695)
      have cJ := w6_step_jal_x0 (regions := regs) (by decide) _
        (euA_code_at cfg 4695 48 rfl (by decide) _ rfl) s2 rfl
        (by decide : pcAt 4695 + signExtend21 (BitVec.ofNat 21 2097132) = pcAt 4690)
      obtain ⟨t, st', cy', dStar, cRest, ht_pc, ht_mem, hd1', hd_lt', hdvd', hx8', hx14', hoth', hst', hcy'⟩ :=
        ih (d + 1) (by omega) (by omega) (s2.setPC (pcAt 4690)) rfl
          (by simp only [s2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs1_oth .x5 (by decide) (by decide) (by decide)).trans hx5)
          (by simp only [s2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact (hs1_oth .x6 (by decide) (by decide) (by decide)).trans hx6)
          (by simp only [s2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
          (by omega)
      refine ⟨t, _, _, dStar, (((cStep.trans cBr).trans cInc).trans cJ).trans cRest, ht_pc,
        ht_mem.trans (by simp [s2, s1, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]),
        hd1', hd_lt', hdvd', hx8', hx14',
        fun r h8 h9 h14 => (hoth' r h8 h9 h14).trans (by
          simp only [s2, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm h14)]; exact hs1_oth r h8 h9 h14),
        by simp [eu_bz_dstep]; try omega, by simp [eu_bz_dstep, AluFast.aluCycles, AluFast.aluCycles1]; try omega⟩

/-- Exact 64-bit GCD + Bézout (`4670..4700`): returns `(g, α, β, c, d)` with `0 ≤ d < β`, `α·d - β·c = 1`! -/
theorem w6_bezout_64_at {cfg : W6Config} {regs : Option MemoryRegions}
    (s : State) (aw : Word) (b_in : Nat) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_bezout_64)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = aw) (ha_ne0 : aw.toInt ≠ 0) (ha_bd : |aw.toInt| < 2 ^ 30)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b_in) (hb1 : 1 ≤ b_in) (hb2 : b_in < 2 ^ 30) :
    ∃ t st cy, ∃ g β d : Nat, ∃ α c : Int,
      Cps (w6Image cfg) regs s t st cy ∧
      t.pc = retPC ∧
      t.mem = s.mem ∧
      g = Nat.gcd aw.toInt.natAbs b_in ∧
      1 ≤ g ∧ g ≤ b_in ∧
      (g : Int) * α = aw.toInt ∧
      g * β = b_in ∧
      1 ≤ β ∧ β ≤ b_in ∧
      d < β ∧
      α * (d : Int) - (β : Int) * c = 1 ∧
      |α| ≤ |aw.toInt| ∧
      |c| ≤ |aw.toInt| + 1 ∧
      t.getReg .x10 = BitVec.ofNat 64 g ∧
      (t.getReg .x11).toInt = α ∧
      t.getReg .x12 = BitVec.ofNat 64 β ∧
      (t.getReg .x13).toInt = c ∧
      t.getReg .x14 = BitVec.ofNat 64 d ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      st ≤ 11 * b_in + 30 ∧ cy ≤ 18 * b_in + 40 := by
  have c0 := w6_step_addi (regions := regs) (by decide) .x2 .x10 _
    (euA_code_at cfg 4670 23 rfl (by decide) _ rfl) s hpc
    (val := aw) (by rw [hx10, signExtend12_ofNat_small (by decide), BitVec.add_zero])
  let s0 := (s.setReg .x2 aw).setPC (pcAt 4671)
  have hu_lt : aw.toInt.natAbs < 2 ^ 30 := by
    have := abs_lt.mp ha_bd; omega
  -- Compute |aw| in x2 at PC 4673
  have hAbs : ∃ sA stA cyA,
      Cps (w6Image cfg) regs s0 sA stA cyA ∧
      sA.pc = pcAt 4673 ∧ sA.mem = s.mem ∧
      sA.getReg .x2 = BitVec.ofNat 64 aw.toInt.natAbs ∧
      (∀ r, r ≠ .x2 → sA.getReg r = s.getReg r) ∧ stA ≤ 2 ∧ cyA ≤ 2 := by
    by_cases hneg : aw.toInt < 0
    · have hslt : BitVec.slt (s0.getReg .x2) (s0.getReg .x0) = true := by
        rw [BitVec.slt_iff_toInt_lt, getReg_x0, BitVec.toInt_zero,
          show s0.getReg .x2 = aw by simp only [s0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]; exact hneg
      have cB := w6_step_bge_lt (regions := regs) (by decide) .x2 .x0 _
        (euA_code_at cfg 4671 24 rfl (by decide) _ rfl) s0 rfl hslt
      have hneg_eq : 0#64 - aw = BitVec.ofNat 64 aw.toInt.natAbs := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_sub, BitVec.toInt_zero, BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 aw.toInt.natAbs),
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
        have := abs_lt.mp ha_bd
        rw [Int.bmod_eq_of_le_mul_two (by omega) (by omega)]; omega
      have cSub := w6_step_sub (regions := regs) (by decide) .x2 .x0 .x2
        (euA_code_at cfg 4672 25 rfl (by decide) _ rfl) (s0.setPC (pcAt 4672)) rfl
        (val := BitVec.ofNat 64 aw.toInt.natAbs) (by
          rw [getReg_x0, show (s0.setPC (pcAt 4672)).getReg .x2 = aw by simp only [s0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
          exact hneg_eq)
      exact ⟨_, 2, 2, cB.trans cSub, rfl, by simp only [s0, mem_setPC, mem_setReg_eq],
        by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        fun r hr => by simp only [s0, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm hr)], le_rfl, le_rfl⟩
    · have hge : BitVec.slt (s0.getReg .x2) (s0.getReg .x0) = false := by
        rw [show s0.getReg .x2 = aw by simp only [s0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte], getReg_x0]
        rw [AluFast.word_slt_zero_false_iff]
        rw [BitVec.toInt_eq_toNat_cond] at hneg
        have := aw.isLt; split_ifs at hneg <;> omega
      have cB := w6_step_bge_ge (regions := regs) (by decide) .x2 .x0 _
        (euA_code_at cfg 4671 24 rfl (by decide) _ rfl) s0 rfl hge
        (by decide : pcAt 4671 + signExtend13 (BitVec.ofNat 13 8) = pcAt 4673)
      have hpos_eq : aw = BitVec.ofNat 64 aw.toInt.natAbs := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.toInt_eq_toNat_cond (BitVec.ofNat 64 aw.toInt.natAbs), BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
        omega
      exact ⟨_, 1, 1, cB, rfl, by simp only [s0, mem_setPC, mem_setReg_eq],
        by simp only [s0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hpos_eq,
        fun r hr => by simp only [s0, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm hr)], by omega, by omega⟩
  obtain ⟨sA, stA, cyA, cAbs, hsA_pc, hsA_mem, hsA_x2, hsA_oth, hstA, hcyA⟩ := hAbs
  have c3 := w6_step_addi (regions := regs) (by decide) .x3 .x11 _
    (euA_code_at cfg 4673 26 rfl (by decide) _ rfl) sA hsA_pc
    (val := BitVec.ofNat 64 b_in) (by rw [hsA_oth .x11 (by decide), hx11, signExtend12_ofNat_small (by decide), BitVec.add_zero])
  let sG0 := (sA.setReg .x3 (BitVec.ofNat 64 b_in)).setPC (pcAt 4674)
  obtain ⟨sG, stG, cyG, cGcd, hsG_pc, hsG_mem, hsG_x2, hsG_x3, hsG_oth, hstG, hcyG⟩ :=
    bz_gcd_loop_at (cfg := cfg) (regs := regs) aw.toInt.natAbs b_in (by omega) (by omega) (Or.inr (by omega))
      sG0 rfl
      (by simp only [sG0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsA_x2])
      (by simp only [sG0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let g := Nat.gcd aw.toInt.natAbs b_in
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (fun h => by have := (Nat.gcd_eq_zero_iff.mp h).2; omega)
  have hg_le : g ≤ b_in := Nat.gcd_le_right _ (by omega)
  have hg_dvd_a : (g : Int) ∣ aw.toInt := by
    have h1 : g ∣ aw.toInt.natAbs := Nat.gcd_dvd_left _ _
    exact (Int.natCast_dvd.mpr h1)
  have hg_dvd_b : g ∣ b_in := Nat.gcd_dvd_right _ _
  let β := b_in / g
  have hgβ : g * β = b_in := Nat.mul_div_cancel' hg_dvd_b
  have hβ1 : 1 ≤ β := by
    by_contra h0
    have hβ0 : β = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge h0)
    rw [hβ0, Nat.mul_zero] at hgβ; omega
  have hβ_le : β ≤ b_in := Nat.div_le_self b_in g
  -- DIV x5, DIV x6, ADDI x7 = 1 (`4679..4681`)
  have cDiv := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4679)
    eu_bz_div (by decide)
    (euA_code_slice cfg 32 3 (by decide) _ eu_bz_div_eq) (by decide) sG hsG_pc
  let sD := (AluFast.execAluList sG eu_bz_div).setPC (pcAt 4682)
  have hsG_10 : sG.getReg .x10 = aw :=
    (hsG_oth .x10 (by decide) (by decide) (by decide)).trans (by simp only [sG0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsA_oth .x10 (by decide), hx10])
  have hsG_11 : sG.getReg .x11 = BitVec.ofNat 64 b_in :=
    (hsG_oth .x11 (by decide) (by decide) (by decide)).trans (by simp only [sG0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsA_oth .x11 (by decide), hx11])
  have hsG_1 : sG.getReg .x1 = retPC :=
    (hsG_oth .x1 (by decide) (by decide) (by decide)).trans (by simp only [sG0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsA_oth .x1 (by decide), hx1])
  have hsG_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → sG.getReg r = s.getReg r := fun r hr => by
    have h2 : r ≠ .x2 := by rcases hr with rfl | rfl | rfl <;> decide
    have h3 : r ≠ .x3 := by rcases hr with rfl | rfl | rfl <;> decide
    have h4 : r ≠ .x4 := by rcases hr with rfl | rfl | rfl <;> decide
    exact (hsG_oth r h2 h3 h4).trans (by simp only [sG0, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm h3), hsA_oth r h2])
  have hsD_x2 : sD.getReg .x2 = BitVec.ofNat 64 g :=
    (getReg_setPC _ _ .x2).trans ((AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide)).trans hsG_x2)
  have hsD_x5_raw : sD.getReg .x5 = rv64_div aw (BitVec.ofNat 64 g) := by
    simp only [sD, eu_bz_div, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hsG_10, hsG_x2]; rfl
  have hsD_x6_raw : sD.getReg .x6 = rv64_div (BitVec.ofNat 64 b_in) (BitVec.ofNat 64 g) := by
    simp only [sD, eu_bz_div, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hsG_11, hsG_x2]; rfl
  have hsD_x7 : sD.getReg .x7 = 1#64 := by
    simp only [sD, eu_bz_div, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
      AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0]; decide
  have hα_spec := rv64_div_exact_int aw g (lt_trans ha_bd (by decide)) (by omega) (by omega) hg_dvd_a
  have hβ_spec := rv64_div_exact_int (BitVec.ofNat 64 b_in) g
    (by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega), abs_of_nonneg (by omega)]; omega)
    (by omega) (by omega)
    (by rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
        exact Int.ofNat_dvd.mpr hg_dvd_b)
  have hsD_x6 : sD.getReg .x6 = BitVec.ofNat 64 β := by
    rw [hsD_x6_raw]
    apply BitVec.eq_of_toInt_eq
    rw [hβ_spec.1, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega),
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos (by omega)]
    rw [← hgβ]; push_cast; rw [Int.mul_ediv_cancel_left _ (by omega)]
  let α : Int := (sD.getReg .x5).toInt
  have hga : (g : Int) * α = aw.toInt := by dsimp only [α]; rw [hsD_x5_raw]; exact hα_spec.2
  have hα_le : |α| ≤ |aw.toInt| := by
    have hmul : |(g : Int) * α| = |aw.toInt| := congrArg abs hga
    rw [abs_mul, abs_of_pos (by omega : (0 : Int) < (g : Int))] at hmul
    have h1 : (1 : Int) ≤ (g : Int) := by omega
    have h2 := abs_nonneg α; nlinarith only [hmul, h1, h2]
  have hsD_mem : sD.mem = s.mem := by
    simp only [sD, mem_setPC, AluFast.mem_execAluList]; exact hsG_mem.trans (by simp [sG0, mem_setPC, mem_setReg_eq, hsA_mem])
  have hsD_x1 : sD.getReg .x1 = retPC :=
    (getReg_setPC _ _ .x1).trans ((AluFast.getReg_execAluList_not_mem _ _ .x1 (by decide)).trans hsG_1)
  have hsD_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → sD.getReg r = s.getReg r := fun r hr =>
    (getReg_setPC _ _ r).trans ((AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide)).trans (hsG_keep r hr))
  have cPre := (((c0.trans cAbs).trans c3).trans cGcd).trans cDiv
  by_cases hβ_eq1 : β = 1
  · have cBr := w6_step_bne_eq (regions := regs) (by decide) .x6 .x7 _
      (euA_code_at cfg 4682 35 rfl (by decide) _ rfl) sD rfl
      (by rw [hsD_x6, hβ_eq1, hsD_x7])
    have cB1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4683)
      eu_bz_b1 (by decide)
      (euA_code_slice cfg 36 5 (by decide) _ eu_bz_b1_eq) (by decide) (sD.setPC (pcAt 4683)) rfl
    let sE := (AluFast.execAluList (sD.setPC (pcAt 4683)) eu_bz_b1).setPC (pcAt 4688)
    have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (euA_code_at cfg 4688 41 rfl (by decide) _ rfl) sE rfl
      (by exact (getReg_setPC _ _ .x1).trans ((AluFast.getReg_execAluList_not_mem _ _ .x1 (by decide)).trans ((getReg_setPC _ _ .x1).trans hsD_x1)))
      hret_even
    refine ⟨sE.setPC retPC, _, _, g, 1, 0, α, -1,
      cPre.trans ((cBr.trans cB1).trans cRet), rfl,
      by simp [sE, mem_setPC, AluFast.mem_execAluList, hsD_mem],
      rfl, hg_pos, hg_le, hga, by rw [← hβ_eq1]; exact hgβ, le_rfl, by omega, by omega,
      by ring, hα_le, by have := abs_nonneg aw.toInt; rw [abs_neg, abs_one]; linarith,
      ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [eu_bz_div, eu_bz_b1]; omega,
      by simp [eu_bz_div, eu_bz_b1, AluFast.aluCycles, AluFast.aluCycles1]; omega⟩
    · simp only [sE, eu_bz_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
        BitVec.add_zero, hsD_x2]
    · simp only [sE, eu_bz_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
        BitVec.add_zero]; rfl
    · simp only [sE, eu_bz_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
        BitVec.add_zero, hsD_x6, hβ_eq1]
    · simp only [sE, eu_bz_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add]; decide
    · simp only [sE, eu_bz_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0]; decide
    · intro r hr
      rw [getReg_setPC, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide),
        getReg_setPC]; exact hsD_keep r hr
  · have hβ_gt1 : 1 < β := by omega
    have hβ_ne1 : BitVec.ofNat 64 β ≠ 1#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : β < 2 ^ 64)] at this; omega
    have cBr := w6_step_bne_ne (regions := regs) (by decide) .x6 .x7 _
      (euA_code_at cfg 4682 35 rfl (by decide) _ rfl) sD rfl
      (by rw [hsD_x6, hsD_x7]; exact hβ_ne1)
      (by decide : pcAt 4682 + signExtend13 (BitVec.ofNat 13 28) = pcAt 4689)
    have cInit := w6_step_addi (regions := regs) (by decide) .x14 .x0 _
      (euA_code_at cfg 4689 42 rfl (by decide) _ rfl) (sD.setPC (pcAt 4689)) rfl
      (val := BitVec.ofNat 64 1) (by rw [getReg_x0, BitVec.zero_add, signExtend12_ofNat_small (by decide)])
    let sL0 := ((sD.setPC (pcAt 4689)).setReg .x14 (BitVec.ofNat 64 1)).setPC (pcAt 4690)
    have hcop : Nat.Coprime α.natAbs β := by
      have ha_nat : g * α.natAbs = aw.toInt.natAbs := by
        have h := congrArg Int.natAbs hga; rw [Int.natAbs_mul] at h; simpa using h
      have hgcd1 : Nat.gcd (g * α.natAbs) (g * β) = g := by rw [ha_nat, hgβ]
      rw [Nat.gcd_mul_left] at hgcd1
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < g) (by rw [Nat.mul_one]; exact hgcd1)
    obtain ⟨d0, hd0_1, hd0_lt, hdvd0⟩ := exists_bezout_d α β hβ_gt1 hcop
    obtain ⟨sF, stL, cyL, dStar, cLoop, hsF_pc, hsF_mem, hd1, hd_lt, hdvd, hsF_x8_int, hsF_x14, hsF_oth, hstL, hcyL⟩ :=
      bz_d_loop_at (cfg := cfg) (regs := regs) (sD.getReg .x5) β 1 d0
        (lt_of_le_of_lt hα_le ha_bd) hβ_gt1 (by omega)
        le_rfl hd0_1 hd0_lt hdvd0 sL0 rfl
        (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
        (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsD_x6])
        (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    have cEpi := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4696)
      eu_bz_epi (by decide)
      (euA_code_slice cfg 49 4 (by decide) _ eu_bz_epi_eq) (by decide) sF hsF_pc
    let sE := (AluFast.execAluList sF eu_bz_epi).setPC (pcAt 4700)
    have hsF_x1 : sF.getReg .x1 = retPC :=
      (hsF_oth .x1 (by decide) (by decide) (by decide)).trans (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsD_x1])
    have hsF_x2 : sF.getReg .x2 = BitVec.ofNat 64 g :=
      (hsF_oth .x2 (by decide) (by decide) (by decide)).trans (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsD_x2])
    have hsF_x5 : sF.getReg .x5 = sD.getReg .x5 :=
      (hsF_oth .x5 (by decide) (by decide) (by decide)).trans (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    have hsF_x6 : sF.getReg .x6 = BitVec.ofNat 64 β :=
      (hsF_oth .x6 (by decide) (by decide) (by decide)).trans (by simp only [sL0, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hsD_x6])
    have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
      (euA_code_at cfg 4700 53 rfl (by decide) _ rfl) sE rfl
      (by exact (getReg_setPC _ _ .x1).trans ((AluFast.getReg_execAluList_not_mem _ _ .x1 (by decide)).trans hsF_x1))
      hret_even
    have hx8_bd : |(sF.getReg .x8).toInt| < 2 ^ 62 := by
      rw [hsF_x8_int]
      have h1 : |α| < 2 ^ 30 := lt_of_le_of_lt hα_le ha_bd
      have h2 : (dStar : Int) < 2 ^ 30 := by omega
      have hprod : |α * (dStar : Int)| < 2 ^ 60 := by
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
        have h3 : (0 : Int) ≤ (dStar : Int) := Int.natCast_nonneg _
        have h4 := abs_nonneg α; nlinarith only [h1, h2, h3, h4]
      have hlt := abs_lt.mp hprod; dsimp only [α] at hlt; rw [abs_lt]; constructor <;> omega
    have hc_spec := rv64_div_exact_int (sF.getReg .x8) β hx8_bd (by omega) (by omega) (by rw [hsF_x8_int]; exact hdvd)
    let c : Int := (rv64_div (sF.getReg .x8) (BitVec.ofNat 64 β)).toInt
    have hbez_eq : α * (dStar : Int) - (β : Int) * c = 1 := by
      have h1 : (β : Int) * c = α * (dStar : Int) - 1 := by dsimp only [c]; rw [← hsF_x8_int]; exact hc_spec.2
      linarith
    have hc_le : |c| ≤ |aw.toInt| + 1 := by
      have hβc : (β : Int) * c = α * (dStar : Int) - 1 := by linarith
      have habs : |(β : Int) * c| ≤ |α| * (dStar : Int) + 1 := by
        rw [hβc]; have htri := abs_sub (α * (dStar : Int)) 1
        rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _), abs_one] at htri; exact htri
      rw [abs_mul, abs_of_pos (by omega : (0 : Int) < (β : Int))] at habs
      have h1 : (dStar : Int) ≤ (β : Int) - 1 := by omega
      have h2 : (1 : Int) ≤ (β : Int) := by omega
      have hαnn := abs_nonneg α
      have hcnn := abs_nonneg c
      have hbound : (β : Int) * |c| ≤ (β : Int) * (|α| + 1) := by nlinarith only [habs, h1, h2, hαnn]
      have hcle : |c| ≤ |α| + 1 := by nlinarith only [hbound, h2]
      linarith only [hcle, hα_le]
    refine ⟨sE.setPC retPC, _, _, g, β, dStar, α, c,
      cPre.trans ((((cBr.trans cInit).trans cLoop).trans cEpi).trans cRet), rfl,
      by simp [sE, mem_setPC, AluFast.mem_execAluList, hsF_mem, sL0, mem_setReg_eq, hsD_mem],
      rfl, hg_pos, hg_le, hga, hgβ, hβ1, hβ_le, hd_lt, hbez_eq, hα_le, hc_le,
      ?_, ?_, ?_, ?_, ?_, ?_,
      by simp [eu_bz_div, eu_bz_epi]; omega,
      by simp [eu_bz_div, eu_bz_epi, AluFast.aluCycles, AluFast.aluCycles1]; omega⟩
    · simp only [sE, eu_bz_epi, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
        BitVec.add_zero, hsF_x2]
    · simp only [sE, eu_bz_epi, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
        BitVec.add_zero, hsF_x5]; rfl
    · simp only [sE, eu_bz_epi, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 0 < 2048),
        BitVec.add_zero, hsF_x6]
    · simp only [sE, eu_bz_epi, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, hsF_x6]; rfl
    · rw [getReg_setPC, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x14 (by decide)]; exact hsF_x14
    · intro r hr
      have h8 : r ≠ .x8 := by rcases hr with rfl | rfl | rfl <;> decide
      have h9 : r ≠ .x9 := by rcases hr with rfl | rfl | rfl <;> decide
      have h14 : r ≠ .x14 := by rcases hr with rfl | rfl | rfl <;> decide
      rw [getReg_setPC, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide)]
      exact (hsF_oth r h8 h9 h14).trans (by simp [sL0, getReg_setPC, getReg_setReg_ne _ _ _ (Ne.symm h14), hsD_keep r hr])

/-! ## Section 3: `w6_swap_row_and_nu_at` (`LBL_fn_swap_row_and_nu = 4701`) -/

/-- Pure heap update swapping `basis[r1, c] <-> basis[r2, c]` for `c ∈ [k, n)` (leaving `wide 1` arbitrary). -/
def swapBasisFrom (vals : Heap) (r1 r2 k n : Nat) (cell : Cell) : Int :=
  match cell with
  | ⟨.basis, idx⟩ =>
    if idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n then vals (CellStaging64.basis r2 (idx % 1024))
    else if idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n then vals (CellStaging64.basis r1 (idx % 1024))
    else vals ⟨.basis, idx⟩
  | _ => vals cell

/-- Pure heap update swapping `nu[r1, j] <-> nu[r2, j]` for `j ∈ [k, m)`. -/
def swapNuFrom (vals : Heap) (r1 r2 k m : Nat) (cell : Cell) : Int :=
  match cell with
  | ⟨.nu, idx⟩ =>
    if idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m then vals (CellStaging64.nu r2 (idx % 1024))
    else if idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m then vals (CellStaging64.nu r1 (idx % 1024))
    else vals ⟨.nu, idx⟩
  | _ => vals cell

private def eu_sw_b1 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4,
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]
private theorem eu_sw_b1_eq : List.ofFn (fun i : Fin 13 => euAInstr (84 + i.1)) = eu_sw_b1 := rfl

private def eu_sw_b2a : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4]
private theorem eu_sw_b2a_eq : List.ofFn (fun i : Fin 8 => euAInstr (106 + i.1)) = eu_sw_b2a := rfl

private def eu_sw_b2b : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .MUL .x4 .x4 .x5,
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem eu_sw_b2b_eq : List.ofFn (fun i : Fin 5 => euAInstr (118 + i.1)) = eu_sw_b2b := rfl

private def eu_sw_w1_18 : List Instr := [
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x18 .x29 .x7]
private theorem eu_sw_b3a_eq : List.ofFn (fun i : Fin 5 => euAInstr (128 + i.1)) = eu_sw_w1_18 := rfl
private theorem eu_sw_n3a_eq : List.ofFn (fun i : Fin 5 => euAInstr (219 + i.1)) = eu_sw_w1_18 := rfl

private def eu_sw_b3b : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem eu_sw_b3b_eq : List.ofFn (fun i : Fin 8 => euAInstr (137 + i.1)) = eu_sw_b3b := rfl

private def eu_sw_n1 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4,
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]
private theorem eu_sw_n1_eq : List.ofFn (fun i : Fin 14 => euAInstr (173 + i.1)) = eu_sw_n1 := rfl

private def eu_sw_n2a : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4]
private theorem eu_sw_n2a_eq : List.ofFn (fun i : Fin 9 => euAInstr (196 + i.1)) = eu_sw_n2a := rfl

private def eu_sw_n2b : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .MUL .x4 .x4 .x5,
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem eu_sw_n2b_eq : List.ofFn (fun i : Fin 5 => euAInstr (209 + i.1)) = eu_sw_n2b := rfl

private def eu_sw_n3b : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem eu_sw_n3b_eq : List.ofFn (fun i : Fin 9 => euAInstr (228 + i.1)) = eu_sw_n3b := rfl

/-- Generic 3-copy cell swap `(c1, c2) <-> (c2, c1)` using `wide 1`! -/
private theorem swap_basis_assign_eq {vals : Heap} {r1 r2 k n : Nat}
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hk : k < n) (hn : n ≤ 1024) :
    ∀ cell, cell ≠ CellReduction64.wide 1 →
      swapBasisFrom
        (CellHeap64.assign (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.basis r1 k)))
          (CellStaging64.basis r1 k) (vals (CellStaging64.basis r2 k)))
          (CellStaging64.basis r2 k) (vals (CellStaging64.basis r1 k)))
        r1 r2 (k + 1) n cell =
      swapBasisFrom vals r1 r2 k n cell := by
  intro cell hnw
  have hval_b : ∀ r c, r < 1024 → c < 1024 → c ≠ k →
      CellHeap64.assign (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.basis r1 k)))
        (CellStaging64.basis r1 k) (vals (CellStaging64.basis r2 k)))
        (CellStaging64.basis r2 k) (vals (CellStaging64.basis r1 k)) (CellStaging64.basis r c) =
      vals (CellStaging64.basis r c) := fun r c hr hc hck => by
    have h1 : CellStaging64.basis r c ≠ CellStaging64.basis r2 k := by
      intro h; simp only [CellStaging64.basis, Cell.mk.injEq, true_and] at h; omega
    have h2 : CellStaging64.basis r c ≠ CellStaging64.basis r1 k := by
      intro h; simp only [CellStaging64.basis, Cell.mk.injEq, true_and] at h; omega
    have h3 : CellStaging64.basis r c ≠ CellReduction64.wide 1 := fun h => by cases congrArg Cell.kind h
    simp only [CellHeap64.assign, if_neg h1, if_neg h2, if_neg h3]
  cases cell with
  | mk kind idx =>
    cases kind
    · dsimp only [swapBasisFrom]
      by_cases h1 : idx = 1024 * r1 + k
      · subst h1
        have hdiv : (1024 * r1 + k) / 1024 = r1 := by omega
        have hmod : (1024 * r1 + k) % 1024 = k := by omega
        have hne12 : Cell.mk .basis (1024 * r1 + k) ≠ CellStaging64.basis r2 k := by
          intro h; simp only [CellStaging64.basis, Cell.mk.injEq, true_and] at h; omega
        rw [hdiv, hmod, if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, le_rfl, hk⟩]
        rw [CellHeap64.assign, if_neg hne12, CellHeap64.assign, if_pos (by rfl)]
      · by_cases h2 : idx = 1024 * r2 + k
        · subst h2
          have hdiv : (1024 * r2 + k) / 1024 = r2 := by omega
          have hmod : (1024 * r2 + k) % 1024 = k := by omega
          rw [hdiv, hmod, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, le_rfl, hk⟩]
          rw [CellHeap64.assign, if_pos (by rfl)]
        · by_cases hR1 : idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n
          · have hck : idx % 1024 ≠ k := by intro hm; apply h1; have := Nat.div_add_mod idx 1024; omega
            rw [if_pos ⟨hR1.1, by omega, hR1.2.2⟩, if_pos hR1]
            exact hval_b r2 (idx % 1024) hr2 (by omega) hck
          · by_cases hR2 : idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n
            · have hck : idx % 1024 ≠ k := by intro hm; apply h2; have := Nat.div_add_mod idx 1024; omega
              rw [if_neg (by omega), if_pos ⟨hR2.1, by omega, hR2.2.2⟩, if_neg hR1, if_pos hR2]
              exact hval_b r1 (idx % 1024) hr1 (by omega) hck
            · rw [if_neg (by omega), if_neg (by omega), if_neg hR1, if_neg hR2]
              have hne1 : Cell.mk .basis idx ≠ CellStaging64.basis r1 k := by
                intro h; simp only [CellStaging64.basis, Cell.mk.injEq, true_and] at h; exact h1 h
              have hne2 : Cell.mk .basis idx ≠ CellStaging64.basis r2 k := by
                intro h; simp only [CellStaging64.basis, Cell.mk.injEq, true_and] at h; exact h2 h
              have hne3 : Cell.mk .basis idx ≠ CellReduction64.wide 1 := fun h => by cases congrArg Cell.kind h
              simp only [CellHeap64.assign, if_neg hne2, if_neg hne1, if_neg hne3]
    all_goals
      dsimp only [swapBasisFrom]
      simp only [CellHeap64.assign, if_neg hnw, CellStaging64.basis, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]

private theorem swap_nu_assign_eq {vals : Heap} {r1 r2 k m : Nat}
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hk : k < m) (hm : m ≤ 1024) :
    ∀ cell, cell ≠ CellReduction64.wide 1 →
      swapNuFrom
        (CellHeap64.assign (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.nu r1 k)))
          (CellStaging64.nu r1 k) (vals (CellStaging64.nu r2 k)))
          (CellStaging64.nu r2 k) (vals (CellStaging64.nu r1 k)))
        r1 r2 (k + 1) m cell =
      swapNuFrom vals r1 r2 k m cell := by
  intro cell hnw
  have hval_n : ∀ r c, r < 1024 → c < 1024 → c ≠ k →
      CellHeap64.assign (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.nu r1 k)))
        (CellStaging64.nu r1 k) (vals (CellStaging64.nu r2 k)))
        (CellStaging64.nu r2 k) (vals (CellStaging64.nu r1 k)) (CellStaging64.nu r c) =
      vals (CellStaging64.nu r c) := fun r c hr hc hck => by
    have h1 : CellStaging64.nu r c ≠ CellStaging64.nu r2 k := by
      intro h; simp only [CellStaging64.nu, Cell.mk.injEq, true_and] at h; omega
    have h2 : CellStaging64.nu r c ≠ CellStaging64.nu r1 k := by
      intro h; simp only [CellStaging64.nu, Cell.mk.injEq, true_and] at h; omega
    have h3 : CellStaging64.nu r c ≠ CellReduction64.wide 1 := fun h => by cases congrArg Cell.kind h
    simp only [CellHeap64.assign, if_neg h1, if_neg h2, if_neg h3]
  cases cell with
  | mk kind idx =>
    cases kind
    · dsimp only [swapNuFrom]
      simp only [CellHeap64.assign, CellStaging64.nu, CellReduction64.wide, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]
    · dsimp only [swapNuFrom]
      by_cases h1 : idx = 1024 * r1 + k
      · subst h1
        have hdiv : (1024 * r1 + k) / 1024 = r1 := by omega
        have hmod : (1024 * r1 + k) % 1024 = k := by omega
        have hne12 : Cell.mk .nu (1024 * r1 + k) ≠ CellStaging64.nu r2 k := by
          intro h; simp only [CellStaging64.nu, Cell.mk.injEq, true_and] at h; omega
        rw [hdiv, hmod, if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, le_rfl, hk⟩]
        rw [CellHeap64.assign, if_neg hne12, CellHeap64.assign, if_pos (by rfl)]
      · by_cases h2 : idx = 1024 * r2 + k
        · subst h2
          have hdiv : (1024 * r2 + k) / 1024 = r2 := by omega
          have hmod : (1024 * r2 + k) % 1024 = k := by omega
          rw [hdiv, hmod, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos ⟨rfl, le_rfl, hk⟩]
          rw [CellHeap64.assign, if_pos (by rfl)]
        · by_cases hR1 : idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m
          · have hck : idx % 1024 ≠ k := by intro hm'; apply h1; have := Nat.div_add_mod idx 1024; omega
            rw [if_pos ⟨hR1.1, by omega, hR1.2.2⟩, if_pos hR1]
            exact hval_n r2 (idx % 1024) hr2 (by omega) hck
          · by_cases hR2 : idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m
            · have hck : idx % 1024 ≠ k := by intro hm'; apply h2; have := Nat.div_add_mod idx 1024; omega
              rw [if_neg (by omega), if_pos ⟨hR2.1, by omega, hR2.2.2⟩, if_neg hR1, if_pos hR2]
              exact hval_n r1 (idx % 1024) hr1 (by omega) hck
            · rw [if_neg (by omega), if_neg (by omega), if_neg hR1, if_neg hR2]
              have hne1 : Cell.mk .nu idx ≠ CellStaging64.nu r1 k := by
                intro h; simp only [CellStaging64.nu, Cell.mk.injEq, true_and] at h; exact h1 h
              have hne2 : Cell.mk .nu idx ≠ CellStaging64.nu r2 k := by
                intro h; simp only [CellStaging64.nu, Cell.mk.injEq, true_and] at h; exact h2 h
              have hne3 : Cell.mk .nu idx ≠ CellReduction64.wide 1 := fun h => by cases congrArg Cell.kind h
              simp only [CellHeap64.assign, if_neg hne2, if_neg hne1, if_neg hne3]
    all_goals
      dsimp only [swapNuFrom]
      simp only [CellHeap64.assign, if_neg hnw, CellStaging64.nu, Cell.mk.injEq, reduceCtorEq, false_and, ↓reduceIte]

private theorem realizes_of_setMem_euScr {heap : Nat} (es : Nat) {s : State} {v : Word} {vals : Heap}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64) (hes : es ≤ 200) (hr : Realizes s heap vals) :
    Realizes (s.setMem (w6EuScrAddr heap es) v) heap vals :=
  realizes_of_setMem_w6Addr hsp (w6_eu_scr_ok hes) hr

private theorem swrn_b_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (r1 r2 n k2 : Nat) (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2)
    (hn : n ≤ 1024) (hk2 : k2 ≤ n)
    (s : State) (vals : Heap)
    (hpc : s.pc = pcAt 4721)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hR1 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R1) = BitVec.ofNat 64 r1)
    (hR2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R2) = BitVec.ofNat 64 r2)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 k2) :
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 4803 ∧
      Realizes t (w6Heap cfg p k a b) vals' ∧
      (∀ cell, cell ≠ CellReduction64.wide 1 → vals' cell = swapBasisFrom vals r1 r2 k2 n cell) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        t.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off)) ∧
      st ≤ 500 * (n - k2) + 6 ∧ cy ≤ 500 * (n - k2) + 6 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  generalize hrem_eq : n - k2 = rem
  induction rem generalizing k2 s vals with
  | zero =>
    have hkeq : k2 = n := by omega
    subst k2
    have cLd := w6_eu_ld_es hs hkp hp 4721 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4721 74 rfl (by decide) _ rfl) (euA_code_at cfg 4722 75 rfl (by decide) _ rfl)
      (euA_code_at cfg 4723 76 rfl (by decide) _ rfl) (euA_code_at cfg 4724 77 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 n) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 n)).setPC (pcAt 4725)
    have hrwN : ReadWrite (w6Image cfg) regs (w6CtrlAddr heap CTRL_N) :=
      hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (euA_code_at cfg 4725 78 rfl (by decide) _ rfl) s1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by rw [show s1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap],
          signExtend12_ofNat_small (v := 48) (by decide), ← BitVec.ofNat_add]; rfl)
      hrwN (by simp [s1, getMem_setPC, getMem_setReg, hctrlN, heap])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 4726)
    have cBr := w6_step_bge_ge (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 4726 79 rfl (by decide) _ rfl) s2 rfl
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _)
      (by decide : pcAt 4726 + signExtend13 (BitVec.ofNat 13 308) = pcAt 4803)
    refine ⟨s2.setPC (pcAt 4803), 6, 6, vals, (cLd.trans cN).trans cBr, rfl,
      realizes_of_memory hreal (by simp [s2, s1, mem_setPC, mem_setReg_eq]),
      fun cell _ => by cases cell with | mk k i => cases k <;> (simp only [swapBasisFrom]; try (split_ifs <;> first | rfl | omega)),
      fun slot _ => by simp [s2, s1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl | rfl | rfl <;> simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp [s2, s1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ rem ih =>
    have hk_lt : k2 < n := by omega
    have hb1_pl : (CellStaging64.basis r1 k2).placed := by change 1024 * r1 + k2 < 1024 * 1024; omega
    have hb2_pl : (CellStaging64.basis r2 k2).placed := by change 1024 * r2 + k2 < 1024 * 1024; omega
    have hw1_pl : (CellReduction64.wide 1).placed := by change 1 < 4; decide
    -- 4721..4726: load k2, n, branch false
    have cLd := w6_eu_ld_es hs hkp hp 4721 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4721 74 rfl (by decide) _ rfl) (euA_code_at cfg 4722 75 rfl (by decide) _ rfl)
      (euA_code_at cfg 4723 76 rfl (by decide) _ rfl) (euA_code_at cfg 4724 77 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 k2) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4725)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (euA_code_at cfg 4725 78 rfl (by decide) _ rfl) s1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by rw [show s1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap],
          signExtend12_ofNat_small (v := 48) (by decide), ← BitVec.ofNat_add]; rfl)
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp [s1, getMem_setPC, getMem_setReg, hctrlN, heap])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 4726)
    have hslt_k2n : BitVec.slt (BitVec.ofNat 64 k2) (BitVec.ofNat 64 n) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        if_pos (by omega), if_pos (by omega)]; omega
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 4726 79 rfl (by decide) _ rfl) s2 rfl
      (by simp [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hslt_k2n])
    -- Copy 1 (`4727..4744`): wide 1 := basis r1 k2
    have cR1_a := w6_eu_ld_es hs hkp hp 4727 ES_R1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4727 80 rfl (by decide) _ rfl) (euA_code_at cfg 4728 81 rfl (by decide) _ rfl)
      (euA_code_at cfg 4729 82 rfl (by decide) _ rfl) (euA_code_at cfg 4730 83 rfl (by decide) _ rfl)
      (s2.setPC (pcAt 4727)) rfl
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (BitVec.ofNat 64 r1) (by simp [s2, s1, getMem_setPC, getMem_setReg, hR1])
    let u1a := ((s2.setPC (pcAt 4727)).setReg .x4 (BitVec.ofNat 64 r1)).setPC (pcAt 4731)
    have cB1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4731)
      eu_sw_b1 (by decide) (euA_code_slice cfg 84 13 (by decide) _ eu_sw_b1_eq) (by decide) u1a rfl
    let u1 := (AluFast.execAluList u1a eu_sw_b1).setPC (pcAt 4744)
    have hu1_mem : u1.mem = s.mem := by simp [u1, u1a, s2, s1, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu1_real : Realizes u1 heap vals := realizes_of_memory hreal hu1_mem
    have hu1_18 : u1.getReg .x18 = (CellStaging64.basis r1 k2).pointer heap := by
      simp only [u1, eu_sw_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      rw [show u1a.getReg .x29 = BitVec.ofNat 64 heap by simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap],
        show u1a.getReg .x4 = BitVec.ofNat 64 r1 by simp only [u1a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u1a.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap r1 k2 hr1 (by omega)
    have hu1_20 : u1.getReg .x20 = (CellReduction64.wide 1).pointer heap := by
      simp only [u1, eu_sw_b1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      rw [show u1a.getReg .x29 = BitVec.ofNat 64 heap by simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]]
      exact eu_ptr_wide_bv heap 1
    have hu1_len : Digit32Cell.usedLength u1 ((CellStaging64.basis r1 k2).pointer heap) ≤ 19 :=
      (hu1_real _ hb1_pl).1.fits
    obtain ⟨m1, sm1, cm1, cCp1, hm1_pc, hm1_real, hm1_ctrl, hm1_reg, hm1_fr, hsm1, hcm1⟩ :=
      w6_eu_copy hs hkp hp 4744 (BitVec.ofNat 21 2090384) u1 vals (CellStaging64.basis r1 k2) (CellReduction64.wide 1)
        (by decide) (euA_code_at cfg 4744 97 rfl (by decide) _ rfl) rfl (by decide)
        hu1_real hb1_pl hw1_pl hu1_18 hu1_20 (hu1_len.trans (by decide))
    let v1 := CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.basis r1 k2))
    have hm1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m1.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm1_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (getMem_of_mem_eq hu1_mem _)
    have hm1_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → m1.getReg r = s.getReg r := fun r hr =>
      (hm1_reg r hr).trans (by
        rw [show u1.getReg r = u1a.getReg r from (getReg_setPC _ _ r).trans
          (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rcases hr with rfl | rfl | rfl <;> simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    -- Copy 2 (`4745..4770`): basis r1 k2 := basis r2 k2
    have cK2_2 := w6_eu_ld_es hs hkp hp 4745 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4745 98 rfl (by decide) _ rfl) (euA_code_at cfg 4746 99 rfl (by decide) _ rfl)
      (euA_code_at cfg 4747 100 rfl (by decide) _ rfl) (euA_code_at cfg 4748 101 rfl (by decide) _ rfl)
      m1 hm1_pc ((hm1_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 k2)
      ((hm1_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u2a := (m1.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4749)
    have cR2_2 := w6_eu_ld_es hs hkp hp 4749 ES_R2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4749 102 rfl (by decide) _ rfl) (euA_code_at cfg 4750 103 rfl (by decide) _ rfl)
      (euA_code_at cfg 4751 104 rfl (by decide) _ rfl) (euA_code_at cfg 4752 105 rfl (by decide) _ rfl)
      u2a rfl (by simp only [u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 r2)
      (by simp [u2a, getMem_setPC, getMem_setReg]; exact (hm1_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let u2b := (u2a.setReg .x4 (BitVec.ofNat 64 r2)).setPC (pcAt 4753)
    have cB2a := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4753)
      eu_sw_b2a (by decide) (euA_code_slice cfg 106 8 (by decide) _ eu_sw_b2a_eq) (by decide) u2b rfl
    let u2c := (AluFast.execAluList u2b eu_sw_b2a).setPC (pcAt 4761)
    have cR1_2 := w6_eu_ld_es hs hkp hp 4761 ES_R1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4761 114 rfl (by decide) _ rfl) (euA_code_at cfg 4762 115 rfl (by decide) _ rfl)
      (euA_code_at cfg 4763 116 rfl (by decide) _ rfl) (euA_code_at cfg 4764 117 rfl (by decide) _ rfl)
      u2c rfl (by
        rw [show u2c.getReg .x28 = u2b.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 r1) (by
        simp only [u2c, u2b, u2a, getMem_setPC, AluFast.getMem_execAluList, getMem_setReg]
        exact (hm1_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide))).trans hR1)
    let u2d := (u2c.setReg .x4 (BitVec.ofNat 64 r1)).setPC (pcAt 4765)
    have cB2b := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4765)
      eu_sw_b2b (by decide) (euA_code_slice cfg 118 5 (by decide) _ eu_sw_b2b_eq) (by decide) u2d rfl
    let u2 := (AluFast.execAluList u2d eu_sw_b2b).setPC (pcAt 4770)
    have hu2_mem : u2.mem = m1.mem := by simp [u2, u2d, u2c, u2b, u2a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu2_real : Realizes u2 heap v1 := realizes_of_memory hm1_real hu2_mem
    have hu2c_18 : u2c.getReg .x18 = (CellStaging64.basis r2 k2).pointer heap := by
      simp only [u2c, eu_sw_b2a, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      rw [show u2b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap],
        show u2b.getReg .x4 = BitVec.ofNat 64 r2 by simp only [u2b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u2b.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap r2 k2 hr2 (by omega)
    have hu2c_5 : u2c.getReg .x5 = BitVec.ofNat 64 168 := by
      simp only [u2c, eu_sw_b2a, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048)]
    have hu2c_6 : u2c.getReg .x6 = BitVec.ofNat 64 (Kind.basis.base + 16) := by
      simp only [u2c, eu_sw_b2a, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, basis_base_const]
    have hu2_18 : u2.getReg .x18 = (CellStaging64.basis r2 k2).pointer heap := by
      rw [show u2.getReg .x18 = u2d.getReg .x18 from (getReg_setPC _ _ .x18).trans (AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide))]
      simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu2c_18
    have hu2_20 : u2.getReg .x20 = (CellStaging64.basis r1 k2).pointer heap := by
      simp only [u2, eu_sw_b2b, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      rw [show u2d.getReg .x29 = BitVec.ofNat 64 heap by
            simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u2c.getReg .x29 = u2b.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
            simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap],
        show u2d.getReg .x6 = BitVec.ofNat 64 (Kind.basis.base + 16) by simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2c_6],
        show u2d.getReg .x5 = BitVec.ofNat 64 168 by simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2c_5],
        show u2d.getReg .x4 = BitVec.ofNat 64 r1 by simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u2d.getReg .x2 = BitVec.ofNat 64 k2 by
            simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u2c.getReg .x2 = u2b.getReg .x2 from (getReg_setPC _ _ .x2).trans (AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide))]
            simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap r1 k2 hr1 (by omega)
    have hu2_len : Digit32Cell.usedLength u2 ((CellStaging64.basis r2 k2).pointer heap) ≤ 19 :=
      (hu2_real _ hb2_pl).1.fits
    obtain ⟨m2, sm2, cm2, cCp2, hm2_pc, hm2_real, hm2_ctrl, hm2_reg, hm2_fr, hsm2, hcm2⟩ :=
      w6_eu_copy hs hkp hp 4770 (BitVec.ofNat 21 2090280) u2 v1 (CellStaging64.basis r2 k2) (CellStaging64.basis r1 k2)
        (by decide) (euA_code_at cfg 4770 123 rfl (by decide) _ rfl) rfl (by decide)
        hu2_real hb2_pl hb1_pl hu2_18 hu2_20 hu2_len
    let v2 := CellHeap64.assign v1 (CellStaging64.basis r1 k2) (v1 (CellStaging64.basis r2 k2))
    have hm2_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m2.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm2_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((getMem_of_mem_eq hu2_mem _).trans (hm1_w6 off hoff))
    have hm2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → m2.getReg r = s.getReg r := fun r hr =>
      (hm2_reg r hr).trans (by
        rw [show u2.getReg r = u2d.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u2d.getReg r = u2c.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        rw [show u2c.getReg r = u2b.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u2b.getReg r = m1.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        exact hm1_keep r hr)
    -- Copy 3 (`4771..4792`): basis r2 k2 := wide 1
    have cK2_3 := w6_eu_ld_es hs hkp hp 4771 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4771 124 rfl (by decide) _ rfl) (euA_code_at cfg 4772 125 rfl (by decide) _ rfl)
      (euA_code_at cfg 4773 126 rfl (by decide) _ rfl) (euA_code_at cfg 4774 127 rfl (by decide) _ rfl)
      m2 hm2_pc ((hm2_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 k2)
      ((hm2_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u3a := (m2.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4775)
    have cB3a := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4775)
      eu_sw_w1_18 (by decide) (euA_code_slice cfg 128 5 (by decide) _ eu_sw_b3a_eq) (by decide) u3a rfl
    let u3b := (AluFast.execAluList u3a eu_sw_w1_18).setPC (pcAt 4780)
    have cR2_3 := w6_eu_ld_es hs hkp hp 4780 ES_R2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4780 133 rfl (by decide) _ rfl) (euA_code_at cfg 4781 134 rfl (by decide) _ rfl)
      (euA_code_at cfg 4782 135 rfl (by decide) _ rfl) (euA_code_at cfg 4783 136 rfl (by decide) _ rfl)
      u3b rfl (by
        rw [show u3b.getReg .x28 = u3a.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm2_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 r2) (by
        simp only [u3b, u3a, getMem_setPC, AluFast.getMem_execAluList, getMem_setReg]
        exact (hm2_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let u3c := (u3b.setReg .x4 (BitVec.ofNat 64 r2)).setPC (pcAt 4784)
    have cB3b := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4784)
      eu_sw_b3b (by decide) (euA_code_slice cfg 137 8 (by decide) _ eu_sw_b3b_eq) (by decide) u3c rfl
    let u3 := (AluFast.execAluList u3c eu_sw_b3b).setPC (pcAt 4792)
    have hu3_mem : u3.mem = m2.mem := by simp [u3, u3c, u3b, u3a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu3_real : Realizes u3 heap v2 := realizes_of_memory hm2_real hu3_mem
    have hu3_18 : u3.getReg .x18 = (CellReduction64.wide 1).pointer heap := by
      rw [show u3.getReg .x18 = u3c.getReg .x18 from (getReg_setPC _ _ .x18).trans (AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide))]
      simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      simp only [u3b, eu_sw_w1_18, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      rw [show u3a.getReg .x29 = BitVec.ofNat 64 heap by simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm2_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap]]
      exact eu_ptr_wide_bv heap 1
    have hu3_20 : u3.getReg .x20 = (CellStaging64.basis r2 k2).pointer heap := by
      simp only [u3, eu_sw_b3b, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      rw [show u3c.getReg .x29 = BitVec.ofNat 64 heap by
            simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u3b.getReg .x29 = u3a.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
            simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm2_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap],
        show u3c.getReg .x4 = BitVec.ofNat 64 r2 by simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u3c.getReg .x2 = BitVec.ofNat 64 k2 by
            simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u3b.getReg .x2 = u3a.getReg .x2 from (getReg_setPC _ _ .x2).trans (AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide))]
            simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap r2 k2 hr2 (by omega)
    have hv2_w1_abs : |v2 (CellReduction64.wide 1)| < (2 : Int) ^ (32 * 19) := by
      have heq : v2 (CellReduction64.wide 1) = vals (CellStaging64.basis r1 k2) := by
        simp [v2, v1, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
      rw [heq]; exact eu_abs_lt_of_realizes hreal hb1_pl
    have hu3_len : Digit32Cell.usedLength u3 ((CellReduction64.wide 1).pointer heap) ≤ 19 :=
      eu_usedLength_le_of_abs hu3_real hw1_pl (by decide) hv2_w1_abs
    obtain ⟨m3, sm3, cm3, cCp3, hm3_pc, hm3_real, hm3_ctrl, hm3_reg, hm3_fr, hsm3, hcm3⟩ :=
      w6_eu_copy hs hkp hp 4792 (BitVec.ofNat 21 2090192) u3 v2 (CellReduction64.wide 1) (CellStaging64.basis r2 k2)
        (by decide) (euA_code_at cfg 4792 145 rfl (by decide) _ rfl) rfl (by decide)
        hu3_real hw1_pl hb2_pl hu3_18 hu3_20 hu3_len
    let v3 := CellHeap64.assign v2 (CellStaging64.basis r2 k2) (v2 (CellReduction64.wide 1))
    have hm3_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m3.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm3_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((getMem_of_mem_eq hu3_mem _).trans (hm2_w6 off hoff))
    have hm3_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → m3.getReg r = s.getReg r := fun r hr =>
      (hm3_reg r hr).trans (by
        rw [show u3.getReg r = u3c.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u3c.getReg r = u3b.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        rw [show u3b.getReg r = u3a.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u3a.getReg r = m2.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        exact hm2_keep r hr)
    -- Increment k2 (`4793..4802`)
    have cK2_inc := w6_eu_ld_es hs hkp hp 4793 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4793 146 rfl (by decide) _ rfl) (euA_code_at cfg 4794 147 rfl (by decide) _ rfl)
      (euA_code_at cfg 4795 148 rfl (by decide) _ rfl) (euA_code_at cfg 4796 149 rfl (by decide) _ rfl)
      m3 hm3_pc ((hm3_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 k2)
      ((hm3_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let m3a := (m3.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4797)
    have cAdd1 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (euA_code_at cfg 4797 150 rfl (by decide) _ rfl) m3a rfl
      (val := BitVec.ofNat 64 (k2 + 1)) (by simp only [m3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 1) (by decide), ← BitVec.ofNat_add])
    let m3b := (m3a.setReg .x2 (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 4798)
    have cSdK2 := w6_eu_sd_es hs hkp hp 4798 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4798 151 rfl (by decide) _ rfl) (euA_code_at cfg 4799 152 rfl (by decide) _ rfl)
      (euA_code_at cfg 4800 153 rfl (by decide) _ rfl) (euA_code_at cfg 4801 154 rfl (by decide) _ rfl)
      m3b rfl (by simp only [m3b, m3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm3_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 (k2 + 1)) (by simp only [m3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let m3c := ((m3b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)).setMem
      (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 4802)
    have cJ := w6_step_jal_x0 (regions := regs) (by decide) _
      (euA_code_at cfg 4802 155 rfl (by decide) _ rfl) m3c rfl
      (by decide : pcAt 4802 + signExtend21 (BitVec.ofNat 21 2096828) = pcAt 4721)
    let mNext := m3c.setPC (pcAt 4721)
    have hK2_off : W6_EU_SCR + ES_K2 + 8 ≤ W6_EXTRA_BYTES := w6_eu_scr_ok (by decide)
    have hmNext_real : Realizes mNext heap v3 := by
      have hm3b_real : Realizes (m3b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)) heap v3 :=
        realizes_of_memory hm3_real (by simp [m3b, m3a, mem_setPC, mem_setReg_eq])
      exact realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide) hm3b_real) (by simp [mNext, m3c, mem_setPC, heap]; rfl)
    have hmNext_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        mNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne_k => by
      simp only [mNext, m3c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff hK2_off hne_k)]
      simp only [m3b, m3a, getMem_setPC, getMem_setReg]; exact hm3_w6 off hoff
    have hmNext_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → mNext.getReg r = s.getReg r := fun r hr => by
      rw [show mNext.getReg r = m3.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mNext, m3c, m3b, m3a, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
      exact hm3_keep r hr
    obtain ⟨t, st', cy', vals', cRest, ht_pc, ht_real, ht_vals, ht_ctrl, ht_reg, ht_w6, hst', hcy'⟩ :=
      ih (k2 + 1) (by omega) mNext v3 rfl
        ((hmNext_keep .x28 (Or.inl rfl)).trans hx28) ((hmNext_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
        hmNext_real
        ((hmNext_w6 (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
        ((hmNext_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_K2; omega)).trans hR1)
        ((hmNext_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_K2; omega)).trans hR2)
        (by simp only [mNext, m3c, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq) (by omega)
    have cIter := ((((((((((((((((((cLd.trans cN).trans cBr).trans cR1_a).trans cB1).trans cCp1).trans cK2_2).trans cR2_2).trans cB2a).trans cR1_2).trans cB2b).trans cCp2).trans cK2_3).trans cB3a).trans cR2_3).trans cB3b).trans cCp3).trans cK2_inc).trans cAdd1).trans (cSdK2.trans cJ)
    have hv3_eq : v3 = CellHeap64.assign (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.basis r1 k2)))
        (CellStaging64.basis r1 k2) (vals (CellStaging64.basis r2 k2)))
        (CellStaging64.basis r2 k2) (vals (CellStaging64.basis r1 k2)) := by
      have h1 : v1 (CellStaging64.basis r2 k2) = vals (CellStaging64.basis r2 k2) := by
        simp [v1, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
      have h2 : v2 (CellReduction64.wide 1) = vals (CellStaging64.basis r1 k2) := by
        simp [v2, v1, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
      dsimp only [v3]; rw [h2]; dsimp only [v2]; rw [h1]
    have hctrl_iter : ControlFrame s mNext heap := fun slot hsl => by
      simp only [mNext, m3c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 hK2_off hsl))]
      simp only [m3b, m3a, getMem_setPC, getMem_setReg]
      exact (hm3_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu3_mem _]; exact (hm2_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu2_mem _]; exact (hm1_ctrl slot hsl).trans (getMem_of_mem_eq hu1_mem _)))
    refine ⟨t, _, _, vals', cIter.trans cRest, ht_pc, ht_real,
      fun cell hnw => (ht_vals cell hnw).trans (by rw [hv3_eq]; exact swap_basis_assign_eq hr1 hr2 hne hk_lt hn cell hnw),
      fun slot hsl => (ht_ctrl slot hsl).trans (hctrl_iter slot hsl),
      fun r hr => (ht_reg r hr).trans (hmNext_keep r hr),
      fun off hoff hne_k => (ht_w6 off hoff hne_k).trans (hmNext_w6 off hoff hne_k),
      ?_, ?_⟩
    · have h1 : eu_sw_b1.length = 13 := rfl; have h2 : eu_sw_b2a.length = 8 := rfl
      have h3 : eu_sw_b2b.length = 5 := rfl; have h4 : eu_sw_w1_18.length = 5 := rfl
      have h5 : eu_sw_b3b.length = 8 := rfl
      dsimp only [heap] at hu1_len hu2_len hu3_len; rw [h1, h2, h3, h4, h5]; omega
    · have h1 : AluFast.aluCycles eu_sw_b1 = 14 := rfl; have h2 : AluFast.aluCycles eu_sw_b2a = 9 := rfl
      have h3 : AluFast.aluCycles eu_sw_b2b = 6 := rfl; have h4 : AluFast.aluCycles eu_sw_w1_18 = 5 := rfl
      have h5 : AluFast.aluCycles eu_sw_b3b = 9 := rfl
      dsimp only [heap] at hu1_len hu2_len hu3_len; rw [h1, h2, h3, h4, h5]; omega

private theorem swrn_n_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (r1 r2 m k2 : Nat) (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2)
    (hm : m ≤ 1024) (hk2 : k2 ≤ m)
    (s : State) (vals : Heap)
    (hpc : s.pc = pcAt 4807)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hR1 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R1) = BitVec.ofNat 64 r1)
    (hR2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R2) = BitVec.ofNat 64 r2)
    (hNL : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_NULEN) = BitVec.ofNat 64 m)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 k2) :
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 4895 ∧
      Realizes t (w6Heap cfg p k a b) vals' ∧
      (∀ cell, cell ≠ CellReduction64.wide 1 → vals' cell = swapNuFrom vals r1 r2 k2 m cell) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        t.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off)) ∧
      st ≤ 700000 * (m - k2) + 9 ∧ cy ≤ 700000 * (m - k2) + 9 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  generalize hrem_eq : m - k2 = rem
  induction rem generalizing k2 s vals with
  | zero =>
    have hkeq : k2 = m := by omega
    subst k2
    have cLd := w6_eu_ld_es hs hkp hp 4807 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4807 160 rfl (by decide) _ rfl) (euA_code_at cfg 4808 161 rfl (by decide) _ rfl)
      (euA_code_at cfg 4809 162 rfl (by decide) _ rfl) (euA_code_at cfg 4810 163 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 m) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 m)).setPC (pcAt 4811)
    have cM := w6_eu_ld_es hs hkp hp 4811 ES_NULEN .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4811 164 rfl (by decide) _ rfl) (euA_code_at cfg 4812 165 rfl (by decide) _ rfl)
      (euA_code_at cfg 4813 166 rfl (by decide) _ rfl) (euA_code_at cfg 4814 167 rfl (by decide) _ rfl)
      s1 rfl (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (BitVec.ofNat 64 m) (by simp [s1, getMem_setPC, getMem_setReg, hNL])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 m)).setPC (pcAt 4815)
    have cBr := w6_step_bge_ge (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 4815 168 rfl (by decide) _ rfl) s2 rfl
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _)
      (by decide : pcAt 4815 + signExtend13 (BitVec.ofNat 13 320) = pcAt 4895)
    refine ⟨s2.setPC (pcAt 4895), 9, 9, vals, (cLd.trans cM).trans cBr, rfl,
      realizes_of_memory hreal (by simp [s2, s1, mem_setPC, mem_setReg_eq]),
      fun cell _ => by cases cell with | mk k i => cases k <;> (simp only [swapNuFrom]; try (split_ifs <;> first | rfl | omega)),
      fun slot _ => by simp [s2, s1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl | rfl | rfl <;> simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp [s2, s1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ rem ih =>
    have hk_lt : k2 < m := by omega
    have hn1_pl : (CellStaging64.nu r1 k2).placed := by change 1024 * r1 + k2 < 1024 * 1024; omega
    have hn2_pl : (CellStaging64.nu r2 k2).placed := by change 1024 * r2 + k2 < 1024 * 1024; omega
    have hw1_pl : (CellReduction64.wide 1).placed := by change 1 < 4; decide
    have cLd := w6_eu_ld_es hs hkp hp 4807 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4807 160 rfl (by decide) _ rfl) (euA_code_at cfg 4808 161 rfl (by decide) _ rfl)
      (euA_code_at cfg 4809 162 rfl (by decide) _ rfl) (euA_code_at cfg 4810 163 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 k2) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4811)
    have cM := w6_eu_ld_es hs hkp hp 4811 ES_NULEN .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4811 164 rfl (by decide) _ rfl) (euA_code_at cfg 4812 165 rfl (by decide) _ rfl)
      (euA_code_at cfg 4813 166 rfl (by decide) _ rfl) (euA_code_at cfg 4814 167 rfl (by decide) _ rfl)
      s1 rfl (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (BitVec.ofNat 64 m) (by simp [s1, getMem_setPC, getMem_setReg, hNL])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 m)).setPC (pcAt 4815)
    have hslt_k2m : BitVec.slt (BitVec.ofNat 64 k2) (BitVec.ofNat 64 m) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        if_pos (by omega), if_pos (by omega)]; omega
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 4815 168 rfl (by decide) _ rfl) s2 rfl
      (by simp [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hslt_k2m])
    -- Copy 1 (`4816..4834`): wide 1 := nu r1 k2
    have cR1_a := w6_eu_ld_es hs hkp hp 4816 ES_R1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4816 169 rfl (by decide) _ rfl) (euA_code_at cfg 4817 170 rfl (by decide) _ rfl)
      (euA_code_at cfg 4818 171 rfl (by decide) _ rfl) (euA_code_at cfg 4819 172 rfl (by decide) _ rfl)
      (s2.setPC (pcAt 4816)) rfl (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (BitVec.ofNat 64 r1) (by simp [s2, s1, getMem_setPC, getMem_setReg, hR1])
    let u1a := ((s2.setPC (pcAt 4816)).setReg .x4 (BitVec.ofNat 64 r1)).setPC (pcAt 4820)
    have cN1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4820)
      eu_sw_n1 (by decide) (euA_code_slice cfg 173 14 (by decide) _ eu_sw_n1_eq) (by decide) u1a rfl
    let u1 := (AluFast.execAluList u1a eu_sw_n1).setPC (pcAt 4834)
    have hu1_mem : u1.mem = s.mem := by simp [u1, u1a, s2, s1, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu1_real : Realizes u1 heap vals := realizes_of_memory hreal hu1_mem
    have hu1_18 : u1.getReg .x18 = (CellStaging64.nu r1 k2).pointer heap := by
      simp only [u1, eu_sw_n1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      rw [show u1a.getReg .x29 = BitVec.ofNat 64 heap by simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap],
        show u1a.getReg .x4 = BitVec.ofNat 64 r1 by simp only [u1a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u1a.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap r1 k2 hr1 (by omega)
    have hu1_20 : u1.getReg .x20 = (CellReduction64.wide 1).pointer heap := by
      simp only [u1, eu_sw_n1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      rw [show u1a.getReg .x29 = BitVec.ofNat 64 heap by simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]]
      exact eu_ptr_wide_bv heap 1
    have hu1_len : Digit32Cell.usedLength u1 ((CellStaging64.nu r1 k2).pointer heap) ≤ 35137 :=
      (hu1_real _ hn1_pl).1.fits
    obtain ⟨m1, sm1, cm1, cCp1, hm1_pc, hm1_real, hm1_ctrl, hm1_reg, hm1_fr, hsm1, hcm1⟩ :=
      w6_eu_copy hs hkp hp 4834 (BitVec.ofNat 21 2090024) u1 vals (CellStaging64.nu r1 k2) (CellReduction64.wide 1)
        (by decide) (euA_code_at cfg 4834 187 rfl (by decide) _ rfl) rfl (by decide)
        hu1_real hn1_pl hw1_pl hu1_18 hu1_20 (hu1_len.trans (by decide))
    let v1 := CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.nu r1 k2))
    have hm1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m1.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm1_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (getMem_of_mem_eq hu1_mem _)
    have hm1_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → m1.getReg r = s.getReg r := fun r hr =>
      (hm1_reg r hr).trans (by
        rw [show u1.getReg r = u1a.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rcases hr with rfl | rfl | rfl <;> simp only [u1a, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    -- Copy 2 (`4835..4861`): nu r1 k2 := nu r2 k2
    have cK2_2 := w6_eu_ld_es hs hkp hp 4835 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4835 188 rfl (by decide) _ rfl) (euA_code_at cfg 4836 189 rfl (by decide) _ rfl)
      (euA_code_at cfg 4837 190 rfl (by decide) _ rfl) (euA_code_at cfg 4838 191 rfl (by decide) _ rfl)
      m1 hm1_pc ((hm1_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 k2)
      ((hm1_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u2a := (m1.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4839)
    have cR2_2 := w6_eu_ld_es hs hkp hp 4839 ES_R2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4839 192 rfl (by decide) _ rfl) (euA_code_at cfg 4840 193 rfl (by decide) _ rfl)
      (euA_code_at cfg 4841 194 rfl (by decide) _ rfl) (euA_code_at cfg 4842 195 rfl (by decide) _ rfl)
      u2a rfl (by simp only [u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 r2)
      (by simp [u2a, getMem_setPC, getMem_setReg]; exact (hm1_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let u2b := (u2a.setReg .x4 (BitVec.ofNat 64 r2)).setPC (pcAt 4843)
    have cN2a := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4843)
      eu_sw_n2a (by decide) (euA_code_slice cfg 196 9 (by decide) _ eu_sw_n2a_eq) (by decide) u2b rfl
    let u2c := (AluFast.execAluList u2b eu_sw_n2a).setPC (pcAt 4852)
    have cR1_2 := w6_eu_ld_es hs hkp hp 4852 ES_R1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4852 205 rfl (by decide) _ rfl) (euA_code_at cfg 4853 206 rfl (by decide) _ rfl)
      (euA_code_at cfg 4854 207 rfl (by decide) _ rfl) (euA_code_at cfg 4855 208 rfl (by decide) _ rfl)
      u2c rfl (by
        rw [show u2c.getReg .x28 = u2b.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 r1) (by
        simp only [u2c, u2b, u2a, getMem_setPC, AluFast.getMem_execAluList, getMem_setReg]
        exact (hm1_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide))).trans hR1)
    let u2d := (u2c.setReg .x4 (BitVec.ofNat 64 r1)).setPC (pcAt 4856)
    have cN2b := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4856)
      eu_sw_n2b (by decide) (euA_code_slice cfg 209 5 (by decide) _ eu_sw_n2b_eq) (by decide) u2d rfl
    let u2 := (AluFast.execAluList u2d eu_sw_n2b).setPC (pcAt 4861)
    have hu2_mem : u2.mem = m1.mem := by simp [u2, u2d, u2c, u2b, u2a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu2_real : Realizes u2 heap v1 := realizes_of_memory hm1_real hu2_mem
    have hu2c_18 : u2c.getReg .x18 = (CellStaging64.nu r2 k2).pointer heap := by
      simp only [u2c, eu_sw_n2a, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      rw [show u2b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap],
        show u2b.getReg .x4 = BitVec.ofNat 64 r2 by simp only [u2b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u2b.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap r2 k2 hr2 (by omega)
    have hu2c_5 : u2c.getReg .x5 = BitVec.ofNat 64 Kind.determinant.stride := by
      simp only [u2c, eu_sw_n2a, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const]
    have hu2c_6 : u2c.getReg .x6 = BitVec.ofNat 64 (Kind.nu.base + 16) := by
      simp only [u2c, eu_sw_n2a, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, nu_base_const]
    have hu2_18 : u2.getReg .x18 = (CellStaging64.nu r2 k2).pointer heap := by
      rw [show u2.getReg .x18 = u2d.getReg .x18 from (getReg_setPC _ _ .x18).trans (AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide))]
      simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu2c_18
    have hu2_20 : u2.getReg .x20 = (CellStaging64.nu r1 k2).pointer heap := by
      simp only [u2, eu_sw_n2b, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte]
      rw [show u2d.getReg .x29 = BitVec.ofNat 64 heap by
            simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u2c.getReg .x29 = u2b.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
            simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm1_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap],
        show u2d.getReg .x6 = BitVec.ofNat 64 (Kind.nu.base + 16) by simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2c_6],
        show u2d.getReg .x5 = BitVec.ofNat 64 Kind.determinant.stride by simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2c_5],
        show u2d.getReg .x4 = BitVec.ofNat 64 r1 by simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u2d.getReg .x2 = BitVec.ofNat 64 k2 by
            simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u2c.getReg .x2 = u2b.getReg .x2 from (getReg_setPC _ _ .x2).trans (AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide))]
            simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap r1 k2 hr1 (by omega)
    have hu2_len : Digit32Cell.usedLength u2 ((CellStaging64.nu r2 k2).pointer heap) ≤ 35137 :=
      (hu2_real _ hn2_pl).1.fits
    obtain ⟨m2, sm2, cm2, cCp2, hm2_pc, hm2_real, hm2_ctrl, hm2_reg, hm2_fr, hsm2, hcm2⟩ :=
      w6_eu_copy hs hkp hp 4861 (BitVec.ofNat 21 2089916) u2 v1 (CellStaging64.nu r2 k2) (CellStaging64.nu r1 k2)
        (by decide) (euA_code_at cfg 4861 214 rfl (by decide) _ rfl) rfl (by decide)
        hu2_real hn2_pl hn1_pl hu2_18 hu2_20 hu2_len
    let v2 := CellHeap64.assign v1 (CellStaging64.nu r1 k2) (v1 (CellStaging64.nu r2 k2))
    have hm2_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m2.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm2_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((getMem_of_mem_eq hu2_mem _).trans (hm1_w6 off hoff))
    have hm2_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → m2.getReg r = s.getReg r := fun r hr =>
      (hm2_reg r hr).trans (by
        rw [show u2.getReg r = u2d.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u2d.getReg r = u2c.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u2d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        rw [show u2c.getReg r = u2b.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u2b.getReg r = m1.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u2b, u2a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        exact hm1_keep r hr)
    -- Copy 3 (`4862..4884`): nu r2 k2 := wide 1
    have cK2_3 := w6_eu_ld_es hs hkp hp 4862 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4862 215 rfl (by decide) _ rfl) (euA_code_at cfg 4863 216 rfl (by decide) _ rfl)
      (euA_code_at cfg 4864 217 rfl (by decide) _ rfl) (euA_code_at cfg 4865 218 rfl (by decide) _ rfl)
      m2 hm2_pc ((hm2_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 k2)
      ((hm2_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u3a := (m2.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4866)
    have cN3a := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4866)
      eu_sw_w1_18 (by decide) (euA_code_slice cfg 219 5 (by decide) _ eu_sw_n3a_eq) (by decide) u3a rfl
    let u3b := (AluFast.execAluList u3a eu_sw_w1_18).setPC (pcAt 4871)
    have cR2_3 := w6_eu_ld_es hs hkp hp 4871 ES_R2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4871 224 rfl (by decide) _ rfl) (euA_code_at cfg 4872 225 rfl (by decide) _ rfl)
      (euA_code_at cfg 4873 226 rfl (by decide) _ rfl) (euA_code_at cfg 4874 227 rfl (by decide) _ rfl)
      u3b rfl (by
        rw [show u3b.getReg .x28 = u3a.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm2_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 r2) (by
        simp only [u3b, u3a, getMem_setPC, AluFast.getMem_execAluList, getMem_setReg]
        exact (hm2_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let u3c := (u3b.setReg .x4 (BitVec.ofNat 64 r2)).setPC (pcAt 4875)
    have cN3b := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 4875)
      eu_sw_n3b (by decide) (euA_code_slice cfg 228 9 (by decide) _ eu_sw_n3b_eq) (by decide) u3c rfl
    let u3 := (AluFast.execAluList u3c eu_sw_n3b).setPC (pcAt 4884)
    have hu3_mem : u3.mem = m2.mem := by simp [u3, u3c, u3b, u3a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu3_real : Realizes u3 heap v2 := realizes_of_memory hm2_real hu3_mem
    have hu3_18 : u3.getReg .x18 = (CellReduction64.wide 1).pointer heap := by
      rw [show u3.getReg .x18 = u3c.getReg .x18 from (getReg_setPC _ _ .x18).trans (AluFast.getReg_execAluList_not_mem _ _ .x18 (by decide))]
      simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
      simp only [u3b, eu_sw_w1_18, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      rw [show u3a.getReg .x29 = BitVec.ofNat 64 heap by simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm2_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap]]
      exact eu_ptr_wide_bv heap 1
    have hu3_20 : u3.getReg .x20 = (CellStaging64.nu r2 k2).pointer heap := by
      simp only [u3, eu_sw_n3b, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      rw [show u3c.getReg .x29 = BitVec.ofNat 64 heap by
            simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u3b.getReg .x29 = u3a.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
            simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm2_keep .x29 (Or.inr (Or.inl rfl))).trans hx29, heap],
        show u3c.getReg .x4 = BitVec.ofNat 64 r2 by simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u3c.getReg .x2 = BitVec.ofNat 64 k2 by
            simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            rw [show u3b.getReg .x2 = u3a.getReg .x2 from (getReg_setPC _ _ .x2).trans (AluFast.getReg_execAluList_not_mem _ _ .x2 (by decide))]
            simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap r2 k2 hr2 (by omega)
    have hv2_w1_abs : |v2 (CellReduction64.wide 1)| < (2 : Int) ^ (32 * 35137) := by
      have heq : v2 (CellReduction64.wide 1) = vals (CellStaging64.nu r1 k2) := by
        simp [v2, v1, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
      rw [heq]; exact eu_abs_lt_of_realizes hreal hn1_pl
    have hu3_len : Digit32Cell.usedLength u3 ((CellReduction64.wide 1).pointer heap) ≤ 35137 :=
      eu_usedLength_le_of_abs hu3_real hw1_pl (by decide) hv2_w1_abs
    obtain ⟨m3, sm3, cm3, cCp3, hm3_pc, hm3_real, hm3_ctrl, hm3_reg, hm3_fr, hsm3, hcm3⟩ :=
      w6_eu_copy hs hkp hp 4884 (BitVec.ofNat 21 2089824) u3 v2 (CellReduction64.wide 1) (CellStaging64.nu r2 k2)
        (by decide) (euA_code_at cfg 4884 237 rfl (by decide) _ rfl) rfl (by decide)
        hu3_real hw1_pl hn2_pl hu3_18 hu3_20 hu3_len
    let v3 := CellHeap64.assign v2 (CellStaging64.nu r2 k2) (v2 (CellReduction64.wide 1))
    have hm3_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m3.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm3_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((getMem_of_mem_eq hu3_mem _).trans (hm2_w6 off hoff))
    have hm3_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → m3.getReg r = s.getReg r := fun r hr =>
      (hm3_reg r hr).trans (by
        rw [show u3.getReg r = u3c.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u3c.getReg r = u3b.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        rw [show u3b.getReg r = u3a.getReg r from (getReg_setPC _ _ r).trans (AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl | rfl | rfl <;> decide))]
        rw [show u3a.getReg r = m2.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [u3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
        exact hm2_keep r hr)
    -- Increment k2 (`4885..4894`)
    have cK2_inc := w6_eu_ld_es hs hkp hp 4885 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4885 238 rfl (by decide) _ rfl) (euA_code_at cfg 4886 239 rfl (by decide) _ rfl)
      (euA_code_at cfg 4887 240 rfl (by decide) _ rfl) (euA_code_at cfg 4888 241 rfl (by decide) _ rfl)
      m3 hm3_pc ((hm3_keep .x28 (Or.inl rfl)).trans hx28) (BitVec.ofNat 64 k2)
      ((hm3_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let m3a := (m3.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4889)
    have cAdd1 := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (euA_code_at cfg 4889 242 rfl (by decide) _ rfl) m3a rfl
      (val := BitVec.ofNat 64 (k2 + 1)) (by simp only [m3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 1) (by decide), ← BitVec.ofNat_add])
    let m3b := (m3a.setReg .x2 (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 4890)
    have cSdK2 := w6_eu_sd_es hs hkp hp 4890 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4890 243 rfl (by decide) _ rfl) (euA_code_at cfg 4891 244 rfl (by decide) _ rfl)
      (euA_code_at cfg 4892 245 rfl (by decide) _ rfl) (euA_code_at cfg 4893 246 rfl (by decide) _ rfl)
      m3b rfl (by simp only [m3b, m3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hm3_keep .x28 (Or.inl rfl)).trans hx28])
      (BitVec.ofNat 64 (k2 + 1)) (by simp only [m3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let m3c := ((m3b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)).setMem
      (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 4894)
    have cJ := w6_step_jal_x0 (regions := regs) (by decide) _
      (euA_code_at cfg 4894 247 rfl (by decide) _ rfl) m3c rfl
      (by decide : pcAt 4894 + signExtend21 (BitVec.ofNat 21 2096804) = pcAt 4807)
    let mNext := m3c.setPC (pcAt 4807)
    have hK2_off : W6_EU_SCR + ES_K2 + 8 ≤ W6_EXTRA_BYTES := w6_eu_scr_ok (by decide)
    have hmNext_real : Realizes mNext heap v3 := by
      have hm3b_real : Realizes (m3b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)) heap v3 :=
        realizes_of_memory hm3_real (by simp [m3b, m3a, mem_setPC, mem_setReg_eq])
      exact realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide) hm3b_real) (by simp [mNext, m3c, mem_setPC, heap]; rfl)
    have hmNext_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        mNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne_k => by
      simp only [mNext, m3c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff hK2_off hne_k)]
      simp only [m3b, m3a, getMem_setPC, getMem_setReg]; exact hm3_w6 off hoff
    have hmNext_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → mNext.getReg r = s.getReg r := fun r hr => by
      rw [show mNext.getReg r = m3.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mNext, m3c, m3b, m3a, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
      exact hm3_keep r hr
    obtain ⟨t, st', cy', vals', cRest, ht_pc, ht_real, ht_vals, ht_ctrl, ht_reg, ht_w6, hst', hcy'⟩ :=
      ih (k2 + 1) (by omega) mNext v3 rfl
        ((hmNext_keep .x28 (Or.inl rfl)).trans hx28) ((hmNext_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
        hmNext_real
        ((hmNext_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_K2; omega)).trans hR1)
        ((hmNext_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_K2; omega)).trans hR2)
        ((hmNext_w6 (W6_EU_SCR + ES_NULEN) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_K2; omega)).trans hNL)
        (by simp only [mNext, m3c, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq) (by omega)
    have cIter := ((((((((((((((((((cLd.trans cM).trans cBr).trans cR1_a).trans cN1).trans cCp1).trans cK2_2).trans cR2_2).trans cN2a).trans cR1_2).trans cN2b).trans cCp2).trans cK2_3).trans cN3a).trans cR2_3).trans cN3b).trans cCp3).trans cK2_inc).trans cAdd1).trans (cSdK2.trans cJ)
    have hv3_eq : v3 = CellHeap64.assign (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 1) (vals (CellStaging64.nu r1 k2)))
        (CellStaging64.nu r1 k2) (vals (CellStaging64.nu r2 k2)))
        (CellStaging64.nu r2 k2) (vals (CellStaging64.nu r1 k2)) := by
      have h1 : v1 (CellStaging64.nu r2 k2) = vals (CellStaging64.nu r2 k2) := by
        simp [v1, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
      have h2 : v2 (CellReduction64.wide 1) = vals (CellStaging64.nu r1 k2) := by
        simp [v2, v1, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
      dsimp only [v3]; rw [h2]; dsimp only [v2]; rw [h1]
    have hctrl_iter : ControlFrame s mNext heap := fun slot hsl => by
      simp only [mNext, m3c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 hK2_off hsl))]
      simp only [m3b, m3a, getMem_setPC, getMem_setReg]
      exact (hm3_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu3_mem _]; exact (hm2_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu2_mem _]; exact (hm1_ctrl slot hsl).trans (getMem_of_mem_eq hu1_mem _)))
    refine ⟨t, _, _, vals', cIter.trans cRest, ht_pc, ht_real,
      fun cell hnw => (ht_vals cell hnw).trans (by rw [hv3_eq]; exact swap_nu_assign_eq hr1 hr2 hne hk_lt hm cell hnw),
      fun slot hsl => (ht_ctrl slot hsl).trans (hctrl_iter slot hsl),
      fun r hr => (ht_reg r hr).trans (hmNext_keep r hr),
      fun off hoff hne_k => (ht_w6 off hoff hne_k).trans (hmNext_w6 off hoff hne_k),
      ?_, ?_⟩
    · have h1 : eu_sw_n1.length = 14 := rfl; have h2 : eu_sw_n2a.length = 9 := rfl
      have h3 : eu_sw_n2b.length = 5 := rfl; have h4 : eu_sw_w1_18.length = 5 := rfl
      have h5 : eu_sw_n3b.length = 9 := rfl
      dsimp only [heap] at hu1_len hu2_len hu3_len; rw [h1, h2, h3, h4, h5]; omega
    · have h1 : AluFast.aluCycles eu_sw_n1 = 15 := rfl; have h2 : AluFast.aluCycles eu_sw_n2a = 10 := rfl
      have h3 : AluFast.aluCycles eu_sw_n2b = 6 := rfl; have h4 : AluFast.aluCycles eu_sw_w1_18 = 5 := rfl
      have h5 : AluFast.aluCycles eu_sw_n3b = 10 := rfl
      dsimp only [heap] at hu1_len hu2_len hu3_len; rw [h1, h2, h3, h4, h5]; omega

/-- Swaps `basis[r1/r2, 0..n-1]` and `nu[r1/r2, 0..nu_len-1]` (`4701..4899`). -/
theorem w6_swap_row_and_nu_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (vals : Heap) (r1 r2 n nuLen : Nat) (retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_swap_row_and_nu)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 r1) (hx11 : s.getReg .x11 = BitVec.ofNat 64 r2)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 nuLen)
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hn : n ≤ 1024) (hnl : nuLen ≤ 1024)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n) :
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = retPC ∧
      Realizes t (w6Heap cfg p k a b) vals' ∧
      (∀ cell, cell ≠ CellReduction64.wide 1 →
        vals' cell = swapNuFrom (swapBasisFrom vals r1 r2 0 n) r1 r2 0 nuLen cell) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → (off < W6_EU_SCR + 48 ∨ W6_EU_SCR + 128 ≤ off) →
        t.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off)) ∧
      st ≤ 500 * n + 700000 * nuLen + 60 ∧ cy ≤ 500 * n + 700000 * nuLen + 60 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
  have hf := hs.layout_facts hkp hp
  have hscr : W6_EU_SCR + 128 ≤ W6_EXTRA_BYTES := by have := w6_eu_scr_val; have := w6_extra_bytes_val; omega
  -- 5 prologue sd_es (`4701..4720`)
  have cS0 := w6_eu_sd_es hs hkp hp 4701 ES_RA1 .x1 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4701 54 rfl (by decide) _ rfl) (euA_code_at cfg 4702 55 rfl (by decide) _ rfl)
    (euA_code_at cfg 4703 56 rfl (by decide) _ rfl) (euA_code_at cfg 4704 57 rfl (by decide) _ rfl)
    s hpc hx28 retPC hx1
  let p1 := ((s.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_RA1) retPC).setPC (pcAt 4705)
  have cS1 := w6_eu_sd_es hs hkp hp 4705 ES_R1 .x10 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4705 58 rfl (by decide) _ rfl) (euA_code_at cfg 4706 59 rfl (by decide) _ rfl)
    (euA_code_at cfg 4707 60 rfl (by decide) _ rfl) (euA_code_at cfg 4708 61 rfl (by decide) _ rfl)
    p1 rfl (by simp only [p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 r1) (by simp only [p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10])
  let p2 := ((p1.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_R1) (BitVec.ofNat 64 r1)).setPC (pcAt 4709)
  have cS2 := w6_eu_sd_es hs hkp hp 4709 ES_R2 .x11 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4709 62 rfl (by decide) _ rfl) (euA_code_at cfg 4710 63 rfl (by decide) _ rfl)
    (euA_code_at cfg 4711 64 rfl (by decide) _ rfl) (euA_code_at cfg 4712 65 rfl (by decide) _ rfl)
    p2 rfl (by simp only [p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 r2) (by simp only [p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx11])
  let p3 := ((p2.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_R2) (BitVec.ofNat 64 r2)).setPC (pcAt 4713)
  have cS3 := w6_eu_sd_es hs hkp hp 4713 ES_NULEN .x12 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4713 66 rfl (by decide) _ rfl) (euA_code_at cfg 4714 67 rfl (by decide) _ rfl)
    (euA_code_at cfg 4715 68 rfl (by decide) _ rfl) (euA_code_at cfg 4716 69 rfl (by decide) _ rfl)
    p3 rfl (by simp only [p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 nuLen) (by simp only [p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx12])
  let p4 := ((p3.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_NULEN) (BitVec.ofNat 64 nuLen)).setPC (pcAt 4717)
  have cS4 := w6_eu_sd_es hs hkp hp 4717 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4717 70 rfl (by decide) _ rfl) (euA_code_at cfg 4718 71 rfl (by decide) _ rfl)
    (euA_code_at cfg 4719 72 rfl (by decide) _ rfl) (euA_code_at cfg 4720 73 rfl (by decide) _ rfl)
    p4 rfl (by simp only [p4, p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 0) (by rw [getReg_x0])
  let p5 := ((p4.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 0)).setPC (pcAt 4721)
  have hp5_real : Realizes p5 heap vals := by
    have hr1' : Realizes p1 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_RA1 hf.2.2.2.1 (by decide)
      (realizes_of_memory hreal (mem_setReg_eq s .x31 baseAddr))) (by simp [p1, mem_setPC, heap]; rfl)
    have hr2' : Realizes p2 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_R1 hf.2.2.2.1 (by decide)
      (realizes_of_memory hr1' (mem_setReg_eq p1 .x31 baseAddr))) (by simp [p2, mem_setPC, heap]; rfl)
    have hr3' : Realizes p3 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_R2 hf.2.2.2.1 (by decide)
      (realizes_of_memory hr2' (mem_setReg_eq p2 .x31 baseAddr))) (by simp [p3, mem_setPC, heap]; rfl)
    have hr4' : Realizes p4 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_NULEN hf.2.2.2.1 (by decide)
      (realizes_of_memory hr3' (mem_setReg_eq p3 .x31 baseAddr))) (by simp [p4, mem_setPC, heap]; rfl)
    exact realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide)
      (realizes_of_memory hr4' (mem_setReg_eq p4 .x31 baseAddr))) (by simp [p5, mem_setPC, heap]; rfl)
  have hp5_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
      off ≠ W6_EU_SCR + ES_RA1 → off ≠ W6_EU_SCR + ES_R1 → off ≠ W6_EU_SCR + ES_R2 →
      off ≠ W6_EU_SCR + ES_NULEN → off ≠ W6_EU_SCR + ES_K2 →
      p5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff h0 h1 h2 h3 h4 => by
    simp only [p5, p4, p3, p2, p1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h4), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h3), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h2), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h1), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h0), getMem_setReg]
  have hp5_ctrl : ControlFrame s p5 heap := fun slot hsl => by
    simp only [p5, p4, p3, p2, p1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg]
  have hp5_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → p5.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;> simp only [p5, p4, p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  -- Loop 1 (`4721..4803`): basis swap
  obtain ⟨mB, stB, cyB, valsB, cB, hmB_pc, hmB_real, hmB_vals, hmB_ctrl, hmB_reg, hmB_w6, hstB, hcyB⟩ :=
    swrn_b_loop_at hs hkp hp r1 r2 n 0 hr1 hr2 hne hn (Nat.zero_le n) p5 vals rfl
      ((hp5_keep .x28 (Or.inl rfl)).trans hx28) ((hp5_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
      hp5_real
      ((hp5_out (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_RA1; omega) (by have := w6_eu_scr_val; unfold CTRL_N ES_R1; omega)
        (by have := w6_eu_scr_val; unfold CTRL_N ES_R2; omega) (by have := w6_eu_scr_val; unfold CTRL_N ES_NULEN; omega)
        (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
      (by simp only [p5, p4, p3, p2, getMem_setPC, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_R1; omega)), getMem_setReg, getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_R1; omega)), getMem_setReg, getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_R1; omega)), getMem_setReg, getMem_setPC,
            MachineState.getMem_setMem_eq])
      (by simp only [p5, p4, p3, getMem_setPC, w6EuScrAddr]
          rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_R2; omega)), getMem_setReg, getMem_setPC,
            getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_R2; omega)), getMem_setReg, getMem_setPC,
            MachineState.getMem_setMem_eq])
      (by simp only [p5, getMem_setPC]; exact MachineState.getMem_setMem_eq)
  -- Reset ES_K2 := 0 (`4803..4806`)
  have cRst := w6_eu_sd_es hs hkp hp 4803 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4803 156 rfl (by decide) _ rfl) (euA_code_at cfg 4804 157 rfl (by decide) _ rfl)
    (euA_code_at cfg 4805 158 rfl (by decide) _ rfl) (euA_code_at cfg 4806 159 rfl (by decide) _ rfl)
    mB hmB_pc ((hmB_reg .x28 (Or.inl rfl)).trans ((hp5_keep .x28 (Or.inl rfl)).trans hx28))
    (BitVec.ofNat 64 0) (by rw [getReg_x0])
  let mB1 := ((mB.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 0)).setPC (pcAt 4807)
  have hmB1_real : Realizes mB1 heap valsB :=
    realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide)
      (realizes_of_memory hmB_real (mem_setReg_eq mB .x31 baseAddr))) (by simp [mB1, mem_setPC, heap]; rfl)
  have hmB1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
      mB1.getMem (w6Addr heap off) = p5.getMem (w6Addr heap off) := fun off hoff hne_k => by
    simp only [mB1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) hne_k), getMem_setReg]
    exact hmB_w6 off hoff hne_k
  -- Loop 2 (`4807..4895`): nu swap
  obtain ⟨mN, stN, cyN, valsN, cN, hmN_pc, hmN_real, hmN_vals, hmN_ctrl, hmN_reg, hmN_w6, hstN, hcyN⟩ :=
    swrn_n_loop_at hs hkp hp r1 r2 nuLen 0 hr1 hr2 hne hnl (Nat.zero_le nuLen) mB1 valsB rfl
      (by simp only [mB1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hmB_reg .x28 (Or.inl rfl)).trans ((hp5_keep .x28 (Or.inl rfl)).trans hx28)])
      (by simp only [mB1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hmB_reg .x29 (Or.inr (Or.inl rfl))).trans ((hp5_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)])
      hmB1_real
      ((hmB1_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_K2; omega)).trans (by
        simp only [p5, p4, p3, p2, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_R1; omega)), getMem_setReg, getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_R1; omega)), getMem_setReg, getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_R1; omega)), getMem_setReg, getMem_setPC,
          MachineState.getMem_setMem_eq]))
      ((hmB1_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_K2; omega)).trans (by
        simp only [p5, p4, p3, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_R2; omega)), getMem_setReg, getMem_setPC,
          getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_R2; omega)), getMem_setReg, getMem_setPC,
          MachineState.getMem_setMem_eq]))
      ((hmB1_w6 (W6_EU_SCR + ES_NULEN) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_K2; omega)).trans (by
        simp only [p5, p4, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_NULEN; omega)), getMem_setReg, getMem_setPC,
          MachineState.getMem_setMem_eq]))
      (by simp only [mB1, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
  -- Epilogue (`4895..4899`): load RA1, JALR
  have hmN_ra1 : mN.getMem (w6EuScrAddr heap ES_RA1) = retPC := by
    unfold w6EuScrAddr; rw [hmN_w6 (W6_EU_SCR + ES_RA1) (w6_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_K2; omega),
      hmB1_w6 (W6_EU_SCR + ES_RA1) (w6_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_K2; omega)]
    simp only [p5, p4, p3, p2, p1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_RA1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_RA1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_RA1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_RA1; omega)), getMem_setReg, getMem_setPC,
      MachineState.getMem_setMem_eq]
  have hmN_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → mN.getReg r = s.getReg r := fun r hr => by
    rw [hmN_reg r hr]
    rw [show mB1.getReg r = mB.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mB1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
    exact (hmB_reg r hr).trans (hp5_keep r hr)
  have cRa := w6_eu_ld_es hs hkp hp 4895 ES_RA1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4895 248 rfl (by decide) _ rfl) (euA_code_at cfg 4896 249 rfl (by decide) _ rfl)
    (euA_code_at cfg 4897 250 rfl (by decide) _ rfl) (euA_code_at cfg 4898 251 rfl (by decide) _ rfl)
    mN hmN_pc ((hmN_keep .x28 (Or.inl rfl)).trans hx28) retPC hmN_ra1
  let mFin := (mN.setReg .x1 retPC).setPC (pcAt 4899)
  have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (euA_code_at cfg 4899 252 rfl (by decide) _ rfl) mFin rfl
    (by simp only [mFin, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
  have cTot := (((((((cS0.trans cS1).trans cS2).trans cS3).trans cS4).trans cB).trans cRst).trans cN).trans (cRa.trans cRet)
  refine ⟨mFin.setPC retPC, _, _, valsN, cTot, rfl,
    realizes_of_memory hmN_real (by simp [mFin, mem_setPC, mem_setReg_eq]),
    fun cell hnw => (hmN_vals cell hnw).trans (by
      cases cell with
      | mk k i =>
        cases k <;> simp only [swapNuFrom]
        · exact hmB_vals ⟨.basis, i⟩ hnw
        · split_ifs
          · exact hmB_vals (CellStaging64.nu r2 (i % 1024)) (by simp [CellStaging64.nu, CellReduction64.wide])
          · exact hmB_vals (CellStaging64.nu r1 (i % 1024)) (by simp [CellStaging64.nu, CellReduction64.wide])
          · exact hmB_vals ⟨.nu, i⟩ hnw
        all_goals exact hmB_vals _ hnw),
    fun slot hsl => by
      simp only [mFin, getMem_setPC, getMem_setReg]
      rw [hmN_ctrl slot hsl]
      simp only [mB1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg,
        hmB_ctrl slot hsl, hp5_ctrl slot hsl],
    fun r hr => by
      rw [getReg_setPC, show mFin.getReg r = mN.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mFin, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
      exact hmN_keep r hr,
    fun off hoff hband => by
      simp only [mFin, getMem_setPC, getMem_setReg]
      rw [hmN_w6 off hoff (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_K2; omega), hmB1_w6 off hoff (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_K2; omega)]
      exact hp5_out off hoff (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_RA1; omega) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_R1; omega) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_R2; omega)
        (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_NULEN; omega) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_K2; omega),
    by omega, by omega⟩

/-! ## Section 4: `w6_lincomb_pair_at` (`LBL_fn_lincomb_pair = 4900`) -/

/-- Pure heap update applying `(r1, r2) ← (α·r1 + β·r2, c·r1 + d·r2)` on `basis[*, k..n-1]`. -/
def lincombBasisFrom (vals : Heap) (r1 r2 k n : Nat) (α β c d : Int) (cell : Cell) : Int :=
  match cell with
  | ⟨.basis, idx⟩ =>
    if idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n then
      α * vals (CellStaging64.basis r1 (idx % 1024)) + β * vals (CellStaging64.basis r2 (idx % 1024))
    else if idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n then
      c * vals (CellStaging64.basis r1 (idx % 1024)) + d * vals (CellStaging64.basis r2 (idx % 1024))
    else vals ⟨.basis, idx⟩
  | _ => vals cell

/-- Pure heap update applying `(r1, r2) ← (α·r1 + β·r2, c·r1 + d·r2)` on `nu[*, k..m-1]`. -/
def lincombNuFrom (vals : Heap) (r1 r2 k m : Nat) (α β c d : Int) (cell : Cell) : Int :=
  match cell with
  | ⟨.nu, idx⟩ =>
    if idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m then
      α * vals (CellStaging64.nu r1 (idx % 1024)) + β * vals (CellStaging64.nu r2 (idx % 1024))
    else if idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m then
      c * vals (CellStaging64.nu r1 (idx % 1024)) + d * vals (CellStaging64.nu r2 (idx % 1024))
    else vals ⟨.nu, idx⟩
  | _ => vals cell

private def eu_lcp_mb_w1 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]

private def eu_lcp_mb_w2 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x20 .x29 .x7]

private def eu_lcp_mn_w1 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]

private def eu_lcp_mn_w2 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x20 .x29 .x7]

private def eu_lcp_add_w3 : List Instr := [
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x18 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x19 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17702), .ADDI .x7 .x7 (BitVec.ofNat 12 2816),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 48), .ADD .x20 .x29 .x7]

private def eu_lcp_add_w0 : List Instr := [
  .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x18 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x19 .x29 .x7,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x7]

private def eu_lcp_cb1 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7]

private def eu_lcp_cb2 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4,
  .LUI .x7 (BitVec.ofNat 20 17702), .ADDI .x7 .x7 (BitVec.ofNat 12 2816),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 48), .ADD .x18 .x29 .x7]

private def eu_lcp_cn1 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4,
  .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7]

private def eu_lcp_cn2 : List Instr := [
  .SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2,
  .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584),
  .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672),
  .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4,
  .LUI .x7 (BitVec.ofNat 20 17702), .ADDI .x7 .x7 (BitVec.ofNat 12 2816),
  .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 48), .ADD .x18 .x29 .x7]

private theorem eu_lcp_mb1_eq : List.ofFn (fun i : Fin 17 => euAInstr (292 + i.1)) = eu_lcp_mb_w1 := rfl
private theorem eu_lcp_mb2_eq : List.ofFn (fun i : Fin 17 => euAInstr (328 + i.1)) = eu_lcp_mb_w2 := rfl
private theorem eu_lcp_mb4_eq : List.ofFn (fun i : Fin 17 => euAInstr (385 + i.1)) = eu_lcp_mb_w1 := rfl
private theorem eu_lcp_mb5_eq : List.ofFn (fun i : Fin 17 => euAInstr (421 + i.1)) = eu_lcp_mb_w2 := rfl
private theorem eu_lcp_mn1_eq : List.ofFn (fun i : Fin 18 => euAInstr (543 + i.1)) = eu_lcp_mn_w1 := rfl
private theorem eu_lcp_mn2_eq : List.ofFn (fun i : Fin 18 => euAInstr (580 + i.1)) = eu_lcp_mn_w2 := rfl
private theorem eu_lcp_mn4_eq : List.ofFn (fun i : Fin 18 => euAInstr (638 + i.1)) = eu_lcp_mn_w1 := rfl
private theorem eu_lcp_mn5_eq : List.ofFn (fun i : Fin 18 => euAInstr (675 + i.1)) = eu_lcp_mn_w2 := rfl
private theorem eu_lcp_ab3_eq : List.ofFn (fun i : Fin 15 => euAInstr (351 + i.1)) = eu_lcp_add_w3 := rfl
private theorem eu_lcp_ab0_eq : List.ofFn (fun i : Fin 14 => euAInstr (444 + i.1)) = eu_lcp_add_w0 := rfl
private theorem eu_lcp_an3_eq : List.ofFn (fun i : Fin 15 => euAInstr (604 + i.1)) = eu_lcp_add_w3 := rfl
private theorem eu_lcp_an0_eq : List.ofFn (fun i : Fin 14 => euAInstr (699 + i.1)) = eu_lcp_add_w0 := rfl
private theorem eu_lcp_cb1_eq : List.ofFn (fun i : Fin 12 => euAInstr (472 + i.1)) = eu_lcp_cb1 := rfl
private theorem eu_lcp_cb2_eq : List.ofFn (fun i : Fin 13 => euAInstr (493 + i.1)) = eu_lcp_cb2 := rfl
private theorem eu_lcp_cn1_eq : List.ofFn (fun i : Fin 13 => euAInstr (727 + i.1)) = eu_lcp_cn1 := rfl
private theorem eu_lcp_cn2_eq : List.ofFn (fun i : Fin 14 => euAInstr (749 + i.1)) = eu_lcp_cn2 := rfl

/-- Reusable 36-instruction step: `wide 0 := coeff; wide dstW := coeff * basis[row, k2]`. -/
private theorem w6_eu_lcp_mul_basis {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (idx coeffOff rowOff : Nat) (isW2 : Bool)
    (offWs offMul : BitVec 21) (s : State) (vals : Heap) (cw : Word) (row k2 : Nat)
    (hidx : idx + 36 < 2 ^ 40)
    (hcOff : coeffOff + 8 ≤ 512) (hcAl : coeffOff % 8 = 0)
    (hrOff : rowOff + 8 ≤ 512) (hrAl : rowOff % 8 = 0)
    (hrow : row < 1024) (hk2 : k2 < 1024) (hcw_bd : |cw.toInt| < 2 ^ 63)
    (hc0 : ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base (.LUI .x10 (BitVec.ofNat 20 152))))
    (hc1 : ((w6Image cfg).code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 2232))))
    (hc2 : ((w6Image cfg).code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)))
    (hc3 : ((w6Image cfg).code[idx + 3]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (BitVec.ofNat 12 coeffOff))))
    (hcWs : ((w6Image cfg).code[idx + 4]?).bind decodeInstruction = some (.base (.JAL .x1 offWs)))
    (hlWs : pcAt (idx + 4) + signExtend21 offWs = pcAt LBL_fn_write_s64_to_wide0)
    (hk0 : ((w6Image cfg).code[idx + 5]?).bind decodeInstruction = some (.base (.LUI .x2 (BitVec.ofNat 20 152))))
    (hk1 : ((w6Image cfg).code[idx + 6]?).bind decodeInstruction = some (.base (.ADDI .x2 .x2 (BitVec.ofNat 12 2232))))
    (hk2c : ((w6Image cfg).code[idx + 7]?).bind decodeInstruction = some (.base (.ADD .x2 .x28 .x2)))
    (hk3 : ((w6Image cfg).code[idx + 8]?).bind decodeInstruction = some (.base (.LD .x2 .x2 (BitVec.ofNat 12 ES_K2))))
    (hr0 : ((w6Image cfg).code[idx + 9]?).bind decodeInstruction = some (.base (.LUI .x4 (BitVec.ofNat 20 152))))
    (hr1 : ((w6Image cfg).code[idx + 10]?).bind decodeInstruction = some (.base (.ADDI .x4 .x4 (BitVec.ofNat 12 2232))))
    (hr2 : ((w6Image cfg).code[idx + 11]?).bind decodeInstruction = some (.base (.ADD .x4 .x28 .x4)))
    (hr3 : ((w6Image cfg).code[idx + 12]?).bind decodeInstruction = some (.base (.LD .x4 .x4 (BitVec.ofNat 12 rowOff))))
    (hSlice : ∀ j (hj : j < (if isW2 then eu_lcp_mb_w2 else eu_lcp_mb_w1).length),
      ((w6Image cfg).code[(idx + 13) + j]?).bind decodeInstruction =
        some (.base (if isW2 then eu_lcp_mb_w2 else eu_lcp_mb_w1)[j]))
    (hMul : ((w6Image cfg).code[idx + 30]?).bind decodeInstruction = some (.base (.JAL .x1 offMul)))
    (hlMul : pcAt (idx + 30) + signExtend21 offMul = pcAt 3065)
    (hb0 : ((w6Image cfg).code[idx + 31]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hb1 : ((w6Image cfg).code[idx + 32]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hb2 : ((w6Image cfg).code[idx + 33]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hb3 : ((w6Image cfg).code[idx + 34]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hb4 : ((w6Image cfg).code[idx + 35]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hpc : s.pc = pcAt idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hCoeff : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) coeffOff) = cw)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 k2)
    (hRow : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) rowOff) = BitVec.ofNat 64 row) :
    let dst := CellReduction64.wide (if isW2 then 2 else 1)
    let v' := CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
      (cw.toInt * vals (CellStaging64.basis row k2))
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (idx + 36) ∧
      Realizes t (w6Heap cfg p k a b) v' ∧
      Digit32Cell.usedLength t (dst.pointer (w6Heap cfg p k a b)) ≤ 21 ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ 1400 ∧ cy ≤ 1400 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let dst := CellReduction64.wide (if isW2 then 2 else 1)
  have cC := w6_eu_ld_es hs hkp hp idx coeffOff .x10 (by decide) (by decide) (by omega) hcOff hcAl hc0 hc1 hc2 hc3 s hpc hx28 cw hCoeff
  let s1 := (s.setReg .x10 cw).setPC (pcAt (idx + 4))
  have cJal := w6_step_jal_x1 (regions := regs) (by omega) offWs hcWs s1 rfl hlWs
  let s2 := (s1.setReg .x1 (pcAt (idx + 5))).setPC (pcAt LBL_fn_write_s64_to_wide0)
  have hf := hs.layout_facts hkp hp
  obtain ⟨m0, sm0, cm0, cWs, hm0_pc, hm0_real, hm0_len0, hm0_ctrl, hm0_reg, hm0_fr, hsm0, hcm0⟩ :=
    w6_write_s64_to_wide0_at hs hkp hp s2 vals cw (pcAt (idx + 5)) rfl
      (by simp only [s2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even (idx + 5))
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      hcw_bd (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
      (realizes_of_memory hreal (by simp [s2, s1, mem_setPC, mem_setReg_eq]))
  have hm0_28 : m0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
    (hm0_reg .x28 (Or.inl rfl)).trans (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
  have hm0_29 : m0.getReg .x29 = BitVec.ofNat 64 heap :=
    (hm0_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap])
  have hm0_30 : m0.getReg .x30 = s.getReg .x30 :=
    (hm0_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  have hm0_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m0.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
    fun off hoff => (hm0_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by simp [s2, s1, getMem_setPC, getMem_setReg]; rfl)
  have cK2 := w6_eu_ld_es hs hkp hp (idx + 5) ES_K2 .x2 (by decide) (by decide) (by omega) (by decide) (by decide)
    hk0 hk1 hk2c hk3 m0 hm0_pc hm0_28 (BitVec.ofNat 64 k2)
    ((hm0_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
  let u1 := (m0.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt (idx + 9))
  have cRow := w6_eu_ld_es hs hkp hp (idx + 9) rowOff .x4 (by decide) (by decide) (by omega) hrOff hrAl
    hr0 hr1 hr2 hr3 u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_28, heap])
    (BitVec.ofNat 64 row) (by simp only [u1, getMem_setPC, getMem_setReg]; exact (hm0_w6 (W6_EU_SCR + rowOff) (w6_eu_scr_le512 hrOff)).trans hRow)
  let u2 := (u1.setReg .x4 (BitVec.ofNat 64 row)).setPC (pcAt (idx + 13))
  let ops := if isW2 then eu_lcp_mb_w2 else eu_lcp_mb_w1
  have hops_len : ops.length = 17 := by cases isW2 <;> rfl
  have hops_alu : ops.all AluFast.isAluInstr = true := by cases isW2 <;> decide
  have cSl := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := idx + 13)
    ops (by omega) hSlice hops_alu u2 rfl
  let u3 := (AluFast.execAluList u2 ops).setPC (pcAt (idx + 30))
  have hu3_pc : u3.pc = pcAt (idx + 30) := rfl
  have hu3_mem : u3.mem = m0.mem := by simp [u3, u2, u1, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
  have hu3_real : Realizes u3 heap (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) :=
    realizes_of_memory hm0_real hu3_mem
  have hu3_18 : u3.getReg .x18 = (CellReduction64.wide 0).pointer heap := by
    cases isW2 <;> (
      simp only [u3, ops, eu_lcp_mb_w1, eu_lcp_mb_w2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]]
      exact eu_ptr_wide_bv heap 0)
  have hu3_19 : u3.getReg .x19 = (CellStaging64.basis row k2).pointer heap := by
    cases isW2 <;> (
      simp only [u3, ops, eu_lcp_mb_w1, eu_lcp_mb_w2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29],
        show u2.getReg .x4 = BitVec.ofNat 64 row by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u2.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap row k2 hrow hk2)
  have hu3_20 : u3.getReg .x20 = dst.pointer heap := by
    cases isW2
    · simp only [u3, dst, ops, eu_lcp_mb_w1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]]
      exact eu_ptr_wide_bv heap 1
    · simp only [u3, dst, ops, eu_lcp_mb_w2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]]
      exact eu_ptr_wide_bv heap 2
  have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [show u3.getReg .x29 = u2.getReg .x29 from (getReg_setPC _ _ .x29).trans
      (AluFast.getReg_execAluList_not_mem _ _ .x29 (by cases isW2 <;> decide))]
    simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]
  have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by
    rw [show u3.getReg .x30 = u2.getReg .x30 from (getReg_setPC _ _ .x30).trans
      (AluFast.getReg_execAluList_not_mem _ _ .x30 (by cases isW2 <;> decide))]
    simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_30]
  have hw0_pl : (CellReduction64.wide 0).placed := by change 0 < 4; decide
  have hb_pl : (CellStaging64.basis row k2).placed := by change 1024 * row + k2 < 1024 * 1024; omega
  have hdst_pl : dst.placed := by cases isW2 <;> (change _ < 4; decide)
  have hlen0 : Digit32Cell.usedLength u3 ((CellReduction64.wide 0).pointer heap) ≤ 2 := by
    unfold Digit32Cell.usedLength; rw [getMem_of_mem_eq hu3_mem _]; exact hm0_len0
  have hlenb : Digit32Cell.usedLength u3 ((CellStaging64.basis row k2).pointer heap) ≤ 19 :=
    (hu3_real _ hb_pl).1.fits
  obtain ⟨t, stM, cyM, cMul, ht_pc, ht_real, ht_ctrl, ht_28, ht_29, ht_30, ht_fr, hstM, hcyM⟩ :=
    w6_eu_mul_base hs hkp hp (idx + 30) offMul u3 (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt)
      (CellReduction64.wide 0) (CellStaging64.basis row k2) dst 2 19 (by omega)
      hMul hb0 hb1 hb2 hb3 hb4 hu3_pc hlMul hu3_29 hu3_real hw0_pl hb_pl hdst_pl
      (by cases isW2 <;> simp [dst, CellReduction64.wide])
      (by cases isW2 <;> simp [dst, CellStaging64.basis, CellReduction64.wide])
      hu3_18 hu3_19 hu3_20 hlen0 hlenb (by cases isW2 <;> decide)
  have hv_eq : CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
      ((CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) (CellReduction64.wide 0) *
        (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) (CellStaging64.basis row k2)) =
      CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
        (cw.toInt * vals (CellStaging64.basis row k2)) := by
    simp [CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
  have hprod_abs : |cw.toInt * vals (CellStaging64.basis row k2)| < (2 : Int) ^ (32 * 21) := by
    rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 21 = 32 * 2 + 32 * 19)).trans (pow_add (2 : Int) _ _)]
    have h1 : |cw.toInt| < (2 : Int) ^ (32 * 2) := lt_trans hcw_bd (by decide)
    have h2 : |vals (CellStaging64.basis row k2)| < (2 : Int) ^ (32 * 19) := eu_abs_lt_of_realizes hreal hb_pl
    exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  have ht_real' : Realizes t heap (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
      (cw.toInt * vals (CellStaging64.basis row k2))) := by rwa [hv_eq] at ht_real
  have ht_len : Digit32Cell.usedLength t (dst.pointer heap) ≤ 21 :=
    eu_usedLength_le_of_abs ht_real' hdst_pl (by decide) (by simpa [CellHeap64.assign] using hprod_abs)
  have cSl' : Cps (w6Image cfg) regs u2 u3 17 (AluFast.aluCycles ops) :=
    cps_finish cSl (by rw [hops_len]) hops_len rfl
  have cTot := (((((cC.trans cJal).trans cWs).trans cK2).trans cRow).trans cSl').trans cMul
  refine ⟨t, _, _, cTot, by rw [ht_pc, show idx + 30 + 6 = idx + 36 by omega], ht_real', ht_len,
    fun slot hsl => (ht_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu3_mem _]; exact (hm0_ctrl slot hsl).trans (by simp [s2, s1, getMem_setPC, getMem_setReg])),
    ht_28, ht_29, ht_30.trans hu3_30,
    fun target hout => (ht_fr target hout).trans (by rw [getMem_of_mem_eq hu3_mem _]; exact (hm0_fr target hout).trans (by simp [s2, s1, getMem_setPC, getMem_setReg])),
    by omega, by have hcy_ops : AluFast.aluCycles ops ≤ 18 := by cases isW2 <;> decide
                 omega⟩

/-- Reusable 37-instruction step: `wide 0 := coeff; wide dstW := coeff * nu[row, k2]`. -/
private theorem w6_eu_lcp_mul_nu {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (idx coeffOff rowOff : Nat) (isW2 : Bool)
    (offWs offMul : BitVec 21) (s : State) (vals : Heap) (cw : Word) (row k2 : Nat)
    (hidx : idx + 37 < 2 ^ 40)
    (hcOff : coeffOff + 8 ≤ 512) (hcAl : coeffOff % 8 = 0)
    (hrOff : rowOff + 8 ≤ 512) (hrAl : rowOff % 8 = 0)
    (hrow : row < 1024) (hk2 : k2 < 1024) (hcw_bd : |cw.toInt| < 2 ^ 63)
    (hc0 : ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base (.LUI .x10 (BitVec.ofNat 20 152))))
    (hc1 : ((w6Image cfg).code[idx + 1]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (BitVec.ofNat 12 2232))))
    (hc2 : ((w6Image cfg).code[idx + 2]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x10)))
    (hc3 : ((w6Image cfg).code[idx + 3]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (BitVec.ofNat 12 coeffOff))))
    (hcWs : ((w6Image cfg).code[idx + 4]?).bind decodeInstruction = some (.base (.JAL .x1 offWs)))
    (hlWs : pcAt (idx + 4) + signExtend21 offWs = pcAt LBL_fn_write_s64_to_wide0)
    (hk0 : ((w6Image cfg).code[idx + 5]?).bind decodeInstruction = some (.base (.LUI .x2 (BitVec.ofNat 20 152))))
    (hk1 : ((w6Image cfg).code[idx + 6]?).bind decodeInstruction = some (.base (.ADDI .x2 .x2 (BitVec.ofNat 12 2232))))
    (hk2c : ((w6Image cfg).code[idx + 7]?).bind decodeInstruction = some (.base (.ADD .x2 .x28 .x2)))
    (hk3 : ((w6Image cfg).code[idx + 8]?).bind decodeInstruction = some (.base (.LD .x2 .x2 (BitVec.ofNat 12 ES_K2))))
    (hr0 : ((w6Image cfg).code[idx + 9]?).bind decodeInstruction = some (.base (.LUI .x4 (BitVec.ofNat 20 152))))
    (hr1 : ((w6Image cfg).code[idx + 10]?).bind decodeInstruction = some (.base (.ADDI .x4 .x4 (BitVec.ofNat 12 2232))))
    (hr2 : ((w6Image cfg).code[idx + 11]?).bind decodeInstruction = some (.base (.ADD .x4 .x28 .x4)))
    (hr3 : ((w6Image cfg).code[idx + 12]?).bind decodeInstruction = some (.base (.LD .x4 .x4 (BitVec.ofNat 12 rowOff))))
    (hSlice : ∀ j (hj : j < (if isW2 then eu_lcp_mn_w2 else eu_lcp_mn_w1).length),
      ((w6Image cfg).code[(idx + 13) + j]?).bind decodeInstruction =
        some (.base (if isW2 then eu_lcp_mn_w2 else eu_lcp_mn_w1)[j]))
    (hMul : ((w6Image cfg).code[idx + 31]?).bind decodeInstruction = some (.base (.JAL .x1 offMul)))
    (hlMul : pcAt (idx + 31) + signExtend21 offMul = pcAt 3065)
    (hb0 : ((w6Image cfg).code[idx + 32]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hb1 : ((w6Image cfg).code[idx + 33]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hb2 : ((w6Image cfg).code[idx + 34]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hb3 : ((w6Image cfg).code[idx + 35]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hb4 : ((w6Image cfg).code[idx + 36]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hpc : s.pc = pcAt idx)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hCoeff : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) coeffOff) = cw)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 k2)
    (hRow : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) rowOff) = BitVec.ofNat 64 row) :
    let dst := CellReduction64.wide (if isW2 then 2 else 1)
    let v' := CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
      (cw.toInt * vals (CellStaging64.nu row k2))
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (idx + 37) ∧
      Realizes t (w6Heap cfg p k a b) v' ∧
      Digit32Cell.usedLength t (dst.pointer (w6Heap cfg p k a b)) ≤ 35139 ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ 2200000 ∧ cy ≤ 2200000 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let dst := CellReduction64.wide (if isW2 then 2 else 1)
  have cC := w6_eu_ld_es hs hkp hp idx coeffOff .x10 (by decide) (by decide) (by omega) hcOff hcAl hc0 hc1 hc2 hc3 s hpc hx28 cw hCoeff
  let s1 := (s.setReg .x10 cw).setPC (pcAt (idx + 4))
  have cJal := w6_step_jal_x1 (regions := regs) (by omega) offWs hcWs s1 rfl hlWs
  let s2 := (s1.setReg .x1 (pcAt (idx + 5))).setPC (pcAt LBL_fn_write_s64_to_wide0)
  obtain ⟨m0, sm0, cm0, cWs, hm0_pc, hm0_real, hm0_len0, hm0_ctrl, hm0_reg, hm0_fr, hsm0, hcm0⟩ :=
    w6_write_s64_to_wide0_at hs hkp hp s2 vals cw (pcAt (idx + 5)) rfl
      (by simp only [s2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) (pcAt_even (idx + 5))
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      hcw_bd (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
      (realizes_of_memory hreal (by simp [s2, s1, mem_setPC, mem_setReg_eq]))
  have hm0_28 : m0.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
    (hm0_reg .x28 (Or.inl rfl)).trans (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
  have hm0_29 : m0.getReg .x29 = BitVec.ofNat 64 heap :=
    (hm0_reg .x29 (Or.inr (Or.inl rfl))).trans (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap])
  have hm0_30 : m0.getReg .x30 = s.getReg .x30 :=
    (hm0_reg .x30 (Or.inr (Or.inr rfl))).trans (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  have hm0_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m0.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
    fun off hoff => (hm0_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by simp [s2, s1, getMem_setPC, getMem_setReg]; rfl)
  have cK2 := w6_eu_ld_es hs hkp hp (idx + 5) ES_K2 .x2 (by decide) (by decide) (by omega) (by decide) (by decide)
    hk0 hk1 hk2c hk3 m0 hm0_pc hm0_28 (BitVec.ofNat 64 k2)
    ((hm0_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
  let u1 := (m0.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt (idx + 9))
  have cRow := w6_eu_ld_es hs hkp hp (idx + 9) rowOff .x4 (by decide) (by decide) (by omega) hrOff hrAl
    hr0 hr1 hr2 hr3 u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_28, heap])
    (BitVec.ofNat 64 row) (by simp only [u1, getMem_setPC, getMem_setReg]; exact (hm0_w6 (W6_EU_SCR + rowOff) (w6_eu_scr_le512 hrOff)).trans hRow)
  let u2 := (u1.setReg .x4 (BitVec.ofNat 64 row)).setPC (pcAt (idx + 13))
  let ops := if isW2 then eu_lcp_mn_w2 else eu_lcp_mn_w1
  have hops_len : ops.length = 18 := by cases isW2 <;> rfl
  have hops_alu : ops.all AluFast.isAluInstr = true := by cases isW2 <;> decide
  have cSl := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := idx + 13)
    ops (by omega) hSlice hops_alu u2 rfl
  let u3 := (AluFast.execAluList u2 ops).setPC (pcAt (idx + 31))
  have hu3_pc : u3.pc = pcAt (idx + 31) := rfl
  have hu3_mem : u3.mem = m0.mem := by simp [u3, u2, u1, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
  have hu3_real : Realizes u3 heap (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) :=
    realizes_of_memory hm0_real hu3_mem
  have hu3_18 : u3.getReg .x18 = (CellReduction64.wide 0).pointer heap := by
    cases isW2 <;> (
      simp only [u3, ops, eu_lcp_mn_w1, eu_lcp_mn_w2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]]
      exact eu_ptr_wide_bv heap 0)
  have hu3_19 : u3.getReg .x19 = (CellStaging64.nu row k2).pointer heap := by
    cases isW2 <;> (
      simp only [u3, ops, eu_lcp_mn_w1, eu_lcp_mn_w2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29],
        show u2.getReg .x4 = BitVec.ofNat 64 row by simp only [u2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u2.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap row k2 hrow hk2)
  have hu3_20 : u3.getReg .x20 = dst.pointer heap := by
    cases isW2
    · simp only [u3, dst, ops, eu_lcp_mn_w1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]]
      exact eu_ptr_wide_bv heap 1
    · simp only [u3, dst, ops, eu_lcp_mn_w2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const]
      rw [show u2.getReg .x29 = BitVec.ofNat 64 heap by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]]
      exact eu_ptr_wide_bv heap 2
  have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [show u3.getReg .x29 = u2.getReg .x29 from (getReg_setPC _ _ .x29).trans
      (AluFast.getReg_execAluList_not_mem _ _ .x29 (by cases isW2 <;> decide))]
    simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_29]
  have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by
    rw [show u3.getReg .x30 = u2.getReg .x30 from (getReg_setPC _ _ .x30).trans
      (AluFast.getReg_execAluList_not_mem _ _ .x30 (by cases isW2 <;> decide))]
    simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm0_30]
  have hw0_pl : (CellReduction64.wide 0).placed := by change 0 < 4; decide
  have hn_pl : (CellStaging64.nu row k2).placed := by change 1024 * row + k2 < 1024 * 1024; omega
  have hdst_pl : dst.placed := by cases isW2 <;> (change _ < 4; decide)
  have hlen0 : Digit32Cell.usedLength u3 ((CellReduction64.wide 0).pointer heap) ≤ 2 := by
    unfold Digit32Cell.usedLength; rw [getMem_of_mem_eq hu3_mem _]; exact hm0_len0
  have hlenn : Digit32Cell.usedLength u3 ((CellStaging64.nu row k2).pointer heap) ≤ 35137 :=
    (hu3_real _ hn_pl).1.fits
  obtain ⟨t, stM, cyM, cMul, ht_pc, ht_real, ht_ctrl, ht_28, ht_29, ht_30, ht_fr, hstM, hcyM⟩ :=
    w6_eu_mul_base hs hkp hp (idx + 31) offMul u3 (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt)
      (CellReduction64.wide 0) (CellStaging64.nu row k2) dst 2 35137 (by omega)
      hMul hb0 hb1 hb2 hb3 hb4 hu3_pc hlMul hu3_29 hu3_real hw0_pl hn_pl hdst_pl
      (by cases isW2 <;> simp [dst, CellReduction64.wide])
      (by cases isW2 <;> simp [dst, CellStaging64.nu, CellReduction64.wide])
      hu3_18 hu3_19 hu3_20 hlen0 hlenn (by cases isW2 <;> decide)
  have hv_eq : CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
      ((CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) (CellReduction64.wide 0) *
        (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) (CellStaging64.nu row k2)) =
      CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
        (cw.toInt * vals (CellStaging64.nu row k2)) := by
    simp [CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
  have hprod_abs : |cw.toInt * vals (CellStaging64.nu row k2)| < (2 : Int) ^ (32 * 35139) := by
    rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 35139 = 32 * 2 + 32 * 35137)).trans (pow_add (2 : Int) _ _)]
    have h1 : |cw.toInt| < (2 : Int) ^ (32 * 2) := lt_trans hcw_bd (by decide)
    have h2 : |vals (CellStaging64.nu row k2)| < (2 : Int) ^ (32 * 35137) := eu_abs_lt_of_realizes hreal hn_pl
    exact mul_lt_mul'' h1 h2 (abs_nonneg _) (abs_nonneg _)
  have ht_real' : Realizes t heap (CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) dst
      (cw.toInt * vals (CellStaging64.nu row k2))) := by rwa [hv_eq] at ht_real
  have ht_len : Digit32Cell.usedLength t (dst.pointer heap) ≤ 35139 :=
    eu_usedLength_le_of_abs ht_real' hdst_pl (by decide) (by simpa [CellHeap64.assign] using hprod_abs)
  have cSl' : Cps (w6Image cfg) regs u2 u3 18 (AluFast.aluCycles ops) :=
    cps_finish cSl (by rw [hops_len]) hops_len rfl
  have cTot := (((((cC.trans cJal).trans cWs).trans cK2).trans cRow).trans cSl').trans cMul
  refine ⟨t, _, _, cTot, by rw [ht_pc, show idx + 31 + 6 = idx + 37 by omega], ht_real', ht_len,
    fun slot hsl => (ht_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu3_mem _]; exact (hm0_ctrl slot hsl).trans (by simp [s2, s1, getMem_setPC, getMem_setReg])),
    ht_28, ht_29, ht_30.trans hu3_30,
    fun target hout => (ht_fr target hout).trans (by rw [getMem_of_mem_eq hu3_mem _]; exact (hm0_fr target hout).trans (by simp [s2, s1, getMem_setPC, getMem_setReg])),
    by omega, by have hcy_ops : AluFast.aluCycles ops ≤ 19 := by cases isW2 <;> decide
                 omega⟩

/-- Reusable add step: `wide 3 := wide 1 + wide 2` (`21` instrs) or `wide 0 := wide 1 + wide 2` (`20` instrs). -/
private theorem w6_eu_lcp_add_w1w2 {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (idx : Nat) (isW0 : Bool) (offAdd : BitVec 21) (s : State) (vals : Heap) (m : Nat)
    (hidx : idx + (if isW0 then 20 else 21) < 2 ^ 40) (hm : m + 1 ≤ 18022400)
    (hSlice : ∀ j (hj : j < (if isW0 then eu_lcp_add_w0 else eu_lcp_add_w3).length),
      ((w6Image cfg).code[idx + j]?).bind decodeInstruction =
        some (.base (if isW0 then eu_lcp_add_w0 else eu_lcp_add_w3)[j]))
    (hAdd : ((w6Image cfg).code[idx + (if isW0 then 14 else 15)]?).bind decodeInstruction = some (.base (.JAL .x1 offAdd)))
    (hlAdd : pcAt (idx + (if isW0 then 14 else 15)) + signExtend21 offAdd = pcAt 3119)
    (hb0 : ((w6Image cfg).code[idx + (if isW0 then 14 else 15) + 1]?).bind decodeInstruction = some (.base (.LUI .x28 (BitVec.ofNat 20 17710))))
    (hb1 : ((w6Image cfg).code[idx + (if isW0 then 14 else 15) + 2]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 1920))))
    (hb2 : ((w6Image cfg).code[idx + (if isW0 then 14 else 15) + 3]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (BitVec.ofNat 6 12))))
    (hb3 : ((w6Image cfg).code[idx + (if isW0 then 14 else 15) + 4]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (BitVec.ofNat 12 80))))
    (hb4 : ((w6Image cfg).code[idx + (if isW0 then 14 else 15) + 5]?).bind decodeInstruction = some (.base (.ADD .x28 .x29 .x28)))
    (hpc : s.pc = pcAt idx)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hl1 : Digit32Cell.usedLength s ((CellReduction64.wide 1).pointer (w6Heap cfg p k a b)) ≤ m)
    (hl2 : Digit32Cell.usedLength s ((CellReduction64.wide 2).pointer (w6Heap cfg p k a b)) ≤ m) :
    let dst := CellReduction64.wide (if isW0 then 0 else 3)
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (idx + (if isW0 then 20 else 21)) ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign vals dst (vals (CellReduction64.wide 1) + vals (CellReduction64.wide 2))) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ 26 * m + 110 ∧ cy ≤ 26 * m + 110 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let ops := if isW0 then eu_lcp_add_w0 else eu_lcp_add_w3
  let slLen := if isW0 then 14 else 15
  let dst := CellReduction64.wide (if isW0 then 0 else 3)
  have hops_len : ops.length = slLen := by cases isW0 <;> rfl
  have hops_alu : ops.all AluFast.isAluInstr = true := by cases isW0 <;> decide
  have cSl := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := idx)
    ops (by have h0 : eu_lcp_add_w0.length = 14 := rfl; have h3 : eu_lcp_add_w3.length = 15 := rfl; cases isW0 <;> simp only [ops, ↓reduceIte, Bool.false_eq_true] at hidx ⊢ <;> omega) hSlice hops_alu s hpc
  let u1 := (AluFast.execAluList s ops).setPC (pcAt (idx + slLen))
  have hu1_mem : u1.mem = s.mem := by simp [u1, mem_setPC, AluFast.mem_execAluList]
  have hu1_real : Realizes u1 heap vals := realizes_of_memory hreal hu1_mem
  have hu1_18 : u1.getReg .x18 = (CellReduction64.wide 1).pointer heap := by
    cases isW0 <;> (
      simp only [u1, ops, eu_lcp_add_w0, eu_lcp_add_w3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hx29]
      exact eu_ptr_wide_bv heap 1)
  have hu1_19 : u1.getReg .x19 = (CellReduction64.wide 2).pointer heap := by
    cases isW0 <;> (
      simp only [u1, ops, eu_lcp_add_w0, eu_lcp_add_w3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hx29]
      exact eu_ptr_wide_bv heap 2)
  have hu1_20 : u1.getReg .x20 = dst.pointer heap := by
    cases isW0
    · simp only [u1, dst, ops, eu_lcp_add_w3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide3_const, hx29]
      exact eu_ptr_wide_bv heap 3
    · simp only [u1, dst, ops, eu_lcp_add_w0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte,
        show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const, hx29]
      exact eu_ptr_wide_bv heap 0
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap :=
    (getReg_setPC _ _ .x29).trans ((AluFast.getReg_execAluList_not_mem _ _ .x29 (by cases isW0 <;> decide)).trans hx29)
  have hu1_30 : u1.getReg .x30 = s.getReg .x30 :=
    (getReg_setPC _ _ .x30).trans (AluFast.getReg_execAluList_not_mem _ _ .x30 (by cases isW0 <;> decide))
  obtain ⟨t, stA, cyA, cAdd, ht_pc, ht_real, ht_ctrl, ht_28, ht_29, ht_30, ht_fr, hstA, hcyA⟩ :=
    w6_eu_addsub_base hs hkp hp (idx + slLen) offAdd false u1 vals
      (CellReduction64.wide 1) (CellReduction64.wide 2) dst m (by cases isW0 <;> simp only [slLen, ↓reduceIte, Bool.false_eq_true] at hidx ⊢ <;> omega)
      hAdd hb0 hb1 hb2 hb3 hb4 rfl hlAdd hu1_29 hu1_real
      (by change 1 < 4; decide) (by change 2 < 4; decide) (by cases isW0 <;> (change _ < 4; decide))
      (by cases isW0 <;> simp [dst, CellReduction64.wide])
      (by cases isW0 <;> simp [dst, CellReduction64.wide])
      hu1_18 hu1_19 hu1_20
      (by unfold Digit32Cell.usedLength; rw [getMem_of_mem_eq hu1_mem _]; exact hl1)
      (by unfold Digit32Cell.usedLength; rw [getMem_of_mem_eq hu1_mem _]; exact hl2)
      (by cases isW0 <;> exact hm)
  have cSl' : Cps (w6Image cfg) regs s u1 slLen (AluFast.aluCycles ops) :=
    cps_finish cSl (by rw [hops_len]) hops_len rfl
  refine ⟨t, _, _, cSl'.trans cAdd, by rw [ht_pc]; cases isW0 <;> rfl,
    by simpa using ht_real,
    fun slot hsl => (ht_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu1_mem _]),
    ht_28, ht_29, ht_30.trans hu1_30,
    fun target hout => (ht_fr target hout).trans (by rw [getMem_of_mem_eq hu1_mem _]),
    by cases isW0 <;> simp only [slLen, ↓reduceIte, Bool.false_eq_true] <;> omega,
    by have hcy_ops : AluFast.aluCycles ops ≤ 15 := by cases isW0 <;> decide
       cases isW0 <;> omega⟩

private theorem lincomb_basis_step_eq {vals : Heap} {r1 r2 k n : Nat} {α β c d : Int}
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hk : k < n) (hn : n ≤ 1024)
    {vStep : Heap}
    (hv_r1 : vStep (CellStaging64.basis r1 k) = α * vals (CellStaging64.basis r1 k) + β * vals (CellStaging64.basis r2 k))
    (hv_r2 : vStep (CellStaging64.basis r2 k) = c * vals (CellStaging64.basis r1 k) + d * vals (CellStaging64.basis r2 k))
    (hv_oth : ∀ cell, cell.kind ≠ .wide → cell ≠ CellStaging64.basis r1 k → cell ≠ CellStaging64.basis r2 k → vStep cell = vals cell) :
    ∀ cell, cell.kind ≠ .wide →
      lincombBasisFrom vStep r1 r2 (k + 1) n α β c d cell = lincombBasisFrom vals r1 r2 k n α β c d cell := by
  intro cell hnw
  cases cell with
  | mk kind idx =>
    cases kind
    · simp only [lincombBasisFrom]
      by_cases h1 : idx = 1024 * r1 + k
      · subst h1
        have hdiv : (1024 * r1 + k) / 1024 = r1 := by omega
        have hmod : (1024 * r1 + k) % 1024 = k := by omega
        simp only [hdiv, hmod, true_and, hk, Nat.le_refl, show ¬ k + 1 ≤ k by omega, false_and, ↓reduceIte, hne, false_and]
        exact hv_r1
      · by_cases h2 : idx = 1024 * r2 + k
        · subst h2
          have hdiv : (1024 * r2 + k) / 1024 = r2 := by omega
          have hmod : (1024 * r2 + k) % 1024 = k := by omega
          simp only [hdiv, hmod, true_and, hk, Nat.le_refl, show ¬ k + 1 ≤ k by omega, false_and, ↓reduceIte, hne.symm]
          exact hv_r2
        · have hne_k : ∀ r, r < 1024 → idx / 1024 = r → (r = r1 ∨ r = r2) → idx % 1024 ≠ k := by
            intro r _ hd hr hm
            have : idx = (idx / 1024) * 1024 + idx % 1024 := (Nat.div_add_mod idx 1024).symm |> fun h => by omega
            rcases hr with rfl | rfl <;> omega
          have hmod_lt : idx % 1024 < 1024 := Nat.mod_lt _ (by decide)
          by_cases hR1 : idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n
          · have hck : idx % 1024 ≠ k := hne_k r1 hr1 hR1.1 (Or.inl rfl)
            rw [if_pos ⟨hR1.1, by omega, hR1.2.2⟩, if_pos hR1,
              hv_oth (CellStaging64.basis r1 (idx % 1024)) (by show Kind.basis ≠ Kind.wide; decide)
                (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega),
              hv_oth (CellStaging64.basis r2 (idx % 1024)) (by show Kind.basis ≠ Kind.wide; decide)
                (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega)]
          · rw [if_neg (fun h => hR1 ⟨h.1, by omega, h.2.2⟩), if_neg hR1]
            by_cases hR2 : idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < n
            · have hck : idx % 1024 ≠ k := hne_k r2 hr2 hR2.1 (Or.inr rfl)
              rw [if_pos ⟨hR2.1, by omega, hR2.2.2⟩, if_pos hR2,
                hv_oth (CellStaging64.basis r1 (idx % 1024)) (by show Kind.basis ≠ Kind.wide; decide)
                  (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega),
                hv_oth (CellStaging64.basis r2 (idx % 1024)) (by show Kind.basis ≠ Kind.wide; decide)
                  (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega)]
            · rw [if_neg (fun h => hR2 ⟨h.1, by omega, h.2.2⟩), if_neg hR2]
              exact hv_oth ⟨.basis, idx⟩ (by show Kind.basis ≠ Kind.wide; decide) (by simp [CellStaging64.basis, h1]) (by simp [CellStaging64.basis, h2])
    all_goals
      simp only [lincombBasisFrom]
      exact hv_oth _ hnw (by simp [CellStaging64.basis]) (by simp [CellStaging64.basis])

private theorem lincomb_nu_step_eq {vals : Heap} {r1 r2 k m : Nat} {α β c d : Int}
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hk : k < m) (hm : m ≤ 1024)
    {vStep : Heap}
    (hv_r1 : vStep (CellStaging64.nu r1 k) = α * vals (CellStaging64.nu r1 k) + β * vals (CellStaging64.nu r2 k))
    (hv_r2 : vStep (CellStaging64.nu r2 k) = c * vals (CellStaging64.nu r1 k) + d * vals (CellStaging64.nu r2 k))
    (hv_oth : ∀ cell, cell.kind ≠ .wide → cell ≠ CellStaging64.nu r1 k → cell ≠ CellStaging64.nu r2 k → vStep cell = vals cell) :
    ∀ cell, cell.kind ≠ .wide →
      lincombNuFrom vStep r1 r2 (k + 1) m α β c d cell = lincombNuFrom vals r1 r2 k m α β c d cell := by
  intro cell hnw
  cases cell with
  | mk kind idx =>
    cases kind
    · simp only [lincombNuFrom]; exact hv_oth _ hnw (by simp [CellStaging64.nu]) (by simp [CellStaging64.nu])
    · simp only [lincombNuFrom]
      by_cases h1 : idx = 1024 * r1 + k
      · subst h1
        have hdiv : (1024 * r1 + k) / 1024 = r1 := by omega
        have hmod : (1024 * r1 + k) % 1024 = k := by omega
        simp only [hdiv, hmod, true_and, hk, Nat.le_refl, show ¬ k + 1 ≤ k by omega, false_and, ↓reduceIte, hne, false_and]
        exact hv_r1
      · by_cases h2 : idx = 1024 * r2 + k
        · subst h2
          have hdiv : (1024 * r2 + k) / 1024 = r2 := by omega
          have hmod : (1024 * r2 + k) % 1024 = k := by omega
          simp only [hdiv, hmod, true_and, hk, Nat.le_refl, show ¬ k + 1 ≤ k by omega, false_and, ↓reduceIte, hne.symm]
          exact hv_r2
        · have hne_k : ∀ r, r < 1024 → idx / 1024 = r → (r = r1 ∨ r = r2) → idx % 1024 ≠ k := by
            intro r _ hd hr hm
            have : idx = (idx / 1024) * 1024 + idx % 1024 := (Nat.div_add_mod idx 1024).symm |> fun h => by omega
            rcases hr with rfl | rfl <;> omega
          have hmod_lt : idx % 1024 < 1024 := Nat.mod_lt _ (by decide)
          by_cases hR1 : idx / 1024 = r1 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m
          · have hck : idx % 1024 ≠ k := hne_k r1 hr1 hR1.1 (Or.inl rfl)
            rw [if_pos ⟨hR1.1, by omega, hR1.2.2⟩, if_pos hR1,
              hv_oth (CellStaging64.nu r1 (idx % 1024)) (by show Kind.nu ≠ Kind.wide; decide)
                (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega),
              hv_oth (CellStaging64.nu r2 (idx % 1024)) (by show Kind.nu ≠ Kind.wide; decide)
                (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega)]
          · rw [if_neg (fun h => hR1 ⟨h.1, by omega, h.2.2⟩), if_neg hR1]
            by_cases hR2 : idx / 1024 = r2 ∧ k ≤ idx % 1024 ∧ idx % 1024 < m
            · have hck : idx % 1024 ≠ k := hne_k r2 hr2 hR2.1 (Or.inr rfl)
              rw [if_pos ⟨hR2.1, by omega, hR2.2.2⟩, if_pos hR2,
                hv_oth (CellStaging64.nu r1 (idx % 1024)) (by show Kind.nu ≠ Kind.wide; decide)
                  (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega),
                hv_oth (CellStaging64.nu r2 (idx % 1024)) (by show Kind.nu ≠ Kind.wide; decide)
                  (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega)]
            · rw [if_neg (fun h => hR2 ⟨h.1, by omega, h.2.2⟩), if_neg hR2]
              exact hv_oth ⟨.nu, idx⟩ (by show Kind.nu ≠ Kind.wide; decide) (by simp [CellStaging64.nu, h1]) (by simp [CellStaging64.nu, h2])
    all_goals
      simp only [lincombNuFrom]
      exact hv_oth _ hnw (by simp [CellStaging64.nu]) (by simp [CellStaging64.nu])

private theorem lcp_b_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (r1 r2 n k2 : Nat) (αw βw cw dw : Word)
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hn : n ≤ 1024) (hk2 : k2 ≤ n)
    (hα : |αw.toInt| < 2 ^ 63) (hβ : |βw.toInt| < 2 ^ 63) (hc : |cw.toInt| < 2 ^ 63) (hd : |dw.toInt| < 2 ^ 63)
    (s : State) (vals : Heap)
    (hfit1 : ∀ col, k2 ≤ col → col < n →
      |αw.toInt * vals (CellStaging64.basis r1 col) + βw.toInt * vals (CellStaging64.basis r2 col)| < (2 : Int) ^ (32 * 19))
    (hfit2 : ∀ col, k2 ≤ col → col < n →
      |cw.toInt * vals (CellStaging64.basis r1 col) + dw.toInt * vals (CellStaging64.basis r2 col)| < (2 : Int) ^ (32 * 19))
    (hpc : s.pc = pcAt 4920)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hA : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_ALPHA) = αw)
    (hB : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_BETA) = βw)
    (hC : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_C) = cw)
    (hD : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_D) = dw)
    (hR1 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R1) = BitVec.ofNat 64 r1)
    (hR2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R2) = BitVec.ofNat 64 r2)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 k2) :
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5164 ∧
      Realizes t (w6Heap cfg p k a b) vals' ∧
      (∀ cell, cell.kind ≠ .wide → vals' cell = lincombBasisFrom vals r1 r2 k2 n αw.toInt βw.toInt cw.toInt dw.toInt cell) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        t.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off)) ∧
      st ≤ 8000 * (n - k2) + 6 ∧ cy ≤ 8000 * (n - k2) + 6 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hscr : W6_EU_SCR + 128 ≤ W6_EXTRA_BYTES := by have := w6_eu_scr_val; have := w6_extra_bytes_val; omega
  generalize hrem_eq : n - k2 = rem
  induction rem generalizing k2 s vals with
  | zero =>
    have hkeq : k2 = n := by omega
    subst k2
    have cLd := w6_eu_ld_es hs hkp hp 4920 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4920 273 rfl (by decide) _ rfl) (euA_code_at cfg 4921 274 rfl (by decide) _ rfl)
      (euA_code_at cfg 4922 275 rfl (by decide) _ rfl) (euA_code_at cfg 4923 276 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 n) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 n)).setPC (pcAt 4924)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (euA_code_at cfg 4924 277 rfl (by decide) _ rfl) s1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by rw [show s1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap],
          signExtend12_ofNat_small (v := 48) (by decide), ← BitVec.ofNat_add]; rfl)
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp [s1, getMem_setPC, getMem_setReg, hctrlN, heap])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 4925)
    have cBr := w6_step_bge_ge (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 4925 278 rfl (by decide) _ rfl) s2 rfl
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _)
      (by decide : pcAt 4925 + signExtend13 (BitVec.ofNat 13 956) = pcAt 5164)
    refine ⟨s2.setPC (pcAt 5164), 6, 6, vals, (cLd.trans cN).trans cBr, rfl,
      realizes_of_memory hreal (by simp [s2, s1, mem_setPC, mem_setReg_eq]),
      fun cell _ => by cases cell with | mk k i => cases k <;> (simp only [lincombBasisFrom]; try (split_ifs <;> first | rfl | omega)),
      fun slot _ => by simp [s2, s1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl | rfl | rfl <;> simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp [s2, s1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ rem ih =>
    have hk_lt : k2 < n := by omega
    have hb1_pl : (CellStaging64.basis r1 k2).placed := by change 1024 * r1 + k2 < 1024 * 1024; omega
    have hb2_pl : (CellStaging64.basis r2 k2).placed := by change 1024 * r2 + k2 < 1024 * 1024; omega
    have hw0_pl : (CellReduction64.wide 0).placed := by change 0 < 4; decide
    have hw3_pl : (CellReduction64.wide 3).placed := by change 3 < 4; decide
    -- Loop header (`4920..4925`)
    have cLd := w6_eu_ld_es hs hkp hp 4920 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 4920 273 rfl (by decide) _ rfl) (euA_code_at cfg 4921 274 rfl (by decide) _ rfl)
      (euA_code_at cfg 4922 275 rfl (by decide) _ rfl) (euA_code_at cfg 4923 276 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 k2) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 4924)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (euA_code_at cfg 4924 277 rfl (by decide) _ rfl) s1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by rw [show s1.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap],
          signExtend12_ofNat_small (v := 48) (by decide), ← BitVec.ofNat_add]; rfl)
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp [s1, getMem_setPC, getMem_setReg, hctrlN, heap])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 4925)
    have hslt_k2n : BitVec.slt (BitVec.ofNat 64 k2) (BitVec.ofNat 64 n) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        if_pos (by omega), if_pos (by omega)]; omega
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 4925 278 rfl (by decide) _ rfl) s2 rfl
      (by simp [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hslt_k2n])
    let s3 := s2.setPC (pcAt 4926)
    have hs3_mem : s3.mem = s.mem := by simp [s3, s2, s1, mem_setPC, mem_setReg_eq]
    -- 1. wide 1 := c * basis[r1, k2] (`4926..4962`)
    obtain ⟨m1, sm1, cm1, cM1, hm1_pc, hm1_real, hm1_l1, hm1_ctrl, hm1_28, hm1_29, hm1_30, hm1_fr, hsm1, hcm1⟩ :=
      w6_eu_lcp_mul_basis hs hkp hp 4926 ES_C ES_R1 false (BitVec.ofNat 21 2096020) (BitVec.ofNat 21 2089588) s3 vals cw r1 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr1 (by omega) hc
        (euA_code_at cfg 4926 279 rfl (by decide) _ rfl) (euA_code_at cfg 4927 280 rfl (by decide) _ rfl)
        (euA_code_at cfg 4928 281 rfl (by decide) _ rfl) (euA_code_at cfg 4929 282 rfl (by decide) _ rfl)
        (euA_code_at cfg 4930 283 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 4931 284 rfl (by decide) _ rfl) (euA_code_at cfg 4932 285 rfl (by decide) _ rfl)
        (euA_code_at cfg 4933 286 rfl (by decide) _ rfl) (euA_code_at cfg 4934 287 rfl (by decide) _ rfl)
        (euA_code_at cfg 4935 288 rfl (by decide) _ rfl) (euA_code_at cfg 4936 289 rfl (by decide) _ rfl)
        (euA_code_at cfg 4937 290 rfl (by decide) _ rfl) (euA_code_at cfg 4938 291 rfl (by decide) _ rfl)
        (euA_code_slice cfg 292 17 (by decide) _ eu_lcp_mb1_eq)
        (euA_code_at cfg 4956 309 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 4957 310 rfl (by decide) _ rfl) (euA_code_at cfg 4958 311 rfl (by decide) _ rfl)
        (euA_code_at cfg 4959 312 rfl (by decide) _ rfl) (euA_code_at cfg 4960 313 rfl (by decide) _ rfl)
        (euA_code_at cfg 4961 314 rfl (by decide) _ rfl)
        rfl (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
        (realizes_of_memory hreal hs3_mem) (by rw [getMem_of_mem_eq hs3_mem _]; exact hC) (by rw [getMem_of_mem_eq hs3_mem _]; exact hK2) (by rw [getMem_of_mem_eq hs3_mem _]; exact hR1)
    let v1 := CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) (CellReduction64.wide 1) (cw.toInt * vals (CellStaging64.basis r1 k2))
    have hm1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m1.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm1_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by rw [getMem_of_mem_eq hs3_mem _])
    -- 2. wide 2 := d * basis[r2, k2] (`4962..4998`)
    obtain ⟨m2, sm2, cm2, cM2, hm2_pc, hm2_real, hm2_l2, hm2_ctrl, hm2_28, hm2_29, hm2_30, hm2_fr, hsm2, hcm2⟩ :=
      w6_eu_lcp_mul_basis hs hkp hp 4962 ES_D ES_R2 true (BitVec.ofNat 21 2095876) (BitVec.ofNat 21 2089444) m1 v1 dw r2 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr2 (by omega) hd
        (euA_code_at cfg 4962 315 rfl (by decide) _ rfl) (euA_code_at cfg 4963 316 rfl (by decide) _ rfl)
        (euA_code_at cfg 4964 317 rfl (by decide) _ rfl) (euA_code_at cfg 4965 318 rfl (by decide) _ rfl)
        (euA_code_at cfg 4966 319 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 4967 320 rfl (by decide) _ rfl) (euA_code_at cfg 4968 321 rfl (by decide) _ rfl)
        (euA_code_at cfg 4969 322 rfl (by decide) _ rfl) (euA_code_at cfg 4970 323 rfl (by decide) _ rfl)
        (euA_code_at cfg 4971 324 rfl (by decide) _ rfl) (euA_code_at cfg 4972 325 rfl (by decide) _ rfl)
        (euA_code_at cfg 4973 326 rfl (by decide) _ rfl) (euA_code_at cfg 4974 327 rfl (by decide) _ rfl)
        (euA_code_slice cfg 328 17 (by decide) _ eu_lcp_mb2_eq)
        (euA_code_at cfg 4992 345 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 4993 346 rfl (by decide) _ rfl) (euA_code_at cfg 4994 347 rfl (by decide) _ rfl)
        (euA_code_at cfg 4995 348 rfl (by decide) _ rfl) (euA_code_at cfg 4996 349 rfl (by decide) _ rfl)
        (euA_code_at cfg 4997 350 rfl (by decide) _ rfl)
        hm1_pc hm1_28 hm1_29 hm1_real
        ((hm1_w6 (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide))).trans hD)
        ((hm1_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
        ((hm1_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let v2 := CellHeap64.assign (CellHeap64.assign v1 (CellReduction64.wide 0) dw.toInt) (CellReduction64.wide 2) (dw.toInt * v1 (CellStaging64.basis r2 k2))
    have hm2_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m2.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm2_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm1_w6 off hoff)
    have hm2_l1 : Digit32Cell.usedLength m2 ((CellReduction64.wide 1).pointer heap) ≤ 21 := by
      have hv2_1 : v2 (CellReduction64.wide 1) = cw.toInt * vals (CellStaging64.basis r1 k2) := by
        simp [v2, v1, CellHeap64.assign, CellReduction64.wide]
      have habs : |cw.toInt * vals (CellStaging64.basis r1 k2)| < (2 : Int) ^ (32 * 21) := by
        rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 21 = 32 * 2 + 32 * 19)).trans (pow_add (2 : Int) _ _)]
        exact mul_lt_mul'' (lt_trans hc (by decide)) (eu_abs_lt_of_realizes hreal hb1_pl) (abs_nonneg _) (abs_nonneg _)
      exact eu_usedLength_le_of_abs hm2_real (by change 1 < 4; decide) (by decide) (by change |v2 (CellReduction64.wide 1)| < _; rw [hv2_1]; exact habs)
    -- 3. wide 3 := wide 1 + wide 2 (`4998..5019`)
    obtain ⟨m3, sm3, cm3, cA3, hm3_pc, hm3_real, hm3_ctrl, hm3_28, hm3_29, hm3_30, hm3_fr, hsm3, hcm3⟩ :=
      w6_eu_lcp_add_w1w2 hs hkp hp 4998 false (BitVec.ofNat 21 2089576) m2 v2 21 (by decide) (by decide)
        (euA_code_slice cfg 351 15 (by decide) _ eu_lcp_ab3_eq)
        (euA_code_at cfg 5013 366 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5014 367 rfl (by decide) _ rfl) (euA_code_at cfg 5015 368 rfl (by decide) _ rfl)
        (euA_code_at cfg 5016 369 rfl (by decide) _ rfl) (euA_code_at cfg 5017 370 rfl (by decide) _ rfl)
        (euA_code_at cfg 5018 371 rfl (by decide) _ rfl)
        hm2_pc hm2_29 hm2_real hm2_l1 hm2_l2
    let v3 := CellHeap64.assign v2 (CellReduction64.wide 3) (v2 (CellReduction64.wide 1) + v2 (CellReduction64.wide 2))
    have hm3_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m3.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm3_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm2_w6 off hoff)
    -- 4. wide 1 := α * basis[r1, k2] (`5019..5055`)
    obtain ⟨m4, sm4, cm4, cM4, hm4_pc, hm4_real, hm4_l1, hm4_ctrl, hm4_28, hm4_29, hm4_30, hm4_fr, hsm4, hcm4⟩ :=
      w6_eu_lcp_mul_basis hs hkp hp 5019 ES_ALPHA ES_R1 false (BitVec.ofNat 21 2095648) (BitVec.ofNat 21 2089216) m3 v3 αw r1 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr1 (by omega) hα
        (euA_code_at cfg 5019 372 rfl (by decide) _ rfl) (euA_code_at cfg 5020 373 rfl (by decide) _ rfl)
        (euA_code_at cfg 5021 374 rfl (by decide) _ rfl) (euA_code_at cfg 5022 375 rfl (by decide) _ rfl)
        (euA_code_at cfg 5023 376 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5024 377 rfl (by decide) _ rfl) (euA_code_at cfg 5025 378 rfl (by decide) _ rfl)
        (euA_code_at cfg 5026 379 rfl (by decide) _ rfl) (euA_code_at cfg 5027 380 rfl (by decide) _ rfl)
        (euA_code_at cfg 5028 381 rfl (by decide) _ rfl) (euA_code_at cfg 5029 382 rfl (by decide) _ rfl)
        (euA_code_at cfg 5030 383 rfl (by decide) _ rfl) (euA_code_at cfg 5031 384 rfl (by decide) _ rfl)
        (euA_code_slice cfg 385 17 (by decide) _ eu_lcp_mb4_eq)
        (euA_code_at cfg 5049 402 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5050 403 rfl (by decide) _ rfl) (euA_code_at cfg 5051 404 rfl (by decide) _ rfl)
        (euA_code_at cfg 5052 405 rfl (by decide) _ rfl) (euA_code_at cfg 5053 406 rfl (by decide) _ rfl)
        (euA_code_at cfg 5054 407 rfl (by decide) _ rfl)
        hm3_pc hm3_28 hm3_29 hm3_real
        ((hm3_w6 (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide))).trans hA)
        ((hm3_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
        ((hm3_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide))).trans hR1)
    let v4 := CellHeap64.assign (CellHeap64.assign v3 (CellReduction64.wide 0) αw.toInt) (CellReduction64.wide 1) (αw.toInt * v3 (CellStaging64.basis r1 k2))
    have hm4_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m4.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm4_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm3_w6 off hoff)
    -- 5. wide 2 := β * basis[r2, k2] (`5055..5091`)
    obtain ⟨m5, sm5, cm5, cM5, hm5_pc, hm5_real, hm5_l2, hm5_ctrl, hm5_28, hm5_29, hm5_30, hm5_fr, hsm5, hcm5⟩ :=
      w6_eu_lcp_mul_basis hs hkp hp 5055 ES_BETA ES_R2 true (BitVec.ofNat 21 2095504) (BitVec.ofNat 21 2089072) m4 v4 βw r2 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr2 (by omega) hβ
        (euA_code_at cfg 5055 408 rfl (by decide) _ rfl) (euA_code_at cfg 5056 409 rfl (by decide) _ rfl)
        (euA_code_at cfg 5057 410 rfl (by decide) _ rfl) (euA_code_at cfg 5058 411 rfl (by decide) _ rfl)
        (euA_code_at cfg 5059 412 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5060 413 rfl (by decide) _ rfl) (euA_code_at cfg 5061 414 rfl (by decide) _ rfl)
        (euA_code_at cfg 5062 415 rfl (by decide) _ rfl) (euA_code_at cfg 5063 416 rfl (by decide) _ rfl)
        (euA_code_at cfg 5064 417 rfl (by decide) _ rfl) (euA_code_at cfg 5065 418 rfl (by decide) _ rfl)
        (euA_code_at cfg 5066 419 rfl (by decide) _ rfl) (euA_code_at cfg 5067 420 rfl (by decide) _ rfl)
        (euA_code_slice cfg 421 17 (by decide) _ eu_lcp_mb5_eq)
        (euA_code_at cfg 5085 438 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5086 439 rfl (by decide) _ rfl) (euA_code_at cfg 5087 440 rfl (by decide) _ rfl)
        (euA_code_at cfg 5088 441 rfl (by decide) _ rfl) (euA_code_at cfg 5089 442 rfl (by decide) _ rfl)
        (euA_code_at cfg 5090 443 rfl (by decide) _ rfl)
        hm4_pc hm4_28 hm4_29 hm4_real
        ((hm4_w6 (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide))).trans hB)
        ((hm4_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
        ((hm4_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let v5 := CellHeap64.assign (CellHeap64.assign v4 (CellReduction64.wide 0) βw.toInt) (CellReduction64.wide 2) (βw.toInt * v4 (CellStaging64.basis r2 k2))
    have hm5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm4_w6 off hoff)
    have hv5_1 : v5 (CellReduction64.wide 1) = αw.toInt * vals (CellStaging64.basis r1 k2) := by
      simp [v5, v4, v3, v2, v1, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
    have hm5_l1 : Digit32Cell.usedLength m5 ((CellReduction64.wide 1).pointer heap) ≤ 21 := by
      have habs : |αw.toInt * vals (CellStaging64.basis r1 k2)| < (2 : Int) ^ (32 * 21) := by
        rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 21 = 32 * 2 + 32 * 19)).trans (pow_add (2 : Int) _ _)]
        exact mul_lt_mul'' (lt_trans hα (by decide)) (eu_abs_lt_of_realizes hreal hb1_pl) (abs_nonneg _) (abs_nonneg _)
      exact eu_usedLength_le_of_abs hm5_real (by change 1 < 4; decide) (by decide) (by change |v5 (CellReduction64.wide 1)| < _; rw [hv5_1]; exact habs)
    -- 6. wide 0 := wide 1 + wide 2 (`5091..5111`)
    obtain ⟨m6, sm6, cm6, cA6, hm6_pc, hm6_real, hm6_ctrl, hm6_28, hm6_29, hm6_30, hm6_fr, hsm6, hcm6⟩ :=
      w6_eu_lcp_add_w1w2 hs hkp hp 5091 true (BitVec.ofNat 21 2089208) m5 v5 21 (by decide) (by decide)
        (euA_code_slice cfg 444 14 (by decide) _ eu_lcp_ab0_eq)
        (euA_code_at cfg 5105 458 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5106 459 rfl (by decide) _ rfl) (euA_code_at cfg 5107 460 rfl (by decide) _ rfl)
        (euA_code_at cfg 5108 461 rfl (by decide) _ rfl) (euA_code_at cfg 5109 462 rfl (by decide) _ rfl)
        (euA_code_at cfg 5110 463 rfl (by decide) _ rfl)
        hm5_pc hm5_29 hm5_real hm5_l1 hm5_l2
    let v6 := CellHeap64.assign v5 (CellReduction64.wide 0) (v5 (CellReduction64.wide 1) + v5 (CellReduction64.wide 2))
    have hm6_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m6.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm6_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm5_w6 off hoff)
    have hv6_w0 : v6 (CellReduction64.wide 0) = αw.toInt * vals (CellStaging64.basis r1 k2) + βw.toInt * vals (CellStaging64.basis r2 k2) := by
      simp [v6, v5, v4, v3, v2, v1, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
    have hv6_w3 : v6 (CellReduction64.wide 3) = cw.toInt * vals (CellStaging64.basis r1 k2) + dw.toInt * vals (CellStaging64.basis r2 k2) := by
      simp [v6, v5, v4, v3, v2, v1, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]
    -- 7a. basis[r1, k2] := wide 0 (`5111..5132`)
    have cK7a := w6_eu_ld_es hs hkp hp 5111 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5111 464 rfl (by decide) _ rfl) (euA_code_at cfg 5112 465 rfl (by decide) _ rfl)
      (euA_code_at cfg 5113 466 rfl (by decide) _ rfl) (euA_code_at cfg 5114 467 rfl (by decide) _ rfl)
      m6 hm6_pc hm6_28 (BitVec.ofNat 64 k2) ((hm6_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u7a := (m6.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5115)
    have cR7a := w6_eu_ld_es hs hkp hp 5115 ES_R1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5115 468 rfl (by decide) _ rfl) (euA_code_at cfg 5116 469 rfl (by decide) _ rfl)
      (euA_code_at cfg 5117 470 rfl (by decide) _ rfl) (euA_code_at cfg 5118 471 rfl (by decide) _ rfl)
      u7a rfl (by simp only [u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_28])
      (BitVec.ofNat 64 r1) (by simp only [u7a, getMem_setPC, getMem_setReg]; exact (hm6_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide))).trans hR1)
    let u7b := (u7a.setReg .x4 (BitVec.ofNat 64 r1)).setPC (pcAt 5119)
    have cCb1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5119)
      eu_lcp_cb1 (by decide) (euA_code_slice cfg 472 12 (by decide) _ eu_lcp_cb1_eq) (by decide) u7b rfl
    let u7 := (AluFast.execAluList u7b eu_lcp_cb1).setPC (pcAt 5131)
    have hu7_mem : u7.mem = m6.mem := by simp [u7, u7b, u7a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu7_real : Realizes u7 heap v6 := realizes_of_memory hm6_real hu7_mem
    have hu7_18 : u7.getReg .x18 = (CellReduction64.wide 0).pointer heap := by
      simp only [u7, eu_lcp_cb1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const]
      rw [show u7b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_29, heap]]
      exact eu_ptr_wide_bv heap 0
    have hu7_20 : u7.getReg .x20 = (CellStaging64.basis r1 k2).pointer heap := by
      simp only [u7, eu_lcp_cb1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      rw [show u7b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_29, heap],
        show u7b.getReg .x4 = BitVec.ofNat 64 r1 by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u7b.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap r1 k2 hr1 (by omega)
    have hu7_l0 : Digit32Cell.usedLength u7 ((CellReduction64.wide 0).pointer heap) ≤ 19 :=
      eu_usedLength_le_of_abs hu7_real hw0_pl (by decide) (by rw [hv6_w0]; exact hfit1 k2 le_rfl hk_lt)
    obtain ⟨m7, sm7, cm7, cCp7, hm7_pc, hm7_real, hm7_ctrl, hm7_reg, hm7_fr, hsm7, hcm7⟩ :=
      w6_eu_copy hs hkp hp 5131 (BitVec.ofNat 21 2088836) u7 v6 (CellReduction64.wide 0) (CellStaging64.basis r1 k2)
        (by decide) (euA_code_at cfg 5131 484 rfl (by decide) _ rfl) rfl (by decide)
        hu7_real hw0_pl hb1_pl hu7_18 hu7_20 hu7_l0
    let v7 := CellHeap64.assign v6 (CellStaging64.basis r1 k2) (v6 (CellReduction64.wide 0))
    have hm7_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m7.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm7_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by rw [getMem_of_mem_eq hu7_mem _]; exact hm6_w6 off hoff)
    have hm7_28 : m7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hm7_reg .x28 (Or.inl rfl)).trans (by
        rw [show u7.getReg .x28 = u7b.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_28, heap])
    have hm7_29 : m7.getReg .x29 = BitVec.ofNat 64 heap :=
      (hm7_reg .x29 (Or.inr (Or.inl rfl))).trans (by
        rw [show u7.getReg .x29 = u7b.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
        simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_29, heap])
    have hm7_30 : m7.getReg .x30 = m6.getReg .x30 :=
      (hm7_reg .x30 (Or.inr (Or.inr rfl))).trans (by
        rw [show u7.getReg .x30 = u7b.getReg .x30 from (getReg_setPC _ _ .x30).trans (AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide))]
        simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    -- 7b. basis[r2, k2] := wide 3 (`5132..5154`)
    have cK8a := w6_eu_ld_es hs hkp hp 5132 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5132 485 rfl (by decide) _ rfl) (euA_code_at cfg 5133 486 rfl (by decide) _ rfl)
      (euA_code_at cfg 5134 487 rfl (by decide) _ rfl) (euA_code_at cfg 5135 488 rfl (by decide) _ rfl)
      m7 hm7_pc hm7_28 (BitVec.ofNat 64 k2) ((hm7_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u8a := (m7.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5136)
    have cR8a := w6_eu_ld_es hs hkp hp 5136 ES_R2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5136 489 rfl (by decide) _ rfl) (euA_code_at cfg 5137 490 rfl (by decide) _ rfl)
      (euA_code_at cfg 5138 491 rfl (by decide) _ rfl) (euA_code_at cfg 5139 492 rfl (by decide) _ rfl)
      u8a rfl (by simp only [u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_28, heap])
      (BitVec.ofNat 64 r2) (by simp only [u8a, getMem_setPC, getMem_setReg]; exact (hm7_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let u8b := (u8a.setReg .x4 (BitVec.ofNat 64 r2)).setPC (pcAt 5140)
    have cCb2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5140)
      eu_lcp_cb2 (by decide) (euA_code_slice cfg 493 13 (by decide) _ eu_lcp_cb2_eq) (by decide) u8b rfl
    let u8 := (AluFast.execAluList u8b eu_lcp_cb2).setPC (pcAt 5153)
    have hu8_mem : u8.mem = m7.mem := by simp [u8, u8b, u8a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu8_real : Realizes u8 heap v7 := realizes_of_memory hm7_real hu8_mem
    have hu8_18 : u8.getReg .x18 = (CellReduction64.wide 3).pointer heap := by
      simp only [u8, eu_lcp_cb2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide3_const]
      rw [show u8b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_29]]
      exact eu_ptr_wide_bv heap 3
    have hu8_20 : u8.getReg .x20 = (CellStaging64.basis r2 k2).pointer heap := by
      simp only [u8, eu_lcp_cb2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, getReg_x0, BitVec.zero_add,
        signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const]
      rw [show u8b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_29],
        show u8b.getReg .x4 = BitVec.ofNat 64 r2 by simp only [u8b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u8b.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_basis_bv heap r2 k2 hr2 (by omega)
    have hv7_w3 : v7 (CellReduction64.wide 3) = cw.toInt * vals (CellStaging64.basis r1 k2) + dw.toInt * vals (CellStaging64.basis r2 k2) := by
      rw [show v7 (CellReduction64.wide 3) = v6 (CellReduction64.wide 3) by simp [v7, CellHeap64.assign, CellStaging64.basis, CellReduction64.wide]]
      exact hv6_w3
    have hu8_l3 : Digit32Cell.usedLength u8 ((CellReduction64.wide 3).pointer heap) ≤ 19 :=
      eu_usedLength_le_of_abs hu8_real hw3_pl (by decide) (by rw [hv7_w3]; exact hfit2 k2 le_rfl hk_lt)
    obtain ⟨m8, sm8, cm8, cCp8, hm8_pc, hm8_real, hm8_ctrl, hm8_reg, hm8_fr, hsm8, hcm8⟩ :=
      w6_eu_copy hs hkp hp 5153 (BitVec.ofNat 21 2088748) u8 v7 (CellReduction64.wide 3) (CellStaging64.basis r2 k2)
        (by decide) (euA_code_at cfg 5153 506 rfl (by decide) _ rfl) rfl (by decide)
        hu8_real hw3_pl hb2_pl hu8_18 hu8_20 hu8_l3
    let v8 := CellHeap64.assign v7 (CellStaging64.basis r2 k2) (v7 (CellReduction64.wide 3))
    have hm8_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m8.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm8_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by rw [getMem_of_mem_eq hu8_mem _]; exact hm7_w6 off hoff)
    have hm8_28 : m8.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hm8_reg .x28 (Or.inl rfl)).trans (by
        rw [show u8.getReg .x28 = u8b.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_28])
    have hm8_29 : m8.getReg .x29 = BitVec.ofNat 64 heap :=
      (hm8_reg .x29 (Or.inr (Or.inl rfl))).trans (by
        rw [show u8.getReg .x29 = u8b.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
        simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_29])
    have hm8_30 : m8.getReg .x30 = s.getReg .x30 :=
      (hm8_reg .x30 (Or.inr (Or.inr rfl))).trans (by
        rw [show u8.getReg .x30 = u8b.getReg .x30 from (getReg_setPC _ _ .x30).trans (AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide))]
        simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        exact hm7_30.trans (hm6_30.trans (hm5_30.trans (hm4_30.trans (hm3_30.trans (hm2_30.trans (hm1_30.trans (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]))))))))
    -- Increment k2 (`5154..5163`)
    have cK2_i := w6_eu_ld_es hs hkp hp 5154 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5154 507 rfl (by decide) _ rfl) (euA_code_at cfg 5155 508 rfl (by decide) _ rfl)
      (euA_code_at cfg 5156 509 rfl (by decide) _ rfl) (euA_code_at cfg 5157 510 rfl (by decide) _ rfl)
      m8 hm8_pc hm8_28 (BitVec.ofNat 64 k2) ((hm8_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let m8a := (m8.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5158)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (euA_code_at cfg 5158 511 rfl (by decide) _ rfl) m8a rfl
      (val := BitVec.ofNat 64 (k2 + 1)) (by simp only [m8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 1) (by decide), ← BitVec.ofNat_add])
    let m8b := (m8a.setReg .x2 (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 5159)
    have cSd := w6_eu_sd_es hs hkp hp 5159 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5159 512 rfl (by decide) _ rfl) (euA_code_at cfg 5160 513 rfl (by decide) _ rfl)
      (euA_code_at cfg 5161 514 rfl (by decide) _ rfl) (euA_code_at cfg 5162 515 rfl (by decide) _ rfl)
      m8b rfl (by simp only [m8b, m8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm8_28, heap])
      (BitVec.ofNat 64 (k2 + 1)) (by simp only [m8b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let m8c := ((m8b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)).setMem
      (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 5163)
    have cJ := w6_step_jal_x0 (regions := regs) (by decide) _
      (euA_code_at cfg 5163 516 rfl (by decide) _ rfl) m8c rfl
      (by decide : pcAt 5163 + signExtend21 (BitVec.ofNat 21 2096180) = pcAt 4920)
    let mNext := m8c.setPC (pcAt 4920)
    have hmNext_real : Realizes mNext heap v8 := by
      have hm8b_real : Realizes (m8b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)) heap v8 :=
        realizes_of_memory hm8_real (by simp [m8b, m8a, mem_setPC, mem_setReg_eq])
      exact realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide) hm8b_real) (by simp [mNext, m8c, mem_setPC, heap]; rfl)
    have hmNext_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        mNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne_k => by
      simp only [mNext, m8c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) hne_k)]
      simp only [m8b, m8a, getMem_setPC, getMem_setReg]; exact hm8_w6 off hoff
    have hmNext_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → mNext.getReg r = s.getReg r := fun r hr => by
      rw [show mNext.getReg r = m8.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mNext, m8c, m8b, m8a, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
      rcases hr with rfl | rfl | rfl
      · exact hm8_28.trans hx28.symm
      · exact hm8_29.trans hx29.symm
      · exact hm8_30
    have hv8_oth : ∀ cell, cell.kind ≠ .wide → cell ≠ CellStaging64.basis r1 k2 → cell ≠ CellStaging64.basis r2 k2 → v8 cell = vals cell := by
      intro cell hnw hne1 hne2
      simp only [v8, v7, v6, v5, v4, v3, v2, v1, CellHeap64.assign]
      have hw : ∀ j, cell ≠ CellReduction64.wide j := fun j h => hnw (by rw [h]; rfl)
      simp [hne1, hne2, hw 0, hw 1, hw 2, hw 3]
    have hv8_r1 : v8 (CellStaging64.basis r1 k2) = αw.toInt * vals (CellStaging64.basis r1 k2) + βw.toInt * vals (CellStaging64.basis r2 k2) := by
      have hne12 : CellStaging64.basis r1 k2 ≠ CellStaging64.basis r2 k2 := by simp [CellStaging64.basis]; omega
      simp only [v8, v7, CellHeap64.assign, hne12, ↓reduceIte]; exact hv6_w0
    have hv8_r2 : v8 (CellStaging64.basis r2 k2) = cw.toInt * vals (CellStaging64.basis r1 k2) + dw.toInt * vals (CellStaging64.basis r2 k2) := by
      simp only [v8, CellHeap64.assign, ↓reduceIte]; exact hv7_w3
    obtain ⟨t, st', cy', vals', cRest, ht_pc, ht_real, ht_vals, ht_ctrl, ht_reg, ht_w6, hst', hcy'⟩ :=
      ih (k2 + 1) (by omega) mNext v8
        (fun col hc1 hc2 => by
          rw [hv8_oth _ (by show Kind.basis ≠ Kind.wide; decide) (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega),
            hv8_oth _ (by show Kind.basis ≠ Kind.wide; decide) (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega)]
          exact hfit1 col (by omega) hc2)
        (fun col hc1 hc2 => by
          rw [hv8_oth _ (by show Kind.basis ≠ Kind.wide; decide) (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega),
            hv8_oth _ (by show Kind.basis ≠ Kind.wide; decide) (by simp [CellStaging64.basis]; omega) (by simp [CellStaging64.basis]; omega)]
          exact hfit2 col (by omega) hc2)
        rfl ((hmNext_keep .x28 (Or.inl rfl)).trans hx28) ((hmNext_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
        hmNext_real
        ((hmNext_w6 (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
        ((hmNext_w6 (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_K2; omega)).trans hA)
        ((hmNext_w6 (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide)) (by unfold ES_BETA ES_K2; omega)).trans hB)
        ((hmNext_w6 (W6_EU_SCR + ES_C) (w6_eu_scr_ok (by decide)) (by unfold ES_C ES_K2; omega)).trans hC)
        ((hmNext_w6 (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide)) (by unfold ES_D ES_K2; omega)).trans hD)
        ((hmNext_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_K2; omega)).trans hR1)
        ((hmNext_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_K2; omega)).trans hR2)
        (by simp only [mNext, m8c, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq) (by omega)
    have cIter := (((((((((((((((((((cLd.trans cN).trans cBr).trans cM1).trans cM2).trans cA3).trans cM4).trans cM5).trans cA6).trans cK7a).trans cR7a).trans cCb1).trans cCp7).trans cK8a).trans cR8a).trans cCb2).trans cCp8).trans cK2_i).trans cInc).trans (cSd.trans cJ))
    have hctrl_iter : ControlFrame s mNext heap := fun slot hsl => by
      simp only [mNext, m8c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl))]
      simp only [m8b, m8a, getMem_setPC, getMem_setReg]
      exact (hm8_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu8_mem _]; exact (hm7_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu7_mem _]; exact (hm6_ctrl slot hsl).trans ((hm5_ctrl slot hsl).trans ((hm4_ctrl slot hsl).trans ((hm3_ctrl slot hsl).trans ((hm2_ctrl slot hsl).trans ((hm1_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hs3_mem _]))))))))
    refine ⟨t, _, _, vals', cIter.trans cRest, ht_pc, ht_real,
      fun cell hnw => (ht_vals cell hnw).trans (lincomb_basis_step_eq hr1 hr2 hne hk_lt hn hv8_r1 hv8_r2 hv8_oth cell hnw),
      fun slot hsl => (ht_ctrl slot hsl).trans (hctrl_iter slot hsl),
      fun r hr => (ht_reg r hr).trans (hmNext_keep r hr),
      fun off hoff hne_k => (ht_w6 off hoff hne_k).trans (hmNext_w6 off hoff hne_k),
      ?_, ?_⟩
    · have h1 : eu_lcp_cb1.length = 12 := rfl; have h2 : eu_lcp_cb2.length = 13 := rfl
      dsimp only [heap] at hu7_l0 hu8_l3; rw [h1, h2]; omega
    · have h1 : AluFast.aluCycles eu_lcp_cb1 = 13 := rfl; have h2 : AluFast.aluCycles eu_lcp_cb2 = 14 := rfl
      dsimp only [heap] at hu7_l0 hu8_l3; rw [h1, h2]; omega

private theorem lcp_n_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (r1 r2 m k2 : Nat) (αw βw cw dw : Word)
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hm : m ≤ 1024) (hk2 : k2 ≤ m)
    (hα : |αw.toInt| < 2 ^ 63) (hβ : |βw.toInt| < 2 ^ 63) (hc : |cw.toInt| < 2 ^ 63) (hd : |dw.toInt| < 2 ^ 63)
    (s : State) (vals : Heap)
    (hfit1 : ∀ j, k2 ≤ j → j < m →
      |αw.toInt * vals (CellStaging64.nu r1 j) + βw.toInt * vals (CellStaging64.nu r2 j)| < (2 : Int) ^ (32 * 35137))
    (hfit2 : ∀ j, k2 ≤ j → j < m →
      |cw.toInt * vals (CellStaging64.nu r1 j) + dw.toInt * vals (CellStaging64.nu r2 j)| < (2 : Int) ^ (32 * 35137))
    (hpc : s.pc = pcAt 5168)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hA : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_ALPHA) = αw)
    (hB : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_BETA) = βw)
    (hC : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_C) = cw)
    (hD : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_D) = dw)
    (hR1 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R1) = BitVec.ofNat 64 r1)
    (hR2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_R2) = BitVec.ofNat 64 r2)
    (hNL : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_NULEN) = BitVec.ofNat 64 m)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 k2) :
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5421 ∧
      Realizes t (w6Heap cfg p k a b) vals' ∧
      (∀ cell, cell.kind ≠ .wide → vals' cell = lincombNuFrom vals r1 r2 k2 m αw.toInt βw.toInt cw.toInt dw.toInt cell) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        t.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off)) ∧
      st ≤ 12000000 * (m - k2) + 9 ∧ cy ≤ 12000000 * (m - k2) + 9 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hscr : W6_EU_SCR + 128 ≤ W6_EXTRA_BYTES := by have := w6_eu_scr_val; have := w6_extra_bytes_val; omega
  generalize hrem_eq : m - k2 = rem
  induction rem generalizing k2 s vals with
  | zero =>
    have hkeq : k2 = m := by omega
    subst k2
    have cLd := w6_eu_ld_es hs hkp hp 5168 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5168 521 rfl (by decide) _ rfl) (euA_code_at cfg 5169 522 rfl (by decide) _ rfl)
      (euA_code_at cfg 5170 523 rfl (by decide) _ rfl) (euA_code_at cfg 5171 524 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 m) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 m)).setPC (pcAt 5172)
    have cM := w6_eu_ld_es hs hkp hp 5172 ES_NULEN .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5172 525 rfl (by decide) _ rfl) (euA_code_at cfg 5173 526 rfl (by decide) _ rfl)
      (euA_code_at cfg 5174 527 rfl (by decide) _ rfl) (euA_code_at cfg 5175 528 rfl (by decide) _ rfl)
      s1 rfl (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (BitVec.ofNat 64 m) (by simp [s1, getMem_setPC, getMem_setReg, hNL])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 m)).setPC (pcAt 5176)
    have cBr := w6_step_bge_ge (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 5176 529 rfl (by decide) _ rfl) s2 rfl
      (by simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [Bool.eq_false_iff, ne_eq, BitVec.slt_iff_toInt_lt]; exact lt_irrefl _)
      (by decide : pcAt 5176 + signExtend13 (BitVec.ofNat 13 980) = pcAt 5421)
    refine ⟨s2.setPC (pcAt 5421), 9, 9, vals, (cLd.trans cM).trans cBr, rfl,
      realizes_of_memory hreal (by simp [s2, s1, mem_setPC, mem_setReg_eq]),
      fun cell _ => by cases cell with | mk k i => cases k <;> (simp only [lincombNuFrom]; try (split_ifs <;> first | rfl | omega)),
      fun slot _ => by simp [s2, s1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl | rfl | rfl <;> simp only [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp [s2, s1, getMem_setPC, getMem_setReg], by omega, by omega⟩
  | succ rem ih =>
    have hk_lt : k2 < m := by omega
    have hn1_pl : (CellStaging64.nu r1 k2).placed := by change 1024 * r1 + k2 < 1024 * 1024; omega
    have hn2_pl : (CellStaging64.nu r2 k2).placed := by change 1024 * r2 + k2 < 1024 * 1024; omega
    have hw0_pl : (CellReduction64.wide 0).placed := by change 0 < 4; decide
    have hw3_pl : (CellReduction64.wide 3).placed := by change 3 < 4; decide
    -- Loop header (`5168..5176`)
    have cLd := w6_eu_ld_es hs hkp hp 5168 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5168 521 rfl (by decide) _ rfl) (euA_code_at cfg 5169 522 rfl (by decide) _ rfl)
      (euA_code_at cfg 5170 523 rfl (by decide) _ rfl) (euA_code_at cfg 5171 524 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 k2) hK2
    let s1 := (s.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5172)
    have cM := w6_eu_ld_es hs hkp hp 5172 ES_NULEN .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5172 525 rfl (by decide) _ rfl) (euA_code_at cfg 5173 526 rfl (by decide) _ rfl)
      (euA_code_at cfg 5174 527 rfl (by decide) _ rfl) (euA_code_at cfg 5175 528 rfl (by decide) _ rfl)
      s1 rfl (by simp only [s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
      (BitVec.ofNat 64 m) (by simp [s1, getMem_setPC, getMem_setReg, hNL])
    let s2 := (s1.setReg .x3 (BitVec.ofNat 64 m)).setPC (pcAt 5176)
    have hslt_k2m : BitVec.slt (BitVec.ofNat 64 k2) (BitVec.ofNat 64 m) = true := by
      rw [BitVec.slt_iff_toInt_lt, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        if_pos (by omega), if_pos (by omega)]; omega
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (euA_code_at cfg 5176 529 rfl (by decide) _ rfl) s2 rfl
      (by simp [s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hslt_k2m])
    let s3 := s2.setPC (pcAt 5177)
    have hs3_mem : s3.mem = s.mem := by simp [s3, s2, s1, mem_setPC, mem_setReg_eq]
    -- 1. wide 1 := c * nu[r1, k2] (`5177..5214`)
    obtain ⟨m1, sm1, cm1, cM1, hm1_pc, hm1_real, hm1_l1, hm1_ctrl, hm1_28, hm1_29, hm1_30, hm1_fr, hsm1, hcm1⟩ :=
      w6_eu_lcp_mul_nu hs hkp hp 5177 ES_C ES_R1 false (BitVec.ofNat 21 2095016) (BitVec.ofNat 21 2088580) s3 vals cw r1 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr1 (by omega) hc
        (euA_code_at cfg 5177 530 rfl (by decide) _ rfl) (euA_code_at cfg 5178 531 rfl (by decide) _ rfl)
        (euA_code_at cfg 5179 532 rfl (by decide) _ rfl) (euA_code_at cfg 5180 533 rfl (by decide) _ rfl)
        (euA_code_at cfg 5181 534 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5182 535 rfl (by decide) _ rfl) (euA_code_at cfg 5183 536 rfl (by decide) _ rfl)
        (euA_code_at cfg 5184 537 rfl (by decide) _ rfl) (euA_code_at cfg 5185 538 rfl (by decide) _ rfl)
        (euA_code_at cfg 5186 539 rfl (by decide) _ rfl) (euA_code_at cfg 5187 540 rfl (by decide) _ rfl)
        (euA_code_at cfg 5188 541 rfl (by decide) _ rfl) (euA_code_at cfg 5189 542 rfl (by decide) _ rfl)
        (euA_code_slice cfg 543 18 (by decide) _ eu_lcp_mn1_eq)
        (euA_code_at cfg 5208 561 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5209 562 rfl (by decide) _ rfl) (euA_code_at cfg 5210 563 rfl (by decide) _ rfl)
        (euA_code_at cfg 5211 564 rfl (by decide) _ rfl) (euA_code_at cfg 5212 565 rfl (by decide) _ rfl)
        (euA_code_at cfg 5213 566 rfl (by decide) _ rfl)
        rfl (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29])
        (realizes_of_memory hreal hs3_mem) (by rw [getMem_of_mem_eq hs3_mem _]; exact hC) (by rw [getMem_of_mem_eq hs3_mem _]; exact hK2) (by rw [getMem_of_mem_eq hs3_mem _]; exact hR1)
    let v1 := CellHeap64.assign (CellHeap64.assign vals (CellReduction64.wide 0) cw.toInt) (CellReduction64.wide 1) (cw.toInt * vals (CellStaging64.nu r1 k2))
    have hm1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m1.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm1_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by rw [getMem_of_mem_eq hs3_mem _])
    -- 2. wide 2 := d * nu[r2, k2] (`5214..5251`)
    obtain ⟨m2, sm2, cm2, cM2, hm2_pc, hm2_real, hm2_l2, hm2_ctrl, hm2_28, hm2_29, hm2_30, hm2_fr, hsm2, hcm2⟩ :=
      w6_eu_lcp_mul_nu hs hkp hp 5214 ES_D ES_R2 true (BitVec.ofNat 21 2094868) (BitVec.ofNat 21 2088432) m1 v1 dw r2 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr2 (by omega) hd
        (euA_code_at cfg 5214 567 rfl (by decide) _ rfl) (euA_code_at cfg 5215 568 rfl (by decide) _ rfl)
        (euA_code_at cfg 5216 569 rfl (by decide) _ rfl) (euA_code_at cfg 5217 570 rfl (by decide) _ rfl)
        (euA_code_at cfg 5218 571 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5219 572 rfl (by decide) _ rfl) (euA_code_at cfg 5220 573 rfl (by decide) _ rfl)
        (euA_code_at cfg 5221 574 rfl (by decide) _ rfl) (euA_code_at cfg 5222 575 rfl (by decide) _ rfl)
        (euA_code_at cfg 5223 576 rfl (by decide) _ rfl) (euA_code_at cfg 5224 577 rfl (by decide) _ rfl)
        (euA_code_at cfg 5225 578 rfl (by decide) _ rfl) (euA_code_at cfg 5226 579 rfl (by decide) _ rfl)
        (euA_code_slice cfg 580 18 (by decide) _ eu_lcp_mn2_eq)
        (euA_code_at cfg 5245 598 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5246 599 rfl (by decide) _ rfl) (euA_code_at cfg 5247 600 rfl (by decide) _ rfl)
        (euA_code_at cfg 5248 601 rfl (by decide) _ rfl) (euA_code_at cfg 5249 602 rfl (by decide) _ rfl)
        (euA_code_at cfg 5250 603 rfl (by decide) _ rfl)
        hm1_pc hm1_28 hm1_29 hm1_real
        ((hm1_w6 (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide))).trans hD)
        ((hm1_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
        ((hm1_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let v2 := CellHeap64.assign (CellHeap64.assign v1 (CellReduction64.wide 0) dw.toInt) (CellReduction64.wide 2) (dw.toInt * v1 (CellStaging64.nu r2 k2))
    have hm2_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m2.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm2_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm1_w6 off hoff)
    have hm2_l1 : Digit32Cell.usedLength m2 ((CellReduction64.wide 1).pointer heap) ≤ 35139 := by
      have hv2_1 : v2 (CellReduction64.wide 1) = cw.toInt * vals (CellStaging64.nu r1 k2) := by
        simp [v2, v1, CellHeap64.assign, CellReduction64.wide]
      have habs : |cw.toInt * vals (CellStaging64.nu r1 k2)| < (2 : Int) ^ (32 * 35139) := by
        rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 35139 = 32 * 2 + 32 * 35137)).trans (pow_add (2 : Int) _ _)]
        exact mul_lt_mul'' (lt_trans hc (by decide)) (eu_abs_lt_of_realizes hreal hn1_pl) (abs_nonneg _) (abs_nonneg _)
      exact eu_usedLength_le_of_abs hm2_real (by change 1 < 4; decide) (by decide) (by change |v2 (CellReduction64.wide 1)| < _; rw [hv2_1]; exact habs)
    -- 3. wide 3 := wide 1 + wide 2 (`5251..5272`)
    obtain ⟨m3, sm3, cm3, cA3, hm3_pc, hm3_real, hm3_ctrl, hm3_28, hm3_29, hm3_30, hm3_fr, hsm3, hcm3⟩ :=
      w6_eu_lcp_add_w1w2 hs hkp hp 5251 false (BitVec.ofNat 21 2088564) m2 v2 35139 (by decide) (by decide)
        (euA_code_slice cfg 604 15 (by decide) _ eu_lcp_an3_eq)
        (euA_code_at cfg 5266 619 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5267 620 rfl (by decide) _ rfl) (euA_code_at cfg 5268 621 rfl (by decide) _ rfl)
        (euA_code_at cfg 5269 622 rfl (by decide) _ rfl) (euA_code_at cfg 5270 623 rfl (by decide) _ rfl)
        (euA_code_at cfg 5271 624 rfl (by decide) _ rfl)
        hm2_pc hm2_29 hm2_real hm2_l1 hm2_l2
    let v3 := CellHeap64.assign v2 (CellReduction64.wide 3) (v2 (CellReduction64.wide 1) + v2 (CellReduction64.wide 2))
    have hm3_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m3.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm3_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm2_w6 off hoff)
    -- 4. wide 1 := α * nu[r1, k2] (`5272..5309`)
    obtain ⟨m4, sm4, cm4, cM4, hm4_pc, hm4_real, hm4_l1, hm4_ctrl, hm4_28, hm4_29, hm4_30, hm4_fr, hsm4, hcm4⟩ :=
      w6_eu_lcp_mul_nu hs hkp hp 5272 ES_ALPHA ES_R1 false (BitVec.ofNat 21 2094636) (BitVec.ofNat 21 2088200) m3 v3 αw r1 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr1 (by omega) hα
        (euA_code_at cfg 5272 625 rfl (by decide) _ rfl) (euA_code_at cfg 5273 626 rfl (by decide) _ rfl)
        (euA_code_at cfg 5274 627 rfl (by decide) _ rfl) (euA_code_at cfg 5275 628 rfl (by decide) _ rfl)
        (euA_code_at cfg 5276 629 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5277 630 rfl (by decide) _ rfl) (euA_code_at cfg 5278 631 rfl (by decide) _ rfl)
        (euA_code_at cfg 5279 632 rfl (by decide) _ rfl) (euA_code_at cfg 5280 633 rfl (by decide) _ rfl)
        (euA_code_at cfg 5281 634 rfl (by decide) _ rfl) (euA_code_at cfg 5282 635 rfl (by decide) _ rfl)
        (euA_code_at cfg 5283 636 rfl (by decide) _ rfl) (euA_code_at cfg 5284 637 rfl (by decide) _ rfl)
        (euA_code_slice cfg 638 18 (by decide) _ eu_lcp_mn4_eq)
        (euA_code_at cfg 5303 656 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5304 657 rfl (by decide) _ rfl) (euA_code_at cfg 5305 658 rfl (by decide) _ rfl)
        (euA_code_at cfg 5306 659 rfl (by decide) _ rfl) (euA_code_at cfg 5307 660 rfl (by decide) _ rfl)
        (euA_code_at cfg 5308 661 rfl (by decide) _ rfl)
        hm3_pc hm3_28 hm3_29 hm3_real
        ((hm3_w6 (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide))).trans hA)
        ((hm3_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
        ((hm3_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide))).trans hR1)
    let v4 := CellHeap64.assign (CellHeap64.assign v3 (CellReduction64.wide 0) αw.toInt) (CellReduction64.wide 1) (αw.toInt * v3 (CellStaging64.nu r1 k2))
    have hm4_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m4.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm4_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm3_w6 off hoff)
    -- 5. wide 2 := β * nu[r2, k2] (`5309..5346`)
    obtain ⟨m5, sm5, cm5, cM5, hm5_pc, hm5_real, hm5_l2, hm5_ctrl, hm5_28, hm5_29, hm5_30, hm5_fr, hsm5, hcm5⟩ :=
      w6_eu_lcp_mul_nu hs hkp hp 5309 ES_BETA ES_R2 true (BitVec.ofNat 21 2094488) (BitVec.ofNat 21 2088052) m4 v4 βw r2 k2
        (by decide) (by decide) (by decide) (by decide) (by decide) hr2 (by omega) hβ
        (euA_code_at cfg 5309 662 rfl (by decide) _ rfl) (euA_code_at cfg 5310 663 rfl (by decide) _ rfl)
        (euA_code_at cfg 5311 664 rfl (by decide) _ rfl) (euA_code_at cfg 5312 665 rfl (by decide) _ rfl)
        (euA_code_at cfg 5313 666 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5314 667 rfl (by decide) _ rfl) (euA_code_at cfg 5315 668 rfl (by decide) _ rfl)
        (euA_code_at cfg 5316 669 rfl (by decide) _ rfl) (euA_code_at cfg 5317 670 rfl (by decide) _ rfl)
        (euA_code_at cfg 5318 671 rfl (by decide) _ rfl) (euA_code_at cfg 5319 672 rfl (by decide) _ rfl)
        (euA_code_at cfg 5320 673 rfl (by decide) _ rfl) (euA_code_at cfg 5321 674 rfl (by decide) _ rfl)
        (euA_code_slice cfg 675 18 (by decide) _ eu_lcp_mn5_eq)
        (euA_code_at cfg 5340 693 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5341 694 rfl (by decide) _ rfl) (euA_code_at cfg 5342 695 rfl (by decide) _ rfl)
        (euA_code_at cfg 5343 696 rfl (by decide) _ rfl) (euA_code_at cfg 5344 697 rfl (by decide) _ rfl)
        (euA_code_at cfg 5345 698 rfl (by decide) _ rfl)
        hm4_pc hm4_28 hm4_29 hm4_real
        ((hm4_w6 (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide))).trans hB)
        ((hm4_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
        ((hm4_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let v5 := CellHeap64.assign (CellHeap64.assign v4 (CellReduction64.wide 0) βw.toInt) (CellReduction64.wide 2) (βw.toInt * v4 (CellStaging64.nu r2 k2))
    have hm5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm4_w6 off hoff)
    have hv5_1 : v5 (CellReduction64.wide 1) = αw.toInt * vals (CellStaging64.nu r1 k2) := by
      simp [v5, v4, v3, v2, v1, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
    have hm5_l1 : Digit32Cell.usedLength m5 ((CellReduction64.wide 1).pointer heap) ≤ 35139 := by
      have habs : |αw.toInt * vals (CellStaging64.nu r1 k2)| < (2 : Int) ^ (32 * 35139) := by
        rw [abs_mul, (congrArg ((2 : Int) ^ ·) (by decide : 32 * 35139 = 32 * 2 + 32 * 35137)).trans (pow_add (2 : Int) _ _)]
        exact mul_lt_mul'' (lt_trans hα (by decide)) (eu_abs_lt_of_realizes hreal hn1_pl) (abs_nonneg _) (abs_nonneg _)
      exact eu_usedLength_le_of_abs hm5_real (by change 1 < 4; decide) (by decide) (by change |v5 (CellReduction64.wide 1)| < _; rw [hv5_1]; exact habs)
    -- 6. wide 0 := wide 1 + wide 2 (`5346..5366`)
    obtain ⟨m6, sm6, cm6, cA6, hm6_pc, hm6_real, hm6_ctrl, hm6_28, hm6_29, hm6_30, hm6_fr, hsm6, hcm6⟩ :=
      w6_eu_lcp_add_w1w2 hs hkp hp 5346 true (BitVec.ofNat 21 2088188) m5 v5 35139 (by decide) (by decide)
        (euA_code_slice cfg 699 14 (by decide) _ eu_lcp_an0_eq)
        (euA_code_at cfg 5360 713 rfl (by decide) _ rfl) (by decide)
        (euA_code_at cfg 5361 714 rfl (by decide) _ rfl) (euA_code_at cfg 5362 715 rfl (by decide) _ rfl)
        (euA_code_at cfg 5363 716 rfl (by decide) _ rfl) (euA_code_at cfg 5364 717 rfl (by decide) _ rfl)
        (euA_code_at cfg 5365 718 rfl (by decide) _ rfl)
        hm5_pc hm5_29 hm5_real hm5_l1 hm5_l2
    let v6 := CellHeap64.assign v5 (CellReduction64.wide 0) (v5 (CellReduction64.wide 1) + v5 (CellReduction64.wide 2))
    have hm6_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m6.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm6_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (hm5_w6 off hoff)
    have hv6_w0 : v6 (CellReduction64.wide 0) = αw.toInt * vals (CellStaging64.nu r1 k2) + βw.toInt * vals (CellStaging64.nu r2 k2) := by
      simp [v6, v5, v4, v3, v2, v1, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
    have hv6_w3 : v6 (CellReduction64.wide 3) = cw.toInt * vals (CellStaging64.nu r1 k2) + dw.toInt * vals (CellStaging64.nu r2 k2) := by
      simp [v6, v5, v4, v3, v2, v1, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]
    -- 7a. nu[r1, k2] := wide 0 (`5366..5388`)
    have cK7a := w6_eu_ld_es hs hkp hp 5366 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5366 719 rfl (by decide) _ rfl) (euA_code_at cfg 5367 720 rfl (by decide) _ rfl)
      (euA_code_at cfg 5368 721 rfl (by decide) _ rfl) (euA_code_at cfg 5369 722 rfl (by decide) _ rfl)
      m6 hm6_pc hm6_28 (BitVec.ofNat 64 k2) ((hm6_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u7a := (m6.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5370)
    have cR7a := w6_eu_ld_es hs hkp hp 5370 ES_R1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5370 723 rfl (by decide) _ rfl) (euA_code_at cfg 5371 724 rfl (by decide) _ rfl)
      (euA_code_at cfg 5372 725 rfl (by decide) _ rfl) (euA_code_at cfg 5373 726 rfl (by decide) _ rfl)
      u7a rfl (by simp only [u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_28])
      (BitVec.ofNat 64 r1) (by simp only [u7a, getMem_setPC, getMem_setReg]; exact (hm6_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide))).trans hR1)
    let u7b := (u7a.setReg .x4 (BitVec.ofNat 64 r1)).setPC (pcAt 5374)
    have cCn1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5374)
      eu_lcp_cn1 (by decide) (euA_code_slice cfg 727 13 (by decide) _ eu_lcp_cn1_eq) (by decide) u7b rfl
    let u7 := (AluFast.execAluList u7b eu_lcp_cn1).setPC (pcAt 5387)
    have hu7_mem : u7.mem = m6.mem := by simp [u7, u7b, u7a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu7_real : Realizes u7 heap v6 := realizes_of_memory hm6_real hu7_mem
    have hu7_18 : u7.getReg .x18 = (CellReduction64.wide 0).pointer heap := by
      simp only [u7, eu_lcp_cn1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const]
      rw [show u7b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_29, heap]]
      exact eu_ptr_wide_bv heap 0
    have hu7_20 : u7.getReg .x20 = (CellStaging64.nu r1 k2).pointer heap := by
      simp only [u7, eu_lcp_cn1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      rw [show u7b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_29, heap],
        show u7b.getReg .x4 = BitVec.ofNat 64 r1 by simp only [u7b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u7b.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap r1 k2 hr1 (by omega)
    have hu7_l0 : Digit32Cell.usedLength u7 ((CellReduction64.wide 0).pointer heap) ≤ 35137 :=
      eu_usedLength_le_of_abs hu7_real hw0_pl (by decide) (by rw [hv6_w0]; exact hfit1 k2 le_rfl hk_lt)
    obtain ⟨m7, sm7, cm7, cCp7, hm7_pc, hm7_real, hm7_ctrl, hm7_reg, hm7_fr, hsm7, hcm7⟩ :=
      w6_eu_copy hs hkp hp 5387 (BitVec.ofNat 21 2087812) u7 v6 (CellReduction64.wide 0) (CellStaging64.nu r1 k2)
        (by decide) (euA_code_at cfg 5387 740 rfl (by decide) _ rfl) rfl (by decide)
        hu7_real hw0_pl hn1_pl hu7_18 hu7_20 hu7_l0
    let v7 := CellHeap64.assign v6 (CellStaging64.nu r1 k2) (v6 (CellReduction64.wide 0))
    have hm7_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m7.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm7_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by rw [getMem_of_mem_eq hu7_mem _]; exact hm6_w6 off hoff)
    have hm7_28 : m7.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hm7_reg .x28 (Or.inl rfl)).trans (by
        rw [show u7.getReg .x28 = u7b.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_28, heap])
    have hm7_29 : m7.getReg .x29 = BitVec.ofNat 64 heap :=
      (hm7_reg .x29 (Or.inr (Or.inl rfl))).trans (by
        rw [show u7.getReg .x29 = u7b.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
        simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm6_29, heap])
    have hm7_30 : m7.getReg .x30 = m6.getReg .x30 :=
      (hm7_reg .x30 (Or.inr (Or.inr rfl))).trans (by
        rw [show u7.getReg .x30 = u7b.getReg .x30 from (getReg_setPC _ _ .x30).trans (AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide))]
        simp only [u7b, u7a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    -- 7b. nu[r2, k2] := wide 3 (`5388..5411`)
    have cK8a := w6_eu_ld_es hs hkp hp 5388 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5388 741 rfl (by decide) _ rfl) (euA_code_at cfg 5389 742 rfl (by decide) _ rfl)
      (euA_code_at cfg 5390 743 rfl (by decide) _ rfl) (euA_code_at cfg 5391 744 rfl (by decide) _ rfl)
      m7 hm7_pc hm7_28 (BitVec.ofNat 64 k2) ((hm7_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let u8a := (m7.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5392)
    have cR8a := w6_eu_ld_es hs hkp hp 5392 ES_R2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5392 745 rfl (by decide) _ rfl) (euA_code_at cfg 5393 746 rfl (by decide) _ rfl)
      (euA_code_at cfg 5394 747 rfl (by decide) _ rfl) (euA_code_at cfg 5395 748 rfl (by decide) _ rfl)
      u8a rfl (by simp only [u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_28, heap])
      (BitVec.ofNat 64 r2) (by simp only [u8a, getMem_setPC, getMem_setReg]; exact (hm7_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide))).trans hR2)
    let u8b := (u8a.setReg .x4 (BitVec.ofNat 64 r2)).setPC (pcAt 5396)
    have cCn2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5396)
      eu_lcp_cn2 (by decide) (euA_code_slice cfg 749 14 (by decide) _ eu_lcp_cn2_eq) (by decide) u8b rfl
    let u8 := (AluFast.execAluList u8b eu_lcp_cn2).setPC (pcAt 5410)
    have hu8_mem : u8.mem = m7.mem := by simp [u8, u8b, u8a, mem_setPC, mem_setReg_eq, AluFast.mem_execAluList]
    have hu8_real : Realizes u8 heap v7 := realizes_of_memory hm7_real hu8_mem
    have hu8_18 : u8.getReg .x18 = (CellReduction64.wide 3).pointer heap := by
      simp only [u8, eu_lcp_cn2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide3_const]
      rw [show u8b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_29]]
      exact eu_ptr_wide_bv heap 3
    have hu8_20 : u8.getReg .x20 = (CellStaging64.nu r2 k2).pointer heap := by
      simp only [u8, eu_lcp_cn2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite,
        AluFast.aluDestReg, AluFast.aluVal, reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const]
      rw [show u8b.getReg .x29 = BitVec.ofNat 64 heap by simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_29],
        show u8b.getReg .x4 = BitVec.ofNat 64 r2 by simp only [u8b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show u8b.getReg .x2 = BitVec.ofNat 64 k2 by simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        show (BitVec.ofNat 6 10).toNat = 10 from rfl]
      exact eu_ptr_nu_bv heap r2 k2 hr2 (by omega)
    have hv7_w3 : v7 (CellReduction64.wide 3) = cw.toInt * vals (CellStaging64.nu r1 k2) + dw.toInt * vals (CellStaging64.nu r2 k2) := by
      rw [show v7 (CellReduction64.wide 3) = v6 (CellReduction64.wide 3) by simp [v7, CellHeap64.assign, CellStaging64.nu, CellReduction64.wide]]
      exact hv6_w3
    have hu8_l3 : Digit32Cell.usedLength u8 ((CellReduction64.wide 3).pointer heap) ≤ 35137 :=
      eu_usedLength_le_of_abs hu8_real hw3_pl (by decide) (by rw [hv7_w3]; exact hfit2 k2 le_rfl hk_lt)
    obtain ⟨m8, sm8, cm8, cCp8, hm8_pc, hm8_real, hm8_ctrl, hm8_reg, hm8_fr, hsm8, hcm8⟩ :=
      w6_eu_copy hs hkp hp 5410 (BitVec.ofNat 21 2087720) u8 v7 (CellReduction64.wide 3) (CellStaging64.nu r2 k2)
        (by decide) (euA_code_at cfg 5410 763 rfl (by decide) _ rfl) rfl (by decide)
        hu8_real hw3_pl hn2_pl hu8_18 hu8_20 hu8_l3
    let v8 := CellHeap64.assign v7 (CellStaging64.nu r2 k2) (v7 (CellReduction64.wide 3))
    have hm8_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → m8.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) :=
      fun off hoff => (hm8_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (by rw [getMem_of_mem_eq hu8_mem _]; exact hm7_w6 off hoff)
    have hm8_28 : m8.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
      (hm8_reg .x28 (Or.inl rfl)).trans (by
        rw [show u8.getReg .x28 = u8b.getReg .x28 from (getReg_setPC _ _ .x28).trans (AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide))]
        simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_28])
    have hm8_29 : m8.getReg .x29 = BitVec.ofNat 64 heap :=
      (hm8_reg .x29 (Or.inr (Or.inl rfl))).trans (by
        rw [show u8.getReg .x29 = u8b.getReg .x29 from (getReg_setPC _ _ .x29).trans (AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide))]
        simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm7_29])
    have hm8_30 : m8.getReg .x30 = s.getReg .x30 :=
      (hm8_reg .x30 (Or.inr (Or.inr rfl))).trans (by
        rw [show u8.getReg .x30 = u8b.getReg .x30 from (getReg_setPC _ _ .x30).trans (AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide))]
        simp only [u8b, u8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        exact hm7_30.trans (hm6_30.trans (hm5_30.trans (hm4_30.trans (hm3_30.trans (hm2_30.trans (hm1_30.trans (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]))))))))
    -- Increment k2 (`5411..5420`)
    have cK2_i := w6_eu_ld_es hs hkp hp 5411 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5411 764 rfl (by decide) _ rfl) (euA_code_at cfg 5412 765 rfl (by decide) _ rfl)
      (euA_code_at cfg 5413 766 rfl (by decide) _ rfl) (euA_code_at cfg 5414 767 rfl (by decide) _ rfl)
      m8 hm8_pc hm8_28 (BitVec.ofNat 64 k2) ((hm8_w6 (W6_EU_SCR + ES_K2) (w6_eu_scr_ok (by decide))).trans hK2)
    let m8a := (m8.setReg .x2 (BitVec.ofNat 64 k2)).setPC (pcAt 5415)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (euA_code_at cfg 5415 768 rfl (by decide) _ rfl) m8a rfl
      (val := BitVec.ofNat 64 (k2 + 1)) (by simp only [m8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (v := 1) (by decide), ← BitVec.ofNat_add])
    let m8b := (m8a.setReg .x2 (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 5416)
    have cSd := w6_eu_sd_es hs hkp hp 5416 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (euA_code_at cfg 5416 769 rfl (by decide) _ rfl) (euA_code_at cfg 5417 770 rfl (by decide) _ rfl)
      (euA_code_at cfg 5418 771 rfl (by decide) _ rfl) (euA_code_at cfg 5419 772 rfl (by decide) _ rfl)
      m8b rfl (by simp only [m8b, m8a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hm8_28, heap])
      (BitVec.ofNat 64 (k2 + 1)) (by simp only [m8b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let m8c := ((m8b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)).setMem
      (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (k2 + 1))).setPC (pcAt 5420)
    have cJ := w6_step_jal_x0 (regions := regs) (by decide) _
      (euA_code_at cfg 5420 773 rfl (by decide) _ rfl) m8c rfl
      (by decide : pcAt 5420 + signExtend21 (BitVec.ofNat 21 2096144) = pcAt 5168)
    let mNext := m8c.setPC (pcAt 5168)
    have hmNext_real : Realizes mNext heap v8 := by
      have hm8b_real : Realizes (m8b.setReg .x31 (BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR)) heap v8 :=
        realizes_of_memory hm8_real (by simp [m8b, m8a, mem_setPC, mem_setReg_eq])
      exact realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide) hm8b_real) (by simp [mNext, m8c, mem_setPC, heap]; rfl)
    have hmNext_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
        mNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne_k => by
      simp only [mNext, m8c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) hne_k)]
      simp only [m8b, m8a, getMem_setPC, getMem_setReg]; exact hm8_w6 off hoff
    have hmNext_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → mNext.getReg r = s.getReg r := fun r hr => by
      rw [show mNext.getReg r = m8.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mNext, m8c, m8b, m8a, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
      rcases hr with rfl | rfl | rfl
      · exact hm8_28.trans hx28.symm
      · exact hm8_29.trans hx29.symm
      · exact hm8_30
    have hv8_oth : ∀ cell, cell.kind ≠ .wide → cell ≠ CellStaging64.nu r1 k2 → cell ≠ CellStaging64.nu r2 k2 → v8 cell = vals cell := by
      intro cell hnw hne1 hne2
      simp only [v8, v7, v6, v5, v4, v3, v2, v1, CellHeap64.assign]
      have hw : ∀ j, cell ≠ CellReduction64.wide j := fun j h => hnw (by rw [h]; rfl)
      simp [hne1, hne2, hw 0, hw 1, hw 2, hw 3]
    have hv8_r1 : v8 (CellStaging64.nu r1 k2) = αw.toInt * vals (CellStaging64.nu r1 k2) + βw.toInt * vals (CellStaging64.nu r2 k2) := by
      have hne12 : CellStaging64.nu r1 k2 ≠ CellStaging64.nu r2 k2 := by simp [CellStaging64.nu]; omega
      simp only [v8, v7, CellHeap64.assign, hne12, ↓reduceIte]; exact hv6_w0
    have hv8_r2 : v8 (CellStaging64.nu r2 k2) = cw.toInt * vals (CellStaging64.nu r1 k2) + dw.toInt * vals (CellStaging64.nu r2 k2) := by
      simp only [v8, CellHeap64.assign, ↓reduceIte]; exact hv7_w3
    obtain ⟨t, st', cy', vals', cRest, ht_pc, ht_real, ht_vals, ht_ctrl, ht_reg, ht_w6, hst', hcy'⟩ :=
      ih (k2 + 1) (by omega) mNext v8
        (fun j hj1 hj2 => by
          rw [hv8_oth _ (by show Kind.nu ≠ Kind.wide; decide) (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega),
            hv8_oth _ (by show Kind.nu ≠ Kind.wide; decide) (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega)]
          exact hfit1 j (by omega) hj2)
        (fun j hj1 hj2 => by
          rw [hv8_oth _ (by show Kind.nu ≠ Kind.wide; decide) (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega),
            hv8_oth _ (by show Kind.nu ≠ Kind.wide; decide) (by simp [CellStaging64.nu]; omega) (by simp [CellStaging64.nu]; omega)]
          exact hfit2 j (by omega) hj2)
        rfl ((hmNext_keep .x28 (Or.inl rfl)).trans hx28) ((hmNext_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)
        hmNext_real
        ((hmNext_w6 (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_K2; omega)).trans hA)
        ((hmNext_w6 (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide)) (by unfold ES_BETA ES_K2; omega)).trans hB)
        ((hmNext_w6 (W6_EU_SCR + ES_C) (w6_eu_scr_ok (by decide)) (by unfold ES_C ES_K2; omega)).trans hC)
        ((hmNext_w6 (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide)) (by unfold ES_D ES_K2; omega)).trans hD)
        ((hmNext_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_K2; omega)).trans hR1)
        ((hmNext_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_K2; omega)).trans hR2)
        ((hmNext_w6 (W6_EU_SCR + ES_NULEN) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_K2; omega)).trans hNL)
        (by simp only [mNext, m8c, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq) (by omega)
    have cIter := (((((((((((((((((((cLd.trans cM).trans cBr).trans cM1).trans cM2).trans cA3).trans cM4).trans cM5).trans cA6).trans cK7a).trans cR7a).trans cCn1).trans cCp7).trans cK8a).trans cR8a).trans cCn2).trans cCp8).trans cK2_i).trans cInc).trans (cSd.trans cJ))
    have hctrl_iter : ControlFrame s mNext heap := fun slot hsl => by
      simp only [mNext, m8c, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl))]
      simp only [m8b, m8a, getMem_setPC, getMem_setReg]
      exact (hm8_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu8_mem _]; exact (hm7_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hu7_mem _]; exact (hm6_ctrl slot hsl).trans ((hm5_ctrl slot hsl).trans ((hm4_ctrl slot hsl).trans ((hm3_ctrl slot hsl).trans ((hm2_ctrl slot hsl).trans ((hm1_ctrl slot hsl).trans (by rw [getMem_of_mem_eq hs3_mem _]))))))))
    refine ⟨t, _, _, vals', cIter.trans cRest, ht_pc, ht_real,
      fun cell hnw => (ht_vals cell hnw).trans (lincomb_nu_step_eq hr1 hr2 hne hk_lt hm hv8_r1 hv8_r2 hv8_oth cell hnw),
      fun slot hsl => (ht_ctrl slot hsl).trans (hctrl_iter slot hsl),
      fun r hr => (ht_reg r hr).trans (hmNext_keep r hr),
      fun off hoff hne_k => (ht_w6 off hoff hne_k).trans (hmNext_w6 off hoff hne_k),
      ?_, ?_⟩
    · have h1 : eu_lcp_cn1.length = 13 := rfl; have h2 : eu_lcp_cn2.length = 14 := rfl
      dsimp only [heap] at hu7_l0 hu8_l3; rw [h1, h2]; omega
    · have h1 : AluFast.aluCycles eu_lcp_cn1 = 14 := rfl; have h2 : AluFast.aluCycles eu_lcp_cn2 = 15 := rfl
      dsimp only [heap] at hu7_l0 hu8_l3; rw [h1, h2]; omega

/-- Applies `(r1, r2) ← (α·r1 + β·r2, c·r1 + d·r2)` on `basis[*, 0..n-1]` and `nu[*, 0..nuLen-1]` (`4900..5425`). -/
theorem w6_lincomb_pair_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (s : State) (vals : Heap) (r1 r2 n nuLen : Nat) (αw βw cw dw retPC : Word)
    (hpc : s.pc = pcAt LBL_fn_lincomb_pair)
    (hx1 : s.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 r1) (hx11 : s.getReg .x11 = BitVec.ofNat 64 r2)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 nuLen)
    (hr1 : r1 < 1024) (hr2 : r2 < 1024) (hne : r1 ≠ r2) (hn : n ≤ 1024) (hnl : nuLen ≤ 1024)
    (hα : |αw.toInt| < 2 ^ 63) (hβ : |βw.toInt| < 2 ^ 63) (hc : |cw.toInt| < 2 ^ 63) (hd : |dw.toInt| < 2 ^ 63)
    (hfitB1 : ∀ col < n, |αw.toInt * vals (CellStaging64.basis r1 col) + βw.toInt * vals (CellStaging64.basis r2 col)| < (2 : Int) ^ (32 * 19))
    (hfitB2 : ∀ col < n, |cw.toInt * vals (CellStaging64.basis r1 col) + dw.toInt * vals (CellStaging64.basis r2 col)| < (2 : Int) ^ (32 * 19))
    (hfitN1 : ∀ j < nuLen, |αw.toInt * vals (CellStaging64.nu r1 j) + βw.toInt * vals (CellStaging64.nu r2 j)| < (2 : Int) ^ (32 * 35137))
    (hfitN2 : ∀ j < nuLen, |cw.toInt * vals (CellStaging64.nu r1 j) + dw.toInt * vals (CellStaging64.nu r2 j)| < (2 : Int) ^ (32 * 35137))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hA : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_ALPHA) = αw)
    (hB : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_BETA) = βw)
    (hC : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_C) = cw)
    (hD : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_D) = dw) :
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = retPC ∧
      Realizes t (w6Heap cfg p k a b) vals' ∧
      (∀ cell, cell.kind ≠ .wide →
        vals' cell = lincombNuFrom (lincombBasisFrom vals r1 r2 0 n αw.toInt βw.toInt cw.toInt dw.toInt) r1 r2 0 nuLen αw.toInt βw.toInt cw.toInt dw.toInt cell) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → (off < W6_EU_SCR + 48 ∨ W6_EU_SCR + 128 ≤ off) →
        t.getMem (w6Addr (w6Heap cfg p k a b) off) = s.getMem (w6Addr (w6Heap cfg p k a b) off)) ∧
      st ≤ 8000 * n + 12000000 * nuLen + 60 ∧ cy ≤ 8000 * n + 12000000 * nuLen + 60 := by
  let heap := w6Heap cfg p k a b
  let regs := some (w6ExtRegs cfg p k S a b)
  let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
  have hf := hs.layout_facts hkp hp
  have hscr : W6_EU_SCR + 128 ≤ W6_EXTRA_BYTES := by have := w6_eu_scr_val; have := w6_extra_bytes_val; omega
  -- 5 prologue sd_es (`4900..4919`)
  have cS0 := w6_eu_sd_es hs hkp hp 4900 ES_RA1 .x1 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4900 253 rfl (by decide) _ rfl) (euA_code_at cfg 4901 254 rfl (by decide) _ rfl)
    (euA_code_at cfg 4902 255 rfl (by decide) _ rfl) (euA_code_at cfg 4903 256 rfl (by decide) _ rfl)
    s hpc hx28 retPC hx1
  let p1 := ((s.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_RA1) retPC).setPC (pcAt 4904)
  have cS1 := w6_eu_sd_es hs hkp hp 4904 ES_R1 .x10 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4904 257 rfl (by decide) _ rfl) (euA_code_at cfg 4905 258 rfl (by decide) _ rfl)
    (euA_code_at cfg 4906 259 rfl (by decide) _ rfl) (euA_code_at cfg 4907 260 rfl (by decide) _ rfl)
    p1 rfl (by simp only [p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 r1) (by simp only [p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx10])
  let p2 := ((p1.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_R1) (BitVec.ofNat 64 r1)).setPC (pcAt 4908)
  have cS2 := w6_eu_sd_es hs hkp hp 4908 ES_R2 .x11 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4908 261 rfl (by decide) _ rfl) (euA_code_at cfg 4909 262 rfl (by decide) _ rfl)
    (euA_code_at cfg 4910 263 rfl (by decide) _ rfl) (euA_code_at cfg 4911 264 rfl (by decide) _ rfl)
    p2 rfl (by simp only [p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 r2) (by simp only [p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx11])
  let p3 := ((p2.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_R2) (BitVec.ofNat 64 r2)).setPC (pcAt 4912)
  have cS3 := w6_eu_sd_es hs hkp hp 4912 ES_NULEN .x12 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4912 265 rfl (by decide) _ rfl) (euA_code_at cfg 4913 266 rfl (by decide) _ rfl)
    (euA_code_at cfg 4914 267 rfl (by decide) _ rfl) (euA_code_at cfg 4915 268 rfl (by decide) _ rfl)
    p3 rfl (by simp only [p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 nuLen) (by simp only [p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx12])
  let p4 := ((p3.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_NULEN) (BitVec.ofNat 64 nuLen)).setPC (pcAt 4916)
  have cS4 := w6_eu_sd_es hs hkp hp 4916 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 4916 269 rfl (by decide) _ rfl) (euA_code_at cfg 4917 270 rfl (by decide) _ rfl)
    (euA_code_at cfg 4918 271 rfl (by decide) _ rfl) (euA_code_at cfg 4919 272 rfl (by decide) _ rfl)
    p4 rfl (by simp only [p4, p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28])
    (BitVec.ofNat 64 0) (by rw [getReg_x0])
  let p5 := ((p4.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 0)).setPC (pcAt 4920)
  have hp5_real : Realizes p5 heap vals := by
    have hr1' : Realizes p1 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_RA1 hf.2.2.2.1 (by decide)
      (realizes_of_memory hreal (mem_setReg_eq s .x31 baseAddr))) (by simp [p1, mem_setPC, heap]; rfl)
    have hr2' : Realizes p2 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_R1 hf.2.2.2.1 (by decide)
      (realizes_of_memory hr1' (mem_setReg_eq p1 .x31 baseAddr))) (by simp [p2, mem_setPC, heap]; rfl)
    have hr3' : Realizes p3 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_R2 hf.2.2.2.1 (by decide)
      (realizes_of_memory hr2' (mem_setReg_eq p2 .x31 baseAddr))) (by simp [p3, mem_setPC, heap]; rfl)
    have hr4' : Realizes p4 heap vals := realizes_of_memory (realizes_of_setMem_euScr ES_NULEN hf.2.2.2.1 (by decide)
      (realizes_of_memory hr3' (mem_setReg_eq p3 .x31 baseAddr))) (by simp [p4, mem_setPC, heap]; rfl)
    exact realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide)
      (realizes_of_memory hr4' (mem_setReg_eq p4 .x31 baseAddr))) (by simp [p5, mem_setPC, heap]; rfl)
  have hp5_out : ∀ off, off + 8 ≤ W6_EXTRA_BYTES →
      off ≠ W6_EU_SCR + ES_RA1 → off ≠ W6_EU_SCR + ES_R1 → off ≠ W6_EU_SCR + ES_R2 →
      off ≠ W6_EU_SCR + ES_NULEN → off ≠ W6_EU_SCR + ES_K2 →
      p5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff h0 h1 h2 h3 h4 => by
    simp only [p5, p4, p3, p2, p1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h4), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h3), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h2), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h1), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) h0), getMem_setReg]
  have hp5_ctrl : ControlFrame s p5 heap := fun slot hsl => by
    simp only [p5, p4, p3, p2, p1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg]
  have hp5_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → p5.getReg r = s.getReg r := fun r hr => by
    rcases hr with rfl | rfl | rfl <;> simp only [p5, p4, p3, p2, p1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hp5_r1 : p5.getMem (w6EuScrAddr heap ES_R1) = BitVec.ofNat 64 r1 := by
    simp only [p5, p4, p3, p2, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_R1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_R1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_R1; omega)), getMem_setReg, getMem_setPC,
      MachineState.getMem_setMem_eq]
  have hp5_r2 : p5.getMem (w6EuScrAddr heap ES_R2) = BitVec.ofNat 64 r2 := by
    simp only [p5, p4, p3, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_R2; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_R2; omega)), getMem_setReg, getMem_setPC,
      MachineState.getMem_setMem_eq]
  have hp5_nl : p5.getMem (w6EuScrAddr heap ES_NULEN) = BitVec.ofNat 64 nuLen := by
    simp only [p5, p4, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_NULEN; omega)), getMem_setReg, getMem_setPC,
      MachineState.getMem_setMem_eq]
  have hp5_ra : p5.getMem (w6EuScrAddr heap ES_RA1) = retPC := by
    simp only [p5, p4, p3, p2, p1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_K2 ES_RA1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_RA1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_RA1; omega)), getMem_setReg, getMem_setPC,
      getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 (w6_eu_scr_ok (by decide)) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_RA1; omega)), getMem_setReg, getMem_setPC,
      MachineState.getMem_setMem_eq]
  -- Loop 1 (`4920..5164`): basis lincomb
  obtain ⟨mB, stB, cyB, valsB, cB, hmB_pc, hmB_real, hmB_vals, hmB_ctrl, hmB_reg, hmB_w6, hstB, hcyB⟩ :=
    lcp_b_loop_at hs hkp hp r1 r2 n 0 αw βw cw dw hr1 hr2 hne hn (Nat.zero_le n) hα hβ hc hd p5 vals
      (fun col _ hlt => hfitB1 col hlt) (fun col _ hlt => hfitB2 col hlt) rfl
      ((hp5_keep .x28 (Or.inl rfl)).trans hx28) ((hp5_keep .x29 (Or.inr (Or.inl rfl))).trans hx29) hp5_real
      ((hp5_out (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_RA1; omega) (by have := w6_eu_scr_val; unfold CTRL_N ES_R1; omega)
        (by have := w6_eu_scr_val; unfold CTRL_N ES_R2; omega) (by have := w6_eu_scr_val; unfold CTRL_N ES_NULEN; omega)
        (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
      ((hp5_out (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_RA1; omega) (by unfold ES_ALPHA ES_R1; omega)
        (by unfold ES_ALPHA ES_R2; omega) (by unfold ES_ALPHA ES_NULEN; omega) (by unfold ES_ALPHA ES_K2; omega)).trans hA)
      ((hp5_out (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide)) (by unfold ES_BETA ES_RA1; omega) (by unfold ES_BETA ES_R1; omega)
        (by unfold ES_BETA ES_R2; omega) (by unfold ES_BETA ES_NULEN; omega) (by unfold ES_BETA ES_K2; omega)).trans hB)
      ((hp5_out (W6_EU_SCR + ES_C) (w6_eu_scr_ok (by decide)) (by unfold ES_C ES_RA1; omega) (by unfold ES_C ES_R1; omega)
        (by unfold ES_C ES_R2; omega) (by unfold ES_C ES_NULEN; omega) (by unfold ES_C ES_K2; omega)).trans hC)
      ((hp5_out (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide)) (by unfold ES_D ES_RA1; omega) (by unfold ES_D ES_R1; omega)
        (by unfold ES_D ES_R2; omega) (by unfold ES_D ES_NULEN; omega) (by unfold ES_D ES_K2; omega)).trans hD)
      hp5_r1 hp5_r2 (by simp only [p5, getMem_setPC]; exact MachineState.getMem_setMem_eq)
  -- Reset ES_K2 := 0 (`5164..5167`)
  have cRst := w6_eu_sd_es hs hkp hp 5164 ES_K2 .x0 (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 5164 517 rfl (by decide) _ rfl) (euA_code_at cfg 5165 518 rfl (by decide) _ rfl)
    (euA_code_at cfg 5166 519 rfl (by decide) _ rfl) (euA_code_at cfg 5167 520 rfl (by decide) _ rfl)
    mB hmB_pc ((hmB_reg .x28 (Or.inl rfl)).trans ((hp5_keep .x28 (Or.inl rfl)).trans hx28))
    (BitVec.ofNat 64 0) (by rw [getReg_x0])
  let mB1 := ((mB.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 0)).setPC (pcAt 5168)
  have hmB1_real : Realizes mB1 heap valsB :=
    realizes_of_memory (realizes_of_setMem_euScr ES_K2 hf.2.2.2.1 (by decide)
      (realizes_of_memory hmB_real (mem_setReg_eq mB .x31 baseAddr))) (by simp [mB1, mem_setPC, heap]; rfl)
  have hmB1_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 →
      mB1.getMem (w6Addr heap off) = p5.getMem (w6Addr heap off) := fun off hoff hne_k => by
    simp only [mB1, getMem_setPC, w6EuScrAddr]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hf.2.2.2.1 hoff (w6_eu_scr_ok (by decide)) hne_k), getMem_setReg]
    exact hmB_w6 off hoff hne_k
  -- Loop 2 (`5168..5421`): nu lincomb
  obtain ⟨mN, stN, cyN, valsN, cN, hmN_pc, hmN_real, hmN_vals, hmN_ctrl, hmN_reg, hmN_w6, hstN, hcyN⟩ :=
    lcp_n_loop_at hs hkp hp r1 r2 nuLen 0 αw βw cw dw hr1 hr2 hne hnl (Nat.zero_le nuLen) hα hβ hc hd mB1 valsB
      (fun j _ hlt => by
        rw [hmB_vals (CellStaging64.nu r1 j) (by show Kind.nu ≠ Kind.wide; decide), hmB_vals (CellStaging64.nu r2 j) (by show Kind.nu ≠ Kind.wide; decide)]
        exact hfitN1 j hlt)
      (fun j _ hlt => by
        rw [hmB_vals (CellStaging64.nu r1 j) (by show Kind.nu ≠ Kind.wide; decide), hmB_vals (CellStaging64.nu r2 j) (by show Kind.nu ≠ Kind.wide; decide)]
        exact hfitN2 j hlt)
      rfl
      (by simp only [mB1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hmB_reg .x28 (Or.inl rfl)).trans ((hp5_keep .x28 (Or.inl rfl)).trans hx28)])
      (by simp only [mB1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hmB_reg .x29 (Or.inr (Or.inl rfl))).trans ((hp5_keep .x29 (Or.inr (Or.inl rfl))).trans hx29)])
      hmB1_real
      ((hmB1_w6 (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_K2; omega)).trans
        ((hp5_out (W6_EU_SCR + ES_ALPHA) (w6_eu_scr_ok (by decide)) (by unfold ES_ALPHA ES_RA1; omega) (by unfold ES_ALPHA ES_R1; omega)
          (by unfold ES_ALPHA ES_R2; omega) (by unfold ES_ALPHA ES_NULEN; omega) (by unfold ES_ALPHA ES_K2; omega)).trans hA))
      ((hmB1_w6 (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide)) (by unfold ES_BETA ES_K2; omega)).trans
        ((hp5_out (W6_EU_SCR + ES_BETA) (w6_eu_scr_ok (by decide)) (by unfold ES_BETA ES_RA1; omega) (by unfold ES_BETA ES_R1; omega)
          (by unfold ES_BETA ES_R2; omega) (by unfold ES_BETA ES_NULEN; omega) (by unfold ES_BETA ES_K2; omega)).trans hB))
      ((hmB1_w6 (W6_EU_SCR + ES_C) (w6_eu_scr_ok (by decide)) (by unfold ES_C ES_K2; omega)).trans
        ((hp5_out (W6_EU_SCR + ES_C) (w6_eu_scr_ok (by decide)) (by unfold ES_C ES_RA1; omega) (by unfold ES_C ES_R1; omega)
          (by unfold ES_C ES_R2; omega) (by unfold ES_C ES_NULEN; omega) (by unfold ES_C ES_K2; omega)).trans hC))
      ((hmB1_w6 (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide)) (by unfold ES_D ES_K2; omega)).trans
        ((hp5_out (W6_EU_SCR + ES_D) (w6_eu_scr_ok (by decide)) (by unfold ES_D ES_RA1; omega) (by unfold ES_D ES_R1; omega)
          (by unfold ES_D ES_R2; omega) (by unfold ES_D ES_NULEN; omega) (by unfold ES_D ES_K2; omega)).trans hD))
      ((hmB1_w6 (W6_EU_SCR + ES_R1) (w6_eu_scr_ok (by decide)) (by unfold ES_R1 ES_K2; omega)).trans hp5_r1)
      ((hmB1_w6 (W6_EU_SCR + ES_R2) (w6_eu_scr_ok (by decide)) (by unfold ES_R2 ES_K2; omega)).trans hp5_r2)
      ((hmB1_w6 (W6_EU_SCR + ES_NULEN) (w6_eu_scr_ok (by decide)) (by unfold ES_NULEN ES_K2; omega)).trans hp5_nl)
      (by simp only [mB1, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq)
  -- Epilogue (`5421..5425`)
  have hmN_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → mN.getReg r = s.getReg r := fun r hr => by
    rw [hmN_reg r hr]
    rw [show mB1.getReg r = mB.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mB1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
    exact (hmB_reg r hr).trans (hp5_keep r hr)
  have cRa := w6_eu_ld_es hs hkp hp 5421 ES_RA1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
    (euA_code_at cfg 5421 774 rfl (by decide) _ rfl) (euA_code_at cfg 5422 775 rfl (by decide) _ rfl)
    (euA_code_at cfg 5423 776 rfl (by decide) _ rfl) (euA_code_at cfg 5424 777 rfl (by decide) _ rfl)
    mN hmN_pc ((hmN_keep .x28 (Or.inl rfl)).trans hx28) retPC
    ((hmN_w6 (W6_EU_SCR + ES_RA1) (w6_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_K2; omega)).trans
      ((hmB1_w6 (W6_EU_SCR + ES_RA1) (w6_eu_scr_ok (by decide)) (by unfold ES_RA1 ES_K2; omega)).trans hp5_ra))
  let mFin := (mN.setReg .x1 retPC).setPC (pcAt 5425)
  have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x1
    (euA_code_at cfg 5425 778 rfl (by decide) _ rfl) mFin rfl
    (by simp only [mFin, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
  have cTot := (((((((cS0.trans cS1).trans cS2).trans cS3).trans cS4).trans cB).trans cRst).trans cN).trans (cRa.trans cRet)
  refine ⟨mFin.setPC retPC, _, _, valsN, cTot, rfl,
    realizes_of_memory hmN_real (by simp [mFin, mem_setPC, mem_setReg_eq]),
    fun cell hnw => (hmN_vals cell hnw).trans (by
      cases cell with
      | mk k i =>
        cases k <;> simp only [lincombNuFrom]
        · exact hmB_vals ⟨.basis, i⟩ hnw
        · split_ifs
          · rw [hmB_vals (CellStaging64.nu r1 (i % 1024)) (by show Kind.nu ≠ Kind.wide; decide), hmB_vals (CellStaging64.nu r2 (i % 1024)) (by show Kind.nu ≠ Kind.wide; decide)]
          · rw [hmB_vals (CellStaging64.nu r1 (i % 1024)) (by show Kind.nu ≠ Kind.wide; decide), hmB_vals (CellStaging64.nu r2 (i % 1024)) (by show Kind.nu ≠ Kind.wide; decide)]
          · exact hmB_vals ⟨.nu, i⟩ hnw
        all_goals exact hmB_vals _ hnw),
    fun slot hsl => by
      simp only [mFin, getMem_setPC, getMem_setReg]
      rw [hmN_ctrl slot hsl]
      simp only [mB1, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ ((w6Addr_ne_slot hf.2.2.2.1 (w6_eu_scr_ok (by decide)) hsl)), getMem_setReg,
        hmB_ctrl slot hsl, hp5_ctrl slot hsl],
    fun r hr => by
      rw [getReg_setPC, show mFin.getReg r = mN.getReg r by rcases hr with rfl | rfl | rfl <;> simp only [mFin, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]]
      exact hmN_keep r hr,
    fun off hoff hband => by
      simp only [mFin, getMem_setPC, getMem_setReg]
      rw [hmN_w6 off hoff (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_K2; omega), hmB1_w6 off hoff (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_K2; omega)]
      exact hp5_out off hoff (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_RA1; omega) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_R1; omega) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_R2; omega)
        (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_NULEN; omega) (by have := w6_eu_scr_val; have := w6_extra_bytes_val; unfold ES_K2; omega),
    by omega, by omega⟩

end HermiteSVP.W6.ExecEuclid
