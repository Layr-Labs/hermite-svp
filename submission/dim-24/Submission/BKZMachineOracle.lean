import Submission.BKZFetch
import Submission.BKZOracleHermite
import Submission.BKZInsertMath

/-! The projected enumeration call in the actual 2530-instruction BKZ image.
The result includes the memory-resident squared length used by the acceptance
test. It is not a theorem about an abstract oracle substituted for the code. -/
namespace HermiteSVP.Gen
open scoped BigOperators Classical
open HermiteSVP.FP
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
set_option maxHeartbeats 0
set_option maxRecDepth 10000

theorem run_bkz_block_oracle {regions : MemoryRegions} {k inL outL l a b : Nat}
    (elay : EnumLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s : State}
    (hk : k ≤ 24) (hab : a+2 ≤ b) (hbl : b ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2400))
    (hregs : FPRegs elay.toFPLayout s)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hD : ∀ j < b-a, getS s (elay.dAddr (a+j)) FP_L_W = D (a+j))
    (hMU : ∀ i j, i < b-a → j < i →
       getS s (elay.muAddr (a+i) (a+j)) FP_L_MU = MU (a+i) (a+j)) :
    ∃ sf : State, ∃ x : Nat → Int,
      GuardedRunsLe regions s sf (1 + cyEnBlock aBound32 (b-a)) (1 + cyEnBlock aBound32 (b-a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2401) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      (∀ j < b-a, rdW sf (elay.bestXAddr j) = BitVec.ofInt 64 (x j)) ∧
      (∃ j < b-a, x j ≠ 0) ∧
      getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b-a) x ∧
      getS sf elay.bestRemAddr FP_L_W ≤ D a ∧
      (∀ y : Nat → Int, (∃ j < b-a, y j ≠ 0) →
          fpRho FP_P MU D a (b-a) x ≤ fpRho FP_P MU D a (b-a) y) := by
  have hlk := inv.hi
  have hbk : b ≤ k := by omega
  obtain ⟨s1, r1, hp1, hm1, hx1, hr1⟩ :=
    step_jal_ex (regions := regions) (s := s) (idx := 2400) (target := 1321) (rd := .x1)
      (by decide) hpc dec_2400 (pc_jal_bwd (idx := 2400) (target := 1321) (off := 2092836) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hreg1 : FPRegs elay.toFPLayout s1 :=
    FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  have harith := mkArithOk32_projected hab hbl (by omega : k ≤ 32) inv hgs
  obtain ⟨sf, x, r2, hpf, hregf, hmemf, hptrf, hxf, hnz, hbr, hbrle, hmin⟩ :=
    run_fp_enum_block elay MU D (a := a) (b := b) (ret := 2401) hbk (by decide) harith
      hp1 hreg1 hx1 ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
      (by rw [getS_of_mem_eq hm1, htone])
      (fun j hj => by rw [getS_of_mem_eq hm1, hD j hj])
      (fun i j hi hj => by rw [getS_of_mem_eq hm1, hMU i j hi hj])
  exact ⟨sf, x, (GuardedRunsLe.of_exact r1).thenDo r2, hpf, hregf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hptrf, hxf, hnz, hbr, hbrle, hmin⟩

theorem run_bkz_block_oracle_with_axes {regions : MemoryRegions} {k inL outL l a b : Nat}
    (elay : EnumLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s : State} {A : Nat → Nat}
    (hk : k ≤ 24) (hab : a+2 ≤ b) (hbl : b ≤ l)
    (inv : FPCholeskyInv B MU D l FP_P fpParams32.alpha)
    (hgs : ∀ r (hr : r < k), gsSqQ B r hr ≤ fpParams32.M_sq_0)
    (hA : ∀ r < b-a, Real.sqrt (fpRTop FP_P D a (b-a) / (D (a+r) : ℝ)) ≤ (A r : ℝ)/1000)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2400))
    (hregs : FPRegs elay.toFPLayout s)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hD : ∀ j < b-a, getS s (elay.dAddr (a+j)) FP_L_W = D (a+j))
    (hMU : ∀ i j, i < b-a → j < i →
       getS s (elay.muAddr (a+i) (a+j)) FP_L_MU = MU (a+i) (a+j)) :
    ∃ sf : State, ∃ x : Nat → Int,
      GuardedRunsLe regions s sf (1 + cyEnBlock A (b-a)) (1 + cyEnBlock A (b-a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2401) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      (∀ j < b-a, rdW sf (elay.bestXAddr j) = BitVec.ofInt 64 (x j)) ∧
      (∃ j < b-a, x j ≠ 0) ∧
      getS sf elay.bestRemAddr FP_L_W = fpRho FP_P MU D a (b-a) x ∧
      getS sf elay.bestRemAddr FP_L_W ≤ D a ∧
      (∀ y : Nat → Int, (∃ j < b-a, y j ≠ 0) →
          fpRho FP_P MU D a (b-a) x ≤ fpRho FP_P MU D a (b-a) y) := by
  have hlk := inv.hi
  have hbk : b ≤ k := by omega
  obtain ⟨s1, r1, hp1, hm1, hx1, hr1⟩ :=
    step_jal_ex (regions := regions) (s := s) (idx := 2400) (target := 1321) (rd := .x1)
      (by decide) hpc dec_2400 (pc_jal_bwd (idx := 2400) (target := 1321) (off := 2092836) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hreg1 : FPRegs elay.toFPLayout s1 :=
    FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
  have hOld := mkArithOk32_projected hab hbl (by omega : k ≤ 32) inv hgs
  have harith : FPEnumArithOk MU D a b A :=
    { hOld with haBound_ok := hA }
  obtain ⟨sf, x, r2, hpf, hregf, hmemf, hptrf, hxf, hnz, hbr, hbrle, hmin⟩ :=
    run_fp_enum_block elay MU D (a := a) (b := b) (ret := 2401) hbk (by decide) harith
      hp1 hreg1 hx1 ((hr1 .x10 (by decide)).trans hx10) ((hr1 .x11 (by decide)).trans hx11)
      (by rw [getS_of_mem_eq hm1, htone])
      (fun j hj => by rw [getS_of_mem_eq hm1, hD j hj])
      (fun i j hi hj => by rw [getS_of_mem_eq hm1, hMU i j hi hj])
  exact ⟨sf, x, (GuardedRunsLe.of_exact r1).thenDo r2, hpf, hregf,
    (MemExcept.of_mem_eq hm1 _).trans hmemf, hptrf, hxf, hnz, hbr, hbrle, hmin⟩

#print axioms run_bkz_block_oracle_with_axes
#print axioms run_bkz_block_oracle
end HermiteSVP.Gen
