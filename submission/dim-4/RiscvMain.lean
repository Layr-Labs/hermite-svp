import DeterministicCertificate
import Submission.Trace2
import Submission.Trace3
import Submission.Trace4
import Submission.One

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 1000000
set_option maxHeartbeats 1000000

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Compose an arithmetic prefix with a complete checked tail. -/
private theorem joinExecute {p k W N C T : Nat} (basis : Basis k) (S : Nat)
    (initial middle : State) (run : GuardedRuns (dimensionRegions p k image S 11586 1)
      image initial middle N C) (hN : N ≤ W) (hTC : T + C ≤ W)
    (v : Vector k)
    (tail : let result := execute image (W - N) middle (some (dimensionRegions p k image S 11586 1))
    result.exit = .success ∧ result.cycles = T ∧ riscvDimensionOutput p k 11586 1 result.state = v) :
    let result := execute image W initial (some (dimensionRegions p k image S 11586 1))
    result.exit = .success ∧ riscvDimensionOutput p k 11586 1 result.state = v ∧ result.cycles ≤ W := by
  dsimp only at tail ⊢
  rw [show W = N + (W - N) by omega, run (W - N)]
  obtain ⟨he, hc, hv⟩ := tail
  simp only [Execution.charge, he, hv, hc, true_and, and_true]
  omega


private theorem run2 {p W : Nat} (basis : Basis 2) (hkp : 2 ≤ p) (hp : p ≤ 4)
    (S : Nat) (enough : 19 + 36 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 11586 1)
      (some (dimensionRegions p 2 image S 11586 1))
    result.exit = .success ∧ HermiteShortVector 11586 1 basis
      (riscvDimensionOutput p 2 11586 1 result.state) ∧ result.cycles ≤ W := by
  have hp0 : 0 < p := by omega
  obtain ⟨middle, run, pc, base, out, dim, mem, packs⟩ := trace2 hp0 hkp hp basis S
    (dimensionRegions p 2 image S 11586 1) input (staticAccess (by omega) hkp hp S)
  have db := det128_bounds (by decide : 0 < 2) (by decide : 2 ≤ 4) hp basis input
  by_cases small : basis.det.natAbs ≤ 262141
  · have tail := executeSmall (by decide : 0 < 2) hkp (by decide : 2 ≤ 4) hp basis input S
      (W := W - 17) (by omega) middle pc out mem basis.det rfl db small packs
    obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
      (detAxis (by decide) basis) tail
    refine ⟨he, ?_, hc⟩
    rw [hv]
    exact detAxis_short (by decide) (by decide) basis input.1 small
  · by_cases hh : middle.getReg .x29 ≠ (middle.getReg .x28).sshiftRight 63
    · have tail := executeColumnEarly (by decide : 0 < 2) hkp (by decide : 2 ≤ 4) hp basis input S
        (W := W - 17) (by omega) middle pc hh base out dim mem
      obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
        (fun i => basis i ⟨0, by decide⟩) tail
      refine ⟨he, ?_, hc⟩
      rw [hv]
      exact firstColumn_short_large (by decide) (by decide) hp basis input (by omega)
    · have heq : middle.getReg .x29 = (middle.getReg .x28).sshiftRight 63 := by
        by_contra hn
        exact hh hn
      have tail := executeColumnLate (by decide : 0 < 2) hkp (by decide : 2 ≤ 4) hp basis input S
        (W := W - 17) (by omega) middle pc db packs small heq base out dim mem
      obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
        (fun i => basis i ⟨0, by decide⟩) tail
      refine ⟨he, ?_, hc⟩
      rw [hv]
      exact firstColumn_short_large (by decide) (by decide) hp basis input (by omega)

private theorem run3 {p W : Nat} (basis : Basis 3) (hkp : 3 ≤ p) (hp : p ≤ 4)
    (S : Nat) (enough : 40 + 36 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 11586 1)
      (some (dimensionRegions p 3 image S 11586 1))
    result.exit = .success ∧ HermiteShortVector 11586 1 basis
      (riscvDimensionOutput p 3 11586 1 result.state) ∧ result.cycles ≤ W := by
  have hp0 : 0 < p := by omega
  obtain ⟨middle, run, pc, base, out, dim, mem, packs⟩ := trace3 hp0 hkp hp basis S
    (dimensionRegions p 3 image S 11586 1) input (staticAccess (by omega) hkp hp S)
  have db := det128_bounds (by decide : 0 < 3) (by decide : 3 ≤ 4) hp basis input
  by_cases small : basis.det.natAbs ≤ 262141
  · have tail := executeSmall (by decide : 0 < 3) hkp (by decide : 3 ≤ 4) hp basis input S
      (W := W - 31) (by omega) middle pc out mem basis.det rfl db small packs
    obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
      (detAxis (by decide) basis) tail
    refine ⟨he, ?_, hc⟩
    rw [hv]
    exact detAxis_short (by decide) (by decide) basis input.1 small
  · by_cases hh : middle.getReg .x29 ≠ (middle.getReg .x28).sshiftRight 63
    · have tail := executeColumnEarly (by decide : 0 < 3) hkp (by decide : 3 ≤ 4) hp basis input S
        (W := W - 31) (by omega) middle pc hh base out dim mem
      obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
        (fun i => basis i ⟨0, by decide⟩) tail
      refine ⟨he, ?_, hc⟩
      rw [hv]
      exact firstColumn_short_large (by decide) (by decide) hp basis input (by omega)
    · have heq : middle.getReg .x29 = (middle.getReg .x28).sshiftRight 63 := by
        by_contra hn
        exact hh hn
      have tail := executeColumnLate (by decide : 0 < 3) hkp (by decide : 3 ≤ 4) hp basis input S
        (W := W - 31) (by omega) middle pc db packs small heq base out dim mem
      obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
        (fun i => basis i ⟨0, by decide⟩) tail
      refine ⟨he, ?_, hc⟩
      rw [hv]
      exact firstColumn_short_large (by decide) (by decide) hp basis input (by omega)

private theorem run4 {p W : Nat} (basis : Basis 4) (hkp : 4 ≤ p) (hp : p ≤ 4)
    (S : Nat) (enough : 177 + 36 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 11586 1)
      (some (dimensionRegions p 4 image S 11586 1))
    result.exit = .success ∧ HermiteShortVector 11586 1 basis
      (riscvDimensionOutput p 4 11586 1 result.state) ∧ result.cycles ≤ W := by
  have hp0 : 0 < p := by omega
  obtain ⟨middle, run, pc, base, out, dim, mem, packs⟩ := trace4 hp0 hkp hp basis S
    (dimensionRegions p 4 image S 11586 1) input (staticAccess (by omega) hkp hp S)
  have db := det128_bounds (by decide : 0 < 4) (by decide : 4 ≤ 4) hp basis input
  by_cases small : basis.det.natAbs ≤ 262141
  · have tail := executeSmall (by decide : 0 < 4) hkp (by decide : 4 ≤ 4) hp basis input S
      (W := W - 133) (by omega) middle pc out mem basis.det rfl db small packs
    obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
      (detAxis (by decide) basis) tail
    refine ⟨he, ?_, hc⟩
    rw [hv]
    exact detAxis_short (by decide) (by decide) basis input.1 small
  · by_cases hh : middle.getReg .x29 ≠ (middle.getReg .x28).sshiftRight 63
    · have tail := executeColumnEarly (by decide : 0 < 4) hkp (by decide : 4 ≤ 4) hp basis input S
        (W := W - 133) (by omega) middle pc hh base out dim mem
      obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
        (fun i => basis i ⟨0, by decide⟩) tail
      refine ⟨he, ?_, hc⟩
      rw [hv]
      exact firstColumn_short_large (by decide) (by decide) hp basis input (by omega)
    · have heq : middle.getReg .x29 = (middle.getReg .x28).sshiftRight 63 := by
        by_contra hn
        exact hh hn
      have tail := executeColumnLate (by decide : 0 < 4) hkp (by decide : 4 ≤ 4) hp basis input S
        (W := W - 133) (by omega) middle pc db packs small heq base out dim mem
      obtain ⟨he, hv, hc⟩ := joinExecute basis S _ middle run (by omega) (by omega)
        (fun i => basis i ⟨0, by decide⟩) tail
      refine ⟨he, ?_, hc⟩
      rw [hv]
      exact firstColumn_short_large (by decide) (by decide) hp basis input (by omega)


def n : Nat := 4
def cycleBound : Nat := 213
def spaceBound : Nat := 9600
def gammaNumerator : Nat := 11586
def gammaDenominator : Nat := 1

/-- One exact 192-instruction RV64IM image covers dimensions and encodings through four. -/
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  unfold n cycleBound spaceBound gammaNumerator gammaDenominator
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro basis input
    have hp0 : 0 < p := by omega
    by_cases hk1 : k = 1
    · subst k
      have enough : 19 ≤ cycleBound := by decide
      obtain ⟨he, hc, hv⟩ := executeOne hp0 (by omega) basis input spaceBound enough
      unfold cycleBound spaceBound at he hc hv
      refine ⟨he, ?_, by omega⟩
      by_cases small : basis.det.natAbs ≤ 262141
      · have hvec : (fun i : Fin 1 => basis i ⟨0, hk⟩) = detAxis hk basis := by
          funext i
          have hi : i = ⟨0, hk⟩ := Fin.eq_zero i
          subst i
          simp [detAxis, Matrix.det_fin_one]
        rw [hv, hvec]
        exact detAxis_short hk (by omega) basis input.1 small
      · rw [hv]
        exact firstColumn_short_large hk (by omega) (by omega) basis input (by omega)
    · have hk2 : 2 ≤ k := by omega
      have hk4 : k ≤ 4 := by omega
      interval_cases k
      · exact run2 basis hkp (by omega) spaceBound (by decide) input
      · exact run3 basis hkp (by omega) spaceBound (by decide) input
      · exact run4 basis hkp (by omega) spaceBound (by decide) input

theorem image_matches_artifact : image = RiscvArtifact.image := by rfl

#print axioms certificate

end HermiteSVP.RiscvChallenge
