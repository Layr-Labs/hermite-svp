import Submission.StepLib
import VCVio.EvalDist.DiscreteTVDist

/-!
# Randomized RV64IM Execution & TV-Distance Compositional Framework

Bridges the existing deterministic `GuardedRuns` machine-code proofs into the scored
randomized executor `HermiteSVP.Riscv.executeRandomized` (`ProbComp Execution`), plus
single-step `RAND64` (`x5 = 2; ECALL`), `HALT`, support-confinement (`withinResources`),
and `VCVio` `discreteTVDist` probability-transfer lemmas.

Key result: `GuardedRuns.toRandomized` lifts ANY existing deterministic `GuardedRuns`
proof (Input load, Gram, Cholesky, LLL, BKZ-20, Insertion, Output write) into
`executeRandomized` with ZERO edits to deterministic proofs!
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open scoped ENNReal

/-- Charging `0` cycles is the identity on `Execution`. -/
@[simp] theorem Execution.charge_zero' (r : Execution) : r.charge 0 = r := by
  cases r; simp [Execution.charge]

/-- Charging `c1` after `c2` equals charging `c1 + c2`. -/
theorem Execution.charge_charge (r : Execution) (c1 c2 : Nat) :
    (r.charge c2).charge c1 = r.charge (c1 + c2) := by
  cases r; simp [Execution.charge, Nat.add_assoc]

/-- Core lifting lemma: if deterministic `execute` runs for `steps` ordinary instructions
without halting or faulting (ending with `exit = .unfinished` at `finish` with `cycles`),
then `executeRandomized` runs the exact same `steps` instructions deterministically and
hands the remaining `fuel` to `executeRandomized` starting at `finish`. -/
theorem executeRandomized_of_execute_unfinished
    (regions : MemoryRegions) (image : Image) :
    ∀ (steps : Nat) (start finish : State) (cycles fuel : Nat),
      execute image steps start (some regions) =
        { exit := .unfinished, state := finish, cycles := cycles } →
      executeRandomized image (steps + fuel) start (some regions) =
        (fun r => r.charge cycles) <$> executeRandomized image fuel finish (some regions) := by
  intro steps
  induction steps with
  | zero =>
    intro start finish cycles fuel h
    simp only [execute] at h
    injection h with _ hst hcyc
    subst hst; subst hcyc
    simp only [Nat.zero_add, Execution.charge_zero', id_map']
  | succ steps ih =>
    intro start finish cycles fuel h
    rw [Nat.succ_add]
    cases hfetch : fetch image start with
    | none =>
      unfold execute at h
      simp only [hfetch] at h
      have hne : fetchFault (some regions) image start ≠ .unfinished := by
        unfold fetchFault; split <;> decide
      exact absurd (congrArg Execution.exit h) hne
    | some instr =>
      by_cases hecall : instr = .base .ECALL
      · subst hecall
        unfold execute at h
        simp only [hfetch, haltResult] at h
        split at h <;> cases h
      · have hstep_eq :
            execute image (steps + 1) start (some regions) =
              match instructionMemoryAllowed (some regions) image start instr with
              | true => match ordinaryStep start instr with
                | none => { exit := .failure, state := start, cycles := 1 }
                | some next => (execute image steps next (some regions)).charge (instructionCycles instr)
              | false => { exit := .spaceViolation, state := start, cycles := 1 } := by
          conv_lhs => unfold execute
          rw [hfetch]
          cases instr with
          | base op => cases op <;> first | exact absurd rfl hecall | (dsimp only [id]; rfl)
          | word _ _ _ _ => dsimp only [id]; rfl
          | sraiw _ _ _ => dsimp only [id]; rfl
        have hrand_eq :
            executeRandomized image (steps + fuel + 1) start (some regions) =
              match instructionMemoryAllowed (some regions) image start instr with
              | true => match ordinaryStep start instr with
                | none => pure { exit := .failure, state := start, cycles := 1 }
                | some next => (fun r => r.charge (instructionCycles instr)) <$>
                    executeRandomized image (steps + fuel) next (some regions)
              | false => pure { exit := .spaceViolation, state := start, cycles := 1 } := by
          conv_lhs => unfold executeRandomized
          rw [hfetch]
          cases instr with
          | base op => cases op <;> first | exact absurd rfl hecall | rfl
          | word _ _ _ _ => rfl
          | sraiw _ _ _ => rfl
        rw [hstep_eq] at h
        rw [hrand_eq]
        cases hallow : instructionMemoryAllowed (some regions) image start instr with
        | false => simp [hallow] at h
        | true =>
          simp only [hallow] at h ⊢
          cases hord : ordinaryStep start instr with
          | none => simp [hord] at h
          | some next =>
            simp only [hord] at h ⊢
            cases hex : execute image steps next (some regions) with
            | mk ex st cyc =>
              simp only [hex, Execution.charge] at h
              injection h with hexit hst hcyc
              subst hexit; subst hst; subst hcyc
              rw [ih next st cyc fuel hex, ← comp_map]
              congr 1; funext r
              exact Execution.charge_charge r _ cyc

/-- **Zero-cost lifting of any deterministic `GuardedRuns` segment into `executeRandomized`!** -/
theorem GuardedRuns.toRandomized {regions : MemoryRegions} {img : Image}
    {start finish : State} {steps cycles : Nat}
    (h : GuardedRuns regions img start finish steps cycles) (fuel : Nat) :
    executeRandomized img (steps + fuel) start (some regions) =
      (fun r => r.charge cycles) <$> executeRandomized img fuel finish (some regions) := by
  have h0 := h 0
  simp only [Nat.add_zero, execute, Execution.charge, Nat.add_zero] at h0
  exact executeRandomized_of_execute_unfinished regions img steps start finish cycles fuel h0

/-- Single `RAND64` syscall (`x5 = 2; ECALL`) step in `executeRandomized`. -/
theorem executeRandomized_rand64 {regions : MemoryRegions} {s : State} {idx fuel : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2) :
    executeRandomized image (fuel + 1) s (some regions) =
      do
        let word ← $ᵗ BitVec 64
        let next := (s.setReg .x10 word).setPC (s.pc + 4)
        return (← executeRandomized image fuel next (some regions)).charge 1 := by
  have hfetch := fetch_of_code image s idx (.base .ECALL) hidx hpc hdec
  conv_lhs => unfold executeRandomized
  rw [hfetch]
  simp only [hx5, ↓reduceIte]

/-- Successful `HALT` syscall (`x5 = 1, x10 = 0; ECALL`) in `executeRandomized`. -/
theorem executeRandomized_halt_success {regions : MemoryRegions} {s : State} {idx fuel : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 1) (hx10 : s.getReg .x10 = 0) :
    executeRandomized image (fuel + 1) s (some regions) =
      pure { exit := .success, state := s, cycles := 1 } := by
  have hfetch := fetch_of_code image s idx (.base .ECALL) hidx hpc hdec
  have hne2 : s.getReg .x5 ≠ 2 := by rw [hx5]; decide
  unfold executeRandomized
  rw [hfetch]
  simp [hne2, haltResult, hx5, hx10]

/-- Support confinement through `charge`: if every execution in `support comp` is within
`W'`, then after charging `c` cycles every execution is within `c + W'`. -/
theorem withinResources_of_map_charge {comp : ProbComp Execution} {c W' W : Nat}
    (h : ∀ r ∈ support comp, r.withinResources W') (hW : c + W' ≤ W) :
    ∀ r ∈ support ((fun r => r.charge c) <$> comp), r.withinResources W := by
  intro r hr
  simp only [support_map, Set.mem_image] at hr
  obtain ⟨r0, hr0, rfl⟩ := hr
  obtain ⟨hex, hcyc⟩ := h r0 hr0
  exact ⟨hex, by simp only [Execution.charge]; omega⟩

/-- Support confinement through `bind`. -/
theorem withinResources_of_bind {α : Type} {mx : ProbComp α} {f : α → ProbComp Execution} {W : Nat}
    (h : ∀ x ∈ support mx, ∀ r ∈ support (f x), r.withinResources W) :
    ∀ r ∈ support (mx >>= f), r.withinResources W := by
  intro r hr
  simp only [support_bind, Set.mem_iUnion] at hr
  obtain ⟨x, hx, hr'⟩ := hr
  exact h x hx r hr'

/-- Support confinement for a successful `pure` HALT. -/
theorem withinResources_pure_success {s : State} {c W : Nat} (hc : c ≤ W) :
    ∀ r ∈ support (pure { exit := .success, state := s, cycles := c } : ProbComp Execution),
      r.withinResources W := by
  intro r hr
  simp only [support_pure, Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨Or.inl rfl, hc⟩

/-- Charging cycles does not change the probability of any event depending only on `exit` and `state`. -/
theorem probEvent_map_charge (comp : ProbComp Execution) (c : Nat)
    (P : Exit → State → Prop) :
    Pr{let r ← (fun r => r.charge c) <$> comp}[P r.exit r.state] =
      Pr{let r ← comp}[P r.exit r.state] := by
  rw [prEvent_map]
  rfl

/-- Sequential TV-distance bound when BOTH prefix and continuation vary:
if `∀ a, discreteTVDist (f a) (g a) ≤ δ` (with `0 ≤ δ`), then
`discreteTVDist (mx >>= f) (my >>= g) ≤ discreteTVDist mx my + δ`. -/
theorem discreteTVDist_bind_bind_le {α β : Type} (mx my : ProbComp α) (f g : α → ProbComp β)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ a, discreteTVDist (f a) (g a) ≤ δ) :
    discreteTVDist (mx >>= f) (my >>= g) ≤ discreteTVDist mx my + δ := by
  let : MeasurableSpace α := ⊤
  let : MeasurableSpace β := ⊤
  have hf : Measurable (fun a => 𝒟[f a]) := fun _ _ => trivial
  have hg : Measurable (fun a => 𝒟[g a]) := fun _ _ => trivial
  have h1 : measureETVDist (mx >>= f) (my >>= g) ≤
      measureETVDist mx my + ∫⁻ _a, ENNReal.ofReal δ ∂𝒟[my] := by
    refine measureETVDist_bind_bind_le_add_lintegral mx my f g hf hg
      (fun _ => ENNReal.ofReal δ) ?_
    refine Filter.Eventually.of_forall fun a => ?_
    have ha := hfg a
    rw [← ofReal_discreteTVDist_eq]
    exact ENNReal.ofReal_le_ofReal ha
  have hint : ∫⁻ _a, ENNReal.ofReal δ ∂𝒟[my] ≤ ENNReal.ofReal δ := by
    rw [MeasureTheory.lintegral_const]
    calc ENNReal.ofReal δ * 𝒟[my] Set.univ
        ≤ ENNReal.ofReal δ * 1 := by gcongr; exact EvalDistSemantics.apply_univ_le_one my
      _ = ENNReal.ofReal δ := mul_one _
  have h2 : measureETVDist (mx >>= f) (my >>= g) ≤
      ENNReal.ofReal (discreteTVDist mx my) + ENNReal.ofReal δ := by
    rw [ofReal_discreteTVDist_eq]
    exact h1.trans (add_le_add le_rfl hint)
  rw [← ENNReal.ofReal_add (discreteTVDist.nonneg mx my) hδ] at h2
  have h3 : ENNReal.ofReal (discreteTVDist (mx >>= f) (my >>= g)) ≤
      ENNReal.ofReal (discreteTVDist mx my + δ) := by
    rwa [ofReal_discreteTVDist_eq]
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (discreteTVDist.nonneg mx my) hδ)).mp h3

/-- Same-prefix TV-distance bound: if `∀ a, discreteTVDist (f a) (g a) ≤ δ` (with `0 ≤ δ`),
then `discreteTVDist (mx >>= f) (mx >>= g) ≤ δ`. -/
theorem discreteTVDist_bind_right_le {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    {δ : ℝ} (hδ : 0 ≤ δ) (hfg : ∀ a, discreteTVDist (f a) (g a) ≤ δ) :
    discreteTVDist (mx >>= f) (mx >>= g) ≤ δ := by
  have h := discreteTVDist_bind_bind_le mx mx f g hδ hfg
  rwa [discreteTVDist.self, zero_add] at h

/-- Real-valued probability transfer across `discreteTVDist`:
if `discreteTVDist mx my ≤ d` and `p ≤ Pr{let x ← my}[E x]`, then
`p - ENNReal.ofReal d ≤ Pr{let x ← mx}[E x]`. -/
theorem prEvent_ge_of_discreteTVDist_le {α : Type} (mx my : ProbComp α) (E : α → Prop)
    {d : ℝ} {p : ℝ≥0∞} (hTV : discreteTVDist mx my ≤ d)
    (hE : p ≤ Pr{let x ← my}[E x]) :
    p - ENNReal.ofReal d ≤ Pr{let x ← mx}[E x] := by
  have h1 := prEvent_le_prEvent_add_ofReal_discreteTVDist my mx E
  rw [discreteTVDist.comm] at h1
  have h2 : p ≤ Pr{let x ← mx}[E x] + ENNReal.ofReal d :=
    hE.trans (h1.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hTV)))
  exact tsub_le_iff_right.mpr h2

end HermiteSVP.Gen
