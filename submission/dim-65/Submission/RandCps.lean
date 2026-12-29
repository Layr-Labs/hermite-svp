import Submission.Common.StepLib
import VCVio.OracleComp.EvalDist.Measure
import VCVio.OracleComp.Constructions.Replicate.Basic

/-!
# Standalone Randomized RV64IM / `VCVio` Execution Bridge (`Submission.RandCps`)

Extracted and streamlined from accepted Yukon Wave-4 submission `91bd17031c01` (`W4Encode`,
`W4BirthdayVCVio`, `W4RandMath`), adapted cleanly to `Submission.Common.MemLib.GuardedRuns` /
`GuardedRunsLe` and `f07becf10`'s `RiscvMachine.lean`.

Contents:
1. **`ReplicateMeasureInline`**: inlined from `VCVio.OracleComp.Constructions.ReplicateMeasure`
   (which is NOT prebuilt in Yukon's read-only verifier Docker image; its dependencies
   `Replicate.Basic` and `EvalDist.Measure` ARE prebuilt).
2. **Pure `ℝ≥0∞` Bernoulli Tail (`ennreal_one_sub_pow_le_half_pow`)**: `(1 - x)^(k * r) ≤ (1 / 2)^r`
   whenever `1 ≤ k * x` (zero `Real.exp`).
3. **Deterministic & `RAND64` / `HALT` Bridges into `Riscv.executeRandomized`**:
   - `executeRandomized_of_det_prefix`, `executeRandomized_of_det_exit`,
     `executeRandomized_of_det_success`, `executeRandomized_of_guardedRuns`
   - `executeRandomized_rand64`, `executeRandomized_halt`, `executeRandomized_halt_failure`
4. **`ProbEq` & `RandCps` Compositional Continuation Calculus**:
   - `RandCps.of_guardedRuns`, `RandCps.of_guardedRunsLe`, `RandCps.of_rand64`, `RandCps.bind`
   - `randCps_bind_map`, `randCps_det_pre`, `randCps_det_post`, `mem_support_replicate`
   - `RandCps.finish_det_success`, `RandCps.withinResources_of_finish`,
     `RandCps.finish_det_halt`, `RandCps.withinResources_of_finish_halt`
5. **256-Bit Query / Attempt Counter (`qcnt256Val`)**:
   - `qcnt256_init`, `qcnt256_or_eq_zero`, `bv_sub1_of_zero`, `bv_sub1_of_ne_zero`, `qcnt256_dec`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! ## Section 1: Inlined `VCVio.OracleComp.Constructions.ReplicateMeasure` -/

section ReplicateMeasureInline

open MeasureTheory

namespace OracleComp

theorem evalDist_replicate_succ {ι : Type} {spec : OracleSpec ι} {α : Type}
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace (List α)]
    (oa : OracleComp spec α) (n : ℕ)
    (hcons : ∀ x : α, Measurable (List.cons x)) :
    𝒟[oa.replicate (n + 1)] =
      Measure.bind 𝒟[oa] (fun x => (𝒟[oa.replicate n]).map (List.cons x)) := by
  rw [replicate_succ_bind, evalDist_bind_of_discrete]
  congr 1
  funext x
  simpa only [map_eq_bind_pure_comp, Function.comp_def] using
    (evalDist_map (oa.replicate n) (hcons x))

theorem evalDist_replicate_apply_univ {ι : Type} {spec : OracleSpec ι} {α : Type}
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] [MeasurableSpace (List α)]
    (oa : OracleComp spec α) (n : ℕ)
    (hcons : ∀ x : α, Measurable (List.cons x)) :
    𝒟[oa.replicate n] Set.univ = (𝒟[oa] Set.univ) ^ n := by
  induction n with
  | zero => simp [replicate, evalDist_pure]
  | succ n ih =>
      rw [evalDist_replicate_succ oa n hcons]
      rw [Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
      simp only [Measure.map_apply (hcons _) MeasurableSet.univ,
        Set.preimage_univ, ih, lintegral_const]
      rw [pow_succ]

@[simp high]
theorem evalDist_replicate_apply_univ_of_discrete
    {ι : Type} {spec : OracleSpec ι} {α : Type}
    [EvalDistSemantics (OracleComp spec)] [LawfulEvalDistSemantics (OracleComp spec)]
    [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace (List α)] [DiscreteMeasurableSpace (List α)]
    (oa : OracleComp spec α) (n : ℕ) :
    𝒟[oa.replicate n] Set.univ = (𝒟[oa] Set.univ) ^ n :=
  evalDist_replicate_apply_univ oa n (fun _ => Measurable.of_discrete)

end OracleComp

end ReplicateMeasureInline

namespace Submission.Rand

open scoped BigOperators ENNReal
open OracleSpec OracleComp MeasureTheory ProbabilityTheory
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open HermiteSVP HermiteSVP.Riscv
open Submission.Common

/-! ## Section 2: Pure `ℝ≥0∞` Elementary Bernoulli Tail & `replicate` Support -/

/-- `(1 - x) ^ (k * r) ≤ (1 / 2) ^ r` whenever `1 ≤ k * x` (pure Bernoulli, zero `Real.exp`!). -/
theorem ennreal_one_sub_pow_le_half_pow {x : ℝ≥0∞} {k r : Nat}
    (hx : x ≤ 1) (hkx : (1 : ℝ≥0∞) ≤ (k : ℝ≥0∞) * x) :
    (1 - x) ^ (k * r) ≤ (1 / 2 : ℝ≥0∞) ^ r := by
  have hbase : (1 - x) ^ k ≤ (1 / 2 : ℝ≥0∞) := by
    have hmul : (1 - x) * (1 + x) ≤ 1 := by
      rcases eq_or_lt_of_le hx with rfl | hlt
      · simp
      · have hxt : x ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hlt le_top)
        lift x to NNReal using hxt
        norm_cast at hx ⊢
        change ((1 - x) * (1 + x) : NNReal) ≤ 1
        rw [← NNReal.coe_le_coe]
        push_cast [NNReal.coe_sub hx]
        have hx' : (x : ℝ) ≤ 1 := by exact_mod_cast hx
        have hnonneg : (0 : ℝ) ≤ (x : ℝ) := x.coe_nonneg
        nlinarith
    have hpow : (1 - x) ^ k * (1 + x) ^ k ≤ 1 := by
      rw [← mul_pow]
      exact le_trans (pow_le_pow_left' hmul k) (by simp)
    have hbern_all : ∀ j : Nat, (1 : ℝ≥0∞) + (j : ℝ≥0∞) * x ≤ (1 + x) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
        calc (1 : ℝ≥0∞) + ((m : ℝ≥0∞) * x + x)
            = (1 + (m : ℝ≥0∞) * x) + x := by rw [add_assoc]
          _ ≤ (1 + (m : ℝ≥0∞) * x) + (1 + (m : ℝ≥0∞) * x) * x := by
              gcongr
              exact le_mul_of_one_le_left' le_self_add
          _ = (1 + (m : ℝ≥0∞) * x) * (1 + x) := by rw [mul_add, mul_one]
          _ ≤ (1 + x) ^ m * (1 + x) := by gcongr
    have hbern : (2 : ℝ≥0∞) ≤ (1 + x) ^ k :=
      calc (2 : ℝ≥0∞) = 1 + 1 := by norm_num
        _ ≤ 1 + (k : ℝ≥0∞) * x := by gcongr
        _ ≤ (1 + x) ^ k := hbern_all k
    have h2 : (1 - x) ^ k * 2 ≤ 1 :=
      le_trans (mul_le_mul_right hbern _) hpow
    rw [ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num))]
    simpa [one_mul] using h2
  rw [pow_mul]
  exact pow_le_pow_left' hbase r

/-- Support of `m.replicate n`: every list in support has length `n` and all elements in `support m`. -/
theorem mem_support_replicate {α : Type} (m : ProbComp α) (n : Nat) {l : List α}
    (hl : l ∈ support (m.replicate n)) : l.length = n ∧ ∀ x ∈ l, x ∈ support m := by
  induction n generalizing l with
  | zero =>
    simp only [OracleComp.replicate, List.replicate, support_pure, Set.mem_singleton_iff] at hl
    subst hl; exact ⟨rfl, fun _ hx => by cases hx⟩
  | succ n ih =>
    simp only [OracleComp.replicate, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hl
    rcases hl with ⟨x, hx, xs, hxs, rfl⟩
    obtain ⟨hlen, hall⟩ := ih hxs
    refine ⟨by simp [hlen], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hx
    · exact hall y hy'

/-! ## Section 3: Deterministic & `RAND64` / `HALT` Bridges into `executeRandomized` -/

/-- If a deterministic prefix of `steps₁` steps executes cleanly without halting or requesting
randomness (`exit = .unfinished`) to state `s₁` with cycle cost `c`, then `executeRandomized`
from `s₀` for `steps₁ + steps₂` steps equals charging `c` onto `executeRandomized` from `s₁`. -/
theorem executeRandomized_of_det_prefix (image : Image)
    (steps₁ steps₂ : Nat) (s₀ s₁ : State) (c : Nat)
    (regions : Option MemoryRegions)
    (hdet : execute image steps₁ s₀ regions = { exit := .unfinished, state := s₁, cycles := c }) :
    executeRandomized image (steps₁ + steps₂) s₀ regions =
      (fun r => r.charge c) <$> executeRandomized image steps₂ s₁ regions := by
  induction steps₁ generalizing s₀ c with
  | zero =>
    simp only [execute, Nat.zero_add] at hdet ⊢
    cases hdet
    simp [Execution.charge]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [execute, executeRandomized] at hdet ⊢
    split at hdet
    · simp only [fetchFault] at hdet
      split at hdet <;> simp at hdet
    · simp only [haltResult] at hdet
      split at hdet <;> simp at hdet
    · rename_i instr hne_ecall
      split at hdet
      · split at hdet
        · simp at hdet
        · rename_i next hord
          cases hrec : execute image k next regions with
          | mk ex st cyc =>
            rw [hrec] at hdet
            simp only [Execution.charge, Execution.mk.injEq] at hdet
            rcases hdet with ⟨rfl, rfl, rfl⟩
            have hih := ih next cyc hrec
            rw [hih, Functor.map_map]
            congr 1; funext r
            simp [Execution.charge]; omega
      · simp at hdet

/-- Universal lift from `Submission.Common.GuardedRuns` into `executeRandomized`. -/
theorem executeRandomized_of_guardedRuns {regions : MemoryRegions} {image : Image}
    {s t : State} {st cy fuel : Nat}
    (h : GuardedRuns regions image s t st cy) :
    executeRandomized image (st + fuel) s (some regions) =
      (fun r => r.charge cy) <$> executeRandomized image fuel t (some regions) := by
  have h0 := h 0
  simp only [Nat.add_zero, execute, Execution.charge] at h0
  exact executeRandomized_of_det_prefix image st fuel s t cy (some regions) h0

/-- If deterministic `execute` terminates cleanly with `.success` (so it never executes `RAND64`),
then `executeRandomized` returns `pure` of the exact same execution result. -/
theorem executeRandomized_of_det_success (image : Image) (steps : Nat) (s sLast : State)
    (cy : Nat) (regions : Option MemoryRegions)
    (hdet : execute image steps s regions = { exit := .success, state := sLast, cycles := cy }) :
    executeRandomized image steps s regions =
      pure { exit := .success, state := sLast, cycles := cy } := by
  induction steps generalizing s cy with
  | zero =>
    simp only [execute] at hdet
    cases hdet
  | succ k ih =>
    simp only [execute, executeRandomized] at hdet ⊢
    split at hdet
    · simp only [fetchFault] at hdet
      split at hdet <;> simp at hdet
    · simp only [haltResult] at hdet
      split at hdet
      · rename_i hcond
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        simp only [Execution.mk.injEq] at hdet
        rcases hdet with ⟨_, rfl, rfl⟩
        simp [hcond.1, hcond.2]
      · simp at hdet
    · rename_i instr hne_ecall
      split at hdet
      · split at hdet
        · simp at hdet
        · rename_i next hord
          cases hrec : execute image k next regions with
          | mk ex st cyc =>
            rw [hrec] at hdet
            simp only [Execution.charge, Execution.mk.injEq] at hdet
            rcases hdet with ⟨rfl, rfl, rfl⟩
            rw [ih next cyc hrec]
            simp [Execution.charge]
      · simp at hdet

private theorem fetch_at_pcAt {image : Image} {idx : Nat} (hidx : idx < 2 ^ 40) {s : State}
    (hpc : s.pc = pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL)) :
    fetch image s = some (.base .ECALL) := by
  unfold fetch
  have hpcNat : s.pc.toNat = 0x1000 + 4 * idx := by
    rw [hpc]; unfold pcAt
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [hpcNat]
  have hge : 0x1000 ≤ 0x1000 + 4 * idx := by omega
  have hmod : (0x1000 + 4 * idx) % 4 = 0 := by omega
  have hdiv : (0x1000 + 4 * idx - 0x1000) / 4 = idx := by omega
  simp only [hge, hmod, and_self, ↓reduceIte, hdiv]
  cases hc : image.code[idx]? with
  | none => rw [hc] at hcode; exact hcode
  | some w => rw [hc] at hcode; exact hcode

/-- Exact `RAND64` syscall execution (`x5 = 2`, `ECALL` at `pcAt idx`). -/
theorem executeRandomized_rand64 {image : Image} {regions : Option MemoryRegions}
    {idx fuel : Nat} (hidx : idx < 2 ^ 40) {s : State}
    (hpc : s.pc = pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2#64) :
    executeRandomized image (1 + fuel) s regions =
      (do
        let word ← ($ᵗ BitVec 64 : ProbComp (BitVec 64))
        let r ← executeRandomized image fuel
          ((s.setReg .x10 word).setPC (pcAt (idx + 1))) regions
        pure (r.charge 1)) := by
  rw [Nat.one_add]
  simp only [executeRandomized]
  rw [fetch_at_pcAt hidx hpc hcode]
  have hpc4 : s.pc + (4 : BitVec 64) = pcAt (idx + 1) := by
    rw [hpc]; exact pcAt_succ idx
  have h2 : s.getReg .x5 = (2 : BitVec 64) := hx5
  simp only [h2, ↓reduceIte]
  congr 1; funext word
  rw [hpc4]

/-- Exact `HALT` syscall execution (`x5 = 1`, `x10 = 0`, `ECALL` at `pcAt idx` → `.success`). -/
theorem executeRandomized_halt {image : Image} {regions : Option MemoryRegions}
    {idx fuel : Nat} (hidx : idx < 2 ^ 40) {s : State}
    (hpc : s.pc = pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 1#64) (hx10 : s.getReg .x10 = 0#64) :
    executeRandomized image (1 + fuel) s regions =
      pure { exit := .success, state := s, cycles := 1 } := by
  rw [Nat.one_add]
  simp only [executeRandomized]
  rw [fetch_at_pcAt hidx hpc hcode]
  simp [hx5, haltResult, hx10]

/-- Exact clean-abort `HALT` syscall execution (`x5 = 1`, `x10 ≠ 0`, `ECALL` at `pcAt idx` → `.failure`,
which still satisfies `Execution.withinResources`!). -/
theorem executeRandomized_halt_failure {image : Image} {regions : Option MemoryRegions}
    {idx fuel : Nat} (hidx : idx < 2 ^ 40) {s : State}
    (hpc : s.pc = pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 1#64) (hx10 : s.getReg .x10 ≠ 0#64) :
    executeRandomized image (1 + fuel) s regions =
      pure { exit := .failure, state := s, cycles := 1 } := by
  rw [Nat.one_add]
  simp only [executeRandomized]
  rw [fetch_at_pcAt hidx hpc hcode]
  simp [hx5, haltResult, hx10]

/-! ## Section 4: Distributional `ProbEq` & `RandCps` Combinators -/

/-- Distributional equality on `ProbComp α` (both `support` and every `prEvent` agree). -/
def ProbEq {α : Type} (mx my : ProbComp α) : Prop :=
  support mx = support my ∧ ∀ (P : α → Prop), Pr{let x ← mx}[P x] = Pr{let x ← my}[P x]

theorem ProbEq.refl {α : Type} (mx : ProbComp α) : ProbEq mx mx :=
  ⟨rfl, fun _ => rfl⟩

theorem ProbEq.symm {α : Type} {mx my : ProbComp α} (h : ProbEq mx my) : ProbEq my mx :=
  ⟨h.1.symm, fun P => (h.2 P).symm⟩

theorem ProbEq.trans {α : Type} {mx my mz : ProbComp α} (h1 : ProbEq mx my) (h2 : ProbEq my mz) :
    ProbEq mx mz :=
  ⟨h1.1.trans h2.1, fun P => (h1.2 P).trans (h2.2 P)⟩

theorem ProbEq.of_eq {α : Type} {mx my : ProbComp α} (h : mx = my) : ProbEq mx my :=
  h ▸ ProbEq.refl mx

/-- Congruence for `ProbEq` under `>>=` requiring `ProbEq` only on `support mx`! -/
theorem ProbEq.bind_congr_right {α β : Type} (mx : ProbComp α) (f g : α → ProbComp β)
    (h : ∀ x ∈ support mx, ProbEq (f x) (g x)) :
    ProbEq (mx >>= f) (mx >>= g) := by
  refine ⟨?_, ?_⟩
  · ext y
    simp only [support_bind, Set.mem_iUnion]
    refine exists_congr fun x => ?_
    constructor
    · rintro ⟨hx, hy⟩; exact ⟨hx, (h x hx).1 ▸ hy⟩
    · rintro ⟨hx, hy⟩; exact ⟨hx, (h x hx).1.symm ▸ hy⟩
  · intro P
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
    rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete]
    refine MeasureTheory.lintegral_congr_ae ?_
    exact evalDist.ae_of_forall_mem_support mx
      (fun x => Pr{let y ← f x}[P y] = Pr{let y ← g x}[P y])
      MeasurableSet.of_discrete
      (fun x hx => (h x hx).2 P)

theorem ProbEq.map {α β : Type} {mx my : ProbComp α} (f : α → β) (h : ProbEq mx my) :
    ProbEq (f <$> mx) (f <$> my) := by
  refine ⟨?_, ?_⟩
  · simp only [support_map, h.1]
  · intro P
    let _ : MeasurableSpace α := ⊤
    let _ : MeasurableSpace β := ⊤
    have : DiscreteMeasurableSpace α := ⟨fun _ => trivial⟩
    have : DiscreteMeasurableSpace β := ⟨fun _ => trivial⟩
    rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete,
        evalDist_map _ Measurable.of_discrete, evalDist_map _ Measurable.of_discrete,
        MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
        MeasureTheory.Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    simpa [Set.preimage, prEvent_eq_evalDist_of_discrete] using h.2 (fun a => P (f a))

/-- A randomized block from state `s` to a distribution `comp` over `(state', steps', cycles')`,
uniformly bounded on `support comp` by `(stMax, cyMax)` and agreeing in `ProbEq` with
`executeRandomized` for all `totalSteps ≥ stMax`. -/
def RandCps (image : Image) (regions : Option MemoryRegions) (s : State)
    (comp : ProbComp (State × Nat × Nat)) (stMax cyMax : Nat) : Prop :=
  (∀ res ∈ support comp, res.2.1 ≤ stMax ∧ res.2.2 ≤ cyMax) ∧
  ∀ totalSteps, stMax ≤ totalSteps →
    ProbEq (executeRandomized image totalSteps s regions)
      (do
        let res ← comp
        let r ← executeRandomized image (totalSteps - res.2.1) res.1 regions
        pure (r.charge res.2.2))

theorem RandCps.mono {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {st1 cy1 st2 cy2 : Nat}
    (h : RandCps image regions s comp st1 cy1) (hst : st1 ≤ st2) (hcy : cy1 ≤ cy2) :
    RandCps image regions s comp st2 cy2 :=
  ⟨fun res hres => ⟨(h.1 res hres).1.trans hst, (h.1 res hres).2.trans hcy⟩,
   fun totalSteps hle => h.2 totalSteps (hst.trans hle)⟩

theorem RandCps.of_guardedRuns {regions : MemoryRegions} {image : Image}
    {s t : State} {st cy : Nat} (h : GuardedRuns regions image s t st cy) :
    RandCps image (some regions) s (pure (t, st, cy)) st cy := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_pure, Set.mem_singleton_iff] at hres
    subst hres; exact ⟨le_rfl, le_rfl⟩
  · intro totalSteps hle
    apply ProbEq.of_eq
    have hsplit : totalSteps = st + (totalSteps - st) := by omega
    conv_lhs => rw [hsplit]
    rw [executeRandomized_of_guardedRuns h]
    simp [map_eq_bind_pure_comp]

theorem RandCps.of_guardedRunsLe {regions : MemoryRegions} {image : Image}
    {s t : State} {stMax cyMax : Nat} (h : GuardedRunsLe regions image s t stMax cyMax) :
    ∃ st cy, st ≤ stMax ∧ cy ≤ cyMax ∧
      RandCps image (some regions) s (pure (t, st, cy)) stMax cyMax := by
  rcases h with ⟨st, cy, hst, hcy, hrun⟩
  exact ⟨st, cy, hst, hcy, (RandCps.of_guardedRuns hrun).mono hst hcy⟩

theorem RandCps.of_rand64 {image : Image} {regions : Option MemoryRegions}
    {idx : Nat} (hidx : idx < 2 ^ 40) {s : State}
    (hpc : s.pc = pcAt idx)
    (hcode : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2#64) :
    RandCps image regions s
      ((fun word => ((s.setReg .x10 word).setPC (pcAt (idx + 1)), 1, 1)) <$>
        ($ᵗ BitVec 64 : ProbComp (BitVec 64))) 1 1 := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨_, _, rfl⟩
    exact ⟨le_rfl, le_rfl⟩
  · intro totalSteps hle
    apply ProbEq.of_eq
    have hsplit : totalSteps = 1 + (totalSteps - 1) := by omega
    conv_lhs => rw [hsplit]
    rw [executeRandomized_rand64 hidx hpc hcode hx5]
    simp [bind_map_left]

/-- Sequential composition of two `RandCps` blocks! -/
theorem RandCps.bind {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp1 : ProbComp (State × Nat × Nat)} {st1 cy1 st2 cy2 : Nat}
    {comp2 : State → ProbComp (State × Nat × Nat)}
    (h1 : RandCps image regions s comp1 st1 cy1)
    (h2 : ∀ res ∈ support comp1, RandCps image regions res.1 (comp2 res.1) st2 cy2) :
    RandCps image regions s
      (do
        let r1 ← comp1
        let r2 ← comp2 r1.1
        pure (r2.1, r1.2.1 + r2.2.1, r1.2.2 + r2.2.2))
      (st1 + st2) (cy1 + cy2) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hres
    rcases hres with ⟨r1, hr1, r2, hr2, rfl⟩
    have hb1 := h1.1 r1 hr1
    have hb2 := (h2 r1 hr1).1 r2 hr2
    exact ⟨Nat.add_le_add hb1.1 hb2.1, Nat.add_le_add hb1.2 hb2.2⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_assoc]
    refine ProbEq.bind_congr_right comp1 _ _ fun r1 hr1 => ?_
    have hb1 := h1.1 r1 hr1
    have hstep2 := (h2 r1 hr1).2 (totalSteps - r1.2.1) (by omega)
    have hmap := hstep2.map (fun r : Execution => r.charge r1.2.2)
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind] at hmap
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right (comp2 r1.1) _ _ fun r2 _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - r1.2.1 - r2.2.1 = totalSteps - (r1.2.1 + r2.2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Execution.charge]
    congr 1; congr 1; omega

/-- Monadic composition of `RandCps` over arbitrary `ProbComp α` and `ProbComp β`. -/
theorem randCps_bind_map {α β : Type} {img : Image} {regs : Option MemoryRegions}
    {s0 : State} {m1 : ProbComp α} {m2 : α → ProbComp β}
    {run1 : α → State × Nat × Nat} {run2 : α → β → State × Nat × Nat}
    {st1 cy1 st2 cy2 : Nat}
    (h1 : RandCps img regs s0 (run1 <$> m1) st1 cy1)
    (h2 : ∀ a ∈ support m1, RandCps img regs (run1 a).1 (run2 a <$> m2 a) st2 cy2) :
    RandCps img regs s0
      ((fun p : α × β =>
        ((run2 p.1 p.2).1, (run1 p.1).2.1 + (run2 p.1 p.2).2.1,
         (run1 p.1).2.2 + (run2 p.1 p.2).2.2)) <$>
        (do let a ← m1; let b ← m2 a; pure (a, b)))
      (st1 + st2) (cy1 + cy2) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, support_bind, support_pure, Set.mem_image, Set.mem_iUnion,
      Set.mem_singleton_iff] at hres
    rcases hres with ⟨⟨a, b⟩, ⟨a', ha', b', hb', hpair⟩, rfl⟩
    injection hpair with hA hB; subst hA; subst hB
    have hr1 := h1.1 (run1 a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha', rfl⟩)
    have hr2 := (h2 a ha').1 (run2 a b)
      (by simp only [support_map, Set.mem_image]; exact ⟨b, hb', rfl⟩)
    exact ⟨Nat.add_le_add hr1.1 hr2.1, Nat.add_le_add hr1.2 hr2.2⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_map_left, bind_assoc, pure_bind]
    refine ProbEq.bind_congr_right m1 _ _ fun a ha => ?_
    have hr1 := h1.1 (run1 a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    have hstep2 := (h2 a ha).2 (totalSteps - (run1 a).2.1) (by omega)
    have hmap := hstep2.map (fun r : Execution => r.charge (run1 a).2.2)
    simp only [map_eq_bind_pure_comp, bind_map_left, bind_assoc, pure_bind, Function.comp_apply] at hmap ⊢
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right (m2 a) _ _ fun b _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - (run1 a).2.1 - (run2 a b).2.1 =
        totalSteps - ((run1 a).2.1 + (run2 a b).2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Execution.charge]
    congr 1; congr 1; omega

/-- Prepend a deterministic `GuardedRuns` prefix before a `RandCps` computation! -/
theorem randCps_det_pre {α : Type} {regions : MemoryRegions} {img : Image}
    {s0 s1 : State} {m : ProbComp α} {run : α → State × Nat × Nat}
    {st0 cy0 st1 cy1 : Nat}
    (h0 : GuardedRuns regions img s0 s1 st0 cy0)
    (h1 : RandCps img (some regions) s1 (run <$> m) st1 cy1) :
    RandCps img (some regions) s0
      ((fun a => ((run a).1, st0 + (run a).2.1, cy0 + (run a).2.2)) <$> m)
      (st0 + st1) (cy0 + cy1) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨a, ha, rfl⟩
    have hr1 := h1.1 (run a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    exact ⟨Nat.add_le_add_left hr1.1 st0, Nat.add_le_add_left hr1.2 cy0⟩
  · intro totalSteps hle
    have hsplit : totalSteps = st0 + (totalSteps - st0) := by omega
    have hdet : ProbEq (executeRandomized img totalSteps s0 (some regions))
        ((fun r : Execution => r.charge cy0) <$> executeRandomized img (totalSteps - st0) s1 (some regions)) := by
      apply ProbEq.of_eq
      conv_lhs => rw [hsplit]
      exact executeRandomized_of_guardedRuns h0
    refine hdet.trans ?_
    have hmap := (h1.2 (totalSteps - st0) (by omega)).map (fun r : Execution => r.charge cy0)
    simp only [map_eq_bind_pure_comp, bind_map_left, bind_assoc, pure_bind, Function.comp_apply] at hmap ⊢
    refine hmap.trans ?_
    refine ProbEq.bind_congr_right m _ _ fun a _ => ?_
    apply ProbEq.of_eq
    have hsub : totalSteps - st0 - (run a).2.1 = totalSteps - (st0 + (run a).2.1) := by omega
    rw [hsub]
    congr 1; funext r
    simp only [Function.comp_apply, Execution.charge]
    congr 1; congr 1; omega

/-- Append a deterministic `GuardedRuns` suffix (possibly depending on `a`) after a `RandCps` computation! -/
theorem randCps_det_post {α : Type} {regions : MemoryRegions} {img : Image}
    {s0 : State} {m : ProbComp α} {run : α → State × Nat × Nat}
    {post : α → State × Nat × Nat} {st1 cy1 st2 cy2 : Nat}
    (h1 : RandCps img (some regions) s0 (run <$> m) st1 cy1)
    (h2 : ∀ a ∈ support m,
      GuardedRuns regions img (run a).1 (post a).1 (post a).2.1 (post a).2.2 ∧
      (post a).2.1 ≤ st2 ∧ (post a).2.2 ≤ cy2) :
    RandCps img (some regions) s0
      ((fun a => ((post a).1, (run a).2.1 + (post a).2.1, (run a).2.2 + (post a).2.2)) <$> m)
      (st1 + st2) (cy1 + cy2) := by
  refine ⟨?_, ?_⟩
  · intro res hres
    simp only [support_map, Set.mem_image] at hres
    rcases hres with ⟨a, ha, rfl⟩
    have hr1 := h1.1 (run a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    have hr2 := h2 a ha
    exact ⟨Nat.add_le_add hr1.1 hr2.2.1, Nat.add_le_add hr1.2 hr2.2.2⟩
  · intro totalSteps hle
    refine (h1.2 totalSteps (by omega)).trans ?_
    simp only [bind_map_left]
    refine ProbEq.bind_congr_right m _ _ fun a ha => ?_
    have hr1 := h1.1 (run a) (by simp only [support_map, Set.mem_image]; exact ⟨a, ha, rfl⟩)
    have hr2 := h2 a ha
    apply ProbEq.of_eq
    have hsplit : totalSteps - (run a).2.1 =
        (post a).2.1 + (totalSteps - ((run a).2.1 + (post a).2.1)) := by omega
    conv_lhs => rw [hsplit, executeRandomized_of_guardedRuns hr2.1]
    simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp_apply]
    congr 1; funext r
    simp only [Function.comp_apply, Execution.charge]
    congr 1; congr 1; omega

/-- Terminal `RandCps` into deterministic successful `HALT` gives exact `ProbEq`. -/
theorem RandCps.finish_det_success {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {stMax cyMax stOut cyOut budget : Nat}
    {postState : State → State} {postCy : State → Nat}
    (h : RandCps image regions s comp stMax cyMax)
    (hpost : ∀ res ∈ support comp,
      postCy res.1 ≤ cyOut ∧
      ∀ fuel, stOut ≤ fuel →
        execute image fuel res.1 regions =
          { exit := .success, state := postState res.1, cycles := postCy res.1 })
    (hbud : stMax + stOut ≤ budget ∧ cyMax + cyOut ≤ budget) :
    ProbEq (executeRandomized image budget s regions)
      ((fun res =>
        ({ exit := .success, state := postState res.1, cycles := res.2.2 + postCy res.1 } : Execution))
        <$> comp) := by
  refine (h.2 budget (by omega)).trans ?_
  rw [map_eq_bind_pure_comp]
  refine ProbEq.bind_congr_right comp _ _ fun res hres => ?_
  have hb := h.1 res hres
  have hp := (hpost res hres).2 (budget - res.2.1) (by omega)
  apply ProbEq.of_eq
  rw [executeRandomized_of_det_success image (budget - res.2.1) res.1 (postState res.1) (postCy res.1) regions hp]
  simp [Execution.charge]

theorem RandCps.withinResources_of_finish {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {stMax cyMax stOut cyOut budget : Nat}
    {postState : State → State} {postCy : State → Nat}
    (h : RandCps image regions s comp stMax cyMax)
    (hpost : ∀ res ∈ support comp,
      postCy res.1 ≤ cyOut ∧
      ∀ fuel, stOut ≤ fuel →
        execute image fuel res.1 regions =
          { exit := .success, state := postState res.1, cycles := postCy res.1 })
    (hbud : stMax + stOut ≤ budget ∧ cyMax + cyOut ≤ budget) :
    ∀ r ∈ support (executeRandomized image budget s regions), r.withinResources budget := by
  have heq := (h.finish_det_success hpost hbud).1
  intro r hr
  rw [heq, support_map] at hr
  rcases hr with ⟨res, hres, rfl⟩
  have hb := h.1 res hres
  have hp := (hpost res hres).1
  exact ⟨Or.inl rfl, by dsimp only; omega⟩

/-- Terminal `RandCps` into a direct `HALT` `ECALL` (either `.success` when `x10 = 0` or clean
`.failure` when `x10 ≠ 0`, both satisfying `Execution.withinResources budget`!). -/
theorem RandCps.finish_det_halt {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {stMax cyMax budget : Nat}
    (h : RandCps image regions s comp stMax cyMax)
    (hhalt : ∀ res ∈ support comp,
      ∃ idx : Nat, idx < 2 ^ 40 ∧
        res.1.pc = pcAt idx ∧
        (image.code[idx]?).bind decodeInstruction = some (.base .ECALL) ∧
        res.1.getReg .x5 = 1#64)
    (hbud : stMax + 1 ≤ budget ∧ cyMax + 1 ≤ budget) :
    ProbEq (executeRandomized image budget s regions)
      ((fun res =>
        ({ exit := if res.1.getReg .x10 = 0#64 then .success else .failure
           state := res.1
           cycles := res.2.2 + 1 } : Execution))
        <$> comp) := by
  refine (h.2 budget (by omega)).trans ?_
  rw [map_eq_bind_pure_comp]
  refine ProbEq.bind_congr_right comp _ _ fun res hres => ?_
  have hb := h.1 res hres
  rcases hhalt res hres with ⟨idx, hidx, hpc, hcode, hx5⟩
  apply ProbEq.of_eq
  have hsplit : budget - res.2.1 = 1 + (budget - res.2.1 - 1) := by omega
  rw [hsplit]
  by_cases hx10 : res.1.getReg .x10 = 0#64
  · rw [executeRandomized_halt hidx hpc hcode hx5 hx10]
    simp [Execution.charge, hx10]
  · rw [executeRandomized_halt_failure hidx hpc hcode hx5 hx10]
    simp [Execution.charge, hx10]

theorem RandCps.withinResources_of_finish_halt {image : Image} {regions : Option MemoryRegions}
    {s : State} {comp : ProbComp (State × Nat × Nat)} {stMax cyMax budget : Nat}
    (h : RandCps image regions s comp stMax cyMax)
    (hhalt : ∀ res ∈ support comp,
      ∃ idx : Nat, idx < 2 ^ 40 ∧
        res.1.pc = pcAt idx ∧
        (image.code[idx]?).bind decodeInstruction = some (.base .ECALL) ∧
        res.1.getReg .x5 = 1#64)
    (hbud : stMax + 1 ≤ budget ∧ cyMax + 1 ≤ budget) :
    ∀ r ∈ support (executeRandomized image budget s regions), r.withinResources budget := by
  have heq := (h.finish_det_halt hhalt hbud).1
  intro r hr
  rw [heq, support_map] at hr
  rcases hr with ⟨res, hres, rfl⟩
  have hb := h.1 res hres
  refine ⟨?_, by dsimp only; omega⟩
  by_cases hx10 : res.1.getReg .x10 = 0#64 <;> simp [hx10]

/-! ## Section 5: 256-Bit Query / Attempt Counter (`qcnt256Val`) -/

def qcnt256Val (w0 w1 w2 w3 : BitVec 64) : Nat :=
  w0.toNat + w1.toNat * 2 ^ 64 + w2.toNat * 2 ^ 128 + w3.toNat * 2 ^ 192

theorem qcnt256_init {T : Nat} (hT : T < 2 ^ 256) :
    qcnt256Val (BitVec.ofNat 64 ((T / 2 ^ 0) % 2 ^ 64))
               (BitVec.ofNat 64 ((T / 2 ^ 64) % 2 ^ 64))
               (BitVec.ofNat 64 ((T / 2 ^ 128) % 2 ^ 64))
               (BitVec.ofNat 64 ((T / 2 ^ 192) % 2 ^ 64)) = T := by
  unfold qcnt256Val
  simp only [BitVec.toNat_ofNat, Nat.pow_zero, Nat.div_one, Nat.mod_mod]
  have h1 := Nat.div_add_mod T (2 ^ 64)
  have h2 := Nat.div_add_mod (T / 2 ^ 64) (2 ^ 64)
  have h3 := Nat.div_add_mod (T / 2 ^ 128) (2 ^ 64)
  have hd2 : T / 2 ^ 64 / 2 ^ 64 = T / 2 ^ 128 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hd3 : T / 2 ^ 128 / 2 ^ 64 = T / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_add]
  have hlt3 : T / 2 ^ 192 < 2 ^ 64 := Nat.div_lt_of_lt_mul (by rw [← Nat.pow_add]; exact hT)
  rw [Nat.mod_eq_of_lt hlt3]
  rw [hd2] at h2; rw [hd3] at h3
  have p128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add]
  have p192 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 64 * 2 ^ 64 := by rw [← Nat.pow_add, ← Nat.pow_add]
  nlinarith

theorem qcnt256_or_eq_zero (w0 w1 w2 w3 : BitVec 64) :
    ((w0 ||| w1) ||| w2) ||| w3 = 0#64 ↔ qcnt256Val w0 w1 w2 w3 = 0 := by
  have hor0 : ∀ a b : BitVec 64, a ||| b = 0#64 ↔ a = 0#64 ∧ b = 0#64 := fun a b => by
    constructor
    · intro h; constructor
      · ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; simp [this.1]
      · ext i hi; have := congrArg (fun x => x[i]'hi) h; simp at this; simp [this.2]
    · rintro ⟨rfl, rfl⟩; decide
  rw [hor0, hor0, hor0]
  unfold qcnt256Val
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; decide
  · intro h
    have h0 : w0.toNat = 0 := by omega
    have h1 : w1.toNat = 0 := by omega
    have h2 : w2.toNat = 0 := by omega
    have h3 : w3.toNat = 0 := by omega
    exact ⟨⟨⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1⟩, BitVec.eq_of_toNat_eq h2⟩, BitVec.eq_of_toNat_eq h3⟩

theorem bv_sub1_of_zero : (0#64 : BitVec 64) + BitVec.signExtend 64 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by
  decide

theorem bv_sub1_of_ne_zero {w : BitVec 64} (h : w ≠ 0#64) :
    (w + BitVec.signExtend 64 (-1 : BitVec 12)).toNat = w.toNat - 1 := by
  have hpos : 1 ≤ w.toNat := by
    by_contra h0; push Not at h0
    exact h (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
  have hm1 : BitVec.signExtend 64 (-1 : BitVec 12) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [hm1, BitVec.toNat_add, BitVec.toNat_ofNat, show (2 ^ 64 - 1) % 2 ^ 64 = 2 ^ 64 - 1 by norm_num]
  have := w.isLt; omega

theorem qcnt256_dec {w0 w1 w2 w3 : BitVec 64} (hpos : 0 < qcnt256Val w0 w1 w2 w3) :
    (w0 ≠ 0#64 → qcnt256Val (w0 + BitVec.signExtend 64 (-1 : BitVec 12)) w1 w2 w3 = qcnt256Val w0 w1 w2 w3 - 1) ∧
    (w0 = 0#64 → w1 ≠ 0#64 →
      qcnt256Val (w0 + BitVec.signExtend 64 (-1 : BitVec 12)) (w1 + BitVec.signExtend 64 (-1 : BitVec 12)) w2 w3 =
        qcnt256Val w0 w1 w2 w3 - 1) ∧
    (w0 = 0#64 → w1 = 0#64 → w2 ≠ 0#64 →
      qcnt256Val (w0 + BitVec.signExtend 64 (-1 : BitVec 12)) (w1 + BitVec.signExtend 64 (-1 : BitVec 12))
        (w2 + BitVec.signExtend 64 (-1 : BitVec 12)) w3 = qcnt256Val w0 w1 w2 w3 - 1) ∧
    (w0 = 0#64 → w1 = 0#64 → w2 = 0#64 → w3 ≠ 0#64 ∧
      qcnt256Val (w0 + BitVec.signExtend 64 (-1 : BitVec 12)) (w1 + BitVec.signExtend 64 (-1 : BitVec 12))
        (w2 + BitVec.signExtend 64 (-1 : BitVec 12)) (w3 + BitVec.signExtend 64 (-1 : BitVec 12)) =
        qcnt256Val w0 w1 w2 w3 - 1) := by
  unfold qcnt256Val at hpos ⊢
  have hM : (BitVec.ofNat 64 (2 ^ 64 - 1)).toNat = 2 ^ 64 - 1 := by simp only [BitVec.toNat_ofNat]; norm_num
  refine ⟨fun h0 => ?_, fun h0 h1 => ?_, fun h0 h1 h2 => ?_, fun h0 h1 h2 => ?_⟩
  · rw [bv_sub1_of_ne_zero h0]
    have : 1 ≤ w0.toNat := by by_contra ha; exact h0 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    omega
  · subst h0; rw [bv_sub1_of_zero, bv_sub1_of_ne_zero h1, hM]
    have : 1 ≤ w1.toNat := by by_contra ha; exact h1 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_add]
    have hmul : (w1.toNat - 1) * 2 ^ 64 = w1.toNat * 2 ^ 64 - 2 ^ 64 := Nat.sub_mul _ _ _
    have hle : 2 ^ 64 ≤ w1.toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ this
    omega
  · subst h0; subst h1; rw [bv_sub1_of_zero, bv_sub1_of_ne_zero h2, hM]
    have : 1 ≤ w2.toNat := by by_contra ha; exact h2 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add]
    have hmul : (w2.toNat - 1) * 2 ^ 128 = w2.toNat * 2 ^ 128 - 2 ^ 128 := Nat.sub_mul _ _ _
    have hle : 2 ^ 128 ≤ w2.toNat * 2 ^ 128 := Nat.le_mul_of_pos_left _ this
    have hsum : (2 ^ 64 - 1) + (2 ^ 64 - 1) * 2 ^ 64 = 2 ^ 128 - 1 := by norm_num
    omega
  · subst h0; subst h1; subst h2
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, Nat.zero_add] at hpos ⊢
    have h3 : w3 ≠ 0#64 := by intro h; subst h; simp at hpos
    refine ⟨h3, ?_⟩
    rw [bv_sub1_of_zero, bv_sub1_of_ne_zero h3, hM]
    have : 1 ≤ w3.toNat := by by_contra ha; exact h3 (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat, Nat.zero_mod]; omega))
    have hmul : (w3.toNat - 1) * 2 ^ 192 = w3.toNat * 2 ^ 192 - 2 ^ 192 := Nat.sub_mul _ _ _
    have hle : 2 ^ 192 ≤ w3.toNat * 2 ^ 192 := Nat.le_mul_of_pos_left _ this
    have hsum : (2 ^ 64 - 1) + (2 ^ 64 - 1) * 2 ^ 64 + (2 ^ 64 - 1) * 2 ^ 128 = 2 ^ 192 - 1 := by norm_num
    omega

end Submission.Rand
