import Submission.RandStepLib
import Submission.GenAS18ProjNorm
import VCVio.OracleComp.EvalDist.Measure

/-!
# Compositional Randomized RV64IM Execution (`RandSpec`)

Defines `RandSpec regions s S C comp Post` — a continuation-passing randomized execution
specification for RV64IM subroutines using `RAND64` (`executeRandomized`):
- `GuardedRunsLe.toRandSpec`: lifts any deterministic `GuardedRunsLe` proof.
- `rand64_toRandSpec`: single `RAND64` syscall (`x5 = 2; ECALL`).
- `RandSpec.bind`: sequential composition of randomized subroutines (preserving exact
  `ProbComp` distribution on the return value `α` and summing step/cycle bounds).
- `RandSpec.weaken` / `RandSpec.map` / `GuardedRunsLe.thenRand` / `RandSpec.thenDet`.
- `RandSpec.halt_success`: extract `withinResources` and `Pr[E]` when reaching `HALT`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter OracleComp
open scoped ENNReal

/-- Compositional randomized execution specification for RV64IM subroutines:
starting from `s`, there exists a joint distribution `run : ProbComp (α × State × Nat × Nat)`
whose first marginal has the exact same event probabilities as `comp : ProbComp α`, whose
support satisfies `st ≤ S`, `cyc ≤ C`, and `Post a sf`, and such that for EVERY `fuel ≥ S`,
`executeRandomized image fuel s (some regions)` has the exact same support and distribution
as running `run` followed by `executeRandomized image (fuel - st) sf (some regions)` charged
by `cyc` cycles. -/
structure RandSpec (regions : MemoryRegions) (s : State) (S C : Nat)
    {α : Type} (comp : ProbComp α) (Post : α → State → Prop) : Prop where
  exists_run :
    ∃ run : ProbComp (α × State × Nat × Nat),
      (∀ [MeasurableSpace α], 𝒟[Prod.fst <$> run] = 𝒟[comp]) ∧
      (∀ p ∈ support run, p.2.2.1 ≤ S ∧ p.2.2.2 ≤ C ∧ Post p.1 p.2.1) ∧
      (∀ fuel, S ≤ fuel →
        support (executeRandomized image fuel s (some regions)) =
          support (do
            let p ← run
            return (← executeRandomized image (fuel - p.2.2.1) p.2.1 (some regions)).charge p.2.2.2)) ∧
      (∀ fuel, S ≤ fuel → ∀ [MeasurableSpace Execution],
        𝒟[executeRandomized image fuel s (some regions)] =
          𝒟[do
            let p ← run
            return (← executeRandomized image (fuel - p.2.2.1) p.2.1 (some regions)).charge p.2.2.2])

/-- Support congruence for `bind` when continuations agree on `support mx`. -/
private theorem support_bind_congr_of_support {α β : Type} (mx : ProbComp α)
    (f g : α → ProbComp β) (h : ∀ a ∈ support mx, support (f a) = support (g a)) :
    support (mx >>= f) = support (mx >>= g) := by
  ext y
  simp only [support_bind, Set.mem_iUnion]
  exact exists_congr fun a => exists_congr fun ha => by rw [h a ha]

/-- Lift any deterministic `GuardedRunsLe` proof into `RandSpec` with `comp = pure ()`. -/
theorem GuardedRunsLe.toRandSpec {regions : MemoryRegions} {s sf : State} {S C : Nat}
    (h : GuardedRunsLe regions s sf S C) :
    RandSpec regions s S C (pure ()) (fun _ st => st = sf) := by
  obtain ⟨st, cyc, hst, hcyc, hrun⟩ := h
  refine ⟨⟨pure ((), sf, st, cyc), by intro _; simp, ?_, ?_, ?_⟩⟩
  · intro p hp
    simp only [support_pure, Set.mem_singleton_iff] at hp
    subst hp
    exact ⟨hst, hcyc, rfl⟩
  · intro fuel hfuel
    have hsplit : st + (fuel - st) = fuel := Nat.add_sub_of_le (hst.trans hfuel)
    conv_lhs => rw [← hsplit]
    rw [GuardedRuns.toRandomized hrun (fuel - st)]
    simp only [pure_bind, map_eq_bind_pure_comp]; rfl
  · intro fuel hfuel _
    have hsplit : st + (fuel - st) = fuel := Nat.add_sub_of_le (hst.trans hfuel)
    conv_lhs => rw [← hsplit]
    rw [GuardedRuns.toRandomized hrun (fuel - st)]
    simp only [pure_bind, map_eq_bind_pure_comp]; rfl

/-- Lift any exact deterministic `GuardedRuns` proof into `RandSpec`. -/
theorem GuardedRuns.toRandSpec {regions : MemoryRegions} {s sf : State} {st cyc : Nat}
    (h : GuardedRuns regions image s sf st cyc) :
    RandSpec regions s st cyc (pure ()) (fun _ st' => st' = sf) :=
  (GuardedRunsLe.of_exact h).toRandSpec

/-- Single `RAND64` syscall (`x5 = 2; ECALL`) as a `RandSpec` with `comp = $ᵗ BitVec 64`. -/
theorem rand64_toRandSpec {regions : MemoryRegions} {s : State} {idx : Nat}
    (hidx : idx < 2 ^ 40)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * idx))
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hx5 : s.getReg .x5 = 2) :
    RandSpec regions s 1 1 ($ᵗ BitVec 64)
      (fun w sf => sf = (s.setReg .x10 w).setPC (BitVec.ofNat 64 (4096 + 4 * (idx + 1)))) := by
  have hpc4 : s.pc + 4 = BitVec.ofNat 64 (4096 + 4 * (idx + 1)) := by
    rw [hpc]; exact pc_add4 idx
  let run : ProbComp (BitVec 64 × State × Nat × Nat) :=
    (fun w => (w, (s.setReg .x10 w).setPC (s.pc + 4), 1, 1)) <$> ($ᵗ BitVec 64)
  refine ⟨⟨run, ?_, ?_, ?_, ?_⟩⟩
  · intro _; simp [run]
  · intro p hp
    simp only [run, support_map, Set.mem_image] at hp
    obtain ⟨w, _, rfl⟩ := hp
    exact ⟨le_rfl, le_rfl, by rw [hpc4]⟩
  · intro fuel hfuel
    have hsplit : (fuel - 1) + 1 = fuel := Nat.sub_add_cancel hfuel
    conv_lhs => rw [← hsplit]
    rw [executeRandomized_rand64 hidx hpc hdec hx5]
    simp only [run, bind_map_left]
  · intro fuel hfuel _
    have hsplit : (fuel - 1) + 1 = fuel := Nat.sub_add_cancel hfuel
    conv_lhs => rw [← hsplit]
    rw [executeRandomized_rand64 hidx hpc hdec hx5]
    simp only [run, bind_map_left]

/-- Weaken step/cycle bounds and postcondition of a `RandSpec`. -/
theorem RandSpec.weaken {regions : MemoryRegions} {s : State} {S C S' C' : Nat}
    {α : Type} {comp : ProbComp α} {Post Post' : α → State → Prop}
    (h : RandSpec regions s S C comp Post)
    (hS : S ≤ S') (hC : C ≤ C')
    (hP : ∀ a sf, Post a sf → Post' a sf) :
    RandSpec regions s S' C' comp Post' := by
  obtain ⟨run, hfst, hsupp, hsupp_ex, hdist_ex⟩ := h.exists_run
  refine ⟨⟨run, hfst, fun p hp => ?_,
    fun fuel hfuel => hsupp_ex fuel (hS.trans hfuel),
    fun fuel hfuel _ => hdist_ex fuel (hS.trans hfuel)⟩⟩
  obtain ⟨hst, hcyc, hpP⟩ := hsupp p hp
  exact ⟨hst.trans hS, hcyc.trans hC, hP p.1 p.2.1 hpP⟩

/-- Map the abstract return value of a `RandSpec` along `f : α → β`. -/
theorem RandSpec.map {regions : MemoryRegions} {s : State} {S C : Nat}
    {α β : Type} {comp : ProbComp α} {Post : α → State → Prop}
    (h : RandSpec regions s S C comp Post) (f : α → β) :
    RandSpec regions s S C (f <$> comp) (fun b sf => ∃ a, f a = b ∧ Post a sf) := by
  obtain ⟨run, hfst, hsupp, hsupp_ex, hdist_ex⟩ := h.exists_run
  let run' : ProbComp (β × State × Nat × Nat) :=
    (fun p => (f p.1, p.2)) <$> run
  refine ⟨⟨run', ?_, ?_, ?_, ?_⟩⟩
  · intro _
    have h1 : (Prod.fst <$> run') = f <$> (Prod.fst <$> run) := by
      simp only [run', ← comp_map]; rfl
    have h2 : f <$> (Prod.fst <$> run) = (Prod.fst <$> run) >>= (pure ∘ f) := by
      rw [map_eq_bind_pure_comp]
    have h3 : f <$> comp = comp >>= (pure ∘ f) := by
      rw [map_eq_bind_pure_comp]
    rw [h1, h2, h3]
    exact evalDist_bind_congr_left_of_forall hfst (pure ∘ f)
  · intro q hq
    simp only [run', support_map, Set.mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    obtain ⟨hst, hcyc, hP⟩ := hsupp p hp
    exact ⟨hst, hcyc, p.1, rfl, hP⟩
  · intro fuel hfuel
    rw [hsupp_ex fuel hfuel]
    simp only [run', bind_map_left]
  · intro fuel hfuel _
    rw [hdist_ex fuel hfuel]
    simp only [run', bind_map_left]

/-- Sequential composition of two `RandSpec`s! -/
theorem RandSpec.bind {regions : MemoryRegions} {s : State} {S1 C1 S2 C2 : Nat}
    {α β : Type} {comp1 : ProbComp α} {comp2 : α → ProbComp β}
    {Post1 : α → State → Prop} {Post2 : α → β → State → Prop}
    (h1 : RandSpec regions s S1 C1 comp1 Post1)
    (h2 : ∀ a s1, Post1 a s1 → RandSpec regions s1 S2 C2 (comp2 a) (Post2 a)) :
    RandSpec regions s (S1 + S2) (C1 + C2) (comp1 >>= comp2) (fun b sf => ∃ a, Post2 a b sf) := by
  classical
  obtain ⟨run1, hfst1, hsupp1, hsupp_ex1, hdist_ex1⟩ := h1.exists_run
  have hrun2_ex : ∀ a s1, ∃ run2 : ProbComp (β × State × Nat × Nat),
      Post1 a s1 →
        (∀ [MeasurableSpace β], 𝒟[Prod.fst <$> run2] = 𝒟[comp2 a]) ∧
        (∀ q ∈ support run2, q.2.2.1 ≤ S2 ∧ q.2.2.2 ≤ C2 ∧ Post2 a q.1 q.2.1) ∧
        (∀ fuel, S2 ≤ fuel →
          support (executeRandomized image fuel s1 (some regions)) =
            support (do
              let q ← run2
              return (← executeRandomized image (fuel - q.2.2.1) q.2.1 (some regions)).charge q.2.2.2)) ∧
        (∀ fuel, S2 ≤ fuel → ∀ [MeasurableSpace Execution],
          𝒟[executeRandomized image fuel s1 (some regions)] =
            𝒟[do
              let q ← run2
              return (← executeRandomized image (fuel - q.2.2.1) q.2.1 (some regions)).charge q.2.2.2]) := by
    intro a s1
    by_cases hP : Post1 a s1
    · obtain ⟨r2, hr2⟩ := (h2 a s1 hP).exists_run
      exact ⟨r2, fun _ => hr2⟩
    · exact ⟨(fun b => (b, s1, 0, 0)) <$> comp2 a, fun h => absurd h hP⟩
  choose run2 hrun2 using hrun2_ex
  let run : ProbComp (β × State × Nat × Nat) := do
    let p ← run1
    let q ← run2 p.1 p.2.1
    return (q.1, q.2.1, p.2.2.1 + q.2.2.1, p.2.2.2 + q.2.2.2)
  refine ⟨⟨run, ?_, ?_, ?_, ?_⟩⟩
  · -- First marginal equals `comp1 >>= comp2`
    intro _
    have hmap : (Prod.fst <$> run) = (run1 >>= fun p => Prod.fst <$> run2 p.1 p.2.1) := by
      simp only [run, map_eq_bind_pure_comp, bind_assoc, pure_bind]; rfl
    rw [hmap]
    have hstep1 : 𝒟[run1 >>= fun p => Prod.fst <$> run2 p.1 p.2.1] =
        𝒟[run1 >>= fun p => comp2 p.1] :=
      evalDist_bind_congr_of_support run1 _ _ fun p hp =>
        (hrun2 p.1 p.2.1 (hsupp1 p hp).2.2).1
    rw [hstep1]
    have hstep2 : (run1 >>= fun p => comp2 p.1) = ((Prod.fst <$> run1) >>= comp2) := by
      rw [bind_map_left]
    rw [hstep2]
    exact evalDist_bind_congr_left_of_forall hfst1 comp2
  · -- Support invariant
    intro r hr
    simp only [run, support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hr
    obtain ⟨p, hp, q, hq, rfl⟩ := hr
    obtain ⟨hst1, hcyc1, hP1⟩ := hsupp1 p hp
    obtain ⟨hst2, hcyc2, hP2⟩ := (hrun2 p.1 p.2.1 hP1).2.1 q hq
    exact ⟨Nat.add_le_add hst1 hst2, Nat.add_le_add hcyc1 hcyc2, p.1, hP2⟩
  · -- Support factorization
    intro fuel hfuel
    have hfuel1 : S1 ≤ fuel := (Nat.le_add_right S1 S2).trans hfuel
    rw [hsupp_ex1 fuel hfuel1]
    simp only [run, bind_assoc, pure_bind]
    refine support_bind_congr_of_support run1 _ _ fun p hp => ?_
    obtain ⟨hst1, _, hP1⟩ := hsupp1 p hp
    have hfuel2 : S2 ≤ fuel - p.2.2.1 := by omega
    have h2s := (hrun2 p.1 p.2.1 hP1).2.2.1 (fuel - p.2.2.1) hfuel2
    have hmap_supp : ∀ (mx my : ProbComp Execution) (c : Nat),
        support mx = support my →
        support (do let r ← mx; pure (r.charge c)) = support (do let r ← my; pure (r.charge c)) := by
      intro mx my c hsm
      simp only [support_bind, hsm]
    rw [hmap_supp _ _ p.2.2.2 h2s]
    congr 1
    rw [bind_assoc]
    congr 1; funext q
    rw [bind_assoc, Nat.sub_add_eq]
    congr 1; funext r
    rw [pure_bind, Execution.charge_charge]
  · -- EvalDist factorization
    intro fuel hfuel _
    have hfuel1 : S1 ≤ fuel := (Nat.le_add_right S1 S2).trans hfuel
    rw [hdist_ex1 fuel hfuel1]
    simp only [run, bind_assoc, pure_bind]
    refine evalDist_bind_congr_of_support run1 _ _ fun p hp => ?_
    obtain ⟨hst1, _, hP1⟩ := hsupp1 p hp
    have hfuel2 : S2 ≤ fuel - p.2.2.1 := by omega
    have hchg := evalDist_bind_congr_left_of_forall
      ((hrun2 p.1 p.2.1 hP1).2.2.2 (fuel - p.2.2.1) hfuel2)
      (fun r : Execution => pure (r.charge p.2.2.2))
    rw [hchg]
    have hbind_eq :
        (do let q ← run2 p.1 p.2.1
            let r ← (do let __do_lift ← executeRandomized image (fuel - p.2.2.1 - q.2.2.1) q.2.1 (some regions)
                        pure (__do_lift.charge q.2.2.2))
            pure (r.charge p.2.2.2)) =
        (do let q ← run2 p.1 p.2.1
            let __do_lift ← executeRandomized image (fuel - (p.2.2.1 + q.2.2.1)) q.2.1 (some regions)
            pure (__do_lift.charge (p.2.2.2 + q.2.2.2))) := by
      simp only [bind_assoc, pure_bind]
      congr 1; funext q
      rw [Nat.sub_add_eq]
      congr 1; funext r
      simp only [Execution.charge_charge]
    simp only [bind_assoc, pure_bind] at hbind_eq ⊢
    exact congrArg (fun c => 𝒟[c]) hbind_eq

/-- Convenient deterministic-then-randomized composition. -/
theorem GuardedRunsLe.thenRand {regions : MemoryRegions} {s s1 : State} {S1 C1 S2 C2 : Nat}
    {α : Type} {comp : ProbComp α} {Post : α → State → Prop}
    (h1 : GuardedRunsLe regions s s1 S1 C1)
    (h2 : RandSpec regions s1 S2 C2 comp Post) :
    RandSpec regions s (S1 + S2) (C1 + C2) comp Post := by
  have hb := h1.toRandSpec.bind (fun _ st hst => by subst hst; exact h2)
  rw [pure_bind] at hb
  exact hb.weaken le_rfl le_rfl (fun _ _ ⟨_, h⟩ => h)

/-- Convenient randomized-then-deterministic composition. -/
theorem RandSpec.thenDet {regions : MemoryRegions} {s : State} {S1 C1 S2 C2 : Nat}
    {α : Type} {comp : ProbComp α} {Post1 Post2 : α → State → Prop}
    (h1 : RandSpec regions s S1 C1 comp Post1)
    (h2 : ∀ a s1, Post1 a s1 → ∃ sf, GuardedRunsLe regions s1 sf S2 C2 ∧ Post2 a sf) :
    RandSpec regions s (S1 + S2) (C1 + C2) comp Post2 := by
  have hb := h1.bind (fun a s1 hP1 => by
    obtain ⟨sf, hr, hP2⟩ := h2 a s1 hP1
    exact hr.toRandSpec.map (fun _ => a) |>.weaken le_rfl le_rfl (fun b st ⟨_, hb, hst⟩ => by
      subst hb; subst hst; exact hP2))
  have hcomp : (comp >>= fun a => (fun _ => a) <$> (pure () : ProbComp Unit)) = comp := by
    simp
  rw [hcomp] at hb
  exact hb.weaken le_rfl le_rfl (fun _ _ ⟨_, h⟩ => h)

/-- Final extraction at `HALT` (`x5 = 1, x10 = 0; ECALL`):
gives both all-paths `withinResources (C + 1)` AND probability transfer from `comp` to
`executeRandomized`! -/
theorem RandSpec.halt_success {regions : MemoryRegions} {s : State} {S C idx : Nat}
    {α : Type} {comp : ProbComp α} {Post : α → State → Prop}
    (h : RandSpec regions s S C comp Post)
    (hidx : idx < 2 ^ 40)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base .ECALL))
    (hhalt : ∀ a sf, Post a sf →
      sf.pc = BitVec.ofNat 64 (4096 + 4 * idx) ∧ sf.getReg .x5 = 1 ∧ sf.getReg .x10 = 0)
    (fuel : Nat) (hfuel : S + 1 ≤ fuel) :
    (∀ r ∈ support (executeRandomized image fuel s (some regions)),
      r.withinResources (C + 1)) ∧
    (∀ E : α → Prop,
      Pr{let a ← comp}[E a] ≤
        Pr{let r ← executeRandomized image fuel s (some regions)}[
          r.exit = .success ∧ ∃ a, E a ∧ Post a r.state]) := by
  obtain ⟨run, hfst, hsupp, hsupp_ex, hdist_ex⟩ := h.exists_run
  let finalComp : ProbComp Execution :=
    (fun p => ({ exit := .success, state := p.2.1, cycles := 1 } : Execution).charge p.2.2.2) <$> run
  have hsupp_eq : support (executeRandomized image fuel s (some regions)) = support finalComp := by
    rw [hsupp_ex fuel ((Nat.le_add_right S 1).trans hfuel)]
    simp only [finalComp, map_eq_bind_pure_comp]
    refine support_bind_congr_of_support run _ _ fun p hp => ?_
    obtain ⟨hst, _, hP⟩ := hsupp p hp
    obtain ⟨hpc, hx5, hx10⟩ := hhalt p.1 p.2.1 hP
    have hge1 : 1 ≤ fuel - p.2.2.1 := by omega
    have hsp : (fuel - p.2.2.1 - 1) + 1 = fuel - p.2.2.1 := Nat.sub_add_cancel hge1
    conv_lhs => rw [← hsp]
    rw [executeRandomized_halt_success hidx hpc hdec hx5 hx10, pure_bind]
    rfl
  have hdist_eq : ∀ [MeasurableSpace Execution],
      𝒟[executeRandomized image fuel s (some regions)] = 𝒟[finalComp] := by
    intro _
    rw [hdist_ex fuel ((Nat.le_add_right S 1).trans hfuel)]
    simp only [finalComp, map_eq_bind_pure_comp]
    refine evalDist_bind_congr_of_support run _ _ fun p hp => ?_
    obtain ⟨hst, _, hP⟩ := hsupp p hp
    obtain ⟨hpc, hx5, hx10⟩ := hhalt p.1 p.2.1 hP
    have hge1 : 1 ≤ fuel - p.2.2.1 := by omega
    have hsp : (fuel - p.2.2.1 - 1) + 1 = fuel - p.2.2.1 := Nat.sub_add_cancel hge1
    conv_lhs => rw [← hsp]
    rw [executeRandomized_halt_success hidx hpc hdec hx5 hx10, pure_bind]
    rfl
  constructor
  · intro r hr
    rw [hsupp_eq, support_map, Set.mem_image] at hr
    obtain ⟨p, hp, rfl⟩ := hr
    obtain ⟨_, hcyc, _⟩ := hsupp p hp
    exact ⟨Or.inl rfl, by simp only [Execution.charge]; omega⟩
  · intro E
    have hpr_eq : Pr{let r ← executeRandomized image fuel s (some regions)}[
          r.exit = .success ∧ ∃ a, E a ∧ Post a r.state] =
        Pr{let r ← finalComp}[r.exit = .success ∧ ∃ a, E a ∧ Post a r.state] := by
      let : MeasurableSpace Execution := ⊤
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, hdist_eq]
    have hcomp_eq : Pr{let a ← comp}[E a] = Pr{let p ← run}[E p.1] := by
      rw [← prEvent_map run Prod.fst E]
      let : MeasurableSpace α := ⊤
      rw [prEvent_eq_evalDist_of_discrete, prEvent_eq_evalDist_of_discrete, hfst]
    rw [hpr_eq, hcomp_eq, prEvent_map]
    refine prEvent_mono_of_support run _ _ fun p hp hEp => ?_
    obtain ⟨_, _, hP⟩ := hsupp p hp
    exact ⟨rfl, p.1, hEp, hP⟩

end HermiteSVP.Gen
