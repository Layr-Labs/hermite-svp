import Submission.Riscv.ExactSVPPhase1
import Submission.Math.CohnElkiesCerts

/-!
# Exact SVP Phase 2 Verification (`PC 543..679`) & End-to-End `dim-8` Theorem

Verifies:
1. `eval_leaf_spec` (`PC 644..679`, `≤ 820` cycles): evaluates `v = B x` in flat 64-bit signed
   arithmetic (overflow-free by `box_leaf_no_overflow`) and updates `best_ns` (`x25`) + `output`
   whenever `0 < ‖v‖² < best_ns`.
2. `svp_dfs_spec` (`PC 593..643`): structural induction on `lvl ∈ [0..k-2]`, proving exact
   optimality over all `x'` matching `x` above `lvl` and satisfying `InBoxUpTo muHat x' lvl`,
   with tight cycle bound `dfsCycles lvl`.
3. `init_ns_loop`, `init_rad_spec`, `top_loop_spec`, `svp_halt_spec` (`PC 543..592`).
4. Master theorem `exact_svp_run`: connects `lll_to_exact_svp` (`PC 0..180 → 497`) +
   (`k = 1` fast exit OR Phase 1 + Phase 2) + `box_contains_shortest` + `hermite_bound_of_shortest`
   (Cohn–Elkies `γ = 177 / 125 = 1.416`) to certify `RiscvDimensionSolvesWithin` for all
   `1 ≤ k ≤ p ≤ 8` within `114_000_000_000` cycles and `73,984` bits of space!
-/

namespace HermiteSVP.LLL.ExactSVP

open HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64
open HermiteSVP.LLL.Code HermiteSVP.LLL.RiscvCore HermiteSVP.LLL.Math
open HermiteSVP.LLL.BigInt HermiteSVP.LLL.Bareiss HermiteSVP.LLL.SVPBox
open HermiteSVP.LLL.Main HermiteSVP.LLL.CohnElkies
open scoped BigOperators

/-! ## 1. Arithmetic, Step-At, & Invariant Helpers -/

lemma step_LD_at {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 : Reg} {off : BitVec 12} {addr : Word}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.LD rd rs1 off)))
    (haddr : s.getReg rs1 + signExtend12 off = addr)
    (hbound : addr.toNat + 8 ≤ MEMORY_BYTES)
    (halign : addr.toNat % 8 = 0)
    (hperm : regions.permits image addr.toNat 8 false = true) :
    RunsLe regions s ((s.setReg rd (s.getMem addr)).setPC (pcAddr (idx + 1))) 1 := by
  rw [← haddr] at hbound halign hperm ⊢
  exact step_LD hidx hpc hdec hbound halign hperm

lemma step_SD_at {regions : MemoryRegions} {s : State} {idx : Nat} {rs1 rs2 : Reg} {off : BitVec 12} {addr : Word}
    (hidx : idx < 2 ^ 40) (hpc : s.pc = pcAddr idx)
    (hdec : (image.code[idx]?).bind decodeInstruction = some (.base (.SD rs1 rs2 off)))
    (haddr : s.getReg rs1 + signExtend12 off = addr)
    (hbound : addr.toNat + 8 ≤ MEMORY_BYTES)
    (halign : addr.toNat % 8 = 0)
    (hperm : regions.permits image addr.toNat 8 true = true) :
    RunsLe regions s ((s.setMem addr (s.getReg rs2)).setPC (pcAddr (idx + 1))) 1 := by
  rw [← haddr] at hbound halign hperm ⊢
  exact step_SD hidx hpc hdec hbound halign hperm

lemma squaredNorm_pos_of_ne_zero {k : Nat} {v : Vector k} (hne : v ≠ 0) :
    0 < squaredNorm v := by
  have hex : ∃ r : Fin k, v r ≠ 0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  rcases hex with ⟨r0, hr0⟩
  unfold squaredNorm
  have hterm : 0 < (v r0) ^ 2 := sq_pos_of_ne_zero hr0
  have hle : (v r0) ^ 2 ≤ ∑ r : Fin k, (v r) ^ 2 :=
    Finset.single_le_sum (fun r _ => sq_nonneg (v r)) (Finset.mem_univ r0)
  omega

lemma squaredNorm_nonneg {k : Nat} (v : Vector k) : 0 ≤ squaredNorm v := by
  unfold squaredNorm
  exact Finset.sum_nonneg (fun r _ => sq_nonneg (v r))

lemma squaredNorm_col0_lt {k : Nat} (hk0 : 0 < k) {B : Basis k}
    (hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41) :
    squaredNorm (fun r => B r ⟨0, hk0⟩) < 2 ^ 41 := by
  have hR : (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) < (2 : ℝ) ^ 41 := by
    have hc := hcol ⟨0, hk0⟩
    have heq : (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) = normSq (col B ⟨0, hk0⟩) := by
      unfold squaredNorm normSq dot col; push_cast
      apply Finset.sum_congr rfl; intro r _; ring
    rwa [heq]
  exact_mod_cast hR

lemma abs_lt_of_squaredNorm_lt {k : Nat} {v : Vector k} (h : squaredNorm v < 2 ^ 41) (r : Fin k) :
    |v r| < 2 ^ 21 := by
  have hsq : (v r) ^ 2 ≤ squaredNorm v :=
    Finset.single_le_sum (fun u _ => sq_nonneg (v u)) (Finset.mem_univ r)
  have hlt : |v r| ^ 2 < (2 ^ 21 : Int) ^ 2 := by rw [sq_abs]; omega
  nlinarith [abs_nonneg (v r)]

lemma radVal_nonneg (n : Nat) : 0 ≤ radVal n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]

lemma radVal_le_boxMax (n : Nat) : radVal n ≤ boxMax n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal, boxMax]

lemma radVal_le_11 (n : Nat) : radVal n ≤ 11 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]

lemma boxMax_le_129 (n : Nat) : boxMax n ≤ 129 := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [boxMax]

lemma bv_ofInt_neg (a : Int) :
    (0 : Word) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a)
  rw [bv_ofInt_sub, zero_sub]

/-- Read-only environment maintained throughout Phase 2 (`PC 571..679`). -/
structure Phase2Env {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (B : Basis k) (muHat : Nat → Nat → Int) (s : State) : Prop where
  hB : HoldsBasis s B
  hmu : HoldsMuHat s regions.scratch.1 k muHat
  hrad : ∀ j : Nat, j < 8 →
    s.getMem (BitVec.ofNat 64 (radAddr regions.scratch.1 j)) = BitVec.ofInt 64 (radVal j)
  hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1
  hs1 : s.getReg .x9 = BitVec.ofNat 64 k
  hs2 : s.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8)
  hs3 : s.getReg .x19 = BitVec.ofNat 64 regions.output.1
  hs10 : s.getReg .x26 = BitVec.ofInt 64 (2 ^ 23)

/-- Incumbent shortest nonzero lattice vector invariant maintained in `x25` and `output[0..k-1]`. -/
structure BestInv {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (B : Basis k) (s : State) (best_v : Vector k) : Prop where
  hne : best_v ≠ 0
  hlat : InLattice B best_v
  hle_col0 : squaredNorm best_v ≤ squaredNorm (fun r => B r ⟨0, env.hk0⟩)
  hs9 : s.getReg .x25 = BitVec.ofInt 64 (squaredNorm best_v)
  hout : ∀ r : Fin k,
    s.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (best_v r)

lemma BestInv.setPC {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {B : Basis k} {s : State} {best_v : Vector k} (h : BestInv env B s best_v) (pc : Word) :
    BestInv env B (s.setPC pc) best_v :=
  ⟨h.hne, h.hlat, h.hle_col0, h.hs9, h.hout⟩

/-- Memory framing for `eval_leaf`: touches only `output` and `cand_v` (`[sb+64, sb+128)`). -/
def MemEqOutsideLeaf {p k : Nat} {regions : MemoryRegions} (_env : ValidEnv p k regions)
    (s t : State) : Prop :=
  ∀ a : Word,
    (a.toNat < regions.output.1 ∨
      (regions.scratch.1 ≤ a.toNat ∧
        (a.toNat < regions.scratch.1 + 64 ∨ regions.scratch.1 + 128 ≤ a.toNat))) →
    t.getMem a = s.getMem a

lemma MemEqOutsideLeaf.refl {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions) (s : State) :
    MemEqOutsideLeaf env s s := fun _ _ => rfl

lemma MemEqOutsideLeaf.trans {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {s1 s2 s3 : State} (h1 : MemEqOutsideLeaf env s1 s2) (h2 : MemEqOutsideLeaf env s2 s3) :
    MemEqOutsideLeaf env s1 s3 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- Memory framing for `svp_dfs lvl`: touches only `output`, `x[0..lvl]`, `cand_v`, `frames[0..lvl]`. -/
def MemEqOutsideDfs {p k : Nat} {regions : MemoryRegions} (_env : ValidEnv p k regions)
    (lvl : Nat) (s t : State) : Prop :=
  ∀ a : Word,
    (a.toNat < regions.output.1 ∨
      (regions.scratch.1 + 8 * (lvl + 1) ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 64) ∨
      (regions.scratch.1 + 128 ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 192) ∨
      regions.scratch.1 + 192 + 32 * (lvl + 1) ≤ a.toNat) →
    t.getMem a = s.getMem a

lemma MemEqOutsideDfs.refl {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (lvl : Nat) (s : State) : MemEqOutsideDfs env lvl s s := fun _ _ => rfl

lemma MemEqOutsideDfs.trans {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {lvl : Nat} {s1 s2 s3 : State}
    (h1 : MemEqOutsideDfs env lvl s1 s2) (h2 : MemEqOutsideDfs env lvl s2 s3) :
    MemEqOutsideDfs env lvl s1 s3 := fun a ha => (h2 a ha).trans (h1 a ha)

lemma MemEqOutsideDfs.mono {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {lvl1 lvl2 : Nat} (hle : lvl1 ≤ lvl2) {s t : State}
    (h : MemEqOutsideDfs env lvl1 s t) : MemEqOutsideDfs env lvl2 s t := by
  intro a ha; apply h
  rcases ha with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ | h4
  · exact Or.inl h1
  · exact Or.inr (Or.inl ⟨by omega, h2b⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h3a, h3b⟩))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

lemma MemEqOutsideLeaf.toDfs {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {lvl : Nat} {s t : State} (h : MemEqOutsideLeaf env s t) : MemEqOutsideDfs env lvl s t := by
  intro a ha; apply h
  rcases ha with h1 | ⟨h2a, h2b⟩ | ⟨h3a, h3b⟩ | h4
  · exact Or.inl h1
  · exact Or.inr ⟨by omega, Or.inl h2b⟩
  · exact Or.inr ⟨by omega, Or.inr (by omega)⟩
  · exact Or.inr ⟨by omega, Or.inr (by omega)⟩

lemma phase2Env_of_memDfs {p k : Nat} {regions : MemoryRegions} {env : ValidEnv p k regions}
    {B : Basis k} {muHat : Nat → Nat → Int} {lvl : Nat} (hlvl : lvl < 7)
    {s t : State} (hpe : Phase2Env env B muHat s)
    (hmem : MemEqOutsideDfs env lvl s t)
    (hs0 : t.getReg .x8 = s.getReg .x8)
    (hs1 : t.getReg .x9 = s.getReg .x9)
    (hs2 : t.getReg .x18 = s.getReg .x18)
    (hs3 : t.getReg .x19 = s.getReg .x19)
    (hs10 : t.getReg .x26 = s.getReg .x26) :
    Phase2Env env B muHat t := by
  have hdisj := env.regions_disjoint
  have hsb := env.scratch_end_lt
  refine ⟨?_, ?_, ?_, hs0.trans hpe.hs0, hs1.trans hpe.hs1, hs2.trans hpe.hs2, hs3.trans hpe.hs3, hs10.trans hpe.hs10⟩
  · intro r c
    have hacc := env.b_access r.isLt c.isLt false
    have hidx : r.val * k + c.val < k * k := by
      have h1 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2 : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      omega
    rw [hmem _ (Or.inl (by unfold bAddr; rw [hacc.1]; omega))]
    exact hpe.hB r c
  · intro i j hji hik
    have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
    have hacc := env.scratch_access (off := 504 + 72 * triIdx i j)
      (muHat_in_scratch (by omega) hji).1 (muHat_in_scratch (by omega) hji).2 false
    have heq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (504 + 72 * triIdx i j) := by
      unfold muHatAddr; rw [mSlot_eq]; omega
    rw [hmem _ (Or.inr (Or.inr (Or.inr (by rw [heq, hacc.1]; omega))))]
    exact hpe.hmu i j hji hik
  · intro j hj
    have hacc := env.scratch_access (off := 128 + 8 * j) (by unfold SCRATCH_BYTES; omega) (by omega) false
    have heq : radAddr regions.scratch.1 j = regions.scratch.1 + (128 + 8 * j) := by
      unfold radAddr; omega
    rw [hmem _ (Or.inr (Or.inr (Or.inl (by rw [heq, hacc.1]; omega))))]
    exact hpe.hrad j hj

/-! ## 2. Leaf Evaluation (`PC 644..679`) -/

def ClobLeafEval : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x25]

private lemma leaf_j_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {x : Fin k → Int} (r : Fin k) :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      (∀ j : Fin k, s.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 j.val)) = BitVec.ofInt 64 (x j)) →
      s.pc = pcAddr 739 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r.val * k + (k - rem))) →
      s.getReg .x13 = BitVec.ofInt 64 (∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < k - rem), B r c * x c) →
      s.getReg .x14 = BitVec.ofNat 64 (k - rem) →
      s.getReg .x15 = BitVec.ofNat 64 (xAddr regions.scratch.1 (k - rem)) →
      ∃ t : State,
        RunsLe regions s t (10 * rem + 1) ∧
        t.pc = pcAddr 748 ∧
        RegsEqOutside [.x5, .x6, .x12, .x13, .x14, .x15] s t ∧
        MemEq s t ∧
        t.getReg .x12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * ((r.val + 1) * k)) ∧
        t.getReg .x13 = BitVec.ofInt 64 (mulVecInt B x r) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  intro rem
  induction rem with
  | zero =>
    intro _ s _ _ hpc hs1 hx12 hx13 hx14 _
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 748) (by decide) (by decide) hpc decode_739 (by decide)
      (by rw [hx14, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 748), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ => rfl, ?_, ?_⟩
    · simp only [getReg_setPC, hx12, Nat.sub_zero]
      exact congrArg (BitVec.ofNat 64) (by ring)
    · simp only [getReg_setPC, hx13, Nat.sub_zero]
      congr 1; unfold mulVecInt
      rw [Finset.filter_true_of_mem (fun c _ => c.isLt)]
  | succ rem' ih =>
    intro hrem s hB hx hpc hs1 hx12 hx13 hx14 hx15
    set c := k - (rem' + 1)
    have hck : c < k := by omega
    let cf : Fin k := ⟨c, hck⟩
    have hrc_lt : r.val * k + c < 64 := by
      have h1 : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
      have h2 : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
      have hk2 : k * k ≤ 64 := Nat.mul_le_mul hk8 hk8
      omega
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_739
      (by rw [hx14, hs1]; exact bge_lt_false (by omega) (by omega) hck)
    set s1 := s.setPC (pcAddr 740)
    have haccB := env.b_access r.isLt hck false
    have haddrB : s1.getReg .x12 + signExtend12 0 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r.val * k + c)) := by
      simp only [s1, getReg_setPC, hx12]
      exact addr_add_zero _ (by unfold DIMENSION_INPUT_BASE; omega)
    have h1 := step_LD_at (regions := regions) (s := s1) (by decide) rfl decode_740 haddrB haccB.2.1 haccB.2.2.1 haccB.2.2.2
    set s2 := (s1.setReg .x5 (s1.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r.val * k + c))))).setPC (pcAddr 741)
    have haccX := env.scratch_access (off := 8 * c) (by unfold SCRATCH_BYTES; omega) (by omega) false
    have haddrX : s2.getReg .x15 + signExtend12 0 = BitVec.ofNat 64 (regions.scratch.1 + 8 * c) := by
      simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx15]
      unfold xAddr; exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h2 := step_LD_at (regions := regions) (s := s2) (by decide) rfl decode_741 haddrX haccX.2.1 haccX.2.2.1 haccX.2.2.2
    set s3 := (s2.setReg .x6 (s2.getMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * c)))).setPC (pcAddr 742)
    have h3 := step_MUL (regions := regions) (s := s3) (by decide) rfl decode_742
    set s4 := (s3.setReg .x5 (s3.getReg .x5 * s3.getReg .x6)).setPC (pcAddr 743)
    have h4 := step_ADD (regions := regions) (s := s4) (by decide) rfl decode_743
    set s5 := (s4.setReg .x13 (s4.getReg .x13 + s4.getReg .x5)).setPC (pcAddr 744)
    have h5 := step_ADDI (regions := regions) (s := s5) (by decide) rfl decode_744
    set s6 := (s5.setReg .x12 (s5.getReg .x12 + signExtend12 8)).setPC (pcAddr 745)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_745
    set s7 := (s6.setReg .x15 (s6.getReg .x15 + signExtend12 8)).setPC (pcAddr 746)
    have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_746
    set s8 := (s7.setReg .x14 (s7.getReg .x14 + signExtend12 1)).setPC (pcAddr 747)
    have h8 := step_JAL (regions := regions) (s := s8) (target := 739) (by decide) (by decide) rfl decode_747 (by decide)
    set s9 := (s8.setReg .x0 (pcAddr 748)).setPC (pcAddr 739)
    have hs9_eq : s9 = s8.setPC (pcAddr 739) := rfl
    have hreg_step : RegsEqOutside [.x5, .x6, .x12, .x13, .x14, .x15] s s9 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
      have h6' : reg ≠ .x6 := fun h => hreg (by subst h; simp)
      have h12' : reg ≠ .x12 := fun h => hreg (by subst h; simp)
      have h13' : reg ≠ .x13 := fun h => hreg (by subst h; simp)
      have h14' : reg ≠ .x14 := fun h => hreg (by subst h; simp)
      have h15' : reg ≠ .x15 := fun h => hreg (by subst h; simp)
      simp only [hs9_eq, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ h14', getReg_setReg_ne _ _ h15', getReg_setReg_ne _ _ h12',
        getReg_setReg_ne _ _ h13', getReg_setReg_ne _ _ h5', getReg_setReg_ne _ _ h6']
    have hs9_x12 : s9.getReg .x12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r.val * k + (k - rem'))) := by
      simp only [hs9_eq, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx12]
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
          addr_add_imm (base := DIMENSION_INPUT_BASE + 8 + 8 * (r.val * k + c)) (off := 8)
            (by unfold DIMENSION_INPUT_BASE; omega) (by decide)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have hs9_x13 : s9.getReg .x13 = BitVec.ofInt 64 (∑ u ∈ Finset.univ.filter (fun u : Fin k => u.val < k - rem'), B r u * x u) := by
      simp only [hs9_eq, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
        getMem_setPC, getMem_setReg, hx13]
      have hBval : s.getMem (BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * (r.val * k + c))) = BitVec.ofInt 64 (B r cf) := by
        simpa [bAddr, cf] using hB r cf
      have hXval : s.getMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * c)) = BitVec.ofInt 64 (x cf) := by
        simpa [xAddr, cf] using hx cf
      rw [hBval, hXval, bv_ofInt_mul, bv_ofInt_add]
      congr 1
      have hfilt : Finset.univ.filter (fun u : Fin k => u.val < k - rem') =
          insert cf (Finset.univ.filter (fun u : Fin k => u.val < c)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, cf]
        omega
      rw [hfilt, Finset.sum_insert (by simp [cf]), add_comm]
    have hs9_x14 : s9.getReg .x14 = BitVec.ofNat 64 (k - rem') := by
      simp only [hs9_eq, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx14]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hs9_x15 : s9.getReg .x15 = BitVec.ofNat 64 (xAddr regions.scratch.1 (k - rem')) := by
      simp only [hs9_eq, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx15]
      unfold xAddr
      rw [show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl,
          addr_add_imm (base := regions.scratch.1 + 8 * c) (off := 8)
            (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hx12_t, hx13_t⟩ :=
      ih (by omega) s9 hB hx rfl (by rw [hreg_step .x9 (by decide), hs1]) hs9_x12 hs9_x13 hs9_x14 hs9_x15
    exact ⟨t, (((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans hrest).weaken (by omega),
      hpc_t, hreg_step.trans hreg_t, hmem_t, hx12_t, hx13_t⟩

private lemma leaf_r_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} {x : Fin k → Int} :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      HoldsBasis s B →
      (∀ j : Fin k, s.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 j.val)) = BitVec.ofInt 64 (x j)) →
      (∀ r : Fin k, r.val < k - rem →
        s.getMem (BitVec.ofNat 64 (candAddr regions.scratch.1 r.val)) = BitVec.ofInt 64 (mulVecInt B x r)) →
      s.pc = pcAddr 735 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x10 = BitVec.ofInt 64 (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < k - rem), (mulVecInt B x r) ^ 2) →
      s.getReg .x11 = BitVec.ofNat 64 (k - rem) →
      s.getReg .x12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * ((k - rem) * k)) →
      ∃ t : State,
        RunsLe regions s t (93 * rem + 1) ∧
        t.pc = pcAddr 755 ∧
        RegsEqOutside [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15] s t ∧
        MemEqOutside (regions.scratch.1 + 64) (regions.scratch.1 + 128) s t ∧
        (∀ r : Fin k, t.getMem (BitVec.ofNat 64 (candAddr regions.scratch.1 r.val)) = BitVec.ofInt 64 (mulVecInt B x r)) ∧
        t.getReg .x10 = BitVec.ofInt 64 (squaredNorm (mulVecInt B x)) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  have hdisj := env.regions_disjoint
  intro rem
  induction rem with
  | zero =>
    intro _ s _ _ hcand hpc _ hs1 hx10 hx11 _
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 755) (by decide) (by decide) hpc decode_735 (by decide)
      (by rw [hx11, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 755), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun r => hcand r (by have := r.isLt; omega), ?_⟩
    simp only [getReg_setPC, hx10, Nat.sub_zero]
    congr 1; unfold squaredNorm
    rw [Finset.filter_true_of_mem (fun r _ => r.isLt)]
  | succ rem' ih =>
    intro hrem s hB hx hcand hpc hs0 hs1 hx10 hx11 hx12
    set r := k - (rem' + 1)
    have hrk : r < k := by omega
    let rf : Fin k := ⟨r, hrk⟩
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_735
      (by rw [hx11, hs1]; exact bge_lt_false (by omega) (by omega) hrk)
    set s1 := s.setPC (pcAddr 736)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_736
    set s2 := (s1.setReg .x13 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 737)
    have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_737
    set s3 := (s2.setReg .x14 (s2.getReg .x0 + signExtend12 0)).setPC (pcAddr 738)
    have h3 := step_ADDI (regions := regions) (s := s3) (by decide) rfl decode_738
    set s4 := (s3.setReg .x15 (s3.getReg .x8 + signExtend12 0)).setPC (pcAddr 739)
    obtain ⟨s5, hjloop, hpc5, hreg5, hmem5, hx12_5, hx13_5⟩ :=
      leaf_j_loop env (B := B) (x := x) rf k le_rfl s4 hB hx rfl
        (by simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1])
        (by simp only [Nat.sub_self, Nat.add_zero, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx12]; rfl)
        (by simp only [Nat.sub_self, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
            have hempty : Finset.univ.filter (fun c : Fin k => c.val < 0) = ∅ := by ext c; simp
            rw [hempty, Finset.sum_empty]; decide)
        (by simp only [Nat.sub_self, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
        (by simp only [Nat.sub_self, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0]
            unfold xAddr; simp only [Nat.mul_zero, Nat.add_zero]
            exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega))
    have hs5_s0 : s5.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
      rw [hreg5 .x8 (by decide)]; simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
    have hs5_x10 : s5.getReg .x10 = s.getReg .x10 := by
      rw [hreg5 .x10 (by decide)]; simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
    have hs5_x11 : s5.getReg .x11 = BitVec.ofNat 64 r := by
      rw [hreg5 .x11 (by decide)]; simp only [s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx11]
    have h5 := step_SLLI (regions := regions) (s := s5) (by decide) hpc5 decode_748
    set s6 := (s5.setReg .x5 (s5.getReg .x11 <<< (3 : Nat))).setPC (pcAddr 749)
    have h6 := step_ADD (regions := regions) (s := s6) (by decide) rfl decode_749
    set s7 := (s6.setReg .x5 (s6.getReg .x8 + s6.getReg .x5)).setPC (pcAddr 750)
    have haccC := env.scratch_access (off := 64 + 8 * r) (by unfold SCRATCH_BYTES; omega) (by omega) true
    have haddrC : s7.getReg .x5 + signExtend12 64 = BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r)) := by
      simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_s0, hs5_x11]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
          show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl,
          addr_add_imm (base := regions.scratch.1 + 8 * r) (off := 64)
            (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h7 := step_SD_at (regions := regions) (s := s7) (by decide) rfl decode_750 haddrC haccC.2.1 haccC.2.2.1 haccC.2.2.2
    set s8 := (s7.setMem (BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r))) (s7.getReg .x13)).setPC (pcAddr 751)
    have h8 := step_MUL (regions := regions) (s := s8) (by decide) rfl decode_751
    set s9 := (s8.setReg .x6 (s8.getReg .x13 * s8.getReg .x13)).setPC (pcAddr 752)
    have h9 := step_ADD (regions := regions) (s := s9) (by decide) rfl decode_752
    set s10 := (s9.setReg .x10 (s9.getReg .x10 + s9.getReg .x6)).setPC (pcAddr 753)
    have h10 := step_ADDI (regions := regions) (s := s10) (by decide) rfl decode_753
    set s11 := (s10.setReg .x11 (s10.getReg .x11 + signExtend12 1)).setPC (pcAddr 754)
    have h11 := step_JAL (regions := regions) (s := s11) (target := 735) (by decide) (by decide) rfl decode_754 (by decide)
    set s12 := (s11.setReg .x0 (pcAddr 755)).setPC (pcAddr 735)
    have hs12_eq : s12 = s11.setPC (pcAddr 735) := rfl
    have hreg_step : RegsEqOutside [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15] s s12 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
      have h6' : reg ≠ .x6 := fun h => hreg (by subst h; simp)
      have h10' : reg ≠ .x10 := fun h => hreg (by subst h; simp)
      have h11' : reg ≠ .x11 := fun h => hreg (by subst h; simp)
      have h13' : reg ≠ .x13 := fun h => hreg (by subst h; simp)
      have h14' : reg ≠ .x14 := fun h => hreg (by subst h; simp)
      have h15' : reg ≠ .x15 := fun h => hreg (by subst h; simp)
      have hsub : reg ∉ [.x5, .x6, .x12, .x13, .x14, .x15] := by
        intro h; apply hreg; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
        rcases h with h | h | h | h | h | h <;> simp [h]
      simp only [hs12_eq, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
      rw [hreg5 reg hsub]
      simp only [s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ h15', getReg_setReg_ne _ _ h14', getReg_setReg_ne _ _ h13']
    have hmem_step : MemEqOutside (regions.scratch.1 + 64) (regions.scratch.1 + 128) s s12 := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r)) := by
        intro heq; rw [heq, haccC.1] at ha; omega
      simp only [hs12_eq, s11, s10, s9, s8, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ hne]
      exact (show s7.getMem a = s5.getMem a from rfl).trans (hmem5 a)
    have hB12 : HoldsBasis s12 B := by
      intro r' c'
      have hacc := env.b_access r'.isLt c'.isLt false
      have hidx : r'.val * k + c'.val < k * k := by
        have h1' : (r'.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
        have h2' : r'.val * k + k = (r'.val + 1) * k := by rw [Nat.succ_mul]
        omega
      rw [hmem_step _ (by unfold bAddr; rw [hacc.1]; omega)]
      exact hB r' c'
    have hx12_mem : ∀ j : Fin k, s12.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 j.val)) = BitVec.ofInt 64 (x j) := by
      intro j
      have hacc := env.scratch_access (off := 8 * j.val) (by unfold SCRATCH_BYTES; have := j.isLt; omega) (by omega) false
      rw [hmem_step _ (by unfold xAddr; rw [hacc.1]; have := j.isLt; omega)]
      exact hx j
    have hcand12 : ∀ r' : Fin k, r'.val < k - rem' →
        s12.getMem (BitVec.ofNat 64 (candAddr regions.scratch.1 r'.val)) = BitVec.ofInt 64 (mulVecInt B x r') := by
      intro r' hr'
      have hce : candAddr regions.scratch.1 r'.val = regions.scratch.1 + (64 + 8 * r'.val) := by
        unfold candAddr; omega
      simp only [hs12_eq, s11, s10, s9, s8, getMem_setPC, getMem_setReg, hce]
      by_cases heq : r'.val = r
      · have hre : r' = rf := Fin.ext heq; subst hre
        rw [getMem_setMem_self]
        simp only [s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx13_5]
      · have hacc' := env.scratch_access (off := 64 + 8 * r'.val) (by unfold SCRATCH_BYTES; have := r'.isLt; omega) (by omega) false
        have hne : BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r'.val)) ≠
            BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r)) := by
          apply word_ne_of_toNat_ne; rw [hacc'.1, haccC.1]; omega
        rw [getMem_setMem_ne _ _ hne]
        change s5.getMem _ = _; rw [hmem5 _]
        simpa [hce, s4, s3, s2, s1] using hcand r' (by omega)
    have hs12_x10 : s12.getReg .x10 = BitVec.ofInt 64 (∑ u ∈ Finset.univ.filter (fun u : Fin k => u.val < k - rem'), (mulVecInt B x u) ^ 2) := by
      simp only [hs12_eq, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
        hs5_x10, hx10, hx13_5]
      rw [bv_ofInt_mul, bv_ofInt_add]
      congr 1
      have hfilt : Finset.univ.filter (fun u : Fin k => u.val < k - rem') =
          insert rf (Finset.univ.filter (fun u : Fin k => u.val < r)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rf]
        omega
      rw [hfilt, Finset.sum_insert (by simp [rf]), sq, add_comm]
    have hs12_x11 : s12.getReg .x11 = BitVec.ofNat 64 (k - rem') := by
      simp only [hs12_eq, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_x11]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hs12_x12 : s12.getReg .x12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * ((k - rem') * k)) := by
      simp only [hs12_eq, s11, s10, s9, s8, s7, s6, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx12_5]
      exact congrArg (BitVec.ofNat 64) (by congr 2; congr 1; dsimp [rf]; omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hcand_t, hx10_t⟩ :=
      ih (by omega) s12 hB12 hx12_mem hcand12 rfl
        (by rw [hreg_step .x8 (by decide), hs0]) (by rw [hreg_step .x9 (by decide), hs1])
        hs12_x10 hs12_x11 hs12_x12
    have hruns_body := ((((((((((h0.trans h1).trans h2).trans h3).trans hjloop).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11
    refine ⟨t, (hruns_body.trans hrest).weaken ?_, hpc_t, hreg_step.trans hreg_t, hmem_step.trans hmem_t, hcand_t, hx10_t⟩
    omega

private lemma leaf_cp_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {v : Vector k} :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      (∀ r : Fin k, s.getMem (BitVec.ofNat 64 (candAddr regions.scratch.1 r.val)) = BitVec.ofInt 64 (v r)) →
      (∀ r : Fin k, r.val < k - rem →
        s.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (v r)) →
      s.pc = pcAddr 759 →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x11 = BitVec.ofNat 64 (k - rem) →
      s.getReg .x19 = BitVec.ofNat 64 regions.output.1 →
      ∃ t : State,
        RunsLe regions s t (8 * rem + 1) ∧
        t.pc = pcAddr 767 ∧
        RegsEqOutside [.x5, .x6, .x7, .x11] s t ∧
        MemEqOutside regions.output.1 (regions.output.1 + 8 * k) s t ∧
        (∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (v r)) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  have hdisj := env.regions_disjoint
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hout hpc _ hs1 hx11 _
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 767) (by decide) (by decide) hpc decode_759 (by decide)
      (by rw [hx11, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    exact ⟨s.setPC (pcAddr 767), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun r => hout r (by have := r.isLt; omega)⟩
  | succ rem' ih =>
    intro hrem s hcand hout hpc hs0 hs1 hx11 hs3
    set r := k - (rem' + 1)
    have hrk : r < k := by omega
    let rf : Fin k := ⟨r, hrk⟩
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_759
      (by rw [hx11, hs1]; exact bge_lt_false (by omega) (by omega) hrk)
    set s1 := s.setPC (pcAddr 760)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_760
    set s2 := (s1.setReg .x5 (s1.getReg .x11 <<< (3 : Nat))).setPC (pcAddr 761)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_761
    set s3 := (s2.setReg .x6 (s2.getReg .x8 + s2.getReg .x5)).setPC (pcAddr 762)
    have haccC := env.scratch_access (off := 64 + 8 * r) (by unfold SCRATCH_BYTES; omega) (by omega) false
    have haddrC : s3.getReg .x6 + signExtend12 64 = BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r)) := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs0, hx11]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
          show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl,
          addr_add_imm (base := regions.scratch.1 + 8 * r) (off := 64)
            (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h3 := step_LD_at (regions := regions) (s := s3) (by decide) rfl decode_762 haddrC haccC.2.1 haccC.2.2.1 haccC.2.2.2
    set s4 := (s3.setReg .x7 (s3.getMem (BitVec.ofNat 64 (regions.scratch.1 + (64 + 8 * r))))).setPC (pcAddr 763)
    have h4 := step_ADD (regions := regions) (s := s4) (by decide) rfl decode_763
    set s5 := (s4.setReg .x6 (s4.getReg .x19 + s4.getReg .x5)).setPC (pcAddr 764)
    have haccO := env.out_access hrk true
    have haddrO : s5.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
      simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3, hx11]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
      exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h5 := step_SD_at (regions := regions) (s := s5) (by decide) rfl decode_764 haddrO haccO.2.1 haccO.2.2.1 haccO.2.2.2
    set s6 := (s5.setMem (BitVec.ofNat 64 (regions.output.1 + 8 * r)) (s5.getReg .x7)).setPC (pcAddr 765)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_765
    set s7 := (s6.setReg .x11 (s6.getReg .x11 + signExtend12 1)).setPC (pcAddr 766)
    have h7 := step_JAL (regions := regions) (s := s7) (target := 759) (by decide) (by decide) rfl decode_766 (by decide)
    set s8 := (s7.setReg .x0 (pcAddr 767)).setPC (pcAddr 759)
    have hs8_eq : s8 = s7.setPC (pcAddr 759) := rfl
    have hreg_step : RegsEqOutside [.x5, .x6, .x7, .x11] s s8 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
      have h6' : reg ≠ .x6 := fun h => hreg (by subst h; simp)
      have h7' : reg ≠ .x7 := fun h => hreg (by subst h; simp)
      have h11' : reg ≠ .x11 := fun h => hreg (by subst h; simp)
      simp only [hs8_eq, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem,
        getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h7', getReg_setReg_ne _ _ h5']
    have hmem_step : MemEqOutside regions.output.1 (regions.output.1 + 8 * k) s s8 := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
        intro heq; rw [heq, haccO.1] at ha; omega
      simp only [hs8_eq, s7, s6, getMem_setPC, getMem_setReg]
      exact getMem_setMem_ne _ _ hne
    have hcand8 : ∀ r' : Fin k, s8.getMem (BitVec.ofNat 64 (candAddr regions.scratch.1 r'.val)) = BitVec.ofInt 64 (v r') := by
      intro r'
      have hacc' := env.scratch_access (off := 64 + 8 * r'.val) (by unfold SCRATCH_BYTES; have := r'.isLt; omega) (by omega) false
      have hce : candAddr regions.scratch.1 r'.val = regions.scratch.1 + (64 + 8 * r'.val) := by unfold candAddr; omega
      rw [hmem_step _ (by rw [hce, hacc'.1]; omega)]
      exact hcand r'
    have hout8 : ∀ r' : Fin k, r'.val < k - rem' →
        s8.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r'.val)) = BitVec.ofInt 64 (v r') := by
      intro r' hr'
      simp only [hs8_eq, s7, s6, getMem_setPC, getMem_setReg]
      by_cases heq : r'.val = r
      · have hre : r' = rf := Fin.ext heq; subst hre
        rw [getMem_setMem_self]
        simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
          getMem_setPC, getMem_setReg]
        simpa [candAddr, Nat.add_assoc, rf] using hcand rf
      · have hacc' := env.out_access r'.isLt false
        have hne : BitVec.ofNat 64 (regions.output.1 + 8 * r'.val) ≠ BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
          apply word_ne_of_toNat_ne; rw [hacc'.1, haccO.1]; omega
        rw [getMem_setMem_ne _ _ hne]
        exact hout r' (by omega)
    have hs8_x11 : s8.getReg .x11 = BitVec.ofNat 64 (k - rem') := by
      simp only [hs8_eq, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx11]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hout_t⟩ :=
      ih (by omega) s8 hcand8 hout8 rfl
        (by rw [hreg_step .x8 (by decide), hs0]) (by rw [hreg_step .x9 (by decide), hs1])
        hs8_x11 (by rw [hreg_step .x19 (by decide), hs3])
    exact ⟨t, ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans hrest).weaken (by omega),
      hpc_t, hreg_step.trans hreg_t, hmem_step.trans hmem_t, hout_t⟩

/-- Full specification of `eval_leaf` (`PC 644..679`, `≤ 820` cycles). -/
private lemma eval_leaf_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41)
    {muHat : Nat → Nat → Int} {x : Fin k → Int} (hx_bd : ∀ j : Fin k, |x j| ≤ boxMax j.val)
    {best_v : Vector k} {retIdx : Nat} (hret : retIdx < 2 ^ 40) {s : State}
    (hpe : Phase2Env env B muHat s) (hbest : BestInv env B s best_v)
    (hx_mem : ∀ j : Fin k, s.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 j.val)) = BitVec.ofInt 64 (x j))
    (hpc : s.pc = pcAddr 732) (hret_reg : s.getReg .x27 = pcAddr retIdx) :
    ∃ (t : State) (best_v' : Vector k),
      RunsLe regions s t 820 ∧
      t.pc = pcAddr retIdx ∧
      RegsEqOutside ClobLeafEval s t ∧
      MemEqOutsideLeaf env s t ∧
      BestInv env B t best_v' ∧
      squaredNorm best_v' ≤ squaredNorm best_v ∧
      (mulVecInt B x ≠ 0 → squaredNorm best_v' ≤ squaredNorm (mulVecInt B x)) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hdisj := env.regions_disjoint
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_732
  set s1 := (s.setReg .x10 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 733)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_733
  set s2 := (s1.setReg .x11 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 734)
  have h2 := step_ADDI (regions := regions) (s := s2) (by decide) rfl decode_734
  set s3 := (s2.setReg .x12 (s2.getReg .x18 + signExtend12 0)).setPC (pcAddr 735)
  have hs3_x12 : s3.getReg .x12 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8 + 8 * ((k - k) * k)) := by
    simp only [Nat.sub_self, Nat.zero_mul, Nat.mul_zero, Nat.add_zero, s3, s2, s1,
      getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hpe.hs2]
    exact addr_add_zero _ (by unfold DIMENSION_INPUT_BASE; omega)
  obtain ⟨s4, hrloop, hpc4, hreg4, hmem4, hcand4, hx10_4⟩ :=
    leaf_r_loop env (B := B) (x := x) k le_rfl s3 hpe.hB hx_mem (fun _ h => by omega) rfl
      (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0])
      (by simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs1])
      (by simp only [Nat.sub_self, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
          have hempty : Finset.univ.filter (fun r : Fin k => r.val < 0) = ∅ := by ext r; simp
          rw [hempty, Finset.sum_empty]; decide)
      (by simp only [Nat.sub_self, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
      hs3_x12
  have hreg_s4 : RegsEqOutside ClobLeafEval s s4 := by
    intro reg hreg
    have h10' : reg ≠ .x10 := fun h => hreg (by subst h; decide)
    have h11' : reg ≠ .x11 := fun h => hreg (by subst h; decide)
    have h12' : reg ≠ .x12 := fun h => hreg (by subst h; decide)
    have hsub : reg ∉ [.x5, .x6, .x10, .x11, .x12, .x13, .x14, .x15] := fun h => hreg (by revert h; cases reg <;> decide)
    rw [hreg4 reg hsub]
    simp only [s3, s2, s1, getReg_setPC, getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h10']
  have hmem_s4 : MemEqOutsideLeaf env s s4 := fun a ha =>
    hmem4 a (by rcases ha with h1 | ⟨h2a, h2b | h2c⟩ <;> omega)
  have hbest_ns_lt : squaredNorm best_v < 2 ^ 63 :=
    lt_of_le_of_lt hbest.hle_col0 (lt_trans (squaredNorm_col0_lt env.hk0 hcol) (by decide))
  have hbest_ns_abs : |squaredNorm best_v| < 2 ^ 63 := by
    rw [abs_of_pos (squaredNorm_pos_of_ne_zero hbest.hne)]; exact hbest_ns_lt
  have hcand_ns_lt : squaredNorm (mulVecInt B x) < 2 ^ 63 := (box_leaf_no_overflow hk8 hcol hx_bd).2.2.2
  have hcand_ns_nn : 0 ≤ squaredNorm (mulVecInt B x) := squaredNorm_nonneg _
  have hcand_ns_abs : |squaredNorm (mulVecInt B x)| < 2 ^ 63 := by
    rw [abs_of_nonneg hcand_ns_nn]; exact hcand_ns_lt
  have hs4_x25 : s4.getReg .x25 = BitVec.ofInt 64 (squaredNorm best_v) := by
    rw [hreg4 .x25 (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hbest.hs9]
  have hs4_x27 : s4.getReg .x27 = pcAddr retIdx := by
    rw [hreg_s4 .x27 (by decide), hret_reg]
  have hout4 : ∀ r : Fin k, s4.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (best_v r) := by
    intro r
    have hacc := env.out_access r.isLt false
    rw [hmem4 _ (by rw [hacc.1]; have := r.isLt; omega)]
    exact hbest.hout r
  by_cases hzero : mulVecInt B x = 0
  · have hns0 : squaredNorm (mulVecInt B x) = 0 := by rw [hzero]; unfold squaredNorm; simp
    have h3 := step_BGE_taken (regions := regions) (s := s4) (target := 767) (by decide) (by decide) hpc4 decode_755 (by decide)
      (by rw [getReg_x0, hx10_4, hns0]; decide)
    set s5 := s4.setPC (pcAddr 767)
    have h4 := step_JALR_ret (regions := regions) (s := s5) (retIdx := retIdx) (by decide) hret rfl decode_767 hs4_x27
    refine ⟨s5.setPC (pcAddr retIdx), best_v,
      (((((h0.trans h1).trans h2).trans hrloop).trans h3).trans h4).weaken (by omega),
      rfl, hreg_s4, hmem_s4, ⟨hbest.hne, hbest.hlat, hbest.hle_col0, hs4_x25, hout4⟩, le_rfl,
      fun hne => absurd hzero hne⟩
  · have hns_pos : 0 < squaredNorm (mulVecInt B x) := squaredNorm_pos_of_ne_zero hzero
    have h3 := step_BGE_notTaken (regions := regions) (s := s4) (by decide) hpc4 decode_755
      (by rw [getReg_x0, hx10_4]
          change BitVec.slt (BitVec.ofInt 64 0) (BitVec.ofInt 64 (squaredNorm (mulVecInt B x))) = true
          exact blt_ofInt_true (by norm_num) hcand_ns_abs hns_pos)
    set s5 := s4.setPC (pcAddr 756)
    by_cases hlt : squaredNorm (mulVecInt B x) < squaredNorm best_v
    · have h4 := step_BGE_notTaken (regions := regions) (s := s5) (by decide) rfl decode_756
        (by change BitVec.slt (s4.getReg .x10) (s4.getReg .x25) = true
            rw [hx10_4, hs4_x25]; exact blt_ofInt_true hcand_ns_abs hbest_ns_abs hlt)
      set s6 := s5.setPC (pcAddr 757)
      have h5 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_757
      set s7 := (s6.setReg .x25 (s6.getReg .x10 + signExtend12 0)).setPC (pcAddr 758)
      have h6 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_758
      set s8 := (s7.setReg .x11 (s7.getReg .x0 + signExtend12 0)).setPC (pcAddr 759)
      obtain ⟨s9, hcploop, hpc9, hreg9, hmem9, hout9⟩ :=
        leaf_cp_loop env (v := mulVecInt B x) k le_rfl s8 hcand4 (fun _ h => by omega) rfl
          (by simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg_s4 .x8 (by decide), hpe.hs0])
          (by simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg_s4 .x9 (by decide), hpe.hs1])
          (by simp only [Nat.sub_self, s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
          (by simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; rw [hreg_s4 .x19 (by decide), hpe.hs3])
      have hs9_x27 : s9.getReg .x27 = pcAddr retIdx := by
        rw [hreg9 .x27 (by decide)]
        simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs4_x27]
      have h7 := step_JALR_ret (regions := regions) (s := s9) (retIdx := retIdx) (by decide) hret hpc9 decode_767 hs9_x27
      have hreg_all : RegsEqOutside ClobLeafEval s (s9.setPC (pcAddr retIdx)) := by
        intro reg hreg
        have h11' : reg ≠ .x11 := fun h => hreg (by subst h; decide)
        have h25' : reg ≠ .x25 := fun h => hreg (by subst h; decide)
        have hsub : reg ∉ [.x5, .x6, .x7, .x11] := fun h => hreg (by revert h; cases reg <;> decide)
        simp only [getReg_setPC]; rw [hreg9 reg hsub]
        simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_ne _ _ h11', getReg_setReg_ne _ _ h25']
        exact hreg_s4 reg hreg
      have hmem_all : MemEqOutsideLeaf env s (s9.setPC (pcAddr retIdx)) := by
        intro a ha
        have h9_4 : s9.getMem a = s4.getMem a :=
          hmem9 a (by rcases ha with h1 | ⟨h2a, _⟩ <;> omega)
        exact h9_4.trans (hmem_s4 a ha)
      have hs9_x25 : s9.getReg .x25 = BitVec.ofInt 64 (squaredNorm (mulVecInt B x)) := by
        rw [hreg9 .x25 (by decide)]
        simp only [s8, s7, s6, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx10_4]
        have h0' : signExtend12 (0 : BitVec 12) = (0#64 : Word) := rfl
        rw [h0', BitVec.add_zero]
      have hruns := (((((((((h0.trans h1).trans h2).trans hrloop).trans h3).trans h4).trans h5).trans h6).trans hcploop).trans h7)
      refine ⟨s9.setPC (pcAddr retIdx), mulVecInt B x, hruns.weaken (by omega), rfl, hreg_all, hmem_all,
        ⟨hzero, ⟨x, fun r => rfl⟩, le_trans (le_of_lt hlt) hbest.hle_col0, hs9_x25, hout9⟩,
        le_of_lt hlt, fun _ => le_rfl⟩
    · have hge : squaredNorm best_v ≤ squaredNorm (mulVecInt B x) := by omega
      have h4 := step_BGE_taken (regions := regions) (s := s5) (target := 767) (by decide) (by decide) rfl decode_756 (by decide)
        (by change BitVec.slt (s4.getReg .x10) (s4.getReg .x25) = false
            rw [hx10_4, hs4_x25]; exact blt_ofInt_false hcand_ns_abs hbest_ns_abs hge)
      set s6 := s5.setPC (pcAddr 767)
      have h5 := step_JALR_ret (regions := regions) (s := s6) (retIdx := retIdx) (by decide) hret rfl decode_767 hs4_x27
      refine ⟨s6.setPC (pcAddr retIdx), best_v,
        ((((((h0.trans h1).trans h2).trans hrloop).trans h3).trans h4).trans h5).weaken (by omega),
        rfl, hreg_s4, hmem_s4, ⟨hbest.hne, hbest.hlat, hbest.hle_col0, hs4_x25, hout4⟩, le_rfl,
        fun _ => hge⟩

/-! ## 3. Recursive Exact SVP DFS (`PC 593..643`) -/

def dfsCycles : Nat → Nat
  | 0 => 2700
  | l + 1 => (2 * (radVal (l + 1)).toNat + 1) * (dfsCycles l + 22) + 200

private lemma dfs_s_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {muHat : Nat → Nat → Int} {x : Fin k → Int} {lvl : Nat} (hlvl : lvl < k) :
    ∀ (rem : Nat), rem ≤ k - (lvl + 1) → ∀ (s : State),
      HoldsMuHat s regions.scratch.1 k muHat →
      (∀ i : Fin k, lvl < i.val →
        s.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x i)) →
      s.pc = pcAddr 683 →
      s.getReg .x12 = BitVec.ofInt 64 (∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val ∧ i.val < k - rem),
        muHat i.val lvl * x i) →
      s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x20 = BitVec.ofNat 64 lvl →
      s.getReg .x13 = BitVec.ofNat 64 (k - rem) →
      ∃ t : State,
        RunsLe regions s t (25 * rem + 1) ∧
        t.pc = pcAddr 696 ∧
        RegsEqOutside [.x5, .x6, .x7, .x10, .x12, .x13, .x28] s t ∧
        MemEq s t ∧
        t.getReg .x12 = BitVec.ofInt 64 (sSum muHat x lvl) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  intro rem
  induction rem with
  | zero =>
    intro _ s _ _ hpc hx12 _ hs1 _ hx13
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 696) (by decide) (by decide) hpc decode_683 (by decide)
      (by rw [hx13, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 696), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
    simp only [getReg_setPC, hx12, Nat.sub_zero]
    congr 1; unfold sSum
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨fun h => h.1, fun h => ⟨h, i.isLt⟩⟩
  | succ rem' ih =>
    intro hrem s hmu hx hpc hx12 hs0 hs1 hx20 hx13
    set i := k - (rem' + 1)
    have hik : i < k := by omega
    have hli : lvl < i := by omega
    let ifin : Fin k := ⟨i, hik⟩
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_683
      (by rw [hx13, hs1]; exact bge_lt_false (by omega) (by omega) hik)
    set s1 := s.setPC (pcAddr 684)
    obtain ⟨s5, hmaddr, hpc5, hreg5, hmem5, hx10_5⟩ :=
      step_call_m_addr env (s := s1) (pc0 := 684) (i := i) (j := lvl) (rd := .x10) (ri := .x13) (rj := .x20)
        (by decide) (by omega) (by omega) (by decide) (by decide) rfl
        decode_684 decode_685 decode_686 decode_687 (by decide)
        (by simp only [s1, getReg_setPC, hs0]) (by simp only [s1, getReg_setPC, hx13]) (by simp only [s1, getReg_setPC, hx20])
    have hs5_x8 : s5.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
      rw [hreg5 .x8 (by decide)]; simp only [s1, getReg_setPC, hs0]
    have hs5_x13 : s5.getReg .x13 = BitVec.ofNat 64 i := by
      rw [hreg5 .x13 (by decide)]; simp only [s1, getReg_setPC, hx13]
    have hs5_x12 : s5.getReg .x12 = s.getReg .x12 := by
      rw [hreg5 .x12 (by decide)]; simp only [s1, getReg_setPC]
    have haccMu := env.scratch_access (off := 504 + 72 * triIdx i lvl)
      (muHat_in_scratch (by omega) hli).1 (muHat_in_scratch (by omega) hli).2 false
    have haddrMu : s5.getReg .x10 + signExtend12 0 = BitVec.ofNat 64 (regions.scratch.1 + (504 + 72 * triIdx i lvl)) := by
      have htri := Bareiss.triIdx_lt_36 (show i < 8 by omega) hli.le
      rw [hx10_5, mSlot_eq, Nat.add_assoc]
      exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h5 := step_LD_at (regions := regions) (s := s5) (by decide) hpc5 decode_688 haddrMu haccMu.2.1 haccMu.2.2.1 haccMu.2.2.2
    set s6 := (s5.setReg .x5 (s5.getMem (BitVec.ofNat 64 (regions.scratch.1 + (504 + 72 * triIdx i lvl))))).setPC (pcAddr 689)
    have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_689
    set s7 := (s6.setReg .x6 (s6.getReg .x13 <<< (3 : Nat))).setPC (pcAddr 690)
    have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_690
    set s8 := (s7.setReg .x6 (s7.getReg .x8 + s7.getReg .x6)).setPC (pcAddr 691)
    have haccX := env.scratch_access (off := 8 * i) (by unfold SCRATCH_BYTES; omega) (by omega) false
    have haddrX : s8.getReg .x6 + signExtend12 0 = BitVec.ofNat 64 (regions.scratch.1 + 8 * i) := by
      simp only [s8, s7, s6, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_x8, hs5_x13]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
      exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h8 := step_LD_at (regions := regions) (s := s8) (by decide) rfl decode_691 haddrX haccX.2.1 haccX.2.2.1 haccX.2.2.2
    set s9 := (s8.setReg .x6 (s8.getMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * i)))).setPC (pcAddr 692)
    have h9 := step_MUL (regions := regions) (s := s9) (by decide) rfl decode_692
    set s10 := (s9.setReg .x5 (s9.getReg .x5 * s9.getReg .x6)).setPC (pcAddr 693)
    have h10 := step_ADD (regions := regions) (s := s10) (by decide) rfl decode_693
    set s11 := (s10.setReg .x12 (s10.getReg .x12 + s10.getReg .x5)).setPC (pcAddr 694)
    have h11 := step_ADDI (regions := regions) (s := s11) (by decide) rfl decode_694
    set s12 := (s11.setReg .x13 (s11.getReg .x13 + signExtend12 1)).setPC (pcAddr 695)
    have h12 := step_JAL (regions := regions) (s := s12) (target := 683) (by decide) (by decide) rfl decode_695 (by decide)
    set s13 := (s12.setReg .x0 (pcAddr 696)).setPC (pcAddr 683)
    have hs13_eq : s13 = s12.setPC (pcAddr 683) := rfl
    have hreg_step : RegsEqOutside [.x5, .x6, .x7, .x10, .x12, .x13, .x28] s s13 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
      have h6' : reg ≠ .x6 := fun h => hreg (by subst h; simp)
      have h12' : reg ≠ .x12 := fun h => hreg (by subst h; simp)
      have h13' : reg ≠ .x13 := fun h => hreg (by subst h; simp)
      have hsub : reg ∉ [.x5, .x6, .x7, .x28, .x10] := fun h => hreg (by revert h; cases reg <;> decide)
      simp only [hs13_eq, s12, s11, s10, s9, s8, s7, s6, getReg_setPC,
        getReg_setReg_ne _ _ h13', getReg_setReg_ne _ _ h12', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
      exact (hreg5 reg hsub).trans rfl
    have hmem_step : MemEq s s13 := fun a => by
      have h1' : s13.getMem a = s5.getMem a := rfl
      exact h1'.trans (hmem5 a)
    have hs13_x12 : s13.getReg .x12 = BitVec.ofInt 64 (∑ u ∈ Finset.univ.filter (fun u : Fin k => lvl < u.val ∧ u.val < k - rem'),
        muHat u.val lvl * x u) := by
      simp only [hs13_eq, s12, s11, s10, s9, s8, s7, s6, getReg_setPC,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getMem_setPC, getMem_setReg, hs5_x12, hx12]
      have hMuVal : s5.getMem (BitVec.ofNat 64 (regions.scratch.1 + (504 + 72 * triIdx i lvl))) = BitVec.ofInt 64 (muHat i lvl) := by
        rw [hmem5 _]
        simpa [s1, muHatAddr, mSlot_eq, Nat.add_assoc] using hmu i lvl hli hik
      have hXVal : s5.getMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * i)) = BitVec.ofInt 64 (x ifin) := by
        rw [hmem5 _]
        simpa [s1, xAddr, ifin] using hx ifin hli
      rw [hMuVal, hXVal, bv_ofInt_mul, bv_ofInt_add]
      congr 1
      have hfilt : Finset.univ.filter (fun u : Fin k => lvl < u.val ∧ u.val < k - rem') =
          insert ifin (Finset.univ.filter (fun u : Fin k => lvl < u.val ∧ u.val < i)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, ifin]
        omega
      rw [hfilt, Finset.sum_insert (by simp [ifin]), add_comm]
    have hs13_x13 : s13.getReg .x13 = BitVec.ofNat 64 (k - rem') := by
      simp only [hs13_eq, s12, s11, s10, s9, s8, s7, s6, getReg_setPC,
        getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs5_x13]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hx12_t⟩ :=
      ih (by omega) s13 (fun ii jj hjj hii => (hmem_step _).trans (hmu ii jj hjj hii))
        (fun ii hii => (hmem_step _).trans (hx ii hii)) rfl hs13_x12
        (by rw [hreg_step .x8 (by decide), hs0]) (by rw [hreg_step .x9 (by decide), hs1])
        (by rw [hreg_step .x20 (by decide), hx20]) hs13_x13
    have hruns_body := (((((((((h0.trans hmaddr).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11).trans h12)
    exact ⟨t, (hruns_body.trans hrest).weaken (by omega), hpc_t, hreg_step.trans hreg_t, fun a => (hmem_t a).trans (hmem_step a), hx12_t⟩

def ClobDfs : List Reg := [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x21, .x22, .x25, .x27, .x28]

private lemma dfs_leaf_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41)
    {muHat : Nat → Nat → Int} {x : Fin k → Int}
    (hx_tail_bd : ∀ i : Fin k, 0 < i.val → |x i| ≤ boxMax i.val)
    {hi : Int} (hhi_bd : |hi| ≤ 50) :
    ∀ (rem : Nat) (cur : Int), cur + (rem : Int) = hi + 1 → -50 ≤ cur →
    ∀ (s : State) (best_v : Vector k),
      Phase2Env env B muHat s →
      BestInv env B s best_v →
      (∀ i : Fin k, 0 < i.val → s.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x i)) →
      s.pc = pcAddr 705 →
      s.getReg .x21 = BitVec.ofInt 64 cur →
      s.getReg .x22 = BitVec.ofInt 64 hi →
      ∃ (t : State) (best_v' : Vector k),
        RunsLe regions s t (825 * rem + 1) ∧
        t.pc = pcAddr 731 ∧
        RegsEqOutside ClobDfs s t ∧
        MemEqOutsideDfs env 0 s t ∧
        BestInv env B t best_v' ∧
        squaredNorm best_v' ≤ squaredNorm best_v ∧
        (∀ val : Int, cur ≤ val → val ≤ hi →
          mulVecInt B (fun j => if j.val = 0 then val else x j) ≠ 0 →
          squaredNorm best_v' ≤ squaredNorm (mulVecInt B (fun j => if j.val = 0 then val else x j))) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  intro rem
  induction rem with
  | zero =>
    intro cur hcur hcur_lo s best_v _ hbest _ hpc hx21 hx22
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 731) (by decide) (by decide) hpc decode_705 (by decide)
      (by rw [hx22, hx21]; exact blt_ofInt_true (by have := abs_le.mp hhi_bd; rw [abs_lt]; omega)
            (by have := abs_le.mp hhi_bd; rw [abs_lt]; omega) (by omega))
    exact ⟨s.setPC (pcAddr 731), best_v, h0.weaken (by omega), rfl, fun _ _ => rfl,
      MemEqOutsideDfs.refl env 0 s, hbest.setPC _, le_rfl, fun _ h1 h2 _ => by omega⟩
  | succ rem' ih =>
    intro cur hcur hcur_lo s best_v hpe hbest hx_mem hpc hx21 hx22
    have hcur_le_hi : cur ≤ hi := by omega
    have hcur_le50 : |cur| ≤ 50 := by
      have := abs_le.mp hhi_bd; rw [abs_le]; omega
    have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_705
      (by rw [hx22, hx21]; exact blt_ofInt_false (by have := abs_le.mp hhi_bd; rw [abs_lt]; omega)
            (by have := abs_le.mp hcur_le50; rw [abs_lt]; omega) hcur_le_hi)
    set s1 := s.setPC (pcAddr 706)
    have haccX0 := env.scratch_access (off := 0) (by unfold SCRATCH_BYTES; omega) (by decide) true
    have haddrX0 : s1.getReg .x8 + signExtend12 0 = BitVec.ofNat 64 (regions.scratch.1 + 0) := by
      simp only [s1, getReg_setPC, hpe.hs0, Nat.add_zero]
      exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h1 := step_SD_at (regions := regions) (s := s1) (by decide) rfl decode_706 haddrX0 haccX0.2.1 haccX0.2.2.1 haccX0.2.2.2
    set s2 := (s1.setMem (BitVec.ofNat 64 (regions.scratch.1 + 0)) (s1.getReg .x21)).setPC (pcAddr 707)
    have h2 := step_JAL (regions := regions) (s := s2) (target := 732) (by decide) (by decide) rfl decode_707 (by decide)
    set s3 := (s2.setReg .x27 (pcAddr 708)).setPC (pcAddr 732)
    have hmem_s3 : MemEqOutsideDfs env 0 s s3 := by
      intro a ha
      have hne : a ≠ BitVec.ofNat 64 (regions.scratch.1 + 0) := by
        intro heq; rw [heq, haccX0.1] at ha
        have hdisj := env.regions_disjoint
        rcases ha with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩ | h4 <;> omega
      simp only [s3, s2, s1, getMem_setPC, getMem_setReg]
      exact getMem_setMem_ne _ _ hne
    have hpe3 : Phase2Env env B muHat s3 :=
      phase2Env_of_memDfs (lvl := 0) (by decide) hpe hmem_s3
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false])
        (by simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false])
    have hbest3 : BestInv env B s3 best_v := by
      refine ⟨hbest.hne, hbest.hlat, hbest.hle_col0, ?_, ?_⟩
      · simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hbest.hs9]
      · intro r
        have haccO := env.out_access r.isLt false
        have hdisj := env.regions_disjoint
        have hne : BitVec.ofNat 64 (regions.output.1 + 8 * r.val) ≠ BitVec.ofNat 64 (regions.scratch.1 + 0) := by
          apply word_ne_of_toNat_ne; rw [haccO.1, haccX0.1]; have := r.isLt; omega
        simp only [s3, s2, s1, getMem_setPC, getMem_setReg]
        rw [getMem_setMem_ne _ _ hne]; exact hbest.hout r
    let x_cur : Fin k → Int := fun j => if j.val = 0 then cur else x j
    have hx_cur_bd : ∀ j : Fin k, |x_cur j| ≤ boxMax j.val := by
      intro j; dsimp only [x_cur]; split
      · rename_i hj0; rw [hj0]; simpa [boxMax] using hcur_le50
      · rename_i hj0; exact hx_tail_bd j (by omega)
    have hx_cur_mem : ∀ j : Fin k, s3.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 j.val)) = BitVec.ofInt 64 (x_cur j) := by
      intro j; dsimp only [x_cur]
      simp only [s3, s2, s1, getMem_setPC, getMem_setReg]
      split
      · rename_i hj0
        have heq : xAddr regions.scratch.1 j.val = regions.scratch.1 + 0 := by unfold xAddr; omega
        rw [heq, getMem_setMem_self]; exact hx21
      · rename_i hj0
        have haccJ := env.scratch_access (off := 8 * j.val) (by unfold SCRATCH_BYTES; have := j.isLt; omega) (by omega) false
        have hne : BitVec.ofNat 64 (xAddr regions.scratch.1 j.val) ≠ BitVec.ofNat 64 (regions.scratch.1 + 0) := by
          apply word_ne_of_toNat_ne; unfold xAddr; rw [haccJ.1, haccX0.1]; omega
        rw [getMem_setMem_ne _ _ hne]; exact hx_mem j (by omega)
    obtain ⟨s4, best1, hleaf, hpc4, hreg4, hmem4, hbest4, hle1, hopt1⟩ :=
      eval_leaf_spec env hcol hx_cur_bd (retIdx := 708) (by decide) hpe3 hbest3 hx_cur_mem rfl
        (by simp only [s3, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true])
    have h4 := step_ADDI (regions := regions) (s := s4) (by decide) hpc4 decode_708
    set s5 := (s4.setReg .x21 (s4.getReg .x21 + signExtend12 1)).setPC (pcAddr 709)
    have h5 := step_JAL (regions := regions) (s := s5) (target := 705) (by decide) (by decide) rfl decode_709 (by decide)
    set s6 := (s5.setReg .x0 (pcAddr 710)).setPC (pcAddr 705)
    have hs6_eq : s6 = s5.setPC (pcAddr 705) := rfl
    have hreg_step : RegsEqOutside ClobDfs s s6 := by
      intro reg hreg
      have h21' : reg ≠ .x21 := fun h => hreg (by subst h; decide)
      have h27' : reg ≠ .x27 := fun h => hreg (by subst h; decide)
      have hsub : reg ∉ ClobLeafEval := fun h => hreg (by revert h; cases reg <;> decide)
      simp only [hs6_eq, s5, getReg_setPC, getReg_setReg_ne _ _ h21']
      rw [hreg4 reg hsub]
      simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ h27']
    have hmem_step : MemEqOutsideDfs env 0 s s6 := hmem_s3.trans hmem4.toDfs
    have hpe6 : Phase2Env env B muHat s6 :=
      phase2Env_of_memDfs (lvl := 0) (by decide) hpe hmem_step
        (hreg_step .x8 (by decide)) (hreg_step .x9 (by decide))
        (hreg_step .x18 (by decide)) (hreg_step .x19 (by decide)) (hreg_step .x26 (by decide))
    have hbest6 : BestInv env B s6 best1 :=
      ⟨hbest4.hne, hbest4.hlat, hbest4.hle_col0,
       by simp only [hs6_eq, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hbest4.hs9],
       hbest4.hout⟩
    have hx6 : ∀ i : Fin k, 0 < i.val → s6.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x i) := by
      intro i hi
      have haccI := env.scratch_access (off := 8 * i.val) (by unfold SCRATCH_BYTES; have := i.isLt; omega) (by omega) false
      rw [hmem_step _ (Or.inr (Or.inl (by unfold xAddr; rw [haccI.1]; have := i.isLt; omega)))]
      exact hx_mem i hi
    have hs6_x21 : s6.getReg .x21 = BitVec.ofInt 64 (cur + 1) := by
      have hs4_x21 : s4.getReg .x21 = BitVec.ofInt 64 cur := by
        rw [hreg4 .x21 (by decide)]
        simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx21]
      simp only [hs6_eq, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs4_x21]
      exact bv_ofInt_add_one cur
    have hs6_x22 : s6.getReg .x22 = BitVec.ofInt 64 hi := by
      simp only [hs6_eq, s5, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
      rw [hreg4 .x22 (by decide)]
      simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx22]
    obtain ⟨t, best2, hrest, hpc_t, hreg_t, hmem_t, hbest_t, hle2, hopt2⟩ :=
      ih (cur + 1) (by omega) (by omega) s6 best1 hpe6 hbest6 hx6 rfl hs6_x21 hs6_x22
    refine ⟨t, best2, ((((((h0.trans h1).trans h2).trans hleaf).trans h4).trans h5).trans hrest).weaken (by omega),
      hpc_t, hreg_step.trans hreg_t, hmem_step.trans hmem_t, hbest_t, le_trans hle2 hle1, ?_⟩
    intro val hlo hhi hne
    by_cases heq : val = cur
    · subst heq; exact le_trans hle2 (hopt1 hne)
    · exact hopt2 val (by omega) hhi hne

set_option maxHeartbeats 800000 in
/-- Full recursive Exact SVP DFS theorem (`PC 593..643`) by induction on `lvl`. -/
private lemma svp_dfs_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {B : Basis k} (hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41)
    {muHat : Nat → Nat → Int} (hmu_valid : ValidMuHat k muHat) :
    ∀ (lvl : Nat), lvl + 1 < k →
    ∀ (x : Fin k → Int),
      (∀ i : Fin k, lvl < i.val → |x i| ≤ boxMax i.val) →
    ∀ (retIdx : Nat), retIdx < 2 ^ 40 →
    ∀ (s : State) (best_v : Vector k),
      Phase2Env env B muHat s →
      BestInv env B s best_v →
      (∀ i : Fin k, lvl < i.val →
        s.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x i)) →
      s.pc = pcAddr 681 →
      s.getReg .x1 = pcAddr retIdx →
      s.getReg .x20 = BitVec.ofNat 64 lvl →
      ∃ (t : State) (best_v' : Vector k),
        RunsLe regions s t (dfsCycles lvl) ∧
        t.pc = pcAddr retIdx ∧
        RegsEqOutside ClobDfs s t ∧
        MemEqOutsideDfs env lvl s t ∧
        BestInv env B t best_v' ∧
        squaredNorm best_v' ≤ squaredNorm best_v ∧
        (∀ x' : Fin k → Int,
          (∀ i : Fin k, lvl < i.val → x' i = x i) →
          InBoxUpTo muHat x' lvl →
          mulVecInt B x' ≠ 0 →
          squaredNorm best_v' ≤ squaredNorm (mulVecInt B x')) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  have hdisj := env.regions_disjoint
  intro lvl
  induction lvl with
  | zero =>
    intro hlvl x hx_tail_bd retIdx hret s best_v hpe hbest hx_mem hpc hra hx20
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_681
    set s1 := (s.setReg .x12 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 682)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_682
    set s2 := (s1.setReg .x13 (s1.getReg .x20 + signExtend12 1)).setPC (pcAddr 683)
    obtain ⟨s3, hsloop, hpc3, hreg3, hmem3, hx12_3⟩ :=
      dfs_s_loop env (muHat := muHat) (x := x) (lvl := 0) (by omega) (k - 1) le_rfl s2 hpe.hmu hx_mem rfl
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
            have hempty : Finset.univ.filter (fun i : Fin k => 0 < i.val ∧ i.val < k - (k - 1)) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]; decide)
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs1])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx20])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx20]
            rw [bv_add_one (by decide)]; exact congrArg (BitVec.ofNat 64) (by omega))
    have hstep_bd := box_coord_step hk8 hmu_valid (x := x) (lvl := 0) (by omega) hx_tail_bd
    have hs3_x26 : s3.getReg .x26 = BitVec.ofInt 64 (2 ^ 23) := by
      rw [hreg3 .x26 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs10]
    have hs3_x8 : s3.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
      rw [hreg3 .x8 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0]
    have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 0 := by
      rw [hreg3 .x20 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx20]
    have h3 := step_ADD (regions := regions) (s := s3) (by decide) hpc3 decode_696
    set s4 := (s3.setReg .x12 (s3.getReg .x12 + s3.getReg .x26)).setPC (pcAddr 697)
    have h4 := step_SRAI (regions := regions) (s := s4) (by decide) rfl decode_697
    set s5 := (s4.setReg .x12 (BitVec.sshiftRight (s4.getReg .x12) (24 : Nat))).setPC (pcAddr 698)
    have h5 := step_SUB (regions := regions) (s := s5) (by decide) rfl decode_698
    set s6 := (s5.setReg .x12 (s5.getReg .x0 - s5.getReg .x12)).setPC (pcAddr 699)
    have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_699
    set s7 := (s6.setReg .x5 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 700)
    have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_700
    set s8 := (s7.setReg .x5 (s7.getReg .x8 + s7.getReg .x5)).setPC (pcAddr 701)
    have haccR := env.scratch_access (off := 128 + 8 * 0) (by unfold SCRATCH_BYTES; omega) (by decide) false
    have haddrR : s8.getReg .x5 + signExtend12 128 = BitVec.ofNat 64 (regions.scratch.1 + (128 + 8 * 0)) := by
      simp only [s8, s7, s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3_x8, hs3_x20]
      rw [bv_shl3_small (by decide), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
          show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl,
          addr_add_imm (base := regions.scratch.1 + 8 * 0) (off := 128)
            (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
    have h8 := step_LD_at (regions := regions) (s := s8) (by decide) rfl decode_701 haddrR haccR.2.1 haccR.2.2.1 haccR.2.2.2
    set s9 := (s8.setReg .x5 (s8.getMem (BitVec.ofNat 64 (regions.scratch.1 + (128 + 8 * 0))))).setPC (pcAddr 702)
    have h9 := step_SUB (regions := regions) (s := s9) (by decide) rfl decode_702
    set s10 := (s9.setReg .x21 (s9.getReg .x12 - s9.getReg .x5)).setPC (pcAddr 703)
    have h10 := step_ADD (regions := regions) (s := s10) (by decide) rfl decode_703
    set s11 := (s10.setReg .x22 (s10.getReg .x12 + s10.getReg .x5)).setPC (pcAddr 704)
    have h11 := step_BNE_notTaken (regions := regions) (s := s11) (by decide) rfl decode_704
      (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x20, getReg_x0]; rfl)
    set s12 := s11.setPC (pcAddr 705)
    have hreg_pre : RegsEqOutside ClobDfs s s12 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
      have h12' : reg ≠ .x12 := fun h => hreg (by subst h; decide)
      have h13' : reg ≠ .x13 := fun h => hreg (by subst h; decide)
      have h21' : reg ≠ .x21 := fun h => hreg (by subst h; decide)
      have h22' : reg ≠ .x22 := fun h => hreg (by subst h; decide)
      have hsub : reg ∉ [.x5, .x6, .x7, .x10, .x12, .x13, .x28] := fun h => hreg (by revert h; cases reg <;> decide)
      simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, getReg_setPC,
        getReg_setReg_ne _ _ h22', getReg_setReg_ne _ _ h21', getReg_setReg_ne _ _ h5', getReg_setReg_ne _ _ h12']
      rw [hreg3 reg hsub]
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h13', getReg_setReg_ne _ _ h12']
    have hmem_pre : MemEq s s12 := fun a => (hmem3 a).trans rfl
    have hs6_x12 : s6.getReg .x12 = BitVec.ofInt 64 (centerInt muHat x 0) := by
      simp only [s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0, hx12_3, hs3_x26]
      rw [bv_ofInt_add, bv_srai24_ofInt (by have := abs_lt.mp hstep_bd.1; rw [abs_lt]; omega), bv_ofInt_neg]
      rfl
    have hs9_x5 : s9.getReg .x5 = BitVec.ofInt 64 (radVal 0) := by
      simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      change s3.getMem _ = _; rw [hmem3 _]
      simpa [radAddr, s2, s1] using hpe.hrad 0 (by decide)
    have hs12_x21 : s12.getReg .x21 = BitVec.ofInt 64 (centerInt muHat x 0 - radVal 0) := by
      simp only [s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have hx12_9 : s9.getReg .x12 = BitVec.ofInt 64 (centerInt muHat x 0) := by
        simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x12]
      rw [hx12_9, hs9_x5, bv_ofInt_sub]
    have hs12_x22 : s12.getReg .x22 = BitVec.ofInt 64 (centerInt muHat x 0 + radVal 0) := by
      simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have hx12_10 : s10.getReg .x12 = BitVec.ofInt 64 (centerInt muHat x 0) := by
        simp only [s10, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x12]
      have hx5_10 : s10.getReg .x5 = BitVec.ofInt 64 (radVal 0) := by
        simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x5]
      rw [hx12_10, hx5_10, bv_ofInt_add]
    have hpe12 : Phase2Env env B muHat s12 :=
      phase2Env_of_memDfs (lvl := 0) (by decide) hpe (fun a _ => hmem_pre a)
        (hreg_pre .x8 (by decide)) (hreg_pre .x9 (by decide))
        (hreg_pre .x18 (by decide)) (hreg_pre .x19 (by decide)) (hreg_pre .x26 (by decide))
    have hbest12 : BestInv env B s12 best_v :=
      ⟨hbest.hne, hbest.hlat, hbest.hle_col0,
       by simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
          rw [hreg3 .x25 (by decide)]
          simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hbest.hs9],
       fun r => (hmem_pre _).trans (hbest.hout r)⟩
    have hc_bd := hstep_bd.2
    simp only [boxMax, radVal] at hc_bd
    have hhi_bd : |centerInt muHat x 0 + radVal 0| ≤ 50 := by
      have := abs_le.mp (show |centerInt muHat x 0| ≤ 49 by omega)
      simp only [radVal]; rw [abs_le]; omega
    have hlo_ge : -50 ≤ centerInt muHat x 0 - radVal 0 := by
      have := abs_le.mp (show |centerInt muHat x 0| ≤ 49 by omega)
      simp only [radVal]; omega
    obtain ⟨s13, best', hlloop, hpc13, hreg13, hmem13, hbest13, hle', hopt'⟩ :=
      dfs_leaf_loop env hcol hx_tail_bd hhi_bd 3 (centerInt muHat x 0 - radVal 0)
        (by simp [radVal]; omega) hlo_ge s12 best_v hpe12 hbest12
        (fun i hi => (hmem_pre _).trans (hx_mem i hi)) rfl hs12_x21 hs12_x22
    have hs13_ra : s13.getReg .x1 = pcAddr retIdx := by
      rw [hreg13 .x1 (by decide), hreg_pre .x1 (by decide), hra]
    have h13 := step_JALR_ret (regions := regions) (s := s13) (retIdx := retIdx) (by decide) hret hpc13 decode_731 hs13_ra
    have hruns_pre := (((((((((((h0.trans h1).trans hsloop).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11)
    refine ⟨s13.setPC (pcAddr retIdx), best', ((hruns_pre.trans hlloop).trans h13).weaken (by unfold dfsCycles; omega),
      rfl, hreg_pre.trans hreg13, MemEqOutsideDfs.trans (fun a _ => hmem_pre a) hmem13, hbest13.setPC _, hle', ?_⟩
    intro x' hx'_tail hx'_box hne'
    have h0_lt : 0 < k := env.hk0
    have hbox0 := hx'_box ⟨0, h0_lt⟩ le_rfl
    have hne_top : (0 : Nat) ≠ k - 1 := by omega
    simp only [hne_top, ite_false] at hbox0
    have hc_eq : centerInt muHat x' 0 = centerInt muHat x 0 := by
      unfold centerInt sSum; congr 3
      apply Finset.sum_congr rfl; intro i hi
      rw [hx'_tail i (Finset.mem_filter.mp hi).2]
    rw [hc_eq] at hbox0
    have hx'_eq : x' = fun j : Fin k => if j.val = 0 then x' ⟨0, h0_lt⟩ else x j := by
      funext j; split
      · rename_i hj0; exact congrArg x' (Fin.ext hj0)
      · rename_i hj0; exact hx'_tail j (by omega)
    rw [hx'_eq] at hne' ⊢
    exact hopt' (x' ⟨0, h0_lt⟩) hbox0.1 hbox0.2 hne'
  | succ lvl' ih =>
    intro hlvl x hx_tail_bd retIdx hret s best_v hpe hbest hx_mem hpc hra hx20
    set lvl := lvl' + 1
    -- Inner loop for dfs_rec_loop (`PC 622..643`) at level `lvl = lvl' + 1`
    have hrec_loop : ∀ (hi : Int), |hi| ≤ boxMax lvl →
        ∀ (rem : Nat) (cur : Int), cur + (rem : Int) = hi + 1 → -(boxMax lvl) ≤ cur →
        ∀ (sr : State) (bv : Vector k),
          Phase2Env env B muHat sr →
          BestInv env B sr bv →
          (∀ i : Fin k, lvl < i.val → sr.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x i)) →
          sr.pc = pcAddr 710 →
          sr.getReg .x1 = pcAddr retIdx →
          sr.getReg .x20 = BitVec.ofNat 64 lvl →
          sr.getReg .x21 = BitVec.ofInt 64 cur →
          sr.getReg .x22 = BitVec.ofInt 64 hi →
          ∃ (tr : State) (bv' : Vector k),
            RunsLe regions sr tr ((dfsCycles lvl' + 22) * rem + 1) ∧
            tr.pc = pcAddr 731 ∧
            RegsEqOutside ClobDfs sr tr ∧
            MemEqOutsideDfs env lvl sr tr ∧
            BestInv env B tr bv' ∧
            squaredNorm bv' ≤ squaredNorm bv ∧
            (∀ x' : Fin k → Int,
              (∀ i : Fin k, lvl < i.val → x' i = x i) →
              cur ≤ x' ⟨lvl, by omega⟩ → x' ⟨lvl, by omega⟩ ≤ hi →
              InBoxUpTo muHat x' lvl' →
              mulVecInt B x' ≠ 0 →
              squaredNorm bv' ≤ squaredNorm (mulVecInt B x')) := by
      intro hi hhi_bd rem
      induction rem with
      | zero =>
        intro cur hcur hcur_lo sr bv _ hbv _ hpcr _ _ hx21r hx22r
        have hbm := boxMax_le_129 lvl
        have h0 := step_BLT_taken (regions := regions) (s := sr) (target := 731) (by decide) (by decide) hpcr decode_710 (by decide)
          (by rw [hx22r, hx21r]; exact blt_ofInt_true (by have := abs_le.mp hhi_bd; rw [abs_lt]; omega)
                (by have := abs_le.mp hhi_bd; rw [abs_lt]; omega) (by omega))
        exact ⟨sr.setPC (pcAddr 731), bv, h0.weaken (by omega), rfl, fun _ _ => rfl,
          MemEqOutsideDfs.refl env lvl sr, hbv.setPC _, le_rfl, fun x' _ h1 h2 _ _ => by omega⟩
      | succ rem' ih_r =>
        intro cur hcur hcur_lo sr bv hper hbv hxr hpcr hrar hx20r hx21r hx22r
        have hbm := boxMax_le_129 lvl
        have hcur_le_hi : cur ≤ hi := by omega
        have hcur_bm : |cur| ≤ boxMax lvl := by
          have := abs_le.mp hhi_bd; rw [abs_le]; omega
        have h0 := step_BLT_notTaken (regions := regions) (s := sr) (by decide) hpcr decode_710
          (by rw [hx22r, hx21r]; exact blt_ofInt_false (by have := abs_le.mp hhi_bd; rw [abs_lt]; omega)
                (by have := abs_le.mp hcur_bm; rw [abs_lt]; omega) hcur_le_hi)
        set r1 := sr.setPC (pcAddr 711)
        have h1 := step_SLLI (regions := regions) (s := r1) (by decide) rfl decode_711
        set r2 := (r1.setReg .x5 (r1.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 712)
        have h2 := step_ADD (regions := regions) (s := r2) (by decide) rfl decode_712
        set r3 := (r2.setReg .x5 (r2.getReg .x8 + r2.getReg .x5)).setPC (pcAddr 713)
        have haccXl := env.scratch_access (off := 8 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) true
        have haddrXl : r3.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (regions.scratch.1 + 8 * lvl) := by
          simp only [r3, r2, r1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hper.hs0, hx20r]
          rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
          exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
        have h3 := step_SD_at (regions := regions) (s := r3) (by decide) rfl decode_713 haddrXl haccXl.2.1 haccXl.2.2.1 haccXl.2.2.2
        set r4 := (r3.setMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * lvl)) (r3.getReg .x21)).setPC (pcAddr 714)
        have h4 := step_SLLI (regions := regions) (s := r4) (by decide) rfl decode_714
        set r5 := (r4.setReg .x5 (r4.getReg .x20 <<< (5 : Nat))).setPC (pcAddr 715)
        have h5 := step_ADD (regions := regions) (s := r5) (by decide) rfl decode_715
        set r6 := (r5.setReg .x5 (r5.getReg .x8 + r5.getReg .x5)).setPC (pcAddr 716)
        have hr6_x5 : r6.getReg .x5 = BitVec.ofNat 64 (regions.scratch.1 + 32 * lvl) := by
          simp only [r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hper.hs0, hx20r]
          rw [bv_shl5_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
        have haccF0 := env.scratch_access (off := 192 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) true
        have haccF1 := env.scratch_access (off := 200 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) true
        have haccF2 := env.scratch_access (off := 208 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) true
        have haccF3 := env.scratch_access (off := 216 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) true
        have haddrF : ∀ (off : Nat) (h12 : off < 2048),
            r6.getReg .x5 + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (regions.scratch.1 + (off + 32 * lvl)) := by
          intro off h12; rw [hr6_x5, addr_add_imm (base := regions.scratch.1 + 32 * lvl) (off := off)
            (by unfold SCRATCH_BYTES at hsb; omega) h12]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have haddrF0 : r6.getReg .x5 + signExtend12 192 = BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl)) :=
          haddrF 192 (by decide)
        have h6 := step_SD_at (regions := regions) (s := r6) (by decide) rfl decode_716 haddrF0 haccF0.2.1 haccF0.2.2.1 haccF0.2.2.2
        set r7 := (r6.setMem (BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl))) (r6.getReg .x1)).setPC (pcAddr 717)
        have haddrF1 : r7.getReg .x5 + signExtend12 200 = BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl)) :=
          haddrF 200 (by decide)
        have h7 := step_SD_at (regions := regions) (s := r7) (by decide) rfl decode_717 haddrF1 haccF1.2.1 haccF1.2.2.1 haccF1.2.2.2
        set r8 := (r7.setMem (BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl))) (r7.getReg .x20)).setPC (pcAddr 718)
        have haddrF2 : r8.getReg .x5 + signExtend12 208 = BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl)) :=
          haddrF 208 (by decide)
        have h8 := step_SD_at (regions := regions) (s := r8) (by decide) rfl decode_718 haddrF2 haccF2.2.1 haccF2.2.2.1 haccF2.2.2.2
        set r9 := (r8.setMem (BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl))) (r8.getReg .x21)).setPC (pcAddr 719)
        have haddrF3 : r9.getReg .x5 + signExtend12 216 = BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl)) :=
          haddrF 216 (by decide)
        have h9 := step_SD_at (regions := regions) (s := r9) (by decide) rfl decode_719 haddrF3 haccF3.2.1 haccF3.2.2.1 haccF3.2.2.2
        set r10 := (r9.setMem (BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl))) (r9.getReg .x22)).setPC (pcAddr 720)
        have h10 := step_ADDI (regions := regions) (s := r10) (by decide) rfl decode_720
        set r11 := (r10.setReg .x20 (r10.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 721)
        have h11 := step_JAL (regions := regions) (s := r11) (target := 681) (by decide) (by decide) rfl decode_721 (by decide)
        set r12 := (r11.setReg .x1 (pcAddr 722)).setPC (pcAddr 681)
        have hr12_mem : ∀ a : Word,
            a ≠ BitVec.ofNat 64 (regions.scratch.1 + 8 * lvl) →
            a ≠ BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl)) →
            a ≠ BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl)) →
            a ≠ BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl)) →
            a ≠ BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl)) →
            r12.getMem a = sr.getMem a := by
          intro a hneXl hneF0 hneF1 hneF2 hneF3
          have h12 : r12.getMem a = r10.getMem a := rfl
          have h10' : r10.getMem a = r9.getMem a := getMem_setMem_ne _ _ hneF3
          have h9' : r9.getMem a = r8.getMem a := getMem_setMem_ne _ _ hneF2
          have h8' : r8.getMem a = r7.getMem a := getMem_setMem_ne _ _ hneF1
          have h7' : r7.getMem a = r6.getMem a := getMem_setMem_ne _ _ hneF0
          have h6' : r6.getMem a = r4.getMem a := rfl
          have h4' : r4.getMem a = sr.getMem a := getMem_setMem_ne _ _ hneXl
          exact h12.trans (h10'.trans (h9'.trans (h8'.trans (h7'.trans (h6'.trans h4')))))
        have hmem_save : MemEqOutsideDfs env lvl sr r12 := by
          intro a ha
          exact hr12_mem a
            (by intro heq; rw [heq, haccXl.1] at ha; rcases ha with h1 | ⟨h2a, _⟩ | ⟨h3a, _⟩ | h4 <;> omega)
            (by intro heq; rw [heq, haccF0.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩ | h4 <;> omega)
            (by intro heq; rw [heq, haccF1.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩ | h4 <;> omega)
            (by intro heq; rw [heq, haccF2.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩ | h4 <;> omega)
            (by intro heq; rw [heq, haccF3.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | ⟨_, h3b⟩ | h4 <;> omega)
        have hr12_reg : ∀ reg : Reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x20 → r12.getReg reg = sr.getReg reg := by
          intro reg h1' h5' h20'
          have ha : r12.getReg reg = r11.getReg reg := getReg_setReg_ne _ _ h1'
          have hb : r11.getReg reg = r10.getReg reg := getReg_setReg_ne _ _ h20'
          have hc : r10.getReg reg = r6.getReg reg := rfl
          have hd : r6.getReg reg = r5.getReg reg := getReg_setReg_ne _ _ h5'
          have he : r5.getReg reg = r4.getReg reg := getReg_setReg_ne _ _ h5'
          have hf : r4.getReg reg = r3.getReg reg := rfl
          have hg : r3.getReg reg = r2.getReg reg := getReg_setReg_ne _ _ h5'
          have hh : r2.getReg reg = sr.getReg reg := getReg_setReg_ne _ _ h5'
          exact ha.trans (hb.trans (hc.trans (hd.trans (he.trans (hf.trans (hg.trans hh))))))
        have hpe12 : Phase2Env env B muHat r12 :=
          phase2Env_of_memDfs (lvl := lvl) (by omega) hper hmem_save
            (hr12_reg .x8 (by decide) (by decide) (by decide))
            (hr12_reg .x9 (by decide) (by decide) (by decide))
            (hr12_reg .x18 (by decide) (by decide) (by decide))
            (hr12_reg .x19 (by decide) (by decide) (by decide))
            (hr12_reg .x26 (by decide) (by decide) (by decide))
        have hbv12 : BestInv env B r12 bv := by
          refine ⟨hbv.hne, hbv.hlat, hbv.hle_col0,
            (hr12_reg .x25 (by decide) (by decide) (by decide)).trans hbv.hs9, ?_⟩
          intro r
          have haccO := env.out_access r.isLt false
          have hneO : ∀ (off : Nat), off < SCRATCH_BYTES →
              BitVec.ofNat 64 (regions.output.1 + 8 * r.val) ≠ BitVec.ofNat 64 (regions.scratch.1 + off) := by
            intro off hoff
            apply word_ne_of_toNat_ne
            rw [haccO.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := r.isLt; omega
          rw [hr12_mem _
              (hneO (8 * lvl) (by unfold SCRATCH_BYTES; omega))
              (hneO (192 + 32 * lvl) (by unfold SCRATCH_BYTES; omega))
              (hneO (200 + 32 * lvl) (by unfold SCRATCH_BYTES; omega))
              (hneO (208 + 32 * lvl) (by unfold SCRATCH_BYTES; omega))
              (hneO (216 + 32 * lvl) (by unfold SCRATCH_BYTES; omega))]
          exact hbv.hout r
        let x_cur : Fin k → Int := fun i => if i.val = lvl then cur else x i
        have hx_cur_tail : ∀ i : Fin k, lvl' < i.val → |x_cur i| ≤ boxMax i.val := by
          intro i hi; dsimp only [x_cur]; split
          · rename_i heq; rw [heq]; exact hcur_bm
          · rename_i hne; exact hx_tail_bd i (by omega)
        have hx_cur_mem : ∀ i : Fin k, lvl' < i.val →
            r12.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x_cur i) := by
          intro i hi; dsimp only [x_cur]
          have haccI := env.scratch_access (off := 8 * i.val) (by unfold SCRATCH_BYTES; have := i.isLt; omega) (by omega) false
          have hneF : ∀ (off : Nat), 192 ≤ off → off + 8 ≤ SCRATCH_BYTES →
              BitVec.ofNat 64 (xAddr regions.scratch.1 i.val) ≠ BitVec.ofNat 64 (regions.scratch.1 + off) := by
            intro off h192 hoff
            apply word_ne_of_toNat_ne; unfold xAddr
            rw [haccI.1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; have := i.isLt; omega
          split
          · rename_i heq
            have hxa : xAddr regions.scratch.1 i.val = regions.scratch.1 + 8 * lvl := by unfold xAddr; omega
            have h12 : r12.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = r10.getMem _ := rfl
            have h10' : r10.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = r9.getMem _ :=
              getMem_setMem_ne _ _ (hneF (216 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
            have h9' : r9.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = r8.getMem _ :=
              getMem_setMem_ne _ _ (hneF (208 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
            have h8' : r8.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = r7.getMem _ :=
              getMem_setMem_ne _ _ (hneF (200 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
            have h7' : r7.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = r4.getMem _ :=
              getMem_setMem_ne _ _ (hneF (192 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
            rw [h12, h10', h9', h8', h7', hxa]
            change ((r3.setMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * lvl)) (r3.getReg .x21)).setPC _).getMem _ = _
            rw [getMem_setPC, getMem_setMem_self]
            simp only [r3, r2, r1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx21r]
          · rename_i hne
            have hneX : BitVec.ofNat 64 (xAddr regions.scratch.1 i.val) ≠ BitVec.ofNat 64 (regions.scratch.1 + 8 * lvl) := by
              apply word_ne_of_toNat_ne; unfold xAddr; rw [haccI.1, haccXl.1]; omega
            rw [hr12_mem _ hneX
                (hneF (192 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
                (hneF (200 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
                (hneF (208 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))
                (hneF (216 + 32 * lvl) (by omega) (by unfold SCRATCH_BYTES; omega))]
            exact hxr i (by omega)
        have hr12_x20 : r12.getReg .x20 = BitVec.ofNat 64 lvl' := by
          simp only [r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem,
            getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx20r]
          rw [bv_sub_one_nat (by omega) (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
        -- Recursive call to svp_dfs lvl' (returns to PC 634)!
        obtain ⟨r13, bv1, hrec, hpc13, hreg13, hmem13, hbv13, hle1, hopt1⟩ :=
          ih (by omega) x_cur hx_cur_tail 722 (by decide) r12 bv hpe12 hbv12 hx_cur_mem rfl
            (by simp only [r12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]) hr12_x20
        -- PC 634..642: restore x20, x1, x20, x21, x22 from frames[lvl], increment x21, jump to 622
        have hr13_x20 : r13.getReg .x20 = BitVec.ofNat 64 lvl' := by
          rw [hreg13 .x20 (by decide), hr12_x20]
        have hr13_x8 : r13.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
          rw [hreg13 .x8 (by decide), hpe12.hs0]
        have h13 := step_ADDI (regions := regions) (s := r13) (by decide) hpc13 decode_722
        set r14 := (r13.setReg .x20 (r13.getReg .x20 + signExtend12 1)).setPC (pcAddr 723)
        have h14 := step_SLLI (regions := regions) (s := r14) (by decide) rfl decode_723
        set r15 := (r14.setReg .x5 (r14.getReg .x20 <<< (5 : Nat))).setPC (pcAddr 724)
        have h15 := step_ADD (regions := regions) (s := r15) (by decide) rfl decode_724
        set r16 := (r15.setReg .x5 (r15.getReg .x8 + r15.getReg .x5)).setPC (pcAddr 725)
        have hr16_x5 : r16.getReg .x5 = BitVec.ofNat 64 (regions.scratch.1 + 32 * lvl) := by
          simp only [r16, r15, r14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hr13_x8, hr13_x20]
          rw [bv_add_one (by omega), show lvl' + 1 = lvl from rfl, bv_shl5_small (by omega),
              bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
        have haddrL : ∀ (off : Nat) (h12 : off < 2048),
            r16.getReg .x5 + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (regions.scratch.1 + (off + 32 * lvl)) := by
          intro off h12; rw [hr16_x5, addr_add_imm (base := regions.scratch.1 + 32 * lvl) (off := off)
            (by unfold SCRATCH_BYTES at hsb; omega) h12]
          exact congrArg (BitVec.ofNat 64) (by omega)
        have haccL0 := env.scratch_access (off := 192 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) false
        have haccL1 := env.scratch_access (off := 200 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) false
        have haccL2 := env.scratch_access (off := 208 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) false
        have haccL3 := env.scratch_access (off := 216 + 32 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) false
        have haddrL0 : r16.getReg .x5 + signExtend12 192 = BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl)) := haddrL 192 (by decide)
        have h16 := step_LD_at (regions := regions) (s := r16) (by decide) rfl decode_725 haddrL0 haccL0.2.1 haccL0.2.2.1 haccL0.2.2.2
        set r17 := (r16.setReg .x1 (r16.getMem (BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl))))).setPC (pcAddr 726)
        have haddrL1 : r17.getReg .x5 + signExtend12 200 = BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl)) := haddrL 200 (by decide)
        have h17 := step_LD_at (regions := regions) (s := r17) (by decide) rfl decode_726 haddrL1 haccL1.2.1 haccL1.2.2.1 haccL1.2.2.2
        set r18 := (r17.setReg .x20 (r17.getMem (BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl))))).setPC (pcAddr 727)
        have haddrL2 : r18.getReg .x5 + signExtend12 208 = BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl)) := haddrL 208 (by decide)
        have h18 := step_LD_at (regions := regions) (s := r18) (by decide) rfl decode_727 haddrL2 haccL2.2.1 haccL2.2.2.1 haccL2.2.2.2
        set r19 := (r18.setReg .x21 (r18.getMem (BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl))))).setPC (pcAddr 728)
        have haddrL3 : r19.getReg .x5 + signExtend12 216 = BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl)) := haddrL 216 (by decide)
        have h19 := step_LD_at (regions := regions) (s := r19) (by decide) rfl decode_728 haddrL3 haccL3.2.1 haccL3.2.2.1 haccL3.2.2.2
        set r20 := (r19.setReg .x22 (r19.getMem (BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl))))).setPC (pcAddr 729)
        have h20 := step_ADDI (regions := regions) (s := r20) (by decide) rfl decode_729
        set r21 := (r20.setReg .x21 (r20.getReg .x21 + signExtend12 1)).setPC (pcAddr 730)
        have h21 := step_JAL (regions := regions) (s := r21) (target := 710) (by decide) (by decide) rfl decode_730 (by decide)
        set r22 := (r21.setReg .x0 (pcAddr 731)).setPC (pcAddr 710)
        have hr22_eq : r22 = r21.setPC (pcAddr 710) := rfl
        have hF_pres : ∀ (off : Nat), 192 + 32 * lvl ≤ off → off < SCRATCH_BYTES →
            r13.getMem (BitVec.ofNat 64 (regions.scratch.1 + off)) = r12.getMem (BitVec.ofNat 64 (regions.scratch.1 + off)) := by
          intro off hlo hoff
          apply hmem13; right; right; right
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        have hF0_val : r13.getMem (BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl))) = pcAddr retIdx := by
          rw [hF_pres _ (by omega) (by unfold SCRATCH_BYTES; omega)]
          have hne1 : BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl)) ≠ BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl)) := by
            apply word_ne_of_toNat_ne; rw [haccF0.1, haccF1.1]; omega
          have hne2 : BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl)) ≠ BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl)) := by
            apply word_ne_of_toNat_ne; rw [haccF0.1, haccF2.1]; omega
          have hne3 : BitVec.ofNat 64 (regions.scratch.1 + (192 + 32 * lvl)) ≠ BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl)) := by
            apply word_ne_of_toNat_ne; rw [haccF0.1, haccF3.1]; omega
          simp only [r12, r11, r10, r9, r8, r7, getMem_setPC, getMem_setReg]
          rw [getMem_setMem_ne _ _ hne3, getMem_setPC, getMem_setMem_ne _ _ hne2, getMem_setPC,
              getMem_setMem_ne _ _ hne1, getMem_setPC, getMem_setMem_self]
          simp only [r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hrar]
        have hF1_val : r13.getMem (BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl))) = BitVec.ofNat 64 lvl := by
          rw [hF_pres _ (by omega) (by unfold SCRATCH_BYTES; omega)]
          have hne2 : BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl)) ≠ BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl)) := by
            apply word_ne_of_toNat_ne; rw [haccF1.1, haccF2.1]; omega
          have hne3 : BitVec.ofNat 64 (regions.scratch.1 + (200 + 32 * lvl)) ≠ BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl)) := by
            apply word_ne_of_toNat_ne; rw [haccF1.1, haccF3.1]; omega
          simp only [r12, r11, r10, r9, r8, getMem_setPC, getMem_setReg]
          rw [getMem_setMem_ne _ _ hne3, getMem_setPC, getMem_setMem_ne _ _ hne2, getMem_setPC, getMem_setMem_self]
          simp only [r7, r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx20r]
        have hF2_val : r13.getMem (BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl))) = BitVec.ofInt 64 cur := by
          rw [hF_pres _ (by omega) (by unfold SCRATCH_BYTES; omega)]
          have hne3 : BitVec.ofNat 64 (regions.scratch.1 + (208 + 32 * lvl)) ≠ BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl)) := by
            apply word_ne_of_toNat_ne; rw [haccF2.1, haccF3.1]; omega
          simp only [r12, r11, r10, r9, getMem_setPC, getMem_setReg]
          rw [getMem_setMem_ne _ _ hne3, getMem_setPC, getMem_setMem_self]
          simp only [r8, r7, r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx21r]
        have hF3_val : r13.getMem (BitVec.ofNat 64 (regions.scratch.1 + (216 + 32 * lvl))) = BitVec.ofInt 64 hi := by
          rw [hF_pres _ (by omega) (by unfold SCRATCH_BYTES; omega)]
          simp only [r12, r11, r10, getMem_setPC, getMem_setReg, getMem_setMem_self]
          simp only [r9, r8, r7, r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx22r]
        have hr22_ra : r22.getReg .x1 = pcAddr retIdx := by
          simp only [hr22_eq, r21, r20, r19, r18, r17, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
          exact hF0_val
        have hr22_x20 : r22.getReg .x20 = BitVec.ofNat 64 lvl := by
          simp only [hr22_eq, r21, r20, r19, r18, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
          exact hF1_val
        have hr22_x21 : r22.getReg .x21 = BitVec.ofInt 64 (cur + 1) := by
          simp only [hr22_eq, r21, r20, r19, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
          change r13.getMem _ + signExtend12 1 = _
          rw [hF2_val]; exact bv_ofInt_add_one cur
        have hr22_x22 : r22.getReg .x22 = BitVec.ofInt 64 hi := by
          simp only [hr22_eq, r21, r20, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
          exact hF3_val
        have hreg_step : RegsEqOutside ClobDfs sr r22 := by
          intro reg hreg
          by_cases h1' : reg = .x1
          · subst h1'; rw [hr22_ra, hrar]
          · by_cases h20' : reg = .x20
            · subst h20'; rw [hr22_x20, hx20r]
            · have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
              have h21' : reg ≠ .x21 := fun h => hreg (by subst h; decide)
              have h22' : reg ≠ .x22 := fun h => hreg (by subst h; decide)
              simp only [hr22_eq, r21, r20, r19, r18, r17, r16, r15, r14, getReg_setPC,
                getReg_setReg_ne _ _ h21', getReg_setReg_ne _ _ h22', getReg_setReg_ne _ _ h20',
                getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h5']
              rw [hreg13 reg hreg]
              simp only [r12, r11, r10, r9, r8, r7, r6, r5, r4, r3, r2, r1, getReg_setPC, getReg_setMem,
                getReg_setReg_ne _ _ h1', getReg_setReg_ne _ _ h20', getReg_setReg_ne _ _ h5']
        have hmem_step : MemEqOutsideDfs env lvl sr r22 :=
          hmem_save.trans (hmem13.mono (by omega))
        have hpe22 : Phase2Env env B muHat r22 :=
          phase2Env_of_memDfs (lvl := lvl) (by omega) hper hmem_step
            (hreg_step .x8 (by decide)) (hreg_step .x9 (by decide))
            (hreg_step .x18 (by decide)) (hreg_step .x19 (by decide)) (hreg_step .x26 (by decide))
        have hbv22 : BestInv env B r22 bv1 :=
          ⟨hbv13.hne, hbv13.hlat, hbv13.hle_col0,
           by simp only [hr22_eq, r21, r20, r19, r18, r17, r16, r15, r14, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hbv13.hs9],
           hbv13.hout⟩
        have hxr22 : ∀ i : Fin k, lvl < i.val →
            r22.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x i) := by
          intro i hi_lt
          have haccI := env.scratch_access (off := 8 * i.val) (by unfold SCRATCH_BYTES; have := i.isLt; omega) (by omega) false
          rw [hmem_step _ (Or.inr (Or.inl (by unfold xAddr; rw [haccI.1]; have := i.isLt; omega)))]
          exact hxr i hi_lt
        obtain ⟨tr, bv2, hrest, hpctr, hregtr, hmemtr, hbvtr, hle2, hopt2⟩ :=
          ih_r (cur + 1) (by omega) (by omega) r22 bv1 hpe22 hbv22 hxr22 rfl hr22_ra hr22_x20 hr22_x21 hr22_x22
        have hruns_save := (((((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11)
        have hruns_load := ((((((((h13.trans h14).trans h15).trans h16).trans h17).trans h18).trans h19).trans h20).trans h21)
        refine ⟨tr, bv2, (((hruns_save.trans hrec).trans hruns_load).trans hrest).weaken ?_,
          hpctr, hreg_step.trans hregtr, hmem_step.trans hmemtr, hbvtr, le_trans hle2 hle1, ?_⟩
        · have : (dfsCycles lvl' + 22) * (rem' + 1) = (dfsCycles lvl' + 22) * rem' + (dfsCycles lvl' + 22) := by ring
          omega
        · intro x' hx'_tail hx'_lo hx'_hi hx'_box hne'
          by_cases heq : x' ⟨lvl, by omega⟩ = cur
          · have hx'_tail' : ∀ i : Fin k, lvl' < i.val → x' i = x_cur i := by
              intro i hi_lt; dsimp only [x_cur]; split
              · rename_i hil; rw [show i = ⟨lvl, by omega⟩ from Fin.ext hil]; exact heq
              · rename_i hil; exact hx'_tail i (by omega)
            exact le_trans hle2 (hopt1 x' hx'_tail' hx'_box hne')
          · exact hopt2 x' hx'_tail (by omega) hx'_hi hx'_box hne'
    -- PC 681..704 -> hrec_loop -> JALR ret!
    have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_681
    set s1 := (s.setReg .x12 (s.getReg .x0 + signExtend12 0)).setPC (pcAddr 682)
    have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_682
    set s2 := (s1.setReg .x13 (s1.getReg .x20 + signExtend12 1)).setPC (pcAddr 683)
    obtain ⟨s3, hsloop, hpc3, hreg3, hmem3, hx12_3⟩ :=
      dfs_s_loop env (muHat := muHat) (x := x) (lvl := lvl) (by omega) (k - (lvl + 1)) le_rfl s2 hpe.hmu hx_mem rfl
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
            have hempty : Finset.univ.filter (fun i : Fin k => lvl < i.val ∧ i.val < k - (k - (lvl + 1))) = ∅ := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
            rw [hempty, Finset.sum_empty]; decide)
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs1])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx20])
        (by simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx20]
            rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega))
    have hstep_bd := box_coord_step hk8 hmu_valid (x := x) (lvl := lvl) (by omega) hx_tail_bd
    have hs3_x26 : s3.getReg .x26 = BitVec.ofInt 64 (2 ^ 23) := by
      rw [hreg3 .x26 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs10]
    have hs3_x8 : s3.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
      rw [hreg3 .x8 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0]
    have hs3_x20 : s3.getReg .x20 = BitVec.ofNat 64 lvl := by
      rw [hreg3 .x20 (by decide)]; simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx20]
    have h3 := step_ADD (regions := regions) (s := s3) (by decide) hpc3 decode_696
    set s4 := (s3.setReg .x12 (s3.getReg .x12 + s3.getReg .x26)).setPC (pcAddr 697)
    have h4 := step_SRAI (regions := regions) (s := s4) (by decide) rfl decode_697
    set s5 := (s4.setReg .x12 (BitVec.sshiftRight (s4.getReg .x12) (24 : Nat))).setPC (pcAddr 698)
    have h5 := step_SUB (regions := regions) (s := s5) (by decide) rfl decode_698
    set s6 := (s5.setReg .x12 (s5.getReg .x0 - s5.getReg .x12)).setPC (pcAddr 699)
    have h6 := step_SLLI (regions := regions) (s := s6) (by decide) rfl decode_699
    set s7 := (s6.setReg .x5 (s6.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 700)
    have h7 := step_ADD (regions := regions) (s := s7) (by decide) rfl decode_700
    set s8 := (s7.setReg .x5 (s7.getReg .x8 + s7.getReg .x5)).setPC (pcAddr 701)
    have haccR := env.scratch_access (off := 128 + 8 * lvl) (by unfold SCRATCH_BYTES; omega) (by omega) false
    have haddrR : s8.getReg .x5 + signExtend12 128 = BitVec.ofNat 64 (regions.scratch.1 + (128 + 8 * lvl)) := by
      simp only [s8, s7, s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3_x8, hs3_x20]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
          show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl,
          addr_add_imm (base := regions.scratch.1 + 8 * lvl) (off := 128)
            (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have h8 := step_LD_at (regions := regions) (s := s8) (by decide) rfl decode_701 haddrR haccR.2.1 haccR.2.2.1 haccR.2.2.2
    set s9 := (s8.setReg .x5 (s8.getMem (BitVec.ofNat 64 (regions.scratch.1 + (128 + 8 * lvl))))).setPC (pcAddr 702)
    have h9 := step_SUB (regions := regions) (s := s9) (by decide) rfl decode_702
    set s10 := (s9.setReg .x21 (s9.getReg .x12 - s9.getReg .x5)).setPC (pcAddr 703)
    have h10 := step_ADD (regions := regions) (s := s10) (by decide) rfl decode_703
    set s11 := (s10.setReg .x22 (s10.getReg .x12 + s10.getReg .x5)).setPC (pcAddr 704)
    have h11 := step_BNE_taken (regions := regions) (s := s11) (target := 710) (by decide) (by decide) rfl decode_704 (by decide)
      (by simp only [s11, s10, s9, s8, s7, s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_x20, getReg_x0]
          apply word_ne_of_toNat_ne; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.succ_ne_zero _)
    set s12 := s11.setPC (pcAddr 710)
    have hreg_pre : RegsEqOutside ClobDfs s s12 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; decide)
      have h12' : reg ≠ .x12 := fun h => hreg (by subst h; decide)
      have h13' : reg ≠ .x13 := fun h => hreg (by subst h; decide)
      have h21' : reg ≠ .x21 := fun h => hreg (by subst h; decide)
      have h22' : reg ≠ .x22 := fun h => hreg (by subst h; decide)
      have hsub : reg ∉ [.x5, .x6, .x7, .x10, .x12, .x13, .x28] := fun h => hreg (by revert h; cases reg <;> decide)
      simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, getReg_setPC,
        getReg_setReg_ne _ _ h22', getReg_setReg_ne _ _ h21', getReg_setReg_ne _ _ h5', getReg_setReg_ne _ _ h12']
      rw [hreg3 reg hsub]
      simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h13', getReg_setReg_ne _ _ h12']
    have hmem_pre : MemEq s s12 := fun a => (hmem3 a).trans rfl
    have hs6_x12 : s6.getReg .x12 = BitVec.ofInt 64 (centerInt muHat x lvl) := by
      simp only [s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0, hx12_3, hs3_x26]
      rw [bv_ofInt_add, bv_srai24_ofInt (by have := abs_lt.mp hstep_bd.1; rw [abs_lt]; omega), bv_ofInt_neg]
      rfl
    have hs9_x5 : s9.getReg .x5 = BitVec.ofInt 64 (radVal lvl) := by
      simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      change s3.getMem _ = _; rw [hmem3 _]
      simpa [radAddr, Nat.add_assoc, s2, s1] using hpe.hrad lvl (by omega)
    have hs12_x21 : s12.getReg .x21 = BitVec.ofInt 64 (centerInt muHat x lvl - radVal lvl) := by
      simp only [s12, s11, s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have hx12_9 : s9.getReg .x12 = BitVec.ofInt 64 (centerInt muHat x lvl) := by
        simp only [s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x12]
      rw [hx12_9, hs9_x5, bv_ofInt_sub]
    have hs12_x22 : s12.getReg .x22 = BitVec.ofInt 64 (centerInt muHat x lvl + radVal lvl) := by
      simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      have hx12_10 : s10.getReg .x12 = BitVec.ofInt 64 (centerInt muHat x lvl) := by
        simp only [s10, s9, s8, s7, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs6_x12]
      have hx5_10 : s10.getReg .x5 = BitVec.ofInt 64 (radVal lvl) := by
        simp only [s10, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs9_x5]
      rw [hx12_10, hx5_10, bv_ofInt_add]
    have hpe12 : Phase2Env env B muHat s12 :=
      phase2Env_of_memDfs (lvl := lvl) (by omega) hpe (fun a _ => hmem_pre a)
        (hreg_pre .x8 (by decide)) (hreg_pre .x9 (by decide))
        (hreg_pre .x18 (by decide)) (hreg_pre .x19 (by decide)) (hreg_pre .x26 (by decide))
    have hbest12 : BestInv env B s12 best_v :=
      ⟨hbest.hne, hbest.hlat, hbest.hle_col0,
       by simp only [s12, s11, s10, s9, s8, s7, s6, s5, s4, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]
          rw [hreg3 .x25 (by decide)]
          simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hbest.hs9],
       fun r => (hmem_pre _).trans (hbest.hout r)⟩
    have hrad_nn : 0 ≤ radVal lvl := radVal_nonneg lvl
    have hhi_bd : |centerInt muHat x lvl + radVal lvl| ≤ boxMax lvl := by
      have h1' := hstep_bd.2; have := abs_le.mp (show |centerInt muHat x lvl| ≤ boxMax lvl - radVal lvl by omega)
      rw [abs_le]; omega
    have hlo_ge : -(boxMax lvl) ≤ centerInt muHat x lvl - radVal lvl := by
      have h1' := hstep_bd.2; have := abs_le.mp (show |centerInt muHat x lvl| ≤ boxMax lvl - radVal lvl by omega)
      omega
    obtain ⟨s13, best', hrloop, hpc13, hreg13, hmem13, hbest13, hle', hopt'⟩ :=
      hrec_loop (centerInt muHat x lvl + radVal lvl) hhi_bd (2 * (radVal lvl).toNat + 1)
        (centerInt muHat x lvl - radVal lvl) (by omega) hlo_ge s12 best_v hpe12 hbest12
        (fun i hi => (hmem_pre _).trans (hx_mem i hi)) rfl
        ((hreg_pre .x1 (by decide)).trans hra) ((hreg_pre .x20 (by decide)).trans hx20) hs12_x21 hs12_x22
    have hs13_ra : s13.getReg .x1 = pcAddr retIdx := by
      rw [hreg13 .x1 (by decide), hreg_pre .x1 (by decide), hra]
    have h13 := step_JALR_ret (regions := regions) (s := s13) (retIdx := retIdx) (by decide) hret hpc13 decode_731 hs13_ra
    have hruns_pre := (((((((((((h0.trans h1).trans hsloop).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8).trans h9).trans h10).trans h11)
    refine ⟨s13.setPC (pcAddr retIdx), best', ((hruns_pre.trans hrloop).trans h13).weaken ?_,
      rfl, hreg_pre.trans hreg13, MemEqOutsideDfs.trans (fun a _ => hmem_pre a) hmem13, hbest13.setPC _, hle', ?_⟩
    · simp only [lvl, dfsCycles]
      rw [Nat.mul_comm (dfsCycles lvl' + 22)]
      omega
    · intro x' hx'_tail hx'_box hne'
      have hboxl := hx'_box ⟨lvl, by omega⟩ le_rfl
      have hne_top : lvl ≠ k - 1 := by omega
      simp only [hne_top, ite_false] at hboxl
      have hc_eq : centerInt muHat x' lvl = centerInt muHat x lvl := by
        unfold centerInt sSum; congr 3
        apply Finset.sum_congr rfl; intro i hi
        rw [hx'_tail i (Finset.mem_filter.mp hi).2]
      rw [hc_eq] at hboxl
      have hx'_box' : InBoxUpTo muHat x' lvl' := fun j hj => hx'_box j (by omega)
      exact hopt' x' hx'_tail hboxl.1 hboxl.2 hx'_box' hne'

/-! ## 4. Phase 2 Setup, Top-Level Loop & Halt (`PC 543..592`) -/

private lemma init_ns_loop {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {v : Vector k} :
    ∀ (rem : Nat), rem ≤ k → ∀ (s : State),
      (∀ r : Fin k, s.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (v r)) →
      s.pc = pcAddr 633 →
      s.getReg .x9 = BitVec.ofNat 64 k →
      s.getReg .x19 = BitVec.ofNat 64 regions.output.1 →
      s.getReg .x20 = BitVec.ofNat 64 (k - rem) →
      s.getReg .x25 = BitVec.ofInt 64 (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < k - rem), (v r) ^ 2) →
      ∃ t : State,
        RunsLe regions s t (9 * rem + 1) ∧
        t.pc = pcAddr 641 ∧
        RegsEqOutside [.x5, .x6, .x20, .x25] s t ∧
        MemEq s t ∧
        t.getReg .x25 = BitVec.ofInt 64 (squaredNorm v) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  have hdisj := env.regions_disjoint
  intro rem
  induction rem with
  | zero =>
    intro _ s _ hpc hs1 _ hx20 hx25
    have h0 := step_BGE_taken (regions := regions) (s := s) (target := 641) (by decide) (by decide) hpc decode_633 (by decide)
      (by rw [hx20, hs1]; simp only [Nat.sub_zero]; exact bge_ge_true (by omega) (by omega) le_rfl)
    refine ⟨s.setPC (pcAddr 641), h0.weaken (by omega), rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩
    simp only [getReg_setPC, hx25, Nat.sub_zero]
    congr 1; unfold squaredNorm
    rw [Finset.filter_true_of_mem (fun r _ => r.isLt)]
  | succ rem' ih =>
    intro hrem s hout hpc hs1 hs3 hx20 hx25
    set r := k - (rem' + 1)
    have hrk : r < k := by omega
    let rf : Fin k := ⟨r, hrk⟩
    have h0 := step_BGE_notTaken (regions := regions) (s := s) (by decide) hpc decode_633
      (by rw [hx20, hs1]; exact bge_lt_false (by omega) (by omega) hrk)
    set s1 := s.setPC (pcAddr 634)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_634
    set s2 := (s1.setReg .x5 (s1.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 635)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_635
    set s3 := (s2.setReg .x5 (s2.getReg .x19 + s2.getReg .x5)).setPC (pcAddr 636)
    have haccO := env.out_access hrk false
    have haddrO : s3.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (regions.output.1 + 8 * r) := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs3, hx20]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
      exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h3 := step_LD_at (regions := regions) (s := s3) (by decide) rfl decode_636 haddrO haccO.2.1 haccO.2.2.1 haccO.2.2.2
    set s4 := (s3.setReg .x6 (s3.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r)))).setPC (pcAddr 637)
    have h4 := step_MUL (regions := regions) (s := s4) (by decide) rfl decode_637
    set s5 := (s4.setReg .x6 (s4.getReg .x6 * s4.getReg .x6)).setPC (pcAddr 638)
    have h5 := step_ADD (regions := regions) (s := s5) (by decide) rfl decode_638
    set s6 := (s5.setReg .x25 (s5.getReg .x25 + s5.getReg .x6)).setPC (pcAddr 639)
    have h6 := step_ADDI (regions := regions) (s := s6) (by decide) rfl decode_639
    set s7 := (s6.setReg .x20 (s6.getReg .x20 + signExtend12 1)).setPC (pcAddr 640)
    have h7 := step_JAL (regions := regions) (s := s7) (target := 633) (by decide) (by decide) rfl decode_640 (by decide)
    set s8 := (s7.setReg .x0 (pcAddr 641)).setPC (pcAddr 633)
    have hs8_eq : s8 = s7.setPC (pcAddr 633) := rfl
    have hreg_step : RegsEqOutside [.x5, .x6, .x20, .x25] s s8 := by
      intro reg hreg
      have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
      have h6' : reg ≠ .x6 := fun h => hreg (by subst h; simp)
      have h20' : reg ≠ .x20 := fun h => hreg (by subst h; simp)
      have h25' : reg ≠ .x25 := fun h => hreg (by subst h; simp)
      simp only [hs8_eq, s7, s6, s5, s4, s3, s2, s1, getReg_setPC,
        getReg_setReg_ne _ _ h20', getReg_setReg_ne _ _ h25', getReg_setReg_ne _ _ h6', getReg_setReg_ne _ _ h5']
    have hs8_x20 : s8.getReg .x20 = BitVec.ofNat 64 (k - rem') := by
      simp only [hs8_eq, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx20]
      rw [bv_add_one (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    have hs8_x25 : s8.getReg .x25 = BitVec.ofInt 64 (∑ u ∈ Finset.univ.filter (fun u : Fin k => u.val < k - rem'), (v u) ^ 2) := by
      simp only [hs8_eq, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true,
        getMem_setPC, getMem_setReg, hx25]
      have hv : s.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r)) = BitVec.ofInt 64 (v rf) := hout rf
      rw [hv, bv_ofInt_mul, bv_ofInt_add]
      congr 1
      have hfilt : Finset.univ.filter (fun u : Fin k => u.val < k - rem') =
          insert rf (Finset.univ.filter (fun u : Fin k => u.val < r)) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, rf]
        omega
      rw [hfilt, Finset.sum_insert (by simp [rf]), sq, add_comm]
    obtain ⟨t, hrest, hpc_t, hreg_t, hmem_t, hx25_t⟩ :=
      ih (by omega) s8 hout rfl (by rw [hreg_step .x9 (by decide), hs1])
        (by rw [hreg_step .x19 (by decide), hs3]) hs8_x20 hs8_x25
    exact ⟨t, ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans hrest).weaken (by omega),
      hpc_t, hreg_step.trans hreg_t, hmem_t, hx25_t⟩

/-- Helper for one `ADDI x5, x0, val; SD x8, x5, off` pair writing `rad[j]`. -/
private lemma rad_write_pair {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {idx off : Nat} {val : Int} {immVal offBV : BitVec 12}
    (hidx : idx + 1 < 2 ^ 40) (hoff : off + 8 ≤ SCRATCH_BYTES) (hal : off % 8 = 0)
    (hoff12 : off < 2048) (hoffBV : offBV = BitVec.ofNat 12 off)
    (himm : (0 : Word) + signExtend12 immVal = BitVec.ofInt 64 val)
    (hdec1 : (image.code[idx]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 immVal)))
    (hdec2 : (image.code[idx + 1]?).bind decodeInstruction = some (.base (.SD .x8 .x5 offBV)))
    {s : State} (hpc : s.pc = pcAddr idx) (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1) :
    ∃ t : State,
      RunsLe regions s t 2 ∧
      t.pc = pcAddr (idx + 2) ∧
      RegsEqOutside [.x5] s t ∧
      (∀ a : Word, a ≠ BitVec.ofNat 64 (regions.scratch.1 + off) → t.getMem a = s.getMem a) ∧
      t.getMem (BitVec.ofNat 64 (regions.scratch.1 + off)) = BitVec.ofInt 64 val := by
  have hsb := env.scratch_end_lt
  have h0 := step_ADDI (regions := regions) (s := s) (by omega) hpc hdec1
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 immVal)).setPC (pcAddr (idx + 1))
  have hacc := env.scratch_access (off := off) hoff hal true
  have haddr : s1.getReg .x8 + signExtend12 offBV = BitVec.ofNat 64 (regions.scratch.1 + off) := by
    simp only [s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0, hoffBV]
    exact addr_add_imm (base := regions.scratch.1) (off := off) (by unfold SCRATCH_BYTES at hsb; omega) hoff12
  have h1 := step_SD_at (regions := regions) (s := s1) (by omega) rfl hdec2 haddr hacc.2.1 hacc.2.2.1 hacc.2.2.2
  set t := (s1.setMem (BitVec.ofNat 64 (regions.scratch.1 + off)) (s1.getReg .x5)).setPC (pcAddr (idx + 2))
  refine ⟨t, (h0.trans h1).weaken (by omega), rfl, ?_, ?_, ?_⟩
  · intro reg hreg
    have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
    simp only [t, s1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ h5']
  · intro a hne
    simp only [t, s1, getMem_setPC, getMem_setReg]; exact getMem_setMem_ne _ _ hne
  · simp only [t, s1, getMem_setPC, getMem_setMem_self, getReg_setPC, getReg_setReg_eq,
      reduceCtorEq, ite_false, ite_true, getReg_x0]
    exact himm

private lemma init_rad_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    {s : State} (hpc : s.pc = pcAddr 641) (hs0 : s.getReg .x8 = BitVec.ofNat 64 regions.scratch.1) :
    ∃ t : State,
      RunsLe regions s t 18 ∧
      t.pc = pcAddr 659 ∧
      RegsEqOutside [.x5, .x26] s t ∧
      MemEqOutside (regions.scratch.1 + 128) (regions.scratch.1 + 192) s t ∧
      t.getReg .x26 = BitVec.ofInt 64 (2 ^ 23) ∧
      (∀ j : Nat, j < 8 → t.getMem (BitVec.ofNat 64 (radAddr regions.scratch.1 j)) = BitVec.ofInt 64 (radVal j)) := by
  have hsb := env.scratch_end_lt
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_641
  set s1 := (s.setReg .x26 (s.getReg .x0 + signExtend12 1)).setPC (pcAddr 642)
  have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_642
  set s2 := (s1.setReg .x26 (s1.getReg .x26 <<< (23 : Nat))).setPC (pcAddr 643)
  have hs2_s0 : s2.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0]
  have hs2_x26 : s2.getReg .x26 = BitVec.ofInt 64 (2 ^ 23) := by
    simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  obtain ⟨r0, hr0, hpc0, hreg0, hne0, hval0⟩ := rad_write_pair env (idx := 643) (off := 128) (val := 1)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_643 decode_644 rfl hs2_s0
  obtain ⟨r1, hr1, hpc1, hreg1, hne1, hval1⟩ := rad_write_pair env (idx := 645) (off := 136) (val := 1)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_645 decode_646 hpc0 (by rw [hreg0 .x8 (by decide), hs2_s0])
  obtain ⟨r2, hr2, hpc2, hreg2, hne2, hval2⟩ := rad_write_pair env (idx := 647) (off := 144) (val := 2)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_647 decode_648 hpc1 (by rw [hreg1 .x8 (by decide), hreg0 .x8 (by decide), hs2_s0])
  obtain ⟨r3, hr3, hpc3, hreg3, hne3, hval3⟩ := rad_write_pair env (idx := 649) (off := 152) (val := 2)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_649 decode_650 hpc2 (by rw [hreg2 .x8 (by decide), hreg1 .x8 (by decide), hreg0 .x8 (by decide), hs2_s0])
  obtain ⟨r4, hr4, hpc4, hreg4, hne4, hval4⟩ := rad_write_pair env (idx := 651) (off := 160) (val := 3)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_651 decode_652 hpc3 (by rw [hreg3 .x8 (by decide), hreg2 .x8 (by decide), hreg1 .x8 (by decide), hreg0 .x8 (by decide), hs2_s0])
  obtain ⟨r5, hr5, hpc5, hreg5, hne5, hval5⟩ := rad_write_pair env (idx := 653) (off := 168) (val := 3)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_653 decode_654 hpc4 (by rw [hreg4 .x8 (by decide), hreg3 .x8 (by decide), hreg2 .x8 (by decide), hreg1 .x8 (by decide), hreg0 .x8 (by decide), hs2_s0])
  obtain ⟨r6, hr6, hpc6, hreg6, hne6, hval6⟩ := rad_write_pair env (idx := 655) (off := 176) (val := 3)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_655 decode_656 hpc5 (by rw [hreg5 .x8 (by decide), hreg4 .x8 (by decide), hreg3 .x8 (by decide), hreg2 .x8 (by decide), hreg1 .x8 (by decide), hreg0 .x8 (by decide), hs2_s0])
  obtain ⟨r7, hr7, hpc7, hreg7, hne7, hval7⟩ := rad_write_pair env (idx := 657) (off := 184) (val := 3)
    (by decide) (by unfold SCRATCH_BYTES; omega) (by decide) (by decide) rfl (by decide) decode_657 decode_658 hpc6 (by rw [hreg6 .x8 (by decide), hreg5 .x8 (by decide), hreg4 .x8 (by decide), hreg3 .x8 (by decide), hreg2 .x8 (by decide), hreg1 .x8 (by decide), hreg0 .x8 (by decide), hs2_s0])
  have hreg_pairs : RegsEqOutside [.x5] s2 r7 :=
    ((((((hreg0.trans hreg1).trans hreg2).trans hreg3).trans hreg4).trans hreg5).trans hreg6).trans hreg7
  have hruns := (((((((((h0.trans h1).trans hr0).trans hr1).trans hr2).trans hr3).trans hr4).trans hr5).trans hr6).trans hr7)
  have hne_off : ∀ (o1 o2 : Nat), o1 ≠ o2 → o1 < SCRATCH_BYTES → o2 < SCRATCH_BYTES →
      BitVec.ofNat 64 (regions.scratch.1 + o1) ≠ BitVec.ofNat 64 (regions.scratch.1 + o2) := by
    intro o1 o2 hne h1' h2'
    apply word_ne_of_toNat_ne
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨r7, hruns.weaken (by decide), hpc7, ?_, ?_, ?_, ?_⟩
  · intro reg hreg
    have h5' : reg ≠ .x5 := fun h => hreg (by subst h; simp)
    have h26' : reg ≠ .x26 := fun h => hreg (by subst h; simp)
    rw [hreg_pairs reg (by simp [h5'])]
    simp only [s2, s1, getReg_setPC, getReg_setReg_ne _ _ h26']
  · intro a ha
    have hne : ∀ (off : Nat), 128 ≤ off → off < 192 → a ≠ BitVec.ofNat 64 (regions.scratch.1 + off) := by
      intro off hlo hhi heq
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold SCRATCH_BYTES at hsb; omega)] at ha; omega
    rw [hne7 a (hne 184 (by decide) (by decide)),
        hne6 a (hne 176 (by decide) (by decide)),
        hne5 a (hne 168 (by decide) (by decide)),
        hne4 a (hne 160 (by decide) (by decide)),
        hne3 a (hne 152 (by decide) (by decide)),
        hne2 a (hne 144 (by decide) (by decide)),
        hne1 a (hne 136 (by decide) (by decide)),
        hne0 a (hne 128 (by decide) (by decide))]
    rfl
  · rw [hreg_pairs .x26 (by decide), hs2_x26]
  · intro j hj
    have hrad_eq : radAddr regions.scratch.1 j = regions.scratch.1 + (128 + 8 * j) := by unfold radAddr; omega
    rw [hrad_eq]
    interval_cases j
    · rw [hne7 _ (hne_off 128 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne6 _ (hne_off 128 176 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne5 _ (hne_off 128 168 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne4 _ (hne_off 128 160 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne3 _ (hne_off 128 152 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne2 _ (hne_off 128 144 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne1 _ (hne_off 128 136 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval0
    · rw [hne7 _ (hne_off 136 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne6 _ (hne_off 136 176 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne5 _ (hne_off 136 168 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne4 _ (hne_off 136 160 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne3 _ (hne_off 136 152 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne2 _ (hne_off 136 144 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval1
    · rw [hne7 _ (hne_off 144 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne6 _ (hne_off 144 176 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne5 _ (hne_off 144 168 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne4 _ (hne_off 144 160 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne3 _ (hne_off 144 152 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval2
    · rw [hne7 _ (hne_off 152 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne6 _ (hne_off 152 176 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne5 _ (hne_off 152 168 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne4 _ (hne_off 152 160 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval3
    · rw [hne7 _ (hne_off 160 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne6 _ (hne_off 160 176 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne5 _ (hne_off 160 168 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval4
    · rw [hne7 _ (hne_off 168 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega)),
          hne6 _ (hne_off 168 176 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval5
    · rw [hne7 _ (hne_off 176 184 (by decide) (by unfold SCRATCH_BYTES; omega) (by unfold SCRATCH_BYTES; omega))]; exact hval6
    · exact hval7

private lemma top_loop_spec {p k : Nat} {regions : MemoryRegions} (env : ValidEnv p k regions)
    (hk1 : 1 < k) {B : Basis k} (hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41)
    {muHat : Nat → Nat → Int} (hmu_valid : ValidMuHat k muHat) :
    ∀ (rem : Nat) (cur : Int), cur + (rem : Int) = radVal (k - 1) + 1 → 0 ≤ cur →
    ∀ (s : State) (best_v : Vector k),
      Phase2Env env B muHat s →
      BestInv env B s best_v →
      s.pc = pcAddr 664 →
      s.getReg .x20 = BitVec.ofNat 64 (k - 1) →
      s.getReg .x21 = BitVec.ofInt 64 cur →
      s.getReg .x22 = BitVec.ofInt 64 (radVal (k - 1)) →
      ∃ (t : State) (best_v' : Vector k),
        RunsLe regions s t ((dfsCycles (k - 2) + 15) * rem + 1) ∧
        t.pc = pcAddr 678 ∧
        BestInv env B t best_v' ∧
        squaredNorm best_v' ≤ squaredNorm best_v ∧
        (∀ x' : Fin k → Int,
          cur ≤ x' ⟨k - 1, by omega⟩ → x' ⟨k - 1, by omega⟩ ≤ radVal (k - 1) →
          InBoxUpTo muHat x' (k - 2) →
          mulVecInt B x' ≠ 0 →
          squaredNorm best_v' ≤ squaredNorm (mulVecInt B x')) := by
  have hk8 : k ≤ 8 := Nat.le_trans env.hkp env.hp8
  have hsb := env.scratch_end_lt
  have hdisj := env.regions_disjoint
  have hrad11 : radVal (k - 1) ≤ 11 := radVal_le_11 (k - 1)
  have hrad_nn : 0 ≤ radVal (k - 1) := radVal_nonneg (k - 1)
  intro rem
  induction rem with
  | zero =>
    intro cur hcur hcur_nn s best_v _ hbest hpc _ hx21 hx22
    have h0 := step_BLT_taken (regions := regions) (s := s) (target := 678) (by decide) (by decide) hpc decode_664 (by decide)
      (by rw [hx22, hx21]; exact blt_ofInt_true (by rw [abs_of_nonneg hrad_nn]; omega)
            (by rw [abs_of_nonneg hcur_nn]; omega) (by omega))
    exact ⟨s.setPC (pcAddr 678), best_v, h0.weaken (by omega), rfl, hbest.setPC _, le_rfl,
      fun _ h1 h2 _ _ => by omega⟩
  | succ rem' ih =>
    intro cur hcur hcur_nn s best_v hpe hbest hpc hx20 hx21 hx22
    have hcur_le : cur ≤ radVal (k - 1) := by omega
    have h0 := step_BLT_notTaken (regions := regions) (s := s) (by decide) hpc decode_664
      (by rw [hx22, hx21]; exact blt_ofInt_false (by rw [abs_of_nonneg hrad_nn]; omega)
            (by rw [abs_of_nonneg hcur_nn]; omega) hcur_le)
    set s1 := s.setPC (pcAddr 665)
    have h1 := step_SLLI (regions := regions) (s := s1) (by decide) rfl decode_665
    set s2 := (s1.setReg .x5 (s1.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 666)
    have h2 := step_ADD (regions := regions) (s := s2) (by decide) rfl decode_666
    set s3 := (s2.setReg .x5 (s2.getReg .x8 + s2.getReg .x5)).setPC (pcAddr 667)
    have haccXt := env.scratch_access (off := 8 * (k - 1)) (by unfold SCRATCH_BYTES; omega) (by omega) true
    have haddrXt : s3.getReg .x5 + signExtend12 0 = BitVec.ofNat 64 (regions.scratch.1 + 8 * (k - 1)) := by
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hpe.hs0, hx20]
      rw [bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega)]
      exact addr_add_zero _ (by unfold SCRATCH_BYTES at hsb; omega)
    have h3 := step_SD_at (regions := regions) (s := s3) (by decide) rfl decode_667 haddrXt haccXt.2.1 haccXt.2.2.1 haccXt.2.2.2
    set s4 := (s3.setMem (BitVec.ofNat 64 (regions.scratch.1 + 8 * (k - 1))) (s3.getReg .x21)).setPC (pcAddr 668)
    have haccT0 := env.scratch_access (off := 448) (by unfold SCRATCH_BYTES; omega) (by decide) true
    have haccT1 := env.scratch_access (off := 456) (by unfold SCRATCH_BYTES; omega) (by decide) true
    have haccT2 := env.scratch_access (off := 464) (by unfold SCRATCH_BYTES; omega) (by decide) true
    have haddrT : ∀ (off : Nat) (h12 : off < 2048),
        BitVec.ofNat 64 regions.scratch.1 + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (regions.scratch.1 + off) :=
      fun off h12 => addr_add_imm (base := regions.scratch.1) (off := off) (by unfold SCRATCH_BYTES at hsb; omega) h12
    have haddrT0 : s4.getReg .x8 + signExtend12 448 = BitVec.ofNat 64 (regions.scratch.1 + 448) := by
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0]; exact haddrT 448 (by decide)
    have h4 := step_SD_at (regions := regions) (s := s4) (by decide) rfl decode_668 haddrT0 haccT0.2.1 haccT0.2.2.1 haccT0.2.2.2
    set s5 := (s4.setMem (BitVec.ofNat 64 (regions.scratch.1 + 448)) (s4.getReg .x20)).setPC (pcAddr 669)
    have haddrT1 : s5.getReg .x8 + signExtend12 456 = BitVec.ofNat 64 (regions.scratch.1 + 456) := by
      simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0]; exact haddrT 456 (by decide)
    have h5 := step_SD_at (regions := regions) (s := s5) (by decide) rfl decode_669 haddrT1 haccT1.2.1 haccT1.2.2.1 haccT1.2.2.2
    set s6 := (s5.setMem (BitVec.ofNat 64 (regions.scratch.1 + 456)) (s5.getReg .x21)).setPC (pcAddr 670)
    have haddrT2 : s6.getReg .x8 + signExtend12 464 = BitVec.ofNat 64 (regions.scratch.1 + 464) := by
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0]; exact haddrT 464 (by decide)
    have h6 := step_SD_at (regions := regions) (s := s6) (by decide) rfl decode_670 haddrT2 haccT2.2.1 haccT2.2.2.1 haccT2.2.2.2
    set s7 := (s6.setMem (BitVec.ofNat 64 (regions.scratch.1 + 464)) (s6.getReg .x22)).setPC (pcAddr 671)
    have h7 := step_ADDI (regions := regions) (s := s7) (by decide) rfl decode_671
    set s8 := (s7.setReg .x20 (s7.getReg .x20 + signExtend12 (-1))).setPC (pcAddr 672)
    have h8 := step_JAL (regions := regions) (s := s8) (target := 681) (by decide) (by decide) rfl decode_672 (by decide)
    set s9 := (s8.setReg .x1 (pcAddr 673)).setPC (pcAddr 681)
    have hne_save : ∀ a : Word,
        (a.toNat < regions.scratch.1 ∨
          (regions.scratch.1 + 64 ≤ a.toNat ∧ a.toNat < regions.scratch.1 + 448) ∨
          regions.scratch.1 + 472 ≤ a.toNat) → s9.getMem a = s.getMem a := by
      intro a ha
      have hneXt : a ≠ BitVec.ofNat 64 (regions.scratch.1 + 8 * (k - 1)) := by
        intro heq; rw [heq, haccXt.1] at ha; rcases ha with h1 | ⟨h2a, _⟩ | h3 <;> omega
      have hneT0 : a ≠ BitVec.ofNat 64 (regions.scratch.1 + 448) := by
        intro heq; rw [heq, haccT0.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | h3 <;> omega
      have hneT1 : a ≠ BitVec.ofNat 64 (regions.scratch.1 + 456) := by
        intro heq; rw [heq, haccT1.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | h3 <;> omega
      have hneT2 : a ≠ BitVec.ofNat 64 (regions.scratch.1 + 464) := by
        intro heq; rw [heq, haccT2.1] at ha; rcases ha with h1 | ⟨_, h2b⟩ | h3 <;> omega
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ hneT2, getMem_setPC, getMem_setMem_ne _ _ hneT1, getMem_setPC,
          getMem_setMem_ne _ _ hneT0, getMem_setPC, getMem_setMem_ne _ _ hneXt]
      simp only [getMem_setPC, getMem_setReg]
    have hpe9 : Phase2Env env B muHat s9 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro r c
        have hacc := env.b_access r.isLt c.isLt false
        have hidx : r.val * k + c.val < k * k := by
          have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
          have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
          omega
        rw [hne_save _ (Or.inl (by unfold bAddr; rw [hacc.1]; omega))]; exact hpe.hB r c
      · intro i j hji hik
        have hacc := env.scratch_access (off := 504 + 72 * triIdx i j)
          (muHat_in_scratch (by omega) hji).1 (muHat_in_scratch (by omega) hji).2 false
        have heq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (504 + 72 * triIdx i j) := by
          unfold muHatAddr; rw [mSlot_eq]; omega
        rw [hne_save _ (Or.inr (Or.inr (by rw [heq, hacc.1]; omega)))]; exact hpe.hmu i j hji hik
      · intro j hj
        have hacc := env.scratch_access (off := 128 + 8 * j) (by unfold SCRATCH_BYTES; omega) (by omega) false
        have heq : radAddr regions.scratch.1 j = regions.scratch.1 + (128 + 8 * j) := by unfold radAddr; omega
        rw [hne_save _ (Or.inr (Or.inl (by rw [heq, hacc.1]; omega)))]; exact hpe.hrad j hj
      · simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs0]
      · simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs1]
      · simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs2]
      · simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs3]
      · simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hpe.hs10]
    have hbest9 : BestInv env B s9 best_v :=
      ⟨hbest.hne, hbest.hlat, hbest.hle_col0,
       by simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hbest.hs9],
       fun r => by
         have haccO := env.out_access r.isLt false
         rw [hne_save _ (Or.inl (by rw [haccO.1]; have := r.isLt; omega))]; exact hbest.hout r⟩
    let x_top : Fin k → Int := fun _ => cur
    have hx_top_bd : ∀ i : Fin k, k - 2 < i.val → |x_top i| ≤ boxMax i.val := by
      intro i hi
      have hieq : i.val = k - 1 := by omega
      dsimp only [x_top]; rw [hieq, abs_of_nonneg hcur_nn]
      exact le_trans hcur_le (radVal_le_boxMax (k - 1))
    have hx_top_mem : ∀ i : Fin k, k - 2 < i.val →
        s9.getMem (BitVec.ofNat 64 (xAddr regions.scratch.1 i.val)) = BitVec.ofInt 64 (x_top i) := by
      intro i hi
      have hieq : i.val = k - 1 := by omega
      have hxa : xAddr regions.scratch.1 i.val = regions.scratch.1 + 8 * (k - 1) := by unfold xAddr; omega
      have hne0 : BitVec.ofNat 64 (regions.scratch.1 + 8 * (k - 1)) ≠ BitVec.ofNat 64 (regions.scratch.1 + 448) := by
        apply word_ne_of_toNat_ne; rw [haccXt.1, haccT0.1]; omega
      have hne1 : BitVec.ofNat 64 (regions.scratch.1 + 8 * (k - 1)) ≠ BitVec.ofNat 64 (regions.scratch.1 + 456) := by
        apply word_ne_of_toNat_ne; rw [haccXt.1, haccT1.1]; omega
      have hne2 : BitVec.ofNat 64 (regions.scratch.1 + 8 * (k - 1)) ≠ BitVec.ofNat 64 (regions.scratch.1 + 464) := by
        apply word_ne_of_toNat_ne; rw [haccXt.1, haccT2.1]; omega
      dsimp only [x_top]
      rw [hxa]
      simp only [s9, s8, s7, s6, s5, s4, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ hne2, getMem_setPC, getMem_setMem_ne _ _ hne1, getMem_setPC,
          getMem_setMem_ne _ _ hne0, getMem_setPC, getMem_setMem_self]
      simp only [s3, s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx21]
    have hs9_x20 : s9.getReg .x20 = BitVec.ofNat 64 (k - 2) := by
      simp only [s9, s8, s7, s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hx20]
      rw [bv_sub_one_nat (by omega) (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
    obtain ⟨s10, best1, hdfs, hpc10, hreg10, hmem10, hbest10, hle1, hopt1⟩ :=
      svp_dfs_spec env hcol hmu_valid (k - 2) (by omega) x_top hx_top_bd 673 (by decide) s9 best_v
        hpe9 hbest9 hx_top_mem rfl
        (by simp only [s9, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]) hs9_x20
    have hs10_s0 : s10.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
      rw [hreg10 .x8 (by decide), hpe9.hs0]
    have haccL0 := env.scratch_access (off := 448) (by unfold SCRATCH_BYTES; omega) (by decide) false
    have haccL1 := env.scratch_access (off := 456) (by unfold SCRATCH_BYTES; omega) (by decide) false
    have haccL2 := env.scratch_access (off := 464) (by unfold SCRATCH_BYTES; omega) (by decide) false
    have haL0 : s10.getReg .x8 + signExtend12 448 = BitVec.ofNat 64 (regions.scratch.1 + 448) := by
      rw [hs10_s0]; exact haddrT 448 (by decide)
    have h10 := step_LD_at (regions := regions) (s := s10) (by decide) hpc10 decode_673 haL0 haccL0.2.1 haccL0.2.2.1 haccL0.2.2.2
    set s11 := (s10.setReg .x20 (s10.getMem (BitVec.ofNat 64 (regions.scratch.1 + 448)))).setPC (pcAddr 674)
    have haL1 : s11.getReg .x8 + signExtend12 456 = BitVec.ofNat 64 (regions.scratch.1 + 456) := by
      simp only [s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0]; exact haddrT 456 (by decide)
    have h11 := step_LD_at (regions := regions) (s := s11) (by decide) rfl decode_674 haL1 haccL1.2.1 haccL1.2.2.1 haccL1.2.2.2
    set s12 := (s11.setReg .x21 (s11.getMem (BitVec.ofNat 64 (regions.scratch.1 + 456)))).setPC (pcAddr 675)
    have haL2 : s12.getReg .x8 + signExtend12 464 = BitVec.ofNat 64 (regions.scratch.1 + 464) := by
      simp only [s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs10_s0]; exact haddrT 464 (by decide)
    have h12 := step_LD_at (regions := regions) (s := s12) (by decide) rfl decode_675 haL2 haccL2.2.1 haccL2.2.2.1 haccL2.2.2.2
    set s13 := (s12.setReg .x22 (s12.getMem (BitVec.ofNat 64 (regions.scratch.1 + 464)))).setPC (pcAddr 676)
    have h13 := step_ADDI (regions := regions) (s := s13) (by decide) rfl decode_676
    set s14 := (s13.setReg .x21 (s13.getReg .x21 + signExtend12 1)).setPC (pcAddr 677)
    have h14 := step_JAL (regions := regions) (s := s14) (target := 664) (by decide) (by decide) rfl decode_677 (by decide)
    set s15 := (s14.setReg .x0 (pcAddr 678)).setPC (pcAddr 664)
    have hs15_eq : s15 = s14.setPC (pcAddr 664) := rfl
    have hT_pres : ∀ (off : Nat), 448 ≤ off → off < SCRATCH_BYTES →
        s10.getMem (BitVec.ofNat 64 (regions.scratch.1 + off)) = s9.getMem (BitVec.ofNat 64 (regions.scratch.1 + off)) := by
      intro off h448 hoff
      apply hmem10; right; right; right
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    have hT0_val : s10.getMem (BitVec.ofNat 64 (regions.scratch.1 + 448)) = BitVec.ofNat 64 (k - 1) := by
      rw [hT_pres 448 (by decide) (by unfold SCRATCH_BYTES; omega)]
      have hne1 : BitVec.ofNat 64 (regions.scratch.1 + 448) ≠ BitVec.ofNat 64 (regions.scratch.1 + 456) := by
        apply word_ne_of_toNat_ne; rw [haccT0.1, haccT1.1]; omega
      have hne2 : BitVec.ofNat 64 (regions.scratch.1 + 448) ≠ BitVec.ofNat 64 (regions.scratch.1 + 464) := by
        apply word_ne_of_toNat_ne; rw [haccT0.1, haccT2.1]; omega
      simp only [s9, s8, s7, s6, s5, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ hne2, getMem_setPC, getMem_setMem_ne _ _ hne1, getMem_setPC, getMem_setMem_self]
      simp only [s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx20]
    have hT1_val : s10.getMem (BitVec.ofNat 64 (regions.scratch.1 + 456)) = BitVec.ofInt 64 cur := by
      rw [hT_pres 456 (by decide) (by unfold SCRATCH_BYTES; omega)]
      have hne2 : BitVec.ofNat 64 (regions.scratch.1 + 456) ≠ BitVec.ofNat 64 (regions.scratch.1 + 464) := by
        apply word_ne_of_toNat_ne; rw [haccT1.1, haccT2.1]; omega
      simp only [s9, s8, s7, s6, getMem_setPC, getMem_setReg]
      rw [getMem_setMem_ne _ _ hne2, getMem_setPC, getMem_setMem_self]
      simp only [s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx21]
    have hT2_val : s10.getMem (BitVec.ofNat 64 (regions.scratch.1 + 464)) = BitVec.ofInt 64 (radVal (k - 1)) := by
      rw [hT_pres 464 (by decide) (by unfold SCRATCH_BYTES; omega)]
      simp only [s9, s8, s7, getMem_setPC, getMem_setReg, getMem_setMem_self]
      simp only [s6, s5, s4, s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_eq, reduceCtorEq, ite_false, hx22]
    have hpe15 : Phase2Env env B muHat s15 :=
      phase2Env_of_memDfs (lvl := k - 2) (by omega) hpe9 hmem10
        (by simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; exact hreg10 .x8 (by decide))
        (by simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; exact hreg10 .x9 (by decide))
        (by simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; exact hreg10 .x18 (by decide))
        (by simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; exact hreg10 .x19 (by decide))
        (by simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false]; exact hreg10 .x26 (by decide))
    have hbest15 : BestInv env B s15 best1 :=
      ⟨hbest10.hne, hbest10.hlat, hbest10.hle_col0,
       by simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hbest10.hs9],
       hbest10.hout⟩
    have hs15_x20 : s15.getReg .x20 = BitVec.ofNat 64 (k - 1) := by
      simp only [hs15_eq, s14, s13, s12, s11, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact hT0_val
    have hs15_x21 : s15.getReg .x21 = BitVec.ofInt 64 (cur + 1) := by
      simp only [hs15_eq, s14, s13, s12, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
      change s10.getMem _ + signExtend12 1 = _
      rw [hT1_val]; exact bv_ofInt_add_one cur
    have hs15_x22 : s15.getReg .x22 = BitVec.ofInt 64 (radVal (k - 1)) := by
      simp only [hs15_eq, s14, s13, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]; exact hT2_val
    obtain ⟨t, best2, hrest, hpc_t, hbest_t, hle2, hopt2⟩ :=
      ih (cur + 1) (by omega) (by omega) s15 best1 hpe15 hbest15 rfl hs15_x20 hs15_x21 hs15_x22
    have hruns_pre := ((((((((h0.trans h1).trans h2).trans h3).trans h4).trans h5).trans h6).trans h7).trans h8)
    have hruns_post := ((((h10.trans h11).trans h12).trans h13).trans h14)
    refine ⟨t, best2, (((hruns_pre.trans hdfs).trans hruns_post).trans hrest).weaken ?_,
      hpc_t, hbest_t, le_trans hle2 hle1, ?_⟩
    · have : (dfsCycles (k - 2) + 15) * (rem' + 1) = (dfsCycles (k - 2) + 15) * rem' + (dfsCycles (k - 2) + 15) := by ring
      omega
    · intro x' hx'_lo hx'_hi hx'_box hne'
      by_cases heq : x' ⟨k - 1, by omega⟩ = cur
      · have hx'_tail : ∀ i : Fin k, k - 2 < i.val → x' i = x_top i := by
          intro i hi; have hlt := i.isLt
          have hieq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hieq]; exact heq
        exact le_trans hle2 (hopt1 x' hx'_tail hx'_box hne')
      · exact hopt2 x' (by omega) hx'_hi hx'_box hne'

private lemma svp_halt_spec {p k : Nat} {regions : MemoryRegions} (_env : ValidEnv p k regions)
    {s : State} (hpc : s.pc = pcAddr 678) :
    ∃ t : State,
      RunsLe regions s t 2 ∧
      t.pc = pcAddr 680 ∧
      t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧
      MemEq s t := by
  have h0 := step_ADDI (regions := regions) (s := s) (by decide) hpc decode_678
  set s1 := (s.setReg .x5 (s.getReg .x0 + signExtend12 1)).setPC (pcAddr 679)
  have h1 := step_ADDI (regions := regions) (s := s1) (by decide) rfl decode_679
  set s2 := (s1.setReg .x10 (s1.getReg .x0 + signExtend12 0)).setPC (pcAddr 680)
  refine ⟨s2, (h0.trans h1).weaken (by decide), rfl, ?_, ?_, fun _ => rfl⟩
  · simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
  · simp only [s2, s1, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide

/-- Tight cycle bound for Phase 2 top-level search across all `2 ≤ k ≤ 8`. -/
private lemma top_cycles_bound {k : Nat} (hk1 : 1 < k) (hk8 : k ≤ 8) :
    (dfsCycles (k - 2) + 15) * ((radVal (k - 1)).toNat + 1) + 120 ≤ 290000000 := by
  interval_cases k <;> decide

/-! ## 5. End-to-End Master Theorem (`exact_svp_run`) -/

/-- Master deterministic certification theorem for native RV64IM `(5/6)`-LLL + Exact SVP
    across all `1 ≤ k ≤ p ≤ 8`, within `2_550_000_000` cycles, `56,128` bits of space,
    and Cohn–Elkies Hermite multiplier `γ = 8839 / 6250 = 1.41424`! -/
theorem exact_svp_run {p k W : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp8 : p ≤ 8)
    (hW : 2550000000 ≤ W) (basis : Basis k) (hinput : RiscvDimensionInput p basis) :
    let result := Riscv.execute image W (riscvDimensionInitial p image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN)
      (some (dimensionRegions p k image SPACE_BOUND GAMMA_NUM GAMMA_DEN))
    result.exit = .success ∧
      HermiteShortVector GAMMA_NUM GAMMA_DEN basis
        (riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN result.state) ∧
      result.cycles ≤ W := by
  set regions := dimensionRegions p k image SPACE_BOUND GAMMA_NUM GAMMA_DEN
  have env : ValidEnv p k regions := ⟨hk0, hkp, hp8, rfl⟩
  set s0 := riscvDimensionInitial p image basis SPACE_BOUND GAMMA_NUM GAMMA_DEN
  have hk8 : k ≤ 8 := Nat.le_trans hkp hp8
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hk0 hkp
  have how : outputLimbs p GAMMA_NUM GAMMA_DEN = 1 := outputLimbs_dim8 hp0 hp8
  have hsb := env.scratch_end_lt
  obtain ⟨Bfin, s497, hlll, hpc497, hdet_f, hdet_abs_f, hlat_f, hcol_f, hgs_f, hred_f,
      hB497, hM497, hout497, hs0_497, hs1_497, hs2_497, hs3_497⟩ :=
    lll_to_exact_svp hk0 hkp hp8 basis hinput
  have hsvp : ∃ (t : State) (v_out : Vector k),
      RunsLe regions s497 t 294000000 ∧
      t.pc = pcAddr 680 ∧
      t.getReg .x5 = 1 ∧
      t.getReg .x10 = 0 ∧
      v_out ≠ 0 ∧
      InLattice Bfin v_out ∧
      squaredNorm v_out ≤ squaredNorm (fun r => Bfin r ⟨0, hk0⟩) ∧
      (∀ v : Vector k, v ≠ 0 → InLattice Bfin v → squaredNorm v_out ≤ squaredNorm v) ∧
      (∀ r : Fin k, t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * r.val)) = BitVec.ofInt 64 (v_out r)) := by
    by_cases hk1 : k = 1
    · have h0 := step_ADDI (regions := regions) (s := s497) (by decide) hpc497 decode_593
      set s498 := (s497.setReg .x5 (s497.getReg .x0 + signExtend12 1)).setPC (pcAddr 594)
      have h1 := step_BGE_taken (regions := regions) (s := s498) (target := 678) (by decide) (by decide) rfl decode_594 (by decide)
        (by
          have hx5 : s498.getReg .x5 = BitVec.ofNat 64 1 := by
            simp only [s498, getReg_setPC, getReg_setReg_eq, ite_true, getReg_x0]; decide
          have hx9 : s498.getReg .x9 = BitVec.ofNat 64 1 := by
            simp only [s498, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_497, hk1]
          rw [hx5, hx9]; exact bge_ge_true (by decide) (by decide) le_rfl)
      obtain ⟨t, hhalt, hpc_t, ht5, ht10, hmem_t⟩ := svp_halt_spec env (s := s498.setPC (pcAddr 678)) rfl
      let v0 : Vector k := fun r => Bfin r ⟨0, hk0⟩
      have hv0_ne : v0 ≠ 0 := by
        intro hzero; apply hdet_f
        exact Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk0⟩ (fun r => congrFun hzero r)
      have hv0_lat : InLattice Bfin v0 := by
        refine ⟨fun c => if c = ⟨0, hk0⟩ then 1 else 0, fun r => ?_⟩
        rw [Finset.sum_eq_single ⟨0, hk0⟩]
        · simp [v0]
        · intro c _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hv0_min : ∀ v : Vector k, v ≠ 0 → InLattice Bfin v → squaredNorm v0 ≤ squaredNorm v := by
        intro v hv_ne ⟨x, hx⟩
        have hx0_ne : x ⟨0, hk0⟩ ≠ 0 := by
          intro hx0; apply hv_ne; funext r; rw [hx r]
          apply Finset.sum_eq_zero; intro c _
          have hce : c = ⟨0, hk0⟩ := Fin.ext (by omega)
          rw [hce, hx0, mul_zero]
        have hv_eq : ∀ r : Fin k, v r = Bfin r ⟨0, hk0⟩ * x ⟨0, hk0⟩ := by
          intro r; rw [hx r]
          rw [Finset.sum_eq_single ⟨0, hk0⟩]
          · intro c _ hne; exfalso; exact hne (Fin.ext (by omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        unfold squaredNorm
        apply Finset.sum_le_sum; intro r _
        rw [hv_eq r, mul_pow]
        have hxsq : 1 ≤ (x ⟨0, hk0⟩) ^ 2 := by
          have : 0 < (x ⟨0, hk0⟩) ^ 2 := sq_pos_of_ne_zero hx0_ne
          omega
        nlinarith [sq_nonneg (Bfin r ⟨0, hk0⟩)]
      refine ⟨t, v0, (((h0.trans h1).trans hhalt)).weaken (by decide), hpc_t, ht5, ht10,
        hv0_ne, hv0_lat, le_rfl, hv0_min, fun r => (hmem_t _).trans (hout497 r)⟩
    · have hk1_gt : 1 < k := by omega
      obtain ⟨s543, hp1, hpc543, hB543, hout543, hmu543, hmu_valid, hmu_approx,
          hs0_543, hs1_543, hs2_543, hs3_543⟩ :=
        precompute_muHat_spec env hk1_gt hdet_f hgs_f hred_f hB497 (hM497 hk1_gt) hout497
          hpc497 hs0_497 hs1_497 hs2_497 hs3_497
      let v0 : Vector k := fun r => Bfin r ⟨0, hk0⟩
      have h543 := step_ADDI (regions := regions) (s := s543) (by decide) hpc543 decode_631
      set s544 := (s543.setReg .x25 (s543.getReg .x0 + signExtend12 0)).setPC (pcAddr 632)
      have h544 := step_ADDI (regions := regions) (s := s544) (by decide) rfl decode_632
      set s545 := (s544.setReg .x20 (s544.getReg .x0 + signExtend12 0)).setPC (pcAddr 633)
      obtain ⟨s553, hns, hpc553, hreg553, hmem553, hx25_553⟩ :=
        init_ns_loop env (v := v0) k le_rfl s545 hout543 rfl
          (by simp only [s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_543])
          (by simp only [s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_543])
          (by simp only [Nat.sub_self, s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide)
          (by simp only [Nat.sub_self, s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]
              have hempty : Finset.univ.filter (fun r : Fin k => r.val < 0) = ∅ := by ext r; simp
              rw [hempty, Finset.sum_empty]; decide)
      have hs553_s0 : s553.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
        rw [hreg553 .x8 (by decide)]; simp only [s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs0_543]
      obtain ⟨s571, hrad_run, hpc571, hreg571, hmem571, hx26_571, hrad571⟩ :=
        init_rad_spec env hpc553 hs553_s0
      have hs571_s0 : s571.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
        rw [hreg571 .x8 (by decide), hs553_s0]
      have hs571_s1 : s571.getReg .x9 = BitVec.ofNat 64 k := by
        rw [hreg571 .x9 (by decide), hreg553 .x9 (by decide)]
        simp only [s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs1_543]
      have hs571_s2 : s571.getReg .x18 = BitVec.ofNat 64 (DIMENSION_INPUT_BASE + 8) := by
        rw [hreg571 .x18 (by decide), hreg553 .x18 (by decide)]
        simp only [s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs2_543]
      have hs571_s3 : s571.getReg .x19 = BitVec.ofNat 64 regions.output.1 := by
        rw [hreg571 .x19 (by decide), hreg553 .x19 (by decide)]
        simp only [s545, s544, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs3_543]
      have hs571_x25 : s571.getReg .x25 = BitVec.ofInt 64 (squaredNorm v0) := by
        rw [hreg571 .x25 (by decide), hx25_553]
      have h571 := step_ADDI (regions := regions) (s := s571) (by decide) hpc571 decode_659
      set s572 := (s571.setReg .x20 (s571.getReg .x9 + signExtend12 (-1))).setPC (pcAddr 660)
      have h572 := step_SLLI (regions := regions) (s := s572) (by decide) rfl decode_660
      set s573 := (s572.setReg .x5 (s572.getReg .x20 <<< (3 : Nat))).setPC (pcAddr 661)
      have h573 := step_ADD (regions := regions) (s := s573) (by decide) rfl decode_661
      set s574 := (s573.setReg .x5 (s573.getReg .x8 + s573.getReg .x5)).setPC (pcAddr 662)
      have haccRt := env.scratch_access (off := 128 + 8 * (k - 1)) (by unfold SCRATCH_BYTES; omega) (by omega) false
      have hs572_x20 : s572.getReg .x20 = BitVec.ofNat 64 (k - 1) := by
        simp only [s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs571_s1]
        exact bv_sub_one_nat (by omega) (by omega)
      have haddrRt : s574.getReg .x5 + signExtend12 128 = BitVec.ofNat 64 (regions.scratch.1 + (128 + 8 * (k - 1))) := by
        simp only [s574, s573, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, hs572_x20]
        have h8_572 : s572.getReg .x8 = BitVec.ofNat 64 regions.scratch.1 := by
          simp only [s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs571_s0]
        rw [h8_572, bv_shl3_small (by omega), bv_add_small (by unfold SCRATCH_BYTES at hsb; omega),
            show (128 : BitVec 12) = BitVec.ofNat 12 128 from rfl,
            addr_add_imm (base := regions.scratch.1 + 8 * (k - 1)) (off := 128)
              (by unfold SCRATCH_BYTES at hsb; omega) (by decide)]
        exact congrArg (BitVec.ofNat 64) (by omega)
      have h574 := step_LD_at (regions := regions) (s := s574) (by decide) rfl decode_662 haddrRt haccRt.2.1 haccRt.2.2.1 haccRt.2.2.2
      set s575 := (s574.setReg .x22 (s574.getMem (BitVec.ofNat 64 (regions.scratch.1 + (128 + 8 * (k - 1)))))).setPC (pcAddr 663)
      have h575 := step_ADDI (regions := regions) (s := s575) (by decide) rfl decode_663
      set s576 := (s575.setReg .x21 (s575.getReg .x0 + signExtend12 0)).setPC (pcAddr 664)
      have hdisj := env.regions_disjoint
      have hpe576 : Phase2Env env Bfin (muHatOf Bfin) s576 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro r c
          have hacc := env.b_access r.isLt c.isLt false
          have hidx : r.val * k + c.val < k * k := by
            have h1' : (r.val + 1) * k ≤ k * k := Nat.mul_le_mul_right k (by omega)
            have h2' : r.val * k + k = (r.val + 1) * k := by rw [Nat.succ_mul]
            omega
          change s571.getMem _ = _
          rw [hmem571 _ (by unfold bAddr; rw [hacc.1]; omega), hmem553 _]; exact hB543 r c
        · intro i j hji hik
          have hacc := env.scratch_access (off := 504 + 72 * triIdx i j)
            (muHat_in_scratch (by omega) hji).1 (muHat_in_scratch (by omega) hji).2 false
          have heq : muHatAddr regions.scratch.1 i j = regions.scratch.1 + (504 + 72 * triIdx i j) := by
            unfold muHatAddr; rw [mSlot_eq]; omega
          change s571.getMem _ = _
          rw [hmem571 _ (by rw [heq, hacc.1]; omega), hmem553 _]; exact hmu543 i j hji hik
        · intro j hj; exact hrad571 j hj
        · simp only [s576, s575, s574, s573, s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs571_s0]
        · simp only [s576, s575, s574, s573, s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs571_s1]
        · simp only [s576, s575, s574, s573, s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs571_s2]
        · simp only [s576, s575, s574, s573, s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs571_s3]
        · simp only [s576, s575, s574, s573, s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hx26_571]
      have hv0_ne : v0 ≠ 0 := by
        intro hzero; apply hdet_f
        exact Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk0⟩ (fun r => congrFun hzero r)
      have hv0_lat : InLattice Bfin v0 := by
        refine ⟨fun c => if c = ⟨0, hk0⟩ then 1 else 0, fun r => ?_⟩
        rw [Finset.sum_eq_single ⟨0, hk0⟩]
        · simp [v0]
        · intro c _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbest576 : BestInv env Bfin s576 v0 :=
        ⟨hv0_ne, hv0_lat, le_rfl,
         by simp only [s576, s575, s574, s573, s572, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs571_x25],
         fun r => by
           have haccO := env.out_access r.isLt false
           change s571.getMem _ = _
           rw [hmem571 _ (by rw [haccO.1]; have := r.isLt; omega), hmem553 _]; exact hout543 r⟩
      have hs576_x20 : s576.getReg .x20 = BitVec.ofNat 64 (k - 1) := by
        simp only [s576, s575, s574, s573, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, hs572_x20]
      have hs576_x21 : s576.getReg .x21 = BitVec.ofInt 64 0 := by
        simp only [s576, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true, getReg_x0]; decide
      have hs576_x22 : s576.getReg .x22 = BitVec.ofInt 64 (radVal (k - 1)) := by
        simp only [s576, s575, getReg_setPC, getReg_setReg_eq, reduceCtorEq, ite_false, ite_true]
        change s571.getMem _ = _
        simpa [radAddr, Nat.add_assoc] using hrad571 (k - 1) (by omega)
      have hrad_nn := radVal_nonneg (k - 1)
      obtain ⟨s590, best_v, htop, hpc590, hbest590, _, hopt_box⟩ :=
        top_loop_spec env hk1_gt hcol_f hmu_valid ((radVal (k - 1)).toNat + 1) 0
          (by omega) le_rfl s576 v0 hpe576 hbest576 rfl hs576_x20 hs576_x21 hs576_x22
      obtain ⟨t, hhalt, hpc_t, ht5, ht10, hmem_t⟩ := svp_halt_spec env hpc590
      have hmin_all : ∀ v : Vector k, v ≠ 0 → InLattice Bfin v → squaredNorm best_v ≤ squaredNorm v := by
        -- Pick a globally shortest nonzero vector `v_min = mulVecInt Bfin x_min` by well-ordering of ℕ!
        classical
        have hex_nat : ∃ n : Nat, ∃ w : Vector k, w ≠ 0 ∧ InLattice Bfin w ∧ squaredNorm w = (n : Int) :=
          ⟨(squaredNorm v0).toNat, v0, hv0_ne, hv0_lat, (Int.toNat_of_nonneg (squaredNorm_nonneg v0)).symm⟩
        let nmin := Nat.find hex_nat
        obtain ⟨vmin, hvmin_ne, ⟨xmin, hxmin⟩, hvmin_sq⟩ := Nat.find_spec hex_nat
        have hvmin_eq : vmin = mulVecInt Bfin xmin := funext hxmin
        have hvmin_min : ∀ w : Vector k, w ≠ 0 → InLattice Bfin w → squaredNorm (mulVecInt Bfin xmin) ≤ squaredNorm w := by
          intro w hw_ne hw_lat
          have hnn := squaredNorm_nonneg w
          have hge : nmin ≤ (squaredNorm w).toNat :=
            Nat.find_min' hex_nat ⟨w, hw_ne, hw_lat, (Int.toNat_of_nonneg hnn).symm⟩
          have h1 : (nmin : Int) ≤ squaredNorm w := by omega
          rw [← hvmin_eq, hvmin_sq]; exact h1
        have hbox := box_contains_shortest hk0 hk8 hdet_f hred_f hmu_valid hmu_approx
          (x := xmin) (hvmin_eq ▸ hvmin_ne) hvmin_min
        have hbest_le_min : squaredNorm best_v ≤ squaredNorm (mulVecInt Bfin xmin) := by
          rcases hbox with hbox_pos | hbox_neg
          · have htop_c := hbox_pos ⟨k - 1, by omega⟩ le_rfl
            simp only [ite_true] at htop_c
            have hbox_lo : InBoxUpTo (muHatOf Bfin) xmin (k - 2) := fun j hj => hbox_pos j (by omega)
            exact hopt_box xmin htop_c.1 htop_c.2 hbox_lo (hvmin_eq ▸ hvmin_ne)
          · let nx : Fin k → Int := fun j => -xmin j
            have htop_c := hbox_neg ⟨k - 1, by omega⟩ le_rfl
            simp only [ite_true] at htop_c
            have hbox_lo : InBoxUpTo (muHatOf Bfin) nx (k - 2) := fun j hj => hbox_neg j (by omega)
            have hnv_eq : mulVecInt Bfin nx = fun r => -vmin r := by rw [hvmin_eq]; exact mulVecInt_neg Bfin xmin
            have hnv_ne : mulVecInt Bfin nx ≠ 0 := by
              intro h0; apply hvmin_ne; funext r
              have hr := congrFun (hnv_eq.symm.trans h0) r
              change -vmin r = 0 at hr
              exact neg_eq_zero.mp hr
            have hle_n := hopt_box nx htop_c.1 htop_c.2 hbox_lo hnv_ne
            rw [hnv_eq, squaredNorm_neg, hvmin_eq] at hle_n
            exact hle_n
        intro v hv_ne hv_lat
        exact le_trans hbest_le_min (hvmin_min v hv_ne hv_lat)
      have hruns_p2 := (((((((((h543.trans h544).trans hns).trans hrad_run).trans h571).trans h572).trans h573).trans h574).trans h575).trans htop).trans hhalt
      have htc := top_cycles_bound hk1_gt hk8
      refine ⟨t, best_v, (hp1.trans hruns_p2).weaken (by omega), hpc_t, ht5, ht10,
        hbest590.hne, hbest590.hlat, hbest590.hle_col0, hmin_all,
        fun r => (hmem_t _).trans (hbest590.hout r)⟩
  obtain ⟨t, v_out, hsvp_run, hpc_t, ht5, ht10, hv_ne, hv_lat, hv_le0, hv_min, hout_t⟩ := hsvp
  have hfull_run : RunsLe regions s0 t 2549000000 :=
    (hlll.trans hsvp_run).weaken (by decide)
  have hfetch : fetch image t = some (.base .ECALL) :=
    fetch_of_code image t 680 _ (by decide) hpc_t decode_680
  obtain ⟨hexit, hstate, hcyc⟩ := hfull_run.halt_success (W := W) hfetch ht5 ht10 (by omega)
  refine ⟨hexit, ?_, hcyc⟩
  rw [hstate]
  have hout_eq : riscvDimensionOutput p k GAMMA_NUM GAMMA_DEN t = v_out := by
    funext r
    unfold riscvDimensionOutput
    simp only [how, mul_one]
    have hbase_eq : riscvDimensionOutputBase p k = regions.output.1 := by
      simp [regions, dimensionRegions]
    rw [hbase_eq]
    have hdec : decodeSigned 1 (fun j => t.getMem (BitVec.ofNat 64 (regions.output.1 + 8 * (r.val + j)))) =
        decodeSigned 1 (signedLimb (v_out r)) := by
      simp only [decodeSigned, Nat.add_zero, signedLimb, hout_t r]
    rw [hdec]
    have hv_lt41 : squaredNorm v_out < 2 ^ 41 :=
      lt_of_le_of_lt hv_le0 (squaredNorm_col0_lt hk0 hcol_f)
    have habs : |v_out r| < (2 : Int) ^ 21 := abs_lt_of_squaredNorm_lt hv_lt41 r
    have hlo : -(2 : Int) ^ (64 * 1 - 1) ≤ v_out r := by
      have h1 := (abs_lt.mp habs).1; norm_num at h1 ⊢; linarith
    have hhi : v_out r < (2 : Int) ^ (64 * 1 - 1) := by
      have h1 := (abs_lt.mp habs).2; norm_num at h1 ⊢; linarith
    exact decodeSigned_signedLimb (by decide) (v_out r) hlo hhi
  rw [hout_eq]
  refine ⟨hv_ne, hlat_f v_out hv_lat, ?_⟩
  have hb := hermite_bound_of_shortest hk0 hk8 Bfin hdet_f v_out hv_min
  unfold HermiteLengthBound at hb ⊢
  unfold GAMMA_NUM GAMMA_DEN
  have hdetR : |(Bfin.det : ℝ)| = |(basis.det : ℝ)| := by exact_mod_cast hdet_abs_f
  rw [← hdetR]
  exact hb

end HermiteSVP.LLL.ExactSVP
