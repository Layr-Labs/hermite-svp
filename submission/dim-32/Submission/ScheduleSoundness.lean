import Submission.IntervalCompose

/-!
# 3-Opcode DP-Tree Schedule Compiler and Soundness Meta-Theorem

Defines the 3-opcode AEPS instruction set (`AepsOp`: `lll`, `primalSvp`, `dualSvp`),
the recursive DP-tree IR (`AepsTree`: `id`, `lll`, `svp`, `dual`, `left`, `right`),
the compiler `compile (isDual : Bool) (a c : ℕ) : AepsTree → List AepsOp`,
the normalized per-dimension Hermite loss `gamma R t`, and the main soundness theorem
`compile_sound` — purely in terms of `IntervalCompose.windowDet` on the primal basis `B`,
never constructing `dualBasisR`.
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.ScheduleSoundness

open HermiteSVP.Compose

/-! ## 1. Opcodes, DP-Tree IR, Compiler, and Loss Function -/

/-- The three primitive window operations on a basis `B : Matrix (Fin N) (Fin N) ℤ`. -/
inductive AepsOp : Type
  | lll (a c : ℕ)
  | primalSvp (a c : ℕ)
  | dualSvp (a c : ℕ)
  deriving Repr, DecidableEq

/-- Recursive DP-tree schedule IR for AEPS-style sublattice composition. -/
inductive AepsTree : Type
  | id (n : ℕ)
  | lll (n r : ℕ)
  | svp (n : ℕ)
  | dual (n r : ℕ) (t : AepsTree)
  | left (n p r : ℕ) (t1 t2 : AepsTree)
  | right (n p r : ℕ) (t1 t2 : AepsTree)
  deriving Repr, DecidableEq

/-- Input window dimension `n = c - a`. -/
def AepsTree.dim : AepsTree → ℕ
  | .id n => n
  | .lll n _ => n
  | .svp n => n
  | .dual n _ _ => n
  | .left n _ _ _ _ => n
  | .right n _ _ _ _ => n

/-- Output target rank `r`. -/
def AepsTree.rank : AepsTree → ℕ
  | .id n => n
  | .lll _ r => r
  | .svp _ => 1
  | .dual _ r _ => r
  | .left _ _ r _ _ => r
  | .right _ _ r _ _ => r

/-- Well-formedness predicate for `AepsTree`. -/
def AepsTree.WF : AepsTree → Prop
  | .id n => 1 ≤ n
  | .lll n r => 1 ≤ r ∧ r ≤ n
  | .svp n => 1 ≤ n
  | .dual n r t => 1 ≤ r ∧ r < n ∧ t.dim = n ∧ t.rank = n - r ∧ t.WF
  | .left n p r t1 t2 =>
      1 ≤ r ∧ r < p ∧ p < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = p ∧ t2.rank = r ∧
      t1.WF ∧ t2.WF
  | .right n p r t1 t2 =>
      1 ≤ p ∧ p < r ∧ r < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = n - p ∧ t2.rank = r - p ∧
      t1.WF ∧ t2.WF

/-- Compile a DP-tree node on window `[a, c)` into a linear list of 3-opcode instructions. -/
def compile (isDual : Bool) (a c : ℕ) : AepsTree → List AepsOp
  | .id _ => []
  | .lll _ _ => [.lll a c]
  | .svp _ => [.lll a c, if isDual then .dualSvp a c else .primalSvp a c]
  | .dual _ _ t => compile (!isDual) a c t
  | .left _ p _ t1 t2 =>
      if !isDual then
        compile false a c t1 ++ compile false a (a + p) t2
      else
        compile true a c t1 ++ compile true (c - p) c t2
  | .right _ p _ t1 t2 =>
      if !isDual then
        compile false a c t1 ++ compile false (a + p) c t2
      else
        compile true a c t1 ++ compile true a (c - p) t2

/-- Normalized per-dimension loss factor `γ(t)` such that
`windowDet B' a (a + r) ^ (1 / r) ≤ γ(t) * windowDet B a c ^ (1 / n)`. -/
noncomputable def gamma (R : ℕ → ℝ) : AepsTree → ℝ
  | .id _ => 1
  | .lll n r => (50 / 37 : ℝ) ^ (((n - r : ℕ) : ℝ) / 4)
  | .svp n => R n
  | .dual n r t => (gamma R t) ^ (((n - r : ℕ) : ℝ) / (r : ℝ))
  | .left _ _ _ t1 t2 => gamma R t1 * gamma R t2
  | .right n p r t1 t2 =>
      (gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ)) *
      (gamma R t2) ^ (((r - p : ℕ) : ℝ) / (r : ℝ))

theorem gamma_nonneg {R : ℕ → ℝ} (hR : ∀ n, 0 ≤ R n) : ∀ t : AepsTree, 0 ≤ gamma R t
  | .id _ => by simp [gamma]
  | .lll _ _ => Real.rpow_nonneg (by norm_num) _
  | .svp n => hR n
  | .dual _ _ t => Real.rpow_nonneg (gamma_nonneg hR t) _
  | .left _ _ _ t1 t2 => mul_nonneg (gamma_nonneg hR t1) (gamma_nonneg hR t2)
  | .right _ _ _ t1 t2 =>
      mul_nonneg (Real.rpow_nonneg (gamma_nonneg hR t1) _)
                 (Real.rpow_nonneg (gamma_nonneg hR t2) _)

theorem gamma_pos {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) : ∀ t : AepsTree, 0 < gamma R t
  | .id _ => by simp [gamma]
  | .lll _ _ => Real.rpow_pos_of_pos (by norm_num) _
  | .svp n => hR n
  | .dual _ _ t => Real.rpow_pos_of_pos (gamma_pos hR t) _
  | .left _ _ _ t1 t2 => mul_pos (gamma_pos hR t1) (gamma_pos hR t2)
  | .right _ _ _ t1 t2 =>
      mul_pos (Real.rpow_pos_of_pos (gamma_pos hR t1) _)
              (Real.rpow_pos_of_pos (gamma_pos hR t2) _)

/-! ## 2. Oracle Specification and Sequential Execution -/

/-- Specification of a single primitive window operation `op` transforming `B ↦ B'`. -/
def OpSpec (N : ℕ) (R : ℕ → ℝ) (op : AepsOp) (B B' : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  match op with
  | .lll a c =>
      UnimodularOnWindow B B' a c ∧
      (∀ i j, a ≤ i → i < j → j < c →
        ∀ (hi : i < N) (hj : j < N),
          (gsNormSq B' ⟨i, hi⟩ : ℝ) ≤ (50 / 37 : ℝ) ^ (j - i) * (gsNormSq B' ⟨j, hj⟩ : ℝ))
  | .primalSvp a c =>
      ∃ (ha : a ≤ N) (h1 : a + 1 ≤ N) (hc : c ≤ N),
        UnimodularOnWindow B B' a c ∧
        windowDet B' a (a + 1) ha h1 ≤
          R (c - a) * (windowDet B a c ha hc) ^ ((1 : ℝ) / ((c - a : ℕ) : ℝ))
  | .dualSvp a c =>
      ∃ (ha : a ≤ N) (h1 : c - 1 ≤ N) (hc : c ≤ N),
        UnimodularOnWindow B B' a c ∧
        windowDet B' a (c - 1) ha h1 ≤
          R (c - a) * (windowDet B a c ha hc) ^ (((c - a - 1 : ℕ) : ℝ) / ((c - a : ℕ) : ℝ))

/-- Every opcode operates unimodularly inside its declared window. -/
def AepsOp.within (a c : ℕ) : AepsOp → Prop
  | .lll a' c' => a ≤ a' ∧ c' ≤ c
  | .primalSvp a' c' => a ≤ a' ∧ c' ≤ c
  | .dualSvp a' c' => a ≤ a' ∧ c' ≤ c

private theorem AepsOp.within_mono {a a' c' c : ℕ} {op : AepsOp}
    (h : op.within a' c') (ha : a ≤ a') (hc : c' ≤ c) : op.within a c := by
  cases op <;> exact ⟨ha.trans h.1, h.2.trans hc⟩

private theorem windowDet_eq_of_eq {N a1 c1 a2 c2 : ℕ} (B : Matrix (Fin N) (Fin N) ℤ)
    (ha1 : a1 ≤ N) (hc1 : c1 ≤ N) (ha2 : a2 ≤ N) (hc2 : c2 ≤ N)
    (ha : a1 = a2) (hc : c1 = c2) :
    windowDet B a1 c1 ha1 hc1 = windowDet B a2 c2 ha2 hc2 := by
  subst ha; subst hc; rfl

theorem OpSpec.unimod_of_within {N a c : ℕ} {R : ℕ → ℝ} {op : AepsOp}
    {B B' : Matrix (Fin N) (Fin N) ℤ} (h : OpSpec N R op B B') (hw : op.within a c) :
    UnimodularOnWindow B B' a c := by
  cases op with
  | lll a' c' => exact h.1.mono hw.1 hw.2
  | primalSvp a' c' =>
      obtain ⟨_, _, _, hu, _⟩ := h
      exact hu.mono hw.1 hw.2
  | dualSvp a' c' =>
      obtain ⟨_, _, _, hu, _⟩ := h
      exact hu.mono hw.1 hw.2

/-- Total oracle executing any list of `AepsOp` sequentially on full-rank bases. -/
def Oracle (N : ℕ) (R : ℕ → ℝ) : Prop :=
  ∀ (op : AepsOp) (B : Matrix (Fin N) (Fin N) ℤ), FullRank B →
    ∃ B' : Matrix (Fin N) (Fin N) ℤ, OpSpec N R op B B'

/-- Relational sequential execution of a list of opcodes. -/
inductive ExecOps (N : ℕ) (R : ℕ → ℝ) :
    List AepsOp → Matrix (Fin N) (Fin N) ℤ → Matrix (Fin N) (Fin N) ℤ → Prop
  | nil (B : Matrix (Fin N) (Fin N) ℤ) : ExecOps N R [] B B
  | cons {op : AepsOp} {ops : List AepsOp} {B B1 B2 : Matrix (Fin N) (Fin N) ℤ}
      (h1 : OpSpec N R op B B1) (h2 : ExecOps N R ops B1 B2) :
      ExecOps N R (op :: ops) B B2

theorem ExecOps.append {N : ℕ} {R : ℕ → ℝ} {ops1 ops2 : List AepsOp}
    {B1 B2 B3 : Matrix (Fin N) (Fin N) ℤ}
    (h1 : ExecOps N R ops1 B1 B2) (h2 : ExecOps N R ops2 B2 B3) :
    ExecOps N R (ops1 ++ ops2) B1 B3 := by
  induction h1 with
  | nil => exact h2
  | cons hstep _ ih => exact ExecOps.cons hstep (ih h2)

private theorem ExecOps.split_append {N : ℕ} {R : ℕ → ℝ}
    {ops1 ops2 : List AepsOp} {B B' : Matrix (Fin N) (Fin N) ℤ}
    (h : ExecOps N R (ops1 ++ ops2) B B') :
    ∃ Bm, ExecOps N R ops1 B Bm ∧ ExecOps N R ops2 Bm B' := by
  induction ops1 generalizing B with
  | nil => exact ⟨B, ExecOps.nil B, h⟩
  | cons op ops ih =>
      rw [List.cons_append] at h
      cases h with
      | cons hs hr =>
          obtain ⟨Bm, hm1, hm2⟩ := ih hr
          exact ⟨Bm, ExecOps.cons hs hm1, hm2⟩

theorem compile_within : ∀ (isDual : Bool) (a c : ℕ) (t : AepsTree),
    a + t.dim = c → t.WF → ∀ op ∈ compile isDual a c t, op.within a c
  | _, a, c, .id _, _, _ => by simp [compile]
  | _, a, c, .lll _ _, _, _ => by simp [compile, AepsOp.within]
  | _, a, c, .svp _, _, _ => by
      intro op hop
      simp only [compile, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with rfl | rfl
      · exact ⟨le_rfl, le_rfl⟩
      · split_ifs <;> exact ⟨le_rfl, le_rfl⟩
  | isDual, a, c, .dual _ _ t, hdim, hwf => by
      have hdim' : a + t.dim = c := by rw [hwf.2.2.1]; exact hdim
      exact compile_within (!isDual) a c t hdim' hwf.2.2.2.2
  | isDual, a, c, .left n p r t1 t2, hdim, hwf => by
      dsimp only [AepsTree.WF] at hwf
      dsimp only [AepsTree.dim] at hdim
      intro op hop
      have hdim1 : a + t1.dim = c := by rw [hwf.2.2.2.1]; exact hdim
      cases isDual with
      | false =>
          simp only [compile, Bool.not_false, ↓reduceIte, List.mem_append] at hop
          rcases hop with h1 | h2
          · exact compile_within false a c t1 hdim1 hwf.2.2.2.2.2.2.2.1 op h1
          · have hdim2 : a + t2.dim = a + p := by rw [hwf.2.2.2.2.2.1]
            have hw := compile_within false a (a + p) t2 hdim2 hwf.2.2.2.2.2.2.2.2 op h2
            exact AepsOp.within_mono hw le_rfl (by omega)
      | true =>
          simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hop
          rcases hop with h1 | h2
          · exact compile_within true a c t1 hdim1 hwf.2.2.2.2.2.2.2.1 op h1
          · have hdim2 : (c - p) + t2.dim = c := by rw [hwf.2.2.2.2.2.1]; omega
            have hw := compile_within true (c - p) c t2 hdim2 hwf.2.2.2.2.2.2.2.2 op h2
            exact AepsOp.within_mono hw (by omega) le_rfl
  | isDual, a, c, .right n p r t1 t2, hdim, hwf => by
      dsimp only [AepsTree.WF] at hwf
      dsimp only [AepsTree.dim] at hdim
      intro op hop
      have hdim1 : a + t1.dim = c := by rw [hwf.2.2.2.1]; exact hdim
      cases isDual with
      | false =>
          simp only [compile, Bool.not_false, ↓reduceIte, List.mem_append] at hop
          rcases hop with h1 | h2
          · exact compile_within false a c t1 hdim1 hwf.2.2.2.2.2.2.2.1 op h1
          · have hdim2 : (a + p) + t2.dim = c := by rw [hwf.2.2.2.2.2.1]; omega
            have hw := compile_within false (a + p) c t2 hdim2 hwf.2.2.2.2.2.2.2.2 op h2
            exact AepsOp.within_mono hw (Nat.le_add_right a p) le_rfl
      | true =>
          simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.mem_append] at hop
          rcases hop with h1 | h2
          · exact compile_within true a c t1 hdim1 hwf.2.2.2.2.2.2.2.1 op h1
          · have hdim2 : a + t2.dim = c - p := by rw [hwf.2.2.2.2.2.1]; omega
            have hw := compile_within true a (c - p) t2 hdim2 hwf.2.2.2.2.2.2.2.2 op h2
            exact AepsOp.within_mono hw le_rfl (Nat.sub_le c p)

/-! ## 3. LLL Prefix Determinant Bound (Exact `(50/37)^(r(n-r)/4)` Exponent) -/

private theorem prod_le_prod_nn {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
      have hfga : f a ≤ g a := hfg a (Finset.mem_insert_self a s)
      have hps : 0 ≤ ∏ i ∈ s, f i :=
        Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have ih' : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
        ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
           (fun i hi => hfg i (Finset.mem_insert_of_mem hi))
      exact mul_le_mul hfga ih' hps (hfa.trans hfga)

private theorem sum_range_id_int (m : ℕ) :
    (∑ i ∈ Finset.range m, (i : ℤ)) * 2 = (m : ℤ) * ((m : ℤ) - 1) := by
  have h := Finset.sum_range_id_mul_two m
  have hcast : ((∑ i ∈ Finset.range m, i) * 2 : ℤ) = ((m * (m - 1) : ℕ) : ℤ) := by
    exact_mod_cast h
  by_cases hm : m = 0
  · subst hm; simp
  · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
    rw [Nat.cast_mul, Nat.cast_sub hm1, Nat.cast_one] at hcast
    push_cast at hcast
    exact hcast

private theorem sum_diff_pair_mul_two (r s : ℕ) :
    2 * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) = r * s * (r + s) := by
  have hZ : (2 : ℤ) * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) =
      (r : ℤ) * (s : ℤ) * ((r : ℤ) + (s : ℤ)) := by
    have hinner : ∀ u ∈ Finset.range r,
        (2 : ℤ) * ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) =
          (s : ℤ) * (2 * (r : ℤ) + (s : ℤ) - 1 - 2 * (u : ℤ)) := by
      intro u _
      have hsum : ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) =
          (s : ℤ) * ((r : ℤ) - (u : ℤ)) + ∑ v ∈ Finset.range s, (v : ℤ) := by
        calc ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ))
            = ∑ v ∈ Finset.range s, (((r : ℤ) - (u : ℤ)) + (v : ℤ)) :=
              Finset.sum_congr rfl fun v _ => by ring
          _ = (∑ _v ∈ Finset.range s, ((r : ℤ) - (u : ℤ))) +
                ∑ v ∈ Finset.range s, (v : ℤ) := Finset.sum_add_distrib
          _ = (s : ℤ) * ((r : ℤ) - (u : ℤ)) + ∑ v ∈ Finset.range s, (v : ℤ) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [hsum]
      linarith [sum_range_id_int s]
    rw [Finset.mul_sum, Finset.sum_congr rfl hinner, ← Finset.mul_sum]
    have houter : ∑ u ∈ Finset.range r, (2 * (r : ℤ) + (s : ℤ) - 1 - 2 * (u : ℤ)) =
        (r : ℤ) * (2 * (r : ℤ) + (s : ℤ) - 1) - (∑ u ∈ Finset.range r, (u : ℤ)) * 2 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          ← Finset.mul_sum, mul_comm (2 : ℤ) (∑ u ∈ Finset.range r, (u : ℤ))]
    rw [houter, sum_range_id_int r]
    ring
  have hcast : ∀ u ∈ Finset.range r, ∀ v ∈ Finset.range s,
      ((r + v - u : ℕ) : ℤ) = (r : ℤ) + (v : ℤ) - (u : ℤ) := by
    intro u hu v _
    have hur : u ≤ r + v := by
      have := Finset.mem_range.mp hu
      omega
    rw [Nat.cast_sub hur, Nat.cast_add]
  have hlhs : ((2 * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) : ℕ) : ℤ) =
      (2 : ℤ) * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, ((r : ℤ) + (v : ℤ) - (u : ℤ)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sum]
    congr 1
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun v hv => hcast u hu v hv
  have htot : ((2 * ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) : ℕ) : ℤ) =
      ((r * s * (r + s) : ℕ) : ℤ) := by
    rw [hlhs, hZ]
    push_cast
    ring
  exact_mod_cast htot

/-- From the Lovász GS-norm ratio `gsNormSq B i ≤ α^(j-i) * gsNormSq B j` on `[a, c)`,
derive the exact window-determinant bound
`D(a, p) ≤ α ^ ((p - a) * (c - p) / 4) * D(a, c) ^ ((p - a) / (c - a))`. -/
theorem lll_prefix_det_bound {N a p c : ℕ} {α : ℝ}
    (B : Matrix (Fin N) (Fin N) ℤ) (hfr : FullRank B)
    (hap : a ≤ p) (hpc : p ≤ c) (hc : c ≤ N) (hα : 1 ≤ α)
    (hstep : ∀ i j, a ≤ i → i < j → j < c →
      ∀ (hi : i < N) (hj : j < N),
        (gsNormSq B ⟨i, hi⟩ : ℝ) ≤ α ^ (j - i) * (gsNormSq B ⟨j, hj⟩ : ℝ)) :
    windowDet B a p (by omega) (by omega) ≤
      α ^ (((p - a) * (c - p) : ℕ) / 4 : ℝ) *
        (windowDet B a c (by omega) hc) ^ (((p - a : ℕ) : ℝ) / ((c - a : ℕ) : ℝ)) := by
  by_cases hac : a = c
  · have hpa : p = c := by omega
    have hae : a = c := hac
    simp only [hae, hpa, Nat.sub_self, zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero,
               one_mul, windowDet_self B hfr c hc, le_refl]
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one hα
  let r : ℕ := p - a
  let s : ℕ := c - p
  let n : ℕ := c - a
  have hrns : r + s = n := by dsimp [r, s, n]; omega
  have hn_pos : 0 < n := by dsimp [n]; omega
  let g : ℕ → ℝ := fun j => if hj : j < N then (gsNormSq B ⟨j, hj⟩ : ℝ) else 1
  have hg_pos : ∀ j, 0 < g j := fun j => by
    dsimp [g]
    split_ifs with hj
    · exact_mod_cast gsNormSq_pos B hfr ⟨j, hj⟩
    · exact zero_lt_one
  have hP_eq : windowDet B a p (by omega) (by omega) ^ 2 = ∏ i ∈ Finset.Ico a p, g i :=
    windowDet_sq_eq_prod_gsNormSq B hfr hap (by omega)
  have hD_eq : windowDet B a c (by omega) hc ^ 2 = ∏ j ∈ Finset.Ico a c, g j :=
    windowDet_sq_eq_prod_gsNormSq B hfr (hap.trans hpc) hc
  have hD_split : (∏ i ∈ Finset.Ico a p, g i) * (∏ j ∈ Finset.Ico p c, g j) =
      ∏ j ∈ Finset.Ico a c, g j :=
    Finset.prod_Ico_consecutive g hap hpc
  -- Pairwise product inequality: P^s ≤ α^(∑∑ (j-i)) * Q^r
  have hpair : (∏ i ∈ Finset.Ico a p, g i) ^ s ≤
      α ^ (∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i)) *
        (∏ j ∈ Finset.Ico p c, g j) ^ r := by
    have hinner : ∀ i ∈ Finset.Ico a p,
        g i ^ s ≤ α ^ (∑ j ∈ Finset.Ico p c, (j - i)) * ∏ j ∈ Finset.Ico p c, g j := by
      intro i hi
      have hia : a ≤ i := (Finset.mem_Ico.mp hi).1
      have hip : i < p := (Finset.mem_Ico.mp hi).2
      have hprod := prod_le_prod_nn (Finset.Ico p c) (fun _ => g i) (fun j => α ^ (j - i) * g j)
        (fun _ _ => (hg_pos i).le)
        (fun j hj => by
          have hjp : p ≤ j := (Finset.mem_Ico.mp hj).1
          have hjc : j < c := (Finset.mem_Ico.mp hj).2
          have hiN : i < N := by omega
          have hjN : j < N := by omega
          dsimp [g]
          rw [dif_pos hiN, dif_pos hjN]
          exact hstep i j hia (by omega) hjc hiN hjN)
      rw [Finset.prod_const, Nat.card_Ico, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum] at hprod
      exact hprod
    have houter := prod_le_prod_nn (Finset.Ico a p)
      (fun i => g i ^ s)
      (fun i => α ^ (∑ j ∈ Finset.Ico p c, (j - i)) * ∏ j ∈ Finset.Ico p c, g j)
      (fun i _ => pow_nonneg (hg_pos i).le s)
      hinner
    rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_const, Nat.card_Ico] at houter
    exact houter
  -- Multiply by P^r to get P^n ≤ α^S * (D^2)^r
  have hsum_eq : 2 * (∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i)) = r * s * n := by
    have h1 : ∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i) =
        ∑ u ∈ Finset.range r, ∑ v ∈ Finset.range s, (r + v - u) := by
      rw [Finset.sum_Ico_eq_sum_range _ a p]
      refine Finset.sum_congr rfl fun u hu => ?_
      rw [Finset.sum_Ico_eq_sum_range _ p c]
      refine Finset.sum_congr rfl fun v _ => ?_
      dsimp [r, s] at hu ⊢
      omega
    rw [h1, ← hrns]
    exact sum_diff_pair_mul_two r s
  have hP_pos : 0 < ∏ i ∈ Finset.Ico a p, g i := Finset.prod_pos fun i _ => hg_pos i
  have hD_pos : 0 < windowDet B a c (by omega) hc := windowDet_pos B hfr a c (by omega) hc
  have hP_nn : 0 ≤ windowDet B a p (by omega) (by omega) := windowDet_nonneg B a p (by omega) (by omega)
  have hpow_nat : (windowDet B a p (by omega) (by omega) ^ 2) ^ n ≤
      α ^ (∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i)) *
        (windowDet B a c (by omega) hc ^ 2) ^ r := by
    rw [hP_eq, hD_eq, ← hD_split, mul_pow]
    have := mul_le_mul_of_nonneg_left hpair (pow_nonneg hP_pos.le r)
    rw [← pow_add, hrns] at this
    calc (∏ i ∈ Finset.Ico a p, g i) ^ n
        ≤ (∏ i ∈ Finset.Ico a p, g i) ^ r *
            (α ^ (∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i)) *
              (∏ j ∈ Finset.Ico p c, g j) ^ r) := this
      _ = α ^ (∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i)) *
            ((∏ i ∈ Finset.Ico a p, g i) ^ r * (∏ j ∈ Finset.Ico p c, g j) ^ r) := by ring
  -- Take `1 / (2 * n)`-th power
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hexp_nn : (0 : ℝ) ≤ (1 : ℝ) / (2 * (n : ℝ)) := by positivity
  have htake := Real.rpow_le_rpow (pow_nonneg (sq_nonneg _) n) hpow_nat hexp_nn
  have hlhs_simp : ((windowDet B a p (by omega) (by omega) ^ 2) ^ n) ^ ((1 : ℝ) / (2 * (n : ℝ))) =
      windowDet B a p (by omega) (by omega) := by
    rw [← Real.rpow_two, ← Real.rpow_natCast, ← Real.rpow_mul hP_nn, ← Real.rpow_mul hP_nn]
    have h1 : (2 : ℝ) * (n : ℝ) * ((1 : ℝ) / (2 * (n : ℝ))) = 1 := by field_simp
    rw [h1, Real.rpow_one]
  have hrhs_simp : (α ^ (∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i)) *
        (windowDet B a c (by omega) hc ^ 2) ^ r) ^ ((1 : ℝ) / (2 * (n : ℝ))) =
      α ^ (((r * s : ℕ) : ℝ) / 4) *
        (windowDet B a c (by omega) hc) ^ ((r : ℝ) / (n : ℝ)) := by
    rw [Real.mul_rpow (pow_nonneg hα_pos.le _) (pow_nonneg (sq_nonneg _) r)]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul hα_pos.le]
      congr 1
      have hS_R : ((∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i) : ℕ) : ℝ) =
          ((r * s : ℕ) : ℝ) * (n : ℝ) / 2 := by
        have h2 : (2 : ℝ) * ((∑ i ∈ Finset.Ico a p, ∑ j ∈ Finset.Ico p c, (j - i) : ℕ) : ℝ) =
            ((r * s : ℕ) : ℝ) * (n : ℝ) := by exact_mod_cast hsum_eq
        linarith
      rw [hS_R]; field_simp; norm_num
    · rw [← Real.rpow_two, ← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le,
          ← Real.rpow_mul hD_pos.le]
      congr 1; field_simp
  rw [hlhs_simp, hrhs_simp] at htake
  exact htake

/-! ## 4. Soundness Helpers (One Per Constructor) and `compile_sound` -/

/-- Exact normalized soundness invariant for executing `compile isDual a c t` on `B ↦ B'`. -/
def TreePost (N : ℕ) (R : ℕ → ℝ) (isDual : Bool) (a c : ℕ) (t : AepsTree)
    (B B' : Matrix (Fin N) (Fin N) ℤ) : Prop :=
  UnimodularOnWindow B B' a c ∧
  ∃ (ha : a ≤ N) (hc : c ≤ N),
    if !isDual then
      ∃ (hp : a + t.rank ≤ N),
        windowDet B' a (a + t.rank) ha hp ≤
          (gamma R t) ^ t.rank *
            (windowDet B a c ha hc) ^ ((t.rank : ℝ) / (t.dim : ℝ))
    else
      ∃ (hp : c - t.rank ≤ N),
        windowDet B' a (c - t.rank) ha hp ≤
          (gamma R t) ^ t.rank *
            (windowDet B a c ha hc) ^ (((t.dim - t.rank : ℕ) : ℝ) / (t.dim : ℝ))

private theorem compile_sound_id {N : ℕ} {R : ℕ → ℝ} (n : ℕ) (isDual : Bool) (a c : ℕ)
    (B B' : Matrix (Fin N) (Fin N) ℤ) (hwf : (AepsTree.id n).WF)
    (hdim : a + (AepsTree.id n).dim = c) (hcN : c ≤ N) (hfr : FullRank B)
    (hexec : ExecOps N R (compile isDual a c (.id n)) B B') :
    TreePost N R isDual a c (.id n) B B' := by
  dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim
  cases hexec with
  | nil =>
      refine ⟨UnimodularOnWindow.refl B a c, by omega, hcN, ?_⟩
      cases isDual with
      | false =>
          refine ⟨by dsimp [AepsTree.rank]; omega, ?_⟩
          have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : 0 < n).ne'
          simp [AepsTree.rank, AepsTree.dim, gamma, hdim, div_self hn_ne]
      | true =>
          have hsub : c - n = a := by omega
          refine ⟨by omega, ?_⟩
          simp [AepsTree.rank, AepsTree.dim, gamma, hsub, windowDet_self B hfr]

private theorem compile_sound_lll {N : ℕ} {R : ℕ → ℝ} (n r : ℕ) (isDual : Bool) (a c : ℕ)
    (B B' : Matrix (Fin N) (Fin N) ℤ) (hwf : (AepsTree.lll n r).WF)
    (hdim : a + (AepsTree.lll n r).dim = c) (hcN : c ≤ N) (hfr : FullRank B)
    (hexec : ExecOps N R (compile isDual a c (.lll n r)) B B') :
    TreePost N R isDual a c (.lll n r) B B' := by
  dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim
  cases hexec with
  | cons h1 hrest =>
      cases hrest with
      | nil =>
          obtain ⟨hu, hratio⟩ := h1
          have hfr' : FullRank B' := hu.fullRank hfr
          have hDeq : windowDet B' a c (by omega) hcN = windowDet B a c (by omega) hcN :=
            hu.windowDet_eq (by omega) hcN
          have hγ_pow : (gamma R (.lll n r)) ^ r =
              (50 / 37 : ℝ) ^ (((r * (n - r) : ℕ) : ℝ) / 4) := by
            simp only [gamma]
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 50 / 37)]
            congr 1; push_cast; ring
          refine ⟨hu, by omega, hcN, ?_⟩
          cases isDual with
          | false =>
              refine ⟨by dsimp [AepsTree.rank]; omega, ?_⟩
              simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim]
              have hb := lll_prefix_det_bound B' hfr' (p := a + r) (by omega) (by omega) hcN
                (by norm_num : (1 : ℝ) ≤ 50 / 37) hratio
              have hsub1 : a + r - a = r := by omega
              have hsub2 : c - (a + r) = n - r := by omega
              have hsub3 : c - a = n := by omega
              rw [hsub1, hsub2, hsub3, hDeq] at hb
              rw [hγ_pow]
              exact hb
          | true =>
              refine ⟨by omega, ?_⟩
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim]
              have hb := lll_prefix_det_bound B' hfr' (p := c - r) (by omega) (by omega) hcN
                (by norm_num : (1 : ℝ) ≤ 50 / 37) hratio
              have hsub1 : c - r - a = n - r := by omega
              have hsub2 : c - (c - r) = r := by omega
              have hsub3 : c - a = n := by omega
              rw [hsub1, hsub2, hsub3, hDeq, mul_comm (n - r) r] at hb
              rw [hγ_pow]
              exact hb

private theorem compile_sound_svp {N : ℕ} {R : ℕ → ℝ} (n : ℕ) (isDual : Bool) (a c : ℕ)
    (B B' : Matrix (Fin N) (Fin N) ℤ) (hwf : (AepsTree.svp n).WF)
    (hdim : a + (AepsTree.svp n).dim = c) (hcN : c ≤ N)
    (hexec : ExecOps N R (compile isDual a c (.svp n)) B B') :
    TreePost N R isDual a c (.svp n) B B' := by
  dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim
  cases hexec with
  | cons h1 hrest =>
      cases hrest with
      | cons h2 hrest2 =>
          cases hrest2 with
          | nil =>
              have hu1 := h1.1
              have hDeq1 := hu1.windowDet_eq (by omega) hcN
              have hsub : c - a = n := by omega
              cases isDual with
              | false =>
                  obtain ⟨_, _, _, hu2, hdet⟩ := h2
                  refine ⟨hu1.trans hu2, by omega, hcN, by dsimp [AepsTree.rank]; omega, ?_⟩
                  simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma, pow_one]
                  simpa [hsub, hDeq1] using hdet
              | true =>
                  obtain ⟨_, _, _, hu2, hdet⟩ := h2
                  refine ⟨hu1.trans hu2, by omega, hcN, by dsimp [AepsTree.rank]; omega, ?_⟩
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank,
                             AepsTree.dim, gamma, pow_one]
                  simpa [hsub, hDeq1] using hdet

private theorem compile_sound_dual {N : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (n r : ℕ) (t : AepsTree) (isDual : Bool) (a c : ℕ)
    (B B' : Matrix (Fin N) (Fin N) ℤ) (hwf : (AepsTree.dual n r t).WF)
    (hdim : a + (AepsTree.dual n r t).dim = c) (hcN : c ≤ N)
    (ih : TreePost N R (!isDual) a c t B B') :
    TreePost N R isDual a c (.dual n r t) B B' := by
  dsimp only [AepsTree.WF] at hwf
  dsimp only [AepsTree.dim] at hdim
  obtain ⟨hr1, hrn, ht_dim, ht_rank, _⟩ := hwf
  obtain ⟨hu, haN, hcN', hpost⟩ := ih
  have hγ_pos : 0 < gamma R t := gamma_pos hR t
  have hγ_pow : (gamma R (.dual n r t)) ^ r = (gamma R t) ^ (n - r) := by
    simp only [gamma]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hγ_pos.le]
    have hne : (r : ℝ) ≠ 0 := by positivity
    have : ((n - r : ℕ) : ℝ) / (r : ℝ) * (r : ℝ) = ((n - r : ℕ) : ℝ) := by field_simp [hne]
    rw [this, Real.rpow_natCast]
  refine ⟨hu, haN, hcN', ?_⟩
  cases isDual with
  | false =>
      simp only [Bool.not_false, Bool.not_true, ↓reduceIte] at hpost
      simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim]
      obtain ⟨hp, hdet⟩ := hpost
      have h1 : c - t.rank = a + r := by omega
      have h2 : t.dim - t.rank = r := by omega
      have hwd := windowDet_eq_of_eq B' haN hp haN (by omega : a + r ≤ N) rfl h1
      rw [hwd, h2, ht_dim, ht_rank, ← hγ_pow] at hdet
      exact ⟨by omega, hdet⟩
  | true =>
      simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hpost
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim]
      obtain ⟨hp, hdet⟩ := hpost
      have h1 : a + t.rank = c - r := by omega
      have hwd := windowDet_eq_of_eq B' haN hp haN (by omega : c - r ≤ N) rfl h1
      rw [hwd, ht_dim, ht_rank, ← hγ_pow] at hdet
      exact ⟨by omega, hdet⟩

private theorem compile_sound_left_false {N : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (n p r : ℕ) (t1 t2 : AepsTree) (a c : ℕ) (B Bm B' : Matrix (Fin N) (Fin N) ℤ)
    (hr1 : 1 ≤ r) (hrp : r < p) (hpn : p < n) (ht1_dim : t1.dim = n) (ht1_rank : t1.rank = p)
    (ht2_dim : t2.dim = p) (ht2_rank : t2.rank = r) (hdim : a + n = c)
    (ih1 : TreePost N R false a c t1 B Bm)
    (ih2 : TreePost N R false a (a + p) t2 Bm B') :
    TreePost N R false a c (.left n p r t1 t2) B B' := by
  obtain ⟨hu1, haN, hcN', hp1, hd1⟩ := by
    simpa only [TreePost, Bool.not_false, ↓reduceIte, ht1_rank, ht1_dim] using ih1
  obtain ⟨hu2, _, _, hp2, hd2⟩ := by
    simpa only [TreePost, Bool.not_false, ↓reduceIte, ht2_rank, ht2_dim] using ih2
  have hu_all : UnimodularOnWindow B B' a c := hu1.trans (hu2.mono le_rfl (by omega))
  have hD_nn : 0 ≤ windowDet B a c haN hcN' := windowDet_nonneg _ _ _ _ _
  have hDm_nn : 0 ≤ windowDet Bm a (a + p) haN hp1 := windowDet_nonneg _ _ _ _ _
  have hγ1_pos : 0 < gamma R t1 := gamma_pos hR t1
  have hγ2_pos : 0 < gamma R t2 := gamma_pos hR t2
  refine ⟨hu_all, haN, hcN', by dsimp [AepsTree.rank]; omega, ?_⟩
  simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hpow := Real.rpow_le_rpow hDm_nn hd1 (div_nonneg hr_pos.le hp_pos.le)
  rw [Real.mul_rpow (pow_nonneg hγ1_pos.le p) (Real.rpow_nonneg hD_nn _),
      ← Real.rpow_natCast, ← Real.rpow_mul hγ1_pos.le, ← Real.rpow_mul hD_nn] at hpow
  have he1 : (p : ℝ) * ((r : ℝ) / (p : ℝ)) = (r : ℝ) := by field_simp [hp_ne]
  have he2 : (p : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)) = (r : ℝ) / (n : ℝ) := by field_simp [hp_ne]
  rw [he1, he2, Real.rpow_natCast] at hpow
  calc windowDet B' a (a + r) haN (by omega)
      ≤ (gamma R t2) ^ r * (windowDet Bm a (a + p) haN hp1) ^ ((r : ℝ) / (p : ℝ)) := hd2
    _ ≤ (gamma R t2) ^ r *
          ((gamma R t1) ^ r * (windowDet B a c haN hcN') ^ ((r : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow (pow_nonneg hγ2_pos.le r)
    _ = (gamma R t1 * gamma R t2) ^ r * (windowDet B a c haN hcN') ^ ((r : ℝ) / (n : ℝ)) := by
        rw [mul_pow]; ring

private theorem compile_sound_left_true {N : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (n p r : ℕ) (t1 t2 : AepsTree) (a c : ℕ) (B Bm B' : Matrix (Fin N) (Fin N) ℤ)
    (hr1 : 1 ≤ r) (hrp : r < p) (hpn : p < n) (ht1_dim : t1.dim = n) (ht1_rank : t1.rank = p)
    (ht2_dim : t2.dim = p) (ht2_rank : t2.rank = r) (hdim : a + n = c) (hfr : FullRank B)
    (ih1 : TreePost N R true a c t1 B Bm)
    (ih2 : TreePost N R true (c - p) c t2 Bm B') :
    TreePost N R true a c (.left n p r t1 t2) B B' := by
  obtain ⟨hu1, haN, hcN', hp1, hd1⟩ := by
    simpa only [TreePost, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht1_rank, ht1_dim] using ih1
  obtain ⟨hu2, _, _, hp2, hd2⟩ := by
    simpa only [TreePost, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht2_rank, ht2_dim] using ih2
  have hu_all : UnimodularOnWindow B B' a c := hu1.trans (hu2.mono (by omega) le_rfl)
  have hfr_m : FullRank Bm := hu1.fullRank hfr
  have hfr' : FullRank B' := hu_all.fullRank hfr
  have hD_pos : 0 < windowDet B a c haN hcN' := windowDet_pos B hfr a c haN hcN'
  have hDm_pos : 0 < windowDet Bm (c - p) c (by omega) hcN' :=
    windowDet_pos Bm hfr_m (c - p) c (by omega) hcN'
  have hγ1_pos : 0 < gamma R t1 := gamma_pos hR t1
  have hγ2_pos : 0 < gamma R t2 := gamma_pos hR t2
  have hD_eq_m : windowDet Bm a c haN hcN' = windowDet B a c haN hcN' :=
    hu1.windowDet_eq haN hcN'
  have hmul_m : windowDet Bm a (c - p) haN hp1 * windowDet Bm (c - p) c (by omega) hcN' =
      windowDet B a c haN hcN' := by
    rw [← windowDet_mul Bm hfr_m haN hp1 hcN', hD_eq_m]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hlow1 : ((gamma R t1) ^ p)⁻¹ * (windowDet B a c haN hcN') ^ ((p : ℝ) / (n : ℝ)) ≤
      windowDet Bm (c - p) c (by omega) hcN' := by
    have hstep := mul_le_mul_of_nonneg_right hd1 hDm_pos.le
    rw [hmul_m] at hstep
    have hsum_e : ((n - p : ℕ) : ℝ) / (n : ℝ) + (p : ℝ) / (n : ℝ) = 1 := by
      have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
      rw [Nat.cast_sub hpn.le]; field_simp [hne]; ring
    have hD_split : (windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) *
        (windowDet B a c haN hcN') ^ ((p : ℝ) / (n : ℝ)) = windowDet B a c haN hcN' := by
      rw [← Real.rpow_add hD_pos, hsum_e, Real.rpow_one]
    have hc1 : 0 < (gamma R t1) ^ p *
        (windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) :=
      mul_pos (pow_pos hγ1_pos p) (Real.rpow_pos_of_pos hD_pos _)
    have hdiv := (div_le_iff₀' hc1).mpr hstep
    have hsimp : windowDet B a c haN hcN' /
        ((gamma R t1) ^ p * (windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ))) =
        ((gamma R t1) ^ p)⁻¹ * (windowDet B a c haN hcN') ^ ((p : ℝ) / (n : ℝ)) := by
      have hne_d : (windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hD_pos _).ne'
      calc windowDet B a c haN hcN' /
              ((gamma R t1) ^ p * (windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ)))
          = ((windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) *
              (windowDet B a c haN hcN') ^ ((p : ℝ) / (n : ℝ))) /
            ((windowDet B a c haN hcN') ^ (((n - p : ℕ) : ℝ) / (n : ℝ)) * (gamma R t1) ^ p) := by
              rw [hD_split, mul_comm ((gamma R t1) ^ p)]
        _ = (windowDet B a c haN hcN') ^ ((p : ℝ) / (n : ℝ)) / (gamma R t1) ^ p :=
              mul_div_mul_left _ _ hne_d
        _ = ((gamma R t1) ^ p)⁻¹ * (windowDet B a c haN hcN') ^ ((p : ℝ) / (n : ℝ)) := by
              rw [div_eq_inv_mul]
    rwa [hsimp] at hdiv
  have hDm_eq' : windowDet B' (c - p) c (by omega) hcN' =
      windowDet Bm (c - p) c (by omega) hcN' := hu2.windowDet_eq (by omega) hcN'
  have hD'_eq : windowDet B' a c haN hcN' = windowDet B a c haN hcN' :=
    hu_all.windowDet_eq haN hcN'
  have hD'_r_pos : 0 < windowDet B' (c - r) c (by omega) hcN' :=
    windowDet_pos B' hfr' (c - r) c (by omega) hcN'
  have hmul_b : windowDet B' (c - p) (c - r) (by omega) hp2 *
      windowDet B' (c - r) c (by omega) hcN' = windowDet Bm (c - p) c (by omega) hcN' := by
    rw [← windowDet_mul B' hfr' (by omega) hp2 hcN', hDm_eq']
  have hlow2 : ((gamma R t2) ^ r)⁻¹ *
      (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ)) ≤
      windowDet B' (c - r) c (by omega) hcN' := by
    have hstep := mul_le_mul_of_nonneg_right hd2 hD'_r_pos.le
    rw [hmul_b] at hstep
    have hsum_e : ((p - r : ℕ) : ℝ) / (p : ℝ) + (r : ℝ) / (p : ℝ) = 1 := by
      have hne : (p : ℝ) ≠ 0 := hp_pos.ne'
      rw [Nat.cast_sub hrp.le]; field_simp [hne]; ring
    have hDm_split : (windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
        (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ)) =
        windowDet Bm (c - p) c (by omega) hcN' := by
      rw [← Real.rpow_add hDm_pos, hsum_e, Real.rpow_one]
    have hc2 : 0 < (gamma R t2) ^ r *
        (windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) :=
      mul_pos (pow_pos hγ2_pos r) (Real.rpow_pos_of_pos hDm_pos _)
    have hdiv := (div_le_iff₀' hc2).mpr hstep
    have hsimp : windowDet Bm (c - p) c (by omega) hcN' /
        ((gamma R t2) ^ r *
          (windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ))) =
        ((gamma R t2) ^ r)⁻¹ *
          (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ)) := by
      have hne_d : (windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) ≠ 0 :=
        (Real.rpow_pos_of_pos hDm_pos _).ne'
      calc windowDet Bm (c - p) c (by omega) hcN' /
              ((gamma R t2) ^ r *
                (windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ)))
          = ((windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
              (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ))) /
            ((windowDet Bm (c - p) c (by omega) hcN') ^ (((p - r : ℕ) : ℝ) / (p : ℝ)) *
              (gamma R t2) ^ r) := by
              rw [hDm_split, mul_comm ((gamma R t2) ^ r)]
        _ = (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ)) / (gamma R t2) ^ r :=
              mul_div_mul_left _ _ hne_d
        _ = ((gamma R t2) ^ r)⁻¹ *
              (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ)) := by
              rw [div_eq_inv_mul]
    rwa [hsimp] at hdiv
  have hlow_all : ((gamma R t1 * gamma R t2) ^ r)⁻¹ *
      (windowDet B a c haN hcN') ^ ((r : ℝ) / (n : ℝ)) ≤
      windowDet B' (c - r) c (by omega) hcN' := by
    have hpow := Real.rpow_le_rpow (by positivity) hlow1 (div_nonneg hr_pos.le hp_pos.le)
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hD_pos.le _),
        Real.inv_rpow (pow_nonneg hγ1_pos.le p), ← Real.rpow_natCast,
        ← Real.rpow_mul hγ1_pos.le, ← Real.rpow_mul hD_pos.le] at hpow
    have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
    have he1 : (p : ℝ) * ((r : ℝ) / (p : ℝ)) = (r : ℝ) := by field_simp [hp_ne]
    have he2 : (p : ℝ) / (n : ℝ) * ((r : ℝ) / (p : ℝ)) = (r : ℝ) / (n : ℝ) := by field_simp [hp_ne]
    rw [he1, he2, Real.rpow_natCast] at hpow
    calc ((gamma R t1 * gamma R t2) ^ r)⁻¹ *
            (windowDet B a c haN hcN') ^ ((r : ℝ) / (n : ℝ))
        = ((gamma R t2) ^ r)⁻¹ *
            (((gamma R t1) ^ r)⁻¹ * (windowDet B a c haN hcN') ^ ((r : ℝ) / (n : ℝ))) := by
          rw [mul_pow, mul_inv]; ring
      _ ≤ ((gamma R t2) ^ r)⁻¹ *
            (windowDet Bm (c - p) c (by omega) hcN') ^ ((r : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ windowDet B' (c - r) c (by omega) hcN' := hlow2
  refine ⟨hu_all, haN, hcN', by omega, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim, gamma]
  have hfin := leftDet_le_of_rightDet_ge (B := B') (a := a) (p := c - r) (c := c)
    hfr' (by omega) haN (by omega) hcN' (pow_pos (mul_pos hγ1_pos hγ2_pos) r)
  rw [hD'_eq] at hfin
  have hca : (c : ℝ) - (a : ℝ) = (n : ℝ) := by
    have : n = c - a := by omega
    rw [this, Nat.cast_sub (by omega : a ≤ c)]
  have hexp_l : (((c : ℝ) - ((c - r : ℕ) : ℝ)) / ((c : ℝ) - (a : ℝ))) = (r : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ c), hca]; ring
  have hexp_r : ((((c - r : ℕ) : ℝ) - (a : ℝ)) / ((c : ℝ) - (a : ℝ))) =
      ((n - r : ℕ) : ℝ) / (n : ℝ) := by
    rw [Nat.cast_sub (by omega : r ≤ c), Nat.cast_sub (by omega : r ≤ n), hca]
    congr 1; linarith
  rw [hexp_l, hexp_r] at hfin
  exact hfin hlow_all

private theorem right_gamma_pow {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (n p r : ℕ) (t1 t2 : AepsTree) (hp1 : 1 ≤ p) (hpr : p < r) (hrn : r < n) :
    (gamma R (.right n p r t1 t2)) ^ r =
      (gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
      (gamma R t2) ^ (r - p) := by
  have hγ1_pos : 0 < gamma R t1 := gamma_pos hR t1
  have hγ2_pos : 0 < gamma R t2 := gamma_pos hR t2
  simp only [gamma]
  rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hγ1_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hγ2_pos.le]
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
  have hnp_pos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - p)
  have hnp_ne : ((n - p : ℕ) : ℝ) ≠ 0 := hnp_pos.ne'
  congr 1
  · congr 1
    rw [Nat.cast_mul (r) (n - p)]
    field_simp [hr_ne, hnp_ne]
  · have : ((r - p : ℕ) : ℝ) / (r : ℝ) * (r : ℝ) = ((r - p : ℕ) : ℝ) := by field_simp [hr_ne]
    rw [this, Real.rpow_natCast]

private theorem compile_sound_right_false {N : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (n p r : ℕ) (t1 t2 : AepsTree) (a c : ℕ) (B Bm B' : Matrix (Fin N) (Fin N) ℤ)
    (hp1 : 1 ≤ p) (hpr : p < r) (hrn : r < n) (ht1_dim : t1.dim = n) (ht1_rank : t1.rank = p)
    (ht2_dim : t2.dim = n - p) (ht2_rank : t2.rank = r - p) (hdim : a + n = c) (hfr : FullRank B)
    (ih1 : TreePost N R false a c t1 B Bm)
    (ih2 : TreePost N R false (a + p) c t2 Bm B') :
    TreePost N R false a c (.right n p r t1 t2) B B' := by
  obtain ⟨hu1, haN, hcN', hp1', hd1⟩ := by
    simpa only [TreePost, Bool.not_false, ↓reduceIte, ht1_rank, ht1_dim] using ih1
  obtain ⟨hu2, _, _, hp2', hd2⟩ := by
    simpa only [TreePost, Bool.not_false, ↓reduceIte, ht2_rank, ht2_dim] using ih2
  have hu_all : UnimodularOnWindow B B' a c := hu1.trans (hu2.mono (by omega) le_rfl)
  have hfr_m : FullRank Bm := hu1.fullRank hfr
  have hfr' : FullRank B' := hu_all.fullRank hfr
  have hγ1_pos : 0 < gamma R t1 := gamma_pos hR t1
  have hγ2_pos : 0 < gamma R t2 := gamma_pos hR t2
  have hD_pos : 0 < windowDet B a c haN hcN' := windowDet_pos B hfr a c haN hcN'
  have hDp_pos : 0 < windowDet Bm a (a + p) haN hp1' :=
    windowDet_pos Bm hfr_m a (a + p) haN hp1'
  have hD_eq_m : windowDet Bm a c haN hcN' = windowDet B a c haN hcN' :=
    hu1.windowDet_eq haN hcN'
  have hD_right_eq : windowDet Bm (a + p) c (by omega) hcN' =
      windowDet B a c haN hcN' / windowDet Bm a (a + p) haN hp1' := by
    have := windowDet_mul Bm hfr_m haN hp1' hcN'
    rw [hD_eq_m] at this
    exact eq_div_of_mul_eq hDp_pos.ne' (by linarith)
  have hprefix_eq : windowDet B' a (a + p) haN hp1' = windowDet Bm a (a + p) haN hp1' := by
    unfold windowDet
    rw [hu2.prefixDet_eq_of_le hp1' le_rfl, hu2.prefixDet_eq_of_le haN (by omega)]
  have hmul_b : windowDet B' a (a + r) haN (by omega) =
      windowDet Bm a (a + p) haN hp1' *
        windowDet B' (a + p) (a + r) (by omega) (by omega) := by
    rw [windowDet_mul B' hfr' haN hp1' (by omega), hprefix_eq]
  have hidx : a + p + (r - p) = a + r := by omega
  have hd2' : windowDet B' (a + p) (a + r) (by omega) (by omega) ≤
      (gamma R t2) ^ (r - p) *
        (windowDet B a c haN hcN' / windowDet Bm a (a + p) haN hp1') ^
          (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := by
    simpa only [hidx, hD_right_eq] using hd2
  have hnp_pos : (0 : ℝ) < ((n - p : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - p)
  have hnp_ne : ((n - p : ℕ) : ℝ) ≠ 0 := hnp_pos.ne'
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hcomb : windowDet Bm a (a + p) haN hp1' *
        (windowDet B a c haN hcN' / windowDet Bm a (a + p) haN hp1') ^
          (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
      (windowDet Bm a (a + p) haN hp1') ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
        (windowDet B a c haN hcN') ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := by
    rw [Real.div_rpow hD_pos.le hDp_pos.le]
    have hsub_e : 1 - ((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) =
        ((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) := by
      rw [Nat.cast_sub hpr.le, Nat.cast_sub hrn.le, Nat.cast_sub (by omega : p ≤ n)]
      have hne' : (n : ℝ) - (p : ℝ) ≠ 0 := by
        rw [← Nat.cast_sub (by omega : p ≤ n)]; exact hnp_ne
      field_simp [hne']; ring
    have hdp_sub : windowDet Bm a (a + p) haN hp1' /
        (windowDet Bm a (a + p) haN hp1') ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
        (windowDet Bm a (a + p) haN hp1') ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := by
      rw [← hsub_e, Real.rpow_sub hDp_pos, Real.rpow_one]
    rw [← hdp_sub]; ring
  have hpow1 := Real.rpow_le_rpow hDp_pos.le hd1
    (by positivity : (0 : ℝ) ≤ ((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))
  rw [Real.mul_rpow (pow_nonneg hγ1_pos.le p) (Real.rpow_nonneg hD_pos.le _),
      ← Real.rpow_natCast, ← Real.rpow_mul hγ1_pos.le, ← Real.rpow_mul hD_pos.le] at hpow1
  have hexp_d : (p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) +
      ((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) = (r : ℝ) / (n : ℝ) := by
    have hne' : (n : ℝ) - (p : ℝ) ≠ 0 := by
      rw [← Nat.cast_sub (by omega : p ≤ n)]; exact hnp_ne
    rw [Nat.cast_sub hrn.le, Nat.cast_sub hpr.le, Nat.cast_sub (by omega : p ≤ n)]
    field_simp [hn_ne, hne']; ring
  have hγ1_e : (p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
      ((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; ring
  rw [hγ1_e] at hpow1
  refine ⟨hu_all, haN, hcN', by dsimp [AepsTree.rank]; omega, ?_⟩
  simp only [Bool.not_false, ↓reduceIte, AepsTree.rank, AepsTree.dim]
  rw [hmul_b, right_gamma_pow hR n p r t1 t2 hp1 hpr hrn]
  calc windowDet Bm a (a + p) haN hp1' * windowDet B' (a + p) (a + r) (by omega) (by omega)
      ≤ windowDet Bm a (a + p) haN hp1' *
          ((gamma R t2) ^ (r - p) *
            (windowDet B a c haN hcN' / windowDet Bm a (a + p) haN hp1') ^
              (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hd2' hDp_pos.le
    _ = (gamma R t2) ^ (r - p) *
          ((windowDet Bm a (a + p) haN hp1') ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
            (windowDet B a c haN hcN') ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) := by
        rw [← hcomb]; ring
    _ ≤ (gamma R t2) ^ (r - p) *
          ((gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
            (windowDet B a c haN hcN') ^
              ((p : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) *
            (windowDet B a c haN hcN') ^ (((r - p : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hpow1 (Real.rpow_nonneg hD_pos.le _))
          (pow_nonneg hγ2_pos.le _)
    _ = (gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
          (gamma R t2) ^ (r - p) *
          (windowDet B a c haN hcN') ^ ((r : ℝ) / (n : ℝ)) := by
        rw [mul_assoc _ ((windowDet B a c haN hcN') ^ _), ← Real.rpow_add hD_pos, hexp_d]
        ring

private theorem compile_sound_right_true {N : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (n p r : ℕ) (t1 t2 : AepsTree) (a c : ℕ) (B Bm B' : Matrix (Fin N) (Fin N) ℤ)
    (hp1 : 1 ≤ p) (hpr : p < r) (hrn : r < n) (ht1_dim : t1.dim = n) (ht1_rank : t1.rank = p)
    (ht2_dim : t2.dim = n - p) (ht2_rank : t2.rank = r - p) (hdim : a + n = c) (hfr : FullRank B)
    (ih1 : TreePost N R true a c t1 B Bm)
    (ih2 : TreePost N R true a (c - p) t2 Bm B') :
    TreePost N R true a c (.right n p r t1 t2) B B' := by
  obtain ⟨hu1, haN, hcN', hp1', hd1⟩ := by
    simpa only [TreePost, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht1_rank, ht1_dim] using ih1
  obtain ⟨hu2, _, _, hp2', hd2⟩ := by
    simpa only [TreePost, Bool.not_true, Bool.false_eq_true, ↓reduceIte, ht2_rank, ht2_dim] using ih2
  have hu_all : UnimodularOnWindow B B' a c := hu1.trans (hu2.mono le_rfl (by omega))
  have hγ1_pos : 0 < gamma R t1 := gamma_pos hR t1
  have hγ2_pos : 0 < gamma R t2 := gamma_pos hR t2
  have hD_pos : 0 < windowDet B a c haN hcN' := windowDet_pos B hfr a c haN hcN'
  have hDm_nn : 0 ≤ windowDet Bm a (c - p) haN hp1' := windowDet_nonneg _ _ _ _ _
  have hidx1 : c - p - (r - p) = c - r := by omega
  have hidx2 : n - p - (r - p) = n - r := by omega
  have hd2' : windowDet B' a (c - r) haN (by omega) ≤
      (gamma R t2) ^ (r - p) *
        (windowDet Bm a (c - p) haN hp1') ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := by
    simpa only [hidx1, hidx2] using hd2
  have hpow1 := Real.rpow_le_rpow hDm_nn hd1
    (by positivity : (0 : ℝ) ≤ ((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ))
  rw [Real.mul_rpow (pow_nonneg hγ1_pos.le p) (Real.rpow_nonneg hD_pos.le _),
      ← Real.rpow_natCast, ← Real.rpow_mul hγ1_pos.le, ← Real.rpow_mul hD_pos.le] at hpow1
  have hnp_pos : 0 < n - p := by omega
  have hnp_ne : ((n - p : ℕ) : ℝ) ≠ 0 := by positivity
  have he1 : (p : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
      ((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ) := by
    rw [Nat.cast_mul]; ring
  have he2 : ((n - p : ℕ) : ℝ) / (n : ℝ) * (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) =
      ((n - r : ℕ) : ℝ) / (n : ℝ) := by field_simp [hnp_ne]
  rw [he1, he2] at hpow1
  refine ⟨hu_all, haN, hcN', by omega, ?_⟩
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, AepsTree.rank, AepsTree.dim]
  rw [right_gamma_pow hR n p r t1 t2 hp1 hpr hrn]
  calc windowDet B' a (c - r) haN (by omega)
      ≤ (gamma R t2) ^ (r - p) *
          (windowDet Bm a (c - p) haN hp1') ^ (((n - r : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) := hd2'
    _ ≤ (gamma R t2) ^ (r - p) *
          ((gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
            (windowDet B a c haN hcN') ^ (((n - r : ℕ) : ℝ) / (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hpow1 (pow_nonneg hγ2_pos.le _)
    _ = (gamma R t1) ^ (((p * (n - r) : ℕ) : ℝ) / ((n - p : ℕ) : ℝ)) *
          (gamma R t2) ^ (r - p) *
          (windowDet B a c haN hcN') ^ (((n - r : ℕ) : ℝ) / (n : ℝ)) := by ring

/-- **Main DP-Tree Soundness Theorem.**
Every compiled instruction list from a well-formed `AepsTree` executed under `OpSpec`
preserves `UnimodularOnWindow B B' a c` and achieves the exact normalized Hermite factor
`gamma R t` (purely in terms of `windowDet` on the primal basis). -/
theorem compile_sound {N : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n) :
    ∀ (t : AepsTree) (isDual : Bool) (a c : ℕ) (B B' : Matrix (Fin N) (Fin N) ℤ),
      t.WF → a + t.dim = c → c ≤ N → FullRank B →
      ExecOps N R (compile isDual a c t) B B' →
      TreePost N R isDual a c t B B'
  | .id n, isDual, a, c, B, B', hwf, hdim, hcN, hfr, hexec =>
      compile_sound_id n isDual a c B B' hwf hdim hcN hfr hexec
  | .lll n r, isDual, a, c, B, B', hwf, hdim, hcN, hfr, hexec =>
      compile_sound_lll n r isDual a c B B' hwf hdim hcN hfr hexec
  | .svp n, isDual, a, c, B, B', hwf, hdim, hcN, _, hexec =>
      compile_sound_svp n isDual a c B B' hwf hdim hcN hexec
  | .dual n r t, isDual, a, c, B, B', hwf, hdim, hcN, hfr, hexec =>
      compile_sound_dual hR n r t isDual a c B B' hwf hdim hcN
        (compile_sound hR t (!isDual) a c B B' hwf.2.2.2.2
          (by dsimp [AepsTree.dim] at hdim; rw [hwf.2.2.1]; exact hdim) hcN hfr hexec)
  | .left n p r t1 t2, isDual, a, c, B, B', hwf, hdim, hcN, hfr, hexec => by
      dsimp only [AepsTree.WF] at hwf
      dsimp only [AepsTree.dim] at hdim
      obtain ⟨hr1, hrp, hpn, ht1_dim, ht1_rank, ht2_dim, ht2_rank, ht1_wf, ht2_wf⟩ := hwf
      cases isDual with
      | false =>
          simp only [compile, Bool.not_false, ↓reduceIte] at hexec
          obtain ⟨Bm, h1, h2⟩ := ExecOps.split_append hexec
          have ih1 := compile_sound hR t1 false a c B Bm ht1_wf (by rw [ht1_dim]; exact hdim) hcN hfr h1
          have ih2 := compile_sound hR t2 false a (a + p) Bm B' ht2_wf (by rw [ht2_dim]) (by omega)
            (ih1.1.fullRank hfr) h2
          exact compile_sound_left_false hR n p r t1 t2 a c B Bm B'
            hr1 hrp hpn ht1_dim ht1_rank ht2_dim ht2_rank hdim ih1 ih2
      | true =>
          simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
          obtain ⟨Bm, h1, h2⟩ := ExecOps.split_append hexec
          have ih1 := compile_sound hR t1 true a c B Bm ht1_wf (by rw [ht1_dim]; exact hdim) hcN hfr h1
          have ih2 := compile_sound hR t2 true (c - p) c Bm B' ht2_wf (by rw [ht2_dim]; omega) hcN
            (ih1.1.fullRank hfr) h2
          exact compile_sound_left_true hR n p r t1 t2 a c B Bm B'
            hr1 hrp hpn ht1_dim ht1_rank ht2_dim ht2_rank hdim hfr ih1 ih2
  | .right n p r t1 t2, isDual, a, c, B, B', hwf, hdim, hcN, hfr, hexec => by
      dsimp only [AepsTree.WF] at hwf
      dsimp only [AepsTree.dim] at hdim
      obtain ⟨hp1, hpr, hrn, ht1_dim, ht1_rank, ht2_dim, ht2_rank, ht1_wf, ht2_wf⟩ := hwf
      cases isDual with
      | false =>
          simp only [compile, Bool.not_false, ↓reduceIte] at hexec
          obtain ⟨Bm, h1, h2⟩ := ExecOps.split_append hexec
          have ih1 := compile_sound hR t1 false a c B Bm ht1_wf (by rw [ht1_dim]; exact hdim) hcN hfr h1
          have ih2 := compile_sound hR t2 false (a + p) c Bm B' ht2_wf (by rw [ht2_dim]; omega) hcN
            (ih1.1.fullRank hfr) h2
          exact compile_sound_right_false hR n p r t1 t2 a c B Bm B'
            hp1 hpr hrn ht1_dim ht1_rank ht2_dim ht2_rank hdim hfr ih1 ih2
      | true =>
          simp only [compile, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hexec
          obtain ⟨Bm, h1, h2⟩ := ExecOps.split_append hexec
          have ih1 := compile_sound hR t1 true a c B Bm ht1_wf (by rw [ht1_dim]; exact hdim) hcN hfr h1
          have ih2 := compile_sound hR t2 true a (c - p) Bm B' ht2_wf (by rw [ht2_dim]; omega)
            (by omega) (ih1.1.fullRank hfr) h2
          exact compile_sound_right_true hR n p r t1 t2 a c B Bm B'
            hp1 hpr hrn ht1_dim ht1_rank ht2_dim ht2_rank hdim hfr ih1 ih2

/-- Bridge: a top-level compiled tree with `dim = N`, `rank = 1`, and `gamma R t ≤ a / b`
yields `HermiteSVP.HermiteShortVector a b B (fun i => B' i 0)`. -/
theorem hermiteShortVector_of_compile {N a b bout : ℕ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (t : AepsTree) (hdim : t.dim = N) (hrank : t.rank = 1) (hwf : t.WF)
    {B B' : Matrix (Fin N) (Fin N) ℤ} (hfr : FullRank B) (hfit : EntriesFit bout B')
    (hexec : ExecOps N R (compile false 0 N t) B B')
    (hγ : gamma R t ≤ (a : ℝ) / (b : ℝ)) :
    HermiteSVP.HermiteShortVector a b B (fun i => B' i ⟨0, by
      cases t <;> dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim <;> omega⟩) := by
  have hN : 1 ≤ N := by
    cases t <;> dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim <;> omega
  have hpost := compile_sound hR t false 0 N B B' hwf (by omega) le_rfl hfr hexec
  obtain ⟨hu, _, _, hp, hdet⟩ := by
    simpa only [TreePost, Bool.not_false, ↓reduceIte, hrank, hdim, zero_add] using hpost
  have hspec : IntervalSplitLeftSpec N 0 N 1 (Nat.zero_le N) hN le_rfl (gamma R t) bout B B' :=
    { unimod := hu
      fits := hfit
      det_le := by
        rw [hu.windowDet_eq (Nat.zero_le N) le_rfl]
        simpa only [pow_one, Nat.cast_one, Nat.cast_zero, sub_zero] using hdet }
  exact hermiteShortVector_of_interval_split_one hN hfr hspec hγ

end HermiteSVP.ScheduleSoundness
