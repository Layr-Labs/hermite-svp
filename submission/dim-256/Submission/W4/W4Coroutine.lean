import Submission.W4.W4ExecutionSlide
import Submission.W4.W4ExecutionEscape
import Submission.W4.W4ExecutionPrep
import Submission.W4.W4ExecutionRand

/-!
# Wave-4 Master Coroutine & `RiscvPrefixCertificate` Constructor (`Submission/W4/W4Coroutine.lean`)

End-to-end verified RV64IM randomized `RiscvPrefixCertificate` constructor for BOTH Wave-4 tiers
(Compact Terabit `mLog2 = 31` AND Max-`γ` Exabit `mLog2 = 56`) across all dimensions `dim-256..1024`:
1. `buildCleanDConstraints_k_eq_m` & `checkW4PrefixCert_k_le`: proves `k`-independence of
   `W4PrefixCert` (`m ≤ k`), so one certificate per `m*` covers ALL `k ≥ m*`!
2. `w4_short_prefix_cleanD_hermite`: handles early-exit short prefixes `m* < esc.mDetMin`
   (`m* = 1`, `2 ≤ m* ≤ β` directly from `PrimalClean99`, and `β < m* < esc.mDetMin` via
   1-line `CoordBoundCert` on `buildCleanDConstraintsNoPref`).
3. `w4_reach_entry_from_init`: executes `CellStartup64.input_at` directly on `sInitW4`,
   runs Wave-3 preconditioner on `bkzImage` + `bkzExtRegs (w4SpaceBitsW3 ...)`, transports via
   `transport_w3_to_w4` (automatically keeping all W4 memory `= 0#64`!), and crosses `5381→5382→IDX_W4_ENTRY`.
4. `w4_done_exit_to_success_at`: executes `blkW4_done_exit_at` (`x21 := 0#64`, `RESUME_OUTPUT_IDX`)
   + `CellOuter64.output_success_at` + `transport_output`, giving deterministic `.success` HALT
   with exact `riscvDimensionOutput = w` whenever `HermiteShortVector` holds.
5. `w4_prefix_certificate`: composes ALL 4 execution paths (`k < w4MinDim`, `ESCAPE`,
   `m* < esc.mDetMin`, and randomized `blkW4_rand_birthday_at`) via `RandCps.finish_det_success`
   and `RandCps.withinResources_of_finish`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.Coroutine

open scoped ENNReal BigOperators
open OracleComp
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64
open HermiteSVP.Bkz HermiteSVP.Bkz.Layout HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program
  HermiteSVP.Bkz.Transport HermiteSVP.Bkz.Primitives HermiteSVP.Bkz.LiveState
  HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros HermiteSVP.Bkz.W3ControlBlocks
  HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine HermiteSVP.Bkz.W3MathBridge
  HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.SlideMath HermiteSVP.W4.ExecutionSlideCall
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape
  HermiteSVP.W4.ExecutionPrep HermiteSVP.W4.BabaiMath HermiteSVP.W4.RandMath
  HermiteSVP.W4.ExecutionBitonic HermiteSVP.W4.ExecutionReconstruct HermiteSVP.W4.ExecutionRand
  HermiteSVP.W4.FarkasVerifier HermiteSVP.W4.StrassenCertCheck HermiteSVP.W4.CleanD HermiteSVP.W4.FastCert
  HermiteSVP.W4.PolyBridge HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.RandBkzBridge

/-! ## Section 1: `k`-Independence of `W4PrefixCert` (`m ≤ k`) -/

/-- `dualConstraintsList k m β b1 = dualConstraintsList m m β b1` whenever `m ≤ k`,
because every dual block with `stop ≤ m` already satisfies `(q + 1) * β + 1 ≤ m ≤ k` and `q < (m + β) / β`! -/
theorem dualConstraintsList_k_eq_m {k m β b1 : Nat} (hmk : m ≤ k) :
    dualConstraintsList k m β b1 = dualConstraintsList m m β b1 := by
  unfold dualConstraintsList
  split_ifs with hβ
  · rfl
  · have hβpos : 0 < β := by omega
    have hdiv_le : (m + β) / β ≤ (k + β) / β := Nat.div_le_div_right (by omega)
    have hsplit : List.range ((k + β) / β) =
        List.range ((m + β) / β) ++
          (List.range ((k + β) / β - (m + β) / β)).map (fun i => (m + β) / β + i) := by
      have h1 : (k + β) / β = (m + β) / β + ((k + β) / β - (m + β) / β) := by omega
      conv_lhs => rw [h1, List.range_add]
    rw [hsplit, List.flatMap_append]
    conv_lhs =>
      arg 2
      rw [List.flatMap_eq_nil_iff.mpr (fun q hq => by
        simp only [List.mem_map, List.mem_range] at hq
        rcases hq with ⟨i, _, rfl⟩
        have hq_gt : m < ((m + β) / β + i + 1) * β + 1 := by
          have hdm := Nat.div_add_mod (m + β) β
          have hmod := Nat.mod_lt (m + β) hβpos
          have h1 : (m + β) / β + 1 ≤ (m + β) / β + i + 1 := by omega
          have h2 : ((m + β) / β + 1) * β ≤ ((m + β) / β + i + 1) * β := Nat.mul_le_mul_right β h1
          have h3 : m + β < ((m + β) / β + 1) * β := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((m + β) / β) β]; omega
          omega
        have hnot : ¬ (((m + β) / β + i + 1) * β + 1 ≤ k ∧
            ((m + β) / β + i) * β + 1 + 1 < min (((m + β) / β + i + 1) * β + 1) k ∧
            min (((m + β) / β + i + 1) * β + 1) k ≤ m) := by
          intro ⟨h1, _, h3⟩; omega
        simp only [hnot, ↓reduceIte])]
    rw [List.append_nil]
    apply List.flatMap_congr
    intro q _
    by_cases hqm : (q + 1) * β + 1 ≤ m
    · have hqk : (q + 1) * β + 1 ≤ k := le_trans hqm hmk
      have hminK : min ((q + 1) * β + 1) k = (q + 1) * β + 1 := Nat.min_eq_left hqk
      have hminM : min ((q + 1) * β + 1) m = (q + 1) * β + 1 := Nat.min_eq_left hqm
      simp only [hminK, hminM, hqk, hqm, true_and]
    · have hnotK : ¬ ((q + 1) * β + 1 ≤ k ∧ q * β + 1 + 1 < min ((q + 1) * β + 1) k ∧
          min ((q + 1) * β + 1) k ≤ m) := by
        intro ⟨h1, _, h3⟩; rw [Nat.min_eq_left h1] at h3; exact hqm h3
      have hnotM : ¬ ((q + 1) * β + 1 ≤ m ∧ q * β + 1 + 1 < min ((q + 1) * β + 1) m ∧
          min ((q + 1) * β + 1) m ≤ m) := fun h => hqm h.1
      simp only [hnotK, hnotM, ↓reduceIte]

theorem buildCleanDConstraints_k_eq_m {k m β b1 : Nat} (hmk : m ≤ k) (prefixSlackRhs d0Rhs : Int) :
    buildCleanDConstraints k m β b1 prefixSlackRhs d0Rhs =
      buildCleanDConstraints m m β b1 prefixSlackRhs d0Rhs := by
  unfold buildCleanDConstraints
  rw [dualConstraintsList_k_eq_m hmk]

theorem checkW4PrefixCert_k_le {c : W4PrefixCert} {k : Nat}
    (hchk : checkW4PrefixCert c = true) (hck : c.k = c.m) (hmk : c.m ≤ k) :
    checkW4PrefixCert { c with k := k } = true := by
  have hcs : buildCleanDConstraints k c.m c.β c.b1 c.prefixSlackRhs c.d0Rhs =
      buildCleanDConstraints c.k c.m c.β c.b1 c.prefixSlackRhs c.d0Rhs := by
    rw [buildCleanDConstraints_k_eq_m hmk, hck]
  unfold checkW4PrefixCert at hchk ⊢
  dsimp only at hchk ⊢
  rw [hcs]
  exact hchk

/-! ## Section 2: Short-Prefix Clean-`d` Hermite Bound (`m* < esc.mDetMin`) -/

/-- Constraints available from `HasW4SlideCleanD` alone (no `hpref` or `d0Lower`). -/
def buildCleanDConstraintsNoPref (m β b1 : Nat) : Array W4Constraint :=
  (lllConstraintsList m ++ primalConstraintsList m β ++ dualConstraintsList m m β b1).toArray

structure W4ShortPrefixCert where
  m    : Nat
  β    : Nat
  b1   : Nat
  u0   : Int
  cert : CoordBoundCert
  deriving Repr

def checkW4ShortPrefixCert (c : W4ShortPrefixCert) : Bool :=
  decide (0 < c.m) &&
    checkCoordBound c.m (buildCleanDConstraintsNoPref c.m c.β c.b1) 0 true c.u0 c.cert

private theorem dualClean99_congr' {k : Nat} {B : Hex.Matrix Int k k}
    {a₁ a₂ b₁ b₂ : Nat} {hb₁ : b₁ ≤ k} {hb₂ : b₂ ≤ k}
    (ha : a₁ = a₂) (hb : b₁ = b₂) (h : DualClean99 B a₁ b₁ hb₁) :
    DualClean99 B a₂ b₂ hb₂ := by
  subst ha; subst hb; exact h

theorem buildCleanDConstraintsNoPref_satisfied {k m β b1 : Nat} {B : Hex.Matrix Int k k}
    (hclean : HasW4SlideCleanD B β b1) (hm0 : 0 < m) (hm : m ≤ k) :
    ∀ c ∈ (buildCleanDConstraintsNoPref m β b1).toList,
      c.satisfied (W4_SCALE : ℝ) (dVec B m hm) := by
  intro c hc
  unfold buildCleanDConstraintsNoPref at hc
  rw [← dualConstraintsList_k_eq_m hm] at hc
  simp only [List.mem_append] at hc
  rcases hc with (hc | hc) | hc
  · unfold lllConstraintsList at hc
    simp only [List.mem_map, List.mem_range] at hc
    rcases hc with ⟨j, hj, rfl⟩
    exact w4_lllStep_satisfied B hclean.ind hclean.lll hm (by omega)
  · unfold primalConstraintsList at hc
    have hβ2 : ¬ β < 2 := by have := hclean.hβ_ge; omega
    rw [ite_eq_right hβ2] at hc
    simp only [List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨q, _, hq⟩
    split_ifs at hq with hlt
    · simp only [List.mem_map] at hq
      rcases hq with ⟨cEnd, hcEnd, rfl⟩
      have hcr := mem_natRangeIncl hcEnd
      have hmul_add : q * β + β = (q + 1) * β := by ring
      have hq_k : q * β + 1 < k := by omega
      have hL2 : 2 ≤ cEnd - q * β := by omega
      have hL96 : cEnd - q * β ≤ 96 := by have := hclean.hβ_le; omega
      have hpc : PrimalClean99 B (q * β) (q * β + (cEnd - q * β)) := by
        rw [show q * β + (cEnd - q * β) = cEnd by omega]
        exact primalClean99_subblock B (by omega) (by omega) (by omega) (hclean.primal_blocks q hq_k)
      exact w4_primalBlk_satisfied B hclean.ind hm hL2 hL96 (by omega) hpc
    · simp at hq
  · unfold dualConstraintsList at hc
    have hβ2 : ¬ β < 2 := by have := hclean.hβ_ge; omega
    rw [ite_eq_right hβ2] at hc
    simp only [List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨q, _, hq⟩
    set base := q * β + 1
    set stop := min ((q + 1) * β + 1) k
    by_cases hcond : (q + 1) * β + 1 ≤ k ∧ base + 1 < stop ∧ stop ≤ m
    · rw [ite_eq_left hcond] at hq
      rcases hcond with ⟨hq_full, hlt, hstop_m⟩
      have hmul_add : q * β + β = (q + 1) * β := by ring
      simp only [List.mem_append] at hq
      rcases hq with hsub | hfr
      · simp only [List.mem_map] at hsub
        rcases hsub with ⟨cStart, hcStart, rfl⟩
        have hcr := mem_natRangeIncl hcStart
        have hL2 : 2 ≤ stop - cStart := by omega
        have hL96 : stop - cStart ≤ 96 := by have := hclean.hβ_le; omega
        have hsubD : DualClean99 B cStart stop (Nat.min_le_right _ _) :=
          dualClean99_subblock B hclean.ind (by omega) (by omega) (Nat.min_le_right _ _) (hclean.dual_blocks q hq_full)
        have hdc : DualClean99 B (stop - 1 + 1 - (stop - cStart)) (stop - 1 + 1) (by omega) :=
          dualClean99_congr' (by omega) (by omega) hsubD
        exact w4_dualBlk_satisfied B hclean.ind hm hL2 hL96 (by omega) (by omega) hdc
      · by_cases hb1_lt : base + b1 < stop
        · rw [ite_eq_left hb1_lt] at hfr
          have hfc := hclean.dual_clean q hq_full hb1_lt
          unfold W3FrameClean at hfc
          simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte] at hfc
          rcases hfc with ⟨_, hmidD, hintP⟩
          simp only [List.mem_append] at hfr
          rcases hfr with hmd | hip
          · set lo := stop - min (2 * b1 - 1) (stop - base)
            set hiD := stop - b1 + 1
            by_cases hmd_ok : lo + 2 ≤ hiD ∧ hiD - lo ≤ 96
            · rw [ite_eq_left hmd_ok] at hmd
              simp only [List.mem_singleton] at hmd; subst hmd
              rcases hmd_ok with ⟨hlo2, hlo96⟩
              have hb1_1 := hclean.hb1_pos
              have hdc : DualClean99 B (hiD - 1 + 1 - (hiD - lo)) (hiD - 1 + 1) (by omega) :=
                dualClean99_congr' (by omega) (by omega) (hmidD (by omega))
              exact w4_dualBlk_satisfied B hclean.ind hm (by omega) hlo96 (by omega) (by omega) hdc
            · rw [ite_eq_right hmd_ok] at hmd; simp at hmd
          · simp only [List.mem_flatMap] at hip
            rcases hip with ⟨u, hu, huC⟩
            have hur := mem_natRangeIncl hu
            have hpu := hintP u hur.1 (by omega)
            set a := stop - 1 - u
            set hi := stop - (if u ≤ b1 then 1 else b1)
            simp only [List.mem_append] at huC
            rcases huC with hmp | hsp
            · by_cases hmp_ok : a + 2 ≤ hi ∧ hi - a ≤ 96
              · rw [ite_eq_left hmp_ok] at hmp
                simp only [List.mem_singleton] at hmp; subst hmp
                rcases hmp_ok with ⟨ha2, ha96⟩
                have hpc : PrimalClean99 B a (a + (hi - a)) := by
                  rw [show a + (hi - a) = hi by omega]; exact hpu
                exact w4_primalBlk_satisfied B hclean.ind hm (by omega) ha96 (by omega) hpc
              · rw [ite_eq_right hmp_ok] at hmp; simp at hmp
            · by_cases hub : u ≤ b1
              · rw [ite_eq_left hub] at hsp
                simp only [List.mem_filterMap] at hsp
                rcases hsp with ⟨cEnd, hcEnd, hcS⟩
                have hcr := mem_natRangeStride hcEnd
                by_cases hc96 : cEnd - a ≤ 96
                · rw [ite_eq_left hc96] at hcS
                  simp only [Option.some.injEq] at hcS; subst hcS
                  have hpc : PrimalClean99 B a (a + (cEnd - a)) := by
                    rw [show a + (cEnd - a) = cEnd by omega]
                    exact primalClean99_subblock B (by omega) (by omega) (by omega) hpu
                  exact w4_primalBlk_satisfied B hclean.ind hm (by omega) hc96 (by omega) hpc
                · rw [ite_eq_right hc96] at hcS; simp at hcS
              · rw [ite_eq_right hub] at hsp; simp at hsp
        · rw [ite_eq_right hb1_lt] at hfr; simp at hfr
    · rw [ite_eq_right hcond] at hq; simp at hq

private theorem gsoNormR_zero_eq {k : Nat} (hk1 : 1 ≤ k) (B : Hex.Matrix Int k k) (hind : B.independent) :
    gsoNormR B 0 = (Hex.GramSchmidt.Int.gramDet B 1 hk1 : ℝ) := by
  unfold gsoNormR
  rw [dite_eq_left (by omega : 0 < k)]
  have h := congrArg (fun q : Rat => (q : ℝ)) (Hex.GramSchmidt.Int.basis_normSq B hind 0 hk1)
  simp only [Rat.cast_div, Rat.cast_natCast, Hex.GramSchmidt.Int.gramDet_zero, Nat.cast_one, div_one] at h
  exact h

private theorem row0_norm_eq_gramDet {k : Nat} (hk1 : 1 ≤ k) {basis : Basis k} {bMat : Hex.Matrix Int k k}
    (hind : bMat.independent)
    (hmemLat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v) :
    (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) = ∑ c : Fin k, ((bMat.row ⟨0, hk1⟩)[c]) ^ 2 := by
  let du0 : Fin 1 → Int := fun _ => 1
  have hrm := reconstruct_vec_math hind le_rfl hk1 hmemLat du0 ⟨⟨0, by decide⟩, by decide⟩
  have hfunEq : (fun c : Fin k => ∑ j : Fin 1, du0 j * (bMat.row ⟨j.val, by omega⟩)[c]) =
      fun c => (bMat.row ⟨0, hk1⟩)[c] := by
    funext c; simp [du0]
  have hR := hrm.2.2
  rw [hfunEq] at hR
  have hrhs : (∑ i : Fin 1, (((du0 i : ℝ) + ∑ j : Fin 1, if i.val < j.val then
      (du0 j : ℝ) * ((Hex.GramSchmidt.entry (Hex.GramSchmidt.Int.coeffs bMat) ⟨j.val, by omega⟩ ⟨i.val, by omega⟩ : ℚ) : ℝ)
      else 0) ^ 2 * gsoNormR bMat i.val)) = (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : ℝ) := by
    simp only [Fin.sum_univ_one, Fin.val_zero, lt_self_iff_false, ↓reduceIte, du0, Int.cast_one, add_zero, one_pow, one_mul]
    exact gsoNormR_zero_eq hk1 bMat hind
  rw [hrhs] at hR
  exact_mod_cast hR.symm

/-- Helper: given `gsoNormR bMat 0 ≤ (gammaNum / gammaDen)^2 * (gramDet bMat k)^(1/k)` and lattice
equivalence with `basis`, row 0 of `bMat` satisfies `HermiteShortVector gammaNum gammaDen basis`. -/
theorem row0_hermite_of_gsoNorm_le {k gammaNum gammaDen : Nat} (hk1 : 1 ≤ k) (hgammaDen : 0 < gammaDen)
    (basis : Basis k) (bMat : Hex.Matrix Int k k)
    (hind : bMat.independent)
    (hlat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hle : gsoNormR bMat 0 ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 *
      (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :
    HermiteShortVector gammaNum gammaDen basis (fun c => (bMat.row ⟨0, hk1⟩)[c]) := by
  let w : Fin k → Int := fun c => (bMat.row ⟨0, hk1⟩)[c]
  have hmem : Hex.Matrix.memLattice (bkzFromBasis basis) (_root_.Vector.ofFn w) := by
    have hrow : _root_.Vector.ofFn w = bMat.row ⟨0, hk1⟩ := by ext c; simp [w]
    rw [hrow, ← hlat]
    exact Hex.Matrix.row_memLattice bMat ⟨0, hk1⟩
  have hnz : ∃ c : Fin k, w c ≠ 0 := by
    by_contra hall; push Not at hall
    have hpos := w3_gsoNormR_pos bMat hind 0 hk1
    have hsq := row0_norm_eq_gramDet hk1 hind hlat
    have hzero : (∑ c : Fin k, (w c) ^ 2 : Int) = 0 := by
      apply Finset.sum_eq_zero; intro c _; rw [hall c]; ring
    have hgd0 : Hex.GramSchmidt.Int.gramDet bMat 1 hk1 = 0 := by
      have : (Hex.GramSchmidt.Int.gramDet bMat 1 hk1 : Int) = 0 := hsq.trans hzero
      omega
    have hgn := gsoNormR_zero_eq hk1 bMat hind
    rw [hgd0] at hgn; simp at hgn; linarith
  have hsq : ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) = gsoNormR bMat 0 := by
    rw [← row0_norm_eq_gramDet hk1 hind hlat]
    exact (gsoNormR_zero_eq hk1 bMat hind).symm
  refine ⟨fun h0 => let ⟨c, hc⟩ := hnz; hc (congrFun h0 c), ?_, ?_⟩
  · have hlat' := bkzMemLattice_to_input basis (_root_.Vector.ofFn w) hmem
    have hfe : (fun i : Fin k => (_root_.Vector.ofFn w)[i]) = w := funext (fun i => by simp)
    rwa [hfe] at hlat'
  · have hdk_eq : (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) = (|basis.det| : ℝ) ^ 2 := by
      rw [hfull]
      have hfrom : (Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl : ℝ) = (basis.det : ℝ) ^ 2 := by
        exact_mod_cast bkzFromBasis_gramDet basis
      rw [hfrom]; simp only [sq_abs]
    have hD_nn : (0 : ℝ) ≤ (|basis.det| : ℝ) := by positivity
    have hrpow_eq : ((|basis.det| : ℝ) ^ 2) ^ ((1 : ℝ) / (k : ℝ)) = ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      rw [← Real.rpow_natCast (|basis.det| : ℝ) 2, ← Real.rpow_mul hD_nn,
        ← Real.rpow_natCast ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) 2, ← Real.rpow_mul hD_nn]
      congr 1; rw [one_div]; ring
    have hsq_eq : (squaredNorm w : ℝ) = ((∑ c : Fin k, (w c) ^ 2 : Int) : ℝ) := by
      unfold squaredNorm; push_cast; rfl
    have hv_le : (squaredNorm w : ℝ) ≤ (((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by
      rw [hsq_eq, hsq]
      calc gsoNormR bMat 0
          ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := hle
        _ = ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * ((|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by rw [hdk_eq, hrpow_eq]
        _ = (((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2 := by ring
    unfold HermiteLengthBound
    have hrhs_nn : 0 ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := by positivity
    calc Real.sqrt (squaredNorm w : ℝ)
        ≤ Real.sqrt ((((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹)) ^ 2) := Real.sqrt_le_sqrt hv_le
      _ = ((gammaNum : ℝ) / (gammaDen : ℝ)) * (|basis.det| : ℝ) ^ ((k : ℝ)⁻¹) := Real.sqrt_sq hrhs_nn

/-- Unified short-prefix Hermite bound for ANY `1 ≤ mStar < esc.mDetMin` when `HasW4SlideCleanD bMat β b1` holds! -/
theorem w4_short_prefix_cleanD_hermite {k mStar β b1 gammaNum gammaDen : Nat}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k) (hgammaDen : 0 < gammaDen)
    (basis : Basis k) (bMat : Hex.Matrix Int k k)
    (hclean : HasW4SlideCleanD bMat β b1)
    (hlat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hdetM : (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤
      (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) *
        (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    (hm1_ok : mStar = 1 → (2 : ℝ) ^ ((2 : ℝ) / (65536 : ℝ)) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmLeβ_ok : 2 ≤ mStar → mStar ≤ β →
      Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmGtβ_ok : β < mStar →
      ∃ sc : W4ShortPrefixCert,
        checkW4ShortPrefixCert sc = true ∧ sc.m = mStar ∧ sc.β = β ∧ sc.b1 = b1 ∧
        Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) *
          (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :
    HermiteShortVector gammaNum gammaDen basis (fun c => (bMat.row ⟨0, hk1⟩)[c]) := by
  apply row0_hermite_of_gsoNorm_le hk1 hgammaDen basis bMat hclean.ind hlat hfull
  have hdetK_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bMat hclean.ind k le_rfl (by omega)
  have hdetK_rpow_nn : 0 ≤ (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    le_of_lt (Real.rpow_pos_of_pos hdetK_pos _)
  have hdetM_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bMat hclean.ind mStar hmk (by omega)
  have hgn0_pos : 0 < gsoNormR bMat 0 := w3_gsoNormR_pos bMat hclean.ind 0 hk1
  have hgn0_eq : gsoNormR bMat 0 =
      Real.exp (dVec bMat mStar hmk ⟨0, by omega⟩) *
        (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := by
    unfold dVec
    rw [Real.exp_sub, Real.exp_log hgn0_pos, Real.rpow_def_of_pos hdetM_pos, mul_comm (Real.log _)]
    have hne : Real.exp ((1 : ℝ) / (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ)) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hne]
  by_cases hm_eq1 : mStar = 1
  · subst hm_eq1
    have hgn1 : gsoNormR bMat 0 = (Hex.GramSchmidt.Int.gramDet bMat 1 hmk : ℝ) :=
      gsoNormR_zero_eq hmk bMat hclean.ind
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at hdetM
    calc gsoNormR bMat 0 = (Hex.GramSchmidt.Int.gramDet bMat 1 hmk : ℝ) := hgn1
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) / (65536 : ℝ)) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := hdetM
      _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (hm1_ok rfl) hdetK_rpow_nn
  · by_cases hm_leβ : mStar ≤ β
    · have hpb0 : PrimalClean99 bMat 0 (min β k) := by
        simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using hclean.primal_blocks 0 (by omega)
      have hpc0 : PrimalClean99 bMat 0 (0 + mStar) := by
        rw [Nat.zero_add]
        exact primalClean99_subblock bMat (by omega) (le_min hm_leβ hmk) (Nat.min_le_right _ _) hpb0
      have hsat := w4_primalBlk_satisfied bMat hclean.ind hmk (by omega) (le_trans hm_leβ hclean.hβ_le) (by omega) hpc0
      have hsum0 : (∑ i : Fin mStar, dVec bMat mStar hmk i) = 0 := dVec_sum_zero bMat hclean.ind (by omega) hmk
      unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal rangeSum at hsat
      simp only [Nat.zero_add, dite_eq_left (by omega : 0 < mStar)] at hsat
      have hsub_sum : (∑ u : Fin mStar, if 0 ≤ u.val ∧ u.val < mStar then dVec bMat mStar hmk u else 0) = 0 := by
        have : ∀ u : Fin mStar, (if 0 ≤ u.val ∧ u.val < mStar then dVec bMat mStar hmk u else 0) = dVec bMat mStar hmk u :=
          fun u => ite_eq_left ⟨Nat.zero_le _, u.isLt⟩
        simp only [this, hsum0]
      rw [hsub_sum, sub_zero] at hsat
      have hmPos : (0 : ℝ) < (mStar : ℝ) := by exact_mod_cast (by omega : 0 < mStar)
      have hd0_le : dVec bMat mStar hmk ⟨0, by omega⟩ ≤ (w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ)) := by
        have hscPos : (0 : ℝ) < (W4_SCALE : ℝ) := by unfold W4_SCALE; norm_num
        rw [le_div_iff₀ (mul_pos hmPos hscPos)]
        have := (le_div_iff₀ hscPos).mp hsat
        linarith
      calc gsoNormR bMat 0
          = Real.exp (dVec bMat mStar hmk ⟨0, by omega⟩) * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := hgn0_eq
        _ ≤ Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
              ((2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hd0_le) hdetM (le_of_lt (Real.rpow_pos_of_pos hdetM_pos _)) (le_of_lt (Real.exp_pos _))
        _ = (Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ)))) *
              (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring
        _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (hmLeβ_ok (by omega) hm_leβ) hdetK_rpow_nn
    · obtain ⟨sc, hsc_chk, hscm, hscβ, hscb1, hsc_le⟩ := hmGtβ_ok (by omega)
      unfold checkW4ShortPrefixCert at hsc_chk
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hsc_chk
      rw [hscm, hscβ, hscb1] at hsc_chk
      have hd0_le : dVec bMat mStar hmk ⟨0, by omega⟩ ≤ (sc.u0 : ℝ) / (S_NAT : ℝ) := by
        have hb := checkCoordBound_sound (buildCleanDConstraintsNoPref mStar β b1) ⟨0, by omega⟩ true sc.u0 sc.cert
          hsc_chk.2 (dVec bMat mStar hmk) (dVec_sum_zero bMat hclean.ind (by omega) hmk)
          (buildCleanDConstraintsNoPref_satisfied hclean (by omega) hmk)
        simpa using hb
      calc gsoNormR bMat 0
          = Real.exp (dVec bMat mStar hmk ⟨0, by omega⟩) * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := hgn0_eq
        _ ≤ Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) *
              ((2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hd0_le) hdetM (le_of_lt (Real.rpow_pos_of_pos hdetM_pos _)) (le_of_lt (Real.exp_pos _))
        _ = (Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ)))) *
              (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring
        _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsc_le hdetK_rpow_nn

/-! ## Section 3: Startup + Wave-3 Preconditioner + Exit Bridge (`w4_reach_entry_from_init`) -/

theorem w4_short_prefix_cleanD_hermite_fast {k mStar β b1 gammaNum gammaDen : Nat}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k) (hgammaDen : 0 < gammaDen)
    (basis : Basis k) (bMat : Hex.Matrix Int k k)
    (hclean : HasW4SlideCleanD bMat β b1)
    (hlat : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice bMat v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v)
    (hfull : Hex.GramSchmidt.Int.gramDet bMat k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl)
    (hdetM : (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) ≤
      (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) *
        (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)))
    (hm1_ok : mStar = 1 → (2 : ℝ) ^ ((2 : ℝ) / (65536 : ℝ)) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmLeβ_ok : 2 ≤ mStar → mStar ≤ β →
      Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmGtβ_ok : β < mStar →
      ∃ sc : W4FastShortCert,
        checkW4FastShortCert sc = true ∧ sc.m = mStar ∧ sc.β = β ∧ sc.b1 = b1 ∧
        Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) *
          (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2) :
    HermiteShortVector gammaNum gammaDen basis (fun c => (bMat.row ⟨0, hk1⟩)[c]) := by
  apply row0_hermite_of_gsoNorm_le hk1 hgammaDen basis bMat hclean.ind hlat hfull
  have hdetK_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bMat hclean.ind k le_rfl (by omega)
  have hdetK_rpow_nn : 0 ≤ (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    le_of_lt (Real.rpow_pos_of_pos hdetK_pos _)
  have hdetM_pos : (0 : ℝ) < (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) := by
    exact_mod_cast Hex.GramSchmidt.Int.gramDet_pos bMat hclean.ind mStar hmk (by omega)
  have hgn0_pos : 0 < gsoNormR bMat 0 := w3_gsoNormR_pos bMat hclean.ind 0 hk1
  have hgn0_eq : gsoNormR bMat 0 =
      Real.exp (dVec bMat mStar hmk ⟨0, by omega⟩) *
        (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := by
    unfold dVec
    rw [Real.exp_sub, Real.exp_log hgn0_pos, Real.rpow_def_of_pos hdetM_pos, mul_comm (Real.log _)]
    have hne : Real.exp ((1 : ℝ) / (mStar : ℝ) * Real.log (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ)) ≠ 0 :=
      (Real.exp_pos _).ne'
    field_simp [hne]
  by_cases hm_eq1 : mStar = 1
  · subst hm_eq1
    have hgn1 : gsoNormR bMat 0 = (Hex.GramSchmidt.Int.gramDet bMat 1 hmk : ℝ) :=
      gsoNormR_zero_eq hmk bMat hclean.ind
    simp only [Nat.cast_one, div_one, Real.rpow_one, mul_one] at hdetM
    calc gsoNormR bMat 0 = (Hex.GramSchmidt.Int.gramDet bMat 1 hmk : ℝ) := hgn1
      _ ≤ (2 : ℝ) ^ ((2 : ℝ) / (65536 : ℝ)) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := hdetM
      _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
          mul_le_mul_of_nonneg_right (hm1_ok rfl) hdetK_rpow_nn
  · by_cases hm_leβ : mStar ≤ β
    · have hpb0 : PrimalClean99 bMat 0 (min β k) := by
        simpa [Nat.zero_mul, Nat.zero_add, Nat.one_mul] using hclean.primal_blocks 0 (by omega)
      have hpc0 : PrimalClean99 bMat 0 (0 + mStar) := by
        rw [Nat.zero_add]
        exact primalClean99_subblock bMat (by omega) (le_min hm_leβ hmk) (Nat.min_le_right _ _) hpb0
      have hsat := w4_primalBlk_satisfied bMat hclean.ind hmk (by omega) (le_trans hm_leβ hclean.hβ_le) (by omega) hpc0
      have hsum0 : (∑ i : Fin mStar, dVec bMat mStar hmk i) = 0 := dVec_sum_zero bMat hclean.ind (by omega) hmk
      unfold W4Constraint.satisfied W4Constraint.lhs W4Constraint.rhsInt ptVal rangeSum at hsat
      simp only [Nat.zero_add, dite_eq_left (by omega : 0 < mStar)] at hsat
      have hsub_sum : (∑ u : Fin mStar, if 0 ≤ u.val ∧ u.val < mStar then dVec bMat mStar hmk u else 0) = 0 := by
        have : ∀ u : Fin mStar, (if 0 ≤ u.val ∧ u.val < mStar then dVec bMat mStar hmk u else 0) = dVec bMat mStar hmk u :=
          fun u => ite_eq_left ⟨Nat.zero_le _, u.isLt⟩
        simp only [this, hsum0]
      rw [hsub_sum, sub_zero] at hsat
      have hmPos : (0 : ℝ) < (mStar : ℝ) := by exact_mod_cast (by omega : 0 < mStar)
      have hd0_le : dVec bMat mStar hmk ⟨0, by omega⟩ ≤ (w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ)) := by
        have hscPos : (0 : ℝ) < (W4_SCALE : ℝ) := by unfold W4_SCALE; norm_num
        rw [le_div_iff₀ (mul_pos hmPos hscPos)]
        have := (le_div_iff₀ hscPos).mp hsat
        linarith
      calc gsoNormR bMat 0
          = Real.exp (dVec bMat mStar hmk ⟨0, by omega⟩) * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := hgn0_eq
        _ ≤ Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
              ((2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hd0_le) hdetM (le_of_lt (Real.rpow_pos_of_pos hdetM_pos _)) (le_of_lt (Real.exp_pos _))
        _ = (Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ)))) *
              (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring
        _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (hmLeβ_ok (by omega) hm_leβ) hdetK_rpow_nn
    · obtain ⟨sc, hsc_chk, hscm, hscβ, hscb1, hsc_le⟩ := hmGtβ_ok (by omega)
      have hcleanS : HasW4SlideCleanD bMat sc.β sc.b1 := by rw [hscβ, hscb1]; exact hclean
      have hd0_le : dVec bMat mStar hmk ⟨0, by omega⟩ ≤ (sc.u0 : ℝ) / (S_NAT : ℝ) := by
        obtain ⟨_, hd0⟩ := checkW4FastShortCert_sound sc hsc_chk bMat hcleanS (hscm ▸ hmk)
        subst hscm; simpa using hd0
      calc gsoNormR bMat 0
          = Real.exp (dVec bMat mStar hmk ⟨0, by omega⟩) * (Hex.GramSchmidt.Int.gramDet bMat mStar hmk : ℝ) ^ ((1 : ℝ) / (mStar : ℝ)) := hgn0_eq
        _ ≤ Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) *
              ((2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hd0_le) hdetM (le_of_lt (Real.rpow_pos_of_pos hdetM_pos _)) (le_of_lt (Real.exp_pos _))
        _ = (Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ)))) *
              (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) := by ring
        _ ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 * (Hex.GramSchmidt.Int.gramDet bMat k le_rfl : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
            mul_le_mul_of_nonneg_right hsc_le hdetK_rpow_nn

/-! ## Section 3: Startup + Wave-3 Preconditioner + Exit Bridge (`w4_reach_entry_from_init`) -/


theorem W4SpaceOk.tightRegions_sub {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {p k : Nat} (hkp : k ≤ p) (hp : p ≤ maxDim) :
    RegionsSub (tightRegions p k a b) (w4ExtRegs w4 esc p k S a b) :=
  fun addr width h => hs.w3Regs_sub hkp hp addr width (hs.toW3.toBkz.tightRegions_sub hkp hp addr width h)

private theorem mem_setReg_eq (s : State) (r : Reg) (v : Word) : (s.setReg r v).mem = s.mem := by
  unfold MachineState.setReg; cases r <;> rfl

private theorem riscvDimInit_startup_fields {k : Nat} (p : Nat) (img : Riscv.Image) (basis : Basis k) (S a b : Nat) :
    (riscvDimensionInitial p img basis S a b).pc = pcAt 0 ∧
    (riscvDimensionInitial p img basis S a b).getReg .x15 = BitVec.ofNat 64 (bkzHeap p k a b) ∧
    (riscvDimensionInitial p img basis S a b).getReg .x10 = BitVec.ofNat 64 DIMENSION_INPUT_BASE ∧
    (riscvDimensionInitial p img basis S a b).getReg .x12 = BitVec.ofNat 64 k ∧
    (riscvDimensionInitial p img basis S a b).getReg .x11 = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem w4_initial_mem_eq_w3 {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (basis : Basis k) :
    (riscvDimensionInitial p (w4Image w4 esc) basis S a b).mem =
      (riscvDimensionInitial p (bkzImage w4.bkzCfg) basis (w4SpaceBitsW3 maxDim w4.bkzCfg a b) a b).mem := by
  have hdb4 : Riscv.dataBase (w4Image w4 esc) = 2 ^ 64 := by
    unfold Riscv.dataBase; rw [(w4Image_patched w4 esc hs.w3_on).data_empty]; rfl
  have hdb3 : Riscv.dataBase (bkzImage w4.bkzCfg) = 2 ^ 64 := by
    unfold Riscv.dataBase; rw [(bkzImage_patched w4.bkzCfg).data_empty]; rfl
  unfold riscvDimensionInitial; dsimp only
  simp only [mem_setReg_eq, hdb4, hdb3]
  funext word
  have hlt : ¬ (2 ^ 64 ≤ word.toNat) := by have := word.isLt; omega
  simp only [hlt, ↓reduceIte]

theorem w4_initial_word_zero {maxDim S a b p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {basis : Basis k} (hkp : k ≤ p) (hp : p ≤ maxDim)
    {off : Nat} (hoff : off < w4TotalScratchBytes w4) :
    (riscvDimensionInitial p (w4Image w4 esc) basis S a b).getMem (BitVec.ofNat 64 (bkzHeap p k a b + off)) = 0#64 := by
  have hf := hs.layout_facts hkp hp
  have hlt64 : bkzHeap p k a b + off < 2 ^ 64 := by omega
  have hge_out : riscvDimensionOutputBase p k ≤ bkzHeap p k a b + off := by
    unfold bkzHeap; omega
  have hdb4 : Riscv.dataBase (w4Image w4 esc) = 2 ^ 64 := by
    unfold Riscv.dataBase; rw [(w4Image_patched w4 esc hs.w3_on).data_empty]; rfl
  change (riscvDimensionInitial p (w4Image w4 esc) basis S a b).mem (BitVec.ofNat 64 (bkzHeap p k a b + off)) = 0#64
  unfold riscvDimensionInitial; dsimp only
  simp only [mem_setReg_eq, hdb4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
  have h1 : ¬ (DIMENSION_INPUT_BASE ≤ bkzHeap p k a b + off ∧ bkzHeap p k a b + off < riscvDimensionOutputBase p k) := by omega
  have h2 : ¬ (2 ^ 64 ≤ bkzHeap p k a b + off) := by omega
  simp only [h1, h2, ↓reduceIte]; rfl

theorem W4SpaceOk.input_data {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {p k : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    CellStartup64.Data (some (tightRegions p k a b))
      (riscvDimensionInitial p (w4Image w4 esc) basis S a b)
      (bkzHeap p k a b) DIMENSION_INPUT_BASE k (inputLimbs p) := by
  have hd3 := hs.toW3.toBkz.input_data basis hk0 hkp hp
  have hf4 := riscvDimInit_startup_fields p (w4Image w4 esc) basis S a b
  have hbase_eq : riscvDimensionOutputBase p k = DIMENSION_INPUT_BASE + 8 + 8 * k * k * inputLimbs p := by
    unfold riscvDimensionOutputBase inputBytes; ring
  exact ⟨hf4.1, hf4.2.1, hf4.2.2.1, hf4.2.2.2.1, hd3.positive, hd3.cutoff, hd3.space, hd3.access,
    hd3.limbPos, hd3.limbBound, hd3.before, by rw [← hbase_eq]; exact hf4.2.2.2.2, hd3.read, hd3.external⟩

/-- Executes `CellStartup64.input_at` directly on `sInitW4`, runs Wave-3 preconditioner
(`w3_reenter_lll_at → blk40_w3Entry_first_at → stageA → stageB`) on `bkzImage` + `bkzExtRegs (w4SpaceBitsW3)`,
transports via `transport_w3_to_w4` (proving all `W4Word`s stay `0#64`!), and crosses `5381 → 5382 → IDX_W4_ENTRY`! -/
theorem w4_reach_entry_from_init {maxDim S gammaNum gammaDen : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S gammaNum gammaDen) (certs : W4SubSolverCerts w4)
    {k : Nat} (p : Nat) (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim) (hinput : RiscvDimensionInput p basis) :
    let sInit := riscvDimensionInitial p (w4Image w4 esc) basis S gammaNum gammaDen
    let regs4 := some (w4ExtRegs w4 esc p k S gammaNum gammaDen)
    let w3Cap := CellRiscv64.coreBudget + 220 +
      w4.bkzCfg.tours1 * w3StageATourCap w4.bkzCfg maxDim certs.ch0.nodeUB +
      (w4.bkzCfg.tours - w4.bkzCfg.tours1) *
        w3StageBTourCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2
    ∃ (bOut : Hex.Matrix Int k k) (sEnt : State) (stEnt cyEnt : Nat)
      (liveE : BkzCell → Prop) (w3LiveE : W3Cell → Prop)
      (cellsE : AnyCell → Int) (w3CellsE : W3Cell → Int)
      (wordsE : BkzWord → Word) (w3WordsE : W3Word → Word),
      Cps (w4Image w4 esc) regs4 sInit sEnt stEnt cyEnt ∧
      stEnt ≤ w3Cap ∧ cyEnt ≤ w3Cap ∧
      sEnt.pc = pcAt IDX_W4_ENTRY ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p) w4 esc basis bOut sEnt
        liveE w3LiveE (fun _ => False) cellsE w3CellsE (fun _ => 0) wordsE w3WordsE (fun _ => 0#64) ∧
      ProgGenBkzRunRelW3 hk0 certs.hb1_2 certs.hβ2
        (bkzFromBasis basis) bOut w4.bkzCfg.tours1 (w4.bkzCfg.tours - w4.bkzCfg.tours1) := by
  intro sInit regs4 w3Cap
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hw3 := hs.w3_on
  have hpatch := w4Image_patched w4 esc hw3
  have hs3 := hs.toW3
  have hsubTight4 := W4SpaceOk.tightRegions_sub hs hkp hp
  have hw3f := hs3.w3_layout_facts hkp hp
  have hmemEq := w4_initial_mem_eq_w3 hs basis (p := p)
  -- Step 1: `CellStartup64.input_at` directly on `sInit`, transported to `w4Image` + `w4ExtRegs`!
  have hStart := CellStartup64.input_at (W4SpaceOk.input_data hs basis hk0 hkp hp)
  have hStartNotTrap : ¬ OutputTrap (CellStartup64.inputState k (inputLimbs p) sInit) := by
    intro ht; have hpc := hStart.pc
    rcases ht with ⟨i, hi1, hi2, hpi⟩ | ⟨i, hi1, hi2, hpi, _⟩ <;>
    · rw [hpc] at hpi; have := congrArg BitVec.toNat hpi
      unfold pcAt at this; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; omega
  obtain ⟨hcStart, hFrameStart⟩ := transport_core hpatch.toPatchedImage hsubTight4 hStart.execution hStartNotTrap
  have hStartW3Words : ∀ w : W3Word, w.placed w4.bkzCfg →
      (CellStartup64.inputState k (inputLimbs p) sInit).getMem (w.address w4.bkzCfg (bkzHeap p k gammaNum gammaDen)) = 0#64 :=
    fun w hw => by
      have h1 := hFrameStart _ (w3Word_outside_tightRegions w4.bkzCfg w hw hw3f.2)
      dsimp only [sInit]
      change (CellStartup64.inputState k (inputLimbs p) (riscvDimensionInitial p (w4Image w4 esc) basis S gammaNum gammaDen)).getMem
        (w.address w4.bkzCfg (riscvDimensionOutputBase p k + outputBytes p k gammaNum gammaDen)) = 0#64
      rw [h1]
      have hbnd := w.bounds w4.bkzCfg hw
      have hle4 := w3TotalScratchBytes_le_w4Total w4
      exact w4_initial_word_zero hs hkp hp (by omega)
  have hStartW4Words : ∀ w : W4Word, w.placed w4 →
      (CellStartup64.inputState k (inputLimbs p) sInit).getMem (w.address w4 (bkzHeap p k gammaNum gammaDen)) = 0#64 :=
    fun w hw => by
      have hbnd := w.bounds w4 hw
      have hge := W4Region.base_ge_w3_gap w4 w.kind.toRegion
      have hheap_tot : bkzHeap p k gammaNum gammaDen + w4TotalScratchBytes w4 ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2
      have hsc_le : CellLayout64.scratchBytes ≤ w3TotalScratchBytes w4.bkzCfg :=
        le_trans (scratchBytes_le_total w4.bkzCfg) (totalScratchBytes_le_w3Total w4.bkzCfg)
      have hout : OutsideRegions (tightRegions p k gammaNum gammaDen) (w.address w4 (bkzHeap p k gammaNum gammaDen)) := by
        unfold OutsideRegions tightRegions W4Word.address
        intro a1 width hcont hw0 _ _ heq
        simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at hcont
        have ha1_lt : a1 < bkzHeap p k gammaNum gammaDen + CellLayout64.scratchBytes := by
          unfold bkzHeap riscvDimensionOutputBase at *; rcases hcont with (h | h) | h <;> omega
        have hle_a1 : (BitVec.ofNat 64 a1 &&& ~~~7#64).toNat ≤ a1 := by
          rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.and_le_left
        have heq_n := congrArg BitVec.toNat heq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at heq_n
        omega
      rw [hFrameStart _ hout]
      exact w4_initial_word_zero hs hkp hp (by omega)
  -- Step 2: Run Wave-3 (`w3_reenter_lll_at → blk40_w3Entry_first_at → stageA → stageB`) on `bkzImage` + `w3Regs`!
  let s1 := CellStartup64.inputState k (inputLimbs p) sInit
  have hStartRealW3 : W3Realizes w4.bkzCfg s1 (bkzHeap p k gammaNum gammaDen)
      (fun _ => False) (fun _ => False)
      (fun | .base c => CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p) c | .bkz _ => 0)
      (fun _ => 0)
      (fun w => s1.getMem (w.address w4.bkzCfg (bkzHeap p k gammaNum gammaDen)))
      (fun _ => 0#64) :=
    (W3Realizes.of_base w4.bkzCfg hStart.realizes).congr (fun _ _ _ => rfl) (fun _ _ h => False.elim h)
      (fun _ _ => rfl) (fun w hw => hStartW3Words w hw)
  have hStartConst : CellLovasz64.Constants (CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p)) :=
    ⟨CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨3, by decide⟩,
     CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨2, by decide⟩⟩
  have hStartC1 : CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p) constantOne = 1 :=
    CellStartup64.loaded_constants sInit DIMENSION_INPUT_BASE k (inputLimbs p) ⟨1, by decide⟩
  have hStartBnd := CellRiscv64.startup_bounds k (inputLimbs p) (CellAbi64.widths p hp1024).2.1 hk1024
  have hInitInd : (bkzFromBasis basis).independent := bkzFromBasis_independent basis hinput.1
  have hInitEntry : TargetBounds.EntryBound (bkzFromBasis basis) :=
    TargetBounds.fromBasis_entries hp1024 basis hinput
  have hStartBasis : Initializer64.StoresBasis
      (CellPlan64.project (CellStartup64.loadedValues sInit DIMENSION_INPUT_BASE k (inputLimbs p)))
      (bkzFromBasis basis) := by
    rw [show bkzFromBasis basis = LLLInputBasis.fromBasis basis from rfl]
    refine CellIo64.inputRows_encoded_stores
      sInit DIMENSION_INPUT_BASE (inputLimbs p)
      CellStartup64.initialValues hk1024 _ ?_ (CellAbi64.widths p hp1024).1 ?_
    · intro i j l hl
      have hread := dimensionInitial_limb (by omega : p ≤ 1024) hkp (w4Image w4 esc) basis S gammaNum gammaDen j i l hl
      simpa only [sInit, CellIo64.inputWideAddress, LLLInputBasis.entry_fromBasis, Nat.add_comm, Nat.add_left_comm,
        Nat.add_assoc] using hread
    · intro i j
      rw [LLLInputBasis.entry_fromBasis]
      have hwidth : riscvDimensionEntryBits p + 1 ≤ 64 * inputLimbs p :=
        (gc_mul_ceilDiv (by decide : 0 < WORD_BITS)).le_u_l _
      have hval := (hinput.2 j i).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 by omega))
      have hab : |basis j i| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hval
      exact ⟨(abs_lt.mp hab).1.le, (abs_lt.mp hab).2⟩
  obtain ⟨s2, st2, cy2, c2, sState2, hc2, hst2, hcy2, hpc2, hReal2, h2_29, h2_30, h2_dest, h2_dim,
      hConst2, hC1_2, h2_b, h2_bound, h2_red, h2_view⟩ :=
    w3_reenter_lll_at hs3 hk0 hkp hp (bkzFromBasis basis) hInitEntry hInitInd
      hStartBasis hStartConst hStartC1
      s1 hStart.pc hStart.global hStart.dimension hStart.destination hStart.size hStartRealW3
  have hlat2 : ∀ v : _root_.Vector Int k, Hex.Matrix.memLattice sState2.b v ↔ Hex.Matrix.memLattice (bkzFromBasis basis) v := by
    rw [h2_b]; exact Hex.lllNative_memLattice_iff _ (99 / 100) (by norm_num) (by norm_num) hk0
  have hfull2 : Hex.GramSchmidt.Int.gramDet sState2.b k le_rfl = Hex.GramSchmidt.Int.gramDet (bkzFromBasis basis) k le_rfl := by
    rw [h2_b]; exact lllNative_fullDet _ (99 / 100) (by norm_num) (by norm_num) hk0 hInitInd
  obtain ⟨s3, bs3, w3W3, hc3, hbs3, hpc3, hReal3, h3_run, hctrl3, h3_29, h3_30⟩ :=
    blk40_w3Entry_first_at hs3.cfg_valid hs3.w3_on hk1024 (by have := certs.ht_lt; omega) rfl (hs3.w3Access hkp hp)
      s2 hpc2 h2_29 h2_30 hReal2
  have h3_dest : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 1) = BitVec.ofNat 64 (riscvDimensionOutputBase p k) :=
    (hctrl3 1 (by decide)).trans h2_dest
  have h3_dim : s3.getMem (slotAddress (bkzHeap p k gammaNum gammaDen) 2) = BitVec.ofNat 64 k :=
    (hctrl3 2 (by decide)).trans h2_dim
  -- Produce `(bOut, sEx, ...)` on `bkzImage` + `bkzExtRegs (w4SpaceBitsW3)` from `s1` to `IDX_EXIT`!
  have hW3Run : ∃ (bOut : Hex.Matrix Int k k) (sEx : State) (stEx cyEx : Nat)
      (liveE : BkzCell → Prop) (w3LiveE : W3Cell → Prop)
      (cellsE : AnyCell → Int) (w3CellsE : W3Cell → Int)
      (wordsE : BkzWord → Word) (w3WordsE : W3Word → Word),
      Cps (bkzImage w4.bkzCfg) (some (bkzExtRegs w4.bkzCfg p k (w4SpaceBitsW3 maxDim w4.bkzCfg gammaNum gammaDen) gammaNum gammaDen))
        s1 sEx stEx cyEx ∧
      stEx ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 150 +
        w4.bkzCfg.tours1 * w3StageATourCap w4.bkzCfg maxDim certs.ch0.nodeUB +
        (w4.bkzCfg.tours - w4.bkzCfg.tours1) *
          w3StageBTourCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 ∧
      cyEx ≤ CapacityBudget.initCap + CellOuter64.nativeBudget + 150 +
        w4.bkzCfg.tours1 * w3StageATourCap w4.bkzCfg maxDim certs.ch0.nodeUB +
        (w4.bkzCfg.tours - w4.bkzCfg.tours1) *
          w3StageBTourCap w4.bkzCfg maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 ∧
      sEx.pc = pcAt IDX_EXIT ∧
      W3CoreInv (maxDim := maxDim) (S := w4SpaceBitsW3 maxDim w4.bkzCfg gammaNum gammaDen)
        (a := gammaNum) (b := gammaDen) (p := p) w4.bkzCfg basis bOut sEx
        liveE w3LiveE cellsE w3CellsE wordsE w3WordsE ∧
      ProgGenBkzRunRelW3 hk0 certs.hb1_2 certs.hβ2
        (bkzFromBasis basis) bOut w4.bkzCfg.tours1 (w4.bkzCfg.tours - w4.bkzCfg.tours1) := by
    by_cases hk1 : k = 1
    · have hrunF : decide (1 < k ∧ 1 < w4.bkzCfg.beta ∧ 0 < w4.bkzCfg.tours) = false := by simp [hk1]
      rw [hrunF, ite_eq_right Bool.false_ne_true] at hpc3
      have hfixA : GenBkzTourRelW3 hk0 certs.hb1_2 sState2.b sState2.b := by
        unfold GenBkzTourRelW3
        have hgen : ∀ (m : Nat) (hm : m = 0) (hle : m ≤ k - 1),
            GenBkzTourPrefixRelW3 hk0 certs.hb1_2 m hle sState2.b sState2.b := by
          intro m hm _; subst hm; exact GenBkzTourPrefixRelW3.zero sState2.b
        exact hgen (k - 1) (by omega) le_rfl
      have hfixB : GenBkzTourRelW3 hk0 certs.hβ2 sState2.b sState2.b := by
        unfold GenBkzTourRelW3
        have hgen : ∀ (m : Nat) (hm : m = 0) (hle : m ≤ k - 1),
            GenBkzTourPrefixRelW3 hk0 certs.hβ2 m hle sState2.b sState2.b := by
          intro m hm _; subst hm; exact GenBkzTourPrefixRelW3.zero sState2.b
        exact hgen (k - 1) (by omega) le_rfl
      refine ⟨sState2.b, s3, _, _, (fun _ => False), (fun _ => False), c2, (fun _ => 0), _, w3W3,
        hc2.trans hc3, by omega, by omega, hpc3,
        ⟨h3_29, h3_30, h3_dest, h3_dim, hReal3, hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩, hlat2, hfull2⟩,
        ⟨sState2.b, sState2.b, h2_b, genBkzToursFromRelW3_repeat_fix hfixA w4.bkzCfg.tours1,
          genBkzToursFromRelW3_repeat_fix hfixB (w4.bkzCfg.tours - w4.bkzCfg.tours1)⟩⟩
    · have hrunT : decide (1 < k ∧ 1 < w4.bkzCfg.beta ∧ 0 < w4.bkzCfg.tours) = true := by
        simp; have := certs.hβ2; have := certs.ht1_lt; omega
      rw [hrunT, ite_eq_left rfl] at hpc3
      obtain ⟨h3_act, h3_tour, h3_pos, h3_och, h3_sp, _, _, _⟩ := h3_run hrunT
      have inv3 : W3OuterInv (maxDim := maxDim) (S := w4SpaceBitsW3 maxDim w4.bkzCfg gammaNum gammaDen)
          (a := gammaNum) (b := gammaDen) (p := p) w4.bkzCfg basis 0 0 false sState2.b s3
          (fun _ => False) (fun _ => False) c2 (fun _ => 0) _ w3W3 :=
        ⟨hpc3, ⟨h3_29, h3_30, h3_dest, h3_dim, hReal3, hConst2, hC1_2, ⟨sState2, rfl, h2_bound, h2_red, h2_view⟩,
          hlat2, hfull2⟩, h3_act, h3_tour, h3_pos, by simpa using h3_och, h3_sp⟩
      obtain ⟨bMid, s4, stA, cyA, l4, w3l4, c4, w3c4, w4', w3w4, hcA, hstA, hcyA, hRelA, inv4⟩ :=
        w3_stageA_tours_at hs3 certs.hb1_2 certs.hb1_64 certs.hb1_le (by have := certs.hb1_lt32; omega) certs.ht1_lt certs.ht_lt certs.ch0
          (by omega) hkp hp basis hinput w4.bkzCfg.tours1 0 (Nat.zero_add _) sState2.b s3
          (fun _ => False) (fun _ => False) c2 (fun _ => 0) _ w3W3 inv3
      obtain ⟨bOut, sEx, stB, cyB, lE, w3lE, cE, w3cE, wE, w3wE, hcB, hstB, hcyB, hpcE, coreE, hRelB⟩ :=
        w3_stageB_tours_at hs3 certs.hb1_2 certs.hb1_64 certs.hb1_lt32 certs.hb2_lt33 certs.hβ2 certs.hβ90 certs.ht_lt
          certs.ch0 certs.hCert1Top certs.hLvl2 (by omega) hkp hp basis hinput
          (w4.bkzCfg.tours - w4.bkzCfg.tours1) w4.bkzCfg.tours1 le_rfl (by have := certs.ht1_lt; omega) (by have := certs.ht1_lt; omega)
          bMid s4 l4 w3l4 c4 w3c4 w4' w3w4 inv4
      refine ⟨bOut, sEx, _, _, lE, w3lE, cE, w3cE, wE, w3wE,
        ((hc2.trans hc3).trans hcA).trans hcB, by omega, by omega, hpcE, coreE,
        ⟨sState2.b, bMid, h2_b, hRelA, hRelB⟩⟩
  obtain ⟨bOut, sEx, stEx, cyEx, lE, w3lE, cE, w3cE, wE, w3wE, hcW3, hstW3, hcyW3, hpcEx, coreE, hProg⟩ := hW3Run
  -- Step 3: Transport Wave-3 run to `w4Image` + `w4ExtRegs`, framing ALL W4 words = `0#64`!
  obtain ⟨hcW3_4, hFrameW3⟩ := transport_w3_to_w4 hpatch (hs.w3Regs_sub hkp hp) hcW3
    (not_outputTrap_of_ge_3600 (by unfold IDX_EXIT; decide) (by unfold IDX_EXIT; decide) hpcEx)
  have hExW4Words : ∀ w : W4Word, w.placed w4 →
      sEx.getMem (w.address w4 (bkzHeap p k gammaNum gammaDen)) = 0#64 := fun w hw => by
    have hbnd := w.bounds w4 hw
    have hge := W4Region.base_ge_w3_gap w4 w.kind.toRegion
    have hheap_tot : bkzHeap p k gammaNum gammaDen + w4TotalScratchBytes w4 ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2
    have hfix_diff : (fixedSpaceBits maxDim maxDim (bkzImage w4.bkzCfg) gammaNum gammaDen -
        fixedSpaceBits p k (bkzImage w4.bkzCfg) gammaNum gammaDen) / 8 + 2 < W4_GAP_BYTES := by
      have hi : inputBytes maxDim maxDim ≤ 8 + 8 * 1024 * 1024 * 5 := by
        unfold inputBytes
        have h1 : inputLimbs maxDim ≤ 5 := by
          have := CellAbi64.widths maxDim hs.maxDim_le; omega
        have h2 : maxDim * maxDim ≤ 1024 * 1024 := Nat.mul_le_mul hs.maxDim_le hs.maxDim_le
        have h3 : maxDim * maxDim * inputLimbs maxDim ≤ 1024 * 1024 * 5 := Nat.mul_le_mul h2 h1
        omega
      have ho : outputBytes maxDim maxDim gammaNum gammaDen ≤ 8 * 1024 * 9 := by
        unfold outputBytes
        have h1 : maxDim * outputLimbs maxDim gammaNum gammaDen ≤ 1024 * 9 := Nat.mul_le_mul hs.maxDim_le hs.outLimbs_le
        rw [Nat.mul_assoc]; omega
      unfold fixedSpaceBits W4_GAP_BYTES; omega
    have hsc_w3 : (w4SpaceBitsW3 maxDim w4.bkzCfg gammaNum gammaDen -
        fixedSpaceBits p k (bkzImage w4.bkzCfg) gammaNum gammaDen) / 8 <
        w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES := by
      unfold w4SpaceBitsW3; omega
    have hbase_le : w.kind.toRegion.base w4 ≤ w.offset w4 := by
      unfold W4Word.offset W4WordKind.base; omega
    have hout : OutsideRegions
        (bkzExtRegs w4.bkzCfg p k (w4SpaceBitsW3 maxDim w4.bkzCfg gammaNum gammaDen) gammaNum gammaDen)
        (w.address w4 (bkzHeap p k gammaNum gammaDen)) := by
      unfold OutsideRegions bkzExtRegs dimensionRegions W4Word.address
      intro a1 width hcont hw0 _ _ heq
      simp only [Bool.or_eq_true, regionContains, decide_eq_true_eq] at hcont
      have ha1_lt : a1 < bkzHeap p k gammaNum gammaDen + w3TotalScratchBytes w4.bkzCfg + W4_GAP_BYTES := by
        unfold bkzHeap riscvDimensionOutputBase at *; rcases hcont with (h | h) | h <;> omega
      have hle_a1 : (BitVec.ofNat 64 a1 &&& ~~~7#64).toNat ≤ a1 := by
        rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.and_le_left
      have heq_n := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at heq_n
      omega
    rw [hFrameW3 _ hout]
    exact hStartW4Words w hw
  have hExRealW4 : W4Realizes w4 sEx (bkzHeap p k gammaNum gammaDen)
      lE w3lE (fun _ => False) cE w3cE (fun _ => 0) wE w3wE (fun _ => 0#64) :=
    ⟨coreE.realizes, fun _ _ h => False.elim h, fun w hw => hExW4Words w hw⟩
  -- Step 4: 2-cycle exit bridge `IDX_EXIT → 5382 → IDX_W4_ENTRY`!
  obtain ⟨sEnt, hcBr, hpcEnt, hmBr, rBr⟩ := blk22_exit_to_w4_entry_at (regions := regs4) hw3 sEx hpcEx
  have hcb := init_add_native_le_coreBudget
  have hcore_eq : CellRiscv64.coreBudget = CapacityBudget.initCap + CellOuter64.nativeBudget + 1000000000 := rfl
  have hstS := hStartBnd.1
  have hcyS := hStartBnd.2
  refine ⟨bOut, sEnt, _, _, lE, w3lE, cE, w3cE, wE, w3wE,
    (hcStart.trans hcW3_4).trans hcBr, by omega, by omega, hpcEnt,
    ⟨⟨(rBr .x29 (by decide)).trans coreE.reg29, (rBr .x30 (by decide)).trans coreE.reg30,
      (congrFun hmBr _).trans coreE.slotDest, (congrFun hmBr _).trans coreE.slotDim,
      (hExRealW4.of_mem_eq hmBr).w3, coreE.consts, coreE.constOne, coreE.nativeState,
      coreE.memLattice, coreE.fullDet⟩, hExRealW4.of_mem_eq hmBr⟩, hProg⟩

/-! ## Section 4: Terminal Output Bridge (`w4_done_exit_to_success_at`) -/

/-- Executes `blkW4_done_exit_at` (`x21 := 0#64`, `RESUME_OUTPUT_IDX`) + `CellOuter64.output_success_at`
+ `transport_output` from ANY `W4OutputReady` state at `IDX_W4_DONE_EXIT`! -/
theorem w4_done_exit_to_success_at {maxDim S gammaNum gammaDen p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S gammaNum gammaDen) (hgammaDen : 0 < gammaDen)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis) {s : State} {w : Fin k → Int}
    (hpc : s.pc = pcAt IDX_W4_DONE_EXIT)
    (hOut : W4OutputReady (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p) w4 esc basis s w) :
    let regs4 := some (w4ExtRegs w4 esc p k S gammaNum gammaDen)
    ∃ (sLast : State) (stOut cyOut : Nat),
      stOut ≤ 300010 ∧ cyOut ≤ 300010 ∧
      (∀ fuel, stOut ≤ fuel →
        Riscv.execute (w4Image w4 esc) fuel s regs4 =
          { exit := .success, state := sLast, cycles := cyOut }) ∧
      (HermiteShortVector gammaNum gammaDen basis w →
        riscvDimensionOutput p k gammaNum gammaDen sLast = w) := by
  intro regs4
  have hp1024 : p ≤ 1024 := hp.trans hs.maxDim_le
  have hk1024 : k ≤ 1024 := hkp.trans hp1024
  have hw3 := hs.w3_on
  obtain ⟨sRes, hcDone, hpcRes, hmDone, hx21, rDone⟩ := blkW4_done_exit_at (regions := regs4) hw3 s hpc
  obtain ⟨bc, hRealBc, hBasW⟩ := hOut.baseView
  have hOutData := hs.toW3.toBkz.output_data hkp hp (sRes.setPC (pcAt 2989))
    ((rDone .x29 (by decide)).trans hOut.reg29) ((rDone .x30 (by decide)).trans hOut.reg30)
    ((congrFun hmDone _).trans hOut.slotDest) ((congrFun hmDone _).trans hOut.slotDim)
  have hReal2989 : CellHeap64.Realizes (sRes.setPC (pcAt 2989)) (bkzHeap p k gammaNum gammaDen) bc :=
    CellHeap64.realizes_of_memory hRealBc hmDone
  obtain ⟨sLast, stO, cyO, hRunOut, hWritten, hstO, hcyO⟩ :=
    CellOuter64.output_success_at hOutData bc hReal2989 rfl
  obtain ⟨hstO1, hcyO1, hRunExt⟩ := transport_output (w4Image_patched w4 esc hw3).toPatchedImage
    (W4SpaceOk.tightRegions_sub hs hkp hp) hpcRes hx21 hRunOut
  have hout_le : outputLimbs p gammaNum gammaDen ≤ 9 := (outputLimbs_mono_p hp).trans hs.outLimbs_le
  have hstO_le : stO ≤ 300000 := by
    have := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 41); omega
  have hcyO_le : cyO ≤ 300000 := by
    have := Nat.mul_le_mul hk1024 (Nat.add_le_add_left (Nat.mul_le_mul_left 16 hout_le) 46); omega
  refine ⟨sLast, 3 + (stO - 1), 3 + (cyO - 1), by omega, by omega, ?_, ?_⟩
  · intro fuel hfuel
    let extra := fuel - (3 + (stO - 1))
    have hf : fuel = 3 + ((stO - 1) + extra) := by omega
    rw [hf, hcDone, hRunExt extra]; rfl
  · intro hQual
    funext i
    have hrt := hermite_output_roundTrip hk0 hkp hp1024 hgammaDen hinput hQual.2.2 i
    refine Eq.trans ?_ hrt
    apply CellIo64.decode_congr
    intro j hj
    rw [← hBasW i]
    exact hWritten i ⟨j, hj⟩

/-! ## Section 5: Master `w4TotalCyclesCap` & `w4_prefix_certificate` -/

/-- Worst-case step & cycle upper bound across ALL 4 Wave-4 branches (`k < w4MinDim`, `ESCAPE`,
short prefix `m* < mDetMin`, and full randomized birthday collision engine)! -/
def w4TotalCyclesCap (w4 : W4Config) (esc : W4EscParams) (maxDim node0 node1Top node1In node2 : Nat) : Nat :=
  CellRiscv64.coreBudget + 220 +
    w4.bkzCfg.tours1 * w3StageATourCap w4.bkzCfg maxDim node0 +
    (w4.bkzCfg.tours - w4.bkzCfg.tours1) * w3StageBTourCap w4.bkzCfg maxDim node0 node1Top node1In node2 +
    45 + w4SlideLoopCap w4 maxDim node0 node1Top node1In node2 +
    max (w4EscapeCap w4 esc maxDim node0 node1Top node1In node2)
      (w4PrepCapFull w4 maxDim + w4BirthdayCap w4 maxDim) +
    300100

private theorem bud_branchA {a b c d e W x y : Nat}
    (hx : x ≤ a) (hy : y ≤ 45) (hb : a + 45 + b + max c (d + e) + 300100 ≤ W) :
    x + y + 300010 ≤ W := by omega

private theorem bud_branchC {a b c d e W x y z w : Nat}
    (hx : x ≤ a) (hy : y ≤ 45) (hz : z ≤ b) (hw : w ≤ d)
    (hb : a + 45 + b + max c (d + e) + 300100 ≤ W) :
    x + y + z + w + 300010 ≤ W := by have := le_max_right c (d + e); omega

private theorem bud_branchD {a b c d e W x y z w : Nat}
    (hx : x ≤ a) (hy : y ≤ 45) (hz : z ≤ b) (hw : w ≤ d)
    (hb : a + 45 + b + max c (d + e) + 300100 ≤ W) :
    x + y + z + w + e + 300010 ≤ W := by have := le_max_right c (d + e); omega

private theorem bud_branchB {a b c d e W x y z w : Nat}
    (hx : x ≤ a) (hy : y ≤ 45) (hz : z ≤ b) (hw : w ≤ c)
    (hb : a + 45 + b + max c (d + e) + 300100 ≤ W) :
    x + y + z + w + 300010 ≤ W := by have := le_max_left c (d + e); omega

/-- Helper: deterministic successful execution from `sInit` to `IDX_W4_DONE_EXIT` with `HermiteShortVector`
satisfies `RiscvDimensionSolvesWithin` (probability `1 ≥ 99/100`)! -/
private theorem w4_det_done_solves {maxDim S W gammaNum gammaDen p k : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S gammaNum gammaDen) (hgammaDen : 0 < gammaDen)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {basis : Basis k} (hinput : RiscvDimensionInput p basis)
    {sDone : State} {stD cyD : Nat} {w : Fin k → Int}
    (hcD : Cps (w4Image w4 esc) (some (w4ExtRegs w4 esc p k S gammaNum gammaDen))
      (riscvDimensionInitial p (w4Image w4 esc) basis S gammaNum gammaDen) sDone stD cyD)
    (hpcD : sDone.pc = pcAt IDX_W4_DONE_EXIT)
    (hOut : W4OutputReady (maxDim := maxDim) (S := S) (a := gammaNum) (b := gammaDen) (p := p) w4 esc basis sDone w)
    (hQual : HermiteShortVector gammaNum gammaDen basis w)
    (hbud : stD + 300010 ≤ W ∧ cyD + 300010 ≤ W) :
    let run := Riscv.executeRandomized (w4Image w4 esc) W
      (riscvDimensionInitial p (w4Image w4 esc) basis S gammaNum gammaDen)
      (some (w4ExtRegs w4 esc p k S gammaNum gammaDen))
    (∀ r ∈ support run, r.withinResources W) ∧
      REQUIRED_SUCCESS_PROBABILITY ≤ Pr{let r ← run}[r.exit = .success ∧
        HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state)] := by
  obtain ⟨sLast, stO, cyO, hstO, hcyO, hExec, hOutEq⟩ :=
    w4_done_exit_to_success_at hs hgammaDen hk0 hkp hp hinput hpcD hOut
  have hDet : Riscv.execute (w4Image w4 esc) W
      (riscvDimensionInitial p (w4Image w4 esc) basis S gammaNum gammaDen)
      (some (w4ExtRegs w4 esc p k S gammaNum gammaDen)) =
      { exit := .success, state := sLast, cycles := cyD + cyO } := by
    have hsp : W = stD + (W - stD) := by omega
    rw [hsp, hcD, hExec (W - stD) (by omega)]; rfl
  have hRunEq := executeRandomized_of_det_success (w4Image w4 esc) W
    (riscvDimensionInitial p (w4Image w4 esc) basis S gammaNum gammaDen)
    sLast (cyD + cyO) (some (w4ExtRegs w4 esc p k S gammaNum gammaDen)) hDet
  dsimp only; rw [hRunEq]
  refine ⟨?_, ?_⟩
  · intro r hr
    simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr
    dsimp only [Execution.withinResources]
    exact ⟨Or.inl rfl, by omega⟩
  · have hgood : ({ exit := .success, state := sLast, cycles := cyD + cyO } : Execution).exit = .success ∧
        HermiteShortVector gammaNum gammaDen basis
          (riscvDimensionOutput p k gammaNum gammaDen ({ exit := .success, state := sLast, cycles := cyD + cyO } : Execution).state) :=
      ⟨rfl, by dsimp only; rw [hOutEq hQual]; exact hQual⟩
    have h1 : (1 : ENNReal) ≤ Pr{let r ← (pure ({ exit := .success, state := sLast, cycles := cyD + cyO } : Execution) : ProbComp Execution)}[
        r.exit = .success ∧ HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state)] := by
      rw [← OracleComp.prEvent_true_eq_one (mx := (pure ({ exit := .success, state := sLast, cycles := cyD + cyO } : Execution) : ProbComp Execution))]
      exact prEvent_mono_of_support _ _ _ fun r hr _ => by
        simp only [support_pure, Set.mem_singleton_iff] at hr; subst hr; exact hgood
    have h99 : REQUIRED_SUCCESS_PROBABILITY ≤ (1 : ENNReal) := by
      unfold REQUIRED_SUCCESS_PROBABILITY
      exact ENNReal.div_le_of_le_mul (by norm_num)
    exact le_trans h99 h1

/-- **Master Wave-4 `RiscvPrefixCertificate` Constructor** (`w4Image w4 esc`):
unifies BOTH Compact Terabit (`mLog2 = 31`) AND Max-`γ` Exabit (`mLog2 = 56`) tiers across
ALL supported dimensions `dim-256..1024`, using `k`-independent `W4PrefixCert`s! -/
theorem w4_prefix_certificate {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {w4 : W4Config} {esc : W4EscParams}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : W4SpaceOk maxDim w4 esc spaceBound gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (bp : W4BabaiParams w4 esc)
    (bw : W4BirthdayWitness w4)
    (hwMu50 : 50 ≤ w4.wMuDigits)
    (hb1_eff : w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta = w4.w4SlideB1)
    -- Quality for low dimensions `1 ≤ k < w4.w4MinDim` (directly from Wave-3 preconditioner)
    (hQualLow : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkl : k < w4.w4MinDim) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRelW3 hk0 certs.hb1_2 certs.hβ2
        (bkzFromBasis basis) bOut w4.bkzCfg.tours1 (w4.bkzCfg.tours - w4.bkzCfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    -- Short-prefix guards (`m* < esc.mDetMin`)
    (hm1_ok : (2 : ℝ) ^ ((2 : ℝ) / (65536 : ℝ)) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmLeβ_ok : ∀ mStar, 2 ≤ mStar → mStar ≤ w4.w4SlideBeta → mStar < esc.mDetMin →
      Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmGtβ_ok : ∀ mStar, w4.w4SlideBeta < mStar → mStar < esc.mDetMin →
      ∃ sc : W4ShortPrefixCert,
        checkW4ShortPrefixCert sc = true ∧ sc.m = mStar ∧ sc.β = w4.w4SlideBeta ∧ sc.b1 = w4.w4SlideB1 ∧
        Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) *
          (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    -- `k`-independent `W4PrefixCert` provider (`cert.k = mStar`) for ALL `mStar ∈ [esc.mDetMin, maxDim]`!
    (hPrefixCert : ∀ mStar, esc.mDetMin ≤ mStar → mStar ≤ maxDim →
      ∃ (cert : W4PrefixCert) (T0 : ℝ),
        checkW4PrefixCert cert = true ∧
        cert.k = mStar ∧ cert.m = mStar ∧
        cert.β = w4.w4SlideBeta ∧ cert.b1 = w4.w4SlideB1 ∧
        cert.B = w4.bBits ∧ cert.E = w4.eBits ∧
        512 ≤ cert.prefixSlackRhs ∧ 1024 ≤ cert.epsNum ∧
        0 < T0 ∧
        (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0 ∧
        T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 ∧
        (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
          (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hbudget : w4TotalCyclesCap w4 esc maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 ≤ cycleBound) :
    RiscvPrefixCertificate maxDim (w4Image w4 esc) cycleBound spaceBound gammaNum gammaDen := by
  refine ⟨hdim, by rw [w4Image_length w4 esc hs.w3_on]; unfold W4_TOTAL_CODE_LEN; decide, hcyc, hmult, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  intro basis hinput
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  let sInit := riscvDimensionInitial p (w4Image w4 esc) basis spaceBound gammaNum gammaDen
  let regs4 := some (w4ExtRegs w4 esc p k spaceBound gammaNum gammaDen)
  -- Phase 1: Startup + Wave-3 preconditioner → `IDX_W4_ENTRY` with `w4Persist[0] = 0#64`!
  obtain ⟨bPre, sEnt, stEnt, cyEnt, lE, w3lE, cE, w3cE, wE, w3wE, hcEnt, hstEnt, hcyEnt, hpcEnt, coreEnt, hProg⟩ :=
    w4_reach_entry_from_init hs certs p basis hk0 hkp hp hinput
  have hDisp := blkW4_entry_dispatch_at hs sp.hmin_lt hk1024 hkp hp coreEnt hpcEnt 0 (Or.inl rfl) rfl
  by_cases hkLow : k < w4.w4MinDim
  · -- Branch A (`k < w4.w4MinDim`): `ENTRY` jumps directly to `IDX_W4_DONE_EXIT`!
    obtain ⟨sDone, bsD, hcD, hbsD, hpcD, hmD, coreDone⟩ := hDisp.2.2.1 rfl hkLow
    have hQual := hQualLow hk0 hkLow (hkp.trans hp) basis hinput.1 bPre hProg
    exact w4_det_done_solves hs hmult.2 hk0 hkp hp hinput (hcEnt.trans hcD) hpcD
      (W4CoreInv.toOutputReady hk0 coreDone) hQual
      ⟨bud_branchA hstEnt (by omega) hbudget, bud_branchA hcyEnt (by omega) hbudget⟩
  · -- `w4.w4MinDim ≤ k`: `ENTRY` sets `w4Persist[0] := 1#64` and enters `IDX_W4_SLIDE_INIT`!
    have hkMin : w4.w4MinDim ≤ k := by omega
    obtain ⟨sSl0, bsSl0, hcSl0, hbsSl0, hpcSl0, coreSl0⟩ := hDisp.2.2.2 rfl hkMin
    -- Phase 2: Wave-4 Slide loop (`IDX_W4_SLIDE_INIT → IDX_W4_PREP ∨ IDX_W4_ESCAPE`)!
    obtain ⟨bSl, sSl1, stSl, cySl, lS, w3lS, w4lS, cS, w3cS, w4cS, wS, w3wS, w4wS,
        hcSl, hstSl, hcySl, coreSl, hSlOut⟩ :=
      w4_slide_loop_at hs sp certs hkMin hkp hp hinput coreSl0 hpcSl0 (by simp)
    rcases hSlOut with ⟨hpcPrep, hCleanRaw⟩ | ⟨hpcEsc, hActEsc, hFullEsc, dP, dD, hdP, hdD, hExh⟩
    · -- Phase 3 (`IDX_W4_PREP`): run `blkW4_prep_at`!
      have hClean : HasW4SlideCleanD bSl w4.w4SlideBeta w4.w4SlideB1 := by rwa [← hb1_eff]
      obtain hPrepOut := blkW4_prep_at hs bp.prep hk0 hkp hp hinput coreSl hpcPrep
      rcases hPrepOut with
        ⟨mStar, hm1, hmk, sDone, stP, cyP, w4WD, hmDetLt, hcP, hstP, hcyP, hpcD, coreDone, hdetM⟩ |
        ⟨mStar, hm1, hmk, sTF, stP, cyP, cP, w4lP, w4cP, w4wP, pAlloc, eAlloc, muInt,
          hcP, hstP, hcyP, hpcTF, coreTF, prepTF⟩
      · -- Branch C (`mStar < esc.mDetMin`): deterministic short-prefix win!
        have hQual := w4_short_prefix_cleanD_hermite hk0 hm1 hmk hmult.2 basis bSl hClean
          coreSl.w3.memLattice coreSl.w3.fullDet hdetM
          (fun _ => hm1_ok) (fun h2 hle => hmLeβ_ok mStar h2 hle hmDetLt)
          (fun hgt => hmGtβ_ok mStar hgt hmDetLt)
        exact w4_det_done_solves hs hmult.2 hk0 hkp hp hinput
          (((hcEnt.trans hcSl0).trans hcSl).trans hcP) hpcD (W4CoreInv.toOutputReady hk0 coreDone) hQual
          ⟨bud_branchC hstEnt (by omega) hstSl hstP hbudget, bud_branchC hcyEnt (by omega) hcySl hcyP hbudget⟩
      · -- Branch D (`esc.mDetMin ≤ mStar`): Randomized Birthday Collision Engine (`blkW4_rand_birthday_at`)!
        obtain ⟨certM, T0, hchkM, hckM, hcmM, hcβM, hcb1M, hcBM, hcEM, hcPrefM, hcEpsM,
            hT0, hd0Rhs, hT0_le, hcol_le⟩ := hPrefixCert mStar prepTF.hmDet (hmk.trans (hkp.trans hp))
        have hchkK : checkW4PrefixCert { certM with k := k } = true :=
          checkW4PrefixCert_k_le hchkM (hckM.trans hcmM.symm) (hcmM ▸ hmk)
        obtain ⟨runB, goodB, hBdayRC, hProbB, hBdaySpec⟩ :=
          blkW4_rand_birthday_at hs bp bw hkp hp hm1 hmk hwMu50 hmult.2
            coreTF.w3.fullDet hClean { certM with k := k } hchkK rfl hcmM hcβM hcb1M hcBM hcEM hcPrefM hcEpsM
            hT0 hd0Rhs hT0_le hcol_le coreTF prepTF hpcTF
        have hcPre := ((hcEnt.trans hcSl0).trans hcSl).trans hcP
        have hPreRC := randCps_det_pre hcPre hBdayRC
        -- Compose every terminal state of `runB` with deterministic `w4_done_exit_to_success_at`!
        let prog := do
          let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)
          let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries
          pure (tbl, qs)
        have hFinFor : ∀ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
            (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog),
            ∃ (sLast : State) (stO cyO : Nat) (w : Fin k → Int),
              stO ≤ 300010 ∧ cyO ≤ 300010 ∧
              (∀ fuel, stO ≤ fuel →
                Riscv.execute (w4Image w4 esc) fuel res.1 regs4 =
                  { exit := .success, state := sLast, cycles := cyO }) ∧
              (∀ pq ∈ support prog, (runB pq).1 = res.1 → goodB pq →
                HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen sLast)) := by
          intro res hres
          simp only [support_map, Set.mem_image] at hres
          rcases hres with ⟨pq0, hpq0, rfl⟩
          obtain ⟨hpcDone, w0, hOut0, hQual0⟩ := hBdaySpec pq0 hpq0
          obtain ⟨sLast, stO, cyO, hstO, hcyO, hExec, hOutEq⟩ :=
            w4_done_exit_to_success_at hs hmult.2 hk0 hkp hp hinput hpcDone hOut0
          refine ⟨sLast, stO, cyO, w0, hstO, hcyO, hExec, fun pq hpq heq hgpq => ?_⟩
          obtain ⟨_, w1, hOut1, hQual1⟩ := hBdaySpec pq hpq
          -- Both `w0` and `w1` are realized in row 0 of the SAME state `(runB pq0).1 = (runB pq).1`!
          have hwEq : w0 = w1 := by
            obtain ⟨bc0, hr0, hb0⟩ := hOut0.baseView
            obtain ⟨bc1, hr1, hb1⟩ := hOut1.baseView
            dsimp only at heq
            rw [heq] at hr1
            funext c
            have hpl : (CellStaging64.basis 0 c.val).placed := by
              unfold CellStaging64.basis Cell.placed Kind.count; dsimp only; omega
            rw [← hb0 c, ← hb1 c]
            exact (hr0 (CellStaging64.basis 0 c.val) hpl).2.symm.trans (hr1 (CellStaging64.basis 0 c.val) hpl).2
          rw [← hwEq] at hQual1
          rw [hOutEq (hQual1 hgpq)]
          exact hQual1 hgpq
        classical
        let postState : State → State := fun s =>
          if h : ∃ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), res.1 = s
          then (hFinFor h.choose h.choose_spec.1).choose else s
        let postCy : State → Nat := fun s =>
          if h : ∃ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), res.1 = s
          then (hFinFor h.choose h.choose_spec.1).choose_spec.choose_spec.choose else 0
        have hPostSpec : ∀ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
            (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog),
            postCy res.1 ≤ 300010 ∧
            ∀ fuel, 300010 ≤ fuel →
              Riscv.execute (w4Image w4 esc) fuel res.1 regs4 =
                { exit := .success, state := postState res.1, cycles := postCy res.1 } := by
          intro res hres
          have hex : ∃ r ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), r.1 = res.1 := ⟨res, hres, rfl⟩
          dsimp only [postState, postCy]
          rw [dite_eq_left hex, dite_eq_left hex]
          have hsp := (hFinFor hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec.choose_spec
          exact ⟨hsp.2.1, fun fuel hf => by conv_lhs => rw [← hex.choose_spec.2]; exact hsp.2.2.1 fuel (le_trans hsp.1 hf)⟩
        have hbudD : ((stEnt + bsSl0 + stSl + stP) + w4BirthdayCap w4 maxDim) + 300010 ≤ cycleBound ∧
            ((cyEnt + bsSl0 + cySl + cyP) + w4BirthdayCap w4 maxDim) + 300010 ≤ cycleBound :=
          ⟨bud_branchD hstEnt (by omega) hstSl hstP hbudget, bud_branchD hcyEnt (by omega) hcySl hcyP hbudget⟩
        have hWR := RandCps.withinResources_of_finish hPreRC hPostSpec hbudD
        have hPE := RandCps.finish_det_success hPreRC hPostSpec hbudD
        refine ⟨hWR, ?_⟩
        -- Transport event probability via `ProbEq` + `map`!
        have hProbEq : Pr{let r ← Riscv.executeRandomized (w4Image w4 esc) cycleBound sInit regs4}[
            r.exit = .success ∧ HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state)] =
          Pr{let pq ← prog}[
            let sLast := postState (runB pq).1
            HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen sLast)] := by
          have h1 := hPE.2 (fun r : Execution => r.exit = .success ∧
            HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state))
          rw [h1, prEvent_map, prEvent_map]
          simp only [true_and]; rfl
        change REQUIRED_SUCCESS_PROBABILITY ≤
          Pr{let r ← Riscv.executeRandomized (w4Image w4 esc) cycleBound sInit regs4}[
            r.exit = .success ∧ HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state)]
        rw [hProbEq]
        have hMono : Pr{let pq ← prog}[goodB pq] ≤
            Pr{let pq ← prog}[HermiteShortVector gammaNum gammaDen basis
              (riscvDimensionOutput p k gammaNum gammaDen (postState (runB pq).1))] := by
          refine prEvent_mono_of_support prog _ _ fun pq hpq hgpq => ?_
          have hres : ((runB pq).1, (stEnt + bsSl0 + stSl + stP) + (runB pq).2.1,
                (cyEnt + bsSl0 + cySl + cyP) + (runB pq).2.2) ∈
                support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
                  (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog) := by
            simp only [support_map, Set.mem_image]; exact ⟨pq, hpq, rfl⟩
          have hex : ∃ r ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), r.1 = (runB pq).1 := ⟨_, hres, rfl⟩
          dsimp only [postState]; rw [dite_eq_left hex]
          exact (hFinFor hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
            pq hpq hex.choose_spec.2.symm hgpq
        exact le_trans (by unfold REQUIRED_SUCCESS_PROBABILITY; exact hProbB) hMono
    · -- Branch B (`IDX_W4_ESCAPE`): deterministic escape hatch (`blkW4_escape_at`)!
      obtain ⟨sStatePre, hsbPre, hBoundPre, hlllPre, _⟩ := coreEnt.w3.nativeState
      have hindPre : bPre.independent := hsbPre ▸ hBoundPre.independent
      obtain ⟨bFin, sDone, stE, cyE, lF, w3lF, cF, w3cF, wF, w3wF, w4wF,
          hcE, hstE, hcyE, hpcD, coreDone, hQualE⟩ :=
        blkW4_escape_at hs sp certs hkMin hkp hp hinput.1 hinput hindPre hProg hFullEsc
          hdP hdD hExh coreSl hpcEsc hActEsc
      exact w4_det_done_solves hs hmult.2 hk0 hkp hp hinput
        (((hcEnt.trans hcSl0).trans hcSl).trans hcE) hpcD (W4CoreInv.toOutputReady hk0 coreDone) hQualE
        ⟨bud_branchB hstEnt (by omega) hstSl hstE hbudget, bud_branchB hcyEnt (by omega) hcySl hcyE hbudget⟩

theorem w4_prefix_certificate_fast {maxDim cycleBound spaceBound gammaNum gammaDen : Nat}
    {w4 : W4Config} {esc : W4EscParams}
    (hdim : SupportedDimension maxDim)
    (hcyc : 0 < cycleBound ∧ cycleBound ≤ MAX_CYCLES)
    (hmult : 0 < gammaNum ∧ 0 < gammaDen)
    (hs : W4SpaceOk maxDim w4 esc spaceBound gammaNum gammaDen)
    (certs : W4SubSolverCerts w4)
    (sp : W4SlideParams w4 esc gammaNum gammaDen)
    (bp : W4BabaiParams w4 esc)
    (bw : W4BirthdayWitness w4)
    (hwMu50 : 50 ≤ w4.wMuDigits)
    (hb1_eff : w4SlideB1Eff w4.bkzCfg w4.w4SlideBeta = w4.w4SlideB1)
    -- Quality for low dimensions `1 ≤ k < w4.w4MinDim` (directly from Wave-3 preconditioner)
    (hQualLow : ∀ {k : Nat} (hk0 : 1 ≤ k) (hkl : k < w4.w4MinDim) (hkn : k ≤ maxDim) (basis : Basis k),
      basis.det ≠ 0 → ∀ (bOut : Hex.Matrix Int k k),
      ProgGenBkzRunRelW3 hk0 certs.hb1_2 certs.hβ2
        (bkzFromBasis basis) bOut w4.bkzCfg.tours1 (w4.bkzCfg.tours - w4.bkzCfg.tours1) →
      HermiteShortVector gammaNum gammaDen basis (fun i => (bOut.row ⟨0, hk0⟩)[i]))
    -- Short-prefix guards (`m* < esc.mDetMin`)
    (hm1_ok : (2 : ℝ) ^ ((2 : ℝ) / (65536 : ℝ)) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmLeβ_ok : ∀ mStar, 2 ≤ mStar → mStar ≤ w4.w4SlideBeta → mStar < esc.mDetMin →
      Real.exp ((w4BlockRhs mStar : ℝ) / ((mStar : ℝ) * (W4_SCALE : ℝ))) *
        (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hmGtβ_ok : ∀ mStar, w4.w4SlideBeta < mStar → mStar < esc.mDetMin →
      ∃ sc : W4FastShortCert,
        checkW4FastShortCert sc = true ∧ sc.m = mStar ∧ sc.β = w4.w4SlideBeta ∧ sc.b1 = w4.w4SlideB1 ∧
        Real.exp ((sc.u0 : ℝ) / (S_NAT : ℝ)) *
          (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    -- `k`-independent `W4PrefixCert` provider (`cert.k = mStar`) for ALL `mStar ∈ [esc.mDetMin, maxDim]`!
    (hPrefixCert : ∀ mStar, esc.mDetMin ≤ mStar → mStar ≤ maxDim →
      ∃ (cert : W4FastPrefixCert) (T0 : ℝ),
        checkW4FastPrefixCert cert = true ∧
        cert.m = mStar ∧
        cert.β = w4.w4SlideBeta ∧ cert.b1 = w4.w4SlideB1 ∧
        cert.B = w4.bBits ∧ cert.E = w4.eBits ∧
        512 ≤ cert.prefixSlackRhs ∧ 1024 ≤ cert.epsNum ∧
        0 < T0 ∧
        (cert.d0Rhs : ℝ) / (W4_SCALE : ℝ) ≤ 2 * Real.log T0 ∧
        T0 ^ 2 * (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 ∧
        (((cert.dlMaxNum : ℝ) + (cert.dxMaxNum : ℝ) + 1) / (S_NAT : ℝ)) ^ 2 *
          (2 : ℝ) ^ ((2 : ℝ) / (65536 * (mStar : ℝ))) ≤ ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2)
    (hbudget : w4TotalCyclesCap w4 esc maxDim certs.ch0.nodeUB certs.node1Top certs.node1In certs.node2 ≤ cycleBound) :
    RiscvPrefixCertificate maxDim (w4Image w4 esc) cycleBound spaceBound gammaNum gammaDen := by
  refine ⟨hdim, by rw [w4Image_length w4 esc hs.w3_on]; unfold W4_TOTAL_CODE_LEN; decide, hcyc, hmult, ?_⟩
  intro p k hk0 hkp hp
  refine ⟨hs.dimensionLayoutValid hkp hp, ?_⟩
  intro basis hinput
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  let sInit := riscvDimensionInitial p (w4Image w4 esc) basis spaceBound gammaNum gammaDen
  let regs4 := some (w4ExtRegs w4 esc p k spaceBound gammaNum gammaDen)
  -- Phase 1: Startup + Wave-3 preconditioner → `IDX_W4_ENTRY` with `w4Persist[0] = 0#64`!
  obtain ⟨bPre, sEnt, stEnt, cyEnt, lE, w3lE, cE, w3cE, wE, w3wE, hcEnt, hstEnt, hcyEnt, hpcEnt, coreEnt, hProg⟩ :=
    w4_reach_entry_from_init hs certs p basis hk0 hkp hp hinput
  have hDisp := blkW4_entry_dispatch_at hs sp.hmin_lt hk1024 hkp hp coreEnt hpcEnt 0 (Or.inl rfl) rfl
  by_cases hkLow : k < w4.w4MinDim
  · -- Branch A (`k < w4.w4MinDim`): `ENTRY` jumps directly to `IDX_W4_DONE_EXIT`!
    obtain ⟨sDone, bsD, hcD, hbsD, hpcD, hmD, coreDone⟩ := hDisp.2.2.1 rfl hkLow
    have hQual := hQualLow hk0 hkLow (hkp.trans hp) basis hinput.1 bPre hProg
    exact w4_det_done_solves hs hmult.2 hk0 hkp hp hinput (hcEnt.trans hcD) hpcD
      (W4CoreInv.toOutputReady hk0 coreDone) hQual
      ⟨bud_branchA hstEnt (by omega) hbudget, bud_branchA hcyEnt (by omega) hbudget⟩
  · -- `w4.w4MinDim ≤ k`: `ENTRY` sets `w4Persist[0] := 1#64` and enters `IDX_W4_SLIDE_INIT`!
    have hkMin : w4.w4MinDim ≤ k := by omega
    obtain ⟨sSl0, bsSl0, hcSl0, hbsSl0, hpcSl0, coreSl0⟩ := hDisp.2.2.2 rfl hkMin
    -- Phase 2: Wave-4 Slide loop (`IDX_W4_SLIDE_INIT → IDX_W4_PREP ∨ IDX_W4_ESCAPE`)!
    obtain ⟨bSl, sSl1, stSl, cySl, lS, w3lS, w4lS, cS, w3cS, w4cS, wS, w3wS, w4wS,
        hcSl, hstSl, hcySl, coreSl, hSlOut⟩ :=
      w4_slide_loop_at hs sp certs hkMin hkp hp hinput coreSl0 hpcSl0 (by simp)
    rcases hSlOut with ⟨hpcPrep, hCleanRaw⟩ | ⟨hpcEsc, hActEsc, hFullEsc, dP, dD, hdP, hdD, hExh⟩
    · -- Phase 3 (`IDX_W4_PREP`): run `blkW4_prep_at`!
      have hClean : HasW4SlideCleanD bSl w4.w4SlideBeta w4.w4SlideB1 := by rwa [← hb1_eff]
      obtain hPrepOut := blkW4_prep_at hs bp.prep hk0 hkp hp hinput coreSl hpcPrep
      rcases hPrepOut with
        ⟨mStar, hm1, hmk, sDone, stP, cyP, w4WD, hmDetLt, hcP, hstP, hcyP, hpcD, coreDone, hdetM⟩ |
        ⟨mStar, hm1, hmk, sTF, stP, cyP, cP, w4lP, w4cP, w4wP, pAlloc, eAlloc, muInt,
          hcP, hstP, hcyP, hpcTF, coreTF, prepTF⟩
      · -- Branch C (`mStar < esc.mDetMin`): deterministic short-prefix win!
        have hQual := w4_short_prefix_cleanD_hermite_fast hk0 hm1 hmk hmult.2 basis bSl hClean
          coreSl.w3.memLattice coreSl.w3.fullDet hdetM
          (fun _ => hm1_ok) (fun h2 hle => hmLeβ_ok mStar h2 hle hmDetLt)
          (fun hgt => hmGtβ_ok mStar hgt hmDetLt)
        exact w4_det_done_solves hs hmult.2 hk0 hkp hp hinput
          (((hcEnt.trans hcSl0).trans hcSl).trans hcP) hpcD (W4CoreInv.toOutputReady hk0 coreDone) hQual
          ⟨bud_branchC hstEnt (by omega) hstSl hstP hbudget, bud_branchC hcyEnt (by omega) hcySl hcyP hbudget⟩
      · -- Branch D (`esc.mDetMin ≤ mStar`): Randomized Birthday Collision Engine (`blkW4_rand_birthday_at`)!
        obtain ⟨certM, T0, hchkM, hcmM, hcβM, hcb1M, hcBM, hcEM, hcPrefM, hcEpsM,
            hT0, hd0Rhs, hT0_le, hcol_le⟩ := hPrefixCert mStar prepTF.hmDet (hmk.trans (hkp.trans hp))
        obtain ⟨runB, goodB, hBdayRC, hProbB, hBdaySpec⟩ :=
          blkW4_rand_birthday_fast_at hs bp bw hkp hp hm1 hmk hwMu50 hmult.2
            coreTF.w3.fullDet hClean certM hchkM hcmM hcβM hcb1M hcBM hcEM hcPrefM hcEpsM
            hT0 hd0Rhs hT0_le hcol_le coreTF prepTF hpcTF
        have hcPre := ((hcEnt.trans hcSl0).trans hcSl).trans hcP
        have hPreRC := randCps_det_pre hcPre hBdayRC
        -- Compose every terminal state of `runB` with deterministic `w4_done_exit_to_success_at`!
        let prog := do
          let tbl ← (drawSeed6 w4.eBits).replicate (2 ^ w4.mLog2)
          let qs ← (drawSeed6 w4.eBits).replicate w4.tQueries
          pure (tbl, qs)
        have hFinFor : ∀ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
            (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog),
            ∃ (sLast : State) (stO cyO : Nat) (w : Fin k → Int),
              stO ≤ 300010 ∧ cyO ≤ 300010 ∧
              (∀ fuel, stO ≤ fuel →
                Riscv.execute (w4Image w4 esc) fuel res.1 regs4 =
                  { exit := .success, state := sLast, cycles := cyO }) ∧
              (∀ pq ∈ support prog, (runB pq).1 = res.1 → goodB pq →
                HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen sLast)) := by
          intro res hres
          simp only [support_map, Set.mem_image] at hres
          rcases hres with ⟨pq0, hpq0, rfl⟩
          obtain ⟨hpcDone, w0, hOut0, hQual0⟩ := hBdaySpec pq0 hpq0
          obtain ⟨sLast, stO, cyO, hstO, hcyO, hExec, hOutEq⟩ :=
            w4_done_exit_to_success_at hs hmult.2 hk0 hkp hp hinput hpcDone hOut0
          refine ⟨sLast, stO, cyO, w0, hstO, hcyO, hExec, fun pq hpq heq hgpq => ?_⟩
          obtain ⟨_, w1, hOut1, hQual1⟩ := hBdaySpec pq hpq
          -- Both `w0` and `w1` are realized in row 0 of the SAME state `(runB pq0).1 = (runB pq).1`!
          have hwEq : w0 = w1 := by
            obtain ⟨bc0, hr0, hb0⟩ := hOut0.baseView
            obtain ⟨bc1, hr1, hb1⟩ := hOut1.baseView
            dsimp only at heq
            rw [heq] at hr1
            funext c
            have hpl : (CellStaging64.basis 0 c.val).placed := by
              unfold CellStaging64.basis Cell.placed Kind.count; dsimp only; omega
            rw [← hb0 c, ← hb1 c]
            exact (hr0 (CellStaging64.basis 0 c.val) hpl).2.symm.trans (hr1 (CellStaging64.basis 0 c.val) hpl).2
          rw [← hwEq] at hQual1
          rw [hOutEq (hQual1 hgpq)]
          exact hQual1 hgpq
        classical
        let postState : State → State := fun s =>
          if h : ∃ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), res.1 = s
          then (hFinFor h.choose h.choose_spec.1).choose else s
        let postCy : State → Nat := fun s =>
          if h : ∃ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), res.1 = s
          then (hFinFor h.choose h.choose_spec.1).choose_spec.choose_spec.choose else 0
        have hPostSpec : ∀ res ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
            (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog),
            postCy res.1 ≤ 300010 ∧
            ∀ fuel, 300010 ≤ fuel →
              Riscv.execute (w4Image w4 esc) fuel res.1 regs4 =
                { exit := .success, state := postState res.1, cycles := postCy res.1 } := by
          intro res hres
          have hex : ∃ r ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), r.1 = res.1 := ⟨res, hres, rfl⟩
          dsimp only [postState, postCy]
          rw [dite_eq_left hex, dite_eq_left hex]
          have hsp := (hFinFor hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec.choose_spec
          exact ⟨hsp.2.1, fun fuel hf => by conv_lhs => rw [← hex.choose_spec.2]; exact hsp.2.2.1 fuel (le_trans hsp.1 hf)⟩
        have hbudD : ((stEnt + bsSl0 + stSl + stP) + w4BirthdayCap w4 maxDim) + 300010 ≤ cycleBound ∧
            ((cyEnt + bsSl0 + cySl + cyP) + w4BirthdayCap w4 maxDim) + 300010 ≤ cycleBound :=
          ⟨bud_branchD hstEnt (by omega) hstSl hstP hbudget, bud_branchD hcyEnt (by omega) hcySl hcyP hbudget⟩
        have hWR := RandCps.withinResources_of_finish hPreRC hPostSpec hbudD
        have hPE := RandCps.finish_det_success hPreRC hPostSpec hbudD
        refine ⟨hWR, ?_⟩
        -- Transport event probability via `ProbEq` + `map`!
        have hProbEq : Pr{let r ← Riscv.executeRandomized (w4Image w4 esc) cycleBound sInit regs4}[
            r.exit = .success ∧ HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state)] =
          Pr{let pq ← prog}[
            let sLast := postState (runB pq).1
            HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen sLast)] := by
          have h1 := hPE.2 (fun r : Execution => r.exit = .success ∧
            HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state))
          rw [h1, prEvent_map, prEvent_map]
          simp only [true_and]; rfl
        change REQUIRED_SUCCESS_PROBABILITY ≤
          Pr{let r ← Riscv.executeRandomized (w4Image w4 esc) cycleBound sInit regs4}[
            r.exit = .success ∧ HermiteShortVector gammaNum gammaDen basis (riscvDimensionOutput p k gammaNum gammaDen r.state)]
        rw [hProbEq]
        have hMono : Pr{let pq ← prog}[goodB pq] ≤
            Pr{let pq ← prog}[HermiteShortVector gammaNum gammaDen basis
              (riscvDimensionOutput p k gammaNum gammaDen (postState (runB pq).1))] := by
          refine prEvent_mono_of_support prog _ _ fun pq hpq hgpq => ?_
          have hres : ((runB pq).1, (stEnt + bsSl0 + stSl + stP) + (runB pq).2.1,
                (cyEnt + bsSl0 + cySl + cyP) + (runB pq).2.2) ∈
                support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
                  (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog) := by
            simp only [support_map, Set.mem_image]; exact ⟨pq, hpq, rfl⟩
          have hex : ∃ r ∈ support ((fun x => ((runB x).1, (stEnt + bsSl0 + stSl + stP) + (runB x).2.1,
              (cyEnt + bsSl0 + cySl + cyP) + (runB x).2.2)) <$> prog), r.1 = (runB pq).1 := ⟨_, hres, rfl⟩
          dsimp only [postState]; rw [dite_eq_left hex]
          exact (hFinFor hex.choose hex.choose_spec.1).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2
            pq hpq hex.choose_spec.2.symm hgpq
        exact le_trans (by unfold REQUIRED_SUCCESS_PROBABILITY; exact hProbB) hMono
    · -- Branch B (`IDX_W4_ESCAPE`): deterministic escape hatch (`blkW4_escape_at`)!
      obtain ⟨sStatePre, hsbPre, hBoundPre, hlllPre, _⟩ := coreEnt.w3.nativeState
      have hindPre : bPre.independent := hsbPre ▸ hBoundPre.independent
      obtain ⟨bFin, sDone, stE, cyE, lF, w3lF, cF, w3cF, wF, w3wF, w4wF,
          hcE, hstE, hcyE, hpcD, coreDone, hQualE⟩ :=
        blkW4_escape_at hs sp certs hkMin hkp hp hinput.1 hinput hindPre hProg hFullEsc
          hdP hdD hExh coreSl hpcEsc hActEsc
      exact w4_det_done_solves hs hmult.2 hk0 hkp hp hinput
        (((hcEnt.trans hcSl0).trans hcSl).trans hcE) hpcD (W4CoreInv.toOutputReady hk0 coreDone) hQualE
        ⟨bud_branchB hstEnt (by omega) hstSl hstE hbudget, bud_branchB hcyEnt (by omega) hcySl hcyE hbudget⟩


end HermiteSVP.W4.Coroutine

#print axioms HermiteSVP.W4.Coroutine.buildCleanDConstraints_k_eq_m
#print axioms HermiteSVP.W4.Coroutine.checkW4PrefixCert_k_le
#print axioms HermiteSVP.W4.Coroutine.w4_short_prefix_cleanD_hermite
#print axioms HermiteSVP.W4.Coroutine.w4_reach_entry_from_init
#print axioms HermiteSVP.W4.Coroutine.w4_done_exit_to_success_at
#print axioms HermiteSVP.W4.Coroutine.w4_prefix_certificate

#print axioms HermiteSVP.W4.Coroutine.w4_prefix_certificate_fast
