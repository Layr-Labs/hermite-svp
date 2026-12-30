import DeterministicCertificate
import InputLayout
import RiscvArtifact
import Submission.ModDetSmallD

/-!
# `RiscvMain` — Dimension-2 Certified RV64IM Solver (`W = 280`, `S = 7104`)

Implements the `mod |det| → centered-Euclidean HNF → Gauss–Lagrange` algorithm on RV64IM:
- For `|det(B)| ≥ 288`, runs the 2×-unrolled 20-cycle SWAR Gauss–Lagrange loop (`B1 = 280` cycles)
  using the determinant-scaled potential floor `53 · |det| ≤ 2 · potential(u, v)`.
- For `1 ≤ |det(B)| ≤ 287`, reduces the basis entries modulo `D = |det(B)|`, computes the
  Hermite Normal Form via a single shared centered-Euclidean loop (at most 7 steps total,
  bounded by the Pell sequence `Hseq` / `pell`), and finishes in at most 4 Gauss passes
  (`B2 ≤ 280` cycles).
- Certifies the exact Pell-optimal Hermite factor `γ = 151232273264067 / 140737488355328`
  (imported from `hashsmasher420`'s `GammaA`/`GammaB`/`GammaPell`) with zero extra axioms.
-/

namespace HermiteSVP.ModDet2
set_option autoImplicit false
set_option linter.unusedSimpArgs false

open Riscv RiscvCandidate RiscvZkvm.Rv64

private def first (B : Basis 2) : V := (B 0 0, B 1 0)
private def second (B : Basis 2) : V := (B 0 1, B 1 1)
private def ambient (u : V) : Vector 2 := ![u.1, u.2]

private theorem det_basis (B : Basis 2) : det (first B) (second B) = B.det := by
  rw [Matrix.det_fin_two]; unfold det first second; dsimp; ring

private theorem abs_entry {x : Int} (h : x.natAbs < 131072) : |x| < 131072 := by
  rw [← Int.natCast_natAbs]; exact_mod_cast h

private theorem entry_square {x : Int} (h : x.natAbs < 131072) : x ^ 2 ≤ 17179607041 := by
  have hh := abs_entry h
  have h1 : |x| ≤ 131071 := by omega
  have hpos := mul_nonneg (show 0 ≤ 131071 - |x| by omega) (show 0 ≤ 131071 + |x| by positivity)
  nlinarith only [hpos, sq_abs x]

private theorem input_bounds (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    (first B).1 ^ 2 ≤ 17179607041 ∧ (first B).2 ^ 2 ≤ 17179607041 ∧
    (second B).1 ^ 2 ≤ 17179607041 ∧ (second B).2 ^ 2 ≤ 17179607041 ∧
    norm (first B) < cap ∧ norm (second B) < cap ∧
    -(2 ^ 40 : Int) ≤ det (first B) (second B) ∧ det (first B) (second B) < 2 ^ 40 := by
  have hin := input.2
  have h00 := entry_square (hin 0 0)
  have h10 := entry_square (hin 1 0)
  have h01 := entry_square (hin 0 1)
  have h11 := entry_square (hin 1 1)
  have ha00 := abs_entry (hin 0 0)
  have ha10 := abs_entry (hin 1 0)
  have ha01 := abs_entry (hin 0 1)
  have ha11 := abs_entry (hin 1 1)
  refine ⟨h00, h10, h01, h11, ?_, ?_, ?_, ?_⟩
  · unfold norm first cap; dsimp; omega
  · unfold norm second cap; dsimp; omega
  · unfold det first second; dsimp
    have h1 := abs_le.mp ha00.le; have h2 := abs_le.mp ha11.le
    have h3 := abs_le.mp ha10.le; have h4 := abs_le.mp ha01.le
    nlinarith only [h1, h2, h3, h4]
  · unfold det first second; dsimp
    have h1 := abs_le.mp ha00.le; have h2 := abs_le.mp ha11.le
    have h3 := abs_le.mp ha10.le; have h4 := abs_le.mp ha01.le
    nlinarith only [h1, h2, h3, h4]

private theorem fit_of_square {x : Int} (h : x ^ 2 ≤ 10 ^ 18) : Fit x := by
  unfold Fit
  constructor
  · by_contra hn
    have hh := mul_pos (show 0 < -x - 10 ^ 9 by omega) (show 0 < -x + 10 ^ 9 by omega)
    nlinarith only [h, hh]
  · by_contra hn
    have hh := mul_pos (show 0 < x - 10 ^ 9 by omega) (show 0 < x + 10 ^ 9 by omega)
    nlinarith only [h, hh]

private theorem solved_coord_fit {a b u : V}
    (hdet_bnd : -(2 ^ 40 : Int) ≤ det a b ∧ det a b < 2 ^ 40)
    (hsol : Solved2 a b u) : Fit u.1 ∧ Fit u.2 := by
  have hd : |det a b| ≤ 2 ^ 40 := by
    rcases le_or_gt 0 (det a b) with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega
  have hnorm : norm u ≤ 10 ^ 18 := by
    have hp := hsol.pell
    nlinarith only [hp, hd]
  unfold norm at hnorm
  exact ⟨fit_of_square (by nlinarith [sq_nonneg u.2]), fit_of_square (by nlinarith [sq_nonneg u.1])⟩

private theorem short2 {B : Basis 2} {u : V} (hdet : B.det ≠ 0)
    (hsol : Solved2 (first B) (second B) u) :
    HermiteShortVector 151232273264067 140737488355328 B (ambient u) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hz
    have hx : u.1 = 0 := congrFun hz 0
    have hy : u.2 = 0 := congrFun hz 1
    rcases hsol.nz with h | h
    · exact h hx
    · exact h hy
  · obtain ⟨m, n, hx, hy⟩ := hsol.mem
    refine ⟨![m, n], ?_⟩
    intro i
    fin_cases i <;> simp [ambient, Fin.sum_univ_two, first, second] at hx hy ⊢
    · linarith [hx]
    · linarith [hy]
  · have hp := hsol.pell
    rw [det_basis] at hp
    have hpr : ((140737488355328 : ℝ) ^ 2) * (norm u : ℝ) ≤
        ((151232273264067 : ℝ) ^ 2) * |(B.det : ℝ)| := by
      exact_mod_cast hp
    have hbound : (norm u : ℝ) ≤
        ((151232273264067 : ℝ) / (140737488355328 : ℝ)) ^ 2 * |(B.det : ℝ)| := by
      rw [div_pow, div_mul_eq_mul_div]
      have hden : (0 : ℝ) < (140737488355328 : ℝ) ^ 2 := by positivity
      exact (le_div_iff₀ hden).mpr (by linarith [hpr])
    have hn : squaredNorm (ambient u) = norm u := by
      simp [squaredNorm, ambient, Fin.sum_univ_two, norm]
    unfold HermiteLengthBound
    rw [hn]
    norm_num only [Nat.cast_ofNat]
    rw [← Real.sqrt_eq_rpow]
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      exact hbound

private theorem short1 {B : Basis 1} (hdet : B.det ≠ 0) :
    HermiteShortVector 151232273264067 140737488355328 B (fun _ => B 0 0) := by
  rw [Matrix.det_fin_one] at hdet
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact hdet (congrFun h 0)
  · refine ⟨fun _ => 1, ?_⟩
    intro i
    fin_cases i
    simp [Fin.sum_univ_one]
  · unfold HermiteLengthBound squaredNorm
    rw [Matrix.det_fin_one]
    simp only [Fin.sum_univ_one, Nat.cast_ofNat, Nat.cast_one, inv_one, Real.rpow_one, Int.cast_pow]
    rw [Real.sqrt_sq_eq_abs]
    have hge : (1 : ℝ) ≤ (151232273264067 : ℝ) / (140737488355328 : ℝ) := by norm_num
    nlinarith [abs_nonneg (B 0 0 : ℝ), hge]

theorem run2 (B : Basis 2) (input : RiscvDimensionInput 2 B) :
    let result := execute image 280
      (riscvDimensionInitial 2 image B 7104 151232273264067 140737488355328) (some regions2)
    result.exit = .success ∧
      HermiteShortVector 151232273264067 140737488355328 B
        (riscvDimensionOutput 2 2 151232273264067 140737488355328 result.state) ∧
      result.cycles ≤ 280 := by
  let s := riscvDimensionInitial 2 image B 7104 151232273264067 140737488355328
  have m1 : s.getMem 0x200008 = word (first B).1 :=
    dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image B 7104 151232273264067 140737488355328 0 0 0 (by decide)
  have m2 : s.getMem 0x200010 = word (second B).1 :=
    dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image B 7104 151232273264067 140737488355328 0 1 0 (by decide)
  have m3 : s.getMem 0x200018 = word (first B).2 :=
    dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image B 7104 151232273264067 140737488355328 1 0 0 (by decide)
  have m4 : s.getMem 0x200020 = word (second B).2 :=
    dimensionInitial_limb (p := 2) (k := 2) (by decide) (by decide)
      image B 7104 151232273264067 140737488355328 1 1 0 (by decide)
  obtain ⟨ha1, ha2, hb1, hb2, hna, hnb, hdet_lo, hdet_hi⟩ := input_bounds B input
  have hdet : det (first B) (second B) ≠ 0 := by rw [det_basis]; exact input.1
  obtain ⟨t0, rentry, h0⟩ := entry_common (s := s) rfl rfl rfl rfl m1 m2 m3 m4 ⟨hdet_lo, hdet_hi⟩
  have hboth : ∃ (tout : State) (out : V),
      BRun regions2 image s tout 279 ∧
      (tout.pc = pcWord 59 ∨ tout.pc = pcWord 141) ∧ tout.getReg .x5 = 1 ∧
      tout.getReg .x10 = 0 ∧ tout.getMem 0x200028 = word out.1 ∧
      tout.getMem 0x200030 = word out.2 ∧ Solved2 (first B) (second B) out := by
    by_cases hsmall : |det (first B) (second B)| ≤ 287
    · rw [if_pos hsmall] at h0
      obtain ⟨tout, out, rB2, hpc, hflg, hst, mx, my, hsol⟩ :=
        run_B2 h0 hdet hsmall ha1 ha2 hb1 hb2
      exact ⟨tout, out, (rentry.thenDo rB2).mono (by decide), hpc, hflg, hst, mx, my, hsol⟩
    · rw [if_neg hsmall] at h0
      have hD : 288 ≤ |det (first B) (second B)| := by omega
      obtain ⟨t1, rsetup, hpair⟩ := entry_B1_setup h0
      obtain ⟨tf, x, y, rloop, hout, hfin⟩ := firstLoop_B1 hdet hD (Or.inl hpair) hna hnb
      obtain ⟨tout, rout, hpc, hflg, hst, mx, my⟩ := output2 hout hfin.normBound
      exact ⟨tout, x, (rentry |>.thenDo rsetup |>.thenDo rloop |>.thenDo rout).mono (by decide),
        hpc, hflg, hst, mx, my, solved2_of_finished hdet ha1 ha2 hb1 hb2 hfin⟩
  obtain ⟨tout, out, rAll, hpc, hflg, hst, mx, my, hsol⟩ := hboth
  obtain ⟨c, hc, he⟩ := finishRun rAll (W := 280) (by decide) hpc hflg hst
  change (execute image 280 s (some regions2)).exit = .success ∧ _ ∧ _
  rw [he]
  have coords : riscvDimensionOutput 2 2 151232273264067 140737488355328 tout = ambient out := by
    have fit := solved_coord_fit ⟨hdet_lo, hdet_hi⟩ hsol
    funext j
    fin_cases j
    · change (tout.getMem 0x200028).toInt = out.1
      rw [mx, wfit fit.1]
    · change (tout.getMem 0x200030).toInt = out.2
      rw [my, wfit fit.2]
  exact ⟨rfl, by rw [coords]; exact short2 input.1 hsol, hc⟩

theorem run1 (p : Nat) (hp : p = 1 ∨ p = 2) (B : Basis 1) (input : RiscvDimensionInput p B) :
    let result := execute image 280
      (riscvDimensionInitial p image B 7104 151232273264067 140737488355328) (some (regions1 p))
    result.exit = .success ∧
      HermiteShortVector 151232273264067 140737488355328 B
        (riscvDimensionOutput p 1 151232273264067 140737488355328 result.state) ∧
      result.cycles ≤ 280 := by
  let s := riscvDimensionInitial p image B 7104 151232273264067 140737488355328
  have hwidth : inputLimbs p = 1 := by rcases hp with rfl | rfl <;> decide
  have hp2 : p ≤ 1024 := by omega
  have hk : 1 ≤ p := by omega
  have m1 : s.getMem 0x200008 = word (B 0 0) := by
    have hh := dimensionInitial_limb hp2 hk image B 7104 151232273264067 140737488355328
      0 0 0 (by omega : 0 < inputLimbs p)
    simp only [hwidth, Nat.mul_one, Nat.zero_mul, Nat.zero_add, signedLimb] at hh
    exact hh
  have dst : s.getReg .x11 = 0x200010 := by rcases hp with rfl | rfl <;> rfl
  obtain ⟨tout, run, hpc, hflag, hstatus, mem⟩ := entry1 (s := s) p hp (B 0 0) rfl rfl dst rfl m1
  obtain ⟨c, hc, he⟩ := finishRun run (W := 280) (by decide) (Or.inl hpc) hflag hstatus
  change (execute image 280 s (some (regions1 p))).exit = .success ∧ _ ∧ _
  rw [he]
  refine ⟨rfl, ?_, hc⟩
  have hentry : (B 0 0).natAbs < 131072 := by rcases hp with rfl | rfl <;> exact input.2 0 0
  have hf : Fit (B 0 0) := fit_of_square (by have := entry_square hentry; omega)
  have coords : riscvDimensionOutput p 1 151232273264067 140737488355328 tout = (fun _ => B 0 0) := by
    funext i
    fin_cases i
    rcases hp with rfl | rfl <;>
      (change (tout.getMem 0x200010).toInt = B 0 0; rw [mem, wfit hf])
  rw [coords]
  exact short1 input.1

end HermiteSVP.ModDet2

namespace HermiteSVP.RiscvChallenge

def image : Riscv.Image := RiscvArtifact.image

def n : Nat := 2

def cycleBound : Nat := 280

def spaceBound : Nat := 7104

def gammaNumerator : Nat := 151232273264067

def gammaDenominator : Nat := 140737488355328

set_option maxRecDepth 4096 in
private theorem moddet_image_eq : ModDet2.image = RiscvArtifact.image := by
  rfl

set_option maxRecDepth 4096 in
theorem certificate : RiscvPrefixCertificate n image cycleBound spaceBound
    gammaNumerator gammaDenominator := by
  refine ⟨by unfold SupportedDimension; decide, by decide, by decide, by decide, ?_⟩
  intro p k hk hkp hpn
  unfold n at hpn
  have hk2 : k ≤ 2 := by omega
  constructor
  · unfold DimensionLayoutValid
    interval_cases p <;> interval_cases k <;> decide
  · apply riscvDimensionSolvesWithin_of_deterministic
    intro B input
    rw [show image = ModDet2.image from moddet_image_eq.symm]
    unfold cycleBound spaceBound gammaNumerator gammaDenominator
    interval_cases k
    · exact ModDet2.run1 p (by omega) B input
    · have hp : p = 2 := by omega
      subst p
      exact ModDet2.run2 B input

theorem image_matches_artifact : image = RiscvArtifact.image := by
  rfl

end HermiteSVP.RiscvChallenge
