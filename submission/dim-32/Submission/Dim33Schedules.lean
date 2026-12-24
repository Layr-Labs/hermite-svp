import Submission.ScheduleSoundness
import Submission.HermiteWindowCE16

/-!
# Concrete `dim-32` DP-Tree Schedules (`k = 2..32`, `γ = 334/100`) and Soundness Bridges

Upgrades the `d = 1..16` Hermite oracle to verified ExactHermite (`d = 2..4`),
Zubrilina `arXiv:2610.35830` (`d = 5..7, 9..16`), and Laguerre×Gaussian Cohn–Elkies
`k = 25` (`d = 8`) via `Submission.HermiteWindowCE16`, and transcribes the re-optimized
`dim-32` primal-only AEPS25 DP-tree schedules (`treeSmall` for `k ≤ 24`, `tree25..tree32`).
-/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace HermiteSVP.Dim33Schedules

open HermiteSVP.Compose HermiteSVP.ScheduleSoundness
open HermiteSVP.DualBlockNorm HermiteSVP.HermiteWindowCE16

/-! ## 1. Rational Hermite Constant Bounds for `1 ≤ d ≤ 16` -/

/-- Strict rational upper bound on `√γ_d` for `1 ≤ d ≤ 16` (ExactHermite + Zubrilina + CE8). -/
def hermiteBound16 : ℕ → ℚ := hermiteBoundCE16

theorem hermiteBound16_pos (d : ℕ) : 0 < (hermiteBound16 d : ℝ) := hermiteBoundCE16_pos d

/-- Real-valued Hermite bound function `R(d) = (hermiteBound16 d : ℝ)`. -/
def hermiteR (d : ℕ) : ℝ := (hermiteBound16 d : ℝ)

theorem hermiteR_pos (d : ℕ) : 0 < hermiteR d := hermiteBound16_pos d

/-- Unified `HermiteWindow` discharge for EVERY `1 ≤ d ≤ 16` via `HermiteWindowCE16`. -/
theorem hermiteWindow_of_dim {a d : ℕ} (hd1 : 1 ≤ d) (hd16 : d ≤ 16) :
    HermiteWindow a (a + d) (hermiteR d) :=
  hermiteWindow_dim_le_16 hd1 hd16

/-- Numerator (over `10000`) of `hermiteBound16 d` for fast pure-`Nat` certificate checking. -/
def hermiteNum : ℕ → ℕ := hermiteNumCE16

theorem hermiteR_le_hermiteNum_div (d : ℕ) : hermiteR d ≤ (hermiteNum d : ℝ) / 10000 := by
  simp [hermiteR, hermiteBound16, hermiteBoundCE16, hermiteNum]

/-! ## 2. Concrete `AepsTree` Definitions (`k = 2..32`) -/

/-- Small-dimension schedule (`2 ≤ k ≤ 24`): LLL on `[0, k)` followed by SVP on `[0, min k 16)`. -/
def treeSmall (k : ℕ) : AepsTree :=
  if k ≤ 16 then
    .svp k
  else
    .left k 16 1 (.lll k 16) (.svp 16)

/-- Exact DP-tree for `k = 25` (`γ ≤ 83307/25000 ≈ 3.33214`, `4` ops). -/
def tree25 : AepsTree := (.left 25 18 1 (.right 25 17 18 (.left 25 23 17 (.lll 25 23) (.left 23 21 17 (.lll 23 21) (.left 21 18 17 (.lll 21 18) (.lll 18 17)))) (.svp 8)) (.left 18 16 1 (.lll 18 16) (.svp 16)))

/-- Exact DP-tree for `k = 26` (`γ ≤ 314193/100000 ≈ 3.14186`, `17` ops). -/
def tree26 : AepsTree := (.left 26 16 1 (.right 26 13 16 (.right 26 10 13 (.left 26 24 10 (.lll 26 24) (.left 24 22 10 (.lll 24 22) (.left 22 20 10 (.lll 22 20) (.left 20 18 10 (.lll 20 18) (.left 18 17 10 (.lll 18 17) (.right 17 9 10 (.left 17 12 9 (.lll 17 12) (.lll 12 9)) (.svp 8))))))) (.right 16 1 3 (.svp 16) (.right 15 1 2 (.svp 15) (.svp 14)))) (.right 13 1 3 (.svp 13) (.right 12 1 2 (.svp 12) (.svp 11)))) (.svp 16))

/-- Exact DP-tree for `k = 27` (`γ ≤ 166117/50000 ≈ 3.32224`, `20` ops). -/
def tree27 : AepsTree := (.left 27 26 1 (.lll 27 26) (.left 26 16 1 (.right 26 12 16 (.left 26 25 12 (.lll 26 25) (.right 25 9 12 (.left 25 23 9 (.lll 25 23) (.left 23 20 9 (.lll 23 20) (.left 20 17 9 (.lll 20 17) (.right 17 8 9 (.lll 17 8) (.svp 9))))) (.right 16 1 3 (.svp 16) (.right 15 1 2 (.svp 15) (.svp 14))))) (.right 14 1 4 (.svp 14) (.right 13 1 3 (.svp 13) (.right 12 1 2 (.svp 12) (.svp 11))))) (.svp 16)))

/-- Exact DP-tree for `k = 28` (`γ ≤ 331773/100000 ≈ 3.31766`, `26` ops). -/
def tree28 : AepsTree := (.left 28 16 1 (.right 28 12 16 (.left 28 26 12 (.lll 28 26) (.right 26 10 12 (.left 26 24 10 (.lll 26 24) (.right 24 8 10 (.left 24 22 8 (.lll 24 22) (.right 22 7 8 (.left 22 19 7 (.lll 22 19) (.left 19 17 7 (.lll 19 17) (.right 17 6 7 (.left 17 8 6 (.lll 17 8) (.lll 8 6)) (.svp 11)))) (.svp 15))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.right 16 1 4 (.svp 16) (.right 15 1 3 (.svp 15) (.right 14 1 2 (.svp 14) (.svp 13))))) (.svp 16))

/-- Exact DP-tree for `k = 29` (`γ ≤ 162851/50000 ≈ 3.25682`, `44` ops). -/
def tree29 : AepsTree := (.left 29 28 1 (.lll 29 28) (.left 28 27 1 (.lll 28 27) (.left 27 16 1 (.right 27 11 16 (.left 27 26 11 (.lll 27 26) (.right 26 10 11 (.left 26 25 10 (.lll 26 25) (.right 25 9 10 (.left 25 24 9 (.lll 25 24) (.right 24 8 9 (.left 24 23 8 (.lll 24 23) (.right 23 7 8 (.left 23 22 7 (.lll 23 22) (.right 22 6 7 (.left 22 21 6 (.lll 22 21) (.right 21 5 6 (.left 21 20 5 (.lll 21 20) (.right 20 4 5 (.left 20 19 4 (.lll 20 19) (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 16 2 (.lll 18 16) (.right 16 1 2 (.svp 16) (.svp 15))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.right 16 1 5 (.svp 16) (.right 15 1 4 (.svp 15) (.right 14 1 3 (.svp 14) (.right 13 1 2 (.svp 13) (.svp 12)))))) (.svp 16))))

/-- Exact DP-tree for `k = 30` (`γ ≤ 161601/50000 ≈ 3.23188`, `91` ops). -/
def tree30 : AepsTree := (.left 30 16 1 (.right 30 15 16 (.left 30 25 15 (.right 30 16 25 (.left 30 29 16 (.lll 30 29) (.right 29 14 16 (.right 29 13 14 (.left 29 27 13 (.lll 29 27) (.right 27 11 13 (.left 27 25 11 (.lll 27 25) (.right 25 9 11 (.left 25 20 9 (.lll 25 20) (.right 20 6 9 (.right 20 4 6 (.left 20 17 4 (.lll 20 17) (.left 17 7 4 (.lll 17 7) (.lll 7 4))) (.right 16 1 2 (.svp 16) (.svp 15))) (.right 14 1 3 (.svp 14) (.right 13 1 2 (.svp 13) (.svp 12))))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.svp 16)) (.right 15 1 2 (.svp 15) (.svp 14)))) (.right 14 1 9 (.svp 14) (.right 13 1 8 (.svp 13) (.right 12 1 7 (.svp 12) (.right 11 1 6 (.svp 11) (.right 10 1 5 (.svp 10) (.right 9 1 4 (.svp 9) (.right 8 1 3 (.svp 8) (.right 7 1 2 (.svp 7) (.svp 6)))))))))) (.right 25 14 15 (.right 25 13 14 (.right 25 12 13 (.right 25 9 12 (.left 25 24 9 (.lll 25 24) (.right 24 8 9 (.left 24 23 8 (.lll 24 23) (.right 23 7 8 (.left 23 22 7 (.lll 23 22) (.right 22 6 7 (.left 22 21 6 (.lll 22 21) (.right 21 5 6 (.left 21 20 5 (.lll 21 20) (.right 20 4 5 (.left 20 19 4 (.lll 20 19) (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 17 2 (.lll 18 17) (.right 17 1 2 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.right 16 1 3 (.svp 16) (.right 15 1 2 (.svp 15) (.svp 14)))) (.svp 13)) (.svp 12)) (.svp 11))) (.svp 15)) (.svp 16))

/-- Exact DP-tree for `k = 31` (`γ ≤ 330169/100000 ≈ 3.30154`, `140` ops). -/
def tree31 : AepsTree := (.left 31 26 1 (.right 31 15 26 (.left 31 29 15 (.lll 31 29) (.right 29 13 15 (.left 29 28 13 (.lll 29 28) (.right 28 12 13 (.left 28 27 12 (.lll 28 27) (.right 27 11 12 (.left 27 26 11 (.lll 27 26) (.right 26 10 11 (.left 26 25 10 (.lll 26 25) (.right 25 9 10 (.left 25 24 9 (.lll 25 24) (.right 24 8 9 (.left 24 23 8 (.lll 24 23) (.right 23 7 8 (.left 23 22 7 (.lll 23 22) (.right 22 6 7 (.left 22 21 6 (.lll 22 21) (.right 21 5 6 (.left 21 20 5 (.lll 21 20) (.right 20 4 5 (.left 20 19 4 (.lll 20 19) (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 17 2 (.lll 18 17) (.right 17 1 2 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.right 16 1 11 (.svp 16) (.right 15 1 10 (.svp 15) (.right 14 1 9 (.svp 14) (.right 13 1 8 (.svp 13) (.right 12 1 7 (.svp 12) (.right 11 1 6 (.svp 11) (.right 10 1 5 (.svp 10) (.right 9 1 4 (.svp 9) (.right 8 1 3 (.svp 8) (.right 7 1 2 (.svp 7) (.svp 6)))))))))))) (.left 26 16 1 (.right 26 14 16 (.right 26 13 14 (.right 26 10 13 (.left 26 19 10 (.right 26 10 19 (.left 26 23 10 (.lll 26 23) (.right 23 7 10 (.left 23 21 7 (.lll 23 21) (.right 21 5 7 (.left 21 19 5 (.lll 21 19) (.right 19 4 5 (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.left 18 4 3 (.lll 18 4) (.lll 4 3))) (.svp 16)) (.svp 15))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.right 16 1 3 (.svp 16) (.right 15 1 2 (.svp 15) (.svp 14))))) (.right 16 1 9 (.svp 16) (.right 15 1 8 (.svp 15) (.right 14 1 7 (.svp 14) (.right 13 1 6 (.svp 13) (.right 12 1 5 (.svp 12) (.right 11 1 4 (.svp 11) (.right 10 1 3 (.svp 10) (.right 9 1 2 (.svp 9) (.svp 8)))))))))) (.right 19 8 10 (.right 19 3 8 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 17 2 (.lll 18 17) (.right 17 1 2 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.svp 16))) (.svp 16))) (.right 16 1 5 (.svp 16) (.right 15 1 4 (.svp 15) (.right 14 1 3 (.svp 14) (.right 13 1 2 (.svp 13) (.svp 12)))))) (.right 11 1 2 (.svp 11) (.svp 10)))) (.right 16 1 3 (.svp 16) (.right 15 1 2 (.svp 15) (.svp 14)))) (.svp 13)) (.right 12 1 2 (.svp 12) (.svp 11))) (.svp 16)))

/-- Exact DP-tree for `k = 32` (`γ ≤ 83483/25000 ≈ 3.33915`, `244` ops). -/
def tree32 : AepsTree := (.left 32 25 1 (.right 32 23 25 (.right 32 22 23 (.right 32 21 22 (.right 32 16 21 (.left 32 23 16 (.right 32 16 23 (.left 32 31 16 (.lll 32 31) (.right 31 15 16 (.left 31 30 15 (.lll 31 30) (.right 30 14 15 (.left 30 29 14 (.lll 30 29) (.right 29 13 14 (.left 29 28 13 (.lll 29 28) (.right 28 12 13 (.left 28 27 12 (.lll 28 27) (.right 27 11 12 (.left 27 26 11 (.lll 27 26) (.right 26 10 11 (.left 26 25 10 (.lll 26 25) (.right 25 9 10 (.left 25 24 9 (.lll 25 24) (.right 24 8 9 (.left 24 23 8 (.lll 24 23) (.right 23 7 8 (.left 23 22 7 (.lll 23 22) (.right 22 6 7 (.left 22 21 6 (.lll 22 21) (.right 21 5 6 (.left 21 20 5 (.lll 21 20) (.right 20 4 5 (.left 20 19 4 (.lll 20 19) (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 17 2 (.lll 18 17) (.right 17 1 2 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.right 16 1 7 (.svp 16) (.right 15 1 6 (.svp 15) (.right 14 1 5 (.svp 14) (.right 13 1 4 (.svp 13) (.right 12 1 3 (.svp 12) (.right 11 1 2 (.svp 11) (.svp 10)))))))) (.right 23 7 16 (.left 23 22 7 (.lll 23 22) (.right 22 6 7 (.left 22 21 6 (.lll 22 21) (.right 21 5 6 (.left 21 20 5 (.lll 21 20) (.right 20 4 5 (.left 20 19 4 (.lll 20 19) (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 17 2 (.lll 18 17) (.right 17 1 2 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.right 16 1 9 (.svp 16) (.right 15 1 8 (.svp 15) (.right 14 1 7 (.svp 14) (.right 13 1 6 (.svp 13) (.right 12 1 5 (.svp 12) (.right 11 1 4 (.svp 11) (.right 10 1 3 (.svp 10) (.right 9 1 2 (.svp 9) (.svp 8))))))))))) (.right 16 1 5 (.svp 16) (.right 15 1 4 (.svp 15) (.right 14 1 3 (.svp 14) (.right 13 1 2 (.svp 13) (.svp 12)))))) (.svp 11)) (.svp 10)) (.right 9 1 2 (.svp 9) (.svp 8))) (.left 25 16 1 (.right 25 12 16 (.right 25 9 12 (.left 25 21 9 (.right 25 9 21 (.left 25 23 9 (.lll 25 23) (.right 23 8 9 (.right 23 7 8 (.left 23 21 7 (.lll 23 21) (.right 21 5 7 (.left 21 16 5 (.lll 21 16) (.right 16 1 5 (.svp 16) (.right 15 1 4 (.svp 15) (.right 14 1 3 (.svp 14) (.right 13 1 2 (.svp 13) (.svp 12)))))) (.right 16 1 2 (.svp 16) (.svp 15)))) (.svp 16)) (.svp 15))) (.right 16 1 12 (.svp 16) (.right 15 1 11 (.svp 15) (.right 14 1 10 (.svp 14) (.right 13 1 9 (.svp 13) (.right 12 1 8 (.svp 12) (.right 11 1 7 (.svp 11) (.right 10 1 6 (.svp 10) (.right 9 1 5 (.svp 9) (.right 8 1 4 (.svp 8) (.right 7 1 3 (.svp 7) (.right 6 1 2 (.svp 6) (.svp 5))))))))))))) (.right 21 5 9 (.left 21 17 5 (.right 21 5 17 (.left 21 20 5 (.lll 21 20) (.right 20 4 5 (.left 20 19 4 (.lll 20 19) (.right 19 3 4 (.left 19 18 3 (.lll 19 18) (.right 18 2 3 (.left 18 17 2 (.lll 18 17) (.right 17 1 2 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.svp 16))) (.svp 16))) (.svp 16))) (.svp 16))) (.right 16 1 12 (.svp 16) (.right 15 1 11 (.svp 15) (.right 14 1 10 (.svp 14) (.right 13 1 9 (.svp 13) (.right 12 1 8 (.svp 12) (.right 11 1 7 (.svp 11) (.right 10 1 6 (.svp 10) (.right 9 1 5 (.svp 9) (.right 8 1 4 (.svp 8) (.right 7 1 3 (.svp 7) (.right 6 1 2 (.svp 6) (.svp 5))))))))))))) (.right 17 1 5 (.left 17 16 1 (.lll 17 16) (.svp 16)) (.right 16 1 4 (.svp 16) (.right 15 1 3 (.svp 15) (.right 14 1 2 (.svp 14) (.svp 13)))))) (.right 16 1 4 (.svp 16) (.right 15 1 3 (.svp 15) (.right 14 1 2 (.svp 14) (.svp 13)))))) (.right 16 1 3 (.svp 16) (.right 15 1 2 (.svp 15) (.svp 14)))) (.right 13 1 4 (.svp 13) (.right 12 1 3 (.svp 12) (.right 11 1 2 (.svp 11) (.svp 10))))) (.svp 16)))

/-- Unified schedule selector for `2 ≤ k ≤ 32`. -/
def dim33Tree (k : ℕ) : AepsTree :=
  match k with
  | 25 => tree25
  | 26 => tree26
  | 27 => tree27
  | 28 => tree28
  | 29 => tree29
  | 30 => tree30
  | 31 => tree31
  | 32 => tree32
  | _ => treeSmall k

theorem tree25_meta : tree25.dim = 25 ∧ tree25.rank = 1 ∧ tree25.WF := by
  simp [tree25, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree26_meta : tree26.dim = 26 ∧ tree26.rank = 1 ∧ tree26.WF := by
  simp [tree26, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree27_meta : tree27.dim = 27 ∧ tree27.rank = 1 ∧ tree27.WF := by
  simp [tree27, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree28_meta : tree28.dim = 28 ∧ tree28.rank = 1 ∧ tree28.WF := by
  simp [tree28, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree29_meta : tree29.dim = 29 ∧ tree29.rank = 1 ∧ tree29.WF := by
  simp [tree29, AepsTree.dim, AepsTree.rank, AepsTree.WF]

theorem tree30_meta : tree30.dim = 30 ∧ tree30.rank = 1 ∧ tree30.WF := by
  simp [tree30, AepsTree.dim, AepsTree.rank, AepsTree.WF]

private def wfBool : AepsTree → Bool
  | .id n => decide (1 ≤ n)
  | .lll n r => decide (1 ≤ r ∧ r ≤ n)
  | .svp n => decide (1 ≤ n)
  | .dual n r t => decide (1 ≤ r ∧ r < n ∧ t.dim = n ∧ t.rank = n - r) && wfBool t
  | .left n p r t1 t2 =>
      decide (1 ≤ r ∧ r < p ∧ p < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = p ∧ t2.rank = r) &&
      wfBool t1 && wfBool t2
  | .right n p r t1 t2 =>
      decide (1 ≤ p ∧ p < r ∧ r < n ∧ t1.dim = n ∧ t1.rank = p ∧ t2.dim = n - p ∧ t2.rank = r - p) &&
      wfBool t1 && wfBool t2

private theorem wf_of_wfBool : ∀ {t : AepsTree}, wfBool t = true → t.WF
  | .id _, h => by simpa [wfBool, AepsTree.WF] using h
  | .lll _ _, h => by simpa [wfBool, AepsTree.WF] using h
  | .svp _, h => by simpa [wfBool, AepsTree.WF] using h
  | .dual _ _ t, h => by
      simp only [wfBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, wf_of_wfBool h.2⟩
  | .left _ _ _ t1 t2, h => by
      simp only [wfBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.1,
        h.1.1.2.2.2.2.2.1, h.1.1.2.2.2.2.2.2, wf_of_wfBool h.1.2, wf_of_wfBool h.2⟩
  | .right _ _ _ t1 t2, h => by
      simp only [wfBool, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨h.1.1.1, h.1.1.2.1, h.1.1.2.2.1, h.1.1.2.2.2.1, h.1.1.2.2.2.2.1,
        h.1.1.2.2.2.2.2.1, h.1.1.2.2.2.2.2.2, wf_of_wfBool h.1.2, wf_of_wfBool h.2⟩

theorem tree31_meta : tree31.dim = 31 ∧ tree31.rank = 1 ∧ tree31.WF :=
  ⟨rfl, rfl, wf_of_wfBool (by decide)⟩

theorem tree32_meta : tree32.dim = 32 ∧ tree32.rank = 1 ∧ tree32.WF :=
  ⟨rfl, rfl, wf_of_wfBool (by decide)⟩

theorem treeSmall_meta {k : ℕ} (hk : 1 ≤ k) :
    (treeSmall k).dim = k ∧ (treeSmall k).rank = 1 ∧ (treeSmall k).WF := by
  unfold treeSmall
  split_ifs with h
  · exact ⟨rfl, rfl, hk⟩
  · simp [AepsTree.dim, AepsTree.rank, AepsTree.WF]; omega

theorem dim33Tree_meta {k : ℕ} (hk : 1 ≤ k) :
    (dim33Tree k).dim = k ∧ (dim33Tree k).rank = 1 ∧ (dim33Tree k).WF := by
  unfold dim33Tree
  split
  · exact tree25_meta
  · exact tree26_meta
  · exact tree27_meta
  · exact tree28_meta
  · exact tree29_meta
  · exact tree30_meta
  · exact tree31_meta
  · exact tree32_meta
  · exact treeSmall_meta hk

/-! ## 3. Flat Deduplicated Opcode Lists (`ops25..ops32`) & Redundant-LLL Lemma -/

/-- A subwindow `[a', c') ⊆ [a, c)` of an LLL-reduced basis satisfies `OpSpec (.lll a' c') B B`. -/
theorem opSpec_lll_of_subwindow {N a c a' c' : ℕ} {R : ℕ → ℝ} {B : Matrix (Fin N) (Fin N) ℤ}
    (ha : a ≤ a') (hc : c' ≤ c)
    (h : ∀ i j, a ≤ i → i < j → j < c →
      ∀ (hi : i < N) (hj : j < N),
        (gsNormSq B ⟨i, hi⟩ : ℝ) ≤ (50 / 37 : ℝ) ^ (j - i) * (gsNormSq B ⟨j, hj⟩ : ℝ)) :
    OpSpec N R (.lll a' c') B B :=
  ⟨UnimodularOnWindow.refl B a' c', fun i j h1 h2 h3 hi hj =>
    h i j (ha.trans h1) h2 (lt_of_lt_of_le h3 hc) hi hj⟩

/-- Boolean check that an `AepsOp` lies strictly inside `[0, q)` with `a < c` (or `a ≤ c` for LLL). -/
def opWithinZero (q : ℕ) : AepsOp → Bool
  | .lll a c => decide (a ≤ c ∧ c ≤ q)
  | .primalSvp a c => decide (a < c ∧ c ≤ q)
  | .dualSvp a c => decide (a < c ∧ c ≤ q)

/-- Prop version of `opWithinZero`. -/
def OpWithinZeroProp (q : ℕ) : AepsOp → Prop
  | .lll a c => a ≤ c ∧ c ≤ q
  | .primalSvp a c => a < c ∧ c ≤ q
  | .dualSvp a c => a < c ∧ c ≤ q

private theorem opWithinZero_spec {q : ℕ} {op : AepsOp} (h : opWithinZero q op = true) :
    OpWithinZeroProp q op := by
  cases op <;> simpa [opWithinZero, OpWithinZeroProp] using h

/-- Split `ds` into `(mid, .lll a c, tail)` where every op in `mid` lies inside `[0, q)` and
`a ≤ q ∧ c_hi ≤ c`, so a preceding cleanup `.lll q c_hi` commutes past `mid` and merges into
`.lll a c`. -/
def splitAtCleanup (q c_hi : ℕ) : List AepsOp → Option (List AepsOp × ℕ × ℕ × List AepsOp)
  | [] => none
  | .lll a c :: rest =>
      if a ≤ q && c_hi ≤ c then some ([], a, c, rest)
      else if opWithinZero q (.lll a c) then
        match splitAtCleanup q c_hi rest with
        | some (mid, at_, ct_, tail) => some (.lll a c :: mid, at_, ct_, tail)
        | none => none
      else none
  | op :: rest =>
      if opWithinZero q op then
        match splitAtCleanup q c_hi rest with
        | some (mid, at_, ct_, tail) => some (op :: mid, at_, ct_, tail)
        | none => none
      else none

private theorem splitAtCleanup_spec {q c_hi : ℕ} :
    ∀ {ds mid tail : List AepsOp} {at_ ct_ : ℕ},
      splitAtCleanup q c_hi ds = some (mid, at_, ct_, tail) →
      ds = mid ++ .lll at_ ct_ :: tail ∧
      at_ ≤ q ∧ c_hi ≤ ct_ ∧
      (∀ op ∈ mid, OpWithinZeroProp q op)
  | [], _, _, _, _, h => by simp [splitAtCleanup] at h
  | .lll a c :: rest, mid, tail, at_, ct_, h => by
      dsimp only [splitAtCleanup] at h
      by_cases hhit : a ≤ q ∧ c_hi ≤ c
      · have hb : (decide (a ≤ q) && decide (c_hi ≤ c)) = true := by simp [hhit]
        rw [if_pos hb] at h
        injection h with h1
        obtain ⟨rfl, rfl, rfl, rfl⟩ : [] = mid ∧ a = at_ ∧ c = ct_ ∧ rest = tail := by
          simpa using h1
        exact ⟨rfl, hhit.1, hhit.2, by simp⟩
      · have hb : (decide (a ≤ q) && decide (c_hi ≤ c)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
        rw [hb] at h; dsimp at h
        split at h
        · rename_i hcq
          cases hrec : splitAtCleanup q c_hi rest with
          | none => rw [hrec] at h; simp at h
          | some res =>
            rcases res with ⟨mid', at', ct', tail'⟩
            rw [hrec] at h; injection h with h1
            obtain ⟨rfl, rfl, rfl, rfl⟩ : (.lll a c :: mid') = mid ∧ at' = at_ ∧ ct' = ct_ ∧ tail' = tail := by
              simpa using h1
            obtain ⟨hds, hat, hct, hmid⟩ := splitAtCleanup_spec hrec
            refine ⟨by simp [hds], hat, hct, fun op hop => ?_⟩
            rcases List.mem_cons.mp hop with rfl | hmem
            · exact opWithinZero_spec hcq
            · exact hmid op hmem
        · simp at h
  | .primalSvp a c :: rest, mid, tail, at_, ct_, h => by
      dsimp only [splitAtCleanup] at h
      split at h
      · rename_i hcq
        cases hrec : splitAtCleanup q c_hi rest with
        | none => rw [hrec] at h; simp at h
        | some res =>
          rcases res with ⟨mid', at', ct', tail'⟩
          rw [hrec] at h; injection h with h1
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (.primalSvp a c :: mid') = mid ∧ at' = at_ ∧ ct' = ct_ ∧ tail' = tail := by
            simpa using h1
          obtain ⟨hds, hat, hct, hmid⟩ := splitAtCleanup_spec hrec
          refine ⟨by simp [hds], hat, hct, fun op hop => ?_⟩
          rcases List.mem_cons.mp hop with rfl | hmem
          · exact opWithinZero_spec hcq
          · exact hmid op hmem
      · simp at h
  | .dualSvp a c :: rest, mid, tail, at_, ct_, h => by
      dsimp only [splitAtCleanup] at h
      split at h
      · rename_i hcq
        cases hrec : splitAtCleanup q c_hi rest with
        | none => rw [hrec] at h; simp at h
        | some res =>
          rcases res with ⟨mid', at', ct', tail'⟩
          rw [hrec] at h; injection h with h1
          obtain ⟨rfl, rfl, rfl, rfl⟩ : (.dualSvp a c :: mid') = mid ∧ at' = at_ ∧ ct' = ct_ ∧ tail' = tail := by
            simpa using h1
          obtain ⟨hds, hat, hct, hmid⟩ := splitAtCleanup_spec hrec
          refine ⟨by simp [hds], hat, hct, fun op hop => ?_⟩
          rcases List.mem_cons.mp hop with rfl | hmem
          · exact opWithinZero_spec hcq
          · exact hmid op hmem
      · simp at h

private theorem execOps_append_elim {N : ℕ} {R : ℕ → ℝ} :
    ∀ (ops1 ops2 : List AepsOp) {B B' : Matrix (Fin N) (Fin N) ℤ},
      ExecOps N R (ops1 ++ ops2) B B' →
      ∃ Bmid, ExecOps N R ops1 B Bmid ∧ ExecOps N R ops2 Bmid B'
  | [], _, B, _, h => ⟨B, ExecOps.nil B, h⟩
  | _ :: rest, ops2, _, _, h => by
      cases h with
      | cons h1 h2 =>
        obtain ⟨Bmid, hr, h2'⟩ := execOps_append_elim rest ops2 h2
        exact ⟨Bmid, ExecOps.cons h1 hr, h2'⟩

private theorem isWindowUnimodular_conj_right {N q c_hi a c : ℕ}
    {U1 U2 : Matrix (Fin N) (Fin N) ℤ}
    (hU1 : IsWindowUnimodular N q c_hi U1) (hU2 : IsWindowUnimodular N a c U2)
    (hcq : c ≤ q) :
    IsWindowUnimodular N q c_hi ((U2.det • U2.adjugate) * U1 * U2) ∧
    U2 * ((U2.det • U2.adjugate) * U1 * U2) = U1 * U2 := by
  let U2i : Matrix (Fin N) (Fin N) ℤ := U2.det • U2.adjugate
  have hdet_sq : U2.det * U2.det = 1 := by
    have h := congrArg (fun x : ℤ => x * x) hU2.det_abs_one
    simpa [abs_mul_abs_self] using h
  have hli : U2i * U2 = 1 := by
    change (U2.det • U2.adjugate) * U2 = 1
    rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hdet_sq, one_smul]
  have hri : U2 * U2i = 1 := by
    change U2 * (U2.det • U2.adjugate) = 1
    rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hdet_sq, one_smul]
  have hU2_col_ge : ∀ j : Fin N, q ≤ j.val → ∀ i : Fin N, U2 i j = if i = j then 1 else 0 :=
    fun j hj i => hU2.id_outside j (by omega) i
  have hU2_row_ge : ∀ i : Fin N, q ≤ i.val → ∀ j : Fin N, U2 i j = if i = j then 1 else 0 := by
    intro i hi j
    by_cases hwin : a ≤ j.val ∧ j.val < c
    · have hne : i ≠ j := fun h => by have := congrArg Fin.val h; omega
      rw [if_neg hne]
      exact hU2.zero_below j hwin.1 hwin.2 i (by omega)
    · exact hU2.id_outside j hwin i
  have hU2i_col_ge : ∀ j : Fin N, q ≤ j.val → ∀ i : Fin N, U2i i j = if i = j then 1 else 0 := by
    intro j hj i
    have h1 := congrFun (congrFun hli i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single j] at h1
    · rw [hU2_col_ge j hj j, if_pos rfl, mul_one] at h1
      simpa [Matrix.one_apply] using h1
    · intro k _ hkj; rw [hU2_col_ge j hj k, if_neg hkj, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hU2i_row_ge : ∀ i : Fin N, q ≤ i.val → ∀ j : Fin N, U2i i j = if i = j then 1 else 0 := by
    intro i hi j
    have h1 := congrFun (congrFun hri i) j
    rw [Matrix.mul_apply, Finset.sum_eq_single i] at h1
    · rw [hU2_row_ge i hi i, if_pos rfl, one_mul] at h1
      simpa [Matrix.one_apply] using h1
    · intro k _ hki; rw [hU2_row_ge i hi k, if_neg (Ne.symm hki), zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  refine ⟨?_, ?_⟩
  · refine
      { id_outside := fun j hj i => ?_
        zero_below := fun j hqj hjc i hci => ?_
        det_abs_one := ?_ }
    · by_cases hjq : j.val < q
      · have hU1U2 : ∀ l : Fin N, (U1 * U2) l j = U2 l j := by
          intro l
          rw [Matrix.mul_apply, Finset.sum_eq_single l]
          · by_cases hlq : l.val < q
            · rw [hU1.id_outside l (by omega) l, if_pos rfl, one_mul]
            · rw [hU2_row_ge l (by omega) j, if_neg (fun h => by have := congrArg Fin.val h; omega), mul_zero]
          · intro k _ hkl
            by_cases hkq : k.val < q
            · rw [hU1.id_outside k (by omega) l, if_neg hkl.symm, zero_mul]
            · rw [hU2_row_ge k (by omega) j, if_neg (fun h => by have := congrArg Fin.val h; omega), mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have h1 : (U2i * U1 * U2) i j = (U2i * U2) i j := by
          rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ => by rw [hU1U2 l]
        rw [h1, hli, Matrix.one_apply]
      · have h1 : (U2i * U1 * U2) i j = (U2i * U1) i j := by
          rw [Matrix.mul_apply, Finset.sum_eq_single j]
          · rw [hU2_col_ge j (by omega) j, if_pos rfl, mul_one]
          · intro k _ hkj; rw [hU2_col_ge j (by omega) k, if_neg hkj, mul_zero]
          · intro h; exact (h (Finset.mem_univ _)).elim
        rw [h1, Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hU1.id_outside j hj j, if_pos rfl, mul_one]
          exact hU2i_col_ge j (by omega) i
        · intro k _ hkj; rw [hU1.id_outside j hj k, if_neg hkj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · have h1 : (U2i * U1 * U2) i j = (U2i * U1) i j := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · rw [hU2_col_ge j hqj j, if_pos rfl, mul_one]
        · intro k _ hkj; rw [hU2_col_ge j hqj k, if_neg hkj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [h1, Matrix.mul_apply, Finset.sum_eq_single i]
      · rw [hU2i_row_ge i (by omega) i, if_pos rfl, one_mul]
        exact hU1.zero_below j hqj hjc i hci
      · intro k _ hki; rw [hU2i_row_ge i (by omega) k, if_neg (Ne.symm hki), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hdet_i : U2i.det * U2.det = 1 := by
        rw [← Matrix.det_mul, hli, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_i, one_mul]
      exact hU1.det_abs_one
  · calc U2 * (U2i * U1 * U2) = (U2 * U2i) * (U1 * U2) := by simp [Matrix.mul_assoc]
      _ = U1 * U2 := by rw [hri, Matrix.one_mul]

private theorem gsNormSq_mul_window_eq_of_lt {N q c_hi : ℕ}
    {B U : Matrix (Fin N) (Fin N) ℤ}
    (hU : IsWindowUnimodular N q c_hi U) {j : ℕ} (hj : j < N) (hjq : j < q) :
    gsNormSq (B * U) ⟨j, hj⟩ = gsNormSq B ⟨j, hj⟩ := by
  have hq : min q N ≤ N := Nat.min_le_right q N
  have hj_min : j < min q N := Nat.lt_min.mpr ⟨hjq, hj⟩
  have hcol : prefixColsRect (B * U) (min q N) hq = prefixColsRect B (min q N) hq := by
    ext r col
    simp only [prefixColsRect, Matrix.of_apply, Matrix.mul_apply]
    have hnot : ¬(q ≤ (Fin.castLE hq col).val ∧ (Fin.castLE hq col).val < c_hi) := by
      have := col.isLt; change ¬(q ≤ col.val ∧ col.val < c_hi); omega
    rw [Finset.sum_eq_single (Fin.castLE hq col)]
    · rw [hU.id_outside (Fin.castLE hq col) hnot (Fin.castLE hq col), if_pos rfl, mul_one]
    · intro k _ hkc; rw [hU.id_outside (Fin.castLE hq col) hnot k, if_neg hkc, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  unfold gsNormSq
  rw [← gsVec_prefixColsRect (B * U) hq j hj_min, hcol, gsVec_prefixColsRect B hq j hj_min]

private theorem windowDet_mul_window_eq_of_le {N q c_hi a c : ℕ}
    {B U : Matrix (Fin N) (Fin N) ℤ}
    (hU : IsWindowUnimodular N q c_hi U) (ha : a ≤ N) (hc : c ≤ N) (haq : a ≤ q) (hcq : c ≤ q) :
    windowDet (B * U) a c ha hc = windowDet B a c ha hc := by
  unfold windowDet
  have hwin : UnimodularOnWindow B (B * U) q c_hi := ⟨U, hU, rfl⟩
  rw [hwin.prefixDet_eq_of_le hc hcq, hwin.prefixDet_eq_of_le ha haq]

private theorem execOps_commute_window_right {N q c_hi : ℕ} {R : ℕ → ℝ} :
    ∀ (mid : List AepsOp) {B B' U : Matrix (Fin N) (Fin N) ℤ},
      IsWindowUnimodular N q c_hi U →
      (∀ op ∈ mid, OpWithinZeroProp q op) →
      ExecOps N R mid (B * U) B' →
      ∃ B_mid U', IsWindowUnimodular N q c_hi U' ∧ B' = B_mid * U' ∧ ExecOps N R mid B B_mid
  | [], B, B', U, hU, _, hexec => by
      cases hexec
      exact ⟨B, U, hU, rfl, ExecOps.nil B⟩
  | op :: rest, B, B', U, hU, hwin, hexec => by
      cases hexec with
      | cons h1 h2 =>
        rename_i B1
        have hop_w : OpWithinZeroProp q op := hwin op (List.mem_cons_self ..)
        have hrest_w : ∀ o ∈ rest, OpWithinZeroProp q o := fun o ho => hwin o (List.mem_cons_of_mem _ ho)
        cases op with
        | lll a c =>
          have hcq : c ≤ q := hop_w.2
          obtain ⟨⟨U2, hU2, hB1⟩, hlll⟩ := h1
          obtain ⟨hU1', hcomm⟩ := isWindowUnimodular_conj_right hU hU2 hcq
          have hB1' : B1 = (B * U2) * ((U2.det • U2.adjugate) * U * U2) := by
            rw [hB1, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
          have h1' : OpSpec N R (.lll a c) B (B * U2) := by
            refine ⟨⟨U2, hU2, rfl⟩, fun i j hai hij hjc hi hj => ?_⟩
            have h := hlll i j hai hij hjc hi hj
            rw [hB1', gsNormSq_mul_window_eq_of_lt hU1' hi (by omega),
                gsNormSq_mul_window_eq_of_lt hU1' hj (by omega)] at h
            exact h
          rw [hB1'] at h2
          obtain ⟨B_mid, U', hU', hB', hrest⟩ :=
            execOps_commute_window_right rest hU1' hrest_w h2
          exact ⟨B_mid, U', hU', hB', ExecOps.cons h1' hrest⟩
        | primalSvp a c =>
          have hac : a < c := hop_w.1
          have hcq : c ≤ q := hop_w.2
          obtain ⟨ha, h1N, hc, ⟨U2, hU2, hB1⟩, hdet⟩ := h1
          obtain ⟨hU1', hcomm⟩ := isWindowUnimodular_conj_right hU hU2 hcq
          have hB1' : B1 = (B * U2) * ((U2.det • U2.adjugate) * U * U2) := by
            rw [hB1, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
          have h1' : OpSpec N R (.primalSvp a c) B (B * U2) := by
            refine ⟨ha, h1N, hc, ⟨U2, hU2, rfl⟩, ?_⟩
            rw [hB1', windowDet_mul_window_eq_of_le hU1' ha h1N (by omega) (by omega),
                windowDet_mul_window_eq_of_le hU ha hc (by omega) hcq] at hdet
            exact hdet
          rw [hB1'] at h2
          obtain ⟨B_mid, U', hU', hB', hrest⟩ :=
            execOps_commute_window_right rest hU1' hrest_w h2
          exact ⟨B_mid, U', hU', hB', ExecOps.cons h1' hrest⟩
        | dualSvp a c =>
          have hac : a < c := hop_w.1
          have hcq : c ≤ q := hop_w.2
          obtain ⟨ha, h1N, hc, ⟨U2, hU2, hB1⟩, hdet⟩ := h1
          obtain ⟨hU1', hcomm⟩ := isWindowUnimodular_conj_right hU hU2 hcq
          have hB1' : B1 = (B * U2) * ((U2.det • U2.adjugate) * U * U2) := by
            rw [hB1, Matrix.mul_assoc, ← hcomm, ← Matrix.mul_assoc]
          have h1' : OpSpec N R (.dualSvp a c) B (B * U2) := by
            refine ⟨ha, h1N, hc, ⟨U2, hU2, rfl⟩, ?_⟩
            rw [hB1', windowDet_mul_window_eq_of_le hU1' ha h1N (by omega) (by omega),
                windowDet_mul_window_eq_of_le hU ha hc (by omega) hcq] at hdet
            exact hdet
          rw [hB1'] at h2
          obtain ⟨B_mid, U', hU', hB', hrest⟩ :=
            execOps_commute_window_right rest hU1' hrest_w h2
          exact ⟨B_mid, U', hU', hB', ExecOps.cons h1' hrest⟩

/-- Check that `expanded` equals `dedup` with only redundant `.lll a' c'` operations omitted
inside an active LLL-reduced window `[a, c)`, or an extra disjoint cleanup `.lll q c_hi`
inserted immediately before a `[0, q)`-prefix ending in `.lll a_t c_t` (`a_t ≤ q ∧ c_hi ≤ c_t`). -/
def isRedundantExpand : Option (ℕ × ℕ) → List AepsOp → List AepsOp → Bool
  | _, [], [] => true
  | some (a, c), .lll a' c' :: es, ds =>
      if a ≤ a' && c' ≤ c then
        isRedundantExpand (some (a, c)) es ds
      else
        match ds with
        | .lll a'' c'' :: ds' => a' == a'' && c' == c'' && isRedundantExpand (some (a', c')) es ds'
        | _ => false
  | none, .lll a' c' :: es, .lll a'' c'' :: ds' =>
      if a' == a'' && c' == c'' then
        isRedundantExpand (some (a', c')) es ds'
      else if a' ≤ a'' && c'' ≤ c' then
        match ds' with
        | .lll a3 c3 :: ds3 => a' == a3 && c' == c3 && isRedundantExpand none (.lll a' c' :: es) (.lll a3 c3 :: ds3)
        | _ => false
      else if a' == 0 && c' == a'' then
        match splitAtCleanup a'' c'' ds' with
        | some _ => isRedundantExpand none (.lll a' c' :: es) ds'
        | none => false
      else false
  | _, .primalSvp a c :: es, .primalSvp a' c' :: ds' =>
      a == a' && c == c' && isRedundantExpand none es ds'
  | _, .dualSvp a c :: es, .dualSvp a' c' :: ds' =>
      a == a' && c == c' && isRedundantExpand none es ds'
  | _, _, _ => false
termination_by _ es ds => es.length + ds.length
decreasing_by all_goals (simp_wf; try omega)

/-- Soundness of redundant-LLL elimination (plus disjoint cleanup-LLL commutation):
if `isRedundantExpand st expanded dedup = true` and `B` satisfies LLL on `st`, then
`ExecOps N R dedup B B'` implies `ExecOps N R expanded B B'`. -/
theorem execOps_expand_lll {N : ℕ} {R : ℕ → ℝ} :
    ∀ (st : Option (ℕ × ℕ)) (expanded dedup : List AepsOp)
      {B B' : Matrix (Fin N) (Fin N) ℤ},
      isRedundantExpand st expanded dedup = true →
      (match st with
       | none => True
       | some (a, c) => ∀ i j, a ≤ i → i < j → j < c →
           ∀ (hi : i < N) (hj : j < N),
             (gsNormSq B ⟨i, hi⟩ : ℝ) ≤ (50 / 37 : ℝ) ^ (j - i) * (gsNormSq B ⟨j, hj⟩ : ℝ)) →
      ExecOps N R dedup B B' →
      ExecOps N R expanded B B' := by
  intro st expanded dedup B B' hok hlll hexec
  induction hlen : expanded.length + dedup.length using Nat.strong_induction_on
      generalizing st expanded dedup B B' with
  | ind n ih =>
    cases expanded with
    | nil =>
      cases dedup with
      | nil => exact hexec
      | cons d ds' => unfold isRedundantExpand at hok; simp at hok
    | cons e es =>
      cases e with
      | lll a' c' =>
        cases st with
        | some ac =>
          rcases ac with ⟨a, c⟩
          unfold isRedundantExpand at hok
          by_cases hsub : a ≤ a' ∧ c' ≤ c
          · have hb : (decide (a ≤ a') && decide (c' ≤ c)) = true := by simp [hsub]
            rw [if_pos hb] at hok
            exact ExecOps.cons (opSpec_lll_of_subwindow hsub.1 hsub.2 hlll)
              (ih (es.length + dedup.length) (by simp at hlen; omega) (some (a, c)) es dedup hok hlll hexec rfl)
          · have hb : (decide (a ≤ a') && decide (c' ≤ c)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
            rw [hb, if_neg (by decide)] at hok
            cases dedup with
            | nil => simp at hok
            | cons d ds' =>
              cases d with
              | lll a'' c'' =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hok
                obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
                cases hexec with
                | cons h1 h2 =>
                  exact ExecOps.cons h1
                    (ih (es.length + ds'.length) (by simp at hlen; omega) (some (a', c')) es ds' hok' h1.2 h2 rfl)
              | primalSvp _ _ => simp at hok
              | dualSvp _ _ => simp at hok
        | none =>
          cases dedup with
          | nil => unfold isRedundantExpand at hok; simp at hok
          | cons d ds' =>
            cases d with
            | lll a'' c'' =>
              unfold isRedundantExpand at hok
              by_cases heq : a' = a'' ∧ c' = c''
              · obtain ⟨rfl, rfl⟩ := heq
                have hb : ((a' == a') && (c' == c')) = true := by simp
                rw [if_pos hb] at hok
                cases hexec with
                | cons h1 h2 =>
                  exact ExecOps.cons h1
                    (ih (es.length + ds'.length) (by simp at hlen; omega) (some (a', c')) es ds' hok h1.2 h2 rfl)
              · have hb : ((a' == a'') && (c' == c'')) = false := by
                  simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
                rw [hb, if_neg (by decide)] at hok
                by_cases hpre : a' ≤ a'' ∧ c'' ≤ c'
                · have hb_pre : (decide (a' ≤ a'') && decide (c'' ≤ c')) = true := by simp [hpre]
                  rw [if_pos hb_pre] at hok
                  cases ds' with
                  | nil => simp at hok
                  | cons d3 ds'' =>
                    cases d3 with
                    | lll a3 c3 =>
                      simp only [Bool.and_eq_true, beq_iff_eq] at hok
                      obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
                      cases hexec with
                      | cons h1 hrest =>
                        cases hrest with
                        | cons h2 h3 =>
                          obtain ⟨⟨U1, hU1, rfl⟩, _⟩ := h1
                          obtain ⟨⟨U2, hU2, hB2⟩, hlll2⟩ := h2
                          have h12 : OpSpec N R (.lll a' c') B _ :=
                            ⟨⟨U1 * U2, (hU1.mono hpre.1 hpre.2).mul hU2, by rw [hB2, Matrix.mul_assoc]⟩, hlll2⟩
                          exact ih ((.lll a' c' :: es).length + (.lll a' c' :: ds'').length)
                            (by simp at hlen ⊢; omega) none (.lll a' c' :: es) (.lll a' c' :: ds'')
                            hok' trivial (ExecOps.cons h12 h3) rfl
                    | primalSvp _ _ => simp at hok
                    | dualSvp _ _ => simp at hok
                · have hb_pre : (decide (a' ≤ a'') && decide (c'' ≤ c')) = false := by
                    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                  rw [hb_pre, if_neg (by decide)] at hok
                  by_cases hcln : a' = 0 ∧ c' = a''
                  · obtain ⟨rfl, rfl⟩ := hcln
                    have hb2 : ((0 == 0) && (c' == c')) = true := by simp
                    rw [if_pos hb2] at hok
                    cases hsp : splitAtCleanup c' c'' ds' with
                    | none => rw [hsp] at hok; simp at hok
                    | some res =>
                      rcases res with ⟨mid, at_, ct_, tail⟩
                      rw [hsp] at hok
                      obtain ⟨hds', hat, hct, hmid_w⟩ := splitAtCleanup_spec hsp
                      cases hexec with
                      | cons h1 h2 =>
                        obtain ⟨⟨U1, hU1, rfl⟩, _⟩ := h1
                        rw [hds'] at h2
                        obtain ⟨B2, hmid_exec, htail_exec⟩ := execOps_append_elim mid (.lll at_ ct_ :: tail) h2
                        obtain ⟨B_mid, U', hU', rfl, hmid'⟩ :=
                          execOps_commute_window_right mid hU1 hmid_w hmid_exec
                        cases htail_exec with
                        | cons ht1 ht2 =>
                          obtain ⟨⟨U3, hU3, hB3⟩, ht_lll⟩ := ht1
                          have ht1' : OpSpec N R (.lll at_ ct_) B_mid _ :=
                            ⟨⟨U' * U3, (hU'.mono hat hct).mul hU3, by rw [hB3, Matrix.mul_assoc]⟩, ht_lll⟩
                          have hds'_exec : ExecOps N R ds' B B' := by
                            rw [hds']
                            exact ExecOps.append hmid' (ExecOps.cons ht1' ht2)
                          exact ih ((.lll 0 c' :: es).length + ds'.length)
                            (by simp at hlen ⊢; omega) none (.lll 0 c' :: es) ds' hok trivial hds'_exec rfl
                  · have hb2 : ((a' == 0) && (c' == a'')) = false := by
                      simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]; omega
                    rw [hb2, if_neg (by decide)] at hok; simp at hok
            | primalSvp _ _ => unfold isRedundantExpand at hok; simp at hok
            | dualSvp _ _ => unfold isRedundantExpand at hok; simp at hok
      | primalSvp a c =>
        cases dedup with
        | nil => unfold isRedundantExpand at hok; simp at hok
        | cons d ds' =>
          cases d with
          | primalSvp a' c' =>
            unfold isRedundantExpand at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
            cases hexec with
            | cons h1 h2 =>
              exact ExecOps.cons h1
                (ih (es.length + ds'.length) (by simp at hlen; omega) none es ds' hok' trivial h2 rfl)
          | lll _ _ => unfold isRedundantExpand at hok; simp at hok
          | dualSvp _ _ => unfold isRedundantExpand at hok; simp at hok
      | dualSvp a c =>
        cases dedup with
        | nil => unfold isRedundantExpand at hok; simp at hok
        | cons d ds' =>
          cases d with
          | dualSvp a' c' =>
            unfold isRedundantExpand at hok
            simp only [Bool.and_eq_true, beq_iff_eq] at hok
            obtain ⟨⟨rfl, rfl⟩, hok'⟩ := hok
            cases hexec with
            | cons h1 h2 =>
              exact ExecOps.cons h1
                (ih (es.length + ds'.length) (by simp at hlen; omega) none es ds' hok' trivial h2 rfl)
          | lll _ _ => unfold isRedundantExpand at hok; simp at hok
          | primalSvp _ _ => unfold isRedundantExpand at hok; simp at hok


/-- Primal-only flat opcode list for `k = 25` (`4` ops). -/
def ops25 : List AepsOp := [
    .lll 0 25, .primalSvp 17 25, .lll 0 18, .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 26` (`17` ops). -/
def ops26 : List AepsOp := [
    .lll 0 26, .primalSvp 9 17, .lll 10 17, .lll 10 26,
    .primalSvp 10 26, .lll 11 26, .primalSvp 11 26, .lll 12 26,
    .primalSvp 12 26, .lll 13 26, .primalSvp 13 26, .lll 14 26,
    .primalSvp 14 26, .lll 15 26, .primalSvp 15 26, .lll 0 16,
    .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 27` (`20` ops). -/
def ops27 : List AepsOp := [
    .lll 0 27, .primalSvp 8 17, .lll 9 17, .lll 9 25,
    .primalSvp 9 25, .lll 10 25, .primalSvp 10 25, .lll 11 25,
    .primalSvp 11 25, .lll 12 25, .lll 12 26, .primalSvp 12 26,
    .lll 13 26, .primalSvp 13 26, .lll 14 26, .primalSvp 14 26,
    .lll 15 26, .primalSvp 15 26, .lll 0 16, .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 28` (`26` ops). -/
def ops28 : List AepsOp := [
    .lll 0 28, .primalSvp 6 17, .lll 7 17, .lll 7 22,
    .primalSvp 7 22, .lll 8 22, .lll 8 24, .primalSvp 8 24,
    .lll 9 24, .primalSvp 9 24, .lll 10 24, .lll 10 26,
    .primalSvp 10 26, .lll 11 26, .primalSvp 11 26, .lll 12 26,
    .lll 12 28, .primalSvp 12 28, .lll 13 28, .primalSvp 13 28,
    .lll 14 28, .primalSvp 14 28, .lll 15 28, .primalSvp 15 28,
    .lll 0 16, .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 29` (`44` ops). -/
def ops29 : List AepsOp := [
    .lll 0 29, .primalSvp 0 16, .lll 1 16, .primalSvp 1 16,
    .lll 2 16, .lll 2 18, .primalSvp 2 18, .lll 3 18,
    .lll 3 19, .primalSvp 3 19, .lll 4 19, .lll 4 20,
    .primalSvp 4 20, .lll 5 20, .lll 5 21, .primalSvp 5 21,
    .lll 6 21, .lll 6 22, .primalSvp 6 22, .lll 7 22,
    .lll 7 23, .primalSvp 7 23, .lll 8 23, .lll 8 24,
    .primalSvp 8 24, .lll 9 24, .lll 9 25, .primalSvp 9 25,
    .lll 10 25, .lll 10 26, .primalSvp 10 26, .lll 11 26,
    .lll 11 27, .primalSvp 11 27, .lll 12 27, .primalSvp 12 27,
    .lll 13 27, .primalSvp 13 27, .lll 14 27, .primalSvp 14 27,
    .lll 15 27, .primalSvp 15 27, .lll 0 16, .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 30` (`91` ops). -/
def ops30 : List AepsOp := [
    .lll 0 30, .primalSvp 4 20, .lll 5 20, .primalSvp 5 20,
    .lll 6 20, .primalSvp 6 20, .lll 7 20, .primalSvp 7 20,
    .lll 8 20, .primalSvp 8 20, .lll 9 20, .lll 9 25,
    .primalSvp 9 25, .lll 10 25, .primalSvp 10 25, .lll 11 25,
    .lll 11 27, .primalSvp 11 27, .lll 12 27, .primalSvp 12 27,
    .lll 13 27, .lll 13 29, .primalSvp 13 29, .lll 14 29,
    .primalSvp 14 29, .lll 15 29, .primalSvp 15 29, .lll 16 29,
    .lll 16 30, .primalSvp 16 30, .lll 17 30, .primalSvp 17 30,
    .lll 18 30, .primalSvp 18 30, .lll 19 30, .primalSvp 19 30,
    .lll 20 30, .primalSvp 20 30, .lll 21 30, .primalSvp 21 30,
    .lll 22 30, .primalSvp 22 30, .lll 23 30, .primalSvp 23 30,
    .lll 24 30, .primalSvp 24 30, .lll 25 30, .lll 0 25,
    .primalSvp 0 16, .lll 1 16, .lll 1 17, .primalSvp 1 17,
    .lll 2 17, .lll 2 18, .primalSvp 2 18, .lll 3 18,
    .lll 3 19, .primalSvp 3 19, .lll 4 19, .lll 4 20,
    .primalSvp 4 20, .lll 5 20, .lll 5 21, .primalSvp 5 21,
    .lll 6 21, .lll 6 22, .primalSvp 6 22, .lll 7 22,
    .lll 7 23, .primalSvp 7 23, .lll 8 23, .lll 8 24,
    .primalSvp 8 24, .lll 9 24, .lll 9 25, .primalSvp 9 25,
    .lll 10 25, .primalSvp 10 25, .lll 11 25, .primalSvp 11 25,
    .lll 12 25, .primalSvp 12 25, .lll 13 25, .primalSvp 13 25,
    .lll 14 25, .primalSvp 14 25, .lll 15 25, .lll 15 30,
    .primalSvp 15 30, .lll 0 16, .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 31` (`140` ops). -/
def ops31 : List AepsOp := [
    .lll 0 31, .primalSvp 0 16, .lll 1 16, .lll 1 17,
    .primalSvp 1 17, .lll 2 17, .lll 2 18, .primalSvp 2 18,
    .lll 3 18, .lll 3 19, .primalSvp 3 19, .lll 4 19,
    .lll 4 20, .primalSvp 4 20, .lll 5 20, .lll 5 21,
    .primalSvp 5 21, .lll 6 21, .lll 6 22, .primalSvp 6 22,
    .lll 7 22, .lll 7 23, .primalSvp 7 23, .lll 8 23,
    .lll 8 24, .primalSvp 8 24, .lll 9 24, .lll 9 25,
    .primalSvp 9 25, .lll 10 25, .lll 10 26, .primalSvp 10 26,
    .lll 11 26, .lll 11 27, .primalSvp 11 27, .lll 12 27,
    .lll 12 28, .primalSvp 12 28, .lll 13 28, .lll 13 29,
    .primalSvp 13 29, .lll 14 29, .primalSvp 14 29, .lll 15 29,
    .lll 15 31, .primalSvp 15 31, .lll 16 31, .primalSvp 16 31,
    .lll 17 31, .primalSvp 17 31, .lll 18 31, .primalSvp 18 31,
    .lll 19 31, .primalSvp 19 31, .lll 20 31, .primalSvp 20 31,
    .lll 21 31, .primalSvp 21 31, .lll 22 31, .primalSvp 22 31,
    .lll 23 31, .primalSvp 23 31, .lll 24 31, .primalSvp 24 31,
    .lll 25 31, .primalSvp 25 31, .lll 0 26, .primalSvp 3 19,
    .lll 4 19, .primalSvp 4 19, .lll 5 19, .lll 5 21,
    .primalSvp 5 21, .lll 6 21, .primalSvp 6 21, .lll 7 21,
    .lll 7 23, .primalSvp 7 23, .lll 8 23, .primalSvp 8 23,
    .lll 9 23, .primalSvp 9 23, .lll 10 23, .lll 10 26,
    .primalSvp 10 26, .lll 11 26, .primalSvp 11 26, .lll 12 26,
    .primalSvp 12 26, .lll 13 26, .primalSvp 13 26, .lll 14 26,
    .primalSvp 14 26, .lll 15 26, .primalSvp 15 26, .lll 16 26,
    .primalSvp 16 26, .lll 17 26, .primalSvp 17 26, .lll 18 26,
    .primalSvp 18 26, .lll 19 26, .lll 0 19, .primalSvp 0 16,
    .lll 1 16, .lll 1 17, .primalSvp 1 17, .lll 2 17,
    .lll 2 18, .primalSvp 2 18, .lll 3 18, .lll 3 19,
    .primalSvp 3 19, .lll 4 19, .primalSvp 4 19, .lll 5 19,
    .primalSvp 5 19, .lll 6 19, .primalSvp 6 19, .lll 7 19,
    .primalSvp 7 19, .lll 8 19, .primalSvp 8 19, .lll 9 19,
    .primalSvp 9 19, .lll 10 19, .lll 10 26, .primalSvp 10 26,
    .lll 11 26, .primalSvp 11 26, .lll 12 26, .primalSvp 12 26,
    .lll 13 26, .primalSvp 13 26, .lll 14 26, .primalSvp 14 26,
    .lll 15 26, .primalSvp 15 26, .lll 0 16, .primalSvp 0 16
  ]

/-- Primal-only flat opcode list for `k = 32` (`244` ops). -/
def ops32 : List AepsOp := [
    .lll 0 32, .primalSvp 0 16, .lll 1 16, .lll 1 17,
    .primalSvp 1 17, .lll 2 17, .lll 2 18, .primalSvp 2 18,
    .lll 3 18, .lll 3 19, .primalSvp 3 19, .lll 4 19,
    .lll 4 20, .primalSvp 4 20, .lll 5 20, .lll 5 21,
    .primalSvp 5 21, .lll 6 21, .lll 6 22, .primalSvp 6 22,
    .lll 7 22, .lll 7 23, .primalSvp 7 23, .lll 8 23,
    .lll 8 24, .primalSvp 8 24, .lll 9 24, .lll 9 25,
    .primalSvp 9 25, .lll 10 25, .lll 10 26, .primalSvp 10 26,
    .lll 11 26, .lll 11 27, .primalSvp 11 27, .lll 12 27,
    .lll 12 28, .primalSvp 12 28, .lll 13 28, .lll 13 29,
    .primalSvp 13 29, .lll 14 29, .lll 14 30, .primalSvp 14 30,
    .lll 15 30, .lll 15 31, .primalSvp 15 31, .lll 16 31,
    .lll 16 32, .primalSvp 16 32, .lll 17 32, .primalSvp 17 32,
    .lll 18 32, .primalSvp 18 32, .lll 19 32, .primalSvp 19 32,
    .lll 20 32, .primalSvp 20 32, .lll 21 32, .primalSvp 21 32,
    .lll 22 32, .primalSvp 22 32, .lll 23 32, .lll 0 23,
    .primalSvp 0 16, .lll 1 16, .lll 1 17, .primalSvp 1 17,
    .lll 2 17, .lll 2 18, .primalSvp 2 18, .lll 3 18,
    .lll 3 19, .primalSvp 3 19, .lll 4 19, .lll 4 20,
    .primalSvp 4 20, .lll 5 20, .lll 5 21, .primalSvp 5 21,
    .lll 6 21, .lll 6 22, .primalSvp 6 22, .lll 7 22,
    .lll 7 23, .primalSvp 7 23, .lll 8 23, .primalSvp 8 23,
    .lll 9 23, .primalSvp 9 23, .lll 10 23, .primalSvp 10 23,
    .lll 11 23, .primalSvp 11 23, .lll 12 23, .primalSvp 12 23,
    .lll 13 23, .primalSvp 13 23, .lll 14 23, .primalSvp 14 23,
    .lll 15 23, .primalSvp 15 23, .lll 16 23, .lll 16 32,
    .primalSvp 16 32, .lll 17 32, .primalSvp 17 32, .lll 18 32,
    .primalSvp 18 32, .lll 19 32, .primalSvp 19 32, .lll 20 32,
    .primalSvp 20 32, .lll 21 32, .primalSvp 21 32, .lll 22 32,
    .primalSvp 22 32, .lll 23 32, .primalSvp 23 32, .lll 24 32,
    .primalSvp 24 32, .lll 0 25, .primalSvp 0 16, .lll 1 16,
    .primalSvp 1 16, .lll 2 16, .primalSvp 2 16, .lll 3 16,
    .primalSvp 3 16, .lll 4 16, .primalSvp 4 16, .lll 5 16,
    .lll 5 21, .primalSvp 5 21, .lll 6 21, .primalSvp 6 21,
    .lll 7 21, .lll 7 23, .primalSvp 7 23, .lll 8 23,
    .primalSvp 8 23, .lll 9 23, .lll 9 25, .primalSvp 9 25,
    .lll 10 25, .primalSvp 10 25, .lll 11 25, .primalSvp 11 25,
    .lll 12 25, .primalSvp 12 25, .lll 13 25, .primalSvp 13 25,
    .lll 14 25, .primalSvp 14 25, .lll 15 25, .primalSvp 15 25,
    .lll 16 25, .primalSvp 16 25, .lll 17 25, .primalSvp 17 25,
    .lll 18 25, .primalSvp 18 25, .lll 19 25, .primalSvp 19 25,
    .lll 20 25, .primalSvp 20 25, .lll 21 25, .lll 0 21,
    .primalSvp 0 16, .lll 1 16, .lll 1 17, .primalSvp 1 17,
    .lll 2 17, .lll 2 18, .primalSvp 2 18, .lll 3 18,
    .lll 3 19, .primalSvp 3 19, .lll 4 19, .lll 4 20,
    .primalSvp 4 20, .lll 5 20, .lll 5 21, .primalSvp 5 21,
    .lll 6 21, .primalSvp 6 21, .lll 7 21, .primalSvp 7 21,
    .lll 8 21, .primalSvp 8 21, .lll 9 21, .primalSvp 9 21,
    .lll 10 21, .primalSvp 10 21, .lll 11 21, .primalSvp 11 21,
    .lll 12 21, .primalSvp 12 21, .lll 13 21, .primalSvp 13 21,
    .lll 14 21, .primalSvp 14 21, .lll 15 21, .primalSvp 15 21,
    .lll 16 21, .primalSvp 16 21, .lll 17 21, .lll 0 17,
    .primalSvp 0 16, .lll 1 16, .lll 1 17, .primalSvp 1 17,
    .lll 2 17, .primalSvp 2 17, .lll 3 17, .primalSvp 3 17,
    .lll 4 17, .primalSvp 4 17, .lll 5 17, .lll 5 21,
    .primalSvp 5 21, .lll 6 21, .primalSvp 6 21, .lll 7 21,
    .primalSvp 7 21, .lll 8 21, .primalSvp 8 21, .lll 9 21,
    .lll 9 25, .primalSvp 9 25, .lll 10 25, .primalSvp 10 25,
    .lll 11 25, .primalSvp 11 25, .lll 12 25, .primalSvp 12 25,
    .lll 13 25, .primalSvp 13 25, .lll 14 25, .primalSvp 14 25,
    .lll 15 25, .primalSvp 15 25, .lll 0 16, .primalSvp 0 16
  ]

theorem ops25_matches_compile :
    isRedundantExpand none (compile false 0 25 tree25) ops25 = true := by decide +kernel

theorem ops26_matches_compile :
    isRedundantExpand none (compile false 0 26 tree26) ops26 = true := by decide +kernel

theorem ops27_matches_compile :
    isRedundantExpand none (compile false 0 27 tree27) ops27 = true := by decide +kernel

theorem ops28_matches_compile :
    isRedundantExpand none (compile false 0 28 tree28) ops28 = true := by decide +kernel

theorem ops29_matches_compile :
    isRedundantExpand none (compile false 0 29 tree29) ops29 = true := by decide +kernel

theorem ops30_matches_compile :
    isRedundantExpand none (compile false 0 30 tree30) ops30 = true := by decide +kernel

theorem ops31_matches_compile :
    isRedundantExpand none (compile false 0 31 tree31) ops31 = true := by decide +kernel

theorem ops32_matches_compile :
    isRedundantExpand none (compile false 0 32 tree32) ops32 = true := by decide +kernel

/-! ## 4. Loss Bound `gamma hermiteR (dim33Tree k) ≤ 334 / 100` (`2 ≤ k ≤ 32`) -/

/-- Helper: `x ^ ((p : ℝ) / (q : ℝ)) ≤ b` from `x ^ p ≤ b ^ q`. -/
theorem rpow_div_le_of_pow_le {x b : ℝ} {p q : ℕ}
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hq : 0 < q) (h : x ^ p ≤ b ^ q) :
    x ^ ((p : ℝ) / (q : ℝ)) ≤ b := by
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have htake := Real.rpow_le_rpow (pow_nonneg hx p) h (inv_nonneg.mpr hqR.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_natCast, ← Real.rpow_mul hb,
      mul_inv_cancel₀ hqR.ne', Real.rpow_one] at htake
  simpa only [div_eq_mul_inv] using htake

theorem gamma_treeSmall_le_334 {k : ℕ} (hk1 : 1 ≤ k) (hk24 : k ≤ 24) :
    gamma hermiteR (treeSmall k) ≤ (334 : ℝ) / 100 := by
  unfold treeSmall
  split_ifs with h
  · simp only [gamma, hermiteR, hermiteBound16, hermiteBoundCE16]
    have hQ : (hermiteNumCE16 k : ℚ) / 10000 ≤ 334 / 100 := by
      interval_cases k <;> norm_num [hermiteNumCE16]
    have hR := Rat.cast_le (K := ℝ).mpr hQ
    push_cast at hR ⊢
    exact hR
  · simp only [gamma, hermiteR, hermiteBound16, hermiteBoundCE16, hermiteNumCE16]
    have hpow : ((50 : ℝ) / 37) ^ (((k - 16 : ℕ) : ℝ) / 4) ≤ ((50 : ℝ) / 37) ^ (2 : ℕ) := by
      have hle : ((k - 16 : ℕ) : ℝ) / 4 ≤ (2 : ℝ) := by
        have : k - 16 ≤ 8 := by omega
        have : ((k - 16 : ℕ) : ℝ) ≤ 8 := by exact_mod_cast this
        linarith
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hle
    push_cast
    calc ((50 : ℝ) / 37) ^ (((k - 16 : ℕ) : ℝ) / 4) * ((17094 : ℝ) / 10000)
        ≤ ((50 : ℝ) / 37) ^ (2 : ℕ) * ((17094 : ℝ) / 10000) :=
          mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ ≤ (334 : ℝ) / 100 := by norm_num

/-- End-to-end bridge from executing a deduplicated schedule list `ops` matching `dim33Tree k`
to `HermiteSVP.HermiteShortVector a b B (fun i => B' i 0)`. -/
theorem hermiteShortVector_of_dedup_ops {N a b bout : ℕ}
    (t : AepsTree) (ops : List AepsOp) (hdim : t.dim = N) (hrank : t.rank = 1) (hwf : t.WF)
    (hok : isRedundantExpand none (compile false 0 N t) ops = true)
    {B B' : Matrix (Fin N) (Fin N) ℤ} (hfr : FullRank B) (hfit : EntriesFit bout B')
    (hexec : ExecOps N hermiteR ops B B')
    (hγ : gamma hermiteR t ≤ (a : ℝ) / (b : ℝ)) :
    HermiteSVP.HermiteShortVector a b B (fun i => B' i ⟨0, by
      cases t <;> dsimp [AepsTree.WF, AepsTree.dim] at hwf hdim <;> omega⟩) :=
  hermiteShortVector_of_compile hermiteR_pos t hdim hrank hwf hfr hfit
    (execOps_expand_lll none (compile false 0 N t) ops hok trivial hexec) hγ

/-- Fast binary exponentiation in `Nat` for kernel reduction. -/
def natPow (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 =>
    let half := natPow b ((e + 1) / 2)
    if (e + 1) % 2 = 0 then half * half else b * half * half
termination_by e => e

theorem natPow_eq (b : ℕ) : ∀ e : ℕ, natPow b e = b ^ e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    cases e with
    | zero => simp [natPow]
    | succ e' =>
      rw [natPow]
      have hlt : (e' + 1) / 2 < e' + 1 := Nat.div_lt_self (Nat.succ_pos e') (by decide)
      rw [ih _ hlt]
      by_cases heven : (e' + 1) % 2 = 0
      · rw [if_pos heven, ← pow_add, show (e' + 1) / 2 + (e' + 1) / 2 = e' + 1 by omega]
      · rw [if_neg heven, mul_assoc, ← pow_add, ← pow_succ',
            show (e' + 1) / 2 + (e' + 1) / 2 + 1 = e' + 1 by omega]

/-- Recursive pure-`Nat` rational upper-bound certificate mirroring `AepsTree` (`ub = p / q`). -/
inductive GammaCert : Type
  | id (n p q : ℕ)
  | lll (n r p q : ℕ)
  | svp (n p q : ℕ)
  | dual (n r p q : ℕ) (c : GammaCert)
  | left (n p r pu qu : ℕ) (c1 c2 : GammaCert)
  | right (n p r pu qu : ℕ) (c1 c2 : GammaCert)
  deriving Repr

def GammaCert.num : GammaCert → ℕ
  | .id _ p _ => p
  | .lll _ _ p _ => p
  | .svp _ p _ => p
  | .dual _ _ p _ _ => p
  | .left _ _ _ pu _ _ _ => pu
  | .right _ _ _ pu _ _ _ => pu

def GammaCert.den : GammaCert → ℕ
  | .id _ _ q => q
  | .lll _ _ _ q => q
  | .svp _ _ q => q
  | .dual _ _ _ q _ => q
  | .left _ _ _ _ qu _ _ => qu
  | .right _ _ _ _ qu _ _ => qu

def checkGammaCert : AepsTree → GammaCert → Bool
  | .id n, .id n' p q => n == n' && decide (0 < q) && decide (q ≤ p)
  | .lll n r, .lll n' r' p q =>
      n == n' && r == r' && decide (0 < q) &&
        decide (natPow 50 (n - r) * natPow q 4 ≤ natPow p 4 * natPow 37 (n - r))
  | .svp n, .svp n' p q =>
      n == n' && decide (0 < q) && decide (hermiteNum n * q ≤ p * 10000)
  | .dual n r t, .dual n' r' p q c =>
      n == n' && r == r' && decide (0 < r) && decide (0 < q) && decide (0 < c.den) &&
        decide (natPow c.num (n - r) * natPow q r ≤ natPow p r * natPow c.den (n - r)) &&
        checkGammaCert t c
  | .left n p r t1 t2, .left n' p' r' pu qu c1 c2 =>
      n == n' && p == p' && r == r' && decide (0 < qu) && decide (0 < c1.den) && decide (0 < c2.den) &&
        decide (c1.num * c2.num * qu ≤ pu * (c1.den * c2.den)) &&
        checkGammaCert t1 c1 && checkGammaCert t2 c2
  | .right n p r t1 t2, .right n' p' r' pu qu c1 c2 =>
      let e1 := p * (n - r)
      let e2 := (r - p) * (n - p)
      let eq := r * (n - p)
      n == n' && p == p' && r == r' && decide (0 < r) && decide (p < n) &&
        decide (0 < qu) && decide (0 < c1.den) && decide (0 < c2.den) &&
        decide (natPow c1.num e1 * natPow c2.num e2 * natPow qu eq ≤
                natPow pu eq * natPow c1.den e1 * natPow c2.den e2) &&
        checkGammaCert t1 c1 && checkGammaCert t2 c2
  | _, _ => false

theorem checkGammaCert_sound : ∀ (t : AepsTree) (c : GammaCert),
    checkGammaCert t c = true → gamma hermiteR t ≤ (c.num : ℝ) / (c.den : ℝ)
  | .id n, .id n' p q, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨_, hq⟩, hqp⟩ := h
      simp only [gamma, GammaCert.num, GammaCert.den]
      exact (le_div_iff₀ (by exact_mod_cast hq)).mpr (by simpa using (by exact_mod_cast hqp : (q : ℝ) ≤ (p : ℝ)))
  | .lll n r, .lll n' r' p q, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, natPow_eq] at h
      obtain ⟨⟨⟨_, _⟩, hq⟩, hineq⟩ := h
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hR : ((50 : ℝ) / 37) ^ (n - r) ≤ ((p : ℝ) / (q : ℝ)) ^ 4 := by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hineq
      exact rpow_div_le_of_pow_le (by norm_num) (by positivity) (by decide) hR
  | .svp n, .svp n' p q, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨_, hq⟩, hineq⟩ := h
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hR : (hermiteNum n : ℝ) / 10000 ≤ (p : ℝ) / (q : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hqR]
        exact_mod_cast hineq
      exact (hermiteR_le_hermiteNum_div n).trans hR
  | .dual n r t, .dual n' r' p q c, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, natPow_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨_, _⟩, hr⟩, hq⟩, hcq⟩, hineq⟩, hc⟩ := h
      have ih := checkGammaCert_sound t c hc
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hcqR : (0 : ℝ) < (c.den : ℝ) := by exact_mod_cast hcq
      have hγ_nn : 0 ≤ gamma hermiteR t := gamma_nonneg (fun d => (hermiteR_pos d).le) t
      have h1 : (gamma hermiteR t) ^ (((n - r : ℕ) : ℝ) / (r : ℝ)) ≤
          ((c.num : ℝ) / (c.den : ℝ)) ^ (((n - r : ℕ) : ℝ) / (r : ℝ)) :=
        Real.rpow_le_rpow hγ_nn ih (by positivity)
      have hR : ((c.num : ℝ) / (c.den : ℝ)) ^ (n - r) ≤ ((p : ℝ) / (q : ℝ)) ^ r := by
        rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        exact_mod_cast hineq
      exact h1.trans (rpow_div_le_of_pow_le (by positivity) (by positivity) hr hR)
  | .left n p r t1 t2, .left n' p' r' pu qu c1 c2, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hqu⟩, hc1q⟩, hc2q⟩, hmul⟩, hc1⟩, hc2⟩ := h
      have ih1 := checkGammaCert_sound t1 c1 hc1
      have ih2 := checkGammaCert_sound t2 c2 hc2
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hγ2_nn : 0 ≤ gamma hermiteR t2 := gamma_nonneg (fun d => (hermiteR_pos d).le) t2
      have hquR : (0 : ℝ) < (qu : ℝ) := by exact_mod_cast hqu
      have hc1qR : (0 : ℝ) < (c1.den : ℝ) := by exact_mod_cast hc1q
      have hc2qR : (0 : ℝ) < (c2.den : ℝ) := by exact_mod_cast hc2q
      have h12 := mul_le_mul ih1 ih2 hγ2_nn (by positivity)
      have hR : ((c1.num : ℝ) / (c1.den : ℝ)) * ((c2.num : ℝ) / (c2.den : ℝ)) ≤ (pu : ℝ) / (qu : ℝ) := by
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hc1qR hc2qR) hquR]
        exact_mod_cast hmul
      exact h12.trans hR
  | .right n p r t1 t2, .right n' p' r' pu qu c1 c2, h => by
      simp only [checkGammaCert, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, natPow_eq] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, hr⟩, hpn⟩, hqu⟩, hc1q⟩, hc2q⟩, hineq⟩, hc1⟩, hc2⟩ := h
      have ih1 := checkGammaCert_sound t1 c1 hc1
      have ih2 := checkGammaCert_sound t2 c2 hc2
      simp only [gamma, GammaCert.num, GammaCert.den]
      have hquR : (0 : ℝ) < (qu : ℝ) := by exact_mod_cast hqu
      have hc1qR : (0 : ℝ) < (c1.den : ℝ) := by exact_mod_cast hc1q
      have hc2qR : (0 : ℝ) < (c2.den : ℝ) := by exact_mod_cast hc2q
      have hγ1_nn : 0 ≤ gamma hermiteR t1 := gamma_nonneg (fun d => (hermiteR_pos d).le) t1
      have hγ2_nn : 0 ≤ gamma hermiteR t2 := gamma_nonneg (fun d => (hermiteR_pos d).le) t2
      have h1 := Real.rpow_le_rpow hγ1_nn ih1
        (by positivity : (0 : ℝ) ≤ ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ))
      have h2 := Real.rpow_le_rpow hγ2_nn ih2
        (by positivity : (0 : ℝ) ≤ ((r - p : ℕ) : ℝ) / (r : ℝ))
      have h12 := mul_le_mul h1 h2 (Real.rpow_nonneg hγ2_nn _) (Real.rpow_nonneg (by positivity) _)
      have hnp_pos : 0 < n - p := by omega
      have hq_pos : 0 < r * (n - p) := Nat.mul_pos hr hnp_pos
      have hq_ne : ((r * (n - p) : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hq_pos.ne'
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
      have hpowQ : ((c1.num : ℝ) / (c1.den : ℝ)) ^ (p * (n - r)) *
            ((c2.num : ℝ) / (c2.den : ℝ)) ^ ((r - p) * (n - p)) ≤
            ((pu : ℝ) / (qu : ℝ)) ^ (r * (n - p)) := by
        rw [div_pow, div_pow, div_pow, div_mul_div_comm,
            div_le_div_iff₀ (by positivity) (by positivity)]
        have := (by exact_mod_cast hineq :
          (c1.num : ℝ) ^ (p * (n - r)) * (c2.num : ℝ) ^ ((r - p) * (n - p)) *
            (qu : ℝ) ^ (r * (n - p)) ≤
          (pu : ℝ) ^ (r * (n - p)) * (c1.den : ℝ) ^ (p * (n - r)) *
            (c2.den : ℝ) ^ ((r - p) * (n - p)))
        linarith
      have hbase : (((c1.num : ℝ) / (c1.den : ℝ)) ^ (((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ)) *
            ((c2.num : ℝ) / (c2.den : ℝ)) ^ (((r - p : ℕ) : ℝ) / (r : ℝ))) ^ (r * (n - p)) ≤
            ((pu : ℝ) / (qu : ℝ)) ^ (r * (n - p)) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
            ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have he1 : ((p * (n - r) : ℕ) : ℝ) / ((r * (n - p) : ℕ) : ℝ) *
            ((r * (n - p) : ℕ) : ℝ) = ((p * (n - r) : ℕ) : ℝ) := by field_simp [hq_ne]
        have he2 : ((r - p : ℕ) : ℝ) / (r : ℝ) * ((r * (n - p) : ℕ) : ℝ) =
            (((r - p) * (n - p) : ℕ) : ℝ) := by
          rw [Nat.cast_mul r (n - p), Nat.cast_mul (r - p) (n - p)]; field_simp [hr_ne]
        rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast]
        exact hpowQ
      have hfin := rpow_div_le_of_pow_le (p := r * (n - p)) (q := r * (n - p))
        (mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _))
        (by positivity) hq_pos hbase
      rw [div_self hq_ne, Real.rpow_one] at hfin
      exact h12.trans hfin


def cert25 : GammaCert := (.left 25 18 1 83307 25000 (.right 25 17 18 167691 100000 (.left 25 23 17 182621 100000 (.lll 25 23 14531 12500) (.left 23 21 17 19637 12500 (.lll 23 21 14531 12500) (.left 21 18 17 67569 50000 (.lll 21 18 125337 100000) (.lll 18 17 107819 100000)))) (.svp 8 884 625)) (.left 18 16 1 39743 20000 (.lll 18 16 14531 12500) (.svp 16 8547 5000)))
def cert26 : GammaCert := (.left 26 16 1 314193 100000 (.right 26 13 16 183803 100000 (.right 26 10 13 234401 100000 (.left 26 24 10 327539 100000 (.lll 26 24 14531 12500) (.left 24 22 10 140879 50000 (.lll 24 22 14531 12500) (.left 22 20 10 30297 12500 (.lll 22 20 14531 12500) (.left 20 18 10 208499 100000 (.lll 20 18 14531 12500) (.left 18 17 10 179357 100000 (.lll 18 17 107819 100000) (.right 17 9 10 3327 2000 (.left 17 12 9 91309 50000 (.lll 17 12 145701 100000) (.lll 12 9 125337 100000)) (.svp 8 884 625))))))) (.right 16 1 3 32261 20000 (.svp 16 8547 5000) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000)))) (.right 13 1 3 75101 50000 (.svp 13 7997 5000) (.right 12 1 2 75683 50000 (.svp 12 15629 10000) (.svp 11 15267 10000)))) (.svp 16 8547 5000))
def cert27 : GammaCert := (.left 27 26 1 166117 50000 (.lll 27 26 107819 100000) (.left 26 16 1 15407 5000 (.right 26 12 16 90131 50000 (.left 26 25 12 62317 25000 (.lll 26 25 107819 100000) (.right 25 9 12 231191 100000 (.left 25 23 9 325159 100000 (.lll 25 23 14531 12500) (.left 23 20 9 279711 100000 (.lll 23 20 125337 100000) (.left 20 17 9 223167 100000 (.lll 20 17 125337 100000) (.right 17 8 9 178053 100000 (.lll 17 8 196893 100000) (.svp 9 7271 5000))))) (.right 16 1 3 32261 20000 (.svp 16 8547 5000) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000))))) (.right 14 1 4 74573 50000 (.svp 14 8179 5000) (.right 13 1 3 75101 50000 (.svp 13 7997 5000) (.right 12 1 2 75683 50000 (.svp 12 15629 10000) (.svp 11 15267 10000))))) (.svp 16 8547 5000)))
def cert28 : GammaCert := (.left 28 16 1 331773 100000 (.right 28 12 16 194087 100000 (.left 28 26 12 266341 100000 (.lll 28 26 14531 12500) (.right 26 10 12 114557 50000 (.left 26 24 10 347 125 (.lll 26 24 14531 12500) (.right 24 8 10 238799 100000 (.left 24 22 8 149989 50000 (.lll 24 22 14531 12500) (.right 22 7 8 5161 2000 (.left 22 19 7 295079 100000 (.lll 22 19 125337 100000) (.left 19 17 7 58857 25000 (.lll 19 17 14531 12500) (.right 17 6 7 101261 50000 (.left 17 8 6 45777 20000 (.lll 17 8 196893 100000) (.lll 8 6 14531 12500)) (.svp 11 15267 10000)))) (.svp 15 669 400))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.right 16 1 4 19573 12500 (.svp 16 8547 5000) (.right 15 1 3 31521 20000 (.svp 15 669 400) (.right 14 1 2 158717 100000 (.svp 14 8179 5000) (.svp 13 7997 5000))))) (.svp 16 8547 5000))
def cert29 : GammaCert := (.left 29 28 1 162851 50000 (.lll 29 28 107819 100000) (.left 28 27 1 151041 50000 (.lll 28 27 107819 100000) (.left 27 16 1 11207 4000 (.right 27 11 16 81951 50000 (.left 27 26 11 26967 12500 (.lll 27 26 107819 100000) (.right 26 10 11 20009 10000 (.left 26 25 10 53277 25000 (.lll 26 25 107819 100000) (.right 25 9 10 197653 100000 (.left 25 24 9 210427 100000 (.lll 25 24 107819 100000) (.right 24 8 9 97583 50000 (.left 24 23 8 2077 1000 (.lll 24 23 107819 100000) (.right 23 7 8 192637 100000 (.left 23 22 7 204941 100000 (.lll 23 22 107819 100000) (.right 22 6 7 95039 50000 (.left 22 21 6 202171 100000 (.lll 22 21 107819 100000) (.right 21 5 6 187509 100000 (.left 21 20 5 24929 12500 (.lll 21 20 107819 100000) (.right 20 4 5 184969 100000 (.left 20 19 4 98403 50000 (.lll 20 19 107819 100000) (.right 19 3 4 182533 100000 (.left 19 18 3 194489 100000 (.lll 19 18 107819 100000) (.right 18 2 3 5637 3125 (.left 18 16 2 193077 100000 (.lll 18 16 14531 12500) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 5 37979 25000 (.svp 16 8547 5000) (.right 15 1 4 152867 100000 (.svp 15 669 400) (.right 14 1 3 9619 6250 (.svp 14 8179 5000) (.right 13 1 2 155041 100000 (.svp 13 7997 5000) (.svp 12 15629 10000)))))) (.svp 16 8547 5000))))
def cert30 : GammaCert := (.left 30 16 1 161601 50000 (.right 30 15 16 189073 100000 (.left 30 25 15 39923 20000 (.right 30 16 25 4048 3125 (.left 30 29 16 217343 100000 (.lll 30 29 107819 100000) (.right 29 14 16 201581 100000 (.right 29 13 14 232681 100000 (.left 29 27 13 252463 100000 (.lll 29 27 14531 12500) (.right 27 11 13 27147 12500 (.left 27 25 11 64131 25000 (.lll 27 25 14531 12500) (.right 25 9 11 220669 100000 (.left 25 20 9 132787 50000 (.lll 25 20 145701 100000) (.right 20 6 9 182273 100000 (.right 20 4 6 2391 1000 (.left 20 17 4 20843 6250 (.lll 20 17 125337 100000) (.left 17 7 4 266073 100000 (.lll 17 7 106143 50000) (.lll 7 4 125337 100000))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400))) (.right 14 1 3 9619 6250 (.svp 14 8179 5000) (.right 13 1 2 155041 100000 (.svp 13 7997 5000) (.svp 12 15629 10000))))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.svp 16 8547 5000)) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000)))) (.right 14 1 9 15669 12500 (.svp 14 8179 5000) (.right 13 1 8 125927 100000 (.svp 13 7997 5000) (.right 12 1 7 25311 20000 (.svp 12 15629 10000) (.right 11 1 6 127243 100000 (.svp 11 15267 10000) (.right 10 1 5 15999 12500 (.svp 10 2981 2000) (.right 9 1 4 32199 25000 (.svp 9 7271 5000) (.right 8 1 3 25923 20000 (.svp 8 884 625) (.right 7 1 2 65189 50000 (.svp 7 13651 10000) (.svp 6 2623 2000)))))))))) (.right 25 14 15 1541 1000 (.right 25 13 14 161027 100000 (.right 25 12 13 6743 4000 (.right 25 9 12 17691 10000 (.left 25 24 9 104797 50000 (.lll 25 24 107819 100000) (.right 24 8 9 97197 50000 (.left 24 23 8 41343 20000 (.lll 24 23 107819 100000) (.right 23 7 8 47931 25000 (.left 23 22 7 101879 50000 (.lll 23 22 107819 100000) (.right 22 6 7 188981 100000 (.left 22 21 6 2509 1250 (.lll 22 21 107819 100000) (.right 21 5 6 186163 100000 (.left 21 20 5 197601 100000 (.lll 21 20 107819 100000) (.right 20 4 5 183271 100000 (.left 20 19 4 194401 100000 (.lll 20 19 107819 100000) (.right 19 3 4 180303 100000 (.left 19 18 3 191119 100000 (.lll 19 18 107819 100000) (.right 18 2 3 177259 100000 (.left 18 17 2 93877 50000 (.lll 18 17 107819 100000) (.right 17 1 2 87069 50000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 3 32261 20000 (.svp 16 8547 5000) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000)))) (.svp 13 7997 5000)) (.svp 12 15629 10000)) (.svp 11 15267 10000))) (.svp 15 669 400)) (.svp 16 8547 5000))
def cert31 : GammaCert := (.left 31 26 1 330169 100000 (.right 31 15 26 127063 100000 (.left 31 29 15 226441 100000 (.lll 31 29 14531 12500) (.right 29 13 15 194791 100000 (.left 29 28 13 220347 100000 (.lll 29 28 107819 100000) (.right 28 12 13 204367 100000 (.left 28 27 12 21777 10000 (.lll 28 27 107819 100000) (.right 27 11 12 201977 100000 (.left 27 26 11 2689 1250 (.lll 27 26 107819 100000) (.right 26 10 11 199519 100000 (.left 26 25 10 42479 20000 (.lll 26 25 107819 100000) (.right 25 9 10 6156 3125 (.left 25 24 9 104797 50000 (.lll 25 24 107819 100000) (.right 24 8 9 97197 50000 (.left 24 23 8 41343 20000 (.lll 24 23 107819 100000) (.right 23 7 8 47931 25000 (.left 23 22 7 101879 50000 (.lll 23 22 107819 100000) (.right 22 6 7 188981 100000 (.left 22 21 6 2509 1250 (.lll 22 21 107819 100000) (.right 21 5 6 186163 100000 (.left 21 20 5 197601 100000 (.lll 21 20 107819 100000) (.right 20 4 5 183271 100000 (.left 20 19 4 194401 100000 (.lll 20 19 107819 100000) (.right 19 3 4 180303 100000 (.left 19 18 3 191119 100000 (.lll 19 18 107819 100000) (.right 18 2 3 177259 100000 (.left 18 17 2 93877 50000 (.lll 18 17 107819 100000) (.right 17 1 2 87069 50000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.right 16 1 11 124337 100000 (.svp 16 8547 5000) (.right 15 1 10 15603 12500 (.svp 15 669 400) (.right 14 1 9 15669 12500 (.svp 14 8179 5000) (.right 13 1 8 125927 100000 (.svp 13 7997 5000) (.right 12 1 7 25311 20000 (.svp 12 15629 10000) (.right 11 1 6 127243 100000 (.svp 11 15267 10000) (.right 10 1 5 15999 12500 (.svp 10 2981 2000) (.right 9 1 4 32199 25000 (.svp 9 7271 5000) (.right 8 1 3 25923 20000 (.svp 8 884 625) (.right 7 1 2 65189 50000 (.svp 7 13651 10000) (.svp 6 2623 2000)))))))))))) (.left 26 16 1 129923 50000 (.right 26 14 16 15201 10000 (.right 26 13 14 16541 10000 (.right 26 10 13 86489 50000 (.left 26 19 10 8057 4000 (.right 26 10 19 140759 100000 (.left 26 23 10 9719 4000 (.lll 26 23 125337 100000) (.right 23 7 10 193857 100000 (.left 23 21 7 248847 100000 (.lll 23 21 14531 12500) (.right 21 5 7 42813 20000 (.left 21 19 5 134003 50000 (.lll 21 19 14531 12500) (.right 19 4 5 115273 50000 (.right 19 3 4 8334 3125 (.left 19 18 3 333489 100000 (.lll 19 18 107819 100000) (.left 18 4 3 38663 12500 (.lll 18 4 286873 100000) (.lll 4 3 107819 100000))) (.svp 16 8547 5000)) (.svp 15 669 400))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.right 16 1 3 32261 20000 (.svp 16 8547 5000) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000))))) (.right 16 1 9 66833 50000 (.svp 16 8547 5000) (.right 15 1 8 26867 20000 (.svp 15 669 400) (.right 14 1 7 67533 50000 (.svp 14 8179 5000) (.right 13 1 6 135869 100000 (.svp 13 7997 5000) (.right 12 1 5 34189 25000 (.svp 12 15629 10000) (.right 11 1 4 68873 50000 (.svp 11 15267 10000) (.right 10 1 3 27771 20000 (.svp 10 2981 2000) (.right 9 1 2 140099 100000 (.svp 9 7271 5000) (.svp 8 884 625)))))))))) (.right 19 8 10 143099 100000 (.right 19 3 8 153471 100000 (.left 19 18 3 191119 100000 (.lll 19 18 107819 100000) (.right 18 2 3 177259 100000 (.left 18 17 2 93877 50000 (.lll 18 17 107819 100000) (.right 17 1 2 87069 50000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 5 37979 25000 (.svp 16 8547 5000) (.right 15 1 4 152867 100000 (.svp 15 669 400) (.right 14 1 3 9619 6250 (.svp 14 8179 5000) (.right 13 1 2 155041 100000 (.svp 13 7997 5000) (.svp 12 15629 10000)))))) (.right 11 1 2 36923 25000 (.svp 11 15267 10000) (.svp 10 2981 2000)))) (.right 16 1 3 32261 20000 (.svp 16 8547 5000) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000)))) (.svp 13 7997 5000)) (.right 12 1 2 75683 50000 (.svp 12 15629 10000) (.svp 11 15267 10000))) (.svp 16 8547 5000)))
def cert32 : GammaCert := (.left 32 25 1 83483 25000 (.right 32 23 25 5447 4000 (.right 32 22 23 74131 50000 (.right 32 21 22 154851 100000 (.right 32 16 21 161893 100000 (.left 32 23 16 207437 100000 (.right 32 16 23 38439 25000 (.left 32 31 16 56913 25000 (.lll 32 31 107819 100000) (.right 31 15 16 105571 50000 (.left 31 30 15 112643 50000 (.lll 31 30 107819 100000) (.right 30 14 15 52237 25000 (.left 30 29 14 55713 25000 (.lll 30 29 107819 100000) (.right 29 13 14 20669 10000 (.left 29 28 13 220347 100000 (.lll 29 28 107819 100000) (.right 28 12 13 204367 100000 (.left 28 27 12 21777 10000 (.lll 28 27 107819 100000) (.right 27 11 12 201977 100000 (.left 27 26 11 2689 1250 (.lll 27 26 107819 100000) (.right 26 10 11 199519 100000 (.left 26 25 10 42479 20000 (.lll 26 25 107819 100000) (.right 25 9 10 6156 3125 (.left 25 24 9 104797 50000 (.lll 25 24 107819 100000) (.right 24 8 9 97197 50000 (.left 24 23 8 41343 20000 (.lll 24 23 107819 100000) (.right 23 7 8 47931 25000 (.left 23 22 7 101879 50000 (.lll 23 22 107819 100000) (.right 22 6 7 188981 100000 (.left 22 21 6 2509 1250 (.lll 22 21 107819 100000) (.right 21 5 6 186163 100000 (.left 21 20 5 197601 100000 (.lll 21 20 107819 100000) (.right 20 4 5 183271 100000 (.left 20 19 4 194401 100000 (.lll 20 19 107819 100000) (.right 19 3 4 180303 100000 (.left 19 18 3 191119 100000 (.lll 19 18 107819 100000) (.right 18 2 3 177259 100000 (.left 18 17 2 93877 50000 (.lll 18 17 107819 100000) (.right 17 1 2 87069 50000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 7 142733 100000 (.svp 16 8547 5000) (.right 15 1 6 71773 50000 (.svp 15 669 400) (.right 14 1 5 72217 50000 (.svp 14 8179 5000) (.right 13 1 4 145409 100000 (.svp 13 7997 5000) (.right 12 1 3 73243 50000 (.svp 12 15629 10000) (.right 11 1 2 36923 25000 (.svp 11 15267 10000) (.svp 10 2981 2000)))))))) (.right 23 7 16 134913 100000 (.left 23 22 7 101879 50000 (.lll 23 22 107819 100000) (.right 22 6 7 188981 100000 (.left 22 21 6 2509 1250 (.lll 22 21 107819 100000) (.right 21 5 6 186163 100000 (.left 21 20 5 197601 100000 (.lll 21 20 107819 100000) (.right 20 4 5 183271 100000 (.left 20 19 4 194401 100000 (.lll 20 19 107819 100000) (.right 19 3 4 180303 100000 (.left 19 18 3 191119 100000 (.lll 19 18 107819 100000) (.right 18 2 3 177259 100000 (.left 18 17 2 93877 50000 (.lll 18 17 107819 100000) (.right 17 1 2 87069 50000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 9 66833 50000 (.svp 16 8547 5000) (.right 15 1 8 26867 20000 (.svp 15 669 400) (.right 14 1 7 67533 50000 (.svp 14 8179 5000) (.right 13 1 6 135869 100000 (.svp 13 7997 5000) (.right 12 1 5 34189 25000 (.svp 12 15629 10000) (.right 11 1 4 68873 50000 (.svp 11 15267 10000) (.right 10 1 3 27771 20000 (.svp 10 2981 2000) (.right 9 1 2 140099 100000 (.svp 9 7271 5000) (.svp 8 884 625))))))))))) (.right 16 1 5 37979 25000 (.svp 16 8547 5000) (.right 15 1 4 152867 100000 (.svp 15 669 400) (.right 14 1 3 9619 6250 (.svp 14 8179 5000) (.right 13 1 2 155041 100000 (.svp 13 7997 5000) (.svp 12 15629 10000)))))) (.svp 11 15267 10000)) (.svp 10 2981 2000)) (.right 9 1 2 140099 100000 (.svp 9 7271 5000) (.svp 8 884 625))) (.left 25 16 1 122611 50000 (.right 25 12 16 28691 20000 (.right 25 9 12 41829 25000 (.left 25 21 9 95633 50000 (.right 25 9 21 120693 100000 (.left 25 23 9 111543 50000 (.lll 25 23 14531 12500) (.right 23 8 9 38381 20000 (.right 23 7 8 204787 100000 (.left 23 21 7 44161 20000 (.lll 23 21 14531 12500) (.right 21 5 7 189943 100000 (.left 21 16 5 6917 3125 (.lll 21 16 145701 100000) (.right 16 1 5 37979 25000 (.svp 16 8547 5000) (.right 15 1 4 152867 100000 (.svp 15 669 400) (.right 14 1 3 9619 6250 (.svp 14 8179 5000) (.right 13 1 2 155041 100000 (.svp 13 7997 5000) (.svp 12 15629 10000)))))) (.right 16 1 2 16609 10000 (.svp 16 8547 5000) (.svp 15 669 400)))) (.svp 16 8547 5000)) (.svp 15 669 400))) (.right 16 1 12 29891 25000 (.svp 16 8547 5000) (.right 15 1 11 7497 6250 (.svp 15 669 400) (.right 14 1 10 30093 25000 (.svp 14 8179 5000) (.right 13 1 9 120827 100000 (.svp 13 7997 5000) (.right 12 1 8 3033 2500 (.svp 12 15629 10000) (.right 11 1 7 3808 3125 (.svp 11 15267 10000) (.right 10 1 6 61217 50000 (.svp 10 2981 2000) (.right 9 1 5 15381 12500 (.svp 9 7271 5000) (.right 8 1 4 12367 10000 (.svp 8 884 625) (.right 7 1 3 62131 50000 (.svp 7 13651 10000) (.right 6 1 2 124867 100000 (.svp 6 2623 2000) (.svp 5 12551 10000))))))))))))) (.right 21 5 9 158473 100000 (.left 21 17 5 187137 100000 (.right 21 5 17 119269 100000 (.left 21 20 5 197601 100000 (.lll 21 20 107819 100000) (.right 20 4 5 183271 100000 (.left 20 19 4 194401 100000 (.lll 20 19 107819 100000) (.right 19 3 4 180303 100000 (.left 19 18 3 191119 100000 (.lll 19 18 107819 100000) (.right 18 2 3 177259 100000 (.left 18 17 2 93877 50000 (.lll 18 17 107819 100000) (.right 17 1 2 87069 50000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.svp 16 8547 5000))) (.right 16 1 12 29891 25000 (.svp 16 8547 5000) (.right 15 1 11 7497 6250 (.svp 15 669 400) (.right 14 1 10 30093 25000 (.svp 14 8179 5000) (.right 13 1 9 120827 100000 (.svp 13 7997 5000) (.right 12 1 8 3033 2500 (.svp 12 15629 10000) (.right 11 1 7 3808 3125 (.svp 11 15267 10000) (.right 10 1 6 61217 50000 (.svp 10 2981 2000) (.right 9 1 5 15381 12500 (.svp 9 7271 5000) (.right 8 1 4 12367 10000 (.svp 8 884 625) (.right 7 1 3 62131 50000 (.svp 7 13651 10000) (.right 6 1 2 124867 100000 (.svp 6 2623 2000) (.svp 5 12551 10000))))))))))))) (.right 17 1 5 156903 100000 (.left 17 16 1 92153 50000 (.lll 17 16 107819 100000) (.svp 16 8547 5000)) (.right 16 1 4 19573 12500 (.svp 16 8547 5000) (.right 15 1 3 31521 20000 (.svp 15 669 400) (.right 14 1 2 158717 100000 (.svp 14 8179 5000) (.svp 13 7997 5000)))))) (.right 16 1 4 19573 12500 (.svp 16 8547 5000) (.right 15 1 3 31521 20000 (.svp 15 669 400) (.right 14 1 2 158717 100000 (.svp 14 8179 5000) (.svp 13 7997 5000)))))) (.right 16 1 3 32261 20000 (.svp 16 8547 5000) (.right 15 1 2 32479 20000 (.svp 15 669 400) (.svp 14 8179 5000)))) (.right 13 1 4 145409 100000 (.svp 13 7997 5000) (.right 12 1 3 73243 50000 (.svp 12 15629 10000) (.right 11 1 2 36923 25000 (.svp 11 15267 10000) (.svp 10 2981 2000))))) (.svp 16 8547 5000)))

theorem gamma_tree25_le_334 : gamma hermiteR tree25 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree25 cert25 (by decide +kernel)).trans (by norm_num [cert25, GammaCert.num, GammaCert.den])

theorem gamma_tree26_le_334 : gamma hermiteR tree26 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree26 cert26 (by decide +kernel)).trans (by norm_num [cert26, GammaCert.num, GammaCert.den])

theorem gamma_tree27_le_334 : gamma hermiteR tree27 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree27 cert27 (by decide +kernel)).trans (by norm_num [cert27, GammaCert.num, GammaCert.den])

theorem gamma_tree28_le_334 : gamma hermiteR tree28 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree28 cert28 (by decide +kernel)).trans (by norm_num [cert28, GammaCert.num, GammaCert.den])

theorem gamma_tree29_le_334 : gamma hermiteR tree29 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree29 cert29 (by decide +kernel)).trans (by norm_num [cert29, GammaCert.num, GammaCert.den])

theorem gamma_tree30_le_334 : gamma hermiteR tree30 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree30 cert30 (by decide +kernel)).trans (by norm_num [cert30, GammaCert.num, GammaCert.den])

theorem gamma_tree31_le_334 : gamma hermiteR tree31 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree31 cert31 (by decide +kernel)).trans (by norm_num [cert31, GammaCert.num, GammaCert.den])

theorem gamma_tree32_le_334 : gamma hermiteR tree32 ≤ (334 : ℝ) / 100 :=
  (checkGammaCert_sound tree32 cert32 (by decide +kernel)).trans (by norm_num [cert32, GammaCert.num, GammaCert.den])

theorem gamma_dim33Tree_le_334 {k : ℕ} (hk1 : 1 ≤ k) (hk32 : k ≤ 32) :
    gamma hermiteR (dim33Tree k) ≤ (334 : ℝ) / 100 := by
  unfold dim33Tree
  split
  · exact gamma_tree25_le_334
  · exact gamma_tree26_le_334
  · exact gamma_tree27_le_334
  · exact gamma_tree28_le_334
  · exact gamma_tree29_le_334
  · exact gamma_tree30_le_334
  · exact gamma_tree31_le_334
  · exact gamma_tree32_le_334
  · rename_i h25 h26 h27 h28 h29 h30 h31 h32
    have hk24 : k ≤ 24 := by
      by_contra hgt
      have hor : k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 ∨ k = 29 ∨ k = 30 ∨ k = 31 ∨ k = 32 := by omega
      rcases hor with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h25 rfl
      · exact h26 rfl
      · exact h27 rfl
      · exact h28 rfl
      · exact h29 rfl
      · exact h30 rfl
      · exact h31 rfl
      · exact h32 rfl
    exact gamma_treeSmall_le_334 hk1 hk24

/-- Unified `dim-32` top-level theorem: for any `2 ≤ k ≤ 32`, executing a deduplicated
schedule list `ops` matching `dim33Tree k` yields `HermiteShortVector 334 100 B (B' · 0)`. -/
theorem dim33_dedup_ops_bound {k bout : ℕ} (hk2 : 2 ≤ k) (hk32 : k ≤ 32)
    (ops : List AepsOp)
    (hok : isRedundantExpand none (compile false 0 k (dim33Tree k)) ops = true)
    {B B' : Matrix (Fin k) (Fin k) ℤ} (hfr : FullRank B) (hfit : EntriesFit bout B')
    (hexec : ExecOps k hermiteR ops B B') :
    HermiteSVP.HermiteShortVector 334 100 B (fun i => B' i ⟨0, by omega⟩) := by
  obtain ⟨hdim, hrank, hwf⟩ := dim33Tree_meta (by omega : 1 ≤ k)
  exact hermiteShortVector_of_dedup_ops (dim33Tree k) ops hdim hrank hwf hok hfr hfit hexec
    (gamma_dim33Tree_le_334 (by omega) hk32)

end HermiteSVP.Dim33Schedules
