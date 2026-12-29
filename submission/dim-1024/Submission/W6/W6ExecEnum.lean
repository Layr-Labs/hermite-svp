import Submission.W6.W6ExecEnumStep

/-!
# Wave-6 `FP128` Full Schnorr–Euchner DFS & Top-Level `w6_fp128_enum_at` (`W6ExecEnum`)

Certifies `w6_enum_dfs_at`, `w6_fp128_enum_at`, and `enum_finset_card_le_of_log_bound`.
Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEnum

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv
open HermiteSVP.Lll CellLayout64 CellControl64 ControlLoop64 StraightExecution
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase
open HermiteSVP.W6.AluFast HermiteSVP.W6.ExecFloat HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.MathElem HermiteSVP.W6.MathBase

/-! ## Section 5: Full Schnorr–Euchner DFS Execution (`w6_enum_dfs_at`) & Top-Level `w6_fp128_enum_at` -/

/-- Read-only prepared tables (`B[0..s-1]` and `M[i][j]` for `i < j < s`) present in memory. -/
def EnumTablesMem (u : State) (heap s_eff : Nat) (B_word : Nat → Word) (M_hi M_lo : Nat → Nat → Word) : Prop :=
  (∀ r < s_eff, u.getMem (w6BAddr heap r) = B_word r) ∧
  (∀ i j, i < j → j < s_eff → u.getMem (w6MuAddr heap i j 0) = M_lo i j ∧ u.getMem (w6MuAddr heap i j 1) = M_hi i j)

/-- Best-vector invariant maintained throughout the DFS tree. -/
def EnumBestInv (u : State) (heap s_eff : Nat) (B_word : Nat → Word) (M_hi M_lo : Nat → Nat → Word)
    (bestNorm : Nat) (found : Bool) (bestX : Nat → Int) : Prop :=
  bestNorm ≤ enumBestInit s_eff ∧
  u.getMem (w6Addr heap 104) = BitVec.ofNat 64 bestNorm ∧
  u.getMem (w6Addr heap 112) = (if found then 1#64 else 0#64) ∧
  (found = false → bestNorm = enumBestInit s_eff) ∧
  (found = true →
    bestNorm < enumBestInit s_eff ∧
    (∀ l < s_eff, readBestX128 u heap l = bestX l) ∧
    (∃ l < s_eff, bestX l ≠ 0) ∧
    (∃ fB : Nat → Nat, (∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo bestX r s_eff = some (fB r)) ∧
      (∑ r ∈ Finset.Ico 0 s_eff, fB r) = bestNorm))

theorem EnumBestInv.of_mem_eq {u1 u2 : State} {heap s_eff : Nat}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    {bestNorm : Nat} {found : Bool} {bestX : Nat → Int}
    (hmem : u2.mem = u1.mem)
    (h : EnumBestInv u1 heap s_eff B_word M_hi M_lo bestNorm found bestX) :
    EnumBestInv u2 heap s_eff B_word M_hi M_lo bestNorm found bestX := by
  rcases h with ⟨h1, h2, h3, h4, h5⟩
  refine ⟨h1, (enum_getMem_of_mem_eq hmem _).trans h2, (enum_getMem_of_mem_eq hmem _).trans h3, h4, fun hf => ?_⟩
  obtain ⟨a1, a2, a3, a4⟩ := h5 hf
  exact ⟨a1, fun l hl => by
    unfold readBestX128; rw [enum_getMem_of_mem_eq hmem, enum_getMem_of_mem_eq hmem]; exact a2 l hl, a3, a4⟩

/-- Offsets written by a DFS subtree rooted at level `kk`: `CTRL_BEST_NORM (104)`, `CTRL_FOUND (112)`,
`bestX[0..s-1]`, and per-level scratch arrays ONLY at indices `q ≤ kk`. -/
def EnumSubtreeWrites (s_eff kk : Nat) (off : Nat) : Prop :=
  off = 104 ∨ off = 112 ∨
  (∃ q w, q < s_eff ∧ w < 2 ∧ off = W6_BESTX_OFF + (q * 2 + w) * 8) ∨
  (∃ q, q ≤ kk ∧
    ((∃ w < 2, off = W6_X_OFF + (q * 2 + w) * 8) ∨
     (∃ w < 2, off = W6_CENTER_OFF + (q * 2 + w) * 8) ∨
     (∃ w < 2, off = W6_STEP_OFF + (q * 2 + w) * 8) ∨
     off = W6_DIR_OFF + q * 8 ∨
     off = W6_PARTIAL_OFF + q * 8))

/-- Upper-triangular ellipsoid membership matching `W6MathBase.enum_nodes_le_exp_of_log_bound` at depth `j`. -/
def EnumEllipsoid (s_eff : Nat) (b_sq : Nat → ℝ) (R2 : ℝ) (μ : Nat → Nat → ℝ) (j : Nat) (y : Fin (s_eff - j) → ℤ) : Prop :=
  ∑ i : Fin (s_eff - j),
    b_sq (j + i.1) * ((y i : ℝ) + ∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * (y l : ℝ) else 0) ^ 2 ≤
    (1 + enumEllipSlack s_eff) * R2

/-- Symmetry predicate: the highest nonzero coordinate of `y` (if any) is strictly positive (`y = 0` also allowed). -/
def EnumPosTop {m : Nat} (y : Fin m → ℤ) : Prop :=
  ∀ i : Fin m, (∀ l : Fin m, i < l → y l = 0) → 0 ≤ y i

/-- Tight per-depth step/cycle weights for `w6_enum_dfs_at` and `w6_fp128_enum_at`. -/
def enumDepthSteps (s_eff j : Nat) : Nat :=
  if j = 0 then 1400 else 43 * (s_eff - j) + 320

private theorem enumDepthSteps_le_cycles (s_eff j : Nat) : enumDepthSteps s_eff j ≤ enumDepthCycles s_eff j := by
  unfold enumDepthSteps enumDepthCycles; split_ifs <;> omega

private theorem enumEllipsoid_neg {s_eff j : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {y : Fin (s_eff - j) → ℤ} (h : EnumEllipsoid s_eff b_sq R2 μ j y) :
    EnumEllipsoid s_eff b_sq R2 μ j (-y) := by
  unfold EnumEllipsoid at h ⊢
  have heq : ∀ i : Fin (s_eff - j),
      (((-y) i : ℝ) + ∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * ((-y) l : ℝ) else 0) ^ 2 =
      ((y i : ℝ) + ∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * (y l : ℝ) else 0) ^ 2 := by
    intro i
    have hsum : (∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * ((-y) l : ℝ) else 0) =
        -(∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * (y l : ℝ) else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> simp
    rw [hsum]; simp only [Pi.neg_apply, Int.cast_neg]
    rw [← neg_add, neg_sq]
  simpa only [heq] using h

private theorem enum_pos_top_card_le {s_eff j N_max : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    (hN : ∀ T : Finset (Fin (s_eff - j) → ℤ), (∀ y ∈ T, EnumEllipsoid s_eff b_sq R2 μ j y) → T.card ≤ N_max)
    (T : Finset (Fin (s_eff - j) → ℤ))
    (hT : ∀ y ∈ T, EnumEllipsoid s_eff b_sq R2 μ j y ∧ EnumPosTop y) :
    T.card ≤ N_max / 2 + 1 := by
  let Tnz := T.erase 0
  let Tneg := Tnz.image (fun y => -y)
  have hdisj : Disjoint Tnz Tneg := by
    rw [Finset.disjoint_left]
    intro y hy hyn
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hyn
    have hy_ne0 : y ≠ 0 := (Finset.mem_erase.mp hy).1
    have hex : ∃ i : Fin (s_eff - j), y i ≠ 0 := by
      by_contra hall; push Not at hall; exact hy_ne0 (funext hall)
    let S : Finset (Fin (s_eff - j)) := Finset.univ.filter (fun i => y i ≠ 0)
    have hSne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hex; exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let imax := S.max' hSne
    have himax_ne : y imax ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
    have hgt_zero : ∀ l : Fin (s_eff - j), imax < l → y l = 0 := by
      intro l hl; by_contra hne
      have hmem : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ l, hne⟩
      exact absurd (Finset.le_max' S l hmem) (not_le.mpr hl)
    have hy_ge : 0 ≤ y imax := (hT y (Finset.mem_of_mem_erase hy)).2 imax hgt_zero
    have hz_ge : 0 ≤ z imax := (hT z (Finset.mem_of_mem_erase hz)).2 imax fun l hl => by
      have h1 := congrFun hzy l; simp only [Pi.neg_apply] at h1; have h2 := hgt_zero l hl; omega
    have hneg_i : -z imax = y imax := congrFun hzy imax
    omega
  have hneg_card : Tneg.card = Tnz.card := Finset.card_image_of_injective Tnz neg_injective
  have h0_not_nz : (0 : Fin (s_eff - j) → ℤ) ∉ Tnz := Finset.notMem_erase 0 T
  have h0_not_neg : (0 : Fin (s_eff - j) → ℤ) ∉ Tneg := by
    intro h0; obtain ⟨z, hz, hzeq⟩ := Finset.mem_image.mp h0
    have hz0 : z = 0 := by have := neg_eq_zero.mp hzeq; exact this
    exact (Finset.mem_erase.mp hz).1 hz0
  have hU_ell : ∀ w ∈ Tnz ∪ Tneg, EnumEllipsoid s_eff b_sq R2 μ j w := by
    intro w hw; rcases Finset.mem_union.mp hw with h | h
    · exact (hT w (Finset.mem_of_mem_erase h)).1
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp h
      exact enumEllipsoid_neg (hT z (Finset.mem_of_mem_erase hz)).1
  by_cases h0 : (0 : Fin (s_eff - j) → ℤ) ∈ T
  · have hcard_tot := hN (insert 0 (Tnz ∪ Tneg)) fun w hw => by
      rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (hT 0 h0).1
      · exact hU_ell w hw'
    have h0_not_u : (0 : Fin (s_eff - j) → ℤ) ∉ Tnz ∪ Tneg := by
      rw [Finset.mem_union]; exact not_or.mpr ⟨h0_not_nz, h0_not_neg⟩
    rw [Finset.card_insert_of_notMem h0_not_u, Finset.card_union_of_disjoint hdisj, hneg_card] at hcard_tot
    have hTe : Tnz.card + 1 = T.card := by
      have hce : Tnz.card = T.card - 1 := Finset.card_erase_of_mem h0
      have hpos : 0 < T.card := Finset.card_pos.mpr ⟨0, h0⟩
      omega
    omega
  · have hTnz_eq : Tnz = T := Finset.erase_eq_of_notMem h0
    have hcard_tot := hN (Tnz ∪ Tneg) hU_ell
    rw [Finset.card_union_of_disjoint hdisj, hneg_card, hTnz_eq] at hcard_tot
    omega

private theorem sum_range_succ_twice (n : Nat) : 2 * ∑ r ∈ Finset.range n, (r + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, Nat.mul_add, ih]; ring

private theorem sum_enumDepthSteps_le (s_eff : Nat) (hs1 : 1 ≤ s_eff) :
    ∑ j : Fin s_eff, enumDepthSteps s_eff j.1 ≤ 22 * s_eff * s_eff + 350 * s_eff + 1400 := by
  cases s_eff with
  | zero => omega
  | succ s' =>
    rw [Fin.sum_univ_succ]
    have h0 : enumDepthSteps (s' + 1) (0 : Fin (s' + 1)).1 = 1400 := rfl
    rw [h0]
    have hrest : ∑ i : Fin s', enumDepthSteps (s' + 1) i.succ.1 =
        ∑ i : Fin s', (43 * (s' - i.1) + 320) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold enumDepthSteps; simp only [Fin.val_succ]; rw [if_neg (by omega), show s' + 1 - (i.1 + 1) = s' - i.1 by omega]
    rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hbij : ∑ i : Fin s', (s' - i.1) = ∑ r ∈ Finset.range s', (r + 1) := by
      refine Finset.sum_bij (fun i _ => s' - 1 - i.1) (fun i _ => Finset.mem_range.mpr (by have := i.isLt; omega))
        (fun i1 _ i2 _ h => by ext; have := i1.isLt; have := i2.isLt; omega)
        (fun r hr => ⟨⟨s' - 1 - r, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_univ _, by simp only [Fin.val_mk]; have := Finset.mem_range.mp hr; omega⟩)
        (fun i _ => by have := i.isLt; omega)
    rw [hbij]
    have htw := sum_range_succ_twice s'
    have hmul : 43 * ∑ r ∈ Finset.range s', (r + 1) ≤ 22 * (s' + 1) * (s' + 1) := by
      have : 2 * (43 * ∑ r ∈ Finset.range s', (r + 1)) = 43 * (s' * (s' + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 43, Nat.mul_assoc, htw]
      nlinarith
    nlinarith

private theorem sum_enumDepthCycles_le (s_eff : Nat) (hs1 : 1 ≤ s_eff) :
    ∑ j : Fin s_eff, enumDepthCycles s_eff j.1 ≤ 25 * s_eff * s_eff + 350 * s_eff + 1500 := by
  cases s_eff with
  | zero => omega
  | succ s' =>
    rw [Fin.sum_univ_succ]
    have h0 : enumDepthCycles (s' + 1) (0 : Fin (s' + 1)).1 = 1500 := rfl
    rw [h0]
    have hrest : ∑ i : Fin s', enumDepthCycles (s' + 1) i.succ.1 =
        ∑ i : Fin s', (50 * (s' - i.1) + 350) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold enumDepthCycles; simp only [Fin.val_succ]; rw [if_neg (by omega), show s' + 1 - (i.1 + 1) = s' - i.1 by omega]
    rw [hrest, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    have hbij : ∑ i : Fin s', (s' - i.1) = ∑ r ∈ Finset.range s', (r + 1) := by
      refine Finset.sum_bij (fun i _ => s' - 1 - i.1) (fun i _ => Finset.mem_range.mpr (by have := i.isLt; omega))
        (fun i1 _ i2 _ h => by ext; have := i1.isLt; have := i2.isLt; omega)
        (fun r hr => ⟨⟨s' - 1 - r, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_univ _, by simp only [Fin.val_mk]; have := Finset.mem_range.mp hr; omega⟩)
        (fun i _ => by have := i.isLt; omega)
    rw [hbij]
    have htw := sum_range_succ_twice s'
    have hmul : 50 * ∑ r ∈ Finset.range s', (r + 1) = 25 * (s' * (s' + 1)) := by
      have : 2 * (50 * ∑ r ∈ Finset.range s', (r + 1)) = 50 * (s' * (s' + 1)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 50, Nat.mul_assoc, htw]
      omega
    nlinarith

private theorem enumSubtreeWrites_mono {s_eff k1 k2 off : Nat} (hk : k1 ≤ k2)
    (h : EnumSubtreeWrites s_eff k1 off) : EnumSubtreeWrites s_eff k2 off := by
  rcases h with rfl | rfl | hbx | ⟨q, hq, hrest⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl hbx))
  · exact Or.inr (Or.inr (Or.inr ⟨q, le_trans hq hk, hrest⟩))

private theorem enumSubtreeWrites_subset_enumWrites {s_eff kk off : Nat} (hs160 : s_eff ≤ 180) (hkk : kk < s_eff)
    (h : EnumSubtreeWrites s_eff kk off) : EnumWrites off := by
  have hX : W6_X_OFF = 602288 := rfl; have hBX : W6_BESTX_OFF = 605360 := rfl
  have hC : W6_CENTER_OFF = 608432 := rfl; have hS : W6_STEP_OFF = 611504 := rfl
  have hD : W6_DIR_OFF = 614576 := rfl; have hP : W6_PARTIAL_OFF = 616112 := rfl
  have hE : W6_EUCLID_OFF = 617656 := rfl
  rcases h with rfl | rfl | ⟨q, w, hq, hw, rfl⟩ | ⟨q, hq, hrest⟩
  · exact Or.inl (by simp)
  · exact Or.inl (by simp)
  · exact Or.inr (by omega)
  · rcases hrest with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | rfl | rfl <;> exact Or.inr (by omega)

private theorem enumSubtreeWrites_preserves_tables {heap s_eff kk : Nat} {u v : State}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (hs160 : s_eff ≤ 180) (hkk : kk < s_eff) (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64)
    (hfw : W6OnlyWrites heap u v (EnumSubtreeWrites s_eff kk))
    (htab : EnumTablesMem u heap s_eff B_word M_hi M_lo) :
    EnumTablesMem v heap s_eff B_word M_hi M_lo := by
  have hhev := w6_extra_bytes_val
  have hB : W6_B_OFF = 10928 := rfl; have hM : W6_MU_OFF = 12464 := rfl
  have hX : W6_X_OFF = 602288 := rfl; have hBX : W6_BESTX_OFF = 605360 := rfl
  have hC : W6_CENTER_OFF = 608432 := rfl; have hS : W6_STEP_OFF = 611504 := rfl
  have hD : W6_DIR_OFF = 614576 := rfl; have hP : W6_PARTIAL_OFF = 616112 := rfl
  have hnot_ltX : ∀ off, 112 < off → off < W6_X_OFF → ¬ EnumSubtreeWrites s_eff kk off := fun off h1 h2 h => by
    rcases h with rfl | rfl | ⟨q, w, hq, hw, rfl⟩ | ⟨q, hq, hrest⟩
    · omega
    · omega
    · omega
    · rcases hrest with ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩ | rfl | rfl <;> omega
  refine ⟨fun r hr => ?_, fun i j hij hj => ⟨?_, ?_⟩⟩
  · unfold w6BAddr; rw [hfw.read_w6 (off := W6_B_OFF + r * 8) (by omega) (by omega) (hnot_ltX _ (by omega) (by omega)) hsp]; exact htab.1 r hr
  · unfold w6MuAddr; rw [hfw.read_w6 (off := W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) (by omega) (by omega) (hnot_ltX _ (by omega) (by omega)) hsp]; exact (htab.2 i j hij hj).1
  · unfold w6MuAddr; rw [hfw.read_w6 (off := W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) (by omega) (by omega) (hnot_ltX _ (by omega) (by omega)) hsp]; exact (htab.2 i j hij hj).2

private theorem enumSubtreeWrites_ne_gt {s_eff kk : Nat} (hs160 : s_eff ≤ 180) (hkk : kk < s_eff) :
    (∀ q w, kk < q → q < s_eff → w < 2 → ¬ EnumSubtreeWrites s_eff kk (W6_X_OFF + (q * 2 + w) * 8)) ∧
    (∀ q w, kk < q → q < s_eff → w < 2 → ¬ EnumSubtreeWrites s_eff kk (W6_CENTER_OFF + (q * 2 + w) * 8)) ∧
    (∀ q w, kk < q → q < s_eff → w < 2 → ¬ EnumSubtreeWrites s_eff kk (W6_STEP_OFF + (q * 2 + w) * 8)) ∧
    (∀ q, kk < q → q < s_eff → ¬ EnumSubtreeWrites s_eff kk (W6_DIR_OFF + q * 8)) ∧
    (∀ q, kk < q → q ≤ s_eff → ¬ EnumSubtreeWrites s_eff kk (W6_PARTIAL_OFF + q * 8)) := by
  have hX : W6_X_OFF = 602288 := rfl; have hBX : W6_BESTX_OFF = 605360 := rfl
  have hC : W6_CENTER_OFF = 608432 := rfl; have hS : W6_STEP_OFF = 611504 := rfl
  have hD : W6_DIR_OFF = 614576 := rfl; have hP : W6_PARTIAL_OFF = 616112 := rfl
  refine ⟨fun q w hq1 hq2 hw h => ?_, fun q w hq1 hq2 hw h => ?_, fun q w hq1 hq2 hw h => ?_,
    fun q hq1 hq2 h => ?_, fun q hq1 hq2 h => ?_⟩ <;>
  · rcases h with h1 | h1 | ⟨q', w', h1, h2, h3⟩ | ⟨q', h1, hrest⟩
    · omega
    · omega
    · omega
    · rcases hrest with ⟨w', h2, h3⟩ | ⟨w', h2, h3⟩ | ⟨w', h2, h3⟩ | h3 | h3 <;> omega

private theorem enumLevelQ56Term_congr_suffix {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    {x y : Nat → Int} {r s_eff : Nat} (hrs : r < s_eff) (hagree : ∀ l, r ≤ l → l < s_eff → x l = y l) :
    enumLevelQ56Term B_word M_hi M_lo x r s_eff = enumLevelQ56Term B_word M_hi M_lo y r s_eff := by
  have hdot : enumDotAcc M_hi M_lo x r s_eff = enumDotAcc M_hi M_lo y r s_eff := by
    unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_Ico.mp hj; rw [hagree j (by omega) this.2]
  unfold enumLevelQ56Term; dsimp only; rw [hdot, hagree r le_rfl hrs]

private theorem enum_x0_abs_lt_2p124 {acc : Int} (hacc : |acc| < 2 ^ 185) :
    |((-acc + 2 ^ 61) / (2 ^ 62 : Int))| < 2 ^ 124 := by
  set c : Int := -acc
  have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
  have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by decide : (2 ^ 62 : Int) ≠ 0)
  have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by decide : (0 : Int) < 2 ^ 62)
  have h185 : (2 ^ 185 : Int) + 2 ^ 61 < (2 ^ 62 : Int) * (2 ^ 124 : Int) := by decide
  have hc_bd := abs_lt.mp hacc
  have hc1 : -(2 ^ 185 : Int) < c ∧ c < 2 ^ 185 := by dsimp only [c]; omega
  rw [abs_lt]; constructor
  · by_contra h; push Not at h
    have hm : (2 ^ 62 : Int) * ((c + 2 ^ 61) / (2 ^ 62 : Int)) ≤ (2 ^ 62 : Int) * -(2 ^ 124 : Int) :=
      Int.mul_le_mul_of_nonneg_left h (by decide)
    omega
  · by_contra h; push Not at h
    have hm : (2 ^ 62 : Int) * (2 ^ 124 : Int) ≤ (2 ^ 62 : Int) * ((c + 2 ^ 61) / (2 ^ 62 : Int)) :=
      Int.mul_le_mul_of_nonneg_left h (by decide)
    omega

private theorem enumEllipsoid_of_q56 {s_eff j : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s_eff b_sq R2 μ B_word M_hi M_lo) (hj : j ≤ s_eff)
    {x : Nat → Int} {f : Nat → Nat}
    (hf : ∀ r, j ≤ r → r < s_eff → enumLevelQ56Term B_word M_hi M_lo x r s_eff = some (f r))
    (hsum : (∑ r ∈ Finset.Ico j s_eff, f r) < enumBestInit s_eff) :
    EnumEllipsoid s_eff b_sq R2 μ j (fun i : Fin (s_eff - j) => x (j + i.1)) := by
  have ⟨_, herr⟩ := enum_true_le_of_q56 ht j hj hf hsum
  have hsum_r : ∑ r ∈ Finset.Ico j s_eff, (f r : ℝ) / (2 : ℝ) ^ (56 : Int) ≤
      1 + enumInitSlack s_eff := by
    rw [← Finset.sum_div, div_le_iff₀ (two_zpow_pos 56)]
    have hnat : ((∑ r ∈ Finset.Ico j s_eff, f r : Nat) : ℝ) ≤ (enumBestInit s_eff : ℝ) :=
      (Nat.cast_le (α := ℝ)).mpr hsum.le
    rw [Nat.cast_sum] at hnat
    exact hnat.trans_eq (enumBestInit_eq_mul_56 s_eff).symm
  have htp_le : enumTruePartial b_sq R2 μ x j s_eff ≤ 1 + enumEllipSlack s_eff := by
    have h1 := (abs_le.mp herr).1
    have h2 : enumTruePartial b_sq R2 μ x j s_eff ≤
        (∑ r ∈ Finset.Ico j s_eff, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) + enumErrBound s_eff := by
      linarith only [h1]
    calc enumTruePartial b_sq R2 μ x j s_eff
        ≤ (∑ r ∈ Finset.Ico j s_eff, (f r : ℝ) / (2 : ℝ) ^ (56 : Int)) + enumErrBound s_eff := h2
      _ ≤ (1 + enumInitSlack s_eff) + enumErrBound s_eff := add_le_add hsum_r le_rfl
      _ = 1 + (enumInitSlack s_eff + enumErrBound s_eff) := add_assoc _ _ _
      _ ≤ 1 + enumEllipSlack s_eff := add_le_add le_rfl (enumInitSlack_add_err_le_ellip s_eff)
  have hmul := mul_le_mul_of_nonneg_right htp_le ht.hR2_pos.le
  unfold enumTruePartial at hmul
  rw [Finset.sum_mul] at hmul
  have hrew : ∑ r ∈ Finset.Ico j s_eff, (b_sq r / R2) * (enumTrueResidual μ x r s_eff) ^ 2 * R2 =
      ∑ i : Fin (s_eff - j), b_sq (j + i.1) *
        ((x (j + i.1) : ℝ) + ∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * (x (j + l.1) : ℝ) else 0) ^ 2 := by
    refine (Finset.sum_bij (fun r hr => (⟨r - j, by have := Finset.mem_Ico.mp hr; omega⟩ : Fin (s_eff - j)))
      (fun _ _ => Finset.mem_univ _)
      (fun r1 hr1 r2 hr2 h => by have := Finset.mem_Ico.mp hr1; have := Finset.mem_Ico.mp hr2; have := congrArg Fin.val h; dsimp at this; omega)
      (fun i _ => ⟨j + i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩) ?_)
    intro r hr
    have ⟨hjr, hrs⟩ := Finset.mem_Ico.mp hr
    have hjk : j + (r - j) = r := by omega
    rw [hjk, show b_sq r / R2 * (enumTrueResidual μ x r s_eff) ^ 2 * R2 = b_sq r * (enumTrueResidual μ x r s_eff) ^ 2 by field_simp [ht.hR2_pos.ne']]
    congr 2; unfold enumTrueResidual; congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun l hl => (⟨l - j, by have := Finset.mem_Ico.mp hl; omega⟩ : Fin (s_eff - j)))
      (fun l hl => by
        have := Finset.mem_Ico.mp hl
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; change r - j < l - j; omega)
      (fun l1 hl1 l2 hl2 h => by have := Finset.mem_Ico.mp hl1; have := Finset.mem_Ico.mp hl2; have := congrArg Fin.val h; dsimp at this; omega)
      (fun l hl => by
        have hlt := (Finset.mem_filter.mp hl).2
        have hlt' : r - j < l.1 := hlt
        exact ⟨j + l.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by ext; dsimp; omega⟩)
      (fun l hl => by have := Finset.mem_Ico.mp hl; rw [show j + (l - j) = l by omega])
  unfold EnumEllipsoid; rwa [← hrew]

private theorem enum_sym_neg_exists {s_eff : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {v : Nat → Int} (hnz : ∃ j < s_eff, v j ≠ 0) :
    ∃ y : Nat → Int,
      (∃ j < s_eff, y j ≠ 0) ∧
      (∀ j < s_eff, (∀ l, j < l → l < s_eff → y l = 0) → 0 ≤ y j) ∧
      enumTruePartial b_sq R2 μ y 0 s_eff = enumTruePartial b_sq R2 μ v 0 s_eff := by
  let S : Finset Nat := (Finset.range s_eff).filter (fun j => v j ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨j, hj, hvnz⟩ := hnz
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj, hvnz⟩⟩
  let top := S.max' hSne
  have htop_mem : top ∈ S := Finset.max'_mem S hSne
  have htop_lt : top < s_eff := Finset.mem_range.mp (Finset.mem_filter.mp htop_mem).1
  have htop_nz : v top ≠ 0 := (Finset.mem_filter.mp htop_mem).2
  have htop_max : ∀ l, top < l → l < s_eff → v l = 0 := fun l htl hls => by
    by_contra hne
    have hm : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hls, hne⟩
    have := Finset.le_max' S l hm; omega
  let sgn : Int := if 0 < v top then 1 else -1
  let y : Nat → Int := fun j => sgn * v j
  refine ⟨y, ⟨top, htop_lt, by dsimp only [y, sgn]; split_ifs <;> omega⟩, ?_, ?_⟩
  · intro j hjs hall
    by_cases hgt : top < j
    · rw [show y j = 0 by dsimp only [y]; rw [htop_max j hgt hjs]; ring]
    · by_cases heq : j = top
      · subst heq; dsimp only [y, sgn]; split_ifs <;> omega
      · exfalso
        have hy0 := hall top (by omega) htop_lt
        dsimp only [y, sgn] at hy0; split_ifs at hy0 <;> omega
  · unfold enumTruePartial
    refine Finset.sum_congr rfl fun r _ => ?_
    congr 1
    unfold enumTrueResidual
    have hmul : (y r : ℝ) + ∑ j ∈ Finset.Ico (r + 1) s_eff, μ j r * (y j : ℝ) =
        (sgn : ℝ) * ((v r : ℝ) + ∑ j ∈ Finset.Ico (r + 1) s_eff, μ j r * (v j : ℝ)) := by
      dsimp only [y]; rw [mul_add, Finset.mul_sum, Int.cast_mul]
      congr 1; refine Finset.sum_congr rfl fun j _ => by rw [Int.cast_mul]; ring
    rw [hmul, mul_pow]
    have hsq1 : ((sgn : ℝ)) ^ 2 = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
    rw [hsq1, one_mul]

private theorem delta_ge_2p18_of_ge {k t : Nat} {dir : Int} (hdir : dir = 1 ∨ dir = -1) (hge : 2 ^ 19 + 1 ≤ t) :
    (2 ^ 18 + 1 : Int) ≤ |symDelta k t| ∧ (2 ^ 18 + 1 : Int) ≤ |zigzagDelta dir t| := by
  constructor
  · unfold symDelta; split_ifs <;> rw [abs_of_nonneg (by omega)] <;> omega
  · cases t with
    | zero => omega
    | succ m =>
      simp only [zigzagDelta]
      split_ifs <;> rcases hdir with rfl | rfl <;>
        (try rw [abs_of_nonneg (by omega)]) <;> (try rw [abs_of_nonpos (by omega)]) <;> omega

private theorem delta_le_2p20_of_le {k t : Nat} {dir : Int} (hdir : dir = 1 ∨ dir = -1) (hle : t ≤ 2 ^ 19 + 1) :
    |symDelta k t| ≤ 2 ^ 20 ∧ |zigzagDelta dir t| ≤ 2 ^ 20 := by
  constructor
  · unfold symDelta; split_ifs <;> rw [abs_of_nonneg (by omega)] <;> omega
  · cases t with
    | zero => simp [zigzagDelta]
    | succ m =>
      simp only [zigzagDelta]
      split_ifs <;> rcases hdir with rfl | rfl <;>
        (try rw [abs_of_nonneg (by omega)]) <;> (try rw [abs_of_nonpos (by omega)]) <;> omega

private theorem t_lt_2p60_of_delta_lt_2p18 {k t : Nat} {dir : Int} (hdir : dir = 1 ∨ dir = -1) :
    (-(2 ^ 18 : Int) ≤ symDelta k t ∧ symDelta k t < 2 ^ 18 → t < 2 ^ 60) ∧
    (-(2 ^ 18 : Int) ≤ zigzagDelta dir t ∧ zigzagDelta dir t < 2 ^ 18 → t < 2 ^ 60) := by
  constructor
  · intro h; unfold symDelta at h; split_ifs at h <;> omega
  · intro h; cases t with
    | zero => decide
    | succ m =>
      simp only [zigzagDelta] at h
      split_ifs at h <;> rcases hdir with rfl | rfl <;> omega

private theorem enumQ56Term_some_lt58 {fc zd Bk : Word} {term : Nat}
    (h : enumQ56Term fc zd Bk = some term) : term < 2 ^ 58 := by
  unfold enumQ56Term at h; dsimp only at h
  by_cases h1 : zd ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ zd.toInt ∧ zd.toInt < 2 ^ 18)
  · rw [if_pos h1] at h; cases h
  · rw [if_neg h1] at h
    by_cases h2 : enumQ56RawTerm fc zd Bk < 2 ^ 58
    · rw [if_pos h2] at h; injection h with heq; subst heq; exact h2
    · rw [if_neg h2] at h; cases h

private theorem enumQ56Term_some_zd_in {fc Bk : Word} {d : Int} {term : Nat}
    (hbd : |d| ≤ 2 ^ 20) (h : enumQ56Term fc (BitVec.ofInt 64 d) Bk = some term) :
    -(2 ^ 18 : Int) ≤ d ∧ d < 2 ^ 18 := by
  have hti : (BitVec.ofInt 64 d).toInt = d := by
    rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by have := abs_le.mp hbd; omega) (by have := abs_le.mp hbd; omega)
  unfold enumQ56Term at h; dsimp only at h
  by_cases h1 : BitVec.ofInt 64 d ≠ 0#64 ∧ ¬ (-(2 ^ 18 : Int) ≤ (BitVec.ofInt 64 d).toInt ∧ (BitVec.ofInt 64 d).toInt < 2 ^ 18)
  · rw [if_pos h1] at h; cases h
  · by_cases h0 : BitVec.ofInt 64 d = 0#64
    · rw [h0] at hti; simp at hti; omega
    · rw [not_and_or, not_not, not_not] at h1
      rcases h1 with ha | hb
      · exact absurd ha h0
      · rw [hti] at hb; exact hb

/-- Recursive Schnorr–Euchner DFS theorem over level `kk < s_eff`:
starts at `enum_enter` (`4384`) and exits at `enum_prune` (`4602`) with `x21 = kk`, `x23 = last_nz`,
proving soundness, completeness, `W6OnlyWrites`, and exact visited-node Finset accounting! -/
private theorem w6_enum_dfs_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s_eff : Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s_eff b_sq R2 μ B_word M_hi M_lo) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∀ (kk : Nat), kk < s_eff →
    ∀ (u : State) (x_suf : Nat → Int) (f_suf : Nat → Nat)
      (last_nz bestNorm : Nat) (found : Bool) (bestX : Nat → Int),
      u.pc = pcAt 4384 →
      u.getReg .x20 = BitVec.ofNat 64 s_eff →
      u.getReg .x21 = BitVec.ofNat 64 kk →
      u.getReg .x22 = BitVec.ofNat 64 bestNorm →
      u.getReg .x23 = BitVec.ofNat 64 last_nz →
      u.getReg .x24 = w6Addr heap W6_X_OFF →
      u.getReg .x25 = w6Addr heap W6_B_OFF →
      u.getReg .x26 = w6Addr heap W6_PARTIAL_OFF →
      u.getReg .x27 = w6Addr heap W6_MU_OFF →
      u.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
      kk < last_nz → last_nz ≤ s_eff →
      (last_nz = s_eff ↔ ∀ j, kk + 1 ≤ j → j < s_eff → x_suf j = 0) →
      EnumPosTop (fun i : Fin (s_eff - (kk + 1)) => x_suf (kk + 1 + i.1)) →
      EnumTablesMem u heap s_eff B_word M_hi M_lo →
      EnumBestInv u heap s_eff B_word M_hi M_lo bestNorm found bestX →
      (∀ l, kk + 1 ≤ l → l < s_eff → readX128 u heap l = x_suf l) →
      (∀ r, kk + 1 ≤ r → r < s_eff → enumLevelQ56Term B_word M_hi M_lo x_suf r s_eff = some (f_suf r)) →
      u.getMem (w6PartialAddr heap (kk + 1)) = BitVec.ofNat 64 (∑ r ∈ Finset.Ico (kk + 1) s_eff, f_suf r) →
      (∑ r ∈ Finset.Ico (kk + 1) s_eff, f_suf r) < enumBestInit s_eff →
      ∃ (t : State) (st cy bestNorm' : Nat) (found' : Bool) (bestX' : Nat → Int)
        (V : ∀ j, j ≤ kk → Finset (Fin (s_eff - j) → ℤ)),
        Cps (w6Image cfg) regs u t st cy ∧
        t.pc = pcAt 4602 ∧
        t.getReg .x21 = BitVec.ofNat 64 kk ∧
        t.getReg .x22 = BitVec.ofNat 64 bestNorm' ∧
        t.getReg .x23 = BitVec.ofNat 64 last_nz ∧
        (∀ r, r = .x20 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = u.getReg r) ∧
        W6OnlyWrites heap u t (EnumSubtreeWrites s_eff kk) ∧
        bestNorm' ≤ bestNorm ∧
        (found = true → found' = true) ∧
        EnumBestInv t heap s_eff B_word M_hi M_lo bestNorm' found' bestX' ∧
        (∀ (y : Nat → Int) (fy : Nat → Nat),
          (∀ j, kk + 1 ≤ j → j < s_eff → y j = x_suf j) →
          (∃ j < s_eff, y j ≠ 0) →
          (last_nz = s_eff → ∀ j ≤ kk, (∀ l, j < l → l ≤ kk → y l = 0) → 0 ≤ y j) →
          (∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo y r s_eff = some (fy r)) →
          bestNorm' ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r) ∧
        (∀ j (hj : j ≤ kk), ∀ y ∈ V j hj,
          (∀ i : Fin (s_eff - j), kk + 1 ≤ j + i.1 → y i = x_suf (j + i.1)) ∧
          EnumEllipsoid s_eff b_sq R2 μ j y ∧
          EnumPosTop y) ∧
        st ≤ 43 * (s_eff - (kk + 1)) + 190 + ∑ j : Fin (kk + 1), enumDepthSteps s_eff j.1 * (V j.1 (by omega)).card ∧
        cy ≤ 50 * (s_eff - (kk + 1)) + 200 + ∑ j : Fin (kk + 1), enumDepthCycles s_eff j.1 * (V j.1 (by omega)).card := by
  intro heap regs kk
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2.1
  have hhev := w6_extra_bytes_val
  have hX_off : W6_X_OFF = 602288 := rfl; have hBX_off : W6_BESTX_OFF = 605360 := rfl
  have hC_off : W6_CENTER_OFF = 608432 := rfl; have hS_off : W6_STEP_OFF = 611504 := rfl
  have hD_off : W6_DIR_OFF = 614576 := rfl; have hP_off : W6_PARTIAL_OFF = 616112 := rfl
  have hs146 := ht.hs155; have hs160 : s_eff ≤ 180 := by omega
  induction kk with
  | zero =>
    intro h0lt u x_suf f_suf last_nz bestNorm found bestX hupc hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
      hlnz_gt hlnz_le hlnz_iff hsuf_pos htab hbest hxsuf hfsuf hpar_m hpar_lt
    set partialHi : Nat := ∑ r ∈ Finset.Ico 1 s_eff, f_suf r
    have htp := (enum_true_le_of_q56 ht 1 (by omega) hfsuf hpar_lt).1
    have hacc_bd : |enumDotAcc M_hi M_lo x_suf 0 s_eff| < 2 ^ 185 :=
      ((enum_center_err_of_true_le_2 ht (by omega) htp).2 0 h0lt (by omega)).1
    -- Enter level 0 (`4384 → 4501`)
    obtain ⟨v0, stE, cyE, cEnt, hv0_pc, hv0_keep, hv0_8, hv0_16, hfwE, hv0_cen, hv0_s0, hv0_s1, hv0_dir, hv0_x0, hstE, hcyE⟩ :=
      w6_enum_enter_at hs hkp hp 0 last_nz s_eff h0lt hlnz_le hs160 x_suf M_hi M_lo hacc_bd u
        hupc hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hxsuf (fun l hl1 hl2 => htab.2 0 l (by omega) hl2)
    set c : Int := -enumDotAcc M_hi M_lo x_suf 0 s_eff
    set x0 : Int := (c + 2 ^ 61) / (2 ^ 62 : Int)
    set fc : Int := c - x0 * (2 ^ 62 : Int)
    set init_dir : Int := if 0 = 0 ∧ last_nz = s_eff then 1 else if 0 ≤ fc then 1 else -1
    let delta : Nat → Int := fun t => if last_nz = s_eff then symDelta 0 t else zigzagDelta init_dir t
    have hdir_1 : init_dir = 1 ∨ init_dir = -1 := by dsimp only [init_dir]; split_ifs <;> simp
    have hx0_abs : |x0| < 2 ^ 124 := enum_x0_abs_lt_2p124 hacc_bd
    have hfc_range : -(2 ^ 61 : Int) ≤ fc ∧ fc < 2 ^ 61 := by
      have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
      have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by decide : (2 ^ 62 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by decide : (0 : Int) < 2 ^ 62)
      dsimp only [fc, x0]; omega
    have hfc_toInt : (BitVec.ofInt 64 fc).toInt = fc := by
      rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by omega) (by omega)
    have hdelta0 : delta 0 = (if 0 = 0 ∧ last_nz = s_eff then 1 else 0) := by
      dsimp only [delta]; by_cases h : last_nz = s_eff <;> simp [symDelta, zigzagDelta, h]
    have hdelta_inj : ∀ t1 t2, delta t1 = delta t2 → t1 = t2 := fun t1 t2 h => by
      dsimp only [delta] at h; split_ifs at h
      · exact symDelta_inj 0 h
      · exact zigzagDelta_inj hdir_1 h
    have hsym_zero : last_nz = s_eff → c = 0 ∧ x0 = 0 ∧ fc = 0 := fun hsym => by
      have hacc0 : enumDotAcc M_hi M_lo x_suf 0 s_eff = 0 := by
        unfold enumDotAcc; refine Finset.sum_eq_zero fun j hj => ?_
        have := Finset.mem_Ico.mp hj; rw [hlnz_iff.mp hsym j this.1 this.2]; simp
      dsimp only [c, x0, fc]; rw [hacc0]; decide
    have hmono : ∀ t1 t2, t1 ≤ t2 → t2 < 2 ^ 60 →
        match enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta t1)) (B_word 0),
              enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta t2)) (B_word 0) with
        | none, none => True | none, some _ => False | some _, none => True | some v1, some v2 => v1 ≤ v2 := by
      intro t1 t2 hle ht2
      have hexp := ht.exp_range h0lt
      by_cases hsym : last_nz = s_eff
      · have ⟨_, _, hfc0⟩ := hsym_zero hsym
        simp only [delta, hsym, ↓reduceIte, hfc0]
        have h0bv : BitVec.ofInt 64 0 = 0#64 := rfl; rw [h0bv]
        exact enumQ56Term_mono_sym (B_word 0) 0 (ht.hB_ne 0 h0lt) hexp.1 hexp.2 t1 t2 hle ht2
      · have hdir_fc : init_dir = if 0 ≤ (BitVec.ofInt 64 fc).toInt then 1 else -1 := by
          dsimp only [init_dir]; rw [if_neg (fun h => hsym h.2), hfc_toInt]
        simp only [delta, hsym, ↓reduceIte, hdir_fc]
        exact enumQ56Term_mono_zigzag (BitVec.ofInt 64 fc) (B_word 0) (ht.hB_ne 0 h0lt) (ht.hB_m 0 h0lt) hexp.1 hexp.2 (by rw [hfc_toInt]; omega) (by rw [hfc_toInt]; omega) t1 t2 hle ht2
    have hfwE_sub : W6OnlyWrites heap u v0 (EnumSubtreeWrites s_eff 0) :=
      hfwE.mono fun off h => Or.inr (Or.inr (Or.inr ⟨0, le_rfl, by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inl h⟩))
    -- Horizontal loop at `kk = 0` (`fuel + step_idx = 2^19 + 1`)
    have hhoriz : ∀ (fuel step_idx : Nat), step_idx + fuel = 2 ^ 19 + 1 →
        ∀ (v : State) (bn : Nat) (fd : Bool) (bX : Nat → Int),
          v.pc = pcAt 4501 →
          v.getReg .x20 = BitVec.ofNat 64 s_eff →
          v.getReg .x21 = BitVec.ofNat 64 0 →
          v.getReg .x22 = BitVec.ofNat 64 bn →
          v.getReg .x23 = BitVec.ofNat 64 last_nz →
          v.getReg .x24 = w6Addr heap W6_X_OFF →
          v.getReg .x25 = w6Addr heap W6_B_OFF →
          v.getReg .x26 = w6Addr heap W6_PARTIAL_OFF →
          v.getReg .x27 = w6Addr heap W6_MU_OFF →
          v.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
          v.getReg .x8 = BitVec.ofInt 64 fc →
          v.getReg .x16 = BitVec.ofInt 64 (delta step_idx) →
          EnumTablesMem v heap s_eff B_word M_hi M_lo →
          EnumBestInv v heap s_eff B_word M_hi M_lo bn fd bX →
          (∀ l, 1 ≤ l → l < s_eff → readX128 v heap l = x_suf l) →
          v.getMem (w6PartialAddr heap 1) = BitVec.ofNat 64 partialHi →
          s128 (v.getMem (w6CenterAddr heap 0 1)) (v.getMem (w6CenterAddr heap 0 0)) = x0 →
          v.getMem (w6StepAddr heap 0 0) = BitVec.ofInt 64 fc →
          v.getMem (w6StepAddr heap 0 1) = BitVec.ofInt 64 (delta step_idx) →
          v.getMem (w6DirAddr heap 0) = BitVec.ofInt 64 init_dir →
          readX128 v heap 0 = x0 + delta step_idx →
          ∃ (t : State) (st cy bn' : Nat) (fd' : Bool) (bX' : Nat → Int) (V0 : Finset (Fin s_eff → ℤ)),
            Cps (w6Image cfg) regs v t st cy ∧
            t.pc = pcAt 4602 ∧
            t.getReg .x21 = BitVec.ofNat 64 0 ∧
            t.getReg .x22 = BitVec.ofNat 64 bn' ∧
            t.getReg .x23 = BitVec.ofNat 64 last_nz ∧
            (∀ r, r = .x20 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = v.getReg r) ∧
            W6OnlyWrites heap v t (EnumSubtreeWrites s_eff 0) ∧
            bn' ≤ bn ∧ (fd = true → fd' = true) ∧
            EnumBestInv t heap s_eff B_word M_hi M_lo bn' fd' bX' ∧
            (∀ (t_y : Nat) (y : Nat → Int) (fy : Nat → Nat),
              step_idx ≤ t_y → y 0 = x0 + delta t_y →
              (∀ j, 1 ≤ j → j < s_eff → y j = x_suf j) →
              (∃ j < s_eff, y j ≠ 0) →
              (∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo y r s_eff = some (fy r)) →
              bn' ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r) ∧
            (∀ y ∈ V0, (∀ i : Fin s_eff, 1 ≤ i.1 → y i = x_suf i.1) ∧
              (∃ t' ≥ step_idx, y ⟨0, h0lt⟩ = x0 + delta t') ∧
              EnumEllipsoid s_eff b_sq R2 μ 0 y ∧
              EnumPosTop y) ∧
            st ≤ 100 + 1400 * V0.card ∧ cy ≤ 120 + 1500 * V0.card := by
      intro fuel
      induction fuel with
      | zero =>
        intro step_idx hsum v bn fd bX hvpc hx20' hx21' hx22' hx23' hx24' hx25' hx26' hx27' hx28' hx8' hx16' htab' hbest' hxs' hpm' hcm' hs0' hs1' hdm' hx0m'
        have hst_eq : step_idx = 2 ^ 19 + 1 := by omega
        have hbig : ¬ (-(2 ^ 18 : Int) ≤ (BitVec.ofInt 64 (delta step_idx)).toInt ∧ (BitVec.ofInt 64 (delta step_idx)).toInt < 2 ^ 18) := by
          have hd_bd : (2 ^ 18 + 1 : Int) ≤ |delta step_idx| ∧ |delta step_idx| ≤ 2 ^ 20 := by
            have h1 := delta_ge_2p18_of_ge (k := 0) hdir_1 (by omega : 2 ^ 19 + 1 ≤ step_idx)
            have h2 := delta_le_2p20_of_le (k := 0) hdir_1 (by omega : step_idx ≤ 2 ^ 19 + 1)
            by_cases hsym : last_nz = s_eff <;> simp only [delta, hsym, ↓reduceIte]
            · exact ⟨h1.1, h2.1⟩
            · exact ⟨h1.2, h2.2⟩
          rw [BitVec.toInt_ofInt, w6_bmod64_eq (by have := abs_le.mp hd_bd.2; omega) (by have := abs_le.mp hd_bd.2; omega)]
          have := le_abs.mp hd_bd.1; rcases this with h | h <;> omega
        have hne0 : BitVec.ofInt 64 (delta step_idx) ≠ 0#64 := fun h => hbig (by rw [h]; decide)
        have hnone : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word 0) = none := by
          unfold enumQ56Term; rw [if_pos ⟨hne0, hbig⟩]
        have hexp := ht.exp_range h0lt
        obtain ⟨t, stT, cyT, cT, htmem, htkeep, htres, hstT, hcyT⟩ :=
          w6_enum_test_term_at hs hkp hp 0 (by omega) (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word 0)
            (ht.hB_ne 0 h0lt) (ht.hB_m 0 h0lt) hexp.1 hexp.2 (by omega) (by omega) v hvpc hx8' hx16' hx21' hx25' (htab'.1 0 h0lt)
        rw [hnone] at htres
        refine ⟨t, stT, cyT, bn, fd, bX, ∅, cT, htres,
          (htkeep .x21 (by simp)).trans hx21', (htkeep .x22 (by simp)).trans hx22', (htkeep .x23 (by simp)).trans hx23',
          fun r hr => htkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
          W6OnlyWrites.of_mem_eq htmem, le_rfl, id,
          hbest'.of_mem_eq htmem,
          ?_, fun _ h => absurd h (Finset.notMem_empty _), by simp; omega, by simp; omega⟩
        intro t_y y fy hge hy0 hys _ hfy
        exfalso
        have hterm0 := hfy 0 h0lt
        have hdot_eq : enumDotAcc M_hi M_lo y 0 s_eff = enumDotAcc M_hi M_lo x_suf 0 s_eff := by
          unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; rw [hys j this.1 this.2]
        unfold enumLevelQ56Term at hterm0; dsimp only at hterm0; rw [hdot_eq] at hterm0
        change (if -(2 ^ 18 : Int) ≤ y 0 - x0 ∧ y 0 - x0 < 2 ^ 18 then _ else none) = some (fy 0) at hterm0
        by_cases hzd : -(2 ^ 18 : Int) ≤ y 0 - x0 ∧ y 0 - x0 < 2 ^ 18
        · rw [hy0, add_sub_cancel_left] at hzd
          have hd_big : (2 ^ 18 + 1 : Int) ≤ |delta t_y| := by
            have h1 := delta_ge_2p18_of_ge (k := 0) hdir_1 (by omega : 2 ^ 19 + 1 ≤ t_y)
            by_cases hsym : last_nz = s_eff <;> simp only [delta, hsym, ↓reduceIte]
            · exact h1.1
            · exact h1.2
          have := le_abs.mp hd_big; rcases this with h | h <;> omega
        · rw [if_neg hzd] at hterm0; cases hterm0
      | succ fuel' ihF =>
        intro step_idx hsum v bn fd bX hvpc hx20' hx21' hx22' hx23' hx24' hx25' hx26' hx27' hx28' hx8' hx16' htab' hbest' hxs' hpm' hcm' hs0' hs1' hdm' hx0m'
        have hexp := ht.exp_range h0lt
        obtain ⟨w, stT, cyT, cT, hwmem, hwkeep, hwres, hstT, hcyT⟩ :=
          w6_enum_test_term_at hs hkp hp 0 (by omega) (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word 0)
            (ht.hB_ne 0 h0lt) (ht.hB_m 0 h0lt) hexp.1 hexp.2 (by omega) (by omega) v hvpc hx8' hx16' hx21' hx25' (htab'.1 0 h0lt)
        have hbest_w : EnumBestInv w heap s_eff B_word M_hi M_lo bn fd bX := by
          exact hbest'.of_mem_eq hwmem
        have hcomple_of_prune : ∀ (t_y : Nat) (y : Nat → Int) (fy : Nat → Nat),
            step_idx ≤ t_y → y 0 = x0 + delta t_y → (∀ j, 1 ≤ j → j < s_eff → y j = x_suf j) →
            (∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo y r s_eff = some (fy r)) →
            match enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word 0) with
            | none => False
            | some term => partialHi + term ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r := by
          intro t_y y fy hge hy0 hys hfy
          have hdot_eq : enumDotAcc M_hi M_lo y 0 s_eff = enumDotAcc M_hi M_lo x_suf 0 s_eff := by
            unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; rw [hys j this.1 this.2]
          have hfy0 := hfy 0 h0lt
          unfold enumLevelQ56Term at hfy0; dsimp only at hfy0; rw [hdot_eq] at hfy0
          change (if -(2 ^ 18 : Int) ≤ y 0 - x0 ∧ y 0 - x0 < 2 ^ 18 then enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (y 0 - x0)) (B_word 0) else none) = some (fy 0) at hfy0
          by_cases hzd : -(2 ^ 18 : Int) ≤ y 0 - x0 ∧ y 0 - x0 < 2 ^ 18
          · rw [if_pos hzd] at hfy0
            rw [hy0, add_sub_cancel_left] at hzd hfy0
            have hty_lt : t_y < 2 ^ 60 := by
              have h1 := t_lt_2p60_of_delta_lt_2p18 (k := 0) (t := t_y) hdir_1
              dsimp only [delta] at hzd; split_ifs at hzd
              · exact h1.1 hzd
              · exact h1.2 hzd
            have hm := hmono step_idx t_y hge hty_lt
            rw [hfy0] at hm
            cases hopt : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word 0) with
            | none => rw [hopt] at hm; exact hm
            | some term =>
              rw [hopt] at hm
              have hsum_eq : ∑ r ∈ Finset.Ico 0 s_eff, fy r = fy 0 + partialHi := by
                have hico : Finset.Ico 0 s_eff = insert 0 (Finset.Ico 1 s_eff) := by ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hico, Finset.sum_insert (by simp)]
                congr 1; refine Finset.sum_congr rfl fun r hr => ?_
                have ⟨hr1, hrs⟩ := Finset.mem_Ico.mp hr
                have h1 := hfy r hrs
                rw [enumLevelQ56Term_congr_suffix hrs (fun l hl1 hl2 => hys l (by omega) hl2), hfsuf r hr1 hrs] at h1
                exact (Option.some.inj h1).symm
              omega
          · rw [if_neg hzd] at hfy0; cases hfy0
        cases hopt : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word 0) with
        | none =>
          rw [hopt] at hwres
          refine ⟨w, stT, cyT, bn, fd, bX, ∅, cT, hwres,
            (hwkeep .x21 (by simp)).trans hx21', (hwkeep .x22 (by simp)).trans hx22', (hwkeep .x23 (by simp)).trans hx23',
            fun r hr => hwkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
            W6OnlyWrites.of_mem_eq hwmem, le_rfl, id, hbest_w, ?_,
            fun _ h => absurd h (Finset.notMem_empty _), by simp; omega, by simp; omega⟩
          intro t_y y fy hge hy0 hys _ hfy
          have := hcomple_of_prune t_y y fy hge hy0 hys hfy; rw [hopt] at this; exact False.elim this
        | some term =>
          rw [hopt] at hwres
          obtain ⟨hw_pc, hw_8, hw_6⟩ := hwres
          have hterm_lt58 : term < 2 ^ 58 := enumQ56Term_some_lt58 hopt
          -- `4568..4571`: load `partial[1]`, add `term`, compare against `bn`!
          have cAddP := w6_step_add (regions := regs) (by decide) .x9 .x26 .x6 (w6_code_fp128Enum_at cfg 4568 218 rfl (by decide) _ rfl) w hw_pc
            (val := w6PartialAddr heap 0) (by rw [(hwkeep .x26 (by simp)).trans hx26', hw_6]; unfold w6PartialAddr; rw [w6Addr_add_const])
          let w1 := (w.setReg .x9 (w6PartialAddr heap 0)).setPC (pcAt 4569)
          have hrw_p1 := hs.w6_rw hkp hp (off := W6_PARTIAL_OFF + 1 * 8) (by omega) (by omega)
          have hrw_p0 := hs.w6_rw hkp hp (off := W6_PARTIAL_OFF + 0 * 8) (by omega) (by omega)
          have cLdP := w6_step_ld (regions := regs) (by decide) .x10 .x9 _ (w6_code_fp128Enum_at cfg 4569 219 rfl (by decide) _ rfl) w1 rfl
            (addr := w6PartialAddr heap 1) (val := BitVec.ofNat 64 partialHi)
            (by simp only [w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide)]; unfold w6PartialAddr; rw [w6Addr_add_const])
            hrw_p1 (by simp only [w1, getMem_setPC, getMem_setReg]; rw [enum_getMem_of_mem_eq hwmem]; exact hpm')
          let w2 := (w1.setReg .x10 (BitVec.ofNat 64 partialHi)).setPC (pcAt 4570)
          set newPar : Nat := partialHi + term
          have hnewPar_lt64 : newPar < 2 ^ 64 := by have := enumBestInit_le_2p56_p49 s_eff; omega
          have cSumP := w6_step_add (regions := regs) (by decide) .x10 .x10 .x8 (w6_code_fp128Enum_at cfg 4570 220 rfl (by decide) _ rfl) w2 rfl
            (val := BitVec.ofNat 64 newPar)
            (by simp only [w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hw_8, ← BitVec.ofNat_add])
          let w3 := (w2.setReg .x10 (BitVec.ofNat 64 newPar)).setPC (pcAt 4571)
          have hbn_lt64 : bn < 2 ^ 64 := lt_of_le_of_lt hbest'.1 (enumBestInit_lt_2p64 s_eff)
          have hult_eq : BitVec.ult (BitVec.ofNat 64 newPar) (BitVec.ofNat 64 bn) = decide (newPar < bn) := by
            rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewPar_lt64, Nat.mod_eq_of_lt hbn_lt64]
          by_cases hlt_bn : newPar < bn
          · -- Surviving leaf at `kk = 0`!
            have cNoPr := w6_step_bgeu_lt (regions := regs) (by decide) .x10 .x22 _ (w6_code_fp128Enum_at cfg 4571 221 rfl (by decide) _ rfl) w3 rfl
              (by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x22 (by simp)).trans hx22', hult_eq]; exact decide_eq_true hlt_bn)
            have cSdP0 := w6_step_sd (regions := regs) (by decide) .x9 .x10 _ (w6_code_fp128Enum_at cfg 4572 222 rfl (by decide) _ rfl) (w3.setPC (pcAt 4572)) rfl
              (addr := w6PartialAddr heap 0) (val := BitVec.ofNat 64 newPar)
              (by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero])
              hrw_p0 (by simp only [w3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            let w4 := ((w3.setPC (pcAt 4572)).setMem (w6PartialAddr heap 0) (BitVec.ofNat 64 newPar)).setPC (pcAt 4573)
            have cK0 := w6_step_bne_eq (regions := regs) (by decide) .x21 .x0 _ (w6_code_fp128Enum_at cfg 4573 223 rfl (by decide) _ rfl) w4 rfl
              (by simp only [w4, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x21 (by simp)).trans hx21', getReg_x0])
            have cMv22 := w6_step_addi (regions := regs) (by decide) .x22 .x10 _ (w6_code_fp128Enum_at cfg 4574 224 rfl (by decide) _ rfl) (w4.setPC (pcAt 4574)) rfl
              (val := BitVec.ofNat 64 newPar) (by simp only [w4, w3, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero])
            let w5 := ((w4.setPC (pcAt 4574)).setReg .x22 (BitVec.ofNat 64 newPar)).setPC (pcAt 4575)
            have cSdBN := w6_step_sd (regions := regs) (by decide) .x28 .x22 _ (w6_code_fp128Enum_at cfg 4575 225 rfl (by decide) _ rfl) w5 rfl
              (addr := w6Addr heap 104) (val := BitVec.ofNat 64 newPar)
              (by simp only [w5, w4, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x28 (by simp)).trans hx28']; rw [signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
              (hs.w6_rw hkp hp (off := 104) (by omega) (by decide)) (by simp only [w5, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            let w6 := (w5.setMem (w6Addr heap 104) (BitVec.ofNat 64 newPar)).setPC (pcAt 4576)
            have cLi1 := w6_step_addi (regions := regs) (by decide) .x2 .x0 _ (w6_code_fp128Enum_at cfg 4576 226 rfl (by decide) _ rfl) w6 rfl (val := 1#64) (by rw [getReg_x0]; decide)
            let w7 := (w6.setReg .x2 1#64).setPC (pcAt 4577)
            have cSdF := w6_step_sd (regions := regs) (by decide) .x28 .x2 _ (w6_code_fp128Enum_at cfg 4577 227 rfl (by decide) _ rfl) w7 rfl
              (addr := w6Addr heap 112) (val := 1#64)
              (by simp only [w7, w6, w5, w4, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x28), getReg_setReg_ne _ _ _ (by decide : Reg.x22 ≠ .x28), getReg_setReg_ne _ _ _ (by decide : Reg.x10 ≠ .x28), getReg_setReg_ne _ _ _ (by decide : Reg.x9 ≠ .x28), (hwkeep .x28 (by simp)).trans hx28']; rw [signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
              (hs.w6_rw hkp hp (off := 112) (by omega) (by decide)) (by simp only [w7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            let w8 := (w7.setMem (w6Addr heap 112) 1#64).setPC (pcAt 4578)
            have cCpyPrep := w6_cps_alu_slice (regions := regs) se_228_6 (by decide) (w6_code_slice_fp128Enum cfg 228 6 (by decide) se_228_6 se_228_6_eq) (by decide) w8 rfl
            obtain ⟨w9, hw9_def⟩ : ∃ w9 : State, w9 = (execAluList w8 se_228_6).setPC (pcAt 4584) := ⟨_, rfl⟩
            change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4584)) _ _ at cCpyPrep; rw [← hw9_def] at cCpyPrep
            have hw8_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w8.getReg r = v.getReg r := fun r hr => by
              simp only [w8, w7, w6, w5, w4, w3, w2, w1, getReg_setPC, getReg_setMem]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)])
              exact hwkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)
            have hw8_22 : w8.getReg .x22 = BitVec.ofNat 64 newPar := by
              simp only [w8, w7, w6, w5, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x2 ≠ .x22), getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
            have hw9_3 : w9.getReg .x3 = w6BestXAddr heap 0 0 := by
              rw [hw9_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw8_keep .x28 (by simp), hx28', w6_bestx_off_const]
              rw [← w6Addr_eq_base_add]; rfl
            have hw9_4 : w9.getReg .x4 = w6XAddr heap 0 0 := by
              rw [hw9_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw8_keep .x24 (by simp), hx24']; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]; rfl
            have hw9_5 : w9.getReg .x5 = w6XAddr heap s_eff 0 := by
              rw [hw9_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hw8_keep .x20 (by simp), hw8_keep .x24 (by simp), hx20', hx24']
              rw [show (BitVec.ofNat 64 s_eff <<< (BitVec.ofNat 6 4).toNat) = BitVec.ofNat 64 s_eff <<< 4 from rfl]; exact w6_x_addr_lo heap s_eff (by omega)
            have hw9_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w9.getReg r = w8.getReg r := fun r hr => by
              rw [hw9_def, getReg_setPC]; exact getReg_execAluList_not_mem _ se_228_6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)
            obtain ⟨w10, stCp, cyCp, cCpy, hw10_pc, hw10_keep, hfwCp, hw10_bx, hstCp, hcyCp⟩ :=
              w6_enum_copy_best_at hs hkp hp s_eff ht.hs1 hs160 s_eff 0 w9 (by omega) ht.hs1 (by rw [hw9_def, pc_setPC]) hw9_3 hw9_4 hw9_5
            have cJmpA := w6_step_jal_x0 (regions := regs) (target := 4606) (by decide) _ (w6_code_fp128Enum_at cfg 4591 241 rfl (by decide) _ rfl) w10 hw10_pc (by decide)
            have hfw_leaf : W6OnlyWrites heap v (w10.setPC (pcAt 4606)) (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112 ∨ (∃ q w, q < s_eff ∧ w < 2 ∧ off = W6_BESTX_OFF + (q * 2 + w) * 8)) := by
              have h1 : W6OnlyWrites heap v w9 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) := by
                have ha : W6OnlyWrites heap v (w3.setPC (pcAt 4572)) (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                  W6OnlyWrites.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq, hwmem])
                have hb : W6OnlyWrites heap (w3.setPC (pcAt 4572)) w5 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                  (W6OnlyWrites.setMem_w6 (s := w3.setPC (pcAt 4572)) (off := W6_PARTIAL_OFF + 0 * 8) (v := BitVec.ofNat 64 newPar) (by omega) (by omega) (Or.inl rfl)).trans
                    (W6OnlyWrites.of_mem_eq rfl)
                have hc : W6OnlyWrites heap w5 w7 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                  (W6OnlyWrites.setMem_w6 (s := w5) (off := 104) (v := BitVec.ofNat 64 newPar) (by omega) (by decide) (Or.inr (Or.inl rfl))).trans
                    (W6OnlyWrites.of_mem_eq (by simp only [w7, w6, mem_setPC, mem_setReg_eq]))
                have hd : W6OnlyWrites heap w7 w9 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                  (W6OnlyWrites.setMem_w6 (s := w7) (off := 112) (v := 1#64) (by omega) (by decide) (Or.inr (Or.inr rfl))).trans
                    (W6OnlyWrites.of_mem_eq (by rw [hw9_def, mem_setPC, mem_execAluList]; simp only [w8, mem_setPC]))
                exact ((ha.trans hb).trans hc).trans hd
              exact (h1.mono fun _ h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h))).trans
                ((hfwCp.trans (W6OnlyWrites.of_mem_eq (mem_setPC _ _))).mono fun _ ⟨q, ww, _, h2, h3, h4⟩ => Or.inr (Or.inr (Or.inr ⟨q, ww, h2, h3, h4⟩)))
            -- Advance `step_idx → step_idx + 1` (`4606 → 4501`)!
            have hne_c : ∀ w < 2, ¬ (W6_CENTER_OFF + (0 * 2 + w) * 8 = W6_PARTIAL_OFF + 0 * 8 ∨ W6_CENTER_OFF + (0 * 2 + w) * 8 = 104 ∨ W6_CENTER_OFF + (0 * 2 + w) * 8 = 112 ∨ ∃ q ww, q < s_eff ∧ ww < 2 ∧ W6_CENTER_OFF + (0 * 2 + w) * 8 = W6_BESTX_OFF + (q * 2 + ww) * 8) := fun ww hww h => by rcases h with h|h|h|⟨q, w', h1, h2, h3⟩ <;> omega
            have hne_s : ∀ w < 2, ¬ (W6_STEP_OFF + (0 * 2 + w) * 8 = W6_PARTIAL_OFF + 0 * 8 ∨ W6_STEP_OFF + (0 * 2 + w) * 8 = 104 ∨ W6_STEP_OFF + (0 * 2 + w) * 8 = 112 ∨ ∃ q ww, q < s_eff ∧ ww < 2 ∧ W6_STEP_OFF + (0 * 2 + w) * 8 = W6_BESTX_OFF + (q * 2 + ww) * 8) := fun ww hww h => by rcases h with h|h|h|⟨q, w', h1, h2, h3⟩ <;> omega
            have hne_d : ¬ (W6_DIR_OFF + 0 * 8 = W6_PARTIAL_OFF + 0 * 8 ∨ W6_DIR_OFF + 0 * 8 = 104 ∨ W6_DIR_OFF + 0 * 8 = 112 ∨ ∃ q ww, q < s_eff ∧ ww < 2 ∧ W6_DIR_OFF + 0 * 8 = W6_BESTX_OFF + (q * 2 + ww) * 8) := fun h => by rcases h with h|h|h|⟨q, w', h1, h2, h3⟩ <;> omega
            obtain ⟨vN, stA, cyA, cAdv, hvN_pc, hvN_keep, hvN_8, hvN_16, hfwAdv, hvN_s1, hvN_x0, hstA, hcyA⟩ :=
              w6_enum_advance_at hs hkp hp 0 last_nz s_eff step_idx h0lt hlnz_le hs160 (by omega) x0 init_dir hx0_abs hdir_1 (BitVec.ofInt 64 fc)
                (w10.setPC (pcAt 4606)) rfl
                (by rw [getReg_setPC, hw10_keep .x20 (by simp), hw9_keep .x20 (by simp), hw8_keep .x20 (by simp), hx20'])
                (by rw [getReg_setPC, hw10_keep .x21 (by simp), hw9_keep .x21 (by simp), hw8_keep .x21 (by simp), hx21'])
                (by rw [getReg_setPC, hw10_keep .x23 (by simp), hw9_keep .x23 (by simp), hw8_keep .x23 (by simp), hx23'])
                (by rw [getReg_setPC, hw10_keep .x24 (by simp), hw9_keep .x24 (by simp), hw8_keep .x24 (by simp), hx24'])
                (by rw [getReg_setPC, hw10_keep .x28 (by simp), hw9_keep .x28 (by simp), hw8_keep .x28 (by simp), hx28'])
                (by unfold w6CenterAddr; rw [hfw_leaf.read_w6 (off := W6_CENTER_OFF + (0 * 2 + 1) * 8) (by omega) (by omega) (hne_c 1 (by decide)) hsp, hfw_leaf.read_w6 (off := W6_CENTER_OFF + (0 * 2 + 0) * 8) (by omega) (by omega) (hne_c 0 (by decide)) hsp]; exact hcm')
                (by unfold w6StepAddr; rw [hfw_leaf.read_w6 (off := W6_STEP_OFF + (0 * 2 + 0) * 8) (by omega) (by omega) (hne_s 0 (by decide)) hsp]; exact hs0')
                (by unfold w6StepAddr; rw [hfw_leaf.read_w6 (off := W6_STEP_OFF + (0 * 2 + 1) * 8) (by omega) (by omega) (hne_s 1 (by decide)) hsp]; exact hs1')
                (by unfold w6DirAddr; rw [hfw_leaf.read_w6 (off := W6_DIR_OFF + 0 * 8) (by omega) (by omega) hne_d hsp]; exact hdm')
            have hfw_iter : W6OnlyWrites heap v vN (EnumSubtreeWrites s_eff 0) :=
              (hfw_leaf.mono fun off h => by rcases h with rfl|rfl|rfl|h; exact Or.inr (Or.inr (Or.inr ⟨0, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)); exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl h))).trans
                (hfwAdv.mono fun off h => Or.inr (Or.inr (Or.inr ⟨0, le_rfl, by rcases h with rfl | h; exact Or.inr (Or.inr (Or.inl ⟨1, by decide, rfl⟩)); exact Or.inl h⟩)))
            -- Build current surviving leaf `x_cur`, prove `EnumBestInv vN` and `EnumEllipsoid`!
            let x_cur : Nat → Int := fun r => if r = 0 then x0 + delta step_idx else x_suf r
            let f_cur : Nat → Nat := fun r => if r = 0 then term else f_suf r
            have hf_cur : ∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo x_cur r s_eff = some (f_cur r) := by
              intro r hrs
              by_cases hr0 : r = 0
              · subst hr0; dsimp only [f_cur]; rw [if_pos rfl]
                have hdot_eq : enumDotAcc M_hi M_lo x_cur 0 s_eff = enumDotAcc M_hi M_lo x_suf 0 s_eff := by
                  unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; dsimp only [x_cur]; rw [if_neg (by omega)]
                unfold enumLevelQ56Term; dsimp only; rw [hdot_eq]
                change (if -(2 ^ 18 : Int) ≤ x_cur 0 - x0 ∧ x_cur 0 - x0 < 2 ^ 18 then enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (x_cur 0 - x0)) (B_word 0) else none) = some term
                have hsub : x_cur 0 - x0 = delta step_idx := by dsimp only [x_cur]; simp
                rw [hsub]
                have hzd_in : -(2 ^ 18 : Int) ≤ delta step_idx ∧ delta step_idx < 2 ^ 18 := by
                  have hlt20 : |delta step_idx| ≤ 2 ^ 20 := by
                    have h2 := delta_le_2p20_of_le (k := 0) hdir_1 (by omega : step_idx ≤ 2 ^ 19 + 1)
                    by_cases hsym : last_nz = s_eff <;> simp only [delta, hsym, ↓reduceIte]
                    · exact h2.1
                    · exact h2.2
                  exact enumQ56Term_some_zd_in hlt20 hopt
                rw [if_pos hzd_in, hopt]
              · rw [enumLevelQ56Term_congr_suffix (y := x_suf) hrs (fun l hl1 hl2 => by dsimp only [x_cur]; rw [if_neg (by omega)]), hfsuf r (by omega) hrs]
                dsimp only [f_cur]; rw [if_neg hr0]
            have hsum_fcur : ∑ r ∈ Finset.Ico 0 s_eff, f_cur r = newPar := by
              have hico : Finset.Ico 0 s_eff = insert 0 (Finset.Ico 1 s_eff) := by ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hico, Finset.sum_insert (by simp)]
              have hrest : ∑ r ∈ Finset.Ico 1 s_eff, f_cur r = partialHi :=
                Finset.sum_congr rfl fun r hr => by have := Finset.mem_Ico.mp hr; dsimp only [f_cur]; rw [if_neg (by omega)]
              rw [hrest]; dsimp only [f_cur, newPar]; rw [if_pos rfl, Nat.add_comm]
            have hxcur_nz : ∃ l < s_eff, x_cur l ≠ 0 := by
              by_cases hsym : last_nz = s_eff
              · refine ⟨0, h0lt, ?_⟩
                have ⟨_, hx0_0, _⟩ := hsym_zero hsym
                dsimp only [x_cur, delta]; rw [if_pos rfl, if_pos hsym, hx0_0]; unfold symDelta; simp; omega
              · have hnot : ¬ ∀ j, 1 ≤ j → j < s_eff → x_suf j = 0 := fun hall => hsym (hlnz_iff.mpr hall)
                push Not at hnot; obtain ⟨j, hj1, hjs, hjnz⟩ := hnot
                exact ⟨j, hjs, by dsimp only [x_cur]; rw [if_neg (by omega)]; exact hjnz⟩
            have hbest_vN : EnumBestInv vN heap s_eff B_word M_hi M_lo newPar true x_cur := by
              have h104 : vN.getMem (w6Addr heap 104) = BitVec.ofNat 64 newPar := by
                rw [hfwAdv.read_w6 (off := 104) (by omega) (by decide) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, getMem_setPC,
                  hfwCp.read_w6 (off := 104) (by omega) (by decide) (by rintro ⟨q, ww, _, _, h⟩; omega) hsp]
                have hw9_mem : w9.mem = w8.mem := by rw [hw9_def, mem_setPC, mem_execAluList]
                rw [enum_getMem_of_mem_eq hw9_mem]
                simp only [w8, w7, w6, getMem_setPC]
                have hne_104_112 : w6Addr heap 104 ≠ w6Addr heap 112 := w6Addr_ne_of_off_ne (by omega) (by omega) (by decide) hsp
                rw [getMem_setMem_ne _ _ _ _ hne_104_112, getMem_setPC, getMem_setReg, getMem_setPC]; exact MachineState.getMem_setMem_eq
              have h112 : vN.getMem (w6Addr heap 112) = 1#64 := by
                rw [hfwAdv.read_w6 (off := 112) (by omega) (by decide) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, getMem_setPC,
                  hfwCp.read_w6 (off := 112) (by omega) (by decide) (by rintro ⟨q, ww, _, _, h⟩; omega) hsp]
                have hw9_mem : w9.mem = w8.mem := by rw [hw9_def, mem_setPC, mem_execAluList]
                rw [enum_getMem_of_mem_eq hw9_mem]; simp only [w8, getMem_setPC]
                exact MachineState.getMem_setMem_eq
              refine ⟨by have := hbest'.1; omega, h104, h112, (fun h => by cases h), fun _ => ⟨by have := hbest'.1; omega, ?_, hxcur_nz, ⟨f_cur, hf_cur, hsum_fcur⟩⟩⟩
              intro l hl
              unfold readBestX128 w6BestXAddr
              rw [hfwAdv.read_w6 (off := W6_BESTX_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp,
                hfwAdv.read_w6 (off := W6_BESTX_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, getMem_setPC, getMem_setPC]
              change readBestX128 w10 heap l = x_cur l
              rw [hw10_bx l (Nat.zero_le l) hl]
              unfold readX128
              have hne_x : ∀ ww < 2, ¬ (W6_X_OFF + (l * 2 + ww) * 8 = W6_PARTIAL_OFF + 0 * 8 ∨ W6_X_OFF + (l * 2 + ww) * 8 = 104 ∨ W6_X_OFF + (l * 2 + ww) * 8 = 112) := fun ww hww h => by rcases h with h|h|h <;> omega
              have hmem_w9 : w9.getMem (w6XAddr heap l 0) = v.getMem (w6XAddr heap l 0) ∧ w9.getMem (w6XAddr heap l 1) = v.getMem (w6XAddr heap l 1) := by
                have hfw9 : W6OnlyWrites heap v w9 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) := by
                  have ha : W6OnlyWrites heap v (w3.setPC (pcAt 4572)) (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                    W6OnlyWrites.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq, hwmem])
                  have hb : W6OnlyWrites heap (w3.setPC (pcAt 4572)) w5 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                    (W6OnlyWrites.setMem_w6 (s := w3.setPC (pcAt 4572)) (off := W6_PARTIAL_OFF + 0 * 8) (v := BitVec.ofNat 64 newPar) (by omega) (by omega) (Or.inl rfl)).trans
                      (W6OnlyWrites.of_mem_eq rfl)
                  have hc : W6OnlyWrites heap w5 w7 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                    (W6OnlyWrites.setMem_w6 (s := w5) (off := 104) (v := BitVec.ofNat 64 newPar) (by omega) (by decide) (Or.inr (Or.inl rfl))).trans
                      (W6OnlyWrites.of_mem_eq (by simp only [w7, w6, mem_setPC, mem_setReg_eq]))
                  have hd : W6OnlyWrites heap w7 w9 (fun off => off = W6_PARTIAL_OFF + 0 * 8 ∨ off = 104 ∨ off = 112) :=
                    (W6OnlyWrites.setMem_w6 (s := w7) (off := 112) (v := 1#64) (by omega) (by decide) (Or.inr (Or.inr rfl))).trans
                      (W6OnlyWrites.of_mem_eq (by rw [hw9_def, mem_setPC, mem_execAluList]; simp only [w8, mem_setPC]))
                  exact ((ha.trans hb).trans hc).trans hd
                exact ⟨hfw9.read_w6 (off := W6_X_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_x 0 (by decide)) hsp, hfw9.read_w6 (off := W6_X_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_x 1 (by decide)) hsp⟩
              rw [hmem_w9.1, hmem_w9.2]
              by_cases hl0 : l = 0
              · subst hl0; dsimp only [x_cur]; rw [if_pos rfl]; exact hx0m'
              · dsimp only [x_cur]; rw [if_neg hl0]; exact hxs' l (by omega) hl
            -- Recurse `ihF` at `step_idx + 1`!
            have hne_gt := enumSubtreeWrites_ne_gt hs160 h0lt
            obtain ⟨t, stR, cyR, bn', fd', bX', V_rest, cRest, ht_pc, ht_21, ht_22, ht_23, ht_keep, hfwR, hbn'_le, hfd', hbest_t, hcompR, hVR, hstR, hcyR⟩ :=
              ihF (step_idx + 1) (by omega) vN newPar true x_cur hvN_pc
                ((hvN_keep .x20 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x20 (by simp), hw9_keep .x20 (by simp), hw8_keep .x20 (by simp), hx20']))
                ((hvN_keep .x21 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x21 (by simp), hw9_keep .x21 (by simp), hw8_keep .x21 (by simp), hx21']))
                ((hvN_keep .x22 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x22 (by simp), hw9_keep .x22 (by simp), hw8_22]))
                ((hvN_keep .x23 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x23 (by simp), hw9_keep .x23 (by simp), hw8_keep .x23 (by simp), hx23']))
                ((hvN_keep .x24 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x24 (by simp), hw9_keep .x24 (by simp), hw8_keep .x24 (by simp), hx24']))
                ((hvN_keep .x25 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x25 (by simp), hw9_keep .x25 (by simp), hw8_keep .x25 (by simp), hx25']))
                ((hvN_keep .x26 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x26 (by simp), hw9_keep .x26 (by simp), hw8_keep .x26 (by simp), hx26']))
                ((hvN_keep .x27 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x27 (by simp), hw9_keep .x27 (by simp), hw8_keep .x27 (by simp), hx27']))
                ((hvN_keep .x28 (by simp)).trans (by rw [getReg_setPC, hw10_keep .x28 (by simp), hw9_keep .x28 (by simp), hw8_keep .x28 (by simp), hx28']))
                hvN_8 hvN_16
                (enumSubtreeWrites_preserves_tables hs160 h0lt hsp hfw_iter htab') hbest_vN
                (fun l hl1 hl2 => by unfold readX128 w6XAddr; rw [hfw_iter.read_w6 (off := W6_X_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_gt.1 l 1 hl1 hl2 (by decide)) hsp, hfw_iter.read_w6 (off := W6_X_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_gt.1 l 0 hl1 hl2 (by decide)) hsp]; exact hxs' l hl1 hl2)
                (by unfold w6PartialAddr; rw [hfw_iter.read_w6 (off := W6_PARTIAL_OFF + 1 * 8) (by omega) (by omega) (hne_gt.2.2.2.2 1 (by omega) (by omega)) hsp]; exact hpm')
                (by unfold w6CenterAddr; rw [hfwAdv.read_w6 (off := W6_CENTER_OFF + (0 * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfwAdv.read_w6 (off := W6_CENTER_OFF + (0 * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfw_leaf.read_w6 (off := W6_CENTER_OFF + (0 * 2 + 1) * 8) (by omega) (by omega) (hne_c 1 (by decide)) hsp, hfw_leaf.read_w6 (off := W6_CENTER_OFF + (0 * 2 + 0) * 8) (by omega) (by omega) (hne_c 0 (by decide)) hsp]; exact hcm')
                (by unfold w6StepAddr; rw [hfwAdv.read_w6 (off := W6_STEP_OFF + (0 * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfw_leaf.read_w6 (off := W6_STEP_OFF + (0 * 2 + 0) * 8) (by omega) (by omega) (hne_s 0 (by decide)) hsp]; exact hs0')
                hvN_s1
                (by unfold w6DirAddr; rw [hfwAdv.read_w6 (off := W6_DIR_OFF + 0 * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfw_leaf.read_w6 (off := W6_DIR_OFF + 0 * 8) (by omega) (by omega) hne_d hsp]; exact hdm')
                hvN_x0
            let y_cur : Fin s_eff → ℤ := fun i => x_cur i.1
            have hy_not_in : y_cur ∉ V_rest := fun hmem => by
              obtain ⟨_, ⟨t', ht', heq⟩, _⟩ := hVR y_cur hmem
              have h0eq : x0 + delta step_idx = x0 + delta t' := by simpa [y_cur, x_cur] using heq
              have := hdelta_inj step_idx t' (by omega); omega
            have hcard_ins : (insert y_cur V_rest).card = V_rest.card + 1 := Finset.card_insert_of_notMem hy_not_in
            have hy_ell : EnumEllipsoid s_eff b_sq R2 μ 0 y_cur := by
              have h := enumEllipsoid_of_q56 ht (Nat.zero_le s_eff) (fun r _ hrs => hf_cur r hrs) (by rw [hsum_fcur]; have := hbest'.1; omega)
              simpa [y_cur] using h
            have hy_pos : EnumPosTop y_cur := by
              intro i hi_top
              by_cases hi0 : i.1 = 0
              · have hall0 : ∀ j, 1 ≤ j → j < s_eff → x_suf j = 0 := fun j hj1 hjs => by
                  have h1 := hi_top ⟨j, hjs⟩ (by change i.1 < j; omega)
                  dsimp only [y_cur, x_cur] at h1; rwa [if_neg (by omega)] at h1
                have hsym : last_nz = s_eff := hlnz_iff.mpr hall0
                have ⟨_, hx0_0, _⟩ := hsym_zero hsym
                dsimp only [y_cur, x_cur]; rw [hi0, if_pos rfl, hx0_0, zero_add]
                dsimp only [delta]; rw [if_pos hsym]; unfold symDelta; simp; omega
              · have hi' := hsuf_pos ⟨i.1 - 1, by omega⟩ fun l hl => by
                  have hlt_l := l.isLt; have hlt_i : i.1 - 1 < l.1 := hl
                  have h1 := hi_top ⟨l.1 + 1, by omega⟩ (by change i.1 < l.1 + 1; omega)
                  dsimp only [y_cur, x_cur] at h1; rw [if_neg (by omega)] at h1
                  simpa [show 0 + 1 + l.1 = l.1 + 1 by omega] using h1
                dsimp only [y_cur, x_cur]; rw [if_neg hi0]
                simpa [show 0 + 1 + (i.1 - 1) = i.1 by omega] using hi'
            have hst_len : se_228_6.length = 6 := rfl
            have hcy_len : aluCycles se_228_6 = 6 := by decide
            refine ⟨t, _, _, bn', fd', bX', insert y_cur V_rest,
              ((((((((((((((cT.trans cAddP).trans cLdP).trans cSumP).trans cNoPr).trans cSdP0).trans cK0).trans cMv22).trans cSdBN).trans cLi1).trans cSdF).trans cCpyPrep).trans cCpy).trans cJmpA).trans cAdv).trans cRest,
              ht_pc, ht_21, ht_22, ht_23,
              fun r hr => (ht_keep r hr).trans ((hvN_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans (by rw [getReg_setPC, hw10_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hw9_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp), hw8_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)])),
              hfw_iter.trans hfwR, by omega, fun _ => hfd' rfl, hbest_t, ?_, ?_, by rw [hcard_ins]; omega, by rw [hcard_ins]; omega⟩
            · intro t_y y fy hge hy0 hys hnz hfy
              by_cases heq : t_y = step_idx
              · rw [heq] at hy0
                have hle := hcomple_of_prune step_idx y fy le_rfl hy0 hys hfy
                rw [hopt] at hle; omega
              · exact hcompR t_y y fy (by omega) hy0 hys hnz hfy
            · intro y hy
              rcases Finset.mem_insert.mp hy with rfl | hm
              · exact ⟨fun i hi => by dsimp only [y_cur, x_cur]; rw [if_neg (by omega)], ⟨step_idx, le_rfl, by simp [y_cur, x_cur]⟩, hy_ell, hy_pos⟩
              · obtain ⟨h1, ⟨t', ht', h2⟩, h3, h4⟩ := hVR y hm
                exact ⟨h1, ⟨t', by omega, h2⟩, h3, h4⟩
          · -- Pruned at `4571` (`bn ≤ newPar`)!
            have cPr := w6_step_bgeu_ge (regions := regs) (target := 4602) (by decide) .x10 .x22 _ (w6_code_fp128Enum_at cfg 4571 221 rfl (by decide) _ rfl) w3 rfl
              (by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x22 (by simp)).trans hx22', hult_eq]; exact decide_eq_false hlt_bn) (by decide)
            refine ⟨w3.setPC (pcAt 4602), _, _, bn, fd, bX, ∅, ((((cT.trans cAddP).trans cLdP).trans cSumP).trans cPr), rfl,
              by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x21 (by simp)).trans hx21'],
              by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x22 (by simp)).trans hx22'],
              by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x23 (by simp)).trans hx23'],
              fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] <;> exact hwkeep _ (by simp),
              W6OnlyWrites.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq, hwmem]), le_rfl, id,
              hbest_w.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq]),
              ?_, fun _ h => absurd h (Finset.notMem_empty _), by simp; omega, by simp; omega⟩
            intro t_y y fy hge hy0 hys _ hfy
            have hle := hcomple_of_prune t_y y fy hge hy0 hys hfy
            rw [hopt] at hle; omega
    -- Launch `hhoriz` at `fuel = 2^19, step_idx = 0`!
    have hne_gt := enumSubtreeWrites_ne_gt hs160 h0lt
    have hbest_v0 : EnumBestInv v0 heap s_eff B_word M_hi M_lo bestNorm found bestX := by
      have hne_e : ∀ off, (off = 104 ∨ off = 112 ∨ ∃ q ww, q < s_eff ∧ ww < 2 ∧ off = W6_BESTX_OFF + (q * 2 + ww) * 8) →
          ¬ ((∃ w < 2, off = W6_CENTER_OFF + (0 * 2 + w) * 8) ∨ (∃ w < 2, off = W6_STEP_OFF + (0 * 2 + w) * 8) ∨ off = W6_DIR_OFF + 0 * 8 ∨ (∃ w < 2, off = W6_X_OFF + (0 * 2 + w) * 8)) := by
        intro off h1 h2; rcases h1 with rfl|rfl|⟨q, ww, hq, hw, rfl⟩ <;> rcases h2 with ⟨w, _, h⟩|⟨w, _, h⟩|h|⟨w, _, h⟩ <;> omega
      rcases hbest with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, by rw [hfwE.read_w6 (off := 104) (by omega) (by decide) (hne_e 104 (Or.inl rfl)) hsp]; exact h2,
        by rw [hfwE.read_w6 (off := 112) (by omega) (by decide) (hne_e 112 (Or.inr (Or.inl rfl))) hsp]; exact h3, h4, fun hf => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := h5 hf
      exact ⟨a1, fun l hl => by unfold readBestX128 w6BestXAddr; rw [hfwE.read_w6 (off := W6_BESTX_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_e _ (Or.inr (Or.inr ⟨l, 1, hl, by decide, rfl⟩))) hsp, hfwE.read_w6 (off := W6_BESTX_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_e _ (Or.inr (Or.inr ⟨l, 0, hl, by decide, rfl⟩))) hsp]; exact a2 l hl, a3, a4⟩
    obtain ⟨t, stH, cyH, bn', fd', bX', V0, cH, ht_pc, ht_21, ht_22, ht_23, ht_keep, hfwH, hbn', hfd', hbest_t, hcompH, hV0, hstH, hcyH⟩ :=
      hhoriz (2 ^ 19 + 1) 0 rfl v0 bestNorm found bestX hv0_pc
        ((hv0_keep .x20 (by simp)).trans hx20) ((hv0_keep .x21 (by simp)).trans hx21)
        ((hv0_keep .x22 (by simp)).trans hx22) ((hv0_keep .x23 (by simp)).trans hx23)
        ((hv0_keep .x24 (by simp)).trans hx24) ((hv0_keep .x25 (by simp)).trans hx25)
        ((hv0_keep .x26 (by simp)).trans hx26) ((hv0_keep .x27 (by simp)).trans hx27)
        ((hv0_keep .x28 (by simp)).trans hx28) hv0_8 (by rw [hdelta0]; exact hv0_16)
        (enumSubtreeWrites_preserves_tables hs160 h0lt hsp hfwE_sub htab) hbest_v0
        (fun l hl1 hl2 => by unfold readX128 w6XAddr; rw [hfwE_sub.read_w6 (off := W6_X_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_gt.1 l 1 hl1 hl2 (by decide)) hsp, hfwE_sub.read_w6 (off := W6_X_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_gt.1 l 0 hl1 hl2 (by decide)) hsp]; exact hxsuf l hl1 hl2)
        (by unfold w6PartialAddr; rw [hfwE_sub.read_w6 (off := W6_PARTIAL_OFF + 1 * 8) (by omega) (by omega) (hne_gt.2.2.2.2 1 (by omega) (by omega)) hsp]; exact hpar_m)
        hv0_cen hv0_s0 (by rw [hdelta0]; exact hv0_s1) hv0_dir (by rw [hdelta0]; exact hv0_x0)
    refine ⟨t, stE + stH, cyE + cyH, bn', fd', bX', fun j hj => by have hj0 : j = 0 := (by omega); subst hj0; exact V0,
      cEnt.trans cH, ht_pc, ht_21, ht_22, ht_23,
      fun r hr => (ht_keep r hr).trans (hv0_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)),
      hfwE_sub.trans hfwH, hbn', hfd', hbest_t, ?_, ?_, by simp [enumDepthSteps]; omega, by simp [enumDepthCycles]; omega⟩
    · intro y fy hys hnz hsym_c hfy
      have ⟨t_y, hty_eq⟩ : ∃ t_y : Nat, y 0 = x0 + delta t_y := by
        by_cases hsym : last_nz = s_eff
        · have ⟨_, hx0_0, _⟩ := hsym_zero hsym
          have hy0_ge0 : 0 ≤ y 0 := hsym_c hsym 0 le_rfl (fun _ h1 h2 => by omega)
          have hy0_ne0 : y 0 ≠ 0 := fun h0 => by
            obtain ⟨j, hjs, hjnz⟩ := hnz
            by_cases hj0 : j = 0
            · exact hjnz (hj0 ▸ h0)
            · exact hjnz ((hys j (by omega) hjs).trans (hlnz_iff.mp hsym j (by omega) hjs))
          refine ⟨(y 0 - 1).toNat, ?_⟩
          dsimp only [delta]; rw [if_pos hsym, hx0_0, zero_add]; unfold symDelta; simp; omega
        · obtain ⟨t_y, hty⟩ := zigzagDelta_surj hdir_1 (y 0 - x0)
          exact ⟨t_y, by dsimp only [delta]; rw [if_neg hsym, hty]; omega⟩
      exact hcompH t_y y fy (Nat.zero_le _) hty_eq hys hnz hfy
    · intro j hj y hy
      have hj0 : j = 0 := by omega
      subst hj0; obtain ⟨h1, _, h3, h4⟩ := hV0 y hy
      exact ⟨fun i hi => by simpa using h1 i (by omega), h3, h4⟩
  | succ kk' ih =>
    intro hkk u x_suf f_suf last_nz bestNorm found bestX hupc hx20 hx21 hx22 hx23 hx24 hx25 hx26 hx27 hx28
      hlnz_gt hlnz_le hlnz_iff hsuf_pos htab hbest hxsuf hfsuf hpar_m hpar_lt
    set kk : Nat := kk' + 1
    set partialHi : Nat := ∑ r ∈ Finset.Ico (kk + 1) s_eff, f_suf r
    have htp := (enum_true_le_of_q56 ht (kk + 1) (by omega) hfsuf hpar_lt).1
    have hacc_bd : |enumDotAcc M_hi M_lo x_suf kk s_eff| < 2 ^ 185 :=
      ((enum_center_err_of_true_le_2 ht (by omega) htp).2 kk hkk (by omega)).1
    -- Enter level `kk` (`4384 → 4501`)
    obtain ⟨v0, stE, cyE, cEnt, hv0_pc, hv0_keep, hv0_8, hv0_16, hfwE, hv0_cen, hv0_s0, hv0_s1, hv0_dir, hv0_x0, hstE, hcyE⟩ :=
      w6_enum_enter_at hs hkp hp kk last_nz s_eff hkk hlnz_le hs160 x_suf M_hi M_lo hacc_bd u
        hupc hx20 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hxsuf (fun l hl1 hl2 => htab.2 kk l (by omega) hl2)
    set c : Int := -enumDotAcc M_hi M_lo x_suf kk s_eff
    set x0 : Int := (c + 2 ^ 61) / (2 ^ 62 : Int)
    set fc : Int := c - x0 * (2 ^ 62 : Int)
    set init_dir : Int := if kk = 0 ∧ last_nz = s_eff then 1 else if 0 ≤ fc then 1 else -1
    let delta : Nat → Int := fun t => if last_nz = s_eff then symDelta kk t else zigzagDelta init_dir t
    have hdir_1 : init_dir = 1 ∨ init_dir = -1 := by dsimp only [init_dir]; split_ifs <;> simp
    have hx0_abs : |x0| < 2 ^ 124 := enum_x0_abs_lt_2p124 hacc_bd
    have hfc_range : -(2 ^ 61 : Int) ≤ fc ∧ fc < 2 ^ 61 := by
      have hdm := Int.mul_ediv_add_emod (c + 2 ^ 61) (2 ^ 62)
      have hm0 := Int.emod_nonneg (c + 2 ^ 61) (by decide : (2 ^ 62 : Int) ≠ 0)
      have hml := Int.emod_lt_of_pos (c + 2 ^ 61) (by decide : (0 : Int) < 2 ^ 62)
      dsimp only [fc, x0]; omega
    have hfc_toInt : (BitVec.ofInt 64 fc).toInt = fc := by
      rw [BitVec.toInt_ofInt]; exact w6_bmod64_eq (by omega) (by omega)
    have hdelta0 : delta 0 = (if kk = 0 ∧ last_nz = s_eff then 1 else 0) := by
      dsimp only [delta, kk]; by_cases h : last_nz = s_eff <;> simp [symDelta, zigzagDelta, h]
    have hdelta_inj : ∀ t1 t2, delta t1 = delta t2 → t1 = t2 := fun t1 t2 h => by
      dsimp only [delta] at h; split_ifs at h
      · exact symDelta_inj kk h
      · exact zigzagDelta_inj hdir_1 h
    have hsym_zero : last_nz = s_eff → c = 0 ∧ x0 = 0 ∧ fc = 0 := fun hsym => by
      have hacc0 : enumDotAcc M_hi M_lo x_suf kk s_eff = 0 := by
        unfold enumDotAcc; refine Finset.sum_eq_zero fun j hj => ?_
        have := Finset.mem_Ico.mp hj; rw [hlnz_iff.mp hsym j this.1 this.2]; simp
      dsimp only [c, x0, fc]; rw [hacc0]; decide
    have hmono : ∀ t1 t2, t1 ≤ t2 → t2 < 2 ^ 60 →
        match enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta t1)) (B_word kk),
              enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta t2)) (B_word kk) with
        | none, none => True | none, some _ => False | some _, none => True | some v1, some v2 => v1 ≤ v2 := by
      intro t1 t2 hle ht2
      have hexp := ht.exp_range hkk
      by_cases hsym : last_nz = s_eff
      · have ⟨_, _, hfc0⟩ := hsym_zero hsym
        simp only [delta, hsym, ↓reduceIte, hfc0]
        have h0bv : BitVec.ofInt 64 0 = 0#64 := rfl; rw [h0bv]
        exact enumQ56Term_mono_sym (B_word kk) kk (ht.hB_ne kk hkk) hexp.1 hexp.2 t1 t2 hle ht2
      · have hdir_fc : init_dir = if 0 ≤ (BitVec.ofInt 64 fc).toInt then 1 else -1 := by
          dsimp only [init_dir, kk]; simp [hfc_toInt]
        simp only [delta, hsym, ↓reduceIte, hdir_fc]
        exact enumQ56Term_mono_zigzag (BitVec.ofInt 64 fc) (B_word kk) (ht.hB_ne kk hkk) (ht.hB_m kk hkk) hexp.1 hexp.2 (by rw [hfc_toInt]; omega) (by rw [hfc_toInt]; omega) t1 t2 hle ht2
    have hfwE_sub : W6OnlyWrites heap u v0 (EnumSubtreeWrites s_eff kk) :=
      hfwE.mono fun off h => Or.inr (Or.inr (Or.inr ⟨kk, le_rfl, by rcases h with h | h | h | h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inl h⟩))
    -- Horizontal loop at `kk = kk' + 1` (`fuel + step_idx = 2^19 + 1`)
    have hhoriz : ∀ (fuel step_idx : Nat), step_idx + fuel = 2 ^ 19 + 1 →
        ∀ (v : State) (bn : Nat) (fd : Bool) (bX : Nat → Int),
          v.pc = pcAt 4501 →
          v.getReg .x20 = BitVec.ofNat 64 s_eff →
          v.getReg .x21 = BitVec.ofNat 64 kk →
          v.getReg .x22 = BitVec.ofNat 64 bn →
          v.getReg .x23 = BitVec.ofNat 64 last_nz →
          v.getReg .x24 = w6Addr heap W6_X_OFF →
          v.getReg .x25 = w6Addr heap W6_B_OFF →
          v.getReg .x26 = w6Addr heap W6_PARTIAL_OFF →
          v.getReg .x27 = w6Addr heap W6_MU_OFF →
          v.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) →
          v.getReg .x8 = BitVec.ofInt 64 fc →
          v.getReg .x16 = BitVec.ofInt 64 (delta step_idx) →
          EnumTablesMem v heap s_eff B_word M_hi M_lo →
          EnumBestInv v heap s_eff B_word M_hi M_lo bn fd bX →
          (∀ l, kk + 1 ≤ l → l < s_eff → readX128 v heap l = x_suf l) →
          v.getMem (w6PartialAddr heap (kk + 1)) = BitVec.ofNat 64 partialHi →
          s128 (v.getMem (w6CenterAddr heap kk 1)) (v.getMem (w6CenterAddr heap kk 0)) = x0 →
          v.getMem (w6StepAddr heap kk 0) = BitVec.ofInt 64 fc →
          v.getMem (w6StepAddr heap kk 1) = BitVec.ofInt 64 (delta step_idx) →
          v.getMem (w6DirAddr heap kk) = BitVec.ofInt 64 init_dir →
          readX128 v heap kk = x0 + delta step_idx →
          ∃ (t : State) (st cy bn' : Nat) (fd' : Bool) (bX' : Nat → Int)
            (V : ∀ j, j ≤ kk → Finset (Fin (s_eff - j) → ℤ)),
            Cps (w6Image cfg) regs v t st cy ∧
            t.pc = pcAt 4602 ∧
            t.getReg .x21 = BitVec.ofNat 64 kk ∧
            t.getReg .x22 = BitVec.ofNat 64 bn' ∧
            t.getReg .x23 = BitVec.ofNat 64 last_nz ∧
            (∀ r, r = .x20 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = v.getReg r) ∧
            W6OnlyWrites heap v t (EnumSubtreeWrites s_eff kk) ∧
            bn' ≤ bn ∧ (fd = true → fd' = true) ∧
            EnumBestInv t heap s_eff B_word M_hi M_lo bn' fd' bX' ∧
            (∀ (t_y : Nat) (y : Nat → Int) (fy : Nat → Nat),
              step_idx ≤ t_y → y kk = x0 + delta t_y →
              (∀ j, kk + 1 ≤ j → j < s_eff → y j = x_suf j) →
              (∃ j < s_eff, y j ≠ 0) →
              (last_nz = s_eff → ∀ j ≤ kk, (∀ l, j < l → l ≤ kk → y l = 0) → 0 ≤ y j) →
              (∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo y r s_eff = some (fy r)) →
              bn' ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r) ∧
            (∀ j (hj : j ≤ kk), ∀ y ∈ V j hj,
              (∀ i : Fin (s_eff - j), kk + 1 ≤ j + i.1 → y i = x_suf (j + i.1)) ∧
              (∃ t' ≥ step_idx, y ⟨kk - j, by omega⟩ = x0 + delta t') ∧
              EnumEllipsoid s_eff b_sq R2 μ j y ∧
              EnumPosTop y) ∧
            st ≤ 100 + ∑ j : Fin (kk + 1), enumDepthSteps s_eff j.1 * (V j.1 (by omega)).card ∧
            cy ≤ 120 + ∑ j : Fin (kk + 1), enumDepthCycles s_eff j.1 * (V j.1 (by omega)).card := by
      intro fuel
      induction fuel with
      | zero =>
        intro step_idx hsum v bn fd bX hvpc hx20' hx21' hx22' hx23' hx24' hx25' hx26' hx27' hx28' hx8' hx16' htab' hbest' hxs' hpm' hcm' hs0' hs1' hdm' hxkm'
        have hst_eq : step_idx = 2 ^ 19 + 1 := by omega
        have hbig : ¬ (-(2 ^ 18 : Int) ≤ (BitVec.ofInt 64 (delta step_idx)).toInt ∧ (BitVec.ofInt 64 (delta step_idx)).toInt < 2 ^ 18) := by
          have hd_bd : (2 ^ 18 + 1 : Int) ≤ |delta step_idx| ∧ |delta step_idx| ≤ 2 ^ 20 := by
            have h1 := delta_ge_2p18_of_ge (k := kk) hdir_1 (by omega : 2 ^ 19 + 1 ≤ step_idx)
            have h2 := delta_le_2p20_of_le (k := kk) hdir_1 (by omega : step_idx ≤ 2 ^ 19 + 1)
            by_cases hsym : last_nz = s_eff <;> simp only [delta, hsym, ↓reduceIte]
            · exact ⟨h1.1, h2.1⟩
            · exact ⟨h1.2, h2.2⟩
          rw [BitVec.toInt_ofInt, w6_bmod64_eq (by have := abs_le.mp hd_bd.2; omega) (by have := abs_le.mp hd_bd.2; omega)]
          have := le_abs.mp hd_bd.1; rcases this with h | h <;> omega
        have hne0 : BitVec.ofInt 64 (delta step_idx) ≠ 0#64 := fun h => hbig (by rw [h]; decide)
        have hnone : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word kk) = none := by
          unfold enumQ56Term; rw [if_pos ⟨hne0, hbig⟩]
        have hexp := ht.exp_range hkk
        obtain ⟨t, stT, cyT, cT, htmem, htkeep, htres, hstT, hcyT⟩ :=
          w6_enum_test_term_at hs hkp hp kk (by omega) (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word kk)
            (ht.hB_ne kk hkk) (ht.hB_m kk hkk) hexp.1 hexp.2 (by omega) (by omega) v hvpc hx8' hx16' hx21' hx25' (htab'.1 kk hkk)
        rw [hnone] at htres
        refine ⟨t, stT, cyT, bn, fd, bX, fun _ _ => ∅, cT, htres,
          (htkeep .x21 (by simp)).trans hx21', (htkeep .x22 (by simp)).trans hx22', (htkeep .x23 (by simp)).trans hx23',
          fun r hr => htkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
          W6OnlyWrites.of_mem_eq htmem, le_rfl, id,
          hbest'.of_mem_eq htmem,
          ?_, fun _ _ _ h => absurd h (Finset.notMem_empty _), by simp; omega, by simp; omega⟩
        intro t_y y fy hge hyk hys _ _ hfy
        exfalso
        have htermk := hfy kk hkk
        have hdot_eq : enumDotAcc M_hi M_lo y kk s_eff = enumDotAcc M_hi M_lo x_suf kk s_eff := by
          unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; rw [hys j this.1 this.2]
        unfold enumLevelQ56Term at htermk; dsimp only at htermk; rw [hdot_eq] at htermk
        change (if -(2 ^ 18 : Int) ≤ y kk - x0 ∧ y kk - x0 < 2 ^ 18 then _ else none) = some (fy kk) at htermk
        by_cases hzd : -(2 ^ 18 : Int) ≤ y kk - x0 ∧ y kk - x0 < 2 ^ 18
        · rw [hyk, add_sub_cancel_left] at hzd
          have hd_big : (2 ^ 18 + 1 : Int) ≤ |delta t_y| := by
            have h1 := delta_ge_2p18_of_ge (k := kk) hdir_1 (by omega : 2 ^ 19 + 1 ≤ t_y)
            by_cases hsym : last_nz = s_eff <;> simp only [delta, hsym, ↓reduceIte]
            · exact h1.1
            · exact h1.2
          have := le_abs.mp hd_big; rcases this with h | h <;> omega
        · rw [if_neg hzd] at htermk; cases htermk
      | succ fuel' ihF =>
        intro step_idx hsum v bn fd bX hvpc hx20' hx21' hx22' hx23' hx24' hx25' hx26' hx27' hx28' hx8' hx16' htab' hbest' hxs' hpm' hcm' hs0' hs1' hdm' hxkm'
        have hexp := ht.exp_range hkk
        obtain ⟨w, stT, cyT, cT, hwmem, hwkeep, hwres, hstT, hcyT⟩ :=
          w6_enum_test_term_at hs hkp hp kk (by omega) (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word kk)
            (ht.hB_ne kk hkk) (ht.hB_m kk hkk) hexp.1 hexp.2 (by omega) (by omega) v hvpc hx8' hx16' hx21' hx25' (htab'.1 kk hkk)
        have hbest_w : EnumBestInv w heap s_eff B_word M_hi M_lo bn fd bX := by
          exact hbest'.of_mem_eq hwmem
        have hcomple_of_prune : ∀ (t_y : Nat) (y : Nat → Int) (fy : Nat → Nat),
            step_idx ≤ t_y → y kk = x0 + delta t_y → (∀ j, kk + 1 ≤ j → j < s_eff → y j = x_suf j) →
            (∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo y r s_eff = some (fy r)) →
            match enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word kk) with
            | none => False
            | some term => partialHi + term ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r := by
          intro t_y y fy hge hyk hys hfy
          have hdot_eq : enumDotAcc M_hi M_lo y kk s_eff = enumDotAcc M_hi M_lo x_suf kk s_eff := by
            unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; rw [hys j this.1 this.2]
          have hfyk := hfy kk hkk
          unfold enumLevelQ56Term at hfyk; dsimp only at hfyk; rw [hdot_eq] at hfyk
          change (if -(2 ^ 18 : Int) ≤ y kk - x0 ∧ y kk - x0 < 2 ^ 18 then enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (y kk - x0)) (B_word kk) else none) = some (fy kk) at hfyk
          by_cases hzd : -(2 ^ 18 : Int) ≤ y kk - x0 ∧ y kk - x0 < 2 ^ 18
          · rw [if_pos hzd] at hfyk
            rw [hyk, add_sub_cancel_left] at hzd hfyk
            have hty_lt : t_y < 2 ^ 60 := by
              have h1 := t_lt_2p60_of_delta_lt_2p18 (k := kk) (t := t_y) hdir_1
              dsimp only [delta] at hzd; split_ifs at hzd
              · exact h1.1 hzd
              · exact h1.2 hzd
            have hm := hmono step_idx t_y hge hty_lt
            rw [hfyk] at hm
            cases hopt : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word kk) with
            | none => rw [hopt] at hm; exact hm
            | some term =>
              rw [hopt] at hm
              have hsub_le : ∑ r ∈ Finset.Ico kk s_eff, fy r ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r :=
                Finset.sum_le_sum_of_subset (fun r hr => by rw [Finset.mem_Ico] at hr ⊢; omega)
              have hico : Finset.Ico kk s_eff = insert kk (Finset.Ico (kk + 1) s_eff) := by ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              have hsum_k : ∑ r ∈ Finset.Ico kk s_eff, fy r = fy kk + partialHi := by
                rw [hico, Finset.sum_insert (by simp)]
                congr 1; refine Finset.sum_congr rfl fun r hr => ?_
                have ⟨hr1, hrs⟩ := Finset.mem_Ico.mp hr
                have h1 := hfy r hrs
                rw [enumLevelQ56Term_congr_suffix hrs (fun l hl1 hl2 => hys l (by omega) hl2), hfsuf r hr1 hrs] at h1
                exact (Option.some.inj h1).symm
              omega
          · rw [if_neg hzd] at hfyk; cases hfyk
        cases hopt : enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (delta step_idx)) (B_word kk) with
        | none =>
          rw [hopt] at hwres
          refine ⟨w, stT, cyT, bn, fd, bX, fun _ _ => ∅, cT, hwres,
            (hwkeep .x21 (by simp)).trans hx21', (hwkeep .x22 (by simp)).trans hx22', (hwkeep .x23 (by simp)).trans hx23',
            fun r hr => hwkeep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
            W6OnlyWrites.of_mem_eq hwmem, le_rfl, id, hbest_w, ?_,
            fun _ _ _ h => absurd h (Finset.notMem_empty _), by simp; omega, by simp; omega⟩
          intro t_y y fy hge hyk hys _ _ hfy
          have := hcomple_of_prune t_y y fy hge hyk hys hfy; rw [hopt] at this; exact False.elim this
        | some term =>
          rw [hopt] at hwres
          obtain ⟨hw_pc, hw_8, hw_6⟩ := hwres
          have hterm_lt58 : term < 2 ^ 58 := enumQ56Term_some_lt58 hopt
          have cAddP := w6_step_add (regions := regs) (by decide) .x9 .x26 .x6 (w6_code_fp128Enum_at cfg 4568 218 rfl (by decide) _ rfl) w hw_pc
            (val := w6PartialAddr heap kk) (by rw [(hwkeep .x26 (by simp)).trans hx26', hw_6]; unfold w6PartialAddr; rw [w6Addr_add_const])
          let w1 := (w.setReg .x9 (w6PartialAddr heap kk)).setPC (pcAt 4569)
          have hrw_p1 := hs.w6_rw hkp hp (off := W6_PARTIAL_OFF + (kk + 1) * 8) (by omega) (by omega)
          have hrw_pk := hs.w6_rw hkp hp (off := W6_PARTIAL_OFF + kk * 8) (by omega) (by omega)
          have cLdP := w6_step_ld (regions := regs) (by decide) .x10 .x9 _ (w6_code_fp128Enum_at cfg 4569 219 rfl (by decide) _ rfl) w1 rfl
            (addr := w6PartialAddr heap (kk + 1)) (val := BitVec.ofNat 64 partialHi)
            (by simp only [w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide)]; unfold w6PartialAddr; rw [w6Addr_add_const]; congr 1; omega)
            hrw_p1 (by simp only [w1, getMem_setPC, getMem_setReg]; rw [enum_getMem_of_mem_eq hwmem]; exact hpm')
          let w2 := (w1.setReg .x10 (BitVec.ofNat 64 partialHi)).setPC (pcAt 4570)
          set newPar : Nat := partialHi + term
          have hnewPar_lt64 : newPar < 2 ^ 64 := by have := enumBestInit_le_2p56_p49 s_eff; omega
          have cSumP := w6_step_add (regions := regs) (by decide) .x10 .x10 .x8 (w6_code_fp128Enum_at cfg 4570 220 rfl (by decide) _ rfl) w2 rfl
            (val := BitVec.ofNat 64 newPar)
            (by simp only [w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hw_8, ← BitVec.ofNat_add])
          let w3 := (w2.setReg .x10 (BitVec.ofNat 64 newPar)).setPC (pcAt 4571)
          have hbn_lt64 : bn < 2 ^ 64 := lt_of_le_of_lt hbest'.1 (enumBestInit_lt_2p64 s_eff)
          have hult_eq : BitVec.ult (BitVec.ofNat 64 newPar) (BitVec.ofNat 64 bn) = decide (newPar < bn) := by
            rw [BitVec.ult_eq_decide, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnewPar_lt64, Nat.mod_eq_of_lt hbn_lt64]
          by_cases hlt_bn : newPar < bn
          · -- Surviving interior node at `kk = kk' + 1`: store `partial[kk]`, descend to `kk'`, recurse `ih`, prune back to `kk`, advance!
            have cNoPr := w6_step_bgeu_lt (regions := regs) (by decide) .x10 .x22 _ (w6_code_fp128Enum_at cfg 4571 221 rfl (by decide) _ rfl) w3 rfl
              (by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x22 (by simp)).trans hx22', hult_eq]; exact decide_eq_true hlt_bn)
            have cSdPk := w6_step_sd (regions := regs) (by decide) .x9 .x10 _ (w6_code_fp128Enum_at cfg 4572 222 rfl (by decide) _ rfl) (w3.setPC (pcAt 4572)) rfl
              (addr := w6PartialAddr heap kk) (val := BitVec.ofNat 64 newPar)
              (by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero])
              hrw_pk (by simp only [w3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
            let w4 := ((w3.setPC (pcAt 4572)).setMem (w6PartialAddr heap kk) (BitVec.ofNat 64 newPar)).setPC (pcAt 4573)
            have hkk_ne0 : BitVec.ofNat 64 kk ≠ 0#64 := fun h => by
              have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
            have cDesc := w6_step_bne_ne (regions := regs) (target := 4592) (by decide) .x21 .x0 _ (w6_code_fp128Enum_at cfg 4573 223 rfl (by decide) _ rfl) w4 rfl
              (by simp only [w4, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x21 (by simp)).trans hx21', getReg_x0]; exact hkk_ne0) (by decide)
            let w5 := w4.setPC (pcAt 4592)
            have hw5_keep : ∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x23 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w5.getReg r = v.getReg r := fun r hr => by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                simp only [w5, w4, w3, w2, w1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] <;>
                exact hwkeep _ (by simp)
            have hfw_w5 : W6OnlyWrites heap v w5 (fun off => off = W6_PARTIAL_OFF + kk * 8) := by
              have ha : W6OnlyWrites heap v (w3.setPC (pcAt 4572)) (fun off => off = W6_PARTIAL_OFF + kk * 8) :=
                W6OnlyWrites.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq, hwmem])
              have hb1 : W6OnlyWrites heap (w3.setPC (pcAt 4572)) ((w3.setPC (pcAt 4572)).setMem (w6PartialAddr heap kk) (BitVec.ofNat 64 newPar)) (fun off => off = W6_PARTIAL_OFF + kk * 8) :=
                W6OnlyWrites.setMem_w6 (s := w3.setPC (pcAt 4572)) (off := W6_PARTIAL_OFF + kk * 8) (v := BitVec.ofNat 64 newPar) (by omega) (by omega) rfl
              have hb2 : W6OnlyWrites heap ((w3.setPC (pcAt 4572)).setMem (w6PartialAddr heap kk) (BitVec.ofNat 64 newPar)) w5 (fun off => off = W6_PARTIAL_OFF + kk * 8) :=
                W6OnlyWrites.of_mem_eq rfl
              exact (ha.trans hb1).trans hb2
            -- `4592..4601`: update `last_nz' := if last_nz = s_eff ∧ x0 + delta step_idx ≠ 0 then kk else last_nz`, `x21 := kk'`, jump `4384`!
            let x_cur : Nat → Int := fun r => if r = kk then x0 + delta step_idx else x_suf r
            let f_cur : Nat → Nat := fun r => if r = kk then term else f_suf r
            let last_nz' : Nat := if last_nz = s_eff ∧ x_cur kk ≠ 0 then kk else last_nz
            have hdesc_step : ∃ (w6 : State) (stD cyD : Nat),
                Cps (w6Image cfg) regs w5 w6 stD cyD ∧ w6.pc = pcAt 4384 ∧ w6.mem = w5.mem ∧
                w6.getReg .x21 = BitVec.ofNat 64 kk' ∧ w6.getReg .x23 = BitVec.ofNat 64 last_nz' ∧
                (∀ r, r = .x20 ∨ r = .x22 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w6.getReg r = v.getReg r) ∧
                stD ≤ 10 ∧ cyD ≤ 10 := by
              have hto4600 : ∃ (d0 : State) (st0 cy0 : Nat),
                  Cps (w6Image cfg) regs w5 d0 st0 cy0 ∧ d0.pc = pcAt 4600 ∧ d0.mem = w5.mem ∧
                  d0.getReg .x23 = BitVec.ofNat 64 last_nz' ∧
                  (∀ r, r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → d0.getReg r = v.getReg r) ∧
                  st0 ≤ 8 ∧ cy0 ≤ 8 := by
                by_cases hsym : last_nz = s_eff
                · have cEqS := w6_step_bne_eq (regions := regs) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4592 242 rfl (by decide) _ rfl) w5 rfl
                    (by rw [hw5_keep .x23 (by simp), hw5_keep .x20 (by simp), hx23', hx20', hsym])
                  have cIdx := w6_cps_alu_slice (regions := regs) se_243_2 (by decide) (w6_code_slice_fp128Enum cfg 243 2 (by decide) se_243_2 se_243_2_eq) (by decide) (w5.setPC (pcAt 4593)) rfl
                  obtain ⟨d1, hd1_def⟩ : ∃ d1 : State, d1 = (execAluList (w5.setPC (pcAt 4593)) se_243_2).setPC (pcAt 4595) := ⟨_, rfl⟩
                  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4595)) _ _ at cIdx; rw [← hd1_def] at cIdx
                  have hd1_2 : d1.getReg .x2 = w6XAddr heap kk 0 := by
                    rw [hd1_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte,
                      hw5_keep .x21 (by simp), hw5_keep .x24 (by simp), hx21', hx24']
                    rw [show (BitVec.ofNat 64 kk <<< (BitVec.ofNat 6 4).toNat) = BitVec.ofNat 64 kk <<< 4 from rfl]; exact w6_x_addr_lo heap kk (by omega)
                  have hd1_keep : ∀ r, r ≠ .x2 → d1.getReg r = w5.getReg r := fun r h2 => by
                    rw [hd1_def, getReg_setPC, getReg_execAluList_not_mem _ se_243_2 r (by simp [se_243_2, aluDestReg, h2]), getReg_setPC]
                  have hd1_mem : d1.mem = w5.mem := by rw [hd1_def, mem_setPC, mem_execAluList, mem_setPC]
                  let xl0 := v.getMem (w6XAddr heap kk 0)
                  let xl1 := v.getMem (w6XAddr heap kk 1)
                  have hrw_x0 := hs.w6_rw hkp hp (off := W6_X_OFF + (kk * 2 + 0) * 8) (by omega) (by omega)
                  have hrw_x1 := hs.w6_rw hkp hp (off := W6_X_OFF + (kk * 2 + 1) * 8) (by omega) (by omega)
                  have cL0 := w6_step_ld (regions := regs) (by decide) .x3 .x2 _ (w6_code_fp128Enum_at cfg 4595 245 rfl (by decide) _ rfl) d1 (by rw [hd1_def, pc_setPC])
                    (addr := w6XAddr heap kk 0) (val := xl0)
                    (by rw [hd1_2, signExtend12_ofNat_small (by decide), BitVec.add_zero]) hrw_x0
                    (by rw [enum_getMem_of_mem_eq hd1_mem]; exact hfw_w5.read_w6 (off := W6_X_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by omega) hsp)
                  let d2 := (d1.setReg .x3 xl0).setPC (pcAt 4596)
                  have cL1 := w6_step_ld (regions := regs) (by decide) .x4 .x2 _ (w6_code_fp128Enum_at cfg 4596 246 rfl (by decide) _ rfl) d2 rfl
                    (addr := w6XAddr heap kk 1) (val := xl1)
                    (by simp only [d2, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x3 ≠ .x2), hd1_2]; exact w6_x_addr_hi heap kk (by omega)) hrw_x1
                    (by simp only [d2, getMem_setPC, getMem_setReg]; rw [enum_getMem_of_mem_eq hd1_mem]; exact hfw_w5.read_w6 (off := W6_X_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by omega) hsp)
                  let d3 := (d2.setReg .x4 xl1).setPC (pcAt 4597)
                  have cOr := w6_step_or (regions := regs) (by decide) .x3 .x3 .x4 (w6_code_fp128Enum_at cfg 4597 247 rfl (by decide) _ rfl) d3 rfl
                    (val := xl0 ||| xl1) (by simp only [d3, d2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setReg_ne _ _ _ (by decide : Reg.x4 ≠ .x3)])
                  let d4 := (d3.setReg .x3 (xl0 ||| xl1)).setPC (pcAt 4598)
                  have hor_iff : xl0 ||| xl1 = 0#64 ↔ x_cur kk = 0 := by
                    have hx_eq : s128 xl1 xl0 = x_cur kk := by dsimp only [x_cur, xl0, xl1]; rw [if_pos rfl]; exact hxkm'
                    rw [← hx_eq]
                    constructor
                    · intro h
                      have h0 : xl0 = 0#64 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; have := congrArg (·.getLsbD i) h; rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this; simp at this ⊢; exact this.1
                      have h1 : xl1 = 0#64 := by apply BitVec.eq_of_getLsbD_eq; intro i hi; have := congrArg (·.getLsbD i) h; rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at this; simp at this ⊢; exact this.2
                      rw [h0, h1]; unfold s128; rfl
                    · intro hs0
                      unfold s128 at hs0
                      have h0 : xl0.toNat = 0 := by have := xl0.isLt; omega
                      have h1 : xl1.toInt = 0 := by omega
                      have hx0w : xl0 = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h0)
                      have hx1w : xl1 = 0#64 := BitVec.eq_of_toInt_eq (by simpa using h1)
                      rw [hx0w, hx1w]; rfl
                  by_cases hx0 : x_cur kk = 0
                  · have cZ := w6_step_beq_eq (regions := regs) (target := 4600) (by decide) .x3 .x0 _ (w6_code_fp128Enum_at cfg 4598 248 rfl (by decide) _ rfl) d4 rfl
                      (by simp only [d4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact hor_iff.mpr hx0) (by decide)
                    have hlnz_eq : last_nz' = last_nz := by dsimp only [last_nz']; rw [if_neg (fun h => h.2 hx0)]
                    refine ⟨d4.setPC (pcAt 4600), _, _, (((((cEqS.trans cIdx).trans cL0).trans cL1).trans cOr).trans cZ), rfl,
                      by simp only [d4, d3, d2, mem_setPC, mem_setReg_eq, hd1_mem],
                      by rw [hlnz_eq]; simp only [d4, d3, d2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [hd1_keep .x23 (by decide), hw5_keep .x23 (by simp), hx23'],
                      fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [d4, d3, d2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] <;> rw [hd1_keep _ (by decide), hw5_keep _ (by simp)],
                      by decide, by decide⟩
                  · have cNZ := w6_step_beq_ne (regions := regs) (by decide) .x3 .x0 _ (w6_code_fp128Enum_at cfg 4598 248 rfl (by decide) _ rfl) d4 rfl
                      (by simp only [d4, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact mt hor_iff.mp hx0)
                    have hlnz_eq : last_nz' = kk := by dsimp only [last_nz']; rw [if_pos ⟨hsym, hx0⟩]
                    have cSet := w6_step_addi (regions := regs) (by decide) .x23 .x21 _ (w6_code_fp128Enum_at cfg 4599 249 rfl (by decide) _ rfl) (d4.setPC (pcAt 4599)) rfl
                      (val := BitVec.ofNat 64 kk)
                      (by simp only [d4, d3, d2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero]; rw [hd1_keep .x21 (by decide), hw5_keep .x21 (by simp), hx21'])
                    refine ⟨((d4.setPC (pcAt 4599)).setReg .x23 (BitVec.ofNat 64 kk)).setPC (pcAt 4600), _, _, ((((((cEqS.trans cIdx).trans cL0).trans cL1).trans cOr).trans cNZ).trans cSet), rfl,
                      by simp only [d4, d3, d2, mem_setPC, mem_setReg_eq, hd1_mem],
                      by rw [hlnz_eq, getReg_setPC, getReg_setReg_self _ .x23 (by decide)],
                      fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [d4, d3, d2, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] <;> rw [hd1_keep _ (by decide), hw5_keep _ (by simp)],
                      by decide, by decide⟩
                · have hne_lnz : BitVec.ofNat 64 last_nz ≠ BitVec.ofNat 64 s_eff := fun h => hsym (by
                    have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this; exact this)
                  have cSk := w6_step_bne_ne (regions := regs) (target := 4600) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4592 242 rfl (by decide) _ rfl) w5 rfl
                    (by rw [hw5_keep .x23 (by simp), hw5_keep .x20 (by simp), hx23', hx20']; exact hne_lnz) (by decide)
                  have hlnz_eq : last_nz' = last_nz := by dsimp only [last_nz']; rw [if_neg (fun h => hsym h.1)]
                  refine ⟨w5.setPC (pcAt 4600), 1, 1, cSk, rfl, mem_setPC _ _, by rw [hlnz_eq, getReg_setPC, hw5_keep .x23 (by simp), hx23'],
                    fun r hr => by rw [getReg_setPC]; exact hw5_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
                    by omega, by omega⟩
              obtain ⟨d0, st0, cy0, c0, hd0_pc, hd0_mem, hd0_23, hd0_keep, hst0, hcy0⟩ := hto4600
              have hdec_kk : BitVec.ofNat 64 kk + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 kk' := by
                apply BitVec.eq_of_toNat_eq
                have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
                rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : kk < 2 ^ 64), Nat.mod_eq_of_lt (by omega : kk' < 2 ^ 64)]
                have : kk + (2 ^ 64 - 1) = kk' + 2 ^ 64 := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
              have cDec := w6_step_addi (regions := regs) (by decide) .x21 .x21 _ (w6_code_fp128Enum_at cfg 4600 250 rfl (by decide) _ rfl) d0 hd0_pc
                (val := BitVec.ofNat 64 kk') (by rw [hd0_keep .x21 (by simp), hx21']; exact hdec_kk)
              have cJmpE := w6_step_jal_x0 (regions := regs) (target := 4384) (by decide) _ (w6_code_fp128Enum_at cfg 4601 251 rfl (by decide) _ rfl)
                ((d0.setReg .x21 (BitVec.ofNat 64 kk')).setPC (pcAt 4601)) rfl (by decide)
              exact ⟨((d0.setReg .x21 (BitVec.ofNat 64 kk')).setPC (pcAt 4601)).setPC (pcAt 4384), st0 + 2, cy0 + 2, (c0.trans cDec).trans cJmpE, rfl,
                by simp only [mem_setPC, mem_setReg_eq, hd0_mem],
                by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
                by simp only [getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x23), hd0_23],
                fun r hr => by simp only [getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]); exact hd0_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp),
                by omega, by omega⟩
            obtain ⟨w6, stD, cyD, cD, hw6_pc, hw6_mem, hw6_21, hw6_23, hw6_keep, hstD, hcyD⟩ := hdesc_step
            have hfw_w6 : W6OnlyWrites heap v w6 (fun off => off = W6_PARTIAL_OFF + kk * 8) :=
              hfw_w5.trans (W6OnlyWrites.of_mem_eq hw6_mem)
            have hf_cur : ∀ r, kk ≤ r → r < s_eff → enumLevelQ56Term B_word M_hi M_lo x_cur r s_eff = some (f_cur r) := by
              intro r hkr hrs
              by_cases hrk : r = kk
              · subst hrk; dsimp only [f_cur]; rw [if_pos rfl]
                have hdot_eq : enumDotAcc M_hi M_lo x_cur kk s_eff = enumDotAcc M_hi M_lo x_suf kk s_eff := by
                  unfold enumDotAcc; refine Finset.sum_congr rfl fun j hj => by have := Finset.mem_Ico.mp hj; dsimp only [x_cur]; rw [if_neg (by omega)]
                unfold enumLevelQ56Term; dsimp only; rw [hdot_eq]
                change (if -(2 ^ 18 : Int) ≤ x_cur kk - x0 ∧ x_cur kk - x0 < 2 ^ 18 then enumQ56Term (BitVec.ofInt 64 fc) (BitVec.ofInt 64 (x_cur kk - x0)) (B_word kk) else none) = some term
                have hsub : x_cur kk - x0 = delta step_idx := by dsimp only [x_cur]; simp
                rw [hsub]
                have hzd_in : -(2 ^ 18 : Int) ≤ delta step_idx ∧ delta step_idx < 2 ^ 18 := by
                  have hlt20 : |delta step_idx| ≤ 2 ^ 20 := by
                    have h2 := delta_le_2p20_of_le (k := kk) hdir_1 (by omega : step_idx ≤ 2 ^ 19 + 1)
                    by_cases hsym : last_nz = s_eff <;> simp only [delta, hsym, ↓reduceIte]
                    · exact h2.1
                    · exact h2.2
                  exact enumQ56Term_some_zd_in hlt20 hopt
                rw [if_pos hzd_in, hopt]
              · rw [enumLevelQ56Term_congr_suffix (y := x_suf) hrs (fun l hl1 hl2 => by dsimp only [x_cur]; rw [if_neg (by omega)]), hfsuf r (by omega) hrs]
                dsimp only [f_cur]; rw [if_neg hrk]
            have hsum_fcur : ∑ r ∈ Finset.Ico kk s_eff, f_cur r = newPar := by
              have hico : Finset.Ico kk s_eff = insert kk (Finset.Ico (kk + 1) s_eff) := by ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hico, Finset.sum_insert (by simp)]
              have hrest : ∑ r ∈ Finset.Ico (kk + 1) s_eff, f_cur r = partialHi :=
                Finset.sum_congr rfl fun r hr => by have := Finset.mem_Ico.mp hr; dsimp only [f_cur]; rw [if_neg (by omega)]
              rw [hrest]; dsimp only [f_cur, newPar]; rw [if_pos rfl, Nat.add_comm]
            have hlnz'_iff : last_nz' = s_eff ↔ ∀ j, kk' + 1 ≤ j → j < s_eff → x_cur j = 0 := by
              dsimp only [last_nz']; split_ifs with h
              · constructor
                · intro heq; omega
                · intro hall; exfalso; exact h.2 (hall kk le_rfl hkk)
              · rw [hlnz_iff]; constructor
                · intro hall j hj1 hjs
                  by_cases hjk : j = kk
                  · subst hjk; by_contra hnz; exact h ⟨hlnz_iff.mpr hall, hnz⟩
                  · dsimp only [x_cur]; rw [if_neg hjk]; exact hall j (by omega) hjs
                · intro hall j hj1 hjs; have := hall j (by omega) hjs; dsimp only [x_cur] at this; rwa [if_neg (by omega)] at this
            -- Recursive call `ih` on `kk'` (`4384 → 4602`)!
            have hbest_w6 : EnumBestInv w6 heap s_eff B_word M_hi M_lo bn fd bX := by
              rcases hbest' with ⟨h1, h2, h3, h4, h5⟩
              refine ⟨h1, by rw [hfw_w6.read_w6 (off := 104) (by omega) (by decide) (by omega) hsp]; exact h2,
                by rw [hfw_w6.read_w6 (off := 112) (by omega) (by decide) (by omega) hsp]; exact h3, h4, fun hf => ?_⟩
              obtain ⟨a1, a2, a3, a4⟩ := h5 hf
              exact ⟨a1, fun l hl => by unfold readBestX128 w6BestXAddr; rw [hfw_w6.read_w6 (off := W6_BESTX_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (by omega) hsp, hfw_w6.read_w6 (off := W6_BESTX_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (by omega) hsp]; exact a2 l hl, a3, a4⟩
            have hy_pos_cur : EnumPosTop (fun i : Fin (s_eff - (kk' + 1)) => x_cur (kk' + 1 + i.1)) := by
              intro i hi_top
              by_cases hi0 : i.1 = 0
              · have hall0 : ∀ j, kk + 1 ≤ j → j < s_eff → x_suf j = 0 := fun j hj1 hjs => by
                  have h1 := hi_top ⟨j - kk, by omega⟩ (by change i.1 < j - kk; omega)
                  dsimp only [x_cur] at h1; rw [show kk' + 1 + (j - kk) = j by omega, if_neg (by omega)] at h1; exact h1
                have hsym : last_nz = s_eff := hlnz_iff.mpr hall0
                have ⟨_, hx0_0, _⟩ := hsym_zero hsym
                dsimp only [x_cur]; rw [show kk' + 1 + i.1 = kk by omega, if_pos rfl, hx0_0, zero_add]
                dsimp only [delta]; rw [if_pos hsym]; unfold symDelta; split_ifs <;> omega
              · have hi' := hsuf_pos ⟨i.1 - 1, by omega⟩ fun l hl => by
                  have hlt_l := l.isLt; have hlt_i : i.1 - 1 < l.1 := hl
                  have h1 := hi_top ⟨l.1 + 1, by omega⟩ (by change i.1 < l.1 + 1; omega)
                  dsimp only [x_cur] at h1; rw [show kk' + 1 + (l.1 + 1) = kk + 1 + l.1 by omega, if_neg (by omega)] at h1; exact h1
                dsimp only [x_cur]; rw [show kk' + 1 + i.1 = kk + 1 + (i.1 - 1) by omega, if_neg (by omega)]; exact hi'
            obtain ⟨w7, stC, cyC, bn1, fd1, bX1, V_child, cChild, hw7_pc, hw7_21, hw7_22, hw7_23, hw7_keep, hfwC, hbn1_le, hfd1, hbest_w7, hcompC, hVC, hstC, hcyC⟩ :=
              ih (by omega) w6 x_cur f_cur last_nz' bn fd bX hw6_pc
                ((hw6_keep .x20 (by simp)).trans hx20') hw6_21 ((hw6_keep .x22 (by simp)).trans hx22') hw6_23
                ((hw6_keep .x24 (by simp)).trans hx24') ((hw6_keep .x25 (by simp)).trans hx25')
                ((hw6_keep .x26 (by simp)).trans hx26') ((hw6_keep .x27 (by simp)).trans hx27')
                ((hw6_keep .x28 (by simp)).trans hx28')
                (by dsimp only [last_nz']; split_ifs <;> omega) (by dsimp only [last_nz']; split_ifs <;> omega) hlnz'_iff hy_pos_cur
                (enumSubtreeWrites_preserves_tables hs160 hkk hsp (hfw_w6.mono fun _ h => Or.inr (Or.inr (Or.inr ⟨kk, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩))) htab')
                hbest_w6
                (fun l hl1 hl2 => by
                  unfold readX128 w6XAddr; rw [hfw_w6.read_w6 (off := W6_X_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (by omega) hsp, hfw_w6.read_w6 (off := W6_X_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (by omega) hsp]
                  by_cases hlk : l = kk
                  · subst hlk; dsimp only [x_cur]; rw [if_pos rfl]; exact hxkm'
                  · dsimp only [x_cur]; rw [if_neg hlk]; exact hxs' l (by omega) hl2)
                hf_cur
                (by rw [hsum_fcur, enum_getMem_of_mem_eq hw6_mem]; simp only [w5, w4, getMem_setPC]; exact MachineState.getMem_setMem_eq)
                (by rw [hsum_fcur]; have := hbest'.1; omega)
            -- Backtrack `4602..4605 → 4606`: restore `x21 := kk`, `x23 := last_nz`!
            have cInc := w6_step_addi (regions := regs) (by decide) .x21 .x21 _ (w6_code_fp128Enum_at cfg 4602 252 rfl (by decide) _ rfl) w7 hw7_pc
              (val := BitVec.ofNat 64 kk) (by rw [hw7_21, signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add])
            let w8 := (w7.setReg .x21 (BitVec.ofNat 64 kk)).setPC (pcAt 4603)
            have cNotDone := w6_step_bge_lt (regions := regs) (by decide) .x21 .x20 _ (w6_code_fp128Enum_at cfg 4603 253 rfl (by decide) _ rfl) w8 rfl
              (by simp only [w8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x20), hw7_keep .x20 (by simp), hw6_keep .x20 (by simp), hx20']; rw [w6_enum_slt_small (by omega) (by omega)]; exact decide_eq_true hkk)
            have hrest23 : ∃ (w9 : State) (stP cyP : Nat), Cps (w6Image cfg) regs (w8.setPC (pcAt 4604)) w9 stP cyP ∧ w9.pc = pcAt 4606 ∧ w9.mem = w7.mem ∧
                w9.getReg .x21 = BitVec.ofNat 64 kk ∧ w9.getReg .x23 = BitVec.ofNat 64 last_nz ∧
                (∀ r, r = .x20 ∨ r = .x22 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → w9.getReg r = w7.getReg r) ∧
                stP ≤ 2 ∧ cyP ≤ 2 := by
              by_cases hhit : kk = last_nz'
              · have hsym_hit : last_nz = s_eff := by dsimp only [last_nz'] at hhit; split_ifs at hhit with h; exact h.1; omega
                have cEqL := w6_step_bne_eq (regions := regs) (by decide) .x21 .x23 _ (w6_code_fp128Enum_at cfg 4604 254 rfl (by decide) _ rfl) (w8.setPC (pcAt 4604)) rfl
                  (by simp only [w8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x23), hw7_23, hhit])
                have cRes := w6_step_addi (regions := regs) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4605 255 rfl (by decide) _ rfl) ((w8.setPC (pcAt 4604)).setPC (pcAt 4605)) rfl
                  (val := BitVec.ofNat 64 last_nz) (by simp only [w8, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x20), hw7_keep .x20 (by simp), hw6_keep .x20 (by simp), hx20', hsym_hit]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero])
                exact ⟨(((w8.setPC (pcAt 4604)).setPC (pcAt 4605)).setReg .x23 (BitVec.ofNat 64 last_nz)).setPC (pcAt 4606), 2, 2, cEqL.trans cRes, rfl,
                  by simp only [w8, mem_setPC, mem_setReg_eq],
                  by simp only [w8, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x23 ≠ .x21), getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
                  by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
                  fun r hr => by simp only [w8, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]),
                  by omega, by omega⟩
              · have hlnz_eq : last_nz' = last_nz := by dsimp only [last_nz'] at hhit ⊢; split_ifs at hhit ⊢ with h; exact absurd rfl hhit; rfl
                have hne_w : BitVec.ofNat 64 kk ≠ BitVec.ofNat 64 last_nz' := fun h => hhit (by
                  have := congrArg BitVec.toNat h; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by dsimp only [last_nz']; split_ifs <;> omega)] at this; exact this)
                have cNeL := w6_step_bne_ne (regions := regs) (target := 4606) (by decide) .x21 .x23 _ (w6_code_fp128Enum_at cfg 4604 254 rfl (by decide) _ rfl) (w8.setPC (pcAt 4604)) rfl
                  (by simp only [w8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x23), hw7_23]; exact hne_w) (by decide)
                exact ⟨(w8.setPC (pcAt 4604)).setPC (pcAt 4606), 1, 1, cNeL, rfl, by simp only [w8, mem_setPC, mem_setReg_eq],
                  by simp only [w8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
                  by simp only [w8, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x23), hw7_23, hlnz_eq],
                  fun r hr => by simp only [w8, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)]),
                  by omega, by omega⟩
            obtain ⟨w9, stP, cyP, cP, hw9_pc, hw9_mem, hw9_21, hw9_23, hw9_keep, hstP, hcyP⟩ := hrest23
            -- Advance `step_idx → step_idx + 1` (`4606 → 4501`)!
            have hne_c_gt := enumSubtreeWrites_ne_gt hs160 (show kk' < s_eff by omega)
            have hfw_preAdv : W6OnlyWrites heap v w9 (fun off => off = W6_PARTIAL_OFF + kk * 8 ∨ EnumSubtreeWrites s_eff kk' off) :=
              ((hfw_w6.mono fun _ h => Or.inl h).trans (hfwC.mono fun _ h => Or.inr h)).trans (W6OnlyWrites.of_mem_eq hw9_mem)
            obtain ⟨vN, stA, cyA, cAdv, hvN_pc, hvN_keep, hvN_8, hvN_16, hfwAdv, hvN_s1, hvN_x0, hstA, hcyA⟩ :=
              w6_enum_advance_at hs hkp hp kk last_nz s_eff step_idx hkk hlnz_le hs160 (by omega) x0 init_dir hx0_abs hdir_1 (BitVec.ofInt 64 fc)
                w9 hw9_pc
                ((hw9_keep .x20 (by simp)).trans ((hw7_keep .x20 (by simp)).trans ((hw6_keep .x20 (by simp)).trans hx20')))
                hw9_21 hw9_23
                ((hw9_keep .x24 (by simp)).trans ((hw7_keep .x24 (by simp)).trans ((hw6_keep .x24 (by simp)).trans hx24')))
                ((hw9_keep .x28 (by simp)).trans ((hw7_keep .x28 (by simp)).trans ((hw6_keep .x28 (by simp)).trans hx28')))
                (by unfold w6CenterAddr; rw [hfw_preAdv.read_w6 (off := W6_CENTER_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.1 kk 1 (by omega) hkk (by decide) h) hsp, hfw_preAdv.read_w6 (off := W6_CENTER_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.1 kk 0 (by omega) hkk (by decide) h) hsp]; exact hcm')
                (by unfold w6StepAddr; rw [hfw_preAdv.read_w6 (off := W6_STEP_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.2.1 kk 0 (by omega) hkk (by decide) h) hsp]; exact hs0')
                (by unfold w6StepAddr; rw [hfw_preAdv.read_w6 (off := W6_STEP_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.2.1 kk 1 (by omega) hkk (by decide) h) hsp]; exact hs1')
                (by unfold w6DirAddr; rw [hfw_preAdv.read_w6 (off := W6_DIR_OFF + kk * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.2.2.1 kk (by omega) hkk h) hsp]; exact hdm')
            have hfw_iter : W6OnlyWrites heap v vN (EnumSubtreeWrites s_eff kk) :=
              (hfw_preAdv.mono fun off h => by rcases h with rfl | h; exact Or.inr (Or.inr (Or.inr ⟨kk, le_rfl, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩)); exact enumSubtreeWrites_mono (by omega) h).trans
                (hfwAdv.mono fun off h => Or.inr (Or.inr (Or.inr ⟨kk, le_rfl, by rcases h with rfl | h; exact Or.inr (Or.inr (Or.inl ⟨1, by decide, rfl⟩)); exact Or.inl h⟩)))
            have hbest_vN : EnumBestInv vN heap s_eff B_word M_hi M_lo bn1 fd1 bX1 := by
              have hfwA_tot : W6OnlyWrites heap w7 vN (fun off => off = W6_STEP_OFF + (kk * 2 + 1) * 8 ∨ ∃ ww < 2, off = W6_X_OFF + (kk * 2 + ww) * 8) :=
                (W6OnlyWrites.of_mem_eq hw9_mem).trans hfwAdv
              rcases hbest_w7 with ⟨h1, h2, h3, h4, h5⟩
              refine ⟨h1, by rw [hfwA_tot.read_w6 (off := 104) (by omega) (by decide) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp]; exact h2,
                by rw [hfwA_tot.read_w6 (off := 112) (by omega) (by decide) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp]; exact h3, h4, fun hf => ?_⟩
              obtain ⟨a1, a2, a3, a4⟩ := h5 hf
              exact ⟨a1, fun l hl => by unfold readBestX128 w6BestXAddr; rw [hfwA_tot.read_w6 (off := W6_BESTX_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfwA_tot.read_w6 (off := W6_BESTX_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp]; exact a2 l hl, a3, a4⟩
            -- Recurse `ihF` at `step_idx + 1`!
            have hne_k := enumSubtreeWrites_ne_gt hs160 hkk
            obtain ⟨t, stR, cyR, bn', fd', bX', V_rest, cRest, ht_pc, ht_21, ht_22, ht_23, ht_keep, hfwR, hbn'_le, hfd', hbest_t, hcompR, hVR, hstR, hcyR⟩ :=
              ihF (step_idx + 1) (by omega) vN bn1 fd1 bX1 hvN_pc
                ((hvN_keep .x20 (by simp)).trans ((hw9_keep .x20 (by simp)).trans ((hw7_keep .x20 (by simp)).trans ((hw6_keep .x20 (by simp)).trans hx20'))))
                ((hvN_keep .x21 (by simp)).trans hw9_21)
                ((hvN_keep .x22 (by simp)).trans ((hw9_keep .x22 (by simp)).trans hw7_22))
                ((hvN_keep .x23 (by simp)).trans hw9_23)
                ((hvN_keep .x24 (by simp)).trans ((hw9_keep .x24 (by simp)).trans ((hw7_keep .x24 (by simp)).trans ((hw6_keep .x24 (by simp)).trans hx24'))))
                ((hvN_keep .x25 (by simp)).trans ((hw9_keep .x25 (by simp)).trans ((hw7_keep .x25 (by simp)).trans ((hw6_keep .x25 (by simp)).trans hx25'))))
                ((hvN_keep .x26 (by simp)).trans ((hw9_keep .x26 (by simp)).trans ((hw7_keep .x26 (by simp)).trans ((hw6_keep .x26 (by simp)).trans hx26'))))
                ((hvN_keep .x27 (by simp)).trans ((hw9_keep .x27 (by simp)).trans ((hw7_keep .x27 (by simp)).trans ((hw6_keep .x27 (by simp)).trans hx27'))))
                ((hvN_keep .x28 (by simp)).trans ((hw9_keep .x28 (by simp)).trans ((hw7_keep .x28 (by simp)).trans ((hw6_keep .x28 (by simp)).trans hx28'))))
                hvN_8 hvN_16
                (enumSubtreeWrites_preserves_tables hs160 hkk hsp hfw_iter htab') hbest_vN
                (fun l hl1 hl2 => by unfold readX128 w6XAddr; rw [hfw_iter.read_w6 (off := W6_X_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_k.1 l 1 hl1 hl2 (by decide)) hsp, hfw_iter.read_w6 (off := W6_X_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_k.1 l 0 hl1 hl2 (by decide)) hsp]; exact hxs' l hl1 hl2)
                (by unfold w6PartialAddr; rw [hfw_iter.read_w6 (off := W6_PARTIAL_OFF + (kk + 1) * 8) (by omega) (by omega) (hne_k.2.2.2.2 (kk + 1) (by omega) (by omega)) hsp]; exact hpm')
                (by unfold w6CenterAddr; rw [hfwAdv.read_w6 (off := W6_CENTER_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfwAdv.read_w6 (off := W6_CENTER_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfw_preAdv.read_w6 (off := W6_CENTER_OFF + (kk * 2 + 1) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.1 kk 1 (by omega) hkk (by decide) h) hsp, hfw_preAdv.read_w6 (off := W6_CENTER_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.1 kk 0 (by omega) hkk (by decide) h) hsp]; exact hcm')
                (by unfold w6StepAddr; rw [hfwAdv.read_w6 (off := W6_STEP_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfw_preAdv.read_w6 (off := W6_STEP_OFF + (kk * 2 + 0) * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.2.1 kk 0 (by omega) hkk (by decide) h) hsp]; exact hs0')
                hvN_s1
                (by unfold w6DirAddr; rw [hfwAdv.read_w6 (off := W6_DIR_OFF + kk * 8) (by omega) (by omega) (by rintro (h | ⟨ww, _, h⟩) <;> omega) hsp, hfw_preAdv.read_w6 (off := W6_DIR_OFF + kk * 8) (by omega) (by omega) (by rintro (h | h); omega; exact hne_c_gt.2.2.2.1 kk (by omega) hkk h) hsp]; exact hdm')
                hvN_x0
            -- Combine Finsets `V_tot`: at `j = kk`, `insert y_cur (V_rest kk)`; at `j ≤ kk'`, `V_child j ∪ V_rest j`!
            let y_cur : Fin (s_eff - kk) → ℤ := fun i => x_cur (kk + i.1)
            have hy_ell : EnumEllipsoid s_eff b_sq R2 μ kk y_cur :=
              enumEllipsoid_of_q56 ht (by omega) hf_cur (by rw [hsum_fcur]; have := hbest'.1; omega)
            let V_tot : ∀ j, j ≤ kk → Finset (Fin (s_eff - j) → ℤ) := fun j hj =>
              if hjk : j = kk then hjk ▸ insert y_cur (V_rest kk le_rfl)
              else V_child j (by omega) ∪ V_rest j hj
            have hsum_w : ∀ (W : Nat → Nat),
                ∑ j : Fin (kk + 1), W j.1 * (V_tot j.1 (by omega)).card =
                W kk + (∑ j : Fin (kk' + 1), W j.1 * (V_child j.1 (by omega)).card) +
                  ∑ j : Fin (kk + 1), W j.1 * (V_rest j.1 (by omega)).card := by
              intro W
              rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := fun j : Fin (kk + 1) => W j.1 * (V_rest j.1 (by omega)).card)]
              have hlast : (V_tot (Fin.last kk).1 (by omega)).card = 1 + (V_rest kk le_rfl).card := by
                change (V_tot kk le_rfl).card = 1 + (V_rest kk le_rfl).card
                dsimp only [V_tot]; rw [dif_pos rfl]
                have hnot : y_cur ∉ V_rest kk le_rfl := fun hm => by
                  obtain ⟨_, ⟨t', ht', heq⟩, _, _⟩ := hVR kk le_rfl y_cur hm
                  have h0eq : x0 + delta step_idx = x0 + delta t' := by
                    have h1 : y_cur ⟨kk - kk, by omega⟩ = x0 + delta step_idx := by dsimp only [y_cur, x_cur]; simp
                    exact h1.symm.trans heq
                  have := hdelta_inj step_idx t' (by omega); omega
                rw [Finset.card_insert_of_notMem hnot, Nat.add_comm]
              have hcast : ∑ i : Fin kk, W i.castSucc.1 * (V_tot i.castSucc.1 (by omega)).card =
                  (∑ i : Fin (kk' + 1), W i.1 * (V_child i.1 (by omega)).card) +
                    ∑ i : Fin kk, W i.castSucc.1 * (V_rest i.castSucc.1 (by omega)).card := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun i _ => ?_
                have hne : i.1 ≠ kk := by omega
                change W i.1 * (V_tot i.1 (by omega)).card = W i.1 * (V_child i.1 (by omega)).card + W i.1 * (V_rest i.1 (by omega)).card
                dsimp only [V_tot]; rw [dif_neg hne, ← Nat.mul_add]
                congr 1
                refine Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun y h1 h2 => ?_)
                have h1k := (hVC i.1 (by omega) y h1).1 ⟨kk - i.1, by omega⟩ (by dsimp; omega)
                obtain ⟨_, ⟨t', ht', h2k⟩, _, _⟩ := hVR i.1 (by omega) y h2
                have h1k' : y ⟨kk - i.1, by omega⟩ = x0 + delta step_idx := by
                  rw [h1k]; dsimp only [x_cur]; rw [show i.1 + (kk - i.1) = kk by omega, if_pos rfl]
                have := hdelta_inj step_idx t' (by omega); omega
              change (∑ i : Fin kk, W i.castSucc.1 * (V_tot i.castSucc.1 (by omega)).card) + W kk * (V_tot (Fin.last kk).1 (by omega)).card = _
              rw [hcast, hlast, Nat.mul_add, Nat.mul_one]
              change _ = W kk + (∑ j : Fin (kk' + 1), W j.1 * (V_child j.1 (by omega)).card) +
                ((∑ i : Fin kk, W i.castSucc.1 * (V_rest i.castSucc.1 (by omega)).card) + W kk * (V_rest kk le_rfl).card)
              omega
            have hWst_kk : enumDepthSteps s_eff kk = 43 * (s_eff - kk) + 320 := by unfold enumDepthSteps; simp [show kk ≠ 0 by omega]
            have hWcy_kk : enumDepthCycles s_eff kk = 50 * (s_eff - kk) + 350 := by unfold enumDepthCycles; simp [show kk ≠ 0 by omega]
            refine ⟨t, _, _, bn', fd', bX', V_tot,
              (((((((((((cT.trans cAddP).trans cLdP).trans cSumP).trans cNoPr).trans cSdPk).trans cDesc).trans cD).trans cChild).trans cInc).trans cNotDone).trans cP).trans (cAdv.trans cRest),
              ht_pc, ht_21, ht_22, ht_23,
              fun r hr => (ht_keep r hr).trans ((hvN_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans ((hw9_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)).trans ((hw7_keep r hr).trans (hw6_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp))))),
              hfw_iter.trans hfwR, le_trans hbn'_le hbn1_le, fun hf => hfd' (hfd1 hf), hbest_t, ?_, ?_,
              by rw [hsum_w (enumDepthSteps s_eff), hWst_kk]; omega,
              by rw [hsum_w (enumDepthCycles s_eff), hWcy_kk]; omega⟩
            · intro t_y y fy hge hyk hys hnz hsym_c hfy
              by_cases heq : t_y = step_idx
              · subst heq
                have hleC := hcompC y fy
                  (fun j hj1 hjs => by
                    by_cases hjk : j = kk
                    · subst hjk; dsimp only [x_cur]; rw [if_pos rfl]; exact hyk
                    · dsimp only [x_cur]; rw [if_neg hjk]; exact hys j (by omega) hjs)
                  hnz
                  (fun hlnz' j hjk' hall => by
                    have hsym_p : last_nz = s_eff := by dsimp only [last_nz'] at hlnz'; split_ifs at hlnz'; omega; exact hlnz'
                    have hyk0 : y kk = 0 := by
                      dsimp only [last_nz'] at hlnz'; split_ifs at hlnz' with h
                      · omega
                      · by_contra hynz; exact h ⟨hsym_p, by dsimp only [x_cur]; rw [if_pos rfl]; rwa [← hyk]⟩
                    exact hsym_c hsym_p j (by omega) fun l hjl hlk => by
                      by_cases hle : l = kk
                      · subst hle; exact hyk0
                      · exact hall l hjl (by omega))
                  hfy
                exact le_trans hbn'_le hleC
              · exact hcompR t_y y fy (by omega) hyk hys hnz hsym_c hfy
            · intro j hj y hy
              by_cases hjk : j = kk
              · subst hjk
                dsimp only [V_tot] at hy; rw [dif_pos rfl] at hy
                rcases Finset.mem_insert.mp hy with rfl | hm
                · refine ⟨fun i hi => by dsimp only [y_cur, x_cur]; rw [if_neg (by omega)], ⟨step_idx, le_rfl, by dsimp only [y_cur, x_cur]; simp⟩, hy_ell, hy_pos_cur⟩
                · obtain ⟨h1, ⟨t', ht', h2⟩, h3, h4⟩ := hVR kk le_rfl y hm
                  exact ⟨h1, ⟨t', by omega, h2⟩, h3, h4⟩
              · dsimp only [V_tot] at hy; rw [dif_neg hjk] at hy
                rcases Finset.mem_union.mp hy with hm | hm
                · obtain ⟨h1, h3, h4⟩ := hVC j (by omega) y hm
                  refine ⟨fun i hi => by have := h1 i (by omega); dsimp only [x_cur] at this; rwa [if_neg (by omega)] at this,
                    ⟨step_idx, le_rfl, by have := h1 ⟨kk - j, by omega⟩ (by dsimp; omega); dsimp only [x_cur] at this; rw [show j + (kk - j) = kk by omega, if_pos rfl] at this; exact this⟩, h3, h4⟩
                · obtain ⟨h1, ⟨t', ht', h2⟩, h3, h4⟩ := hVR j hj y hm
                  exact ⟨h1, ⟨t', by omega, h2⟩, h3, h4⟩
          · -- Pruned at `4571` (`bn ≤ newPar`)!
            have cPr := w6_step_bgeu_ge (regions := regs) (target := 4602) (by decide) .x10 .x22 _ (w6_code_fp128Enum_at cfg 4571 221 rfl (by decide) _ rfl) w3 rfl
              (by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x22 (by simp)).trans hx22', hult_eq]; exact decide_eq_false hlt_bn) (by decide)
            refine ⟨w3.setPC (pcAt 4602), _, _, bn, fd, bX, fun _ _ => ∅, ((((cT.trans cAddP).trans cLdP).trans cSumP).trans cPr), rfl,
              by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x21 (by simp)).trans hx21'],
              by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x22 (by simp)).trans hx22'],
              by simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, (hwkeep .x23 (by simp)).trans hx23'],
              fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [w3, w2, w1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte] <;> exact hwkeep _ (by simp),
              W6OnlyWrites.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq, hwmem]), le_rfl, id,
              hbest_w.of_mem_eq (by simp only [w3, w2, w1, mem_setPC, mem_setReg_eq]),
              ?_, fun _ _ _ h => absurd h (Finset.notMem_empty _), by simp; omega, by simp; omega⟩
            intro t_y y fy hge hyk hys _ _ hfy
            have hle := hcomple_of_prune t_y y fy hge hyk hys hfy
            rw [hopt] at hle; omega
    -- Launch `hhoriz` at `fuel = 2^19, step_idx = 0`!
    have hne_k := enumSubtreeWrites_ne_gt hs160 hkk
    have hbest_v0 : EnumBestInv v0 heap s_eff B_word M_hi M_lo bestNorm found bestX := by
      have hne_e : ∀ off, (off = 104 ∨ off = 112 ∨ ∃ q ww, q < s_eff ∧ ww < 2 ∧ off = W6_BESTX_OFF + (q * 2 + ww) * 8) →
          ¬ ((∃ w < 2, off = W6_CENTER_OFF + (kk * 2 + w) * 8) ∨ (∃ w < 2, off = W6_STEP_OFF + (kk * 2 + w) * 8) ∨ off = W6_DIR_OFF + kk * 8 ∨ (∃ w < 2, off = W6_X_OFF + (kk * 2 + w) * 8)) := by
        intro off h1 h2; rcases h1 with rfl|rfl|⟨q, ww, hq, hw, rfl⟩ <;> rcases h2 with ⟨w, _, h⟩|⟨w, _, h⟩|h|⟨w, _, h⟩ <;> omega
      rcases hbest with ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, by rw [hfwE.read_w6 (off := 104) (by omega) (by decide) (hne_e 104 (Or.inl rfl)) hsp]; exact h2,
        by rw [hfwE.read_w6 (off := 112) (by omega) (by decide) (hne_e 112 (Or.inr (Or.inl rfl))) hsp]; exact h3, h4, fun hf => ?_⟩
      obtain ⟨a1, a2, a3, a4⟩ := h5 hf
      exact ⟨a1, fun l hl => by unfold readBestX128 w6BestXAddr; rw [hfwE.read_w6 (off := W6_BESTX_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_e _ (Or.inr (Or.inr ⟨l, 1, hl, by decide, rfl⟩))) hsp, hfwE.read_w6 (off := W6_BESTX_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_e _ (Or.inr (Or.inr ⟨l, 0, hl, by decide, rfl⟩))) hsp]; exact a2 l hl, a3, a4⟩
    obtain ⟨t, stH, cyH, bn', fd', bX', V, cH, ht_pc, ht_21, ht_22, ht_23, ht_keep, hfwH, hbn', hfd', hbest_t, hcompH, hV, hstH, hcyH⟩ :=
      hhoriz (2 ^ 19 + 1) 0 rfl v0 bestNorm found bestX hv0_pc
        ((hv0_keep .x20 (by simp)).trans hx20) ((hv0_keep .x21 (by simp)).trans hx21)
        ((hv0_keep .x22 (by simp)).trans hx22) ((hv0_keep .x23 (by simp)).trans hx23)
        ((hv0_keep .x24 (by simp)).trans hx24) ((hv0_keep .x25 (by simp)).trans hx25)
        ((hv0_keep .x26 (by simp)).trans hx26) ((hv0_keep .x27 (by simp)).trans hx27)
        ((hv0_keep .x28 (by simp)).trans hx28) hv0_8 (by rw [hdelta0]; exact hv0_16)
        (enumSubtreeWrites_preserves_tables hs160 hkk hsp hfwE_sub htab) hbest_v0
        (fun l hl1 hl2 => by unfold readX128 w6XAddr; rw [hfwE_sub.read_w6 (off := W6_X_OFF + (l * 2 + 1) * 8) (by omega) (by omega) (hne_k.1 l 1 hl1 hl2 (by decide)) hsp, hfwE_sub.read_w6 (off := W6_X_OFF + (l * 2 + 0) * 8) (by omega) (by omega) (hne_k.1 l 0 hl1 hl2 (by decide)) hsp]; exact hxsuf l hl1 hl2)
        (by unfold w6PartialAddr; rw [hfwE_sub.read_w6 (off := W6_PARTIAL_OFF + (kk + 1) * 8) (by omega) (by omega) (hne_k.2.2.2.2 (kk + 1) (by omega) (by omega)) hsp]; exact hpar_m)
        hv0_cen hv0_s0 (by rw [hdelta0]; exact hv0_s1) hv0_dir (by rw [hdelta0]; exact hv0_x0)
    refine ⟨t, stE + stH, cyE + cyH, bn', fd', bX', V, cEnt.trans cH, ht_pc, ht_21, ht_22, ht_23,
      fun r hr => (ht_keep r hr).trans (hv0_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp)),
      hfwE_sub.trans hfwH, hbn', hfd', hbest_t, ?_, fun j hj y hy => ⟨(hV j hj y hy).1, (hV j hj y hy).2.2.1, (hV j hj y hy).2.2.2⟩,
      by omega, by omega⟩
    intro y fy hys hnz hsym_c hfy
    have ⟨t_y, hty_eq⟩ : ∃ t_y : Nat, y kk = x0 + delta t_y := by
      by_cases hsym : last_nz = s_eff
      · have ⟨_, hx0_0, _⟩ := hsym_zero hsym
        have hyk_ge0 : 0 ≤ y kk := hsym_c hsym kk le_rfl (fun _ h1 h2 => by omega)
        refine ⟨(y kk).toNat, ?_⟩
        dsimp only [delta]; rw [if_pos hsym, hx0_0, zero_add]; unfold symDelta; rw [if_neg (by omega)]; omega
      · obtain ⟨t_y, hty⟩ := zigzagDelta_surj hdir_1 (y kk - x0)
        exact ⟨t_y, by dsimp only [delta]; rw [if_neg hsym, hty]; omega⟩
    exact hcompH t_y y fy (Nat.zero_le _) hty_eq hys hnz hsym_c hfy

/-- Top-level `fn_fp128_enum` certification (`LBL_fn_fp128_enum = 4350` → `retPC`):
proves soundness, completeness (`≤ trueNorm(v) + 2^{-21}`), `W6OnlyWrites ... EnumWrites`,
and exact node/cycle bound from any ellipsoid cardinality upper bound `N_max`! -/
theorem w6_fp128_enum_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s_eff : Nat} {N_cap : Nat → Nat} {b_sq : Nat → ℝ} {R2 : ℝ} {μ : Nat → Nat → ℝ}
    {B_word : Nat → Word} {M_hi M_lo : Nat → Nat → Word}
    (ht : EnumTablesOk s_eff b_sq R2 μ B_word M_hi M_lo)
    (hN : ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ), (∀ y ∈ T, EnumEllipsoid s_eff b_sq R2 μ j y) → T.card ≤ N_cap j)
    (u : State) (retPC : Word)
    (hpc : u.pc = pcAt LBL_fn_fp128_enum)
    (hx1 : u.getReg .x1 = retPC) (hret_even : retPC &&& ~~~1#64 = retPC)
    (hx28 : u.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hs_mem : u.getMem (w6Addr (w6Heap cfg p k a b) 184) = BitVec.ofNat 64 s_eff)
    (htab : EnumTablesMem u (w6Heap cfg p k a b) s_eff B_word M_hi M_lo) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    ∃ (t : State) (st cy : Nat) (bestNorm : Nat) (found : Bool) (bestX : Nat → Int),
      Cps (w6Image cfg) regs u t st cy ∧
      t.pc = retPC ∧
      t.getReg .x28 = u.getReg .x28 ∧ t.getReg .x29 = u.getReg .x29 ∧ t.getReg .x30 = u.getReg .x30 ∧
      W6OnlyWrites heap u t EnumWrites ∧
      bestNorm ≤ enumBestInit s_eff ∧
      t.getMem (w6Addr heap 104) = BitVec.ofNat 64 bestNorm ∧
      t.getMem (w6Addr heap 112) = (if found then 1#64 else 0#64) ∧
      (found = true →
        (∀ l < s_eff, readBestX128 t heap l = bestX l) ∧
        (∃ l < s_eff, bestX l ≠ 0) ∧
        |enumTruePartial b_sq R2 μ bestX 0 s_eff - (bestNorm : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff ∧
        enumTruePartial b_sq R2 μ bestX 0 s_eff ≤ 1 + enumEllipSlack s_eff) ∧
      (∀ v : Nat → Int, (∃ l < s_eff, v l ≠ 0) → enumTruePartial b_sq R2 μ v 0 s_eff ≤ 1 →
        found = true ∧ enumTruePartial b_sq R2 μ bestX 0 s_eff ≤ enumTruePartial b_sq R2 μ v 0 s_eff + 2 * enumErrBound s_eff) ∧
      st ≤ w6EnumCyFn s_eff N_cap ∧
      cy ≤ w6EnumCyFn s_eff N_cap := by
  intro heap regs
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := (hs.layout_facts hkp hp).2.2.2.1
  have hhev := w6_extra_bytes_val
  have hs1 := ht.hs1; have hs146 := ht.hs155; have hs160 : s_eff ≤ 180 := by omega
  have hX_off : W6_X_OFF = 602288 := rfl; have hP_off : W6_PARTIAL_OFF = 616112 := rfl; have hE_off : W6_EUCLID_OFF = 617656 := rfl
  -- Prologue `4350..4371`
  have c0 := w6_step_sd (regions := regs) (by decide) .x28 .x1 _ (w6_code_fp128Enum_at cfg 4350 0 rfl (by decide) _ rfl) u hpc
    (addr := w6Addr heap 176) (val := retPC) (by rw [hx28, signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
    (hs.w6_rw hkp hp (off := 176) (by omega) (by decide)) hx1
  let s1 := (u.setMem (w6Addr heap 176) retPC).setPC (pcAt 4351)
  have c1 := w6_step_ld (regions := regs) (by decide) .x20 .x28 _ (w6_code_fp128Enum_at cfg 4351 1 rfl (by decide) _ rfl) s1 rfl
    (addr := w6Addr heap 184) (val := BitVec.ofNat 64 s_eff)
    (by simp only [s1, getReg_setPC, getReg_setMem, hx28]; rw [signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
    (hs.w6_rw hkp hp (off := 184) (by omega) (by decide))
    (by simp only [s1, getMem_setPC]; rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (o1 := 184) (o2 := 176) (by omega) (by omega) (by decide) hsp)]; exact hs_mem)
  let s2 := (s1.setReg .x20 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4352)
  have c2 := w6_step_sd (regions := regs) (by decide) .x28 .x0 _ (w6_code_fp128Enum_at cfg 4352 2 rfl (by decide) _ rfl) s2 rfl
    (addr := w6Addr heap 112) (val := 0#64)
    (by simp only [s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x20 ≠ .x28), hx28]; rw [signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
    (hs.w6_rw hkp hp (off := 112) (by omega) (by decide)) (by rw [getReg_x0])
  let s3 := (s2.setMem (w6Addr heap 112) 0#64).setPC (pcAt 4353)
  -- Wave-14 Site-1 Stub (`4353` LUI, `4354` JAL x2 -> `6547..6565`, `4355..4357` se_5_3): sets `x22 := enumBestInit s_eff`!
  have hs3_20 : s3.getReg .x20 = BitVec.ofNat 64 s_eff := by
    simp only [s3, s2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  let lui256 : Word := ((BitVec.ofNat 20 256).zeroExtend 32 <<< 12).signExtend 64
  let lui258 : Word := ((BitVec.ofNat 20 258).zeroExtend 32 <<< 12).signExtend 64
  have c3_lui := w6_step_lui (regions := regs) (by decide) .x22 (BitVec.ofNat 20 256)
    (w6_code_fp128Enum_at cfg 4353 3 rfl (by decide) _ rfl) s3 rfl (val := lui256) rfl
  let s3a := (s3.setReg .x22 lui256).setPC (pcAt 4354)
  have c3_jal := w6_step_jal_x2 (regions := regs) (target := 6547) (by decide) (BitVec.ofNat 21 8772)
    (w6_code_fp128Enum_at cfg 4354 4 rfl (by decide) _ rfl) s3a rfl (by decide)
  let s3b := (s3a.setReg .x2 (pcAt 4355)).setPC (pcAt 6547)
  have c3_126 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
    (w6_code_w8Stubs_at cfg 6547 0 rfl (by decide) _ rfl) s3b rfl
    (val := BitVec.ofNat 64 126) (by rw [getReg_x0, BitVec.zero_add]; decide)
  let s3c := (s3b.setReg .x3 (BitVec.ofNat 64 126)).setPC (pcAt 6548)
  have hs3c_20 : s3c.getReg .x20 = BitVec.ofNat 64 s_eff := by
    simp only [s3c, s3b, s3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3_20]
  have hs3c_22 : s3c.getReg .x22 = lui256 := by
    simp only [s3c, s3b, s3a, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hs3c_2 : s3c.getReg .x2 = pcAt 4355 := by
    simp only [s3c, s3b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hslt_126 : BitVec.slt (BitVec.ofNat 64 s_eff) (BitVec.ofNat 64 126) = decide (s_eff < 126) := by
    have h1 : (BitVec.ofNat 64 s_eff).toInt = (s_eff : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    have h2 : (BitVec.ofNat 64 126).toInt = ((126 : Nat) : Int) := by decide
    rw [BitVec.slt, h1, h2]; simp
  have hslt_173 : BitVec.slt (BitVec.ofNat 64 s_eff) (BitVec.ofNat 64 173) = decide (s_eff < 173) := by
    have h1 : (BitVec.ofNat 64 s_eff).toInt = (s_eff : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
    have h2 : (BitVec.ofNat 64 173).toInt = ((173 : Nat) : Int) := by decide
    rw [BitVec.slt, h1, h2]; simp
  have hstub_res : ∃ (s3r : State) (stS cyS : Nat),
      Cps (w6Image cfg) regs s3c s3r stS cyS ∧
      s3r.pc = pcAt 4355 ∧
      s3r.mem = s3.mem ∧
      s3r.getReg .x22 =
        (if s_eff ≤ 125 then lui256 + signExtend12 (BitVec.ofNat 12 4)
         else if s_eff ≤ 172 then lui256 + signExtend12 (BitVec.ofNat 12 1120)
         else lui258) ∧
      (∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x22 → s3r.getReg r = s3.getReg r) ∧
      stS ≤ 7 ∧ cyS ≤ 7 := by
    by_cases h125 : s_eff ≤ 125
    · have cBr := w6_step_blt_lt (regions := regs) (target := 6551) (by decide) .x20 .x3 _
        (w6_code_w8Stubs_at cfg 6548 1 rfl (by decide) _ rfl) s3c rfl
        (by rw [hs3c_20, show s3c.getReg .x3 = BitVec.ofNat 64 126 by simp only [s3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte], hslt_126]; exact decide_eq_true (by omega)) (by decide)
      let s3d := s3c.setPC (pcAt 6551)
      have cAd := w6_step_addi (regions := regs) (by decide) .x22 .x22 _
        (w6_code_w8Stubs_at cfg 6551 4 rfl (by decide) _ rfl) s3d rfl
        (val := lui256 + signExtend12 (BitVec.ofNat 12 4)) (by simp only [s3d, getReg_setPC, hs3c_22])
      let s3e := (s3d.setReg .x22 (lui256 + signExtend12 (BitVec.ofNat 12 4))).setPC (pcAt 6552)
      have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x2
        (w6_code_w8Stubs_at cfg 6552 5 rfl (by decide) _ rfl) s3e rfl
        (by simp only [s3e, s3d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3c_2]) (pcAt_even 4355)
      refine ⟨s3e.setPC (pcAt 4355), 3, 3, (cBr.trans cAd).trans cRet, rfl,
        by simp only [s3e, s3d, s3c, s3b, s3a, mem_setPC, mem_setReg_eq],
        by rw [if_pos h125]; simp only [s3e, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
        fun r h2 h3 h22 => by simp only [s3e, s3d, s3c, s3b, s3a, getReg_setPC, getReg_setReg_ne _ _ _ h22.symm, getReg_setReg_ne _ _ _ h3.symm, getReg_setReg_ne _ _ _ h2.symm],
        by decide, by decide⟩
    · have cBr := w6_step_blt_ge (regions := regs) (by decide) .x20 .x3 _
        (w6_code_w8Stubs_at cfg 6548 1 rfl (by decide) _ rfl) s3c rfl
        (by rw [hs3c_20, show s3c.getReg .x3 = BitVec.ofNat 64 126 by simp only [s3c, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte], hslt_126]; exact decide_eq_false (by omega))
      let s3d := s3c.setPC (pcAt 6549)
      have cJ := w6_step_jal_x0 (regions := regs) (target := 6559) (by decide) (BitVec.ofNat 21 40)
        (w6_code_w8Stubs_at cfg 6549 2 rfl (by decide) _ rfl) s3d rfl (by decide)
      let s3e := s3d.setPC (pcAt 6559)
      have c173 := w6_step_addi (regions := regs) (by decide) .x3 .x0 _
        (w6_code_w8Stubs_at cfg 6559 12 rfl (by decide) _ rfl) s3e rfl
        (val := BitVec.ofNat 64 173) (by rw [getReg_x0, BitVec.zero_add]; decide)
      let s3f := (s3e.setReg .x3 (BitVec.ofNat 64 173)).setPC (pcAt 6560)
      have hs3f_20 : s3f.getReg .x20 = BitVec.ofNat 64 s_eff := by
        simp only [s3f, s3e, s3d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3c_20]
      have hs3f_22 : s3f.getReg .x22 = lui256 := by
        simp only [s3f, s3e, s3d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3c_22]
      have hs3f_2 : s3f.getReg .x2 = pcAt 4355 := by
        simp only [s3f, s3e, s3d, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3c_2]
      by_cases h172 : s_eff ≤ 172
      · have cBr2 := w6_step_blt_lt (regions := regs) (target := 6563) (by decide) .x20 .x3 _
          (w6_code_w8Stubs_at cfg 6560 13 rfl (by decide) _ rfl) s3f rfl
          (by rw [hs3f_20, show s3f.getReg .x3 = BitVec.ofNat 64 173 by simp only [s3f, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte], hslt_173]; exact decide_eq_true (by omega)) (by decide)
        let s3g := s3f.setPC (pcAt 6563)
        have cAd1 := w6_step_addi (regions := regs) (by decide) .x22 .x22 _
          (w6_code_w8Stubs_at cfg 6563 16 rfl (by decide) _ rfl) s3g rfl
          (val := lui256 + signExtend12 (BitVec.ofNat 12 1120)) (by simp only [s3g, getReg_setPC, hs3f_22])
        let s3h := (s3g.setReg .x22 (lui256 + signExtend12 (BitVec.ofNat 12 1120))).setPC (pcAt 6564)
        have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x2
          (w6_code_w8Stubs_at cfg 6564 17 rfl (by decide) _ rfl) s3h rfl
          (by simp only [s3h, s3g, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3f_2]) (pcAt_even 4355)
        refine ⟨s3h.setPC (pcAt 4355), _, _, ((((cBr.trans cJ).trans c173).trans cBr2).trans cAd1).trans cRet, rfl,
          by simp only [s3h, s3g, s3f, s3e, s3d, s3c, s3b, s3a, mem_setPC, mem_setReg_eq],
          by rw [if_neg h125, if_pos h172]; simp only [s3h, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          fun r h2 h3 h22 => by simp only [s3h, s3g, s3f, s3e, s3d, s3c, s3b, s3a, getReg_setPC, getReg_setReg_ne _ _ _ h22.symm, getReg_setReg_ne _ _ _ h3.symm, getReg_setReg_ne _ _ _ h2.symm],
          by decide, by decide⟩
      · have cBr2 := w6_step_blt_ge (regions := regs) (by decide) .x20 .x3 _
          (w6_code_w8Stubs_at cfg 6560 13 rfl (by decide) _ rfl) s3f rfl
          (by rw [hs3f_20, show s3f.getReg .x3 = BitVec.ofNat 64 173 by simp only [s3f, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte], hslt_173]; exact decide_eq_false (by omega))
        let s3g := s3f.setPC (pcAt 6561)
        have cLui := w6_step_lui (regions := regs) (by decide) .x22 (BitVec.ofNat 20 258)
          (w6_code_w8Stubs_at cfg 6561 14 rfl (by decide) _ rfl) s3g rfl (val := lui258) rfl
        let s3h := (s3g.setReg .x22 lui258).setPC (pcAt 6562)
        have cRet := w6_step_jalr_x0 (regions := regs) (by decide) .x2
          (w6_code_w8Stubs_at cfg 6562 15 rfl (by decide) _ rfl) s3h rfl
          (by simp only [s3h, s3g, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs3f_2]) (pcAt_even 4355)
        refine ⟨s3h.setPC (pcAt 4355), _, _, ((((cBr.trans cJ).trans c173).trans cBr2).trans cLui).trans cRet, rfl,
          by simp only [s3h, s3g, s3f, s3e, s3d, s3c, s3b, s3a, mem_setPC, mem_setReg_eq],
          by rw [if_neg h125, if_neg h172]; simp only [s3h, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
          fun r h2 h3 h22 => by simp only [s3h, s3g, s3f, s3e, s3d, s3c, s3b, s3a, getReg_setPC, getReg_setReg_ne _ _ _ h22.symm, getReg_setReg_ne _ _ _ h3.symm, getReg_setReg_ne _ _ _ h2.symm],
          by decide, by decide⟩
  obtain ⟨s3r, stS, cyS, c3_stub, hs3r_pc, hs3r_mem, hs3r_22, hs3r_keep, hstS, hcyS⟩ := hstub_res
  have c3_sh := w6_cps_alu_slice (regions := regs) se_5_3 (by decide) (w6_code_slice_fp128Enum cfg 5 3 (by decide) se_5_3 se_5_3_eq) (by decide) s3r hs3r_pc
  obtain ⟨s4, hs4_def⟩ : ∃ s4 : State, s4 = (execAluList s3r se_5_3).setPC (pcAt 4358) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4358)) _ _ at c3_sh; rw [← hs4_def] at c3_sh
  have c3 := (((c3_lui.trans c3_jal).trans c3_126).trans c3_stub).trans c3_sh
  have hs4_mem : s4.mem = s3.mem := by rw [hs4_def, mem_setPC, mem_execAluList, hs3r_mem]
  have hs4_22 : s4.getReg .x22 = BitVec.ofNat 64 (enumBestInit s_eff) := by
    rw [hs4_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs3r_22]
    unfold enumBestInit; split_ifs
    · exact w6_best_init_lo_const
    · exact w6_best_init_mid_const
    · exact w6_best_init_hi_const
  have hs4_keep : ∀ r, r ≠ .x2 → r ≠ .x3 → r ≠ .x22 → s4.getReg r = s3.getReg r := fun r h2 h3 h22 => by
    rw [hs4_def, getReg_setPC, getReg_execAluList_not_mem _ se_5_3 r (by simp [se_5_3, aluDestReg, h22])]; exact hs3r_keep r h2 h3 h22
  have c4 := w6_step_sd (regions := regs) (by decide) .x28 .x22 _ (w6_code_fp128Enum_at cfg 4358 8 rfl (by decide) _ rfl) s4 (by rw [hs4_def, pc_setPC])
    (addr := w6Addr heap 104) (val := BitVec.ofNat 64 (enumBestInit s_eff))
    (by rw [hs4_keep .x28 (by decide) (by decide) (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ne _ _ _ (by decide : Reg.x20 ≠ .x28), hx28]; rw [signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
    (hs.w6_rw hkp hp (off := 104) (by omega) (by decide)) hs4_22
  let s5 := (s4.setMem (w6Addr heap 104) (BitVec.ofNat 64 (enumBestInit s_eff))).setPC (pcAt 4359)
  have c5 := w6_cps_alu_slice (regions := regs) se_9_13 (by decide) (w6_code_slice_fp128Enum cfg 9 13 (by decide) se_9_13 se_9_13_eq) (by decide) s5 rfl
  obtain ⟨s6, hs6_def⟩ : ∃ s6 : State, s6 = (execAluList s5 se_9_13).setPC (pcAt 4372) := ⟨_, rfl⟩
  change Cps _ _ _ ((execAluList _ _).setPC (pcAt 4372)) _ _ at c5; rw [← hs6_def] at c5
  have hs5_28 : s5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    simp only [s5, getReg_setPC, getReg_setMem]; rw [hs4_keep .x28 (by decide) (by decide) (by decide)]; simp only [s3, s2, s1, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28]; rfl
  have hs6_2 : s6.getReg .x2 = BitVec.ofNat 64 0 := by rw [hs6_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, getReg_x0, reduceCtorEq, ↓reduceIte]; decide
  have hs6_24 : s6.getReg .x24 = w6Addr heap W6_X_OFF := by rw [hs6_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs5_28, w6_x_off_const]; rw [← w6Addr_eq_base_add]
  have hs6_25 : s6.getReg .x25 = w6Addr heap W6_B_OFF := by rw [hs6_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs5_28, w6_b_off_const]; rw [← w6Addr_eq_base_add]
  have hs6_26 : s6.getReg .x26 = w6Addr heap W6_PARTIAL_OFF := by rw [hs6_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs5_28, w6_partial_off_const]; rw [← w6Addr_eq_base_add]
  have hs6_27 : s6.getReg .x27 = w6Addr heap W6_MU_OFF := by rw [hs6_def]; simp only [getReg_setPC, execAluList, getReg_execAlu1_ite, getReg_setReg_ite, aluDestReg, aluVal, reduceCtorEq, ↓reduceIte, hs5_28, w6_mu_off_const]; rw [← w6Addr_eq_base_add]
  have hs6_keep : ∀ r, r = .x20 ∨ r = .x22 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30 → s6.getReg r = s5.getReg r := fun r hr => by
    rw [hs6_def, getReg_setPC]; exact getReg_execAluList_not_mem _ se_9_13 r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide)
  have hfw_pre : W6OnlyWrites heap u s6 (fun off => off ∈ ([104, 112, 176] : List Nat)) := by
    have ha : W6OnlyWrites heap u s2 (fun off => off ∈ ([104, 112, 176] : List Nat)) :=
      (W6OnlyWrites.setMem_w6 (s := u) (off := 176) (v := retPC) (by omega) (by decide) (by simp)).trans
        (W6OnlyWrites.of_mem_eq (by simp only [s2, s1, mem_setPC, mem_setReg_eq]))
    have hb : W6OnlyWrites heap s2 s4 (fun off => off ∈ ([104, 112, 176] : List Nat)) :=
      (W6OnlyWrites.setMem_w6 (s := s2) (off := 112) (v := 0#64) (by omega) (by decide) (by simp)).trans
        (W6OnlyWrites.of_mem_eq (by rw [hs4_mem]; simp only [s3, mem_setPC]))
    have hc : W6OnlyWrites heap s4 s6 (fun off => off ∈ ([104, 112, 176] : List Nat)) :=
      (W6OnlyWrites.setMem_w6 (s := s4) (off := 104) (v := BitVec.ofNat 64 (enumBestInit s_eff)) (by omega) (by decide) (by simp)).trans
        (W6OnlyWrites.of_mem_eq (by rw [hs6_def, mem_setPC, mem_execAluList]; simp only [s5, mem_setPC]))
    exact (ha.trans hb).trans hc
  -- Zero loop `4372 → 4382`
  obtain ⟨s7, stZ, cyZ, cZ, hs7_pc, hs7_keep, hfwZ, hs7_p, hs7_x, hstZ, hcyZ⟩ :=
    w6_enum_zero_loop_at hs hkp hp s_eff hs1 hs160 (s_eff + 1) 0 s6 (Nat.zero_le _) (by omega) (by rw [hs6_def, pc_setPC])
      hs6_2 (by rw [hs6_keep .x20 (by simp)]; simp only [s5, getReg_setPC, getReg_setMem]; rw [hs4_keep .x20 (by decide) (by decide) (by decide)]; simp only [s3, s2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      hs6_24 hs6_26
  -- `4382..4383`: `x21 := s_eff - 1`, `x23 := s_eff`
  have hdec_s : BitVec.ofNat 64 s_eff + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (s_eff - 1) := by
    apply BitVec.eq_of_toNat_eq
    have hm1 : (signExtend12 (BitVec.ofNat 12 4095)).toNat = 2 ^ 64 - 1 := by decide
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, hm1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : s_eff < 2 ^ 64), Nat.mod_eq_of_lt (by omega : s_eff - 1 < 2 ^ 64)]
    have : s_eff + (2 ^ 64 - 1) = (s_eff - 1) + 2 ^ 64 := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hs7_20 : s7.getReg .x20 = BitVec.ofNat 64 s_eff := by
    rw [hs7_keep .x20 (by simp), hs6_keep .x20 (by simp)]; simp only [s5, getReg_setPC, getReg_setMem]; rw [hs4_keep .x20 (by decide) (by decide) (by decide)]; simp only [s3, s2, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have cI1 := w6_step_addi (regions := regs) (by decide) .x21 .x20 _ (w6_code_fp128Enum_at cfg 4382 32 rfl (by decide) _ rfl) s7 hs7_pc
    (val := BitVec.ofNat 64 (s_eff - 1)) (by rw [hs7_20]; exact hdec_s)
  let s8 := (s7.setReg .x21 (BitVec.ofNat 64 (s_eff - 1))).setPC (pcAt 4383)
  have cI2 := w6_step_addi (regions := regs) (by decide) .x23 .x20 _ (w6_code_fp128Enum_at cfg 4383 33 rfl (by decide) _ rfl) s8 rfl
    (val := BitVec.ofNat 64 s_eff) (by simp only [s8, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x20), hs7_20]; rw [signExtend12_ofNat_small (by decide), BitVec.add_zero])
  let s9 := (s8.setReg .x23 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4384)
  have hfw_init : W6OnlyWrites heap u s9 EnumWrites :=
    ((hfw_pre.mono fun _ h => Or.inl h).trans (hfwZ.mono fun off h => Or.inr (by rcases h with ⟨q, _, hq, rfl⟩ | ⟨q, ww, _, hq, hw, rfl⟩ <;> omega))).trans
      (W6OnlyWrites.of_mem_eq (by simp only [s9, s8, mem_setPC, mem_setReg_eq]))
  have htab_s9 : EnumTablesMem s9 heap s_eff B_word M_hi M_lo := by
    have hB : W6_B_OFF = 10928 := rfl; have hM : W6_MU_OFF = 12464 := rfl
    have hnot : ∀ off, 176 < off → off < W6_X_OFF → ¬ EnumWrites off := fun off h1 h2 h => by rcases h with h | h; simp at h; omega; omega
    refine ⟨fun r hr => ?_, fun i j hij hj => ⟨?_, ?_⟩⟩
    · unfold w6BAddr; rw [hfw_init.read_w6 (off := W6_B_OFF + r * 8) (by omega) (by omega) (hnot _ (by omega) (by omega)) hsp]; exact htab.1 r hr
    · unfold w6MuAddr; rw [hfw_init.read_w6 (off := W6_MU_OFF + ((i * 192 + j) * 2 + 0) * 8) (by omega) (by omega) (hnot _ (by omega) (by omega)) hsp]; exact (htab.2 i j hij hj).1
    · unfold w6MuAddr; rw [hfw_init.read_w6 (off := W6_MU_OFF + ((i * 192 + j) * 2 + 1) * 8) (by omega) (by omega) (hnot _ (by omega) (by omega)) hsp]; exact (htab.2 i j hij hj).2
  have hbest_s9 : EnumBestInv s9 heap s_eff B_word M_hi M_lo (enumBestInit s_eff) false (fun _ => 0) := by
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_def, mem_setPC, mem_execAluList]
    have h104 : s9.getMem (w6Addr heap 104) = BitVec.ofNat 64 (enumBestInit s_eff) := by
      simp only [s9, s8, getMem_setPC, getMem_setReg]
      rw [hfwZ.read_w6 (off := 104) (by omega) (by decide) (by rintro (⟨q, _, _, h⟩ | ⟨q, ww, _, _, _, h⟩) <;> omega) hsp]
      rw [enum_getMem_of_mem_eq hs6_mem]; simp only [s5, getMem_setPC]; exact MachineState.getMem_setMem_eq
    have h112 : s9.getMem (w6Addr heap 112) = 0#64 := by
      simp only [s9, s8, getMem_setPC, getMem_setReg]
      rw [hfwZ.read_w6 (off := 112) (by omega) (by decide) (by rintro (⟨q, _, _, h⟩ | ⟨q, ww, _, _, _, h⟩) <;> omega) hsp]
      rw [enum_getMem_of_mem_eq hs6_mem]; simp only [s5, getMem_setPC]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (o1 := 112) (o2 := 104) (by omega) (by omega) (by decide) hsp)]
      rw [enum_getMem_of_mem_eq hs4_mem]; simp only [s3, getMem_setPC]; exact MachineState.getMem_setMem_eq
    exact ⟨le_rfl, h104, h112, fun _ => rfl, fun h => by cases h⟩
  -- Run full recursive DFS from `kk = s_eff - 1` (`4384 → 4602`)!
  obtain ⟨s10, stD, cyD, bn', found, bestX, V, cDFS, hs10_pc, hs10_21, hs10_22, hs10_23, hs10_keep, hfwDFS, hbn'_le, _, hbest_10, hcompD, hVD, hstD, hcyD⟩ :=
    w6_enum_dfs_at hs hkp hp ht (s_eff - 1) (by omega) s9 (fun _ => 0) (fun _ => 0) s_eff (enumBestInit s_eff) false (fun _ => 0)
      rfl
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_20])
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_keep .x22 (by simp), hs6_keep .x22 (by simp), s5, getReg_setMem, hs4_22])
      (by simp only [s9, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_keep .x24 (by simp), hs6_24]; rfl)
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_keep .x25 (by simp), hs6_25]; rfl)
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_keep .x26 (by simp), hs6_26]; rfl)
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_keep .x27 (by simp), hs6_27]; rfl)
      (by simp only [s9, s8, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hs7_keep .x28 (by simp), hs6_keep .x28 (by simp), hs5_28]; rfl)
      (by omega) le_rfl (by simp) (fun i => by have := i.isLt; omega) htab_s9 hbest_s9 (fun _ h1 h2 => by omega) (fun _ h1 h2 => by omega)
      (by rw [show s_eff - 1 + 1 = s_eff by omega, Finset.Ico_self, Finset.sum_empty]; simp only [s9, s8, getMem_setPC, getMem_setReg]; exact hs7_p s_eff (Nat.zero_le _) le_rfl)
      (by rw [show s_eff - 1 + 1 = s_eff by omega, Finset.Ico_self, Finset.sum_empty]; exact enumBestInit_pos s_eff)
  -- Epilogue `4602..4603 → 4645..4646 → retPC`
  have cEnd1 := w6_step_addi (regions := regs) (by decide) .x21 .x21 _ (w6_code_fp128Enum_at cfg 4602 252 rfl (by decide) _ rfl) s10 hs10_pc
    (val := BitVec.ofNat 64 s_eff) (by rw [hs10_21, signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add, show s_eff - 1 + 1 = s_eff by omega])
  let s11 := (s10.setReg .x21 (BitVec.ofNat 64 s_eff)).setPC (pcAt 4603)
  have hs10_20 : s10.getReg .x20 = BitVec.ofNat 64 s_eff :=
    (hs10_keep .x20 (by simp)).trans (by simp only [s9, s8, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x23 ≠ .x20), getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x20), hs7_20])
  have cEnd2 := w6_step_bge_ge (regions := regs) (target := 4645) (by decide) .x21 .x20 _ (w6_code_fp128Enum_at cfg 4603 253 rfl (by decide) _ rfl) s11 rfl
    (by simp only [s11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x20), hs10_20]; rw [w6_enum_slt_small (by omega) (by omega)]; exact decide_eq_false (lt_irrefl _)) (by decide)
  have hs10_28 : s10.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) :=
    (hs10_keep .x28 (by simp)).trans (by simp only [s9, s8, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x23 ≠ .x28), getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x28), hs7_keep .x28 (by simp), hs6_keep .x28 (by simp), hs5_28])
  have hs10_ra : s10.getMem (w6Addr heap 176) = retPC := by
    have hnot176 : ¬ EnumSubtreeWrites s_eff (s_eff - 1) 176 := by
      rintro (h | h | ⟨q, ww, _, _, h⟩ | ⟨q, _, h⟩)
      · omega
      · omega
      · have : W6_BESTX_OFF = 605360 := rfl; omega
      · have : W6_CENTER_OFF = 608432 := rfl; have : W6_STEP_OFF = 611504 := rfl; have : W6_DIR_OFF = 614576 := rfl
        rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | h <;> omega
    rw [hfwDFS.read_w6 (off := 176) (by omega) (by decide) hnot176 hsp]
    simp only [s9, s8, getMem_setPC, getMem_setReg]
    rw [hfwZ.read_w6 (off := 176) (by omega) (by decide) (by rintro (⟨q, _, _, h⟩ | ⟨q, ww, _, _, _, h⟩) <;> omega) hsp]
    have hs6_mem : s6.mem = s5.mem := by rw [hs6_def, mem_setPC, mem_execAluList]
    rw [enum_getMem_of_mem_eq hs6_mem]; simp only [s5, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (o1 := 176) (o2 := 104) (by omega) (by omega) (by decide) hsp)]
    rw [enum_getMem_of_mem_eq hs4_mem]; simp only [s3, getMem_setPC]
    rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_off_ne (o1 := 176) (o2 := 112) (by omega) (by omega) (by decide) hsp)]
    simp only [s2, s1, getMem_setPC, getMem_setReg]; exact MachineState.getMem_setMem_eq
  have cEnd3 := w6_step_ld (regions := regs) (by decide) .x1 .x28 _ (w6_code_fp128Enum_at cfg 4645 295 rfl (by decide) _ rfl) (s11.setPC (pcAt 4645)) rfl
    (addr := w6Addr heap 176) (val := retPC)
    (by simp only [s11, getReg_setPC, getReg_setReg_ne _ _ _ (by decide : Reg.x21 ≠ .x28), hs10_28]; rw [signExtend12_ofNat_small (by decide), w6Addr_eq_base_add])
    (hs.w6_rw hkp hp (off := 176) (by omega) (by decide)) (by simp only [s11, getMem_setPC, getMem_setReg]; exact hs10_ra)
  have cEnd4 := w6_step_jalr_x0 (regions := regs) (by decide) .x1 (w6_code_fp128Enum_at cfg 4646 296 rfl (by decide) _ rfl)
    (((s11.setPC (pcAt 4645)).setReg .x1 retPC).setPC (pcAt 4646)) rfl (by simp only [getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]) hret_even
  let tFin := (((s11.setPC (pcAt 4645)).setReg .x1 retPC).setPC (pcAt 4646)).setPC retPC
  -- Symmetry-halved depth-weighted sum of visited nodes across all depths!
  have hV_half : ∀ j : Fin (s_eff - 1 + 1), (V j.1 (by omega)).card ≤ N_cap j.1 / 2 + 1 := fun j =>
    enum_pos_top_card_le (hN j.1 (by omega)) (V j.1 (by omega)) fun y hy => (hVD j.1 (by omega) y hy).2
  have hsum_cy : ∑ j : Fin (s_eff - 1 + 1), enumDepthCycles s_eff j.1 * (V j.1 (by omega)).card ≤
      ((List.range s_eff).map fun j => enumDepthCycles s_eff j * (N_cap j / 2 + 1)).sum := by
    rw [← finset_sum_range_eq_list_range_sum]
    have h1 : ∑ j : Fin (s_eff - 1 + 1), enumDepthCycles s_eff j.1 * (V j.1 (by omega)).card ≤
        ∑ j : Fin (s_eff - 1 + 1), enumDepthCycles s_eff j.1 * (N_cap j.1 / 2 + 1) :=
      Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (hV_half j)
    have hbij : ∑ j : Fin (s_eff - 1 + 1), enumDepthCycles s_eff j.1 * (N_cap j.1 / 2 + 1) =
        ∑ j ∈ Finset.range s_eff, enumDepthCycles s_eff j * (N_cap j / 2 + 1) :=
      Finset.sum_bij (fun j _ => j.1) (fun j _ => Finset.mem_range.mpr (by omega))
        (fun j1 _ j2 _ h => Fin.ext h)
        (fun j hj => ⟨⟨j, by have := Finset.mem_range.mp hj; omega⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    exact h1.trans_eq hbij
  have hsum_st : ∑ j : Fin (s_eff - 1 + 1), enumDepthSteps s_eff j.1 * (V j.1 (by omega)).card ≤
      ((List.range s_eff).map fun j => enumDepthCycles s_eff j * (N_cap j / 2 + 1)).sum :=
    (Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (enumDepthSteps_le_cycles s_eff j.1)).trans hsum_cy
  have hst_p : se_5_3.length = 3 ∧ se_9_13.length = 13 := ⟨rfl, rfl⟩
  have hcy_p : aluCycles se_5_3 = 3 ∧ aluCycles se_9_13 = 13 := by decide
  have hkeep_reg : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → tFin.getReg r = u.getReg r := fun r hr => by
    simp only [tFin, s11, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl <;> decide)])
    rw [hs10_keep r (by rcases hr with rfl|rfl|rfl <;> simp)]
    simp only [s9, s8, getReg_setPC]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl <;> decide)])
    rw [hs7_keep r (by rcases hr with rfl|rfl|rfl <;> simp), hs6_keep r (by rcases hr with rfl|rfl|rfl <;> simp)]
    simp only [s5, getReg_setPC, getReg_setMem]; rw [hs4_keep r (by rcases hr with rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl <;> decide)]
    simp only [s3, s2, s1, getReg_setPC, getReg_setMem]; repeat (first | rw [getReg_setPC] | rw [getReg_setMem] | rw [getReg_setReg_ne _ _ _ (by rcases hr with rfl|rfl|rfl <;> decide)])
  refine ⟨tFin, _, _, bn', found, bestX,
    ((((((((((((c0.trans c1).trans c2).trans c3).trans c4).trans c5).trans cZ).trans cI1).trans cI2).trans cDFS).trans cEnd1).trans cEnd2).trans cEnd3).trans cEnd4,
    rfl, hkeep_reg .x28 (by simp), hkeep_reg .x29 (by simp), hkeep_reg .x30 (by simp),
    (hfw_init.trans (hfwDFS.mono fun _ h => enumSubtreeWrites_subset_enumWrites hs160 (by omega) h)).trans (W6OnlyWrites.of_mem_eq (by simp only [tFin, s11, mem_setPC, mem_setReg_eq])),
    hbest_10.1,
    by simp only [tFin, s11, getMem_setPC, getMem_setReg]; exact hbest_10.2.1,
    by simp only [tFin, s11, getMem_setPC, getMem_setReg]; exact hbest_10.2.2.1,
    ?_, ?_, ?_, ?_⟩
  · -- Soundness
    intro hfd
    obtain ⟨hbn_lt, hbx_m, hbx_nz, fB, hfB, hsumB⟩ := hbest_10.2.2.2.2 hfd
    have ⟨_, herr⟩ := enum_true_le_of_q56 ht 0 (Nat.zero_le s_eff) (fun r _ hrs => hfB r hrs) (by rw [hsumB]; exact hbn_lt)
    have hsum_eq_bn : ∑ r ∈ Finset.Ico 0 s_eff, (fB r : ℝ) / (2 : ℝ) ^ (56 : Int) = (bn' : ℝ) / (2 : ℝ) ^ (56 : Int) := by
      rw [← Finset.sum_div, ← Nat.cast_sum, hsumB]
    have herr_bn : |enumTruePartial b_sq R2 μ bestX 0 s_eff - (bn' : ℝ) / (2 : ℝ) ^ (56 : Int)| ≤ enumErrBound s_eff := by
      rw [← hsum_eq_bn, abs_sub_comm]; exact herr
    refine ⟨fun l hl => by unfold readBestX128; simp only [tFin, s11, getMem_setPC, getMem_setReg]; exact hbx_m l hl, hbx_nz, herr_bn, ?_⟩
    have hsum_r : ∑ r ∈ Finset.Ico 0 s_eff, (fB r : ℝ) / (2 : ℝ) ^ (56 : Int) ≤
        1 + enumInitSlack s_eff := by
      rw [← Finset.sum_div, div_le_iff₀ (zpow_pos (by norm_num : (0 : ℝ) < 2) (56 : Int))]
      have hnat : ((∑ r ∈ Finset.Ico 0 s_eff, fB r : Nat) : ℝ) ≤ (enumBestInit s_eff : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr (by rw [hsumB]; exact hbn_lt.le)
      rw [Nat.cast_sum] at hnat
      exact hnat.trans_eq (enumBestInit_eq_mul_56 s_eff).symm
    have hlo := (abs_le.mp herr).1
    have hle1 : enumTruePartial b_sq R2 μ bestX 0 s_eff ≤
        (∑ r ∈ Finset.Ico 0 s_eff, (fB r : ℝ) / (2 : ℝ) ^ (56 : Int)) + enumErrBound s_eff := by
      linarith only [hlo]
    exact hle1.trans ((add_le_add hsum_r le_rfl).trans (by rw [add_assoc]; exact add_le_add le_rfl (enumInitSlack_add_err_le_ellip s_eff)))
  · -- Completeness
    intro v hvnz hvle1
    obtain ⟨y, hynz, hysym, hy_eq⟩ := enum_sym_neg_exists (b_sq := b_sq) (R2 := R2) (μ := μ) hvnz
    have hy_le2 : enumTruePartial b_sq R2 μ y 0 s_eff ≤ 2 := by rw [hy_eq]; exact hvle1.trans (by norm_num)
    have ⟨hper, htot⟩ := enum_q56_error_of_true_le_2 ht (Nat.zero_le s_eff) hy_le2
    let fy : Nat → Nat := fun r => (enumLevelQ56Term B_word M_hi M_lo y r s_eff).getD 0
    have hfy : ∀ r < s_eff, enumLevelQ56Term B_word M_hi M_lo y r s_eff = some (fy r) := fun r hrs => by
      obtain ⟨t_r, htr, _⟩ := hper r (Nat.zero_le r) hrs
      dsimp only [fy]; rw [htr]; rfl
    have herr_y := htot fy (fun r _ hrs => hfy r hrs)
    have hfy_sum_lt : (∑ r ∈ Finset.Ico 0 s_eff, fy r) < enumBestInit s_eff := by
      have hdiv_lt : (∑ r ∈ Finset.Ico 0 s_eff, (fy r : ℝ) / (2 : ℝ) ^ (56 : Int)) <
          1 + enumInitSlack s_eff := by
        have hle_y : ∑ r ∈ Finset.Ico 0 s_eff, (fy r : ℝ) / (2 : ℝ) ^ (56 : Int) ≤ enumTruePartial b_sq R2 μ y 0 s_eff + enumErrBound s_eff :=
          sub_le_iff_le_add.mp (abs_le.mp herr_y).2 |>.trans_eq (add_comm _ _)
        rw [hy_eq] at hle_y
        exact hle_y.trans_lt (add_lt_add_of_le_of_lt hvle1 (enumErrBound_lt_initSlack s_eff))
      rw [← Finset.sum_div, div_lt_iff₀ (two_zpow_pos 56)] at hdiv_lt
      rw [enumBestInit_eq_mul_56 s_eff, ← Nat.cast_sum] at hdiv_lt
      exact_mod_cast hdiv_lt
    have hbn'_le_fy : bn' ≤ ∑ r ∈ Finset.Ico 0 s_eff, fy r :=
      hcompD y fy (fun _ h1 h2 => by omega) hynz
        (fun _ j hjk hall => hysym j (by omega) fun l hjl hls => hall l hjl (by omega)) hfy
    have hfd_true : found = true := by
      cases hfd : found
      · exfalso; have := hbest_10.2.2.2.1 hfd; omega
      · rfl
    refine ⟨hfd_true, ?_⟩
    obtain ⟨hbn_lt, _, _, fB, hfB, hsumB⟩ := hbest_10.2.2.2.2 hfd_true
    have ⟨_, herr_B⟩ := enum_true_le_of_q56 ht 0 (Nat.zero_le s_eff) (fun r _ hrs => hfB r hrs) (by rw [hsumB]; exact hbn_lt)
    have hsum_le_r : (∑ r ∈ Finset.Ico 0 s_eff, (fB r : ℝ) / (2 : ℝ) ^ (56 : Int)) ≤
        ∑ r ∈ Finset.Ico 0 s_eff, (fy r : ℝ) / (2 : ℝ) ^ (56 : Int) := by
      rw [← Finset.sum_div, ← Finset.sum_div]
      refine div_le_div_of_nonneg_right ?_ (two_zpow_pos 56).le
      rw [← Nat.cast_sum, ← Nat.cast_sum, hsumB]; exact_mod_cast hbn'_le_fy
    have hB_le : enumTruePartial b_sq R2 μ bestX 0 s_eff ≤ (∑ r ∈ Finset.Ico 0 s_eff, (fB r : ℝ) / (2 : ℝ) ^ (56 : Int)) + enumErrBound s_eff := by
      have h := (abs_le.mp herr_B).1; linarith only [h]
    have hY_le : (∑ r ∈ Finset.Ico 0 s_eff, (fy r : ℝ) / (2 : ℝ) ^ (56 : Int)) ≤ enumTruePartial b_sq R2 μ v 0 s_eff + enumErrBound s_eff := by
      have h := (abs_le.mp herr_y).2; rw [hy_eq] at h; linarith only [h]
    exact hB_le.trans ((add_le_add (hsum_le_r.trans hY_le) le_rfl).trans_eq (by ring))
  · have hroot : s_eff - (s_eff - 1 + 1) = 0 := by omega
    rw [hroot] at hstD; unfold w6EnumCyFn; omega
  · have hroot : s_eff - (s_eff - 1 + 1) = 0 := by omega
    rw [hroot] at hcyD; unfold w6EnumCyFn; omega

/-- Bridge from `W6MathBase.enum_nodes_le_exp_of_log_bound` directly to `EnumEllipsoid` card bound! -/
theorem enum_finset_card_le_of_log_bound {s_eff N_max : Nat} {b_sq : Nat → ℝ} {R2 c avg bound : ℝ} {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR : 0 < R2) (hc : 0 < c)
    (hlog : c + ∑ u ∈ Finset.range s_eff,
      Real.log (HermiteSVP.Bkz.Chernoff.theta3 (c * Real.exp (-((Real.log ((1 + enumEllipSlack s_eff) * R2) - avg) - (Real.log (b_sq u) - avg))))) ≤ bound)
    (hexp : Real.exp bound ≤ (N_max : ℝ)) :
    ∀ j ≤ s_eff, ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq R2 μ j y) → T.card ≤ N_max := by
  intro j hj T hT
  have hReff : 0 < (1 + enumEllipSlack s_eff) * R2 := mul_pos (add_pos zero_lt_one (enumEllipSlack_pos s_eff)) hR
  let sh : (i : Fin (s_eff - j)) → (Fin (s_eff - j) → ℤ) → ℝ :=
    fun i y => ∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * (y l : ℝ) else 0
  have hup : ∀ i x y, (∀ l, i < l → x l = y l) → sh i x = sh i y := fun i x y hagree =>
    Finset.sum_congr rfl fun l _ => by split_ifs with h; rw [hagree l h]; rfl
  have hcard_r := (enum_nodes_le_exp_of_log_bound hj hb hReff hc hlog sh hup T hT).trans hexp
  exact_mod_cast hcard_r

/-- Suffix bridge from `W6MathBase.enum_nodes_le_exp_of_suffix_log_bound` (`jStart ≤ j ≤ s_eff`) for DW5! -/
theorem enum_finset_card_le_of_suffix_log_bound {s_eff jStart N_max : Nat}
    {b_sq : Nat → ℝ} {R2 c avg bound : ℝ} {μ : Nat → Nat → ℝ}
    (hb : ∀ u < s_eff, 0 < b_sq u) (hR : 0 < R2) (hc : 0 < c)
    (hlog : c + ∑ u ∈ Finset.Ico jStart s_eff,
      Real.log (HermiteSVP.Bkz.Chernoff.theta3 (c * Real.exp (-((Real.log ((1 + enumEllipSlack s_eff) * R2) - avg) - (Real.log (b_sq u) - avg))))) ≤ bound)
    (hexp : Real.exp bound ≤ (N_max : ℝ)) :
    ∀ j, jStart ≤ j → j ≤ s_eff → ∀ T : Finset (Fin (s_eff - j) → ℤ),
      (∀ y ∈ T, EnumEllipsoid s_eff b_sq R2 μ j y) → T.card ≤ N_max := by
  intro j hjj hj T hT
  have hReff : 0 < (1 + enumEllipSlack s_eff) * R2 := mul_pos (add_pos zero_lt_one (enumEllipSlack_pos s_eff)) hR
  let sh : (i : Fin (s_eff - j)) → (Fin (s_eff - j) → ℤ) → ℝ :=
    fun i y => ∑ l : Fin (s_eff - j), if i < l then μ (j + l.1) (j + i.1) * (y l : ℝ) else 0
  have hup : ∀ i x y, (∀ l, i < l → x l = y l) → sh i x = sh i y := fun i x y hagree =>
    Finset.sum_congr rfl fun l _ => by split_ifs with h; rw [hagree l h]; rfl
  have hcard_r := (enum_nodes_le_exp_of_suffix_log_bound hjj hj hb hReff hc hlog sh hup T hT).trans hexp
  exact_mod_cast hcard_r

#print axioms w6_fp128_enum_at
#print axioms enum_finset_card_le_of_log_bound

end HermiteSVP.W6.ExecEnum

