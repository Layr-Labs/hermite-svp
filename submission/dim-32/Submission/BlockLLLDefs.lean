import Submission.CommonDefs
import Submission.LLLBounds
import Submission.IntervalCompose

/-!
# Pure-Math & Layout Definitions for Windowed Bareiss `99/100`-LLL (`BlockLLLDefs`)

Extracted from `BlockLLL.lean` so `AepsScheduleBounds`, `AepsOpClosure`, `AepsWindowCerts`,
`AepsPhasedClosure`, `PrimalEnumCore`, `AepsExecCore`, and `AepsDim33Math` compile in parallel
without waiting for `GenBareiss` or `BlockLLL`.
-/

namespace HermiteSVP.Gen

open scoped BigOperators Matrix
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Header slots modified by `sr_row` (including `bareiss_gs` and `bi_round_div`). -/
def SrRowHdr (sb a : Nat) : Prop :=
  a = sb + 56 ∨ a = sb + 72 ∨ a = sb + 232 ∨ a = sb + 248 ∨ BareissHdr sb a ∨
    (a = sb + 24 ∨ a = sb + 40 ∨ InRange a (sb + 128) (sb + 216))

/-- Complete memory footprint modified by `sr_row`. -/
def SrRowMod (bBase mBase k L sb tb : Nat) (a : Nat) : Prop :=
  InRange a bBase (bBase + 8 * (k * k)) ∨
  InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
  InRange a tb (tb + 16 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
  InRange a (tb + 40 * (8 * L)) (tb + 41 * (8 * L)) ∨
  InRange a (tb + 42 * (8 * L)) (tb + 45 * (8 * L)) ∨
  SrRowHdr sb a

/-- Header slots modified by `block_lll` (excludes saved `ra` at `sb + 0`, `H_CUR_A`, `H_CUR_C`). -/
def BlockLLLHdr (sb a : Nat) : Prop :=
  a = sb + 56 ∨ a = sb + 64 ∨ a = sb + 72 ∨ a = sb + 232 ∨ a = sb + 248 ∨
  a = sb + 376 ∨ a = sb + 384 ∨ BareissHdr sb a

/-- Complete memory footprint modified by `block_lll` (excluding saved `ra` at `sb + 0`). -/
def BlockLLLMod (bBase mBase k L sb tb : Nat) (a : Nat) : Prop :=
  InRange a bBase (bBase + 8 * (k * k)) ∨
  InRange a mBase (mBase + k * (k + 1) / 2 * (8 * L)) ∨
  InRange a tb (tb + 16 * (8 * L)) ∨
  InRange a (tb + 31 * (8 * L)) (tb + 35 * (8 * L)) ∨
  InRange a (tb + 36 * (8 * L)) (tb + 41 * (8 * L)) ∨
  InRange a (tb + 42 * (8 * L)) (tb + 45 * (8 * L)) ∨
  BlockLLLHdr sb a

theorem srRowMod_to_blockLLLMod {bBase mBase k L sb tb a : Nat}
    (h : SrRowMod bBase mBase k L sb tb a) : BlockLLLMod bBase mBase k L sb tb a := by
  simp only [SrRowMod, SrRowHdr, BlockLLLMod, BlockLLLHdr, BareissHdr, InRange] at h ⊢
  rcases h with h|h|h|h|h|h|h <;> omega


private theorem blll_entry_sq_le_rowSqQ {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat}
    (hr : r < k) (hc : c < k) :
    (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 ≤ rowSqQ B r hr := by
  rw [rowSqQ_eq_sum]
  exact Finset.single_le_sum (f := fun i : Fin k => (B ⟨r, hr⟩ i : ℚ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ (⟨c, hc⟩ : Fin k))

/-- `rowSqQ ≤ 2^125` implies `|B[r][c]| < 2^63`. -/
theorem blll_entry_lt_2p63 {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat}
    (hr : r < k) (hc : c < k) (hrow : rowSqQ B r hr ≤ (2 : ℚ) ^ 125) :
    |B ⟨r, hr⟩ ⟨c, hc⟩| < 2 ^ 63 := by
  have h1 := (blll_entry_sq_le_rowSqQ B hr hc).trans hrow
  have h2 : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 < ((2 : ℚ) ^ 63) ^ 2 := by
    have : (2 : ℚ) ^ 125 < ((2 : ℚ) ^ 63) ^ 2 := by norm_num
    linarith
  have h3 : (|B ⟨r, hr⟩ ⟨c, hc⟩| : ℚ) < (2 : ℚ) ^ 63 := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2 ^ 63) hge 2
    rw [sq_abs] at this; linarith
  exact_mod_cast h3

/-- `rowSqQ ≤ 2^122` implies `|B[r][c]| < 2^62`. -/
theorem blll_entry_lt_2p62 {k : Nat} (B : Fin k → Fin k → Int) {r c : Nat}
    (hr : r < k) (hc : c < k) (hrow : rowSqQ B r hr ≤ (2 : ℚ) ^ 122) :
    |B ⟨r, hr⟩ ⟨c, hc⟩| < 2 ^ 62 := by
  have h1 := (blll_entry_sq_le_rowSqQ B hr hc).trans hrow
  have h2 : (B ⟨r, hr⟩ ⟨c, hc⟩ : ℚ) ^ 2 < ((2 : ℚ) ^ 62) ^ 2 := by
    have : (2 : ℚ) ^ 122 < ((2 : ℚ) ^ 62) ^ 2 := by norm_num
    linarith
  have h3 : (|B ⟨r, hr⟩ ⟨c, hc⟩| : ℚ) < (2 : ℚ) ^ 62 := by
    by_contra hge; push Not at hge
    have := pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 2 ^ 62) hge 2
    rw [sq_abs] at this; linarith
  exact_mod_cast h3

/-- Explicit Bareiss principal-minor bounds supporting both initial `gsSqQ ≤ 2^56`
(`56 * 31 = 1736`, `56 * 32 = 1792`, `56 * 33 = 1848`) and post-dual-insert bases (`gsSqQ ≤ 2^59`). -/
def BlllBdBounds {k : Nat} (B : Fin k → Fin k → Int) : Prop :=
  (∀ t, t ≤ k → t ≤ 31 → (bD (gramMat B) t : ℚ) ≤ (2 : ℚ) ^ 1736) ∧
  (32 ≤ k → (bD (gramMat B) 32 : ℚ) ≤ (2 : ℚ) ^ 1792) ∧
  (33 ≤ k → (bD (gramMat B) 33 : ℚ) ≤ (2 : ℚ) ^ 1848)

theorem BlllBdBounds.le_32 {k : Nat} {B : Fin k → Fin k → Int} (h : BlllBdBounds B)
    {t : Nat} (ht : t ≤ k) (ht32 : t ≤ 32) : (bD (gramMat B) t : ℚ) ≤ (2 : ℚ) ^ 1792 := by
  by_cases h32 : t = 32
  · subst h32; exact h.2.1 ht
  · exact (h.1 t ht (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide))

theorem BlllBdBounds.le_33 {k : Nat} {B : Fin k → Fin k → Int} (h : BlllBdBounds B)
    {t : Nat} (ht : t ≤ k) (ht33 : t ≤ 33) : (bD (gramMat B) t : ℚ) ≤ (2 : ℚ) ^ 1848 := by
  by_cases h33 : t = 33
  · subst h33; exact h.2.2 ht
  · exact (h.le_32 ht (by omega)).trans (pow_le_pow_right₀ (by norm_num) (by decide))

theorem BlllBdBounds.of_bD_le {k : Nat} {B B' : Fin k → Fin k → Int}
    (h : BlllBdBounds B) (hle : ∀ m, m ≤ k → bD (gramMat B') m ≤ bD (gramMat B) m) :
    BlllBdBounds B' := by
  refine ⟨fun t ht ht31 => ?_, fun hk32 => ?_, fun hk33 => ?_⟩
  · exact (show (bD (gramMat B') t : ℚ) ≤ (bD (gramMat B) t : ℚ) by exact_mod_cast hle t ht).trans (h.1 t ht ht31)
  · exact (show (bD (gramMat B') 32 : ℚ) ≤ (bD (gramMat B) 32 : ℚ) by exact_mod_cast hle 32 hk32).trans (h.2.1 hk32)
  · exact (show (bD (gramMat B') 33 : ℚ) ≤ (bD (gramMat B) 33 : ℚ) by exact_mod_cast hle 33 hk33).trans (h.2.2 hk33)

theorem BlllBdBounds.of_gsSqQ_le_2p56 {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 56) :
    BlllBdBounds B := by
  refine ⟨fun t ht ht31 => ?_, fun hk32 => ?_, fun hk33 => ?_⟩
  · calc (bD (gramMat B) t : ℚ) ≤ ((2 : ℚ) ^ 56) ^ t := bD_le_pow B hdet (by norm_num) hgs ht
      _ ≤ ((2 : ℚ) ^ 56) ^ 31 := pow_le_pow_right₀ (by norm_num) ht31
      _ = (2 : ℚ) ^ 1736 := by rw [← pow_mul]
  · calc (bD (gramMat B) 32 : ℚ) ≤ ((2 : ℚ) ^ 56) ^ 32 := bD_le_pow B hdet (by norm_num) hgs hk32
      _ = (2 : ℚ) ^ 1792 := by rw [← pow_mul]
  · calc (bD (gramMat B) 33 : ℚ) ≤ ((2 : ℚ) ^ 56) ^ 33 := bD_le_pow B hdet (by norm_num) hgs hk33
      _ = (2 : ℚ) ^ 1848 := by rw [← pow_mul]


/-- `rowSqQ ≤ 2^122` for all `r` and `BlllBdBounds B` implies `|minorB| < 2^1919` and
`|partial dot| < 2^1919` for `k ≤ 33, L = 30`. -/
theorem blll_bareiss_bounds {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk33 : k ≤ 33)
    (hbd : BlllBdBounds B)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ (2 : ℚ) ^ 125) :
    (∀ i j n, (hi : i < k) → (hj : j ≤ i) → n ≤ k →
      |∑ t : Fin k, if t.val < n then B ⟨i, hi⟩ t * B ⟨j, by omega⟩ t else 0| < 2 ^ 1919) ∧
    (∀ t r c, t ≤ k → r < k → c < k →
      |minorB (gramMat B) t r c| < 2 ^ 1919) := by
  constructor
  · intro i j n hi hj hn
    have hsum : |∑ t : Fin k, if t.val < n then B ⟨i, hi⟩ t * B ⟨j, by omega⟩ t else 0| ≤
        ∑ _t : Fin k, (2 : Int) ^ 126 := by
      calc _ ≤ ∑ t : Fin k, |if t.val < n then B ⟨i, hi⟩ t * B ⟨j, by omega⟩ t else 0| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin k, (2 : Int) ^ 126 := Finset.sum_le_sum fun t _ => by
            split_ifs
            · have hi' := blll_entry_lt_2p63 B hi t.isLt (hrows i hi)
              have hj' := blll_entry_lt_2p63 B (by omega : j < k) t.isLt (hrows j (by omega))
              rw [abs_mul]
              have hmul : |B ⟨i, hi⟩ t| * |B ⟨j, by omega⟩ t| ≤ (2 ^ 63 : Int) * 2 ^ 63 :=
                mul_le_mul hi'.le hj'.le (abs_nonneg _) (by norm_num)
              exact hmul.trans (by norm_num)
            · norm_num
    have htot : ∑ _t : Fin k, (2 : Int) ^ 126 = (k : Int) * 2 ^ 126 := by simp
    rw [htot] at hsum
    have hk_le : (k : Int) * 2 ^ 126 < 2 ^ 1919 := by
      have hk33' : (k : Int) ≤ 64 := by exact_mod_cast (by omega : k ≤ 64)
      calc (k : Int) * 2 ^ 126 ≤ 64 * 2 ^ 126 := mul_le_mul_of_nonneg_right hk33' (by norm_num)
        _ = 2 ^ 132 := by norm_num
        _ < 2 ^ 1919 := pow_lt_pow_right₀ (by norm_num : (1 : Int) < 2) (by norm_num : 132 < 1919)
    exact lt_of_le_of_lt hsum hk_le
  · intro t r c ht hr hc
    by_cases htk : t = k
    · subst htk; rw [minorB_eq_zero_of_lt_left _ le_rfl hr hc]; exact pow_pos (by norm_num) 1919
    · have ht32 : t ≤ 32 := by omega
      have hbd_le : (bD (gramMat B) t : ℚ) ≤ (2 : ℚ) ^ 1792 := hbd.le_32 ht ht32
      have hbd_nn : (0 : ℚ) ≤ bD (gramMat B) t := by exact_mod_cast (bD_gram_pos B hdet ht).le
      have hmsq := minorB_sq_le B hdet ht hr hc
      have hrr := hrows r hr
      have hcc := hrows c hc
      have hprod : (bD (gramMat B) t : ℚ) ^ 2 * rowSqQ B r hr * rowSqQ B c hc <
          ((2 : ℚ) ^ 1919) ^ 2 := by
        have h1 := mul_le_mul (mul_le_mul (pow_le_pow_left₀ hbd_nn hbd_le 2) hrr (rowSqQ_nonneg B hr) (by positivity))
          hcc (rowSqQ_nonneg B hc) (by positivity)
        have h3 : ((2 : ℚ) ^ 1792) ^ 2 * (2 : ℚ) ^ 125 * (2 : ℚ) ^ 125 < ((2 : ℚ) ^ 1919) ^ 2 := by
          rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
          exact pow_lt_pow_right₀ (by norm_num : (1 : ℚ) < 2) (by decide : 1792 * 2 + 125 + 125 < 1919 * 2)
        exact h1.trans_lt h3
      have hsq_lt : (minorB (gramMat B) t r c : ℚ) ^ 2 < ((2 : ℚ) ^ 1919) ^ 2 := hmsq.trans_lt hprod
      have habsQ : |(minorB (gramMat B) t r c : ℚ)| < (2 : ℚ) ^ 1919 := by
        by_contra hge; push Not at hge
        have := pow_le_pow_left₀ (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 1919) hge 2
        rw [sq_abs] at this; linarith
      exact_mod_cast habsQ

/-- `lllPhi (gramMat B) ≤ 2^31152` when `k ≤ 33` and `∀ t < k, gsSqQ B t ≤ 2^59`. -/
theorem blll_phi_le_2p31152 {k : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    (hk33 : k ≤ 33) (hgs : ∀ t (ht : t < k), gsSqQ B t ht ≤ (2 : ℚ) ^ 59) :
    lllPhi (gramMat B) ≤ 2 ^ 31152 := by
  have hQ : (lllPhi (gramMat B) : ℚ) ≤ ((2 : ℚ) ^ 59) ^ (∑ m ∈ Finset.Ico 1 k, m) := by
    rw [lllPhi, Int.cast_prod]
    calc ∏ m ∈ Finset.Ico 1 k, (bD (gramMat B) m : ℚ)
        ≤ ∏ m ∈ Finset.Ico 1 k, ((2 : ℚ) ^ 59) ^ m := by
          have hsub : ∀ S : Finset Nat, (∀ m ∈ S, m ≤ k) →
              ∏ m ∈ S, (bD (gramMat B) m : ℚ) ≤ ∏ m ∈ S, ((2 : ℚ) ^ 59) ^ m := fun S hS => by
            induction S using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              have ha_le : a ≤ k := hS a (Finset.mem_cons_self a s)
              have hs_le : ∀ m ∈ s, m ≤ k := fun m hm => hS m (Finset.mem_cons_of_mem hm)
              have hnn_s : (0 : ℚ) ≤ ∏ m ∈ s, (bD (gramMat B) m : ℚ) :=
                Finset.prod_nonneg fun m hm => by exact_mod_cast (bD_gram_pos B hdet (hs_le m hm)).le
              exact mul_le_mul (bD_le_pow B hdet (by norm_num) hgs ha_le) (ih hs_le) hnn_s (by positivity)
          exact hsub _ fun m hm => (Finset.mem_Ico.mp hm).2.le
      _ = ((2 : ℚ) ^ 59) ^ (∑ m ∈ Finset.Ico 1 k, m) :=
          Finset.prod_pow_eq_pow_sum (Finset.Ico 1 k) (fun m => m) ((2 : ℚ) ^ 59)
  have hsum_le : ∑ m ∈ Finset.Ico 1 k, m ≤ 528 := by
    have : Finset.Ico 1 k ⊆ Finset.Ico 1 33 := Finset.Ico_subset_Ico_right hk33
    calc ∑ m ∈ Finset.Ico 1 k, m ≤ ∑ m ∈ Finset.Ico 1 33, m :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun _ _ _ => Nat.zero_le _)
      _ = 528 := by decide
  have hfin : (lllPhi (gramMat B) : ℚ) ≤ (2 : ℚ) ^ 31152 := by
    calc _ ≤ ((2 : ℚ) ^ 59) ^ (∑ m ∈ Finset.Ico 1 k, m) := hQ
      _ ≤ ((2 : ℚ) ^ 59) ^ 528 := pow_le_pow_right₀ (by norm_num) hsum_le
      _ = (2 : ℚ) ^ 31152 := by rw [← pow_mul]
  exact_mod_cast hfin

/-- Windowed Lovász GS-norm ratio: if rows `[a, c)` are size-reduced and satisfy Lovász
on `a + 1 ≤ t < c`, then `gsSqQ B i ≤ (50/37)^(j - i) * gsSqQ B j` for all `a ≤ i ≤ j < c`. -/
theorem blll_gsSqQ_ratio_99_window {k a : Nat} (B : Fin k → Fin k → Int) (hdet : (Matrix.of B).det ≠ 0)
    {i j : Nat} (hai : a ≤ i) (hij : i ≤ j) (hjk : j < k)
    (hred : ∀ t, a + 1 ≤ t → t ≤ j → 2 * |minorB (gramMat B) (t - 1) t (t - 1)| ≤ bD (gramMat B) t)
    (hlov : ∀ t, a + 1 ≤ t → t ≤ j →
      (99 : Int) * bD (gramMat B) t ^ 2 - (100 : Int) * minorB (gramMat B) (t - 1) t (t - 1) ^ 2 ≤
        (100 : Int) * (bD (gramMat B) (t + 1) * bD (gramMat B) (t - 1))) :
    gsSqQ B i (by omega) ≤ ((50 : ℚ) / 37) ^ (j - i) * gsSqQ B j hjk := by
  have hwalk : ∀ (d : Nat) (hd : i + d ≤ j),
      gsSqQ B i (by omega) ≤ ((50 : ℚ) / 37) ^ d * gsSqQ B (i + d) (by omega) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d' ih =>
      intro hd'
      have h1 := ih (by omega)
      have h2 := lll_lovasz_step B hdet (i := i + d' + 1) (delta_num := 99) (delta_den := 100)
        (by omega) (by omega) (by decide) (by decide) (hred _ (by omega) (by omega)) (hlov _ (by omega) (by omega))
      have hα : ((4 * (100 : Nat) : ℚ) / ((4 * (99 : Nat) : ℚ) - (100 : Nat))) = (50 : ℚ) / 37 := by norm_num
      rw [hα] at h2
      have hidx : gsSqQ B (i + d' + 1 - 1) (by omega) = gsSqQ B (i + d') (by omega) := rfl
      rw [hidx] at h2
      rw [pow_succ]
      calc gsSqQ B i (by omega)
          ≤ ((50 : ℚ) / 37) ^ d' * gsSqQ B (i + d') (by omega) := h1
        _ ≤ ((50 : ℚ) / 37) ^ d' * (((50 : ℚ) / 37) * gsSqQ B (i + d' + 1) (by omega)) :=
            mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num) _)
        _ = ((50 : ℚ) / 37) ^ d' * ((50 : ℚ) / 37) * gsSqQ B (i + (d' + 1)) (by omega) := by ring_nf
  have hw := hwalk (j - i) (by omega)
  have heq : gsSqQ B (i + (j - i)) (by omega) = gsSqQ B j hjk := by congr 1; omega
  rwa [heq] at hw

/-- Cycle cost helpers for `BlockLLL` (`k ≤ 33, L = 30`). -/
def cBlllBareiss (k L : Nat) : Nat :=
  20 + k * (76 + 16 * L + k * (42 + 14 * L + k * (230 + 120 * L + L * (13 + 21 * L)))) +
    bmISum k 0 k * (32 + 8 * L) +
    bmLSum k 0 k * (490 + 320 * L + 2 * L * (13 + 21 * L) + 128 * L * (76 + 40 * L))

def cBlllRdiv (L : Nat) : Nat := 290 + 240 * L + 128 * L * (76 + 40 * L)

def cBlllSrStep (k L : Nat) : Nat := 80 + cBlllRdiv L + (4 + 8 * L) + (2 + 13 * k) + cBlllBareiss k L

def cSrRow (k L : Nat) : Nat := 10 + k * cBlllSrStep k L

def cBlllLov1 (L : Nat) : Nat :=
  100 + (3 + 8 * L) + 2 * (120 + 64 * L + L * (13 + 21 * L)) + 2 * (4 + 15 * (2 * L))

def cBlllLov2 (L : Nat) : Nat :=
  60 + (120 + 64 * L + L * (13 + 21 * L)) + 2 * (4 + 15 * (2 * L)) + (14 + 10 * (2 * L))

def cBlllLov (k L : Nat) : Nat :=
  cBlllLov1 L + cBlllLov2 L + 40 + (3 + 8 * L) + (2 + 10 * k) + cBlllBareiss k L

def cBlllIter (k L : Nat) : Nat := 20 + cSrRow k L + cBlllLov k L

def cBlockLLL (k L : Nat) : Nat := 10 + cBlllBareiss k L + (2 * 2149488 + k) * cBlllIter k L


/-- Direct `|μ|`-tracking certificate for `sr_row`: avoids the `(50/37)^(i-1)` loss of the
weighted-energy window bound when `|μ_{i,l}|` is bounded directly (e.g. after primal/dual insert). -/
def SrRowDirectCert {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hik : i < k) : Prop :=
  ∃ M_mu : ℚ, 0 ≤ M_mu ∧
    (∀ l (hl : l < i), |gsMuQ B i l hik (by omega)| ≤ M_mu) ∧
    ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) < (2 : ℚ) ^ 60 ∧
    (2 : ℚ) ^ 59 * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)) ^ 2) ≤ (2 : ℚ) ^ 122

/-- Generalized direct `|μ|`-tracking certificate parameterized by a tighter uniform `gsSqQ` cap `M_gs`
(e.g. `M_gs = 32 * 2^48 = 2^53` for `dim-32` where `entryBits ≤ 24`). -/
def SrRowDirectCertM {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hik : i < k) : Prop :=
  ∃ M_gs M_mu : ℚ, 0 ≤ M_gs ∧ 0 ≤ M_mu ∧
    (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
    (∀ l (hl : l < i), |gsMuQ B i l hik (by omega)| ≤ M_mu) ∧
    ((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2) < (2 : ℚ) ^ 60 ∧
    M_gs * (1 + (i : ℚ) * (((3 : ℚ) / 2) ^ i * (M_mu + 1 / 2)) ^ 2) ≤ (2 : ℚ) ^ 122

/-- Tight exact-prefix-sum weighted-energy window certificate for `sr_row`: uses the exact
`(j + 1)`-term partial geometric sum with `D (j + 1)` instead of the loose `i`-term sum with `D j`. -/
def SrRowWindowTightCert {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hik : i < k) : Prop :=
  ∃ (W_min M_gs M_row : ℚ) (C_lo W D : Nat → ℚ),
    (∀ j, j < i → 0 ≤ C_lo j) ∧ 0 < W_min ∧ 0 ≤ M_gs ∧
    (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
    (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
    M_row ≤ D i ∧ rowSqQ B i hik ≤ M_row ∧
    (∀ j (hji : j < i),
      0 ≤ D (j + 1) ∧
      (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * M_gs ≤ D j ∧
      (33 : ℚ) / 32 * (C_lo j * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2 ∧
      (((50 : ℚ) / 37) ^ (i - 1 - j) * ((((50 : ℚ) / 37) ^ (j + 1) - 1) / ((13 : ℚ) / 37))) *
        (1 / W_min) * D (j + 1) + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) ∧
    (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo j * (gsSqQ B j (by omega) * W j)) ∧
    (∀ j (hji : j < i), ∀ l (hl : l < j),
      gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j))

/-- Unified size-reduction row certificate for `sr_row` / `block_lll`:
either the weighted-energy window certificate, the direct `|μ|`-tracking certificate,
the exact-prefix-sum tight window certificate, or the `M_gs`-parameterized direct certificate. -/
def SrRowCert {k : Nat} (B : Fin k → Fin k → Int) (i : Nat) (hik : i < k) : Prop :=
  (∃ (W_min M_gs M_row : ℚ) (C_lo W D : Nat → ℚ),
    (∀ j, j < i → 0 ≤ C_lo j) ∧ 0 < W_min ∧ 0 ≤ M_gs ∧
    (∀ l, l < i → W_min ≤ W l) ∧ (∀ l, l < i → W l ≤ 1) ∧
    (∀ t (ht : t < k), gsSqQ B t ht ≤ M_gs) ∧
    M_row ≤ D i ∧ rowSqQ B i hik ≤ M_row ∧
    (∀ j (hji : j < i),
      0 ≤ D (j + 1) ∧
      (291 : ℚ) / 128 * D (j + 1) + (99 : ℚ) / 16 * M_gs ≤ D j ∧
      (33 : ℚ) / 32 * (C_lo j * ((50 : ℚ) / 37) ^ (i - 1 - j) * D (j + 1)) + 33 / 4 < ((2 : ℚ) ^ 62) ^ 2 ∧
      ((((50 : ℚ) / 37) ^ i - 1) / ((13 : ℚ) / 37)) * (1 / W_min) * D j + 9 * (2 : ℚ) ^ 59 ≤ (2 : ℚ) ^ 125) ∧
    (∀ j (hji : j < i), (1 : ℚ) ≤ C_lo j * (gsSqQ B j (by omega) * W j)) ∧
    (∀ j (hji : j < i), ∀ l (hl : l < j),
      gsSqQ B l (by omega) * W l ≤ ((50 : ℚ) / 37) ^ (j - l) * (gsSqQ B j (by omega) * W j)))
  ∨ SrRowDirectCert B i hik
  ∨ SrRowWindowTightCert B i hik
  ∨ SrRowDirectCertM B i hik


end HermiteSVP.Gen
