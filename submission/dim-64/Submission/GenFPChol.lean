import Submission.GenFPGram
import Submission.BigIntOps3

/-!
# Verified Fixed-Point Cholesky Row Computation (`fp_chol_row`, 850..966)

Defines the pure mathematical recurrence `fpCholR` / `fpCholMU` (independent of RV64IM state)
and proves `run_fp_chol_row` computes `R_row[0..i+mode-1] = fpCholR` and `MU_row[0..i-1] = fpCholMU`
for BOTH `mode = 0` (unreduced pass) and `mode = 1` (reduced pass).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP

private theorem getS_of_rdW_eq {s s' : State} {dst src L : Nat}
    (h : ∀ t < L, rdW s' (dst + 8 * t) = rdW s (src + 8 * t)) :
    getS s' dst L = getS s src L := by
  unfold getS; rw [getU_eq_of_rdW_eq h]

private theorem getU_of_mem_eq {s s' : State} (h : s'.mem = s.mem) (ptr L : Nat) :
    getU s' ptr L = getU s ptr L :=
  getU_eq_of_rdW_eq fun t _ => rdW_of_mem_eq h (ptr + 8 * t)

-- =====================================================================
-- 1. Pure mathematical recurrence `fpCholR` / `fpCholMU`
-- =====================================================================

/-- Pure fixed-point Cholesky row recurrence matching `fp_chol_row` with `invD[j] = ⌊2^(P+272)/D[j]⌋`. -/
def fpCholR {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (i P : Nat) (hi : i < k) : Nat → Int
  | j =>
    if hj : j < k then
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ P -
        ∑ l : Fin j,
          ((if j < i then MU j l.val
            else (fpCholR B MU D i P hi l.val * ((2 : Int) ^ (P + 272) / D l.val)) / (2 : Int) ^ 272) *
            fpCholR B MU D i P hi l.val) / ((2 : Int) ^ P)
    else 0
termination_by j => j

def fpCholMU {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (i P : Nat) (hi : i < k) (j : Nat) : Int :=
  (fpCholR B MU D i P hi j * ((2 : Int) ^ (P + 272) / D j)) / (2 : Int) ^ 272

theorem fpCholR_eq {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (i P : Nat) (hi : i < k) {j : Nat} (hj : j ≤ i) :
    fpCholR B MU D i P hi j =
      gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ P -
        ∑ l ∈ Finset.range j,
          ((if j < i then MU j l else fpCholMU B MU D i P hi l) *
            fpCholR B MU D i P hi l) / ((2 : Int) ^ P) := by
  conv_lhs => rw [fpCholR]
  have hjk : j < k := by omega
  simp only [hjk, dite_true]
  congr 1
  simp only [fpCholMU]
  rw [Fin.sum_univ_eq_sum_range (fun l =>
    ((if j < i then MU j l else (fpCholR B MU D i P hi l * ((2 : Int) ^ (P + 272) / D l)) / (2 : Int) ^ 272) *
      fpCholR B MU D i P hi l) / ((2 : Int) ^ P)) j]

/-- Exact Swap-Cascade prefix identity: after swapping rows `i - 1` and `i` (`2 ≤ i < k`),
row `i - 1` of `B2` has bit-for-bit identical `fpCholR` for all `j < i - 1`. -/
theorem fpCholR_swap_pred {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i P : Nat} (hi : i < k) (hi2 : 2 ≤ i) :
    let B2 := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
    ∀ j, j < i - 1 → fpCholR B2 MU D (i - 1) P (by omega) j = fpCholR B MU D i P hi j := by
  intro B2 j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    rw [fpCholR_eq B2 MU D (i - 1) P (by omega) (by omega), fpCholR_eq B MU D i P hi (by omega)]
    have hgram : gramMat B2 ⟨i - 1, by omega⟩ ⟨j, by omega⟩ = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ := by
      unfold gramMat; simp only [Matrix.of_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have h1 : B2 ⟨i - 1, by omega⟩ r = B ⟨i, hi⟩ r := by
        simp [B2, rowSwap]
      have hne1 : (⟨j, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : (⟨j, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have h2 : B2 ⟨j, by omega⟩ r = B ⟨j, by omega⟩ r := by
        dsimp only [B2, rowSwap]; rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      rw [h1, h2]
    rw [hgram]
    congr 1
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlj : l < j := Finset.mem_range.mp hl
    simp only [hj, show j < i by omega, ite_true, ih l hlj (by omega)]

/-- Exact Swap-Cascade `MU_row` prefix identity for `j < i - 1`. -/
theorem fpCholMU_swap_pred {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i P : Nat} (hi : i < k) (hi2 : 2 ≤ i) :
    let B2 := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
    ∀ j, j < i - 1 → fpCholMU B2 MU D (i - 1) P (by omega) j = fpCholMU B MU D i P hi j := by
  intro B2 j hj
  unfold fpCholMU
  rw [fpCholR_swap_pred B MU D hi hi2 j hj]

/-- Exact Swap-Cascade diagonal identity:
`fpCholR B2 (i-1) (i-1) = fpCholR B i i + (fpCholMU B i (i-1) * fpCholR B i (i-1)) / 2^P`. -/
theorem fpCholR_swap_diag {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i P : Nat} (hi : i < k) (hi2 : 2 ≤ i) :
    let B2 := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
    fpCholR B2 MU D (i - 1) P (by omega) (i - 1) =
      fpCholR B MU D i P hi i +
        (fpCholMU B MU D i P hi (i - 1) * fpCholR B MU D i P hi (i - 1)) / ((2 : Int) ^ P) := by
  intro B2
  rw [fpCholR_eq B2 MU D (i - 1) P (by omega) le_rfl, fpCholR_eq B MU D i P hi le_rfl]
  have hgram : gramMat B2 ⟨i - 1, by omega⟩ ⟨i - 1, by omega⟩ = gramMat B ⟨i, hi⟩ ⟨i, hi⟩ := by
    unfold gramMat; simp only [Matrix.of_apply]
    refine Finset.sum_congr rfl fun r _ => by simp [B2, rowSwap]
  have hi_eq : i = (i - 1) + 1 := by omega
  have hsum_split : ∑ l ∈ Finset.range i,
        ((if i < i then MU i l else fpCholMU B MU D i P hi l) * fpCholR B MU D i P hi l) / ((2 : Int) ^ P) =
      (∑ l ∈ Finset.range (i - 1),
        (fpCholMU B MU D i P hi l * fpCholR B MU D i P hi l) / ((2 : Int) ^ P)) +
      (fpCholMU B MU D i P hi (i - 1) * fpCholR B MU D i P hi (i - 1)) / ((2 : Int) ^ P) := by
    have h := Finset.sum_range_succ (fun l =>
      ((if i < i then MU i l else fpCholMU B MU D i P hi l) * fpCholR B MU D i P hi l) / ((2 : Int) ^ P)) (i - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at h
    simpa only [lt_self_iff_false, ite_false] using h
  have hsum_eq : ∑ l ∈ Finset.range (i - 1),
        ((if i - 1 < i - 1 then MU (i - 1) l else fpCholMU B2 MU D (i - 1) P (by omega) l) *
          fpCholR B2 MU D (i - 1) P (by omega) l) / ((2 : Int) ^ P) =
      ∑ l ∈ Finset.range (i - 1),
        (fpCholMU B MU D i P hi l * fpCholR B MU D i P hi l) / ((2 : Int) ^ P) := by
    refine Finset.sum_congr rfl fun l hl => ?_
    have hli : l < i - 1 := Finset.mem_range.mp hl
    simp only [lt_self_iff_false, ite_false]
    rw [fpCholMU_swap_pred B MU D hi hi2 l hli, fpCholR_swap_pred B MU D hi hi2 l hli]
  rw [hgram, hsum_split, hsum_eq]; ring

/-- Memory footprint modified inside `fc_j_loop` (excludes `sb + 8` saved `ra`; leaves `B`, `Btmp`, `D`, `MU`, `invD`, and `sb + 0,8,48,64,88,96..120,240` untouched). -/
def FPCholLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 72 ∨ a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 10) ∨
  InRange a lay.rBase lay.muBase

/-- Memory footprint modified by `fp_chol_row` (leaves `B`, `Btmp`, `D`, `MU`, `invD`, `T_ONE`, and `sb + 0, 48, 64, 88, 96..120, 240` untouched). -/
def FPCholMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 8 ∨ FPCholLoopMod lay a

private theorem not_fpCholLoopMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 8 ∨ off = 48 ∨ off = 64 ∨ off = 88 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPCholLoopMod lay (lay.sb + off) := by
  intro h
  simp only [FPCholLoopMod, MulsHdr, InRange,
    FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h|h|h|h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem not_fpCholLoopMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPCholLoopMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hlt := lay.bAddr_lt_sb hr hc ht
  simp only [FPCholLoopMod, MulsHdr, InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholLoopMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPCholLoopMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  simp only [FPCholLoopMod, MulsHdr, InRange,
    FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h|h|h|h|h
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholLoopMod_invDAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPCholLoopMod lay (lay.invDAddr j + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.invDAddr j + 8 * t := by
    simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
  simp only [FPCholLoopMod, MulsHdr, InRange,
    FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h|h|h|h|h
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

/-- Exact cycle bounds for `fp_chol_row` (native leaf Gram + reciprocal-cached `invD[j]` + register `5×5` `bi_mul_s5`). -/
def cyFPCholInner : Nat :=
  65 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W) + cyBiMulS5 + (4 + 15 * FP_L_W) + (8 + 15 * FP_L_W)

def cyFPCholBase (k : Nat) : Nat :=
  40 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (4 + 8 * (FP_L_W - FP_P_WORDS))

def cyFPCholDiv (_mode : Nat) : Nat :=
  20 + cyBiMulS5 + (11 * FP_L_W + 1)

def cyFPCholLoop (k mode : Nat) : Nat → Nat → Nat
  | _, 0 => 5
  | j, rem + 1 =>
    cyFPCholBase k + j * cyFPCholInner +
      (if rem = 0 ∧ mode = 1 then 3 else cyFPCholDiv mode) +
      cyFPCholLoop k mode (j + 1) rem

private theorem cyFPCholLoop_ge5 (k mode j rem : Nat) : 5 ≤ cyFPCholLoop k mode j rem := by
  induction rem generalizing j with
  | zero => unfold cyFPCholLoop; omega
  | succ r ih => have := ih (j + 1); unfold cyFPCholLoop; omega

private theorem cyFPCholLoop_mono {k mode : Nat} :
    ∀ (r1 r2 j : Nat), r1 ≤ r2 → cyFPCholLoop k mode j r1 ≤ cyFPCholLoop k mode j r2 := by
  intro r1
  induction r1 with
  | zero =>
    intro r2 j _
    cases r2 with
    | zero => exact le_rfl
    | succ r2 =>
      have h := cyFPCholLoop_ge5 k mode (j + 1) r2
      unfold cyFPCholLoop; omega
  | succ r1 ih =>
    intro r2 j hle
    cases r2 with
    | zero => omega
    | succ r2 =>
      have hstep := ih r2 (j + 1) (by omega)
      have hdiv_ge3 : 3 ≤ cyFPCholDiv mode := by unfold cyFPCholDiv; omega
      unfold cyFPCholLoop
      split_ifs <;> omega

def cyFPChol (k mode : Nat) : Nat :=
  15 + cyFPCholLoop k mode 0 (if mode = 0 then k - 1 else k)

def cyFPCholAt (k mode i : Nat) : Nat :=
  15 + cyFPCholLoop k mode 0 (i + mode)

/-- Memory frame for the inner `fc_l_loop` (`878..930`) at index `j`: modifies only `sb + 80`, `MulsHdr`,
temps `slot 0..18`, and `lay.rAddr j` (leaves all `rAddr t` for `t ≠ j`, all `muRowAddr`, `B`, `D`, `MU`, `sb+0,8,64,72,88` untouched!). -/
def FPCholInnerMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 8) ∨
  InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)

private theorem fpCholInnerMod_to_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j a : Nat} (hj : j < k) (h : FPCholInnerMod lay j a) :
    FPCholLoopMod lay a := by
  simp only [FPCholInnerMod, FPCholLoopMod, InRange,
    FPLayout.rAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.slot] at h ⊢
  rcases h with h|h|h|h
  · right; left; exact h
  · right; right; left; exact h
  · right; right; right; left; omega
  · right; right; right; right
    have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1; omega

/-- Inner loop `fc_l` (`878..930`): subtracts `∑_{l = l0..j-1} ((mu_l * R_row[l]) / 2^P)` from `R_row[j]`. -/
private theorem run_fc_l_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (R_prev MU_prev : Nat → Int) (MU : Nat → Nat → Int)
    {i j : Nat} (hi : i < k) (hji : j ≤ i)
    (g_ij : Int)
    (hpart_fit : ∀ l ≤ j,
      let v := g_ij * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1))
    (hterm_fit : ∀ l < j,
      let q := ((if j < i then MU j l else MU_prev l) * R_prev l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem l : Nat) (s : State),
      l + rem = j →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_l) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 l →
      (∀ t < j, getS s (lay.rAddr t) FP_L_W = R_prev t) →
      (j < i → ∀ t < j, 2 * getS s (lay.muAddr j t) FP_L_MU = MU j t) →
      (j = i → ∀ t < j, getS s (lay.muRowAddr t) FP_L_W = MU_prev t) →
      getS s (lay.rAddr j) FP_L_W =
        g_ij * (2 : Int) ^ FP_P -
          ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyFPCholInner + 3) (rem * cyFPCholInner + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_ldone) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPCholInnerMod lay j) ∧
        getS sf (lay.rAddr j) FP_L_W =
          g_ij * (2 : Int) ^ FP_P -
            ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hj_lt_k : j < k := by omega
  have hj_lt63 : j < 2 ^ 63 := lt_of_lt_of_le hj_lt_k (le_trans lay.hkN (by decide))
  have hi_lt63 : i < 2 ^ 63 := lt_of_lt_of_le hi (le_trans lay.hkN (by decide))
  have hLW_pos : 0 < FP_L_W := by decide
  have hLMU_pos : 0 < FP_L_MU := by decide
  have hLMU_le_W : FP_L_MU ≤ FP_L_W := by decide
  have hPW_pos : 0 < FP_P_WORDS := by decide
  have hPW_lt_W : FP_P_WORDS < FP_L_W := by decide
  have hse_ok : BufOk regions (lay.slot 3) FP_L_W true := lay.slot_ok (idx := 3) (w := 1) (by decide)
  have htg_ok : BufOk regions (lay.slot 6) (2 * FP_L_W) true := lay.slot_ok (idx := 6) (w := 2) (by decide)
  have hsa_ok : BufOk regions (lay.slot 4) FP_L_W true := lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hsb_ok : BufOk regions (lay.slot 4) FP_L_W true := lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hrj_ok : BufOk regions (lay.rAddr j) FP_L_W true := lay.rAddr_ok hj_lt_k
  intro rem
  induction rem with
  | zero =>
    intro l s hlj hpc hregs h64 h72 h80 _ _ _ hacc
    have hle : l = j := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 390) (addr := lay.sb + 80) (by omega) hpc dec_390
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 391) (addr := lay.sb + 72) (by omega) hpc1 dec_391
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 392) (target := 442) (by omega) hpc2 dec_392
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2,
          rdW_of_mem_eq hm1 _, h72,
          bv64_bge_true_of_ge (i := l) (L := j) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 392) (off := 200) (target := 442) (by decide) (by omega)))
    have hregs3 : FPRegs lay s3 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs
    have hrun := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
    refine ⟨s3, hrun.mono (by omega) (by omega), hpc3, hregs3, MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, ?_⟩
    rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)) _ _, hacc, hle]
  | succ rem ih =>
    intro l s hlj hpc hregs h64 h72 h80 hR_mem hMU_mem hMUr_mem hacc
    have hl_lt_j : l < j := by omega
    have hl_lt_k : l < k := by omega
    have hrl_ok : BufOk regions (lay.rAddr l) FP_L_W false := (lay.rAddr_ok hl_lt_k).toRead
    -- 878..881: LD l, LD j, BGE (not taken), LD i
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 390) (addr := lay.sb + 80) (by omega) hpc dec_390
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 391) (addr := lay.sb + 72) (by omega) hpc1 dec_391
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 392) (target := 393) (by omega) hpc2 dec_392
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2,
          rdW_of_mem_eq hm1 _, h72,
          bv64_bge_false_of_lt hl_lt_j hj_lt63, hpc2, pc_add4]; rfl)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 393) (addr := lay.sb + 64) (by omega) hpc3 dec_393
      (by rw [(hr3 .x21).trans ((hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21)),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hregs4 : FPRegs lay s4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr4 r hne.2.2).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))) hregs
    have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 l :=
      (hr4 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h80)))
    have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 j :=
      (hr4 .x6 (by decide)).trans ((hr3 .x6).trans (hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h72)))
    have hx7_4v : s4.getReg .x7 = BitVec.ofNat 64 i :=
      hx7_4.trans (by rw [rdW_of_mem_eq (hm3.trans (hm2.trans hm1)) _]; exact h64)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    -- Branch 882: load T_SE (slot 14) = if j < i then MU j l else MU_prev l, landing at fc_mul (904)
    have hload_se : ∃ s_m : State,
        GuardedRunsLe regions s4 s_m (20 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W) + (8 + 15 * FP_L_W)) (20 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W) + (8 + 15 * FP_L_W)) ∧
        s_m.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_mul) ∧
        FPRegs lay s_m ∧
        MemOnlyIn s4 s_m (lay.slot 3) (lay.slot 3 + 8 * FP_L_W) ∧
        getS s_m (lay.slot 3) FP_L_W = if j < i then MU j l else MU_prev l := by
      by_cases hlt : j < i
      · -- 882: BEQ x6, x7, fc_mu_row (not taken since j < i)
        have hne_bv : (BitVec.ofNat 64 j == BitVec.ofNat 64 i) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have hv := congrArg BitVec.toNat heq
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at hv; omega
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s4)
          (idx := 394) (target := 395) (by omega) hpc4 dec_394
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx6_4, hx7_4v, hne_bv, hpc4, pc_add4]; rfl)
        -- 883..889: mu_tri_addr(x11, x6=j, x5=l, tmp=x28)
        obtain ⟨a2, ra2, ha2pc, ha2m, hx28_2, ha2r⟩ := step_addi_neg1_ex (idx := 395) (rd := .x28)
          (by omega) ha1pc dec_395 ((ha1r .x6).trans hx6_4) (by omega) (by omega) (by decide)
        obtain ⟨a3, ra3, ha3pc, ha3m, hx28_3, ha3r⟩ := step_mul_nat_ex (idx := 396) (rd := .x28)
          (by omega) ha2pc dec_396 ((ha2r .x6 (by decide)).trans ((ha1r .x6).trans hx6_4)) hx28_2 (by decide)
        obtain ⟨a4, ra4, ha4pc, ha4m, hx28_4, ha4r⟩ := step_srli1_nat_ex (idx := 397) (rd := .x28)
          (by omega) ha3pc dec_397 hx28_3 (by
            have h1 : j * (j - 1) ≤ FP_N * FP_N := Nat.mul_le_mul (by omega) (by omega)
            exact lt_of_le_of_lt h1 (by decide)) (by decide)
        obtain ⟨a5, ra5, ha5pc, ha5m, hx28_5, ha5r⟩ := step_add_nat_ex (idx := 398) (rd := .x28)
          (by omega) ha4pc dec_398 hx28_4
          ((ha4r .x5 (by decide)).trans ((ha3r .x5 (by decide)).trans ((ha2r .x5 (by decide)).trans ((ha1r .x5).trans hx5_4)))) (by decide)
        obtain ⟨a6, ra6, ha6pc, ha6m, hx11_6, ha6r⟩ := step_li_nat_ex (idx := 399) (rd := .x11) (rd_nat := 8 * FP_L_MU)
          (by omega) ha5pc dec_399 (by decide) (by decide) (by decide)
        obtain ⟨a7, ra7, ha7pc, ha7m, hx28_7, ha7r⟩ := step_mul_nat_ex (idx := 400) (rd := .x28)
          (by omega) ha6pc dec_400 ((ha6r .x28 (by decide)).trans hx28_5) hx11_6 (by decide)
        obtain ⟨a8, ra8, ha8pc, ha8m, hx11_8, ha8r⟩ := step_add_nat_ex (idx := 401) (rd := .x11)
          (by omega) ha7pc dec_401
          ((ha7r .x26 (by decide)).trans ((ha6r .x26 (by decide)).trans ((ha5r .x26 (by decide)).trans ((ha4r .x26 (by decide)).trans ((ha3r .x26 (by decide)).trans ((ha2r .x26 (by decide)).trans ((ha1r .x26).trans hregs4.hx26)))))))
          hx28_7 (by decide)
        -- 890..895: taddr(x10, 14), a2=FP_L_MU, a3=FP_L_W, JAL bi_sext
        obtain ⟨a9, ra9, ha9pc, ha9m, hx10_9, ha9r⟩ := step_li_nat_ex (idx := 402) (rd := .x10) (rd_nat := 3)
          (by omega) ha8pc dec_402 (by decide) (by decide) (by decide)
        have hregs8 : FPRegs lay a8 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (ha8r r hne.2).trans ((ha7r r hne.1).trans ((ha6r r hne.2).trans ((ha5r r hne.1).trans ((ha4r r hne.1).trans ((ha3r r hne.1).trans ((ha2r r hne.1).trans (ha1r r)))))))) hregs4
        obtain ⟨a10, ra10, ha10pc, ha10m, hx10_10, ha10r⟩ := step_mul_nat_ex (idx := 403) (rd := .x10)
          (by omega) ha9pc dec_403 hx10_9 ((ha9r .x18 (by decide)).trans hregs8.hx18) (by decide)
        obtain ⟨a11, ra11, ha11pc, ha11m, hx10_11, ha11r⟩ := step_add_nat_ex (idx := 404) (rd := .x10)
          (by omega) ha10pc dec_404 ((ha10r .x22 (by decide)).trans ((ha9r .x22 (by decide)).trans hregs8.hx22)) hx10_10 (by decide)
        obtain ⟨a12, ra12, ha12pc, ha12m, hx12_12, ha12r⟩ := step_li_nat_ex (idx := 405) (rd := .x12) (rd_nat := FP_L_MU)
          (by omega) ha11pc dec_405 (by decide) (by decide) (by decide)
        obtain ⟨a13, ra13, ha13pc, ha13m, hx13_13, ha13r⟩ := step_addi_nat_ex (idx := 406) (rd := .x13) (off := 0)
          (by omega) ha12pc dec_406
          ((ha12r .x9 (by decide)).trans ((ha11r .x9 (by decide)).trans ((ha10r .x9 (by decide)).trans ((ha9r .x9 (by decide)).trans hregs8.hx9))))
          (by decide) (by decide) (by decide)
        obtain ⟨a14, ra14, ha14pc, ha14m, hx1_14, ha14r⟩ := step_jal_ex (regions := regions) (s := a13)
          (idx := 407) (target := 315) (rd := .x1) (by omega) ha13pc dec_407
          (pc_jal_bwd (idx := 407) (off := 2096784) (target := 315) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmu_ok := (lay.muAddr_ok hj_lt_k hl_lt_j).toRead
        have hdisj : lay.slot 3 + 8 * FP_L_W ≤ lay.muAddr j l := by
          simp only [FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase,
            FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega
        obtain ⟨a15, ra15, ha15pc, ha15reg, ha15mem, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := a14)
          (dst := lay.slot 3) (src := lay.muAddr j l) (Ls := FP_L_MU) (Ld := FP_L_W) (ret := 408)
          hse_ok hmu_ok (Or.inr (Or.inl hdisj)) hLMU_pos hLW_pos (by decide) (by decide) (by omega)
          ha14pc hx1_14
          ((ha14r .x10 (by decide)).trans ((ha13r .x10 (by decide)).trans ((ha12r .x10 (by decide)).trans hx10_11)))
          ((ha14r .x11 (by decide)).trans ((ha13r .x11 (by decide)).trans ((ha12r .x11 (by decide)).trans ((ha11r .x11 (by decide)).trans ((ha10r .x11 (by decide)).trans ((ha9r .x11 (by decide)).trans hx11_8))))))
          ((ha14r .x12 (by decide)).trans ((ha13r .x12 (by decide)).trans hx12_12))
          ((ha14r .x13 (by decide)).trans (by simpa using hx13_13))
        have hm14_4 : a14.mem = s4.mem :=
          ha14m.trans (ha13m.trans (ha12m.trans (ha11m.trans (ha10m.trans (ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m))))))))))))
        have hregs_a14 : FPRegs lay a14 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (ha14r r hne.2.2.2).trans ((ha13r r hne.2.2.1).trans ((ha12r r hne.2.1).trans ((ha11r r hne.1).trans ((ha10r r hne.1).trans (ha9r r hne.1)))))) hregs8
        have hregs_a15 : FPRegs lay a15 := FPRegs.of_leaf ha15reg hregs_a14
        have hx10_a15 : a15.getReg .x10 = BitVec.ofNat 64 (lay.slot 3) :=
          (ha15reg .x10 (by decide)).trans
            ((ha14r .x10 (by decide)).trans ((ha13r .x10 (by decide)).trans
              ((ha12r .x10 (by decide)).trans hx10_11)))
        have hx13_a15 : a15.getReg .x13 = BitVec.ofNat 64 FP_L_W :=
          (ha15reg .x13 (by decide)).trans ((ha14r .x13 (by decide)).trans (by simpa using hx13_13))
        have hslot_a15 : getS a15 (lay.slot 3) FP_L_W = getS s (lay.muAddr j l) FP_L_MU := by
          rw [hsext15 hLMU_le_W, getS_of_mem_eq hm14_4 _ _, getS_of_mem_eq hm4_s _ _]
        have hTb_a := getS_bounds s (lay.muAddr j l) FP_L_MU hLMU_pos
        have hlo_a15 : -(2 ^ (64 * FP_L_W - 1) : Int) ≤
            getS a15 (lay.slot 3) FP_L_W + getS a15 (lay.slot 3) FP_L_W := by
          rw [hslot_a15]
          have h191 : (2 : Int) ^ (64 * FP_L_MU - 1) = 2 ^ 191 := by rfl
          have h319 : (2 : Int) ^ (64 * FP_L_W - 1) = 2 ^ 319 := by rfl
          have hrel : (2 : Int) ^ 192 = 2 * 2 ^ 191 := by
            rw [show (192 : Nat) = 191 + 1 by decide, pow_succ']
          have hpow_le : (2 : Int) ^ 192 ≤ 2 ^ 319 := pow_le_pow_right₀ (by decide) (by decide)
          have hx := hTb_a.1; rw [h191] at hx; rw [h319]
          have hneg : -(2 : Int) ^ 319 ≤ -(2 : Int) ^ 192 := neg_le_neg hpow_le
          have hstep : -(2 : Int) ^ 192 ≤
              getS s (lay.muAddr j l) FP_L_MU + getS s (lay.muAddr j l) FP_L_MU := by
            rw [hrel]; linarith [hx]
          exact le_trans hneg hstep
        have hhi_a15 : getS a15 (lay.slot 3) FP_L_W + getS a15 (lay.slot 3) FP_L_W <
            (2 : Int) ^ (64 * FP_L_W - 1) := by
          rw [hslot_a15]
          have h191 : (2 : Int) ^ (64 * FP_L_MU - 1) = 2 ^ 191 := by rfl
          have h319 : (2 : Int) ^ (64 * FP_L_W - 1) = 2 ^ 319 := by rfl
          have hrel : (2 : Int) ^ 192 = 2 * 2 ^ 191 := by
            rw [show (192 : Nat) = 191 + 1 by decide, pow_succ']
          have hpow_le : (2 : Int) ^ 192 ≤ 2 ^ 319 := pow_le_pow_right₀ (by decide) (by decide)
          have hx := hTb_a.2; rw [h191] at hx; rw [h319]
          calc getS s (lay.muAddr j l) FP_L_MU + getS s (lay.muAddr j l) FP_L_MU
              < 2 * 2 ^ 191 := by linarith [hx]
            _ = 2 ^ 192 := by rw [hrel]
            _ ≤ 2 ^ 319 := hpow_le
        -- 408 -> 969..972 -> 416: double the sign-extended MU entry
        obtain ⟨a16, ra16, ha16pc, ha16reg, ha16mem, ha16val⟩ :=
          run_mu_double_chol lay hLW_pos (by decide) hse_ok ha15pc hx10_a15 hx13_a15 hlo_a15 hhi_a15
        have hregs16 : FPRegs lay a16 :=
          FPRegs.of_sregs (fun r hr => by
            have hnot : IsNotLeafTemp r := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h1 : r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h11 : r ≠ .x11 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have h12 : r ≠ .x12 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact ha16reg r hnot h1 h11 h12) hregs_a15
        have hrun_a := ((((((((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo (GuardedRunsLe.of_exact ra9)).thenDo (GuardedRunsLe.of_exact ra10)).thenDo (GuardedRunsLe.of_exact ra11)).thenDo (GuardedRunsLe.of_exact ra12)).thenDo (GuardedRunsLe.of_exact ra13)).thenDo (GuardedRunsLe.of_exact ra14)).thenDo ra15 |>.thenDo ra16
        refine ⟨a16, hrun_a.mono (by omega) (by omega), ha16pc, hregs16,
          ((MemOnlyIn.of_mem_eq hm14_4 _ _).trans ha15mem).trans ha16mem, ?_⟩
        rw [ha16val, hslot_a15, if_pos hlt, ← hMU_mem hlt l hl_lt_j]
        ring
      · -- j == i: 882 BEQ taken -> 897..903: bi_copy(slot 14, muRowAddr l, FP_L_W)
        have hjeq : j = i := by omega
        obtain ⟨b1, rb1, hb1pc, hb1m, hb1r⟩ := step_br_ex (regions := regions) (s := s4)
          (idx := 394) (target := 409) (by omega) hpc4 dec_394
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx6_4, hx7_4v, hjeq, beq_self_eq_true, hpc4]
            simp only [ite_true]
            exact congrArg (s4.setPC) (pc_branch_fwd (idx := 394) (off := 60) (target := 409) (by decide) (by omega)))
        obtain ⟨b2, rb2, hb2pc, hb2m, hx28_2, hb2r⟩ := step_mul_nat_ex (idx := 409) (rd := .x28)
          (by omega) hb1pc dec_409 ((hb1r .x5).trans hx5_4) ((hb1r .x18).trans hregs4.hx18) (by decide)
        obtain ⟨b3, rb3, hb3pc, hb3m, hx11_3, hb3r⟩ := step_add_nat_ex (idx := 410) (rd := .x11)
          (by omega) hb2pc dec_410 ((hb2r .x25 (by decide)).trans ((hb1r .x25).trans hregs4.hx25)) hx28_2 (by decide)
        obtain ⟨b4, rb4, hb4pc, hb4m, hx10_4, hb4r⟩ := step_li_nat_ex (idx := 411) (rd := .x10) (rd_nat := 3)
          (by omega) hb3pc dec_411 (by decide) (by decide) (by decide)
        obtain ⟨b5, rb5, hb5pc, hb5m, hx10_5, hb5r⟩ := step_mul_nat_ex (idx := 412) (rd := .x10)
          (by omega) hb4pc dec_412 hx10_4
          ((hb4r .x18 (by decide)).trans ((hb3r .x18 (by decide)).trans ((hb2r .x18 (by decide)).trans ((hb1r .x18).trans hregs4.hx18)))) (by decide)
        obtain ⟨b6, rb6, hb6pc, hb6m, hx10_6, hb6r⟩ := step_add_nat_ex (idx := 413) (rd := .x10)
          (by omega) hb5pc dec_413
          ((hb5r .x22 (by decide)).trans ((hb4r .x22 (by decide)).trans ((hb3r .x22 (by decide)).trans ((hb2r .x22 (by decide)).trans ((hb1r .x22).trans hregs4.hx22)))))
          hx10_5 (by decide)
        obtain ⟨b7, rb7, hb7pc, hb7m, hx12_7, hb7r⟩ := step_addi_nat_ex (idx := 414) (rd := .x12) (off := 0)
          (by omega) hb6pc dec_414
          ((hb6r .x9 (by decide)).trans ((hb5r .x9 (by decide)).trans ((hb4r .x9 (by decide)).trans ((hb3r .x9 (by decide)).trans ((hb2r .x9 (by decide)).trans ((hb1r .x9).trans hregs4.hx9))))))
          (by decide) (by decide) (by decide)
        obtain ⟨b8, rb8, hb8pc, hb8m, hx1_8, hb8r⟩ := step_jal_ex (regions := regions) (s := b7)
          (idx := 415) (target := 9) (rd := .x1) (by omega) hb7pc dec_415
          (pc_jal_bwd (idx := 415) (off := 2095528) (target := 9) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmur_ok := (lay.muRowAddr_ok hl_lt_k).toRead
        have hdisj : lay.slot 3 + 8 * FP_L_W ≤ lay.muRowAddr l := by
          simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega
        obtain ⟨b9, rb9, hb9pc, hb9reg, hb9mem, hcp9⟩ := run_bi_copy (regions := regions) (s := b8)
          (dst := lay.slot 3) (src := lay.muRowAddr l) (L := FP_L_W) (ret := 416)
          hse_ok hmur_ok (Or.inr (Or.inl hdisj)) (by decide) (by omega) hb8pc hx1_8
          ((hb8r .x10 (by decide)).trans ((hb7r .x10 (by decide)).trans hx10_6))
          ((hb8r .x11 (by decide)).trans ((hb7r .x11 (by decide)).trans ((hb6r .x11 (by decide)).trans ((hb5r .x11 (by decide)).trans ((hb4r .x11 (by decide)).trans hx11_3)))))
          ((hb8r .x12 (by decide)).trans (by simpa using hx12_7))
        have hm8_4 : b8.mem = s4.mem :=
          hb8m.trans (hb7m.trans (hb6m.trans (hb5m.trans (hb4m.trans (hb3m.trans (hb2m.trans hb1m))))))
        have hregs9 : FPRegs lay b9 :=
          FPRegs.of_leaf hb9reg
            (FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x28 ∧ r ≠ .x11 ∧ r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
                rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hb8r r hne.2.2.2.2).trans ((hb7r r hne.2.2.2.1).trans ((hb6r r hne.2.2.1).trans ((hb5r r hne.2.2.1).trans ((hb4r r hne.2.2.1).trans ((hb3r r hne.2.1).trans ((hb2r r hne.1).trans (hb1r r)))))))) hregs4)
        have hrun_b := ((((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo (GuardedRunsLe.of_exact rb7)).thenDo (GuardedRunsLe.of_exact rb8)).thenDo rb9
        refine ⟨b9, hrun_b.mono (by omega) (by omega), hb9pc, hregs9,
          (MemOnlyIn.of_mem_eq hm8_4 _ _).trans hb9mem, ?_⟩
        rw [hcp9.2, getS_of_mem_eq (hm8_4.trans hm4_s) _ _,
            ite_eq_right_iff.mpr (fun h => (hlt h).elim), hMUr_mem hjeq l hl_lt_j]
    obtain ⟨sm, rm, hpcm, hregsm, hmemm, hse_val⟩ := hload_se
    -- 904..914: bi_mul_s(slot 16, slot 14, rAddr l, FP_L_W)
    obtain ⟨m1, rm1, hm1pc, hm1m, hx10_m1, hm1r⟩ := step_li_nat_ex (idx := 416) (rd := .x10) (rd_nat := 6)
      (by omega) hpcm dec_416 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hm2pc, hm2m, hx10_m2, hm2r⟩ := step_mul_nat_ex (idx := 417) (rd := .x10)
      (by omega) hm1pc dec_417 hx10_m1 ((hm1r .x18 (by decide)).trans hregsm.hx18) (by decide)
    obtain ⟨m3, rm3, hm3pc, hm3m, hx10_m3, hm3r⟩ := step_add_nat_ex (idx := 418) (rd := .x10)
      (by omega) hm2pc dec_418 ((hm2r .x22 (by decide)).trans ((hm1r .x22 (by decide)).trans hregsm.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hm4pc, hm4m, hx11_m4, hm4r⟩ := step_li_nat_ex (idx := 419) (rd := .x11) (rd_nat := 3)
      (by omega) hm3pc dec_419 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hm5pc, hm5m, hx11_m5, hm5r⟩ := step_mul_nat_ex (idx := 420) (rd := .x11)
      (by omega) hm4pc dec_420 hx11_m4
      ((hm4r .x18 (by decide)).trans ((hm3r .x18 (by decide)).trans ((hm2r .x18 (by decide)).trans ((hm1r .x18 (by decide)).trans hregsm.hx18)))) (by decide)
    obtain ⟨m6, rm6, hm6pc, hm6m, hx11_m6, hm6r⟩ := step_add_nat_ex (idx := 421) (rd := .x11)
      (by omega) hm5pc dec_421
      ((hm5r .x22 (by decide)).trans ((hm4r .x22 (by decide)).trans ((hm3r .x22 (by decide)).trans ((hm2r .x22 (by decide)).trans ((hm1r .x22 (by decide)).trans hregsm.hx22)))))
      hx11_m5 (by decide)
    obtain ⟨m7, rm7, hm7pc, hm7m, hx5_m7, hm7r⟩ := step_ld_ex (regions := regions) (s := m6)
      (idx := 422) (addr := lay.sb + 80) (by omega) hm6pc dec_422
      (by rw [(hm6r .x21 (by decide)).trans ((hm5r .x21 (by decide)).trans ((hm4r .x21 (by decide)).trans ((hm3r .x21 (by decide)).trans ((hm2r .x21 (by decide)).trans ((hm1r .x21 (by decide)).trans hregsm.hx21))))),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_m6 : rdW m6 (lay.sb + 80) = BitVec.ofNat 64 l := by
      have hm6_sm : m6.mem = sm.mem := hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans hm1m))))
      rw [rdW_of_mem_eq hm6_sm _,
          hmemm.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
          rdW_of_mem_eq hm4_s _, h80]
    obtain ⟨m8, rm8, hm8pc, hm8m, hx5_m8, hm8r⟩ := step_mul_nat_ex (idx := 423) (rd := .x5)
      (by omega) hm7pc dec_423 (hx5_m7.trans h80_m6)
      ((hm7r .x18 (by decide)).trans ((hm6r .x18 (by decide)).trans ((hm5r .x18 (by decide)).trans ((hm4r .x18 (by decide)).trans ((hm3r .x18 (by decide)).trans ((hm2r .x18 (by decide)).trans ((hm1r .x18 (by decide)).trans hregsm.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hm9pc, hm9m, hx12_m9, hm9r⟩ := step_add_nat_ex (idx := 424) (rd := .x12)
      (by omega) hm8pc dec_424
      ((hm8r .x24 (by decide)).trans ((hm7r .x24 (by decide)).trans ((hm6r .x24 (by decide)).trans ((hm5r .x24 (by decide)).trans ((hm4r .x24 (by decide)).trans ((hm3r .x24 (by decide)).trans ((hm2r .x24 (by decide)).trans ((hm1r .x24 (by decide)).trans hregsm.hx24))))))))
      hx5_m8 (by decide)
    obtain ⟨m10, rm10, hm10pc, hm10m, hx13_m10, hm10r⟩ := step_addi_nat_ex (idx := 425) (rd := .x13) (off := 0)
      (by omega) hm9pc dec_425
      ((hm9r .x9 (by decide)).trans ((hm8r .x9 (by decide)).trans ((hm7r .x9 (by decide)).trans ((hm6r .x9 (by decide)).trans ((hm5r .x9 (by decide)).trans ((hm4r .x9 (by decide)).trans ((hm3r .x9 (by decide)).trans ((hm2r .x9 (by decide)).trans ((hm1r .x9 (by decide)).trans hregsm.hx9)))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hm11pc, hm11m, hx1_m11, hm11r⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 426) (target := 165) (rd := .x1) (by omega) hm10pc dec_426
      (pc_jal_bwd (idx := 426) (off := 2096108) (target := 165) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hregsm11 : FPRegs lay m11 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hm11r r hne.2.2.2.2.2).trans ((hm10r r hne.2.2.2.2.1).trans ((hm9r r hne.2.2.2.1).trans ((hm8r r hne.2.2.1).trans ((hm7r r hne.2.2.1).trans ((hm6r r hne.2.1).trans ((hm5r r hne.2.1).trans ((hm4r r hne.2.1).trans ((hm3r r hne.1).trans ((hm2r r hne.1).trans (hm1r r hne.1))))))))))) hregsm
    have hrl_ge : lay.rBase ≤ lay.rAddr l := by simp only [FPLayout.rAddr]; omega
    obtain ⟨m12, rm12, hm12pc, hm12reg, hm12mem, hmul12⟩ := run_bi_mul_s (regions := regions) (s := m11)
      (dst := lay.slot 6) (pa := lay.slot 3) (pb := lay.rAddr l) (L := FP_L_W)
      (sb := lay.sb) (tb := lay.tb) (ret := 427)
      htg_ok hse_ok.toRead hrl_ok (by simpa only [FPLayout.slot, one_mul] using lay.slot_ok (idx := 4) (w := 1) (by decide)) (by simpa only [FPLayout.slot, one_mul] using lay.slot_ok (idx := 2) (w := 1) (by decide)) hhdr hLW_pos (by decide) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrl_ge ⊢; omega))
      hm11pc hx1_m11
      ((hm11r .x10 (by decide)).trans ((hm10r .x10 (by decide)).trans ((hm9r .x10 (by decide)).trans ((hm8r .x10 (by decide)).trans ((hm7r .x10 (by decide)).trans ((hm6r .x10 (by decide)).trans ((hm5r .x10 (by decide)).trans ((hm4r .x10 (by decide)).trans hx10_m3))))))))
      ((hm11r .x11 (by decide)).trans ((hm10r .x11 (by decide)).trans ((hm9r .x11 (by decide)).trans ((hm8r .x11 (by decide)).trans ((hm7r .x11 (by decide)).trans hx11_m6)))))
      ((hm11r .x12 (by decide)).trans ((hm10r .x12 (by decide)).trans hx12_m9))
      ((hm11r .x13 (by decide)).trans (by simpa using hx13_m10))
      hregsm11.hx18 hregsm11.hx21 hregsm11.hx22
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (by have := htg_ok.lt_pow64; simp only [FPLayout.slot] at *; omega)
    have hregsm12 : FPRegs lay m12 := FPRegs.of_calleeSaved hm12reg hregsm11
    -- 915..925: bi_sub(rAddr j, rAddr j, slot 16 + 8*FP_P_WORDS, FP_L_W)
    have h72_m12 : rdW m12 (lay.sb + 72) = BitVec.ofNat 64 j := by
      have hm11_sm : m11.mem = sm.mem := hm11m.trans (hm10m.trans (hm9m.trans (hm8m.trans (hm7m.trans (hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans hm1m)))))))))
      rw [hm12mem (lay.sb + 72) (by omega) (by
            simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; intro h; rcases h with h|h|h
            · omega
            · rcases h with h|h|h|h <;> omega
            · omega),
          rdW_of_mem_eq hm11_sm _,
          hmemm.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
          rdW_of_mem_eq hm4_s _, h72]
    obtain ⟨u1, ru1, hu1pc, hu1m, hx5_u1, hu1r⟩ := step_ld_ex (regions := regions) (s := m12)
      (idx := 427) (addr := lay.sb + 72) (by omega) hm12pc dec_427
      (by rw [hregsm12.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨u2, ru2, hu2pc, hu2m, hx5_u2, hu2r⟩ := step_mul_nat_ex (idx := 428) (rd := .x5)
      (by omega) hu1pc dec_428 (hx5_u1.trans h72_m12) ((hu1r .x18 (by decide)).trans hregsm12.hx18) (by decide)
    obtain ⟨u3, ru3, hu3pc, hu3m, hx10_u3, hu3r⟩ := step_add_nat_ex (idx := 429) (rd := .x10)
      (by omega) hu2pc dec_429 ((hu2r .x24 (by decide)).trans ((hu1r .x24 (by decide)).trans hregsm12.hx24)) hx5_u2 (by decide)
    obtain ⟨u4, ru4, hu4pc, hu4m, hx11_u4, hu4r⟩ := step_addi_nat_ex (idx := 430) (rd := .x11) (off := 0)
      (by omega) hu3pc dec_430 hx10_u3 (by decide) (by decide) (by decide)
    obtain ⟨u5, ru5, hu5pc, hu5m, hx6_u5, hu5r⟩ := step_li_nat_ex (idx := 431) (rd := .x6) (rd_nat := 6)
      (by omega) hu4pc dec_431 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hu6pc, hu6m, hx6_u6, hu6r⟩ := step_mul_nat_ex (idx := 432) (rd := .x6)
      (by omega) hu5pc dec_432 hx6_u5
      ((hu5r .x18 (by decide)).trans ((hu4r .x18 (by decide)).trans ((hu3r .x18 (by decide)).trans ((hu2r .x18 (by decide)).trans ((hu1r .x18 (by decide)).trans hregsm12.hx18))))) (by decide)
    obtain ⟨u7, ru7, hu7pc, hu7m, hx6_u7, hu7r⟩ := step_add_nat_ex (idx := 433) (rd := .x6)
      (by omega) hu6pc dec_433
      ((hu6r .x22 (by decide)).trans ((hu5r .x22 (by decide)).trans ((hu4r .x22 (by decide)).trans ((hu3r .x22 (by decide)).trans ((hu2r .x22 (by decide)).trans ((hu1r .x22 (by decide)).trans hregsm12.hx22))))))
      hx6_u6 (by decide)
    obtain ⟨u8, ru8, hu8pc, hu8m, hx7_u8, hu8r⟩ := step_li_nat_ex (idx := 434) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hu7pc dec_434 (by decide) (by decide) (by decide)
    obtain ⟨u9, ru9, hu9pc, hu9m, hx12_u9, hu9r⟩ := step_add_nat_ex (idx := 435) (rd := .x12)
      (by omega) hu8pc dec_435 ((hu8r .x6 (by decide)).trans hx6_u7) hx7_u8 (by decide)
    obtain ⟨u10, ru10, hu10pc, hu10m, hx13_u10, hu10r⟩ := step_addi_nat_ex (idx := 436) (rd := .x13) (off := 0)
      (by omega) hu9pc dec_436
      ((hu9r .x9 (by decide)).trans ((hu8r .x9 (by decide)).trans ((hu7r .x9 (by decide)).trans ((hu6r .x9 (by decide)).trans ((hu5r .x9 (by decide)).trans ((hu4r .x9 (by decide)).trans ((hu3r .x9 (by decide)).trans ((hu2r .x9 (by decide)).trans ((hu1r .x9 (by decide)).trans hregsm12.hx9)))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨u11, ru11, hu11pc, hu11m, hx1_u11, hu11r⟩ := step_jal_ex (regions := regions) (s := u10)
      (idx := 437) (target := 47) (rd := .x1) (by omega) hu10pc dec_437
      (pc_jal_bwd (idx := 437) (off := 2095592) (target := 47) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hshift_ok : BufOk regions (lay.slot 6 + 8 * FP_P_WORDS) FP_L_W false :=
      (htg_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
    have hrj_ge : lay.rBase ≤ lay.rAddr j := by simp only [FPLayout.rAddr]; omega
    obtain ⟨u12, ru12, hu12pc, hu12reg, hu12mem, hsub12⟩ := run_bi_sub (regions := regions) (s := u11)
      (dst := lay.rAddr j) (pa := lay.rAddr j) (pb := lay.slot 6 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 438)
      hrj_ok hrj_ok.toRead hshift_ok (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega)))
      (by decide) (by omega) hu11pc hx1_u11
      ((hu11r .x10 (by decide)).trans ((hu10r .x10 (by decide)).trans ((hu9r .x10 (by decide)).trans ((hu8r .x10 (by decide)).trans ((hu7r .x10 (by decide)).trans ((hu6r .x10 (by decide)).trans ((hu5r .x10 (by decide)).trans ((hu4r .x10 (by decide)).trans hx10_u3))))))))
      (((hu11r .x11 (by decide)).trans ((hu10r .x11 (by decide)).trans ((hu9r .x11 (by decide)).trans ((hu8r .x11 (by decide)).trans ((hu7r .x11 (by decide)).trans ((hu6r .x11 (by decide)).trans ((hu5r .x11 (by decide)).trans hx11_u4))))))) |>.trans (by simp [FPLayout.rAddr]))
      ((hu11r .x12 (by decide)).trans ((hu10r .x12 (by decide)).trans hx12_u9))
      ((hu11r .x13 (by decide)).trans (by simpa using hx13_u10))
    have hregsu12 : FPRegs lay u12 :=
      FPRegs.of_leaf hu12reg
        (FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hu11r r hne.2.2.2.2.2.2.2).trans ((hu10r r hne.2.2.2.2.2.2.1).trans ((hu9r r hne.2.2.2.2.2.1).trans ((hu8r r hne.2.2.2.2.1).trans ((hu7r r hne.2.2.2.1).trans ((hu6r r hne.2.2.2.1).trans ((hu5r r hne.2.2.2.1).trans ((hu4r r hne.2.2.1).trans ((hu3r r hne.2.1).trans ((hu2r r hne.1).trans (hu1r r hne.1))))))))))) hregsm12)
    -- 926..929: l := l + 1; j fc_l
    have hu11_m12 : u11.mem = m12.mem := hu11m.trans (hu10m.trans (hu9m.trans (hu8m.trans (hu7m.trans (hu6m.trans (hu5m.trans (hu4m.trans (hu3m.trans (hu2m.trans hu1m)))))))))
    have hm11_sm : m11.mem = sm.mem := hm11m.trans (hm10m.trans (hm9m.trans (hm8m.trans (hm7m.trans (hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans hm1m)))))))))
    have h80_u12 : rdW u12 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hu12mem.rdW_eq (by omega) (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢; omega),
          rdW_of_mem_eq hu11_m12 _,
          hm12mem (lay.sb + 80) (by omega) (by
            simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; intro h; rcases h with h|h|h
            · omega
            · rcases h with h|h|h|h <;> omega
            · omega),
          rdW_of_mem_eq hm11_sm _,
          hmemm.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
          rdW_of_mem_eq hm4_s _, h80]
    obtain ⟨v1, rv1, hv1pc, hv1m, hx5_v1, hv1r⟩ := step_ld_ex (regions := regions) (s := u12)
      (idx := 438) (addr := lay.sb + 80) (by omega) hu12pc dec_438
      (by rw [hregsu12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨v2, rv2, hv2pc, hv2m, hx5_v2, hv2r⟩ := step_addi_nat_ex (idx := 439) (rd := .x5) (off := 1)
      (by omega) hv1pc dec_439 (hx5_v1.trans h80_u12) (by decide) (by decide) (by decide)
    obtain ⟨v3, rv3, hv3pc, hv3m_wr, hv3m_fr, hv3r⟩ := step_sd_ex (regions := regions) (s := v2)
      (idx := 440) (addr := lay.sb + 80) (by omega) hv2pc dec_440
      (by rw [(hv2r .x21 (by decide)).trans ((hv1r .x21 (by decide)).trans hregsu12.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨v4, rv4, hv4pc, hv4m, hv4r⟩ := step_j_ex (regions := regions) (s := v3)
      (idx := 441) (target := 390) (by omega) hv3pc dec_441
      (pc_jal_bwd (idx := 441) (off := 2096948) (target := 390) (by decide) (by decide) (by omega) (by omega))
    have hregsv4 : FPRegs lay v4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hv4r r).trans ((hv3r r).trans ((hv2r r hne5).trans (hv1r r hne5)))) hregsu12
    -- Frame MemExcept s v4 (FPCholInnerMod lay j)
    have hmem_step : MemExcept s v4 (FPCholInnerMod lay j) := by
      have hm_m : MemExcept s4 sm (FPCholInnerMod lay j) := (MemExcept.of_memOnlyIn_range hmemm).mono fun a ha => by
        simp only [FPCholInnerMod, InRange, FPLayout.slot] at ha ⊢; right; right; left; omega
      have hm_12 : MemExcept m11 m12 (FPCholInnerMod lay j) := hm12mem.mono fun a ha => by
        simp only [FPCholInnerMod, InRange, FPLayout.slot] at ha ⊢
        rcases ha with ha|ha|ha
        · right; right; left; omega
        · right; left; exact ha
        · right; right; left; omega
      have hm_u12 : MemExcept u11 u12 (FPCholInnerMod lay j) := (MemExcept.of_memOnlyIn_range hu12mem).mono fun a ha => by
        right; right; right; exact ha
      have hm_v3 : MemExcept v2 v3 (FPCholInnerMod lay j) := fun a halt hnot =>
        hv3m_fr a halt (fun heq => hnot (by subst heq; left; rfl))
      exact (((MemExcept.of_mem_eq hm4_s _).trans hm_m).trans ((MemExcept.of_mem_eq hm11_sm _).trans hm_12)).trans
        (((MemExcept.of_mem_eq hu11_m12 _).trans hm_u12).trans
          (((MemExcept.of_mem_eq (hv2m.trans hv1m) _).trans hm_v3).trans (MemExcept.of_mem_eq hv4m _)))
    -- Exact arithmetic value of updated R_row[j]
    have hacc_next : getS v4 (lay.rAddr j) FP_L_W =
        g_ij * (2 : Int) ^ FP_P -
          ∑ t ∈ Finset.range (l + 1), ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P) := by
      have hprod_val : getS m12 (lay.slot 6) (2 * FP_L_W) = (if j < i then MU j l else MU_prev l) * R_prev l := by
        have hrl_m11 : getS m11 (lay.rAddr l) FP_L_W = R_prev l := by
          rw [getS_of_mem_eq hm11_sm _ _,
              hmemm.getS_eq hrl_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega),
              getS_of_mem_eq hm4_s _ _, hR_mem l hl_lt_j]
        rw [hmul12, getS_of_mem_eq hm11_sm _ _, hse_val, hrl_m11]
      have hq_val : getS u11 (lay.slot 6 + 8 * FP_P_WORDS) FP_L_W =
          ((if j < i then MU j l else MU_prev l) * R_prev l) / ((2 : Int) ^ FP_P) := by
        have hfl := getS_floor_div_pow2_eq (s := u11) (ptr := lay.slot 6) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
        have hprod_u11 : getS u11 (lay.slot 6) (2 * FP_L_W) = (if j < i then MU j l else MU_prev l) * R_prev l := by
          rw [getS_of_mem_eq hu11_m12 _ _, hprod_val]
        rw [hprod_u11] at hfl
        have hfit := hterm_fit l hl_lt_j
        have htr := getS_trunc_eq (s := u11) (s' := u11) (dst := lay.slot 6 + 8 * FP_P_WORDS)
          (src := lay.slot 6 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
          hLW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact hfit.1) (by rw [hfl]; exact hfit.2)
        rw [htr, hfl]; rfl
      have hrj_u11 : getS u11 (lay.rAddr j) FP_L_W = getS s (lay.rAddr j) FP_L_W := by
        rw [getS_of_mem_eq hu11_m12 _ _,
            hm12mem.getS_eq hrj_ok.lt_pow64 (fun t ht => by
              simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢
              intro h; rcases h with h|h|h
              · omega
              · rcases h with h|h|h|h <;> omega
              · omega),
            getS_of_mem_eq hm11_sm _ _,
            hmemm.getS_eq hrj_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega),
            getS_of_mem_eq hm4_s _ _]
      have hfit_next := hpart_fit (l + 1) (by omega)
      have hdiff_eq : getS u11 (lay.rAddr j) FP_L_W - getS u11 (lay.slot 6 + 8 * FP_P_WORDS) FP_L_W =
          g_ij * (2 : Int) ^ FP_P -
            ∑ t ∈ Finset.range (l + 1), ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P) := by
        rw [hrj_u11, hacc, hq_val, Finset.sum_range_succ]; ring
      have hu12_eq := getS_sub_of_mod hLW_pos hsub12 (by rw [hdiff_eq]; exact hfit_next.1) (by rw [hdiff_eq]; exact hfit_next.2)
      have hv4_u12 : getS v4 (lay.rAddr j) FP_L_W = getS u12 (lay.rAddr j) FP_L_W := by
        apply getS_of_rdW_eq; intro t ht
        have := hv3m_fr (lay.rAddr j + 8 * t) (by have := hrj_ok.lt_pow64; omega)
          (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢; omega)
        simp only [rdW, MachineState.getMem, hv4m, hv2m, hv1m] at this ⊢; exact this
      rw [hv4_u12, hu12_eq, hdiff_eq]
    have hnot_inner_hdr : ∀ off, (off = 64 ∨ off = 72) → ¬FPCholInnerMod lay j (lay.sb + off) := fun off hoff h => by
      simp only [FPCholInnerMod, MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
      rcases h with h|h|h|h
      · rcases hoff with rfl|rfl <;> omega
      · rcases h with h|h|h|h <;> rcases hoff with rfl|rfl <;> omega
      · rcases hoff with rfl|rfl <;> omega
      · rcases hoff with rfl|rfl <;> omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, haccf⟩ := ih (l + 1) v4 (by omega) hv4pc hregsv4
      (by rw [hmem_step (lay.sb + 64) (by omega) (hnot_inner_hdr 64 (Or.inl rfl)), h64])
      (by rw [hmem_step (lay.sb + 72) (by omega) (hnot_inner_hdr 72 (Or.inr rfl)), h72])
      (by simp only [rdW, MachineState.getMem, hv4m]; exact hv3m_wr.trans hx5_v2)
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun w hw => by
          intro h; simp only [FPCholInnerMod, MulsHdr, InRange, FPLayout.rAddr, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h
          rcases h with h|h|h|h
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega
          · have hlt_w : t * (8 * FP_L_W) + 8 * w < j * (8 * FP_L_W) := by
              have h1 : (t + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ ht
              rw [Nat.add_mul, one_mul] at h1; omega
            omega)]
        exact hR_mem t ht)
      (fun hlt t ht => by
        rw [hmem_step.getS_eq (lay.muAddr_ok hj_lt_k ht).lt_pow64 (fun w hw => fun h => not_fpCholLoopMod_muAddr lay (fpCholInnerMod_to_loop lay hj_lt_k h))]
        exact hMU_mem hlt t ht)
      (fun heq t ht => by
        rw [hmem_step.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => by
          intro h; simp only [FPCholInnerMod, MulsHdr, InRange, FPLayout.muRowAddr, FPLayout.muRowBase,
            FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb] at h
          rcases h with h|h|h|h
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega
          · have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj_lt_k
            rw [Nat.add_mul, one_mul] at h1; omega)]
        exact hMUr_mem heq t ht)
      hacc_next
    have hrun_1 := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
    have hrun_m := ((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10)).thenDo (GuardedRunsLe.of_exact rm11)
    have hrun_u := ((((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)).thenDo (GuardedRunsLe.of_exact ru10)).thenDo (GuardedRunsLe.of_exact ru11)
    have hrun_v := (((GuardedRunsLe.of_exact rv1).thenDo (GuardedRunsLe.of_exact rv2)).thenDo (GuardedRunsLe.of_exact rv3)).thenDo (GuardedRunsLe.of_exact rv4)
    have hrun_body := ((((((hrun_1.thenDo rm).thenDo hrun_m).thenDo rm12).thenDo hrun_u).thenDo ru12).thenDo hrun_v)
    refine ⟨sf, (hrun_body.thenDo rf).mono (by rw [add_mul, one_mul]; unfold cyFPCholInner; omega) (by rw [add_mul, one_mul]; unfold cyFPCholInner; omega),
      hpcf, hregsf, hmem_step.trans hmemf, haccf⟩

/-- Tight inline 16-bit right-shift splice loop (`lbl_fc_shr16`, 946..956) writing `5` words to `dst`. -/
private theorem run_fc_shr16_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {dst src : Nat}
    (hdst : BufOk regions dst FP_L_W true) (hsrc : BufOk regions src (FP_L_W + 1) false)
    (hdisj : src + 8 * (FP_L_W + 1) ≤ dst ∨ dst + 8 * FP_L_W ≤ src) :
    ∀ (rem t : Nat) (s0 s : State),
      t + rem = FP_L_W →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_shr16) →
      FPRegs lay s →
      s.getReg .x5 = BitVec.ofNat 64 t →
      s.getReg .x10 = BitVec.ofNat 64 (dst + 8 * t) →
      s.getReg .x11 = BitVec.ofNat 64 (src + 8 * t) →
      (∀ u < t, rdW s (dst + 8 * u) =
        (rdW s0 (src + 8 * u) >>> (16 : BitVec 6).toNat) + (rdW s0 (src + 8 * (u + 1)) <<< (48 : BitVec 6).toNat)) →
      (∀ u, t ≤ u → u < FP_L_W + 1 → rdW s (src + 8 * u) = rdW s0 (src + 8 * u)) →
      ∃ sf : State, GuardedRunsLe regions s sf (11 * rem + 1) (11 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_jnext) ∧
        FPRegs lay sf ∧
        MemOnlyIn s sf (dst + 8 * t) (dst + 8 * FP_L_W) ∧
        (∀ u < FP_L_W, rdW sf (dst + 8 * u) =
          (rdW s0 (src + 8 * u) >>> (16 : BitVec 6).toNat) + (rdW s0 (src + 8 * (u + 1)) <<< (48 : BitVec 6).toNat)) := by
  have hLW63 : FP_L_W < 2 ^ 63 := by decide
  have hdst_lt := hdst.lt_pow64
  have hsrc_lt := hsrc.lt_pow64
  intro rem
  induction rem with
  | zero =>
    intro t s0 s hteq hpc hregs hx5 _ _ hdone _
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 458) (target := 469) (by omega) hpc dec_458
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hregs.hx9, bv64_bge_true_of_ge (i := t) (L := FP_L_W) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 458) (off := 44) (target := 469) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemOnlyIn.of_mem_eq hm1 _ _, fun u hu => ?_⟩
    rw [rdW_of_mem_eq hm1]; exact hdone u (by omega)
  | succ rem ih =>
    intro t s0 s hteq hpc hregs hx5 hx10 hx11 hdone hsrc_eq
    have ht_lt : t < FP_L_W := by omega
    have hw_lo := hsrc.word (show t < FP_L_W + 1 by omega)
    have hw_hi := hsrc.word (show t + 1 < FP_L_W + 1 by omega)
    have hw_dst := hdst.word ht_lt
    let w0 : BitVec 64 := rdW s0 (src + 8 * t)
    let w1 : BitVec 64 := rdW s0 (src + 8 * (t + 1))
    let wout : BitVec 64 := (w0 >>> (16 : BitVec 6).toNat) + (w1 <<< (48 : BitVec 6).toNat)
    -- 946: BGE x5, x9, 961 (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 458) (target := 459) (by omega) hpc dec_458
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hregs.hx9, bv64_bge_false_of_lt ht_lt hLW63, hpc, pc_add4]; rfl)
    -- 947: LD x6, 0(x11)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 459) (addr := src + 8 * t) (by omega) hpc1 dec_459
      (by rw [(hr1 .x11).trans hx11, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hw_lo.1 hw_lo.2.1 hw_lo.2.2 (by decide)
    -- 948: LD x7, 8(x11)
    have hhi_addr : src + 8 * t + 8 = src + 8 * (t + 1) := by ring
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 460) (addr := src + 8 * (t + 1)) (by omega) hpc2 dec_460
      (by rw [(hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide), hhi_addr])
      hw_hi.1 hw_hi.2.1 hw_hi.2.2 (by decide)
    -- 949: SRLI x6, x6, 16
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_alu_ex (regions := regions) (s := s3)
      (idx := 461) (rd := .x6) (val := w0 >>> (16 : BitVec 6).toNat) (by omega) hpc3 dec_461 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr3 .x6 (by decide)).trans hx6_2, rdW_of_mem_eq hm1, hsrc_eq t le_rfl (by omega)]) (by decide)
    -- 950: SLLI x7, x7, 48
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_alu_ex (regions := regions) (s := s4)
      (idx := 462) (rd := .x7) (val := w1 <<< (48 : BitVec 6).toNat) (by omega) hpc4 dec_462 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr4 .x7 (by decide)).trans hx7_3, rdW_of_mem_eq (hm2.trans hm1), hsrc_eq (t + 1) (by omega) (by omega)]) (by decide)
    -- 951: ADD x6, x6, x7
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_alu_ex (regions := regions) (s := s5)
      (idx := 463) (rd := .x6) (val := wout) (by omega) hpc5 dec_463 rfl
      (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [(hr5 .x6 (by decide)).trans hx6_4, hx7_5]) (by decide)
    -- 952: SD x6, 0(x10)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 464) (addr := dst + 8 * t) (by omega) hpc6 dec_464
      (by rw [(hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10))))),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hw_dst.1 hw_dst.2.1 hw_dst.2.2
    -- 953..956: x10 += 8, x11 += 8, x5 += 1, J 946
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_addi_nat_ex (idx := 465) (rd := .x10) (off := 8)
      (by omega) hpc7 dec_465
      ((hr7 .x10).trans ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10).trans hx10)))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_addi_nat_ex (idx := 466) (rd := .x11) (off := 8)
      (by omega) hpc8 dec_466
      ((hr8 .x11 (by decide)).trans ((hr7 .x11).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11).trans hx11))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ := step_addi_nat_ex (regions := regions) (idx := 467) (rd := .x5) (off := 1)
      (by omega) hpc9 dec_467
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (regions := regions) (s := s10)
      (idx := 468) (target := 458) (by omega) hpc10 dec_468
      (pc_jal_bwd (idx := 468) (off := 2097112) (target := 458) (by decide) (by decide) (by omega) (by omega))
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hmem_step : MemOnlyIn s s11 (dst + 8 * t) (dst + 8 * (t + 1)) := fun a halt hnot => by
      have h7 := hfr7 a halt (by omega)
      simp only [rdW, MachineState.getMem, hm11, hm10, hm9, hm8, hm6_s] at h7 ⊢
      exact h7
    have hregs11 : FPRegs lay s11 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr11 r).trans ((hr10 r hne.1).trans ((hr9 r hne.2.2.2.2).trans ((hr8 r hne.2.2.2.1).trans
          ((hr7 r).trans ((hr6 r hne.2.1).trans ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.1).trans
          ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r))))))))))) hregs
    have hr_body := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo ((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (t + 1) s0 s11 (by omega) hpc11 hregs11
      ((hr11 .x5).trans hx5_10)
      (by rw [hr11 .x10, hr10 .x10 (by decide), hr9 .x10 (by decide), hx10_8]; exact congrArg (BitVec.ofNat 64) (by omega))
      (by rw [hr11 .x11, hr10 .x11 (by decide), hx11_9]; exact congrArg (BitVec.ofNat 64) (by omega))
      (fun u hu => by
        by_cases hut : u = t
        · subst hut
          have : rdW s11 (dst + 8 * u) = s6.getReg .x6 := by
            have := hwr7; simp only [rdW, MachineState.getMem, hm11, hm10, hm9, hm8] at this ⊢; exact this
          rw [this, hx6_6]
        · rw [hmem_step.rdW_eq (by omega) (by omega)]; exact hdone u (by omega))
      (fun u hu1 hu2 => by
        rw [hmem_step.rdW_eq (by omega) (by rcases hdisj with h | h <;> omega)]
        exact hsrc_eq u (by omega) hu2)
    exact ⟨sf, (hr_body.thenDo rf).mono (by omega) (by simp only [instructionCycles]; omega),
      hpcf, hregsf, (hmem_step.mono le_rfl (by omega)).trans (hmemf.mono (by omega) le_rfl), hdonef⟩

private abbrev FPCholSToLMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  FPGramMod lay a ∨ a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
    InRange a lay.tb (lay.slot 8) ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)

private abbrev FPCholLToN4Mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 72 ∨ MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 10) ∨
    InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)

private theorem not_fpCholLToN4_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (ht : t < k) (hw : w < FP_L_W) :
    ¬FPCholLToN4Mod lay j (lay.rAddr t + 8 * w) := by
  intro h
  have h1 : (t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholLToN4Mod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase,
    FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholSToL_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (htj : t < j) (hw : w < FP_L_W) :
    ¬FPCholSToLMod lay j (lay.rAddr t + 8 * w) := by
  intro h
  have h1 : (t + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ htj
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholSToLMod, FPGramMod, MulsHdr, InRange, FPLayout.slot,
    FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholLToN4_muRowAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (htj : t < j) (hw : w < FP_L_W) :
    ¬FPCholLToN4Mod lay j (lay.muRowAddr t + 8 * w) := by
  intro h
  have h1 : (t + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ htj
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholLToN4Mod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholSToL_muRowAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (hj : j < k) (hw : w < FP_L_W) :
    ¬FPCholSToLMod lay j (lay.muRowAddr t + 8 * w) := by
  intro h
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholSToLMod, FPGramMod, MulsHdr, InRange, FPLayout.slot,
    FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega

/-- Outer loop `fc_j` (`853..965`): computes `R_row[j..i+mode-1] = fpCholR` and `MU_row[j..i-1] = fpCholMU`. -/
private theorem run_fc_j_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i mode : Nat} (hi : i < k) (hmode : mode = 0 ∨ mode = 1)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B) - 1))
    (hgram_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1))
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1)) :
    ∀ (rem j : Nat) (s : State),
      j + rem = i + mode →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_j) →
      FPRegs lay s →
      rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 88) = BitVec.ofNat 64 mode →
      (∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ a < i, getS s (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 272) / D a) →
      (∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ t < j, getS s (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) →
      (∀ t < min j i, getS s (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) →
      ∃ sf : State, GuardedRunsLe regions s sf (cyFPCholLoop k mode j rem) (cyFPCholLoop k mode j rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPCholLoopMod lay) ∧
        (∀ t < i + mode, getS sf (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) ∧
        (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs48r := hhdr.toRead.word (show 6 < 32 by decide)
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hs88r := hhdr.toRead.word (show 11 < 32 by decide)
  have hLW_pos : 0 < FP_L_W := by decide
  have hPW_pos : 0 < FP_P_WORDS := by decide
  have hPW_lt_W : FP_P_WORDS < FP_L_W := by decide
  have him_lt63 : i + mode < 2 ^ 63 := by
    have : i + mode ≤ FP_N := by rcases hmode with rfl | rfl <;> omega
    exact lt_of_le_of_lt this (by decide)
  have hi_lt63 : i < 2 ^ 63 := by omega
  have hta_ok : BufOk regions (lay.slot 0) (2 * FP_L_W) true := lay.slot_ok (idx := 0) (w := 2) (by decide)
  have hsa_ok : BufOk regions (lay.slot 4) FP_L_W true := lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hsb_ok : BufOk regions (lay.slot 4) FP_L_W true := lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hsf_ok : BufOk regions (lay.slot 5) FP_L_W true := lay.slot_ok (idx := 5) (w := 1) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro j s hjim hpc hregs _ h64 h72 h88 _ _ _ hR_mem hMUr_mem
    -- 853..857: LD j, LD i, LD mode, ADD, BGE taken -> 965
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 365) (addr := lay.sb + 72) (by omega) hpc dec_365
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 366) (addr := lay.sb + 64) (by omega) hpc1 dec_366
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 367) (addr := lay.sb + 88) (by omega) hpc2 dec_367
      (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
        show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 368) (rd := .x6)
      (by omega) hpc3 dec_368
      ((hr3 .x6 (by decide)).trans (hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)))
      (hx7_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1) _]; exact h88)) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 369) (target := 473) (by omega) hpc4 dec_369
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h72))),
          hx6_4, bv64_bge_true_of_ge (i := j) (L := i + mode) (by omega) (by omega), hpc4]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s4.setPC) (pc_branch_fwd (idx := 369) (off := 416) (target := 473) (by decide) (by omega)))
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hregs5 : FPRegs lay s5 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 r).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))) hregs
    have hrun := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
    refine ⟨s5, hrun.mono (by unfold cyFPCholLoop; omega) (by unfold cyFPCholLoop; omega), hpc5, hregs5, MemExcept.of_mem_eq hm5_s _,
      fun t ht => by rw [getS_of_mem_eq hm5_s _ _]; exact hR_mem t (by omega),
      fun t ht => by rw [getS_of_mem_eq hm5_s _ _]; exact hMUr_mem t (by omega)⟩
  | succ rem ih =>
    intro j s hjim hpc hregs h48 h64 h72 h88 hB_mem hinvD_mem hMU_mem hR_mem hMUr_mem
    have hj_lt_im : j < i + mode := by omega
    have hj_le_i : j ≤ i := by rcases hmode with rfl | rfl <;> omega
    have hj_lt_k : j < k := by omega
    have hrj_ok := lay.rAddr_ok hj_lt_k
    -- 853..860: loop check (not taken) + JAL fp_gram_dot(i, j)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 365) (addr := lay.sb + 72) (by omega) hpc dec_365
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 366) (addr := lay.sb + 64) (by omega) hpc1 dec_366
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 367) (addr := lay.sb + 88) (by omega) hpc2 dec_367
      (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
        show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 368) (rd := .x6)
      (by omega) hpc3 dec_368
      ((hr3 .x6 (by decide)).trans (hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)))
      (hx7_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1) _]; exact h88)) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 369) (target := 370) (by omega) hpc4 dec_369
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h72))),
          hx6_4, bv64_bge_false_of_lt hj_lt_im him_lt63, hpc4, pc_add4]; rfl)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hregs5 : FPRegs lay s5 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 r).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))) hregs
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 370) (addr := lay.sb + 64) (by omega) hpc5 dec_370
      (by rw [hregs5.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 371) (addr := lay.sb + 72) (by omega) hpc6 dec_371
      (by rw [(hr6 .x21 (by decide)).trans hregs5.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
      (idx := 372) (target := 334) (rd := .x1) (by omega) hpc7 dec_372
      (pc_jal_bwd (idx := 372) (off := 2097000) (target := 334) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans hm5_s))
    have hregs8 : FPRegs lay s8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
    obtain ⟨s9, r9, hpc9, hregs9, hmem9, hgram9⟩ := run_fp_gram_dot lay B (ra := i) (rb := j) (ret := 373)
      hi hj_lt_k (by omega) hBmax_nn hB_bnd hsum_fit hpc8 hx1_8
      ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans (hx10_6.trans (by rw [rdW_of_mem_eq hm5_s _]; exact h64))))
      ((hr8 .x11 (by decide)).trans (hx11_7.trans (by rw [rdW_of_mem_eq (hm6.trans hm5_s) _]; exact h72)))
      hregs8 (fun r c hr hc => by rw [getS_of_mem_eq hm8_s _ _]; exact hB_mem r c hr hc)
    have hnot_gram_72 : ¬FPGramMod lay (lay.sb + 72) := by
      intro h; simp only [FPGramMod, InRange, FPLayout.slot, FPLayout.tb] at h; omega
    have h72_9 : rdW s9 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem9 (lay.sb + 72) (by omega) hnot_gram_72, rdW_of_mem_eq hm8_s _, h72]
    -- 861..865: bi_zero(rAddr j, FP_P_WORDS)
    obtain ⟨z1, rz1, hz1pc, hz1m, hx5_z1, hz1r⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 373) (addr := lay.sb + 72) (by omega) hpc9 dec_373
      (by rw [hregs9.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨z2, rz2, hz2pc, hz2m, hx5_z2, hz2r⟩ := step_mul_nat_ex (idx := 374) (rd := .x5)
      (by omega) hz1pc dec_374 (hx5_z1.trans h72_9) ((hz1r .x18 (by decide)).trans hregs9.hx18) (by decide)
    obtain ⟨z3, rz3, hz3pc, hz3m, hx10_z3, hz3r⟩ := step_add_nat_ex (idx := 375) (rd := .x10)
      (by omega) hz2pc dec_375 ((hz2r .x24 (by decide)).trans ((hz1r .x24 (by decide)).trans hregs9.hx24)) hx5_z2 (by decide)
    obtain ⟨z4, rz4, hz4pc, hz4m, hx11_z4, hz4r⟩ := step_li_nat_ex (idx := 376) (rd := .x11) (rd_nat := FP_P_WORDS)
      (by omega) hz3pc dec_376 (by decide) (by decide) (by decide)
    obtain ⟨z5, rz5, hz5pc, hz5m, hx1_z5, hz5r⟩ := step_jal_ex (regions := regions) (s := z4)
      (idx := 377) (target := 1) (rd := .x1) (by omega) hz4pc dec_377
      (pc_jal_bwd (idx := 377) (off := 2095648) (target := 1) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hrj_lo_ok : BufOk regions (lay.rAddr j) FP_P_WORDS true := hrj_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
    obtain ⟨z6, rz6, hz6pc, hz6reg, hz6mem, hzero6⟩ := run_bi_zero (regions := regions) (s := z5)
      (dst := lay.rAddr j) (L := FP_P_WORDS) (ret := 378) hrj_lo_ok (by decide) (by omega) hz5pc hx1_z5
      ((hz5r .x10 (by decide)).trans ((hz4r .x10 (by decide)).trans hx10_z3))
      ((hz5r .x11 (by decide)).trans hx11_z4)
    have hregsz6 : FPRegs lay z6 :=
      FPRegs.of_leaf hz6reg
        (FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hz5r r hne.2.2.2).trans ((hz4r r hne.2.2.1).trans ((hz3r r hne.2.1).trans ((hz2r r hne.1).trans (hz1r r hne.1))))) hregs9)
    have hz5_s9 : z5.mem = s9.mem := hz5m.trans (hz4m.trans (hz3m.trans (hz2m.trans hz1m)))
    have hrj_ge : lay.rBase ≤ lay.rAddr j := by simp only [FPLayout.rAddr]; omega
    have h72_z6 : rdW z6 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hz6mem.rdW_eq (by omega) (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢; omega),
          rdW_of_mem_eq hz5_s9 _, h72_9]
    -- 866..875: bi_copy(rAddr j + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
    obtain ⟨c1, rc1, hc1pc, hc1m, hx5_c1, hc1r⟩ := step_ld_ex (regions := regions) (s := z6)
      (idx := 378) (addr := lay.sb + 72) (by omega) hz6pc dec_378
      (by rw [hregsz6.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨c2, rc2, hc2pc, hc2m, hx5_c2, hc2r⟩ := step_mul_nat_ex (idx := 379) (rd := .x5)
      (by omega) hc1pc dec_379 (hx5_c1.trans h72_z6) ((hc1r .x18 (by decide)).trans hregsz6.hx18) (by decide)
    obtain ⟨c3, rc3, hc3pc, hc3m, hx5_c3, hc3r⟩ := step_add_nat_ex (idx := 380) (rd := .x5)
      (by omega) hc2pc dec_380 ((hc2r .x24 (by decide)).trans ((hc1r .x24 (by decide)).trans hregsz6.hx24)) hx5_c2 (by decide)
    obtain ⟨c4, rc4, hc4pc, hc4m, hx6_c4, hc4r⟩ := step_li_nat_ex (idx := 381) (rd := .x6) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hc3pc dec_381 (by decide) (by decide) (by decide)
    obtain ⟨c5, rc5, hc5pc, hc5m, hx10_c5, hc5r⟩ := step_add_nat_ex (idx := 382) (rd := .x10)
      (by omega) hc4pc dec_382 ((hc4r .x5 (by decide)).trans hx5_c3) hx6_c4 (by decide)
    obtain ⟨c6, rc6, hc6pc, hc6m, hx11_c6, hc6r⟩ := step_li_nat_ex (idx := 383) (rd := .x11) (rd_nat := 5)
      (by omega) hc5pc dec_383 (by decide) (by decide) (by decide)
    obtain ⟨c7, rc7, hc7pc, hc7m, hx11_c7, hc7r⟩ := step_mul_nat_ex (idx := 384) (rd := .x11)
      (by omega) hc6pc dec_384 hx11_c6
      ((hc6r .x18 (by decide)).trans ((hc5r .x18 (by decide)).trans ((hc4r .x18 (by decide)).trans ((hc3r .x18 (by decide)).trans ((hc2r .x18 (by decide)).trans ((hc1r .x18 (by decide)).trans hregsz6.hx18)))))) (by decide)
    obtain ⟨c8, rc8, hc8pc, hc8m, hx11_c8, hc8r⟩ := step_add_nat_ex (idx := 385) (rd := .x11)
      (by omega) hc7pc dec_385
      ((hc7r .x22 (by decide)).trans ((hc6r .x22 (by decide)).trans ((hc5r .x22 (by decide)).trans ((hc4r .x22 (by decide)).trans ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22 (by decide)).trans hregsz6.hx22)))))))
      hx11_c7 (by decide)
    obtain ⟨c9, rc9, hc9pc, hc9m, hx12_c9, hc9r⟩ := step_li_nat_ex (idx := 386) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hc8pc dec_386 (by decide) (by decide) (by decide)
    obtain ⟨c10, rc10, hc10pc, hc10m, hx1_c10, hc10r⟩ := step_jal_ex (regions := regions) (s := c9)
      (idx := 387) (target := 9) (rd := .x1) (by omega) hc9pc dec_387
      (pc_jal_bwd (idx := 387) (off := 2095640) (target := 9) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hrj_hi_ok : BufOk regions (lay.rAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hrj_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
    have hsf_sub_ok : BufOk regions (lay.slot 5) (FP_L_W - FP_P_WORDS) false :=
      (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
    obtain ⟨c11, rc11, hc11pc, hc11reg, hc11mem, hcp11⟩ := run_bi_copy (regions := regions) (s := c10)
      (dst := lay.rAddr j + 8 * FP_P_WORDS) (src := lay.slot 5) (L := FP_L_W - FP_P_WORDS) (ret := 388)
      hrj_hi_ok hsf_sub_ok
      (Or.inr (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega))
      (by decide) (by omega) hc10pc hx1_c10
      ((hc10r .x10 (by decide)).trans ((hc9r .x10 (by decide)).trans ((hc8r .x10 (by decide)).trans ((hc7r .x10 (by decide)).trans ((hc6r .x10 (by decide)).trans hx10_c5)))))
      ((hc10r .x11 (by decide)).trans ((hc9r .x11 (by decide)).trans hx11_c8))
      ((hc10r .x12 (by decide)).trans hx12_c9)
    have hregsc11 : FPRegs lay c11 :=
      FPRegs.of_leaf hc11reg
        (FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hc10r r hne.2.2.2.2.2).trans ((hc9r r hne.2.2.2.2.1).trans ((hc8r r hne.2.2.2.1).trans ((hc7r r hne.2.2.2.1).trans ((hc6r r hne.2.2.2.1).trans ((hc5r r hne.2.2.1).trans ((hc4r r hne.2.1).trans ((hc3r r hne.1).trans ((hc2r r hne.1).trans (hc1r r hne.1)))))))))) hregsz6)
    -- 876..877: sb + 80 := 0
    obtain ⟨c12, rc12, hc12pc, hc12m, hx5_c12, hc12r⟩ := step_li_nat_ex (idx := 388) (rd := .x5) (rd_nat := 0)
      (by omega) hc11pc dec_388 (by decide) (by decide) (by decide)
    obtain ⟨c13, rc13, hc13pc, hc13wr, hc13fr, hc13r⟩ := step_sd_ex (regions := regions) (s := c12)
      (idx := 389) (addr := lay.sb + 80) (by omega) hc12pc dec_389
      (by rw [(hc12r .x21 (by decide)).trans hregsc11.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    have hregsc13 : FPRegs lay c13 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hc13r r).trans (hc12r r hne5)) hregsc11
    have hc10_z6 : c10.mem = z6.mem := hc10m.trans (hc9m.trans (hc8m.trans (hc7m.trans (hc6m.trans (hc5m.trans (hc4m.trans (hc3m.trans (hc2m.trans hc1m))))))))
    -- Value of R_row[j] in c13: gramMat B i j * 2^FP_P
    have hrj_init : getS c13 (lay.rAddr j) FP_L_W = gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩ * (2 : Int) ^ FP_P := by
      have hgram_abs : |gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩| ≤ (k : Int) * Bmax ^ 2 := by
        unfold gramMat
        calc |∑ r : Fin k, B ⟨i, hi⟩ r * B ⟨j, hj_lt_k⟩ r|
            ≤ ∑ r : Fin k, |B ⟨i, hi⟩ r * B ⟨j, hj_lt_k⟩ r| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r : Fin k, Bmax ^ 2 := Finset.sum_le_sum fun r _ => by
              rw [abs_mul, sq]; exact mul_le_mul (hB_bnd _ _) (hB_bnd _ _) (abs_nonneg _) hBmax_nn
          _ = (k : Int) * Bmax ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfit := abs_le.mp (hgram_abs.trans hgram_fit.le)
      have hlt_hi : gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) :=
        lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt hgram_abs hgram_fit)
      have hsf_c10 : getS c10 (lay.slot 5) FP_L_W = gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩ := by
        rw [getS_of_mem_eq hc10_z6 _ _,
            hz6mem.getS_eq hsf_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega),
            getS_of_mem_eq hz5_s9 _ _, hgram9]
      have hhi_c11 : getS c11 (lay.rAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩ := by
        rw [hcp11.2, ← hsf_c10]
        exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_c10]; exact hfit.1) (by rw [hsf_c10]; exact hlt_hi)
      have hlo_c11 : getU c11 (lay.rAddr j) FP_P_WORDS = 0 := by
        have h1 : getU c11 (lay.rAddr j) FP_P_WORDS = getU z6 (lay.rAddr j) FP_P_WORDS := by
          rw [hc11mem.getU_eq (by have := hrj_ok.lt_pow64; omega) (by omega),
              getU_of_mem_eq hc10_z6 _ _]
        rw [h1, hzero6]
      have hc13_c11 : getS c13 (lay.rAddr j) FP_L_W = getS c11 (lay.rAddr j) FP_L_W := by
        apply getS_of_rdW_eq; intro t ht
        have := hc13fr (lay.rAddr j + 8 * t) (by have := hrj_ok.lt_pow64; omega)
          (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢; omega)
        simp only [rdW, MachineState.getMem, hc12m] at this ⊢; exact this
      rw [hc13_c11, getS_mul_pow2_eq hPW_lt_W hlo_c11, hhi_c11]; rfl
    -- Frame MemExcept s c13 (FPCholLoopMod lay) (and note rAddr t for t < j and muRowAddr t are untouched!)
    have hmem_pre_l : MemExcept s c13 (fun a => FPGramMod lay a ∨ a = lay.sb + 80 ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)) := by
      let Ppre : Nat → Prop := fun a => FPGramMod lay a ∨ a = lay.sb + 80 ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)
      have h9 : MemExcept s8 s9 Ppre := hmem9.mono fun _ ha => Or.inl ha
      have h6 : MemExcept z5 z6 Ppre := (MemExcept.of_memOnlyIn_range hz6mem).mono fun a ha => by
        right; right; simp only [InRange] at ha ⊢; omega
      have h11 : MemExcept c10 c11 Ppre := (MemExcept.of_memOnlyIn_range hc11mem).mono fun a ha => by
        right; right; simp only [InRange] at ha ⊢; omega
      have h13 : MemExcept c12 c13 Ppre := fun a halt hnot =>
        hc13fr a halt (fun heq => hnot (by subst heq; right; left; rfl))
      exact (((MemExcept.of_mem_eq hm8_s _).trans h9).trans ((MemExcept.of_mem_eq hz5_s9 _).trans h6)).trans
        (((MemExcept.of_mem_eq hc10_z6 _).trans h11).trans ((MemExcept.of_mem_eq hc12m _).trans h13))
    have hpre_l_to_loop : ∀ a, (FPGramMod lay a ∨ a = lay.sb + 80 ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)) →
        FPCholLoopMod lay a := fun a h => by
      rcases h with h | h | h
      · right; right; right; left; simp only [FPGramMod, InRange, FPLayout.slot] at h ⊢; omega
      · right; left; exact h
      · right; right; right; right
        simp only [InRange, FPLayout.rAddr, FPLayout.muBase, FPLayout.muRowBase] at h ⊢
        have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj_lt_k
        rw [Nat.add_mul, one_mul] at h1; omega
    -- Run inner loop fc_l (`878..930`)!
    obtain ⟨l_st, rl_st, hpc_l, hregs_l, hmem_l, hrj_val⟩ :=
      run_fc_l_loop lay (fpCholR B MU D i FP_P hi) (fpCholMU B MU D i FP_P hi) MU hi hj_le_i
        (gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩) (hpart_fit j hj_lt_im) (hterm_fit j hj_lt_im)
        j 0 c13 (by omega) hc13pc hregsc13
        (by rw [hmem_pre_l (lay.sb + 64) (by omega) (fun h => not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) (hpre_l_to_loop _ h)), h64])
        (by rw [hmem_pre_l (lay.sb + 72) (by omega) (by
              intro h; rcases h with h|h|h
              · exact hnot_gram_72 h
              · omega
              · simp only [InRange, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hrj_ge; omega), h72])
        (hc13wr.trans hx5_c12)
        (fun t ht => by
          rw [hmem_pre_l.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun w hw h =>
            not_fpCholSToL_rAddr lay ht hw (by
              rcases h with h|h|h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))))]
          exact hR_mem t ht)
        (fun hlt t ht => by
          rw [hmem_pre_l.getS_eq (lay.muAddr_ok hj_lt_k ht).lt_pow64 (fun w hw h => not_fpCholLoopMod_muAddr lay (hpre_l_to_loop _ h))]
          exact hMU_mem j t hlt ht)
        (fun heq t ht => by
          rw [hmem_pre_l.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw h =>
            not_fpCholSToL_muRowAddr lay hj_lt_k hw (by
              rcases h with h|h|h
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · exact Or.inr (Or.inr (Or.inr (Or.inr h)))))]
          exact hMUr_mem t (by omega))
        (by simpa using hrj_init)
    have hrj_exact : getS l_st (lay.rAddr j) FP_L_W = fpCholR B MU D i FP_P hi j := by
      rw [hrj_val, ← fpCholR_eq B MU D i FP_P hi hj_le_i]
    have hmem_s_l : MemExcept s l_st (fun a => FPGramMod lay a ∨ a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
        InRange a lay.tb (lay.slot 8) ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)) :=
      (hmem_pre_l.mono fun a h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inr h)))).trans
        (hmem_l.mono fun a h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hmem_s_l_loop : MemExcept s l_st (FPCholLoopMod lay) := hmem_s_l.mono fun a h => by
      rcases h with h|h|h|h|h
      · right; right; right; left; simp only [FPGramMod, InRange, FPLayout.slot] at h ⊢; omega
      · right; left; exact h
      · right; right; left; exact h
      · right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · exact hpre_l_to_loop _ (Or.inr (Or.inr h))
    have h48_l : rdW l_st (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
      rw [hmem_s_l_loop (lay.sb + 48) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h48]
    have h72_l : rdW l_st (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem_s_l (lay.sb + 72) (by omega) (by
        intro h; rcases h with h|h|h|h|h
        · exact hnot_gram_72 h
        · omega
        · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
        · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hrj_ge; omega), h72]
    have h64_l : rdW l_st (lay.sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem_s_l_loop (lay.sb + 64) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h64]
    -- 930..961: if j < i compute MU_row[j] = floor(R_row[j] * invD[j] / 2^272) via bi_mul_s + shr16 loop!
    have hpost_div : ∃ d_st : State,
        GuardedRunsLe regions l_st d_st
          (if rem = 0 ∧ mode = 1 then 3 else cyFPCholDiv mode)
          (if rem = 0 ∧ mode = 1 then 3 else cyFPCholDiv mode) ∧
        d_st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_jnext) ∧
        FPRegs lay d_st ∧
        MemExcept l_st d_st (fun a => MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 10) ∨
          InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) ∧
        (j < i → getS d_st (lay.muRowAddr j) FP_L_W = fpCholMU B MU D i FP_P hi j) := by
      -- 930..931: LD x5=j, LD x6=i
      obtain ⟨d1, rd1, hd1pc, hd1m, hx5_d1, hd1r⟩ := step_ld_ex (regions := regions) (s := l_st)
        (idx := 442) (addr := lay.sb + 72) (by omega) hpc_l dec_442
        (by rw [hregs_l.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
        hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
      obtain ⟨d2, rd2, hd2pc, hd2m, hx6_d2, hd2r⟩ := step_ld_ex (regions := regions) (s := d1)
        (idx := 443) (addr := lay.sb + 64) (by omega) hd1pc dec_443
        (by rw [(hd1r .x21 (by decide)).trans hregs_l.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
      by_cases hlt : j < i
      · -- 932: BGE not taken
        obtain ⟨d3, rd3, hd3pc, hd3m, hd3r⟩ := step_br_ex (regions := regions) (s := d2)
          (idx := 444) (target := 445) (by omega) hd2pc dec_444
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]
            rw [(hd2r .x5 (by decide)).trans (hx5_d1.trans h72_l), hx6_d2,
              rdW_of_mem_eq hd1m _, h64_l,
              bv64_bge_false_of_lt hlt hi_lt63, hd2pc, pc_add4]; rfl)
        have hregsd3 : FPRegs lay d3 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hd3r r).trans ((hd2r r hne.2).trans (hd1r r hne.1))) hregs_l
        have hd3_l : d3.mem = l_st.mem := hd3m.trans (hd2m.trans hd1m)
        -- 933..940: bi_mul_s(slot 0, rAddr j, invDAddr j, 5)
        obtain ⟨m1, rm1, hm1pc, hm1m, hx5_m1, hm1r⟩ := step_ld_ex (regions := regions) (s := d3)
          (idx := 445) (addr := lay.sb + 72) (by omega) hd3pc dec_445
          (by rw [hregsd3.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨m2, rm2, hm2pc, hm2m, hx5_m2, hm2r⟩ := step_mul_nat_ex (idx := 446) (rd := .x5)
          (by omega) hm1pc dec_446 (hx5_m1.trans (by rw [rdW_of_mem_eq hd3_l]; exact h72_l))
          ((hm1r .x18 (by decide)).trans hregsd3.hx18) (by decide)
        obtain ⟨m3, rm3, hm3pc, hm3m, hx11_m3, hm3r⟩ := step_add_nat_ex (idx := 447) (rd := .x11)
          (by omega) hm2pc dec_447 ((hm2r .x24 (by decide)).trans ((hm1r .x24 (by decide)).trans hregsd3.hx24)) hx5_m2 (by decide)
        obtain ⟨m4, rm4, hm4pc, hm4m, hx6_m4, hm4r⟩ := step_ld_ex (regions := regions) (s := m3)
          (idx := 448) (addr := lay.sb + 48) (by omega) hm3pc dec_448
          (by rw [(hm3r .x21 (by decide)).trans ((hm2r .x21 (by decide)).trans ((hm1r .x21 (by decide)).trans hregsd3.hx21)),
            show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
          hs48r.1 hs48r.2.1 hs48r.2.2 (by decide)
        obtain ⟨m5, rm5, hm5pc, hm5m, hx12_m5, hm5r⟩ := step_add_nat_ex (regions := regions) (idx := 449) (rd := .x12)
          (by omega) hm4pc dec_449
          (hx6_m4.trans (by rw [rdW_of_mem_eq (hm3m.trans (hm2m.trans (hm1m.trans hd3_l)))]; exact h48_l))
          ((hm4r .x5 (by decide)).trans ((hm3r .x5 (by decide)).trans hx5_m2)) (by decide)
        obtain ⟨m6, rm6, hm6pc, hm6m, hx10_m6, hm6r⟩ := step_addi_nat_ex (regions := regions) (idx := 450) (rd := .x10) (off := 0)
          (by omega) hm5pc dec_450
          ((hm5r .x22 (by decide)).trans ((hm4r .x22 (by decide)).trans ((hm3r .x22 (by decide)).trans ((hm2r .x22 (by decide)).trans ((hm1r .x22 (by decide)).trans hregsd3.hx22)))))
          (by decide) (by decide) (by decide)
        obtain ⟨m7, rm7, hm7pc, hm7m, hx13_m7, hm7r⟩ := step_addi_nat_ex (regions := regions) (idx := 451) (rd := .x13) (off := 0)
          (by omega) hm6pc dec_451
          ((hm6r .x9 (by decide)).trans ((hm5r .x9 (by decide)).trans ((hm4r .x9 (by decide)).trans ((hm3r .x9 (by decide)).trans ((hm2r .x9 (by decide)).trans ((hm1r .x9 (by decide)).trans hregsd3.hx9))))))
          (by decide) (by decide) (by decide)
        obtain ⟨m8, rm8, hm8pc, hm8m, hx1_m8, hm8r⟩ := step_jal_ex (regions := regions) (s := m7)
          (idx := 452) (target := 165) (rd := .x1) (by omega) hm7pc dec_452
          (pc_jal_bwd (idx := 452) (off := 2096004) (target := 165) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hregsm8 : FPRegs lay m8 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hm8r r hne.2.2.2.2.2.2).trans ((hm7r r hne.2.2.2.2.2.1).trans ((hm6r r hne.2.2.1).trans
              ((hm5r r hne.2.2.2.2.1).trans ((hm4r r hne.2.1).trans ((hm3r r hne.2.2.2.1).trans ((hm2r r hne.1).trans (hm1r r hne.1)))))))) hregsd3
        have hm8_l : m8.mem = l_st.mem := hm8m.trans (hm7m.trans (hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans (hm1m.trans hd3_l)))))))
        have hinv_j_ok := (lay.invDAddr_ok hj_lt_k).toRead
        have hinv_j_ge : lay.muBase ≤ lay.invDAddr j := by simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
        obtain ⟨m9, rm9, hm9pc, hm9reg, hm9mem, hmul9⟩ := run_bi_mul_s (regions := regions) (s := m8)
          (dst := lay.slot 0) (pa := lay.rAddr j) (pb := lay.invDAddr j) (L := FP_L_W)
          (sb := lay.sb) (tb := lay.tb) (ret := 453)
          hta_ok hrj_ok.toRead hinv_j_ok (by simpa only [FPLayout.slot, one_mul] using lay.slot_ok (idx := 4) (w := 1) (by decide)) (by simpa only [FPLayout.slot, one_mul] using lay.slot_ok (idx := 2) (w := 1) (by decide)) hhdr hLW_pos (by decide) (by omega)
          (Or.inl (by simp only [FPLayout.slot]; omega))
          (Or.inl (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega))
          (Or.inl (by simp only [FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hinv_j_ge ⊢; omega))
          (Or.inl (by simp only [FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hinv_j_ge ⊢; omega))
          (Or.inr (by simp only [FPLayout.tb]; omega))
          (Or.inr (by simp only [FPLayout.tb]; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
          (Or.inr (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢; omega))
          (Or.inr (by simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hinv_j_ge ⊢; omega))
          hm8pc hx1_m8
          ((hm8r .x10 (by decide)).trans ((hm7r .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_m6)))
          ((hm8r .x11 (by decide)).trans ((hm7r .x11 (by decide)).trans ((hm6r .x11 (by decide)).trans ((hm5r .x11 (by decide)).trans ((hm4r .x11 (by decide)).trans hx11_m3)))))
          ((hm8r .x12 (by decide)).trans ((hm7r .x12 (by decide)).trans ((hm6r .x12 (by decide)).trans hx12_m5)))
          ((hm8r .x13 (by decide)).trans (by simpa using hx13_m7))
          hregsm8.hx18 hregsm8.hx21 hregsm8.hx22
          (Or.inl (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at hrj_ge ⊢; omega))
          (by have := lay.sbEnd_lt_pow64; have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1
              simp only [FPLayout.rAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase] at *; omega)
        have hregsm9 : FPRegs lay m9 := FPRegs.of_calleeSaved hm9reg hregsm8
        have hmul_val : getS m9 (lay.slot 0) (2 * FP_L_W) =
            fpCholR B MU D i FP_P hi j * ((2 : Int) ^ (FP_P + 272) / D j) := by
          rw [hmul9, getS_of_mem_eq hm8_l _ _, getS_of_mem_eq hm8_l _ _, hrj_exact,
              hmem_s_l_loop.getS_eq hinv_j_ok.lt_pow64 (fun w _ => not_fpCholLoopMod_invDAddr lay),
              hinvD_mem j hlt]
        have h72_m9 : rdW m9 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hm9mem (lay.sb + 72) (by omega) (by
            simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.tb]; intro h
            rcases h with h|h|h
            · omega
            · rcases h with h|h|h|h <;> omega
            · omega), rdW_of_mem_eq hm8_l _, h72_l]
        -- 941..945: setup dst = muRowAddr j, src = slot 0 + 32, t = 0
        obtain ⟨g1, rg1, hg1pc, hg1m, hx5_g1, hg1r⟩ := step_ld_ex (regions := regions) (s := m9)
          (idx := 453) (addr := lay.sb + 72) (by omega) hm9pc dec_453
          (by rw [hregsm9.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨g2, rg2, hg2pc, hg2m, hx5_g2, hg2r⟩ := step_mul_nat_ex (regions := regions) (idx := 454) (rd := .x5)
          (by omega) hg1pc dec_454 (hx5_g1.trans h72_m9) ((hg1r .x18 (by decide)).trans hregsm9.hx18) (by decide)
        obtain ⟨g3, rg3, hg3pc, hg3m, hx10_g3, hg3r⟩ := step_add_nat_ex (regions := regions) (idx := 455) (rd := .x10)
          (by omega) hg2pc dec_455 ((hg2r .x25 (by decide)).trans ((hg1r .x25 (by decide)).trans hregsm9.hx25)) hx5_g2 (by decide)
        obtain ⟨g4, rg4, hg4pc, hg4m, hx11_g4, hg4r⟩ := step_addi_nat_ex (regions := regions) (idx := 456) (rd := .x11) (off := 32)
          (by omega) hg3pc dec_456
          ((hg3r .x22 (by decide)).trans ((hg2r .x22 (by decide)).trans ((hg1r .x22 (by decide)).trans hregsm9.hx22)))
          (by decide) (by decide) (by decide)
        obtain ⟨g5, rg5, hg5pc, hg5m, hx5_g5, hg5r⟩ := step_li_nat_ex (regions := regions) (idx := 457) (rd := .x5) (rd_nat := 0)
          (by omega) hg4pc dec_457 (by decide) (by decide) (by decide)
        have hregsg5 : FPRegs lay g5 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hg5r r hne.1).trans ((hg4r r hne.2.2).trans ((hg3r r hne.2.1).trans ((hg2r r hne.1).trans (hg1r r hne.1))))) hregsm9
        have hg5_m9 : g5.mem = m9.mem := hg5m.trans (hg4m.trans (hg3m.trans (hg2m.trans hg1m)))
        have hmur_j_ok := lay.muRowAddr_ok hj_lt_k
        have hmur_ge : lay.muRowBase ≤ lay.muRowAddr j := by simp only [FPLayout.muRowAddr]; omega
        have hsrc_ok : BufOk regions (lay.slot 0 + 32) (FP_L_W + 1) false := by
          have h := (hta_ok.sub (off := 4) (n := FP_L_W + 1) (by decide)).toRead
          have heq : lay.slot 0 + 8 * 4 = lay.slot 0 + 32 := by omega
          rwa [heq] at h
        -- 946..956: run_fc_shr16_loop -> lands at 961!
        obtain ⟨g6, rg6, hg6pc, hg6regs, hg6mem, hcp6⟩ := run_fc_shr16_loop lay
          (dst := lay.muRowAddr j) (src := lay.slot 0 + 32) hmur_j_ok hsrc_ok
          (Or.inl (by simp only [FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
          FP_L_W 0 g5 g5 (by omega) hg5pc hregsg5 hx5_g5
          (by rw [hg5r .x10 (by decide), hg4r .x10 (by decide), hx10_g3]; simp [FPLayout.muRowAddr])
          (by rw [hg5r .x11 (by decide), hx11_g4]; simp [FPLayout.slot])
          (fun _ hu => by omega) (fun _ _ _ => rfl)
        have hmur_val : getS g6 (lay.muRowAddr j) FP_L_W = fpCholMU B MU D i FP_P hi j := by
          have hm_g5 : getS g5 (lay.slot 0) 10 = fpCholR B MU D i FP_P hi j * ((2 : Int) ^ (FP_P + 272) / D j) := by
            rw [getS_of_mem_eq hg5_m9 _ _]; simpa only [FP_L_W] using hmul_val
          have hfit := hMU_fit j hlt
          have hcp5 : ∀ t < 5, rdW g6 (lay.muRowAddr j + 8 * t) =
              (rdW g5 (lay.slot 0 + 32 + 8 * t) >>> (16 : BitVec 6).toNat) +
              (rdW g5 (lay.slot 0 + 32 + 8 * (t + 1)) <<< (48 : BitVec 6).toNat) := fun t ht => hcp6 t ht
          have hres := getS_shr272_eq hcp5
            (by rw [hm_g5]; exact hfit.1) (by rw [hm_g5]; exact hfit.2)
          rw [hm_g5] at hres
          exact hres
        have hmem_div : MemExcept l_st g6 (fun a => MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 10) ∨
            InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) := by
          let Pdiv : Nat → Prop := fun a => MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 10) ∨
            InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)
          have hm9' : MemExcept m8 m9 Pdiv := hm9mem.mono fun a ha => by
            simp only [Pdiv, InRange, FPLayout.slot] at ha ⊢
            rcases ha with ha|ha|ha
            · right; left; omega
            · left; exact ha
            · right; left; omega
          have hg6' : MemExcept g5 g6 Pdiv := (MemExcept.of_memOnlyIn_range (by simpa using hg6mem)).mono fun a ha => Or.inr (Or.inr ha)
          exact ((MemExcept.of_mem_eq hm8_l _).trans hm9').trans ((MemExcept.of_mem_eq hg5_m9 _).trans hg6')
        have hr_d1 := ((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rm1)).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)
        have hr_g := (((((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3)).thenDo (GuardedRunsLe.of_exact rg4)).thenDo (GuardedRunsLe.of_exact rg5)).thenDo rg6
        have hnot_last : ¬(rem = 0 ∧ mode = 1) := by intro ⟨h0, h1⟩; omega
        refine ⟨g6, ((hr_d1.thenDo rm9).thenDo hr_g).mono
          (by simp only [hnot_last, ite_false]; unfold cyFPCholDiv; omega)
          (by simp only [hnot_last, ite_false]; unfold cyFPCholDiv; omega),
          hg6pc, hg6regs, hmem_div, fun _ => hmur_val⟩
      · -- j == i: 932 BGE taken -> 961
        obtain ⟨d3, rd3, hd3pc, hd3m, hd3r⟩ := step_br_ex (regions := regions) (s := d2)
          (idx := 444) (target := 469) (by omega) hd2pc dec_444
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]
            rw [(hd2r .x5 (by decide)).trans (hx5_d1.trans h72_l), hx6_d2,
              rdW_of_mem_eq hd1m _, h64_l,
              bv64_bge_true_of_ge (i := j) (L := i) (by omega) (by omega), hd2pc]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg (d2.setPC) (pc_branch_fwd (idx := 444) (off := 100) (target := 469) (by decide) (by omega)))
        have hregsd3 : FPRegs lay d3 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hd3r r).trans ((hd2r r hne.2).trans (hd1r r hne.1))) hregs_l
        have hr_d := ((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)
        have hlast : rem = 0 ∧ mode = 1 := by rcases hmode with rfl | rfl <;> omega
        exact ⟨d3, hr_d.mono (by simp only [hlast, and_self, ite_true]; omega) (by simp only [hlast, and_self, ite_true]; omega),
          hd3pc, hregsd3, MemExcept.of_mem_eq (hd3m.trans (hd2m.trans hd1m)) _, fun h => absurd h hlt⟩
    obtain ⟨d_st, rd_st, hpc_d, hregs_d, hmem_d, hmur_j_val⟩ := hpost_div
    -- 961..964: j := j + 1; J fc_j (853)
    have h72_d : rdW d_st (lay.sb + 72) = BitVec.ofNat 64 j := by
      have hmur_ge : lay.muRowBase ≤ lay.muRowAddr j := by simp only [FPLayout.muRowAddr]; omega
      rw [hmem_d (lay.sb + 72) (by omega) (by
        intro h; rcases h with h|h|h
        · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
        · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hmur_ge; omega), h72_l]
    obtain ⟨n1, rn1, hn1pc, hn1m, hx5_n1, hn1r⟩ := step_ld_ex (regions := regions) (s := d_st)
      (idx := 469) (addr := lay.sb + 72) (by omega) hpc_d dec_469
      (by rw [hregs_d.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨n2, rn2, hn2pc, hn2m, hx5_n2, hn2r⟩ := step_addi_nat_ex (idx := 470) (rd := .x5) (off := 1)
      (by omega) hn1pc dec_470 (hx5_n1.trans h72_d) (by decide) (by decide) (by decide)
    obtain ⟨n3, rn3, hn3pc, hn3wr, hn3fr, hn3r⟩ := step_sd_ex (regions := regions) (s := n2)
      (idx := 471) (addr := lay.sb + 72) (by omega) hn2pc dec_471
      (by rw [(hn2r .x21 (by decide)).trans ((hn1r .x21 (by decide)).trans hregs_d.hx21),
        show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨n4, rn4, hn4pc, hn4m, hn4r⟩ := step_j_ex (regions := regions) (s := n3)
      (idx := 472) (target := 365) (by omega) hn3pc dec_472
      (pc_jal_bwd (idx := 472) (off := 2096724) (target := 365) (by decide) (by decide) (by omega) (by omega))
    have hregsn4 : FPRegs lay n4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hn4r r).trans ((hn3r r).trans ((hn2r r hne5).trans (hn1r r hne5)))) hregs_d
    have hmem_step : MemExcept s n4 (FPCholLoopMod lay) := by
      have hm2 : MemExcept l_st d_st (FPCholLoopMod lay) := hmem_d.mono fun a h => by
        rcases h with h|h|h
        · right; right; left; exact h
        · right; right; right; left; exact h
        · right; right; right; right
          simp only [InRange, FPLayout.muRowAddr, FPLayout.muBase, FPLayout.muRowBase] at h ⊢
          have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj_lt_k
          rw [Nat.add_mul, one_mul] at h1; omega
      have hm3 : MemExcept n2 n3 (FPCholLoopMod lay) := fun a halt hnot =>
        hn3fr a halt (fun heq => hnot (by subst heq; left; rfl))
      exact (hmem_s_l_loop.trans hm2).trans (((MemExcept.of_mem_eq (hn2m.trans hn1m) _).trans hm3).trans (MemExcept.of_mem_eq hn4m _))
    have hmem_l_n4 : MemExcept l_st n4 (FPCholLToN4Mod lay j) :=
      (hmem_d.mono fun a h => by rcases h with h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h))).trans
        (((MemExcept.of_mem_eq (hn2m.trans hn1m) _).trans (fun a halt hnot => hn3fr a halt (fun heq => hnot (by subst heq; left; rfl)))).trans (MemExcept.of_mem_eq hn4m _))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hRf, hMUrf⟩ := ih (j + 1) n4 (by omega) hn4pc hregsn4
      (by rw [hmem_step (lay.sb + 48) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h48])
      (by rw [hmem_step (lay.sb + 64) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h64])
      (by simp only [rdW, MachineState.getMem, hn4m]; exact hn3wr.trans hx5_n2)
      (by rw [hmem_step (lay.sb + 88) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), h88])
      (fun r c hr hc => by rw [hmem_step.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => not_fpCholLoopMod_bAddr lay hr hc hw)]; exact hB_mem r c hr hc)
      (fun a ha => by rw [hmem_step.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun w _ => not_fpCholLoopMod_invDAddr lay)]; exact hinvD_mem a ha)
      (fun a b ha hb => by rw [hmem_step.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w _ => not_fpCholLoopMod_muAddr lay)]; exact hMU_mem a b ha hb)
      (fun t ht => by
        by_cases htj : t = j
        · subst htj
          rw [hmem_l_n4.getS_eq hrj_ok.lt_pow64 (fun w hw => not_fpCholLToN4_rAddr lay hj_lt_k hw), hrj_exact]
        · have htl : t < j := by omega
          rw [hmem_l_n4.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun w hw => not_fpCholLToN4_rAddr lay (by omega) hw),
              hmem_s_l.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun w hw => not_fpCholSToL_rAddr lay htl hw),
              hR_mem t htl])
      (fun t ht => by
        by_cases htj : t = j
        · subst htj
          have hlt : t < i := by omega
          have hmur_ok := lay.muRowAddr_ok hj_lt_k
          have h1 : getS n4 (lay.muRowAddr t) FP_L_W = getS d_st (lay.muRowAddr t) FP_L_W := by
            apply getS_of_rdW_eq; intro w hw
            have := hn3fr (lay.muRowAddr t + 8 * w) (by have := hmur_ok.lt_pow64; omega)
              (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
            simp only [rdW, MachineState.getMem, hn4m, hn2m, hn1m] at this ⊢; exact this
          rw [h1, hmur_j_val hlt]
        · have htl : t < min j i := by omega
          rw [hmem_l_n4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => not_fpCholLToN4_muRowAddr lay (by omega) hw),
              hmem_s_l.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => not_fpCholSToL_muRowAddr lay hj_lt_k hw),
              hMUr_mem t htl])
    have hr_1 := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8) |>.thenDo r9
    have hr_z := (((((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2)).thenDo (GuardedRunsLe.of_exact rz3)).thenDo (GuardedRunsLe.of_exact rz4)).thenDo (GuardedRunsLe.of_exact rz5)).thenDo rz6
    have hr_c := (((((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10)).thenDo rc11).thenDo ((GuardedRunsLe.of_exact rc12).thenDo (GuardedRunsLe.of_exact rc13))
    have hr_n := (((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)
    have hr_body := (((((hr_1.thenDo hr_z).thenDo hr_c).thenDo rl_st).thenDo rd_st).thenDo hr_n)
    refine ⟨sf, (hr_body.thenDo rf).mono
      (by simp only [cyFPCholLoop, cyFPCholBase]; omega) (by simp only [cyFPCholLoop, cyFPCholBase]; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hRf, hMUrf⟩

/-- Full verified `fp_chol_row` (`850..966`): computes `R_row[0..i+mode-1] = fpCholR` and `MU_row[0..i-1] = fpCholMU`. -/
theorem run_fp_chol_row {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i mode ret : Nat} (hi : i < k) (hmode : mode = 0 ∨ mode = 1)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B) - 1))
    (hgram_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1))
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_chol_row))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs lay s)
    (h48 : rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (h88 : rdW s (lay.sb + 88) = BitVec.ofNat 64 mode)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hinvD_mem : ∀ a < i, getS s (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 272) / D a)
    (hMU_mem : ∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPCholAt k mode i) (cyFPCholAt k mode i) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPCholMod lay) ∧
      (∀ t < i + mode, getS sf (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs8w := hhdr.word (show 1 < 32 by decide)
  have hs8r := hhdr.toRead.word (show 1 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  -- 850..852: SD x1, 8(x21); LI x5, 0; SD x5, 72(x21)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 362) (addr := lay.sb + 8) (by omega) hpc dec_362
    (by rw [hregs.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hs8w.1 hs8w.2.1 hs8w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_li_nat_ex (idx := 363) (rd := .x5) (rd_nat := 0)
    (by omega) hpc1 dec_363 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 364) (addr := lay.sb + 72) (by omega) hpc2 dec_364
    (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21).trans hregs.hx21),
      show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hs72w.1 hs72w.2.1 hs72w.2.2
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r).trans ((hr2 r hne5).trans (hr1 r))) hregs
  have hmem_pre : MemExcept s s3 (fun a => a = lay.sb + 8 ∨ a = lay.sb + 72) := by
    have h1 : MemExcept s s1 (fun a => a = lay.sb + 8 ∨ a = lay.sb + 72) :=
      fun a halt hnot => hfr1 a halt (fun heq => hnot (by subst heq; left; rfl))
    have h3 : MemExcept s2 s3 (fun a => a = lay.sb + 8 ∨ a = lay.sb + 72) :=
      fun a halt hnot => hfr3 a halt (fun heq => hnot (by subst heq; right; rfl))
    exact (h1.trans (MemExcept.of_mem_eq hm2 _)).trans h3
  have h8_3 : rdW s3 (lay.sb + 8) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr3 (lay.sb + 8) (by omega) (by omega), rdW_of_mem_eq hm2 _, hwr1, hra]
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hR4, hMUr4⟩ :=
    run_fc_j_loop lay B MU D hi hmode hBmax_nn hB_bnd hsum_fit hgram_fit hpart_fit hterm_fit hMU_fit
      (i + mode) 0 s3 (by omega) hpc3 hregs3
      (by rw [hmem_pre (lay.sb + 48) (by omega) (by omega), h48])
      (by rw [hmem_pre (lay.sb + 64) (by omega) (by omega), h64])
      (hwr3.trans hx5_2)
      (by rw [hmem_pre (lay.sb + 88) (by omega) (by omega), h88])
      (fun r c hr hc => by
        rw [hmem_pre.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => by have := lay.bAddr_lt_sb hr hc hw; omega)]
        exact hB_mem r c hr hc)
      (fun a ha => by
        rw [hmem_pre.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun w hw => by simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
        exact hinvD_mem a ha)
      (fun a b ha hb => by
        rw [hmem_pre.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
        exact hMU_mem a b ha hb)
      (fun t ht => by omega) (fun t ht => by omega)
  -- 965..966: LD x1, 8(x21); RET
  obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 473) (addr := lay.sb + 8) (by omega) hpc4 dec_473
    (by rw [hregs4.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hs8r.1 hs8r.2.1 hs8r.2.2 (by decide)
  have h8_4 : rdW s4 (lay.sb + 8) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem4 (lay.sb + 8) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inl rfl))), h8_3]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s5)
    (idx := 474) (target := ret) (by omega) hpc5 dec_474 (hx1_5.trans h8_4) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hr5 r hne1)) hregs4
  have hmem_all : MemExcept s sf (FPCholMod lay) :=
    ((hmem_pre.mono fun a h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h)).trans
      (hmem4.mono fun _ h => Or.inr h)).trans (MemExcept.of_mem_eq (hmf.trans hm5) _)
  have hrun := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, hrun.mono (by unfold cyFPCholAt; omega) (by unfold cyFPCholAt; omega), hpcf, hregs_f, hmem_all,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hR4 t ht,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hMUr4 t ht⟩

-- =====================================================================
-- 3. Verified Reciprocal Precomputer `comp_invd` (`1418..1444`)
-- =====================================================================

/-- Memory footprint modified by `comp_invd` at index `idx` (leaves `B`, `Btmp`, `D`, `R_row`, `MU_row`, `MU`,
`invD[t ≠ idx]`, and `sb + 0, 8, 48, 64, 96..120, 240` completely untouched!). -/
def CompInvDMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (idx : Nat) (a : Nat) : Prop :=
  a = lay.sb + 16 ∨ a = lay.sb + 40 ∨ a = lay.sb + 56 ∨ a = lay.sb + 88 ∨
  InRange a (lay.sb + 160) (lay.sb + 208) ∨
  InRange a lay.tb (lay.slot 6) ∨
  InRange a (lay.invDAddr idx) (lay.invDAddr idx + 8 * FP_L_W)

/-- Exact cycle bound for `comp_invd`: `1` zero + `1` `bi_div_u(10, 5, mode=0)` + `1` copy + 28 overhead. -/
def cyCompInvD : Nat :=
  30 + (4 + 6 * 10) + cyDivU 10 5 0 + (4 + 8 * 5)

/-- Full verified `comp_invd` (`1418..1444`): computes `invD[idx] = floor(2^(FP_P + 272) / D[idx])`. -/
theorem run_comp_invd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {s : State} {idx ret : Nat} {dVal : Int}
    (hidx : idx < k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hd_gt144 : (2 : Int) ^ 144 < dVal)
    (hd_lt319 : dVal < (2 : Int) ^ 319)
    (hinv_lt319 : (2 : Int) ^ (FP_P + 272) / dVal < (2 : Int) ^ 319)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_comp_invd))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 idx)
    (hregs : FPRegs lay s)
    (h48 : rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase)
    (hD_idx : getS s (lay.dAddr idx) FP_L_W = dVal) :
    ∃ sf : State, GuardedRunsLe regions s sf cyCompInvD cyCompInvD ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (CompInvDMod lay idx) ∧
      getS sf (lay.invDAddr idx) FP_L_W = (2 : Int) ^ (FP_P + 272) / dVal := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs16w := hhdr.word (show 2 < 32 by decide)
  have hs16r := hhdr.toRead.word (show 2 < 32 by decide)
  have hs48r := hhdr.toRead.word (show 6 < 32 by decide)
  have hs56w := hhdr.word (show 7 < 32 by decide)
  have hs56r := hhdr.toRead.word (show 7 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hpa_ok : BufOk regions (lay.slot 0) 10 true := by
    simpa only [FP_L_W] using lay.slot_ok (idx := 0) (w := 2) (by decide)
  have hpq_ok : BufOk regions (lay.slot 2) 10 true := by
    simpa only [FP_L_W] using lay.slot_ok (idx := 2) (w := 2) (by decide)
  have hpr_ok : BufOk regions (lay.slot 4) 6 true := by
    have h := lay.slot_ok (idx := 4) (w := 2) (by decide)
    exact h.sub (off := 0) (n := 6) (by decide)
  have hd_ok : BufOk regions (lay.dAddr idx) 5 false := (lay.dAddr_ok hidx).toRead
  have hinv_ok : BufOk regions (lay.invDAddr idx) 5 true := lay.invDAddr_ok hidx
  have hw7 := hpa_ok.word (show 7 < 10 by decide)
  -- 1418..1422: save ra, save idx, bi_zero(slot 0, 10)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 903) (addr := lay.sb + 16) (by omega) hpc dec_903
    (by rw [hregs.hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hs16w.1 hs16w.2.1 hs16w.2.2
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 904) (addr := lay.sb + 56) (by omega) hpc1 dec_904
    (by rw [(hr1 .x21).trans hregs.hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    hs56w.1 hs56w.2.1 hs56w.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx10_3, hr3⟩ := step_addi_nat_ex (regions := regions) (idx := 905) (rd := .x10) (off := 0)
    (by omega) hpc2 dec_905 ((hr2 .x22).trans ((hr1 .x22).trans hregs.hx22)) (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 906) (rd := .x11) (rd_nat := 10)
    (by omega) hpc3 dec_906 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4)
    (idx := 907) (target := 1) (rd := .x1) (by omega) hpc4 dec_907
    (pc_jal_bwd (idx := 907) (off := 2093528) (target := 1) (by decide) (by decide) (by omega) (by omega)) (by decide)
  obtain ⟨s6, r6, hpc6, hreg6, hmem6, hzero6⟩ := run_bi_zero (regions := regions) (s := s5)
    (dst := lay.slot 0) (L := 10) (ret := 908) hpa_ok (by decide) (by omega) hpc5 hx1_5
    ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_3)))
    ((hr5 .x11 (by decide)).trans hx11_4)
  have hregs6 : FPRegs lay s6 :=
    FPRegs.of_leaf hreg6 (FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2).trans ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r))))) hregs)
  -- 1423..1426: x5 = 2^16, SD x5 -> slot0 + 56, SD x0 -> sb + 88
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_li_nat_ex (regions := regions) (idx := 908) (rd := .x5) (rd_nat := 1)
    (by omega) hpc6 dec_908 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_slli16_nat_ex (regions := regions) (idx := 909) (rd := .x5)
    (by omega) hpc7 dec_909 hx5_7 (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
    (idx := 910) (addr := lay.slot 0 + 56) (by omega) hpc8 dec_910
    (by rw [(hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans hregs6.hx22),
      show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)]; simp [FPLayout.slot])
    (by simpa [FPLayout.slot] using hw7.1) (by simpa [FPLayout.slot] using hw7.2.1) (by simpa [FPLayout.slot] using hw7.2.2)
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
    (idx := 911) (addr := lay.sb + 88) (by omega) hpc9 dec_911
    (by rw [(hr9 .x21).trans ((hr8 .x21 (by decide)).trans ((hr7 .x21 (by decide)).trans hregs6.hx21)),
      show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs88w.1 hs88w.2.1 hs88w.2.2
  have hregs10 : FPRegs lay s10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr10 r).trans ((hr9 r).trans ((hr8 r hne5).trans (hr7 r hne5)))) hregs6
  have hmem_s_10 : MemExcept s s10 (fun a => a = lay.sb + 16 ∨ a = lay.sb + 56 ∨ a = lay.sb + 88 ∨ InRange a lay.tb (lay.slot 2)) := by
    let P10 : Nat → Prop := fun a => a = lay.sb + 16 ∨ a = lay.sb + 56 ∨ a = lay.sb + 88 ∨ InRange a lay.tb (lay.slot 2)
    have h1 : MemExcept s s1 P10 := fun a halt hnot => hfr1 a halt (fun h => hnot (by subst h; left; rfl))
    have h2 : MemExcept s1 s2 P10 := fun a halt hnot => hfr2 a halt (fun h => hnot (by subst h; right; left; rfl))
    have h6 : MemExcept s5 s6 P10 := (MemExcept.of_memOnlyIn_range hmem6).mono fun a ha => by
      right; right; right; simp only [InRange, FPLayout.slot, FP_L_W] at ha ⊢; omega
    have h9 : MemExcept s8 s9 P10 := fun a halt hnot => hfr9 a halt (fun h => hnot (by
      subst h; right; right; right; simp only [InRange, FPLayout.slot, FP_L_W]; omega))
    have h10 : MemExcept s9 s10 P10 := fun a halt hnot => hfr10 a halt (fun h => hnot (by subst h; right; right; left; rfl))
    exact ((h1.trans h2).trans ((MemExcept.of_mem_eq (hm5.trans (hm4.trans hm3)) _).trans h6)).trans
      (((MemExcept.of_mem_eq (hm8.trans hm7) _).trans h9).trans h10)
  have h16_10 : rdW s10 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hfr10 _ (by omega) (by omega), hfr9 _ (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm8.trans hm7), hmem6.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm5.trans (hm4.trans hm3)), hfr2 _ (by omega) (by omega), hwr1, hra]
  have h56_10 : rdW s10 (lay.sb + 56) = BitVec.ofNat 64 idx := by
    rw [hfr10 _ (by omega) (by omega), hfr9 _ (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm8.trans hm7), hmem6.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm5.trans (hm4.trans hm3)), hwr2, hr1 .x10, hx10]
  have h88_10 : rdW s10 (lay.sb + 88) = BitVec.ofNat 64 0 := by
    rw [hwr10, getReg_x0]
  -- Exact value of slot 0 in s10: word 7 = 2^16, all other words = 0 -> getU = 2^464!
  have hpa_w : ∀ t < 10, rdW s10 (lay.slot 0 + 8 * t) = if t = 7 then BitVec.ofNat 64 (2 ^ 16) else 0#64 := by
    intro t ht
    have hpa_lt := hpa_ok.lt_pow64
    rw [hfr10 _ (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega)]
    by_cases ht7 : t = 7
    · subst ht7; simp only [ite_true]; rw [show lay.slot 0 + 8 * 7 = lay.slot 0 + 56 by omega, hwr9, hx5_8]; simp
    · simp only [ht7, ite_false]
      rw [hfr9 _ (by omega) (by omega), rdW_of_mem_eq (hm8.trans hm7)]
      have h0 : (rdW s6 (lay.slot 0 + 8 * t)).toNat = 0 := by
        have hterm : (rdW s6 (lay.slot 0 + 8 * t)).toNat * 2 ^ (64 * t) = 0 :=
          (Finset.sum_eq_zero_iff.mp hzero6) t (Finset.mem_range.mpr ht)
        exact (Nat.mul_eq_zero.mp hterm).resolve_right (Nat.pow_pos (by decide : 0 < 2)).ne'
      exact BitVec.eq_of_toNat_eq (by simpa using h0)
  have hpa_u10 : getU s10 (lay.slot 0) 10 = 2 ^ 464 := by
    unfold getU
    rw [Finset.sum_eq_single 7]
    · rw [hpa_w 7 (by decide), if_pos rfl, bv64_toNat_eq (by decide), ← pow_add]
    · intro b hb hne; rw [hpa_w b (Finset.mem_range.mp hb), if_neg hne]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
  have hpa_hi5 : getU s10 (lay.slot 0 + 8 * 5) 5 = 2 ^ 144 := by
    unfold getU
    rw [Finset.sum_eq_single 2]
    · rw [show lay.slot 0 + 8 * 5 + 8 * 2 = lay.slot 0 + 8 * 7 by omega,
          hpa_w 7 (by decide), if_pos rfl, bv64_toNat_eq (by decide), ← pow_add]
    · intro b hb hne
      have hb5 : b < 5 := Finset.mem_range.mp hb
      rw [show lay.slot 0 + 8 * 5 + 8 * b = lay.slot 0 + 8 * (5 + b) by omega,
          hpa_w (5 + b) (by omega), if_neg (by omega)]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by decide)) h
  -- 1427..1435: call bi_div_u(pq=slot4, pr=slot10, pa=slot0, pb=dAddr idx, M=10, L=5)
  obtain ⟨d1, rd1, hd1pc, hd1m, hx10_d1, hd1r⟩ := step_addi_nat_ex (regions := regions) (idx := 912) (rd := .x10) (off := 80)
    (by omega) hpc10 dec_912 hregs10.hx22 (by decide) (by decide) (by decide)
  obtain ⟨d2, rd2, hd2pc, hd2m, hx11_d2, hd2r⟩ := step_addi_nat_ex (regions := regions) (idx := 913) (rd := .x11) (off := 160)
    (by omega) hd1pc dec_913 ((hd1r .x22 (by decide)).trans hregs10.hx22) (by decide) (by decide) (by decide)
  obtain ⟨d3, rd3, hd3pc, hd3m, hx12_d3, hd3r⟩ := step_addi_nat_ex (regions := regions) (idx := 914) (rd := .x12) (off := 0)
    (by omega) hd2pc dec_914 ((hd2r .x22 (by decide)).trans ((hd1r .x22 (by decide)).trans hregs10.hx22)) (by decide) (by decide) (by decide)
  obtain ⟨d4, rd4, hd4pc, hd4m, hx5_d4, hd4r⟩ := step_ld_ex (regions := regions) (s := d3)
    (idx := 915) (addr := lay.sb + 56) (by omega) hd3pc dec_915
    (by rw [(hd3r .x21 (by decide)).trans ((hd2r .x21 (by decide)).trans ((hd1r .x21 (by decide)).trans hregs10.hx21)),
      show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
  obtain ⟨d5, rd5, hd5pc, hd5m, hx5_d5, hd5r⟩ := step_mul_nat_ex (regions := regions) (idx := 916) (rd := .x5)
    (by omega) hd4pc dec_916
    (hx5_d4.trans (by rw [rdW_of_mem_eq (hd3m.trans (hd2m.trans hd1m))]; exact h56_10))
    ((hd4r .x18 (by decide)).trans ((hd3r .x18 (by decide)).trans ((hd2r .x18 (by decide)).trans ((hd1r .x18 (by decide)).trans hregs10.hx18)))) (by decide)
  obtain ⟨d6, rd6, hd6pc, hd6m, hx13_d6, hd6r⟩ := step_add_nat_ex (regions := regions) (idx := 917) (rd := .x13)
    (by omega) hd5pc dec_917
    ((hd5r .x23 (by decide)).trans ((hd4r .x23 (by decide)).trans ((hd3r .x23 (by decide)).trans ((hd2r .x23 (by decide)).trans ((hd1r .x23 (by decide)).trans hregs10.hx23)))))
    hx5_d5 (by decide)
  obtain ⟨d7, rd7, hd7pc, hd7m, hx14_d7, hd7r⟩ := step_li_nat_ex (regions := regions) (idx := 918) (rd := .x14) (rd_nat := 10)
    (by omega) hd6pc dec_918 (by decide) (by decide) (by decide)
  obtain ⟨d8, rd8, hd8pc, hd8m, hx15_d8, hd8r⟩ := step_li_nat_ex (regions := regions) (idx := 919) (rd := .x15) (rd_nat := 5)
    (by omega) hd7pc dec_919 (by decide) (by decide) (by decide)
  obtain ⟨d9, rd9, hd9pc, hd9m, hx1_d9, hd9r⟩ := step_jal_ex (regions := regions) (s := d8)
    (idx := 920) (target := lbl_bi_div_u) (rd := .x1) (by omega) hd8pc dec_920
    (pc_jal_bwd (idx := 920) (off := 2094376) (target := lbl_bi_div_u) (by decide) (by decide) (by omega) (by simp [lbl_bi_div_u])) (by decide)
  have hd9_10 : d9.mem = s10.mem := hd9m.trans (hd8m.trans (hd7m.trans (hd6m.trans (hd5m.trans (hd4m.trans (hd3m.trans (hd2m.trans hd1m)))))))
  have hregsd9 : FPRegs lay d9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hd9r r hne.2.2.2.2.2.2.2).trans ((hd8r r hne.2.2.2.2.2.2.1).trans ((hd7r r hne.2.2.2.2.2.1).trans
        ((hd6r r hne.2.2.2.2.1).trans ((hd5r r hne.1).trans ((hd4r r hne.1).trans ((hd3r r hne.2.2.2.1).trans
        ((hd2r r hne.2.2.1).trans (hd1r r hne.2.1))))))))) hregs10
  have hd_ge : lay.dBase ≤ lay.dAddr idx := by simp only [FPLayout.dAddr]; omega
  have hd_u5 : getU d9 (lay.dAddr idx) 5 = dVal.toNat := by
    have hs_eq : getS d9 (lay.dAddr idx) 5 = dVal := by
      rw [getS_of_mem_eq hd9_10 _ _, hmem_s_10.getS_eq hd_ok.lt_pow64 (fun w _ => by
        simp only [InRange, FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hd_ge ⊢; omega)]
      exact hD_idx
    unfold getS at hs_eq; dsimp only at hs_eq
    split_ifs at hs_eq with hlt
    · omega
    · have := getU_lt_pow64 d9 (lay.dAddr idx) 5; omega
  have hd_nat_gt : 2 ^ 144 < dVal.toNat := by omega
  have hd9_u10 : getU d9 (lay.slot 0) 10 = 2 ^ 464 := by rw [getU_of_mem_eq hd9_10]; exact hpa_u10
  have hd9_hi5 : getU d9 (lay.slot 0 + 8 * 5) 5 = 2 ^ 144 := by rw [getU_of_mem_eq hd9_10]; exact hpa_hi5
  have hslot4_eq : lay.tb + 80 = lay.slot 2 := by simp only [FPLayout.slot, FP_L_W]
  have hslot10_eq : lay.tb + 160 = lay.slot 4 := by simp only [FPLayout.slot, FP_L_W]
  obtain ⟨d10, rd10, hd10pc, hd10reg, _, hd10mem, hdiv10, _⟩ := run_bi_div_u (regions := regions) (s := d9)
    (pq := lay.slot 2) (pr := lay.slot 4) (pa := lay.slot 0) (pb := lay.dAddr idx)
    (M := 10) (L := 5) (sb := lay.sb) (mode := 0) (ret := 921)
    hpq_ok hpr_ok hpa_ok.toRead hd_ok hhdr
    (Or.inl (by simp only [FPLayout.slot, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FP_L_W] at hd_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.slot, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FP_L_W] at hd_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hd_ge ⊢; omega))
    (by decide) (by decide) (by decide) (by decide) (Or.inl rfl)
    ⟨by decide, by simp only [ite_true]; rw [hd9_u10, hd_u5]; rw [show 2 ^ 464 = 2 ^ 144 * 2 ^ 320 by rw [← pow_add], Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]; exact hd_nat_gt,
      by simp only [ite_true]; rw [hd9_u10, hd9_hi5, show 2 ^ 464 = 2 ^ 144 * 2 ^ 320 by rw [← pow_add], Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]⟩
    (by rw [hd_u5]; omega) (by omega)
    hd9pc hx1_d9
    ((hd9r .x10 (by decide)).trans ((hd8r .x10 (by decide)).trans ((hd7r .x10 (by decide)).trans ((hd6r .x10 (by decide)).trans ((hd5r .x10 (by decide)).trans ((hd4r .x10 (by decide)).trans ((hd3r .x10 (by decide)).trans ((hd2r .x10 (by decide)).trans (hslot4_eq ▸ hx10_d1)))))))))
    ((hd9r .x11 (by decide)).trans ((hd8r .x11 (by decide)).trans ((hd7r .x11 (by decide)).trans ((hd6r .x11 (by decide)).trans ((hd5r .x11 (by decide)).trans ((hd4r .x11 (by decide)).trans ((hd3r .x11 (by decide)).trans (hslot10_eq ▸ hx11_d2))))))))
    ((hd9r .x12 (by decide)).trans ((hd8r .x12 (by decide)).trans ((hd7r .x12 (by decide)).trans ((hd6r .x12 (by decide)).trans ((hd5r .x12 (by decide)).trans ((hd4r .x12 (by decide)).trans (by simpa [FPLayout.slot] using hx12_d3)))))))
    ((hd9r .x13 (by decide)).trans ((hd8r .x13 (by decide)).trans ((hd7r .x13 (by decide)).trans hx13_d6)))
    ((hd9r .x14 (by decide)).trans ((hd8r .x14 (by decide)).trans hx14_d7))
    ((hd9r .x15 (by decide)).trans hx15_d8)
    hregsd9.hx21 (by rw [rdW_of_mem_eq hd9_10]; exact h88_10)
  have hregsd10 : FPRegs lay d10 :=
    FPRegs.of_sregs (fun r hr => by
      have hcs : IsCalleeSaved r ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp [IsCalleeSaved], by decide⟩
      exact hd10reg r hcs.1 hcs.2) hregsd9
  have h16_d10 : rdW d10 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hd10mem (lay.sb + 16) (by omega) (by simp only [DivMod, InRange, FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hd9_10, h16_10]
  have h48_d10 : rdW d10 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
    rw [hd10mem (lay.sb + 48) (by omega) (by simp only [DivMod, InRange, FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hd9_10, hmem_s_10 (lay.sb + 48) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h48]
  have h56_d10 : rdW d10 (lay.sb + 56) = BitVec.ofNat 64 idx := by
    rw [hd10mem (lay.sb + 56) (by omega) (by simp only [DivMod, InRange, FPLayout.slot, FPLayout.tb]; omega),
        rdW_of_mem_eq hd9_10, h56_10]
  -- 1436..1444: bi_copy(invDAddr idx, slot 3, 5), LD x1, 16(x21), RET
  obtain ⟨c1, rc1, hc1pc, hc1m, hx5_c1, hc1r⟩ := step_ld_ex (regions := regions) (s := d10)
    (idx := 921) (addr := lay.sb + 56) (by omega) hd10pc dec_921
    (by rw [hregsd10.hx21, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
    hs56r.1 hs56r.2.1 hs56r.2.2 (by decide)
  obtain ⟨c2, rc2, hc2pc, hc2m, hx5_c2, hc2r⟩ := step_mul_nat_ex (regions := regions) (idx := 922) (rd := .x5)
    (by omega) hc1pc dec_922 (hx5_c1.trans h56_d10) ((hc1r .x18 (by decide)).trans hregsd10.hx18) (by decide)
  obtain ⟨c3, rc3, hc3pc, hc3m, hx6_c3, hc3r⟩ := step_ld_ex (regions := regions) (s := c2)
    (idx := 923) (addr := lay.sb + 48) (by omega) hc2pc dec_923
    (by rw [(hc2r .x21 (by decide)).trans ((hc1r .x21 (by decide)).trans hregsd10.hx21),
      show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    hs48r.1 hs48r.2.1 hs48r.2.2 (by decide)
  obtain ⟨c4, rc4, hc4pc, hc4m, hx10_c4, hc4r⟩ := step_add_nat_ex (regions := regions) (idx := 924) (rd := .x10)
    (by omega) hc3pc dec_924
    (hx6_c3.trans (by rw [rdW_of_mem_eq (hc2m.trans hc1m)]; exact h48_d10))
    ((hc3r .x5 (by decide)).trans hx5_c2) (by decide)
  obtain ⟨c5, rc5, hc5pc, hc5m, hx11_c5, hc5r⟩ := step_addi_nat_ex (regions := regions) (idx := 925) (rd := .x11) (off := 80)
    (by omega) hc4pc dec_925
    ((hc4r .x22 (by decide)).trans ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22 (by decide)).trans hregsd10.hx22))))
    (by decide) (by decide) (by decide)
  obtain ⟨c6, rc6, hc6pc, hc6m, hx12_c6, hc6r⟩ := step_li_nat_ex (regions := regions) (idx := 926) (rd := .x12) (rd_nat := 5)
    (by omega) hc5pc dec_926 (by decide) (by decide) (by decide)
  obtain ⟨c7, rc7, hc7pc, hc7m, hx1_c7, hc7r⟩ := step_jal_ex (regions := regions) (s := c6)
    (idx := 927) (target := 9) (rd := .x1) (by omega) hc6pc dec_927
    (pc_jal_bwd (idx := 927) (off := 2093480) (target := 9) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hinv_ge : lay.muBase ≤ lay.invDAddr idx := by simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
  have hpq5_ok : BufOk regions (lay.slot 2) 5 false := (hpq_ok.sub (off := 0) (n := 5) (by decide)).toRead
  obtain ⟨c8, rc8, hc8pc, hc8reg, hc8mem, hcp8⟩ := run_bi_copy (regions := regions) (s := c7)
    (dst := lay.invDAddr idx) (src := lay.slot 2) (L := 5) (ret := 928)
    hinv_ok hpq5_ok
    (Or.inr (by simp only [FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FP_L_W] at hinv_ge ⊢; omega))
    (by decide) (by omega) hc7pc hx1_c7
    ((hc7r .x10 (by decide)).trans ((hc6r .x10 (by decide)).trans ((hc5r .x10 (by decide)).trans hx10_c4)))
    ((hc7r .x11 (by decide)).trans ((hc6r .x11 (by decide)).trans (hslot4_eq ▸ hx11_c5)))
    ((hc7r .x12 (by decide)).trans hx12_c6)
  have hregsc8 : FPRegs lay c8 :=
    FPRegs.of_leaf hc8reg (FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hc7r r hne.2.2.2.2.2).trans ((hc6r r hne.2.2.2.2.1).trans ((hc5r r hne.2.2.2.1).trans
        ((hc4r r hne.2.2.1).trans ((hc3r r hne.2.1).trans ((hc2r r hne.1).trans (hc1r r hne.1))))))) hregsd10)
  have hc7_d10 : c7.mem = d10.mem := hc7m.trans (hc6m.trans (hc5m.trans (hc4m.trans (hc3m.trans (hc2m.trans hc1m)))))
  obtain ⟨c9, rc9, hc9pc, hc9m, hx1_c9, hc9r⟩ := step_ld_ex (regions := regions) (s := c8)
    (idx := 928) (addr := lay.sb + 16) (by omega) hc8pc dec_928
    (by rw [hregsc8.hx21, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    hs16r.1 hs16r.2.1 hs16r.2.2 (by decide)
  have h16_c8 : rdW c8 (lay.sb + 16) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hc8mem.rdW_eq (by omega) (by simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hinv_ge ⊢; omega),
        rdW_of_mem_eq hc7_d10, h16_d10]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := c9)
    (idx := 929) (target := ret) (by omega) hc9pc dec_929 (hx1_c9.trans h16_c8) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hc9r r hne1)) hregsc8
  have hmem_all : MemExcept s sf (CompInvDMod lay idx) := by
    have hm1 : MemExcept s s10 (CompInvDMod lay idx) := hmem_s_10.mono fun a h => by
      rcases h with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · right; right; right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
    have hm2 : MemExcept d9 d10 (CompInvDMod lay idx) := hd10mem.mono fun a h => by
      simp only [CompInvDMod, DivMod, InRange, FPLayout.slot, FP_L_W] at h ⊢
      rcases h with h|h|h|h
      · right; right; right; right; right; left; omega
      · right; right; right; right; right; left; omega
      · right; left; exact h
      · right; right; right; right; left; exact h
    have hm3 : MemExcept c7 c8 (CompInvDMod lay idx) := (MemExcept.of_memOnlyIn_range hc8mem).mono fun a h =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
    exact ((hm1.trans ((MemExcept.of_mem_eq hd9_10 _).trans hm2)).trans ((MemExcept.of_mem_eq hc7_d10 _).trans hm3)).trans
      (MemExcept.of_mem_eq (hmf.trans hc9m) _)
  -- Final signed value of invD[idx]:
  have hinv_val : getS sf (lay.invDAddr idx) FP_L_W = (2 : Int) ^ (FP_P + 272) / dVal := by
    have h464 : FP_P + 272 = 464 := by decide
    have hq_nat : 2 ^ 464 / dVal.toNat < 2 ^ 319 := by
      have hcast : ((2 ^ 464 / dVal.toNat : Nat) : Int) = (2 : Int) ^ 464 / dVal := by
        rw [Int.natCast_ediv]; push_cast; rw [Int.toNat_of_nonneg (by omega)]
      have hltI : ((2 ^ 464 / dVal.toNat : Nat) : Int) < (2 : Int) ^ 319 := by
        rw [hcast, ← h464]; exact hinv_lt319
      exact_mod_cast hltI
    have hq10_val : getU d10 (lay.slot 2) 10 = 2 ^ 464 / dVal.toNat := by
      rw [hdiv10, hd9_u10, hd_u5]
    have hq5_val : getU d10 (lay.slot 2) 5 = 2 ^ 464 / dVal.toNat := by
      have hsp := getU_split d10 (lay.slot 2) 5 5
      rw [show (5 + 5 : Nat) = 10 by decide, hq10_val] at hsp
      have hhi0 : getU d10 (lay.slot 2 + 8 * 5) 5 = 0 := by
        by_contra hne
        have hge : 2 ^ 320 ≤ 2 ^ (64 * 5) * getU d10 (lay.slot 2 + 8 * 5) 5 := by
          have h1 : 1 ≤ getU d10 (lay.slot 2 + 8 * 5) 5 := Nat.pos_of_ne_zero hne
          calc 2 ^ 320 = 2 ^ (64 * 5) * 1 := by norm_num
            _ ≤ _ := Nat.mul_le_mul_left _ h1
        have hlt320 : 2 ^ 464 / dVal.toNat < 2 ^ 320 := lt_trans hq_nat (by decide)
        omega
      rw [hhi0, mul_zero, add_zero] at hsp; exact hsp.symm
    have hu_f : getU sf (lay.invDAddr idx) 5 = 2 ^ 464 / dVal.toNat := by
      rw [getU_of_mem_eq (hmf.trans hc9m), hcp8.1, getU_of_mem_eq hc7_d10, hq5_val]
    have hs_f : getS sf (lay.invDAddr idx) 5 = (2 ^ 464 / dVal.toNat : Nat) := by
      unfold getS; dsimp only; rw [hu_f, if_pos (by simpa using hq_nat)]
    rw [show FP_L_W = 5 by decide, hs_f, h464, Int.natCast_ediv]; push_cast
    rw [Int.toNat_of_nonneg (by omega)]
  have hr_1 := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5) |>.thenDo r6
  have hr_2 := (((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)
  have hr_d := ((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo (GuardedRunsLe.of_exact rd9) |>.thenDo rd10
  have hr_c := (((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo rc8 |>.thenDo ((GuardedRunsLe.of_exact rc9).thenDo (GuardedRunsLe.of_exact rf))
  exact ⟨sf, (((hr_1.thenDo hr_2).thenDo hr_d).thenDo hr_c).mono
    (by unfold cyCompInvD; omega)
    (by unfold cyCompInvD; omega),
    hpcf, hregs_f, hmem_all, hinv_val⟩

end HermiteSVP.Gen
