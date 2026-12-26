import Submission.GenFPGram

/-!
# Verified Fixed-Point Cholesky Row Computation (`fp_chol_row`, 850..966)

Defines the pure mathematical recurrence `fpCholR` / `fpCholMU` (independent of RV64IM state)
and proves `run_fp_chol_row` computes `R_row[0..i+mode-1] = fpCholR` and `MU_row[0..i-1] = fpCholMU`
for BOTH `mode = 0` (unreduced pass) and `mode = 1` (reduced pass).
-/

set_option maxHeartbeats 600000
set_option maxRecDepth 16384
set_option exponentiation.threshold 2048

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

/-- Pure fixed-point Cholesky row recurrence matching `fp_chol_row` exactly. -/
def fpCholR {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (i P : Nat) (hi : i < k) : Nat → Int
  | j =>
    if hj : j < k then
      gramMat B ⟨i, hi⟩ ⟨j, hj⟩ * (2 : Int) ^ P -
        ∑ l : Fin j,
          ((if j < i then MU j l.val
            else (fpCholR B MU D i P hi l.val * (2 : Int) ^ P) / D l.val) *
            fpCholR B MU D i P hi l.val) / ((2 : Int) ^ P)
    else 0
termination_by j => j

def fpCholMU {k : Nat} (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (i P : Nat) (hi : i < k) (j : Nat) : Int :=
  (fpCholR B MU D i P hi j * (2 : Int) ^ P) / D j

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
    ((if j < i then MU j l else (fpCholR B MU D i P hi l * (2 : Int) ^ P) / D l) *
      fpCholR B MU D i P hi l) / ((2 : Int) ^ P)) j]

/-- Memory footprint modified inside `fc_j_loop` (excludes `sb + 8` saved `ra`). -/
def FPCholLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  FPGramMod lay a ∨
  a = lay.sb + 56 ∨ a = lay.sb + 72 ∨ a = lay.sb + 80 ∨ a = lay.sb + 248 ∨
  SdivHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 20) ∨
  InRange a lay.rBase lay.muBase

/-- Memory footprint modified by `fp_chol_row` (leaves `B`, `Btmp`, `D`, `MU`, `T_ONE`, and `sb + 0, 64, 88, 96..120` untouched). -/
def FPCholMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 8 ∨ FPCholLoopMod lay a

private theorem not_fpCholLoopMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 8 ∨ off = 64 ∨ off = 88 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPCholLoopMod lay (lay.sb + off) := by
  intro h
  simp only [FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange,
    FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h|h
  · rcases h with h|h
    · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · rcases h with h|h|h|h|h|h
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases h with h|h|h|h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h|h|h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem not_fpCholLoopMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPCholLoopMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hrc : r * k + c + 1 ≤ k * k := by
    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
    omega
  have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
  have hlo : lay.bBase ≤ lay.bAddr r c + 8 * t := by simp only [FPLayout.bAddr]; omega
  have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
    have heq : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
      simp only [FPLayout.bAddr, FPLayout.bStride]; ring
    have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
      simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
    omega
  have hbtmp_le : lay.btmpBase ≤ lay.rBase := by simp only [FPLayout.rBase, FPLayout.dBase]; omega
  simp only [FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange,
    FPLayout.slot, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h|h|h|h|h|h|h|h
  · rcases h with h|h
    · omega
    · rcases h with h|h|h|h|h|h
      · omega
      · omega
      · omega
      · rcases h with h|h|h|h <;> omega
      · omega
      · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h with h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholLoopMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    ¬FPCholLoopMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.rBase := by
    have h1 := Nat.mul_le_mul_right (8 * FP_L_W) hj
    rw [Nat.succ_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  simp only [FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange,
    FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo hslot_le
  rcases h with h|h|h|h|h|h|h|h
  · rcases h with h|h
    · omega
    · rcases h with h|h|h|h|h|h
      · omega
      · omega
      · omega
      · rcases h with h|h|h|h <;> omega
      · omega
      · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h with h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholLoopMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} (ha : a < k) (hb : b < a) (ht : t < FP_L_MU) :
    ¬FPCholLoopMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hhi : lay.muAddr a b + 8 * t < lay.sb := lay.muAddr_add_lt_sb ha hb ht
  simp only [FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange,
    FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h|h
  · rcases h with h|h
    · omega
    · rcases h with h|h|h|h|h|h
      · omega
      · omega
      · omega
      · rcases h with h|h|h|h <;> omega
      · omega
      · omega
  · omega
  · omega
  · omega
  · omega
  · rcases h with h|h|h <;> omega
  · omega
  · omega

/-- Exact cycle bounds for `fp_chol_row`. -/
def cyFPCholInner : Nat :=
  65 + max (7 + 9 * FP_L_CHOLM) (4 + 8 * FP_L_CHOLM) +
  (120 + 64 * FP_L_CHOLM + FP_L_CHOLM * (13 + 21 * FP_L_CHOLM)) + (4 + 15 * FP_L_W)

def cyFPCholBase (k : Nat) : Nat :=
  80 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (4 + 8 * (FP_L_W - FP_P_WORDS)) +
  (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
  (175 + 170 * FP_L_DIV + 128 * FP_L_DIV * (76 + 40 * FP_L_DIV)) + (4 + 8 * FP_L_W)

def cyFCJSum (k j rem : Nat) : Nat :=
  rem * (cyFPCholBase k + 64) +
    (Finset.range rem).sum (fun r => (j + r) * cyFPCholInner) + 5

private theorem cyFCJSum_step (k j rem : Nat) :
    cyFCJSum k j (rem + 1) =
      cyFCJSum k (j + 1) rem + (cyFPCholBase k + 64 + j * cyFPCholInner) := by
  unfold cyFCJSum
  rw [Finset.sum_range_succ]
  have hshift : (∑ r ∈ Finset.range rem, (j + 1 + r) * cyFPCholInner) =
      (∑ r ∈ Finset.range rem, (j + r) * cyFPCholInner) + rem * cyFPCholInner := by
    have h1 : (∑ r ∈ Finset.range rem, (j + 1 + r) * cyFPCholInner) =
        ∑ r ∈ Finset.range rem, ((j + r) * cyFPCholInner + cyFPCholInner) := by
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [h1, Finset.sum_add_distrib]
    have h2 : (∑ _r ∈ Finset.range rem, cyFPCholInner) = rem * cyFPCholInner := by
      simp [Finset.sum_const, Nat.mul_comm]
    rw [h2]
  rw [hshift]
  ring

private theorem cyFCJSum_le {k j rem : Nat} (hjr : j + rem ≤ k) :
    cyFCJSum k j rem ≤ rem * (cyFPCholBase k + 64) + rem * k * cyFPCholInner + 5 := by
  unfold cyFCJSum
  have hsum : (∑ r ∈ Finset.range rem, (j + r) * cyFPCholInner) ≤
      ∑ _r ∈ Finset.range rem, k * cyFPCholInner := by
    refine Finset.sum_le_sum fun r hr => ?_
    have hr' : r < rem := Finset.mem_range.mp hr
    have hlt : j + r < k := by omega
    exact Nat.mul_le_mul_right _ hlt.le
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hsum' : (∑ r ∈ Finset.range rem, (j + r) * cyFPCholInner) ≤
      rem * k * cyFPCholInner := by
    calc _ ≤ rem * (k * cyFPCholInner) := hsum
      _ = rem * k * cyFPCholInner := (Nat.mul_assoc _ _ _).symm
  omega

def cyFPChol (k : Nat) : Nat :=
  20 + k * (cyFPCholBase k + 64) + (k * (k - 1) / 2) * cyFPCholInner

/-- Position-sharpened Cholesky-row bound at row `i` with `mode ∈ {0,1}`. -/
def cyFPCholAt (k i mode : Nat) : Nat :=
  20 + (i + mode) * (cyFPCholBase k + 64) + ((i + mode) * (i + mode - 1) / 2) * cyFPCholInner

theorem cyFPCholAt_le {k i mode : Nat} (h : i + mode ≤ k) :
    cyFPCholAt k i mode ≤ cyFPChol k := by
  unfold cyFPCholAt cyFPChol
  have hcy : (i + mode) * (cyFPCholBase k + 64) ≤ k * (cyFPCholBase k + 64) :=
    Nat.mul_le_mul_right _ h
  have htri : (i + mode) * (i + mode - 1) / 2 ≤ k * (k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
  have htr : ((i + mode) * (i + mode - 1) / 2) * cyFPCholInner ≤
      (k * (k - 1) / 2) * cyFPCholInner := Nat.mul_le_mul_right _ htri
  omega

private theorem cyFCJSum_zero (k rem : Nat) :
    cyFCJSum k 0 rem =
      rem * (cyFPCholBase k + 64) + (rem * (rem - 1) / 2) * cyFPCholInner + 5 := by
  unfold cyFCJSum
  have hsum : (∑ r ∈ Finset.range rem, (0 + r) * cyFPCholInner) =
      (rem * (rem - 1) / 2) * cyFPCholInner := by
    simp only [zero_add]
    rw [← Finset.sum_mul, Finset.sum_range_id]
  rw [hsum]

/-- Memory frame for the inner `fc_l_loop` (`878..930`) at index `j`: modifies only `sb + 80`, `MulsHdr`,
temps `slot 0..18`, and `lay.rAddr j` (leaves all `rAddr t` for `t ≠ j`, all `muRowAddr`, `B`, `D`, `MU`, `sb+0,8,64,72,88` untouched!). -/
def FPCholInnerMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 18) ∨
  InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)

private theorem fpCholInnerMod_to_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j a : Nat} (hj : j < k) (h : FPCholInnerMod lay j a) :
    FPCholLoopMod lay a := by
  simp only [FPCholInnerMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, InRange,
    FPLayout.rAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.slot] at h ⊢
  rcases h with h|h|h|h
  · right; right; right; left; exact h
  · left; right; right; right; right; left; exact h
  · right; right; right; right; right; right; left; omega
  · right; right; right; right; right; right; right
    have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1; omega

/-- Inner loop `fc_l` (`878..930`): subtracts `∑_{l = l0..j-1} ((mu_l * R_row[l]) / 2^P)` from `R_row[j]`. -/
private theorem run_fc_l_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (R_prev MU_prev : Nat → Int) (MU : Nat → Nat → Int)
    {i j : Nat} (hi : i < k) (hji : j ≤ i)
    (g_ij : Int)
    (hR_fit : ∀ t < j,
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ R_prev t ∧ R_prev t < 2 ^ (64 * FP_L_CHOLM - 1))
    (hMU_prev_fit : ∀ t < j,
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ MU_prev t ∧ MU_prev t < 2 ^ (64 * FP_L_CHOLM - 1))
    (hpart_fit : ∀ l ≤ j,
      let v := g_ij * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_CHOLM - 1))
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
      (j < i → ∀ t < j, getS s (lay.muAddr j t) FP_L_MU = MU j t) →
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
  have hLC_pos : 0 < FP_L_CHOLM := by decide
  have hLMU_pos : 0 < FP_L_MU := by decide
  have hLMU_le_W : FP_L_MU ≤ FP_L_W := by decide
  have hLMU_le_LC : FP_L_MU ≤ FP_L_CHOLM := by decide
  have hLC_le_W : FP_L_CHOLM ≤ FP_L_W := by decide
  have hPW_pos : 0 < FP_P_WORDS := by decide
  have hPW_lt_W : FP_P_WORDS < FP_L_W := by decide
  have hPW_lt_LC : FP_P_WORDS < FP_L_CHOLM := by decide
  have hse_ok : BufOk regions (lay.slot 14) FP_L_CHOLM true :=
    (lay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := FP_L_CHOLM) (by omega)
  have htg_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have htg_chol_ok : BufOk regions (lay.slot 16) (2 * FP_L_CHOLM) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_CHOLM) (by omega)
  have hsa_ok : BufOk regions (lay.tb + 9 * (8 * FP_L_CHOLM)) FP_L_CHOLM true := by
    have h := lay.hsb_ok.sub (off := 32 + 9 * FP_L_CHOLM) (n := FP_L_CHOLM) (by
      simp only [FP_L_W, FP_L_CHOLM]; omega)
    have haddr : lay.sb + 8 * (32 + 9 * FP_L_CHOLM) = lay.tb + 9 * (8 * FP_L_CHOLM) := by
      simp only [FPLayout.tb]; ring
    rwa [haddr] at h
  have hsb_ok : BufOk regions (lay.tb + 10 * (8 * FP_L_CHOLM)) FP_L_CHOLM true := by
    have h := lay.hsb_ok.sub (off := 32 + 10 * FP_L_CHOLM) (n := FP_L_CHOLM) (by
      simp only [FP_L_W, FP_L_CHOLM]; omega)
    have haddr : lay.sb + 8 * (32 + 10 * FP_L_CHOLM) = lay.tb + 10 * (8 * FP_L_CHOLM) := by
      simp only [FPLayout.tb]; ring
    rwa [haddr] at h
  have hrj_ok : BufOk regions (lay.rAddr j) FP_L_W true := lay.rAddr_ok hj_lt_k
  have hrj_chol_ok : BufOk regions (lay.rAddr j) FP_L_CHOLM true :=
    (lay.rAddr_ok hj_lt_k).sub (off := 0) (n := FP_L_CHOLM) (by omega)
  intro rem
  induction rem with
  | zero =>
    intro l s hlj hpc hregs h64 h72 h80 _ _ _ hacc
    have hle : l = j := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 878) (addr := lay.sb + 80) (by omega) hpc dec_878
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 879) (addr := lay.sb + 72) (by omega) hpc1 dec_879
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 880) (target := 930) (by omega) hpc2 dec_880
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2,
          rdW_of_mem_eq hm1 _, h72,
          bv64_bge_true_of_ge (i := l) (L := j) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 880) (off := 200) (target := 930) (by decide) (by omega)))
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
      (idx := 878) (addr := lay.sb + 80) (by omega) hpc dec_878
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 879) (addr := lay.sb + 72) (by omega) hpc1 dec_879
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 880) (target := 881) (by omega) hpc2 dec_880
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2,
          rdW_of_mem_eq hm1 _, h72,
          bv64_bge_false_of_lt hl_lt_j hj_lt63, hpc2, pc_add4]; rfl)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 881) (addr := lay.sb + 64) (by omega) hpc3 dec_881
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
        GuardedRunsLe regions s4 s_m (20 + max (7 + 9 * FP_L_CHOLM) (4 + 8 * FP_L_CHOLM)) (20 + max (7 + 9 * FP_L_CHOLM) (4 + 8 * FP_L_CHOLM)) ∧
        s_m.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_mul) ∧
        FPRegs lay s_m ∧
        MemOnlyIn s4 s_m (lay.slot 14) (lay.slot 14 + 8 * FP_L_CHOLM) ∧
        getS s_m (lay.slot 14) FP_L_CHOLM = if j < i then MU j l else MU_prev l := by
      by_cases hlt : j < i
      · -- 882: BEQ x6, x7, fc_mu_row (not taken since j < i)
        have hne_bv : (BitVec.ofNat 64 j == BitVec.ofNat 64 i) = false := by
          rw [beq_eq_false_iff_ne]; intro heq
          have hv := congrArg BitVec.toNat heq
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at hv; omega
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s4)
          (idx := 882) (target := 883) (by omega) hpc4 dec_882
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx6_4, hx7_4v, hne_bv, hpc4, pc_add4]; rfl)
        -- 883..889: mu_tri_addr(x11, x6=j, x5=l, tmp=x28)
        obtain ⟨a2, ra2, ha2pc, ha2m, hx28_2, ha2r⟩ := step_addi_neg1_ex (idx := 883) (rd := .x28)
          (by omega) ha1pc dec_883 ((ha1r .x6).trans hx6_4) (by omega) (by omega) (by decide)
        obtain ⟨a3, ra3, ha3pc, ha3m, hx28_3, ha3r⟩ := step_mul_nat_ex (idx := 884) (rd := .x28)
          (by omega) ha2pc dec_884 ((ha2r .x6 (by decide)).trans ((ha1r .x6).trans hx6_4)) hx28_2 (by decide)
        obtain ⟨a4, ra4, ha4pc, ha4m, hx28_4, ha4r⟩ := step_srli1_nat_ex (idx := 885) (rd := .x28)
          (by omega) ha3pc dec_885 hx28_3 (by
            have h1 : j * (j - 1) ≤ FP_N * FP_N := Nat.mul_le_mul (by omega) (by omega)
            exact lt_of_le_of_lt h1 (by decide)) (by decide)
        obtain ⟨a5, ra5, ha5pc, ha5m, hx28_5, ha5r⟩ := step_add_nat_ex (idx := 886) (rd := .x28)
          (by omega) ha4pc dec_886 hx28_4
          ((ha4r .x5 (by decide)).trans ((ha3r .x5 (by decide)).trans ((ha2r .x5 (by decide)).trans ((ha1r .x5).trans hx5_4)))) (by decide)
        obtain ⟨a6, ra6, ha6pc, ha6m, hx11_6, ha6r⟩ := step_li_nat_ex (idx := 887) (rd := .x11) (rd_nat := 8 * FP_L_MU)
          (by omega) ha5pc dec_887 (by decide) (by decide) (by decide)
        obtain ⟨a7, ra7, ha7pc, ha7m, hx28_7, ha7r⟩ := step_mul_nat_ex (idx := 888) (rd := .x28)
          (by omega) ha6pc dec_888 ((ha6r .x28 (by decide)).trans hx28_5) hx11_6 (by decide)
        obtain ⟨a8, ra8, ha8pc, ha8m, hx11_8, ha8r⟩ := step_add_nat_ex (idx := 889) (rd := .x11)
          (by omega) ha7pc dec_889
          ((ha7r .x26 (by decide)).trans ((ha6r .x26 (by decide)).trans ((ha5r .x26 (by decide)).trans ((ha4r .x26 (by decide)).trans ((ha3r .x26 (by decide)).trans ((ha2r .x26 (by decide)).trans ((ha1r .x26).trans hregs4.hx26)))))))
          hx28_7 (by decide)
        -- 890..895: taddr(x10, 14), a2=FP_L_MU, a3=FP_L_CHOLM, JAL bi_sext
        obtain ⟨a9, ra9, ha9pc, ha9m, hx10_9, ha9r⟩ := step_li_nat_ex (idx := 890) (rd := .x10) (rd_nat := 14)
          (by omega) ha8pc dec_890 (by decide) (by decide) (by decide)
        have hregs8 : FPRegs lay a8 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x28 ∧ r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (ha8r r hne.2).trans ((ha7r r hne.1).trans ((ha6r r hne.2).trans ((ha5r r hne.1).trans ((ha4r r hne.1).trans ((ha3r r hne.1).trans ((ha2r r hne.1).trans (ha1r r)))))))) hregs4
        obtain ⟨a10, ra10, ha10pc, ha10m, hx10_10, ha10r⟩ := step_mul_nat_ex (idx := 891) (rd := .x10)
          (by omega) ha9pc dec_891 hx10_9 ((ha9r .x18 (by decide)).trans hregs8.hx18) (by decide)
        obtain ⟨a11, ra11, ha11pc, ha11m, hx10_11, ha11r⟩ := step_add_nat_ex (idx := 892) (rd := .x10)
          (by omega) ha10pc dec_892 ((ha10r .x22 (by decide)).trans ((ha9r .x22 (by decide)).trans hregs8.hx22)) hx10_10 (by decide)
        obtain ⟨a12, ra12, ha12pc, ha12m, hx12_12, ha12r⟩ := step_li_nat_ex (idx := 893) (rd := .x12) (rd_nat := FP_L_MU)
          (by omega) ha11pc dec_893 (by decide) (by decide) (by decide)
        obtain ⟨a13, ra13, ha13pc, ha13m, hx13_13, ha13r⟩ := step_addi_nat_ex (idx := 894) (rd := .x13) (a := 0) (off := FP_L_CHOLM)
          (by omega) ha12pc dec_894 (getReg_x0 _) (by decide) (by decide) (by decide)
        obtain ⟨a14, ra14, ha14pc, ha14m, hx1_14, ha14r⟩ := step_jal_ex (regions := regions) (s := a13)
          (idx := 895) (target := 773) (rd := .x1) (by omega) ha13pc dec_895
          (pc_jal_bwd (idx := 895) (off := 2096664) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmu_ok := (lay.muAddr_ok hj_lt_k hl_lt_j).toRead
        have hdisj : lay.muAddr j l + 8 * FP_L_MU ≤ lay.slot 14 := by
          have h1 := lay.muAddr_add_le_sb hj_lt_k hl_lt_j (le_refl FP_L_MU)
          simp only [FPLayout.slot, FPLayout.tb]
          omega
        obtain ⟨a15, ra15, ha15pc, ha15reg, ha15mem, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := a14)
          (dst := lay.slot 14) (src := lay.muAddr j l) (Ls := FP_L_MU) (Ld := FP_L_CHOLM) (ret := 896)
          hse_ok hmu_ok (Or.inr (Or.inr hdisj)) hLMU_pos hLC_pos (by decide) (by decide) (by omega)
          ha14pc hx1_14
          ((ha14r .x10 (by decide)).trans ((ha13r .x10 (by decide)).trans ((ha12r .x10 (by decide)).trans hx10_11)))
          ((ha14r .x11 (by decide)).trans ((ha13r .x11 (by decide)).trans ((ha12r .x11 (by decide)).trans ((ha11r .x11 (by decide)).trans ((ha10r .x11 (by decide)).trans ((ha9r .x11 (by decide)).trans hx11_8))))))
          ((ha14r .x12 (by decide)).trans ((ha13r .x12 (by decide)).trans hx12_12))
          ((ha14r .x13 (by decide)).trans (by simpa using hx13_13))
        -- 896: J fc_mul (904)
        obtain ⟨a16, ra16, ha16pc, ha16m, ha16r⟩ := step_j_ex (regions := regions) (s := a15)
          (idx := 896) (target := 904) (by omega) ha15pc dec_896
          (pc_jal_fwd (idx := 896) (off := 32) (target := 904) (by decide) (by omega))
        have hm14_4 : a14.mem = s4.mem :=
          ha14m.trans (ha13m.trans (ha12m.trans (ha11m.trans (ha10m.trans (ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m))))))))))))
        have hregs16 : FPRegs lay a16 :=
          FPRegs.of_calleeSaved (fun r _ => ha16r r)
            (FPRegs.of_leaf ha15reg
              (FPRegs.of_sregs (fun r hr => by
                have hne : r ≠ .x10 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
                  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                exact (ha14r r hne.2.2.2).trans ((ha13r r hne.2.2.1).trans ((ha12r r hne.2.1).trans ((ha11r r hne.1).trans ((ha10r r hne.1).trans (ha9r r hne.1)))))) hregs8))
        have hrun_a := ((((((((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo (GuardedRunsLe.of_exact ra9)).thenDo (GuardedRunsLe.of_exact ra10)).thenDo (GuardedRunsLe.of_exact ra11)).thenDo (GuardedRunsLe.of_exact ra12)).thenDo (GuardedRunsLe.of_exact ra13)).thenDo (GuardedRunsLe.of_exact ra14)).thenDo ra15 |>.thenDo (GuardedRunsLe.of_exact ra16)
        refine ⟨a16, hrun_a.mono (by omega) (by omega), ha16pc, hregs16,
          ((MemOnlyIn.of_mem_eq hm14_4 _ _).trans ha15mem).trans (MemOnlyIn.of_mem_eq ha16m _ _), ?_⟩
        rw [getS_of_mem_eq ha16m _ _,
            hsext15 hLMU_le_LC,
            getS_of_mem_eq (hm14_4.trans hm4_s) _ _,
            ite_eq_left_iff.mpr (fun h => (h hlt).elim), hMU_mem hlt l hl_lt_j]
      · -- j == i: 882 BEQ taken -> 897..903: bi_copy(slot 14, muRowAddr l, FP_L_W)
        have hjeq : j = i := by omega
        obtain ⟨b1, rb1, hb1pc, hb1m, hb1r⟩ := step_br_ex (regions := regions) (s := s4)
          (idx := 882) (target := 897) (by omega) hpc4 dec_882
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx6_4, hx7_4v, hjeq, beq_self_eq_true, hpc4]
            simp only [ite_true]
            exact congrArg (s4.setPC) (pc_branch_fwd (idx := 882) (off := 60) (target := 897) (by decide) (by omega)))
        obtain ⟨b2, rb2, hb2pc, hb2m, hx28_2, hb2r⟩ := step_mul_nat_ex (idx := 897) (rd := .x28)
          (by omega) hb1pc dec_897 ((hb1r .x5).trans hx5_4) ((hb1r .x18).trans hregs4.hx18) (by decide)
        obtain ⟨b3, rb3, hb3pc, hb3m, hx11_3, hb3r⟩ := step_add_nat_ex (idx := 898) (rd := .x11)
          (by omega) hb2pc dec_898 ((hb2r .x25 (by decide)).trans ((hb1r .x25).trans hregs4.hx25)) hx28_2 (by decide)
        obtain ⟨b4, rb4, hb4pc, hb4m, hx10_4, hb4r⟩ := step_li_nat_ex (idx := 899) (rd := .x10) (rd_nat := 14)
          (by omega) hb3pc dec_899 (by decide) (by decide) (by decide)
        obtain ⟨b5, rb5, hb5pc, hb5m, hx10_5, hb5r⟩ := step_mul_nat_ex (idx := 900) (rd := .x10)
          (by omega) hb4pc dec_900 hx10_4
          ((hb4r .x18 (by decide)).trans ((hb3r .x18 (by decide)).trans ((hb2r .x18 (by decide)).trans ((hb1r .x18).trans hregs4.hx18)))) (by decide)
        obtain ⟨b6, rb6, hb6pc, hb6m, hx10_6, hb6r⟩ := step_add_nat_ex (idx := 901) (rd := .x10)
          (by omega) hb5pc dec_901
          ((hb5r .x22 (by decide)).trans ((hb4r .x22 (by decide)).trans ((hb3r .x22 (by decide)).trans ((hb2r .x22 (by decide)).trans ((hb1r .x22).trans hregs4.hx22)))))
          hx10_5 (by decide)
        obtain ⟨b7, rb7, hb7pc, hb7m, hx12_7, hb7r⟩ := step_addi_nat_ex (idx := 902) (rd := .x12) (a := 0) (off := FP_L_CHOLM)
          (by omega) hb6pc dec_902 (getReg_x0 _) (by decide) (by decide) (by decide)
        obtain ⟨b8, rb8, hb8pc, hb8m, hx1_8, hb8r⟩ := step_jal_ex (regions := regions) (s := b7)
          (idx := 903) (target := 99) (rd := .x1) (by omega) hb7pc dec_903
          (pc_jal_bwd (idx := 903) (off := 2093936) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmur_ok : BufOk regions (lay.muRowAddr l) FP_L_CHOLM false :=
          ((lay.muRowAddr_ok hl_lt_k).sub (off := 0) (n := FP_L_CHOLM) (by omega)).toRead
        have hdisj : lay.slot 14 + 8 * FP_L_CHOLM ≤ lay.muRowAddr l := by
          simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega
        obtain ⟨b9, rb9, hb9pc, hb9reg, hb9mem, hcp9⟩ := run_bi_copy (regions := regions) (s := b8)
          (dst := lay.slot 14) (src := lay.muRowAddr l) (L := FP_L_CHOLM) (ret := 904)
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
        have hsrc_chol : getS s (lay.muRowAddr l) FP_L_CHOLM = MU_prev l := by
          have htr := getS_trunc_eq (s := s) (s' := s) (dst := lay.muRowAddr l) (src := lay.muRowAddr l)
            (Ls := FP_L_W) (Ld := FP_L_CHOLM) hLC_pos hLC_le_W (fun _ _ => rfl)
            (by rw [hMUr_mem hjeq l hl_lt_j]; exact (hMU_prev_fit l hl_lt_j).1)
            (by rw [hMUr_mem hjeq l hl_lt_j]; exact (hMU_prev_fit l hl_lt_j).2)
          exact htr.trans (hMUr_mem hjeq l hl_lt_j)
        rw [hcp9.2, getS_of_mem_eq (hm8_4.trans hm4_s) _ _,
            ite_eq_right_iff.mpr (fun h => (hlt h).elim)]
        exact hsrc_chol
    obtain ⟨sm, rm, hpcm, hregsm, hmemm, hse_val⟩ := hload_se
    -- 904..914: setup for bi_mul_s(slot 16, slot 14, rAddr l, FP_L_CHOLM)
    obtain ⟨m1, rm1, hm1pc, hm1m, hx10_m1, hm1r⟩ := step_addi_nat_ex (idx := 904) (rd := .x10) (off := 16 * (8 * FP_L_W))
      (by omega) hpcm dec_904 hregsm.hx22 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hm2pc, hm2m, hx11_m2, hm2r⟩ := step_addi_nat_ex (idx := 905) (rd := .x11) (off := 14 * (8 * FP_L_W))
      (by omega) hm1pc dec_905 ((hm1r .x22 (by decide)).trans hregsm.hx22) (by decide) (by decide) (by decide)
    obtain ⟨m3, rm3, hm3pc, hm3m, hx13_m3, hm3r⟩ := step_addi_nat_ex (idx := 906) (rd := .x13) (a := 0) (off := FP_L_CHOLM)
      (by omega) hm2pc dec_906 (getReg_x0 _) (by decide) (by decide) (by decide)
    have h13_m3 : m3.getReg .x13 = BitVec.ofNat 64 FP_L_CHOLM := by simpa using hx13_m3
    obtain ⟨m4, rm4, hm4pc, hm4m, hx13_m4, hm4r⟩ := step_addi_nat_ex (idx := 907) (rd := .x13) (a := FP_L_CHOLM) (off := 0)
      (by omega) hm3pc dec_907 h13_m3 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hm5pc, hm5m, hx11_m5, hm5r⟩ := step_addi_nat_ex (idx := 908) (rd := .x11) (a := lay.tb + 14 * (8 * FP_L_W)) (off := 0)
      (by omega) hm4pc dec_908 ((hm4r .x11 (by decide)).trans ((hm3r .x11 (by decide)).trans hx11_m2)) (by decide) (by decide) (by decide)
    obtain ⟨m6, rm6, hm6pc, hm6m, hx10_m6, hm6r⟩ := step_addi_nat_ex (idx := 909) (rd := .x10) (a := lay.tb + 16 * (8 * FP_L_W)) (off := 0)
      (by omega) hm5pc dec_909 ((hm5r .x10 (by decide)).trans ((hm4r .x10 (by decide)).trans ((hm3r .x10 (by decide)).trans ((hm2r .x10 (by decide)).trans hx10_m1)))) (by decide) (by decide) (by decide)
    have h10_m6 : m6.getReg .x10 = BitVec.ofNat 64 (lay.tb + 16 * (8 * FP_L_W)) := by
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hx10_m6
    obtain ⟨m7, rm7, hm7pc, hm7m, hx5_m7, hm7r⟩ := step_ld_ex (regions := regions) (s := m6)
      (idx := 910) (addr := lay.sb + 80) (by omega) hm6pc dec_910
      (by rw [(hm6r .x21 (by decide)).trans ((hm5r .x21 (by decide)).trans ((hm4r .x21 (by decide)).trans ((hm3r .x21 (by decide)).trans ((hm2r .x21 (by decide)).trans ((hm1r .x21 (by decide)).trans hregsm.hx21))))),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_m6 : rdW m6 (lay.sb + 80) = BitVec.ofNat 64 l := by
      have hm6_sm : m6.mem = sm.mem := hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans hm1m))))
      rw [rdW_of_mem_eq hm6_sm _,
          hmemm.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
          rdW_of_mem_eq hm4_s _, h80]
    obtain ⟨m8, rm8, hm8pc, hm8m, hx5_m8, hm8r⟩ := step_mul_nat_ex (idx := 911) (rd := .x5)
      (by omega) hm7pc dec_911 (hx5_m7.trans h80_m6)
      ((hm7r .x18 (by decide)).trans ((hm6r .x18 (by decide)).trans ((hm5r .x18 (by decide)).trans ((hm4r .x18 (by decide)).trans ((hm3r .x18 (by decide)).trans ((hm2r .x18 (by decide)).trans ((hm1r .x18 (by decide)).trans hregsm.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hm9pc, hm9m, hx12_m9, hm9r⟩ := step_add_nat_ex (idx := 912) (rd := .x12)
      (by omega) hm8pc dec_912
      ((hm8r .x24 (by decide)).trans ((hm7r .x24 (by decide)).trans ((hm6r .x24 (by decide)).trans ((hm5r .x24 (by decide)).trans ((hm4r .x24 (by decide)).trans ((hm3r .x24 (by decide)).trans ((hm2r .x24 (by decide)).trans ((hm1r .x24 (by decide)).trans hregsm.hx24))))))))
      hx5_m8 (by decide)
    obtain ⟨m10, rm10, hm10pc, hm10m, hx18_m10, hm10r⟩ := step_addi_nat_ex (idx := 913) (rd := .x18) (a := 0) (off := 8 * FP_L_CHOLM)
      (by omega) hm9pc dec_913 (getReg_x0 _) (by decide) (by decide) (by decide)
    have h18_m10 : m10.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_CHOLM) := by simpa using hx18_m10
    obtain ⟨m11, rm11, hm11pc, hm11m, hx1_m11, hm11r⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 914) (target := 269) (rd := .x1) (by omega) hm10pc dec_914
      (pc_jal_bwd (idx := 914) (off := 2094572) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have h10_m3 : m3.getReg .x10 = BitVec.ofNat 64 (lay.slot 16) := by
      have h := (hm3r .x10 (by decide)).trans ((hm2r .x10 (by decide)).trans hx10_m1)
      simpa [FPLayout.slot, FP_L_W] using h
    have h11_m6 : m6.getReg .x11 = BitVec.ofNat 64 (lay.slot 14) := by
      have h := (hm6r .x11 (by decide)).trans hx11_m5
      simpa [FPLayout.slot, FP_L_W] using h
    have h12_m9 : m9.getReg .x12 = BitVec.ofNat 64 (lay.rAddr l) := by
      have h := hx12_m9
      simpa [FPLayout.rAddr, FP_L_W] using h
    have h13_m11 : m11.getReg .x13 = BitVec.ofNat 64 FP_L_CHOLM := by
      calc m11.getReg .x13 = m10.getReg .x13 := hm11r .x13 (by decide)
        _ = m9.getReg .x13 := hm10r .x13 (by decide)
        _ = m8.getReg .x13 := hm9r .x13 (by decide)
        _ = m7.getReg .x13 := hm8r .x13 (by decide)
        _ = m6.getReg .x13 := hm7r .x13 (by decide)
        _ = m5.getReg .x13 := hm6r .x13 (by decide)
        _ = m4.getReg .x13 := hm5r .x13 (by decide)
        _ = BitVec.ofNat 64 FP_L_CHOLM := by simpa using hx13_m4
    have h18_m11 : m11.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_CHOLM) := by
      exact (hm11r .x18 (by decide)).trans h18_m10
    have hrl_ge : lay.rBase ≤ lay.rAddr l := by simp only [FPLayout.rAddr]; omega
    obtain ⟨m12, rm12, hm12pc, hm12reg, hm12mem, hmul12⟩ := run_bi_mul_s (regions := regions) (s := m11)
      (dst := lay.slot 16) (pa := lay.slot 14) (pb := lay.rAddr l) (L := FP_L_CHOLM)
      (sb := lay.sb) (tb := lay.tb) (ret := 915)
      htg_chol_ok hse_ok.toRead ((lay.rAddr_ok (by omega : l < k)).sub (off := 0) (n := FP_L_CHOLM) (by omega)).toRead hsa_ok hsb_ok hhdr hLC_pos (by decide) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrl_ge ⊢; omega))
      hm11pc hx1_m11
      ((hm11r .x10 (by decide)).trans ((hm10r .x10 (by decide)).trans ((hm9r .x10 (by decide)).trans ((hm8r .x10 (by decide)).trans ((hm7r .x10 (by decide)).trans h10_m6)))))
      ((hm11r .x11 (by decide)).trans ((hm10r .x11 (by decide)).trans ((hm9r .x11 (by decide)).trans ((hm8r .x11 (by decide)).trans ((hm7r .x11 (by decide)).trans h11_m6)))))
      ((hm11r .x12 (by decide)).trans ((hm10r .x12 (by decide)).trans h12_m9))
      h13_m11 h18_m11
      (((hm11r .x21 (by decide)).trans ((hm10r .x21 (by decide)).trans ((hm9r .x21 (by decide)).trans ((hm8r .x21 (by decide)).trans ((hm7r .x21 (by decide)).trans ((hm6r .x21 (by decide)).trans ((hm5r .x21 (by decide)).trans ((hm4r .x21 (by decide)).trans ((hm3r .x21 (by decide)).trans ((hm2r .x21 (by decide)).trans ((hm1r .x21 (by decide)).trans hregsm.hx21))))))))))))
      (((hm11r .x22 (by decide)).trans ((hm10r .x22 (by decide)).trans ((hm9r .x22 (by decide)).trans ((hm8r .x22 (by decide)).trans ((hm7r .x22 (by decide)).trans ((hm6r .x22 (by decide)).trans ((hm5r .x22 (by decide)).trans ((hm4r .x22 (by decide)).trans ((hm3r .x22 (by decide)).trans ((hm2r .x22 (by decide)).trans ((hm1r .x22 (by decide)).trans hregsm.hx22))))))))))))
    have h21_m12 : m12.getReg .x21 = BitVec.ofNat 64 lay.sb := by
      calc m12.getReg .x21 = m11.getReg .x21 := hm12reg .x21 (by simp [IsCalleeSaved])
        _ = m10.getReg .x21 := hm11r .x21 (by decide)
        _ = m9.getReg .x21 := hm10r .x21 (by decide)
        _ = m8.getReg .x21 := hm9r .x21 (by decide)
        _ = m7.getReg .x21 := hm8r .x21 (by decide)
        _ = m6.getReg .x21 := hm7r .x21 (by decide)
        _ = m5.getReg .x21 := hm6r .x21 (by decide)
        _ = m4.getReg .x21 := hm5r .x21 (by decide)
        _ = m3.getReg .x21 := hm4r .x21 (by decide)
        _ = m2.getReg .x21 := hm3r .x21 (by decide)
        _ = m1.getReg .x21 := hm2r .x21 (by decide)
        _ = BitVec.ofNat 64 lay.sb := by
            rw [hm1r .x21 (by decide), hregsm.hx21]
    have h22_m12 : m12.getReg .x22 = BitVec.ofNat 64 lay.tb := by
      calc m12.getReg .x22 = m11.getReg .x22 := hm12reg .x22 (by simp [IsCalleeSaved])
        _ = m10.getReg .x22 := hm11r .x22 (by decide)
        _ = m9.getReg .x22 := hm10r .x22 (by decide)
        _ = m8.getReg .x22 := hm9r .x22 (by decide)
        _ = m7.getReg .x22 := hm8r .x22 (by decide)
        _ = m6.getReg .x22 := hm7r .x22 (by decide)
        _ = m5.getReg .x22 := hm6r .x22 (by decide)
        _ = m4.getReg .x22 := hm5r .x22 (by decide)
        _ = m3.getReg .x22 := hm4r .x22 (by decide)
        _ = m2.getReg .x22 := hm3r .x22 (by decide)
        _ = m1.getReg .x22 := hm2r .x22 (by decide)
        _ = BitVec.ofNat 64 lay.tb := by
            rw [hm1r .x22 (by decide), hregsm.hx22]
    have h24_m12 : m12.getReg .x24 = BitVec.ofNat 64 lay.rBase := by
      calc m12.getReg .x24 = m11.getReg .x24 := hm12reg .x24 (by simp [IsCalleeSaved])
        _ = m10.getReg .x24 := hm11r .x24 (by decide)
        _ = m9.getReg .x24 := hm10r .x24 (by decide)
        _ = m8.getReg .x24 := hm9r .x24 (by decide)
        _ = m7.getReg .x24 := hm8r .x24 (by decide)
        _ = m6.getReg .x24 := hm7r .x24 (by decide)
        _ = m5.getReg .x24 := hm6r .x24 (by decide)
        _ = m4.getReg .x24 := hm5r .x24 (by decide)
        _ = m3.getReg .x24 := hm4r .x24 (by decide)
        _ = m2.getReg .x24 := hm3r .x24 (by decide)
        _ = m1.getReg .x24 := hm2r .x24 (by decide)
        _ = BitVec.ofNat 64 lay.rBase := by
            rw [hm1r .x24 (by decide), hregsm.hx24]
    have h18_m12 : m12.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_CHOLM) :=
      (hm12reg .x18 (by simp [IsCalleeSaved])).trans h18_m11
    have hm11_sm : m11.mem = sm.mem := hm11m.trans (hm10m.trans (hm9m.trans (hm8m.trans (hm7m.trans (hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans hm1m)))))))))
    -- 915..925: restore x18, build bi_sub args, bi_sub(rAddr j, rAddr j, slot16 + 8*P_WORDS, W)
    have h72_m12 : rdW m12 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hm12mem (lay.sb + 72) (by omega) (by
            simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb]; intro h; rcases h with h|h|h
            · omega
            · rcases h with h|h|h|h <;> omega
            · omega),
          rdW_of_mem_eq hm11_sm _,
          hmemm.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
          rdW_of_mem_eq hm4_s _, h72]
    obtain ⟨u1, ru1, hu1pc, hu1m, hx18_u1, hu1r⟩ := step_addi_nat_ex (idx := 915) (rd := .x18) (a := 0) (off := 8 * FP_L_W)
      (by omega) hm12pc dec_915 (getReg_x0 _) (by decide) (by decide) (by decide)
    have h18_u1 : u1.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := by simpa using hx18_u1
    obtain ⟨u2, ru2, hu2pc, hu2m, hx5_u2, hu2r⟩ := step_ld_ex (regions := regions) (s := u1)
      (idx := 916) (addr := lay.sb + 72) (by omega) hu1pc dec_916
      (by rw [(hu1r .x21 (by decide)).trans h21_m12, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_u1 : rdW u1 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [rdW_of_mem_eq hu1m _, h72_m12]
    obtain ⟨u3, ru3, hu3pc, hu3m, hx5_u3, hu3r⟩ := step_mul_nat_ex (idx := 917) (rd := .x5)
      (by omega) hu2pc dec_917 (hx5_u2.trans h72_u1) ((hu2r .x18 (by decide)).trans h18_u1) (by decide)
    obtain ⟨u4, ru4, hu4pc, hu4m, hx10_u4, hu4r⟩ := step_add_nat_ex (idx := 918) (rd := .x10)
      (by omega) hu3pc dec_918 ((hu3r .x24 (by decide)).trans ((hu2r .x24 (by decide)).trans ((hu1r .x24 (by decide)).trans h24_m12))) hx5_u3 (by decide)
    obtain ⟨u5, ru5, hu5pc, hu5m, hx11_u5, hu5r⟩ := step_addi_nat_ex (idx := 919) (rd := .x11) (off := 0)
      (by omega) hu4pc dec_919 hx10_u4 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hu6pc, hu6m, hx6_u6, hu6r⟩ := step_addi_nat_ex (idx := 920) (rd := .x6) (off := 16 * (8 * FP_L_W))
      (by omega) hu5pc dec_920 ((hu5r .x22 (by decide)).trans ((hu4r .x22 (by decide)).trans ((hu3r .x22 (by decide)).trans ((hu2r .x22 (by decide)).trans ((hu1r .x22 (by decide)).trans h22_m12))))) (by decide) (by decide) (by decide)
    obtain ⟨u7, ru7, hu7pc, hu7m, hx12_u7, hu7r⟩ := step_addi_nat_ex (idx := 921) (rd := .x12) (off := 8 * FP_P_WORDS)
      (by omega) hu6pc dec_921 hx6_u6 (by decide) (by decide) (by decide)
    have h18_u7 : u7.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := by
      calc u7.getReg .x18 = u6.getReg .x18 := hu7r .x18 (by decide)
        _ = u5.getReg .x18 := hu6r .x18 (by decide)
        _ = u4.getReg .x18 := hu5r .x18 (by decide)
        _ = u3.getReg .x18 := hu4r .x18 (by decide)
        _ = u2.getReg .x18 := hu3r .x18 (by decide)
        _ = u1.getReg .x18 := hu2r .x18 (by decide)
        _ = BitVec.ofNat 64 (8 * FP_L_W) := h18_u1
    obtain ⟨u8, ru8, hu8pc, hu8m, hx18_u8, hu8r⟩ := step_addi_nat_ex (idx := 922) (rd := .x18) (a := 8 * FP_L_W) (off := 0)
      (by omega) hu7pc dec_922 h18_u7 (by decide) (by decide) (by decide)
    obtain ⟨u9, ru9, hu9pc, hu9m, hx18_u9, hu9r⟩ := step_addi_nat_ex (idx := 923) (rd := .x18) (a := 8 * FP_L_W) (off := 0)
      (by omega) hu8pc dec_923 (by simpa using hx18_u8) (by decide) (by decide) (by decide)
    obtain ⟨u10, ru10, hu10pc, hu10m, hx13_u10, hu10r⟩ := step_addi_nat_ex (idx := 924) (rd := .x13) (a := 0) (off := FP_L_W)
      (by omega) hu9pc dec_924 (getReg_x0 _) (by decide) (by decide) (by decide)
    have h13_u10 : u10.getReg .x13 = BitVec.ofNat 64 FP_L_W := by simpa using hx13_u10
    obtain ⟨u11, ru11, hu11pc, hu11m, hx1_u11, hu11r⟩ := step_jal_ex (regions := regions) (s := u10)
      (idx := 925) (target := 151) (rd := .x1) (by omega) hu10pc dec_925
      (pc_jal_bwd (idx := 925) (off := 2094056) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have h10_u11 : u11.getReg .x10 = BitVec.ofNat 64 (lay.rAddr j) := by
      have h := (hu11r .x10 (by decide)).trans ((hu10r .x10 (by decide)).trans ((hu9r .x10 (by decide)).trans ((hu8r .x10 (by decide)).trans ((hu7r .x10 (by decide)).trans ((hu6r .x10 (by decide)).trans ((hu5r .x10 (by decide)).trans hx10_u4))))))
      simpa [FPLayout.rAddr, FP_L_W] using h
    have h11_u11 : u11.getReg .x11 = BitVec.ofNat 64 (lay.rAddr j) := by
      have h := (hu11r .x11 (by decide)).trans ((hu10r .x11 (by decide)).trans ((hu9r .x11 (by decide)).trans ((hu8r .x11 (by decide)).trans ((hu7r .x11 (by decide)).trans ((hu6r .x11 (by decide)).trans hx11_u5)))))
      simpa [FPLayout.rAddr, FP_L_W] using h
    have h12_u11 : u11.getReg .x12 = BitVec.ofNat 64 (lay.slot 16 + 8 * FP_P_WORDS) := by
      have h := (hu11r .x12 (by decide)).trans ((hu10r .x12 (by decide)).trans ((hu9r .x12 (by decide)).trans ((hu8r .x12 (by decide)).trans hx12_u7)))
      simpa [FPLayout.slot, FP_L_W, FP_P_WORDS] using h
    have hshift_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
      (htg_chol_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by decide)).toRead
    have hrj_ge : lay.rBase ≤ lay.rAddr j := by simp only [FPLayout.rAddr]; omega
    obtain ⟨u12, ru12, hu12pc, hu12reg, hu12mem, hsub12⟩ := run_bi_sub (regions := regions) (s := u11)
      (dst := lay.rAddr j) (pa := lay.rAddr j) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 926)
      hrj_ok hrj_ok.toRead hshift_ok (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega)))
      (by decide) (by omega) hu11pc hx1_u11 h10_u11 h11_u11 h12_u11 ((hu11r .x13 (by decide)).trans h13_u10)
    have hregsu11 : FPRegs lay u11 := by
      refine FPRegs.of_sregs (fun r hr => ?_) hregsm
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      rcases hne with ⟨n1, n5, n6, n7, n10, n11, n12, n13⟩
      by_cases hr18 : r = .x18
      · subst hr18
        have h : u11.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) := by
          calc u11.getReg .x18 = u10.getReg .x18 := hu11r .x18 n1
            _ = u9.getReg .x18 := hu10r .x18 n13
            _ = BitVec.ofNat 64 (8 * FP_L_W) := by simpa [FP_L_W] using hx18_u9
        exact h.trans hregsm.hx18.symm
      · have hu_chain : u11.getReg r = u1.getReg r :=
          ((((((((hu11r r n1).trans (hu10r r n13)).trans (hu9r r hr18)).trans (hu8r r hr18)).trans (hu7r r n12)).trans (hu6r r n6)).trans (hu5r r n11)).trans (hu4r r n10)).trans ((hu3r r n5).trans (hu2r r n5))
        have h1 : u1.getReg r = m12.getReg r := hu1r r hr18
        have h2 : m12.getReg r = m11.getReg r := hm12reg r (by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])
        have h3 : m11.getReg r = m1.getReg r :=
          ((((((((hm11r r n1).trans (hm10r r hr18)).trans (hm9r r n12)).trans (hm8r r n5)).trans (hm7r r n5)).trans (hm6r r n10)).trans (hm5r r n11)).trans (hm4r r n13)).trans ((hm3r r n13).trans (hm2r r n11))
        have h4 : m1.getReg r = sm.getReg r := hm1r r n10
        exact hu_chain.trans (h1.trans (h2.trans (h3.trans h4)))
    have hregsu12 : FPRegs lay u12 := FPRegs.of_leaf hu12reg hregsu11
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
      (idx := 926) (addr := lay.sb + 80) (by omega) hu12pc dec_926
      (by rw [hregsu12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨v2, rv2, hv2pc, hv2m, hx5_v2, hv2r⟩ := step_addi_nat_ex (idx := 927) (rd := .x5) (off := 1)
      (by omega) hv1pc dec_927 (hx5_v1.trans h80_u12) (by decide) (by decide) (by decide)
    obtain ⟨v3, rv3, hv3pc, hv3m_wr, hv3m_fr, hv3r⟩ := step_sd_ex (regions := regions) (s := v2)
      (idx := 928) (addr := lay.sb + 80) (by omega) hv2pc dec_928
      (by rw [(hv2r .x21 (by decide)).trans ((hv1r .x21 (by decide)).trans hregsu12.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨v4, rv4, hv4pc, hv4m, hv4r⟩ := step_j_ex (regions := regions) (s := v3)
      (idx := 929) (target := 878) (by omega) hv3pc dec_929
      (pc_jal_bwd (idx := 929) (off := 2096948) (target := 878) (by decide) (by decide) (by omega) (by omega))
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
      have hprod_val : getS m12 (lay.slot 16) (2 * FP_L_CHOLM) = (if j < i then MU j l else MU_prev l) * R_prev l := by
        have hrl_m11_W : getS m11 (lay.rAddr l) FP_L_W = R_prev l := by
          rw [getS_of_mem_eq hm11_sm _ _,
              hmemm.getS_eq hrl_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega),
              getS_of_mem_eq hm4_s _ _, hR_mem l hl_lt_j]
        have hrl_m11 : getS m11 (lay.rAddr l) FP_L_CHOLM = R_prev l := by
          have htr := getS_trunc_eq (s := m11) (s' := m11) (dst := lay.rAddr l) (src := lay.rAddr l)
            (Ls := FP_L_W) (Ld := FP_L_CHOLM) hLC_pos hLC_le_W (fun _ _ => rfl)
            (by rw [hrl_m11_W]; exact (hR_fit l hl_lt_j).1)
            (by rw [hrl_m11_W]; exact (hR_fit l hl_lt_j).2)
          exact htr.trans hrl_m11_W
        rw [hmul12, getS_of_mem_eq hm11_sm _ _, hse_val, hrl_m11]
      have hq_val : getS u11 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W =
          ((if j < i then MU j l else MU_prev l) * R_prev l) / ((2 : Int) ^ FP_P) := by
        have hfl := getS_floor_div_pow2_eq (s := u11) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_CHOLM) (by omega)
        have hprod_u11 : getS u11 (lay.slot 16) (2 * FP_L_CHOLM) = (if j < i then MU j l else MU_prev l) * R_prev l := by
          rw [getS_of_mem_eq hu11_m12 _ _, hprod_val]
        rw [hprod_u11] at hfl
        have hfit := hterm_fit l hl_lt_j
        have htr := getS_trunc_eq (s := u11) (s' := u11) (dst := lay.slot 16 + 8 * FP_P_WORDS)
          (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_CHOLM - FP_P_WORDS) (Ld := FP_L_W)
          hLW_pos (by decide) (fun _ _ => rfl) (by rw [hfl]; exact hfit.1) (by rw [hfl]; exact hfit.2)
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
      have hfit_nextC := hpart_fit (l + 1) (by omega)
      have hfit_next : -(2 ^ (64 * FP_L_W - 1) : Int) ≤
            g_ij * (2 : Int) ^ FP_P -
              ∑ t ∈ Finset.range (l + 1), ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P) ∧
          g_ij * (2 : Int) ^ FP_P -
              ∑ t ∈ Finset.range (l + 1), ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P) <
            2 ^ (64 * FP_L_W - 1) := by
        have hle : (2 : Int) ^ (64 * FP_L_CHOLM - 1) ≤ (2 : Int) ^ (64 * FP_L_W - 1) := by
          rw [show 64 * FP_L_CHOLM - 1 = 447 by decide, show 64 * FP_L_W - 1 = 511 by decide]
          exact pow_le_pow_right₀ (by decide : (1 : Int) ≤ 2) (by decide : 447 ≤ 511)
        exact ⟨le_trans hle hfit_nextC.1, lt_of_lt_of_le hfit_nextC.2 hle⟩
      have hdiff_eq : getS u11 (lay.rAddr j) FP_L_W - getS u11 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W =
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
        rw [hmem_step.getS_eq (lay.muAddr_ok hj_lt_k ht).lt_pow64 (fun w hw h => not_fpCholLoopMod_muAddr lay (by omega) (by omega) hw (fpCholInnerMod_to_loop lay hj_lt_k h))]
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

/-- Integer floor division uniqueness from `0 < d` and `d * q ≤ a < d * (q + 1)`. -/
private theorem int_ediv_eq_of_bounds {a d q : Int} (hd : 0 < d) (hlo : d * q ≤ a) (hhi : a < d * (q + 1)) :
    q = a / d := by
  have hdiv := Int.mul_ediv_add_emod a d
  have hmn := Int.emod_nonneg a hd.ne'
  have hml := Int.emod_lt_of_pos a hd
  nlinarith

private abbrev FPCholSToLMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  FPGramMod lay a ∨ a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
    InRange a lay.tb (lay.slot 18) ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)

private abbrev FPCholLToN4Mod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 56 ∨ a = lay.sb + 72 ∨ a = lay.sb + 248 ∨
    SdivHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)

private theorem not_fpCholLToN4_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (ht : t < k) (hw : w < FP_L_W) :
    ¬FPCholLToN4Mod lay j (lay.rAddr t + 8 * w) := by
  intro h
  have h1 : (t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ ht
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholLToN4Mod, SdivHdr, InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase,
    FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholSToL_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (htj : t < j) (hw : w < FP_L_W) :
    ¬FPCholSToLMod lay j (lay.rAddr t + 8 * w) := by
  intro h
  have h1 : (t + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ htj
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholSToLMod, FPGramMod, FPGramLoopMod, MulsHdr, InRange, FPLayout.slot,
    FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h
  · rcases h with h|h
    · omega
    · rcases h with h|h|h|h|h|h
      · omega
      · omega
      · omega
      · rcases h with h|h|h|h <;> omega
      · omega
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
  simp only [FPCholLToN4Mod, SdivHdr, InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h <;> omega
  · omega
  · omega

private theorem not_fpCholSToL_muRowAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t w : Nat} (hj : j < k) (hw : w < FP_L_W) :
    ¬FPCholSToLMod lay j (lay.muRowAddr t + 8 * w) := by
  intro h
  have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
  rw [Nat.add_mul, one_mul] at h1
  simp only [FPCholSToLMod, FPGramMod, FPGramLoopMod, MulsHdr, InRange, FPLayout.slot,
    FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h
  · rcases h with h|h
    · omega
    · rcases h with h|h|h|h|h|h
      · omega
      · omega
      · omega
      · rcases h with h|h|h|h <;> omega
      · omega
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
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1))
    (hgram_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1))
    (hD_fit : ∀ j < i, 0 < D j ∧ -(2 ^ (64 * FP_L_DIV - 1) : Int) ≤ D j ∧ D j < 2 ^ (64 * FP_L_DIV - 1))
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_CHOLM - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_DIV) - 1) : Int) + 1 < fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P)
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_CHOLM - 1)) :
    ∀ (rem j : Nat) (s : State),
      j + rem = i + mode →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_j) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 88) = BitVec.ofNat 64 mode →
      (∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ a < i, getS s (lay.dAddr a) FP_L_W = D a) →
      (∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ t < j, getS s (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) →
      (∀ t < min j i, getS s (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) →
      ∃ sf : State, GuardedRunsLe regions s sf (cyFCJSum k j rem) (cyFCJSum k j rem) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPCholLoopMod lay) ∧
        (∀ t < i + mode, getS sf (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) ∧
        (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hs88r := hhdr.toRead.word (show 11 < 32 by decide)
  have hLW_pos : 0 < FP_L_W := by decide
  have hLC_le_W : FP_L_CHOLM ≤ FP_L_W := by decide
  have hPW_pos : 0 < FP_P_WORDS := by decide
  have hPW_lt_W : FP_P_WORDS < FP_L_W := by decide
  have him_lt63 : i + mode < 2 ^ 63 := by
    have : i + mode ≤ FP_N := by rcases hmode with rfl | rfl <;> omega
    exact lt_of_le_of_lt this (by decide)
  have hi_lt63 : i < 2 ^ 63 := by omega
  have hta_ok : BufOk regions (lay.slot 0) (2 * FP_L_W) true := lay.slot_ok (idx := 0) (w := 2) (by decide)
  have htq_ok : BufOk regions (lay.slot 4) (2 * FP_L_W) true := lay.slot_ok (idx := 4) (w := 2) (by decide)
  have hrr_ok : BufOk regions (lay.slot 6) (FP_L_W + 1) true :=
    (lay.slot_ok (idx := 6) (w := 3) (by decide)).sub (off := 0) (n := FP_L_W + 1) (by omega)
  have hsc_ok : BufOk regions (lay.slot 11) (2 * FP_L_W) true := lay.slot_ok (idx := 11) (w := 2) (by decide)
  have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := lay.slot_ok (idx := 15) (w := 1) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro j s hjim hpc hregs h64 h72 h88 _ _ _ hR_mem hMUr_mem
    -- 853..857: LD j, LD i, LD mode, ADD, BGE taken -> 965
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 853) (addr := lay.sb + 72) (by omega) hpc dec_853
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 854) (addr := lay.sb + 64) (by omega) hpc1 dec_854
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 855) (addr := lay.sb + 88) (by omega) hpc2 dec_855
      (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
        show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 856) (rd := .x6)
      (by omega) hpc3 dec_856
      ((hr3 .x6 (by decide)).trans (hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)))
      (hx7_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1) _]; exact h88)) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 857) (target := 965) (by omega) hpc4 dec_857
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h72))),
          hx6_4, bv64_bge_true_of_ge (i := j) (L := i + mode) (by omega) (by omega), hpc4]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s4.setPC) (pc_branch_fwd (idx := 857) (off := 432) (target := 965) (by decide) (by omega)))
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hregs5 : FPRegs lay s5 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 r).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.2).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))) hregs
    have hrun := ((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
    refine ⟨s5, hrun.mono (by unfold cyFCJSum; omega) (by unfold cyFCJSum; omega), hpc5, hregs5, MemExcept.of_mem_eq hm5_s _,
      fun t ht => by rw [getS_of_mem_eq hm5_s _ _]; exact hR_mem t (by omega),
      fun t ht => by rw [getS_of_mem_eq hm5_s _ _]; exact hMUr_mem t (by omega)⟩
  | succ rem ih =>
    intro j s hjim hpc hregs h64 h72 h88 hB_mem hD_mem hMU_mem hR_mem hMUr_mem
    have hj_lt_im : j < i + mode := by omega
    have hj_le_i : j ≤ i := by rcases hmode with rfl | rfl <;> omega
    have hj_lt_k : j < k := by omega
    have hrj_ok := lay.rAddr_ok hj_lt_k
    -- 853..860: loop check (not taken) + JAL fp_gram_dot(i, j)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 853) (addr := lay.sb + 72) (by omega) hpc dec_853
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 854) (addr := lay.sb + 64) (by omega) hpc1 dec_854
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 855) (addr := lay.sb + 88) (by omega) hpc2 dec_855
      (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
        show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
      hs88r.1 hs88r.2.1 hs88r.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 856) (rd := .x6)
      (by omega) hpc3 dec_856
      ((hr3 .x6 (by decide)).trans (hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)))
      (hx7_3.trans (by rw [rdW_of_mem_eq (hm2.trans hm1) _]; exact h88)) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_br_ex (regions := regions) (s := s4)
      (idx := 857) (target := 858) (by omega) hpc4 dec_857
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
      (idx := 858) (addr := lay.sb + 64) (by omega) hpc5 dec_858
      (by rw [hregs5.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
      (idx := 859) (addr := lay.sb + 72) (by omega) hpc6 dec_859
      (by rw [(hr6 .x21 (by decide)).trans hregs5.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
      (idx := 860) (target := 792) (rd := .x1) (by omega) hpc7 dec_860
      (pc_jal_bwd (idx := 860) (off := 2096880) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans hm5_s))
    have hregs8 : FPRegs lay s8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
    obtain ⟨s9, r9, hpc9, hregs9, hmem9, hgram9⟩ := run_fp_gram_dot lay B (ra := i) (rb := j) (ret := 861)
      hi hj_lt_k (by omega) hBmax_nn hB_bnd hsum_fit hpc8 hx1_8
      ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans (hx10_6.trans (by rw [rdW_of_mem_eq hm5_s _]; exact h64))))
      ((hr8 .x11 (by decide)).trans (hx11_7.trans (by rw [rdW_of_mem_eq (hm6.trans hm5_s) _]; exact h72)))
      hregs8 (fun r c hr hc => by rw [getS_of_mem_eq hm8_s _ _]; exact hB_mem r c hr hc)
    have hnot_gram_72 : ¬FPGramMod lay (lay.sb + 72) := by
      intro h; simp only [FPGramMod, FPGramLoopMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
      rcases h with h|h
      · omega
      · rcases h with h|h|h|h|h|h
        · omega
        · omega
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega
    have h72_9 : rdW s9 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem9 (lay.sb + 72) (by omega) hnot_gram_72, rdW_of_mem_eq hm8_s _, h72]
    -- 861..865: bi_zero(rAddr j, FP_P_WORDS)
    obtain ⟨z1, rz1, hz1pc, hz1m, hx5_z1, hz1r⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 861) (addr := lay.sb + 72) (by omega) hpc9 dec_861
      (by rw [hregs9.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨z2, rz2, hz2pc, hz2m, hx5_z2, hz2r⟩ := step_mul_nat_ex (idx := 862) (rd := .x5)
      (by omega) hz1pc dec_862 (hx5_z1.trans h72_9) ((hz1r .x18 (by decide)).trans hregs9.hx18) (by decide)
    obtain ⟨z3, rz3, hz3pc, hz3m, hx10_z3, hz3r⟩ := step_add_nat_ex (idx := 863) (rd := .x10)
      (by omega) hz2pc dec_863 ((hz2r .x24 (by decide)).trans ((hz1r .x24 (by decide)).trans hregs9.hx24)) hx5_z2 (by decide)
    obtain ⟨z4, rz4, hz4pc, hz4m, hx11_z4, hz4r⟩ := step_li_nat_ex (idx := 864) (rd := .x11) (rd_nat := FP_P_WORDS)
      (by omega) hz3pc dec_864 (by decide) (by decide) (by decide)
    obtain ⟨z5, rz5, hz5pc, hz5m, hx1_z5, hz5r⟩ := step_jal_ex (regions := regions) (s := z4)
      (idx := 865) (target := 91) (rd := .x1) (by omega) hz4pc dec_865
      (pc_jal_bwd (idx := 865) (off := 2094056) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hrj_lo_ok : BufOk regions (lay.rAddr j) FP_P_WORDS true := hrj_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
    obtain ⟨z6, rz6, hz6pc, hz6reg, hz6mem, hzero6⟩ := run_bi_zero (regions := regions) (s := z5)
      (dst := lay.rAddr j) (L := FP_P_WORDS) (ret := 866) hrj_lo_ok (by decide) (by omega) hz5pc hx1_z5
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
      (idx := 866) (addr := lay.sb + 72) (by omega) hz6pc dec_866
      (by rw [hregsz6.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨c2, rc2, hc2pc, hc2m, hx5_c2, hc2r⟩ := step_mul_nat_ex (idx := 867) (rd := .x5)
      (by omega) hc1pc dec_867 (hx5_c1.trans h72_z6) ((hc1r .x18 (by decide)).trans hregsz6.hx18) (by decide)
    obtain ⟨c3, rc3, hc3pc, hc3m, hx5_c3, hc3r⟩ := step_add_nat_ex (idx := 868) (rd := .x5)
      (by omega) hc2pc dec_868 ((hc2r .x24 (by decide)).trans ((hc1r .x24 (by decide)).trans hregsz6.hx24)) hx5_c2 (by decide)
    obtain ⟨c4, rc4, hc4pc, hc4m, hx6_c4, hc4r⟩ := step_li_nat_ex (idx := 869) (rd := .x6) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hc3pc dec_869 (by decide) (by decide) (by decide)
    obtain ⟨c5, rc5, hc5pc, hc5m, hx10_c5, hc5r⟩ := step_add_nat_ex (idx := 870) (rd := .x10)
      (by omega) hc4pc dec_870 ((hc4r .x5 (by decide)).trans hx5_c3) hx6_c4 (by decide)
    obtain ⟨c6, rc6, hc6pc, hc6m, hx11_c6, hc6r⟩ := step_li_nat_ex (idx := 871) (rd := .x11) (rd_nat := 15)
      (by omega) hc5pc dec_871 (by decide) (by decide) (by decide)
    obtain ⟨c7, rc7, hc7pc, hc7m, hx11_c7, hc7r⟩ := step_mul_nat_ex (idx := 872) (rd := .x11)
      (by omega) hc6pc dec_872 hx11_c6
      ((hc6r .x18 (by decide)).trans ((hc5r .x18 (by decide)).trans ((hc4r .x18 (by decide)).trans ((hc3r .x18 (by decide)).trans ((hc2r .x18 (by decide)).trans ((hc1r .x18 (by decide)).trans hregsz6.hx18)))))) (by decide)
    obtain ⟨c8, rc8, hc8pc, hc8m, hx11_c8, hc8r⟩ := step_add_nat_ex (idx := 873) (rd := .x11)
      (by omega) hc7pc dec_873
      ((hc7r .x22 (by decide)).trans ((hc6r .x22 (by decide)).trans ((hc5r .x22 (by decide)).trans ((hc4r .x22 (by decide)).trans ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22 (by decide)).trans hregsz6.hx22)))))))
      hx11_c7 (by decide)
    obtain ⟨c9, rc9, hc9pc, hc9m, hx12_c9, hc9r⟩ := step_li_nat_ex (idx := 874) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hc8pc dec_874 (by decide) (by decide) (by decide)
    obtain ⟨c10, rc10, hc10pc, hc10m, hx1_c10, hc10r⟩ := step_jal_ex (regions := regions) (s := c9)
      (idx := 875) (target := 99) (rd := .x1) (by omega) hc9pc dec_875
      (pc_jal_bwd (idx := 875) (off := 2094048) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hrj_hi_ok : BufOk regions (lay.rAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hrj_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
    have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false :=
      (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
    obtain ⟨c11, rc11, hc11pc, hc11reg, hc11mem, hcp11⟩ := run_bi_copy (regions := regions) (s := c10)
      (dst := lay.rAddr j + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 876)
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
    obtain ⟨c12, rc12, hc12pc, hc12m, hx5_c12, hc12r⟩ := step_li_nat_ex (idx := 876) (rd := .x5) (rd_nat := 0)
      (by omega) hc11pc dec_876 (by decide) (by decide) (by decide)
    obtain ⟨c13, rc13, hc13pc, hc13wr, hc13fr, hc13r⟩ := step_sd_ex (regions := regions) (s := c12)
      (idx := 877) (addr := lay.sb + 80) (by omega) hc12pc dec_877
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
      have hsf_c10 : getS c10 (lay.slot 15) FP_L_W = gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩ := by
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
      · exact Or.inl h
      · right; right; right; left; exact h
      · right; right; right; right; right; right; right
        simp only [InRange, FPLayout.rAddr, FPLayout.muBase, FPLayout.muRowBase] at h ⊢
        have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj_lt_k
        rw [Nat.add_mul, one_mul] at h1; omega
    -- Run inner loop fc_l (`878..930`)!
    have hRfit_l : ∀ t < j,
        -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ fpCholR B MU D i FP_P hi t ∧
          fpCholR B MU D i FP_P hi t < 2 ^ (64 * FP_L_CHOLM - 1) := by
      intro t ht
      have hb := hpart_fit t (by omega) t le_rfl
      dsimp only at hb
      have heq := fpCholR_eq B MU D i FP_P hi (j := t) (by omega)
      rw [← heq] at hb
      exact hb
    have hMUfit_l : ∀ t < j,
        -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ fpCholMU B MU D i FP_P hi t ∧
          fpCholMU B MU D i FP_P hi t < 2 ^ (64 * FP_L_CHOLM - 1) := fun t ht => hMU_fit t (by omega)
    obtain ⟨l_st, rl_st, hpc_l, hregs_l, hmem_l, hrj_val⟩ :=
      run_fc_l_loop lay (fpCholR B MU D i FP_P hi) (fpCholMU B MU D i FP_P hi) MU hi hj_le_i
        (gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩) hRfit_l hMUfit_l (hpart_fit j hj_lt_im) (hterm_fit j hj_lt_im)
        j 0 c13 (by omega) hc13pc hregsc13
        (by rw [hmem_pre_l (lay.sb + 64) (by omega) (fun h => not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inl rfl))) (hpre_l_to_loop _ h)), h64])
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
          rw [hmem_pre_l.getS_eq (lay.muAddr_ok hj_lt_k ht).lt_pow64 (fun w hw h => not_fpCholLoopMod_muAddr lay (by omega) (by omega) hw (hpre_l_to_loop _ h))]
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
        InRange a lay.tb (lay.slot 18) ∨ InRange a (lay.rAddr j) (lay.rAddr j + 8 * FP_L_W)) :=
      (hmem_pre_l.mono fun a h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inr h)))).trans
        (hmem_l.mono fun a h => by rcases h with h|h|h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h))))
    have h72_l : rdW l_st (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem_s_l (lay.sb + 72) (by omega) (by
        intro h; rcases h with h|h|h|h|h
        · exact hnot_gram_72 h
        · omega
        · simp only [MulsHdr, InRange] at h; rcases h with h|h|h|h <;> omega
        · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hrj_ge; omega), h72]
    have h64_l : rdW l_st (lay.sb + 64) = BitVec.ofNat 64 i := by
      rw [hmem_s_l (lay.sb + 64) (by omega) (fun h => not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inl rfl))) (by
        rcases h with h|h|h|h|h
        · exact Or.inl h
        · right; right; right; left; exact h
        · left; right; right; right; right; left; exact h
        · right; right; right; right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
        · exact hpre_l_to_loop _ (Or.inr (Or.inr h)))), h64]
    -- 930..961: if j < i compute MU_row[j] = floor(R_row[j] * 2^P / D[j]), else jump to fc_jnext (961)
    have hpost_div : ∃ d_st : State,
        GuardedRunsLe regions l_st d_st
          (45 + (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
            (175 + 170 * FP_L_DIV + 128 * FP_L_DIV * (76 + 40 * FP_L_DIV)) + (4 + 8 * FP_L_W))
          (45 + (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
            (175 + 170 * FP_L_DIV + 128 * FP_L_DIV * (76 + 40 * FP_L_DIV)) + (4 + 8 * FP_L_W)) ∧
        d_st.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_jnext) ∧
        FPRegs lay d_st ∧
        MemExcept l_st d_st (fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
          InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) ∧
        (j < i → getS d_st (lay.muRowAddr j) FP_L_W = fpCholMU B MU D i FP_P hi j) := by
      -- 930..931: LD x5=j, LD x6=i
      obtain ⟨d1, rd1, hd1pc, hd1m, hx5_d1, hd1r⟩ := step_ld_ex (regions := regions) (s := l_st)
        (idx := 930) (addr := lay.sb + 72) (by omega) hpc_l dec_930
        (by rw [hregs_l.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
        hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
      obtain ⟨d2, rd2, hd2pc, hd2m, hx6_d2, hd2r⟩ := step_ld_ex (regions := regions) (s := d1)
        (idx := 931) (addr := lay.sb + 64) (by omega) hd1pc dec_931
        (by rw [(hd1r .x21 (by decide)).trans hregs_l.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
      by_cases hlt : j < i
      · -- 932: BGE not taken
        obtain ⟨d3, rd3, hd3pc, hd3m, hd3r⟩ := step_br_ex (regions := regions) (s := d2)
          (idx := 932) (target := 933) (by omega) hd2pc dec_932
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
        -- 933..935: bi_zero(slot 0, FP_P_WORDS)
        obtain ⟨d4, rd4, hd4pc, hd4m, hx10_d4, hd4r⟩ := step_addi_nat_ex (idx := 933) (rd := .x10) (off := 0)
          (by omega) hd3pc dec_933 hregsd3.hx22 (by decide) (by decide) (by decide)
        obtain ⟨d5, rd5, hd5pc, hd5m, hx11_d5, hd5r⟩ := step_li_nat_ex (idx := 934) (rd := .x11) (rd_nat := FP_P_WORDS)
          (by omega) hd4pc dec_934 (by decide) (by decide) (by decide)
        obtain ⟨d6, rd6, hd6pc, hd6m, hx1_d6, hd6r⟩ := step_jal_ex (regions := regions) (s := d5)
          (idx := 935) (target := 91) (rd := .x1) (by omega) hd5pc dec_935
          (pc_jal_bwd (idx := 935) (off := 2093776) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hta_lo_ok : BufOk regions (lay.slot 0) FP_P_WORDS true := hta_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
        obtain ⟨d7, rd7, hd7pc, hd7reg, hd7mem, hzero7⟩ := run_bi_zero (regions := regions) (s := d6)
          (dst := lay.slot 0) (L := FP_P_WORDS) (ret := 936) hta_lo_ok (by decide) (by omega) hd6pc hx1_d6
          ((hd6r .x10 (by decide)).trans ((hd5r .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_d4)))
          ((hd6r .x11 (by decide)).trans hx11_d5)
        have hregsd7 : FPRegs lay d7 :=
          FPRegs.of_leaf hd7reg (FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hd6r r hne.2.2).trans ((hd5r r hne.2.1).trans (hd4r r hne.1))) hregsd3)
        have hd6_l : d6.mem = l_st.mem := hd6m.trans (hd5m.trans (hd4m.trans hd3_l))
        have h72_d7 : rdW d7 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hd7mem.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
              rdW_of_mem_eq hd6_l _, h72_l]
        -- 936..944: bi_sext(slot 0 + 8*FP_P_WORDS, rAddr j, FP_L_W, 2*FP_L_W - FP_P_WORDS)
        obtain ⟨e1, re1, he1pc, he1m, hx6_e1, he1r⟩ := step_addi_nat_ex (idx := 936) (rd := .x6) (off := 0)
          (by omega) hd7pc dec_936 hregsd7.hx22 (by decide) (by decide) (by decide)
        obtain ⟨e2, re2, he2pc, he2m, hx7_e2, he2r⟩ := step_li_nat_ex (idx := 937) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
          (by omega) he1pc dec_937 (by decide) (by decide) (by decide)
        obtain ⟨e3, re3, he3pc, he3m, hx10_e3, he3r⟩ := step_add_nat_ex (idx := 938) (rd := .x10)
          (by omega) he2pc dec_938 ((he2r .x6 (by decide)).trans (by simpa using hx6_e1)) hx7_e2 (by decide)
        obtain ⟨e4, re4, he4pc, he4m, hx5_e4, he4r⟩ := step_ld_ex (regions := regions) (s := e3)
          (idx := 939) (addr := lay.sb + 72) (by omega) he3pc dec_939
          (by rw [(he3r .x21 (by decide)).trans ((he2r .x21 (by decide)).trans ((he1r .x21 (by decide)).trans hregsd7.hx21)),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨e5, re5, he5pc, he5m, hx5_e5, he5r⟩ := step_mul_nat_ex (idx := 940) (rd := .x5)
          (by omega) he4pc dec_940
          (hx5_e4.trans (by rw [rdW_of_mem_eq (he3m.trans (he2m.trans he1m)) _]; exact h72_d7))
          ((he4r .x18 (by decide)).trans ((he3r .x18 (by decide)).trans ((he2r .x18 (by decide)).trans ((he1r .x18 (by decide)).trans hregsd7.hx18)))) (by decide)
        obtain ⟨e6, re6, he6pc, he6m, hx11_e6, he6r⟩ := step_add_nat_ex (idx := 941) (rd := .x11)
          (by omega) he5pc dec_941
          ((he5r .x24 (by decide)).trans ((he4r .x24 (by decide)).trans ((he3r .x24 (by decide)).trans ((he2r .x24 (by decide)).trans ((he1r .x24 (by decide)).trans hregsd7.hx24)))))
          hx5_e5 (by decide)
        obtain ⟨e7, re7, he7pc, he7m, hx12_e7, he7r⟩ := step_addi_nat_ex (idx := 942) (rd := .x12) (off := 0)
          (by omega) he6pc dec_942
          ((he6r .x9 (by decide)).trans ((he5r .x9 (by decide)).trans ((he4r .x9 (by decide)).trans ((he3r .x9 (by decide)).trans ((he2r .x9 (by decide)).trans ((he1r .x9 (by decide)).trans hregsd7.hx9))))))
          (by decide) (by decide) (by decide)
        obtain ⟨e8, re8, he8pc, he8m, hx13_e8, he8r⟩ := step_li_nat_ex (idx := 943) (rd := .x13) (rd_nat := 2 * FP_L_W - FP_P_WORDS)
          (by omega) he7pc dec_943 (by decide) (by decide) (by decide)
        obtain ⟨e9, re9, he9pc, he9m, hx1_e9, he9r⟩ := step_jal_ex (regions := regions) (s := e8)
          (idx := 944) (target := 773) (rd := .x1) (by omega) he8pc dec_944
          (pc_jal_bwd (idx := 944) (off := 2096468) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hta_hi_ok : BufOk regions (lay.slot 0 + 8 * FP_P_WORDS) (2 * FP_L_W - FP_P_WORDS) true :=
          hta_ok.sub (off := FP_P_WORDS) (n := 2 * FP_L_W - FP_P_WORDS) (by omega)
        obtain ⟨e10, re10, he10pc, he10reg, he10mem, _, hsext10, _⟩ := run_bi_sext (regions := regions) (s := e9)
          (dst := lay.slot 0 + 8 * FP_P_WORDS) (src := lay.rAddr j) (Ls := FP_L_W) (Ld := 2 * FP_L_W - FP_P_WORDS) (ret := 945)
          hta_hi_ok hrj_ok.toRead
          (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega)))
          hLW_pos (by omega) (by decide) (by decide) (by omega) he9pc hx1_e9
          ((he9r .x10 (by decide)).trans ((he8r .x10 (by decide)).trans ((he7r .x10 (by decide)).trans ((he6r .x10 (by decide)).trans ((he5r .x10 (by decide)).trans ((he4r .x10 (by decide)).trans (by simpa [FPLayout.slot] using hx10_e3)))))))
          ((he9r .x11 (by decide)).trans ((he8r .x11 (by decide)).trans ((he7r .x11 (by decide)).trans hx11_e6)))
          ((he9r .x12 (by decide)).trans ((he8r .x12 (by decide)).trans (by simpa using hx12_e7)))
          ((he9r .x13 (by decide)).trans hx13_e8)
        have hregse10 : FPRegs lay e10 :=
          FPRegs.of_leaf he10reg (FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x5 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (he9r r hne.2.2.2.2.2.2.2).trans ((he8r r hne.2.2.2.2.2.2.1).trans ((he7r r hne.2.2.2.2.2.1).trans ((he6r r hne.2.2.2.2.1).trans ((he5r r hne.2.2.2.1).trans ((he4r r hne.2.2.2.1).trans ((he3r r hne.2.2.1).trans ((he2r r hne.2.1).trans (he1r r hne.1))))))))) hregsd7)
        have he9_d7 : e9.mem = d7.mem := he9m.trans (he8m.trans (he7m.trans (he6m.trans (he5m.trans (he4m.trans (he3m.trans (he2m.trans he1m)))))))
        have hta_val : getS e10 (lay.slot 0) (2 * FP_L_DIV) = fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          have hlo : getU e10 (lay.slot 0) FP_P_WORDS = 0 := by
            rw [he10mem.getU_eq (by have := hta_ok.lt_pow64; omega) (by omega), getU_of_mem_eq he9_d7 _ _, hzero7]
          have hhi20 : getS e10 (lay.slot 0 + 8 * FP_P_WORDS) (2 * FP_L_W - FP_P_WORDS) = fpCholR B MU D i FP_P hi j := by
            rw [hsext10 (by omega), getS_of_mem_eq he9_d7 _ _,
                hd7mem.getS_eq hrj_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega),
                getS_of_mem_eq hd6_l _ _, hrj_exact]
          have hR_bnd : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholR B MU D i FP_P hi j ∧
              fpCholR B MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1) := by
            have hb := getS_bounds l_st (lay.rAddr j) FP_L_W hLW_pos
            rwa [hrj_exact] at hb
          have hpow_le : (2 : Int) ^ (64 * FP_L_W - 1) ≤ (2 : Int) ^ (64 * (2 * FP_L_DIV - FP_P_WORDS) - 1) := by
            rw [show 64 * FP_L_W - 1 = 511 by decide, show 64 * (2 * FP_L_DIV - FP_P_WORDS) - 1 = 575 by decide]
            exact pow_le_pow_right₀ (by decide : (1 : Int) ≤ 2) (by decide : 511 ≤ 575)
          have hhi16 : getS e10 (lay.slot 0 + 8 * FP_P_WORDS) (2 * FP_L_DIV - FP_P_WORDS) = fpCholR B MU D i FP_P hi j := by
            have htr := getS_trunc_eq (s := e10) (s' := e10) (dst := lay.slot 0 + 8 * FP_P_WORDS) (src := lay.slot 0 + 8 * FP_P_WORDS)
              (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := 2 * FP_L_DIV - FP_P_WORDS)
              (by decide) (by decide) (fun _ _ => rfl)
              (by rw [hhi20]; exact le_trans (by omega) hR_bnd.1)
              (by rw [hhi20]; exact lt_of_lt_of_le hR_bnd.2 hpow_le)
            exact htr.trans hhi20
          rw [getS_mul_pow2_eq (by decide : FP_P_WORDS < 2 * FP_L_DIV) hlo, hhi16]; rfl
        have h72_e10 : rdW e10 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [he10mem.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
              rdW_of_mem_eq he9_d7 _, h72_d7]
        -- 945..952: bi_fdiv_pos(slot 2, slot 0, dAddr j) with L = FP_L_DIV
        obtain ⟨f1, rf1, hf1pc, hf1m, hx10_f1, hf1r⟩ := step_addi_nat_ex (idx := 945) (rd := .x10) (off := 2 * (8 * FP_L_W))
          (by omega) he10pc dec_945 hregse10.hx22 (by decide) (by decide) (by decide)
        obtain ⟨f2, rf2, hf2pc, hf2m, hx11_f2, hf2r⟩ := step_addi_nat_ex (idx := 946) (rd := .x11) (off := 0)
          (by omega) hf1pc dec_946 ((hf1r .x22 (by decide)).trans hregse10.hx22) (by decide) (by decide) (by decide)
        obtain ⟨f3, rf3, hf3pc, hf3m, hx5_f3, hf3r⟩ := step_ld_ex (regions := regions) (s := f2)
          (idx := 947) (addr := lay.sb + 72) (by omega) hf2pc dec_947
          (by rw [(hf2r .x21 (by decide)).trans ((hf1r .x21 (by decide)).trans hregse10.hx21),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨f4, rf4, hf4pc, hf4m, hx5_f4, hf4r⟩ := step_mul_nat_ex (idx := 948) (rd := .x5)
          (by omega) hf3pc dec_948
          (hx5_f3.trans (by rw [rdW_of_mem_eq (hf2m.trans hf1m) _]; exact h72_e10))
          ((hf3r .x18 (by decide)).trans ((hf2r .x18 (by decide)).trans ((hf1r .x18 (by decide)).trans hregse10.hx18))) (by decide)
        obtain ⟨f5, rf5, hf5pc, hf5m, hx12_f5, hf5r⟩ := step_add_nat_ex (idx := 949) (rd := .x12)
          (by omega) hf4pc dec_949
          ((hf4r .x23 (by decide)).trans ((hf3r .x23 (by decide)).trans ((hf2r .x23 (by decide)).trans ((hf1r .x23 (by decide)).trans hregse10.hx23))))
          hx5_f4 (by decide)
        obtain ⟨f6, rf6, hf6pc, hf6m, hx9_f6, hf6r⟩ := step_li_nat_ex (idx := 950) (rd := .x9) (rd_nat := FP_L_DIV)
          (by omega) hf5pc dec_950 (by decide) (by decide) (by decide)
        obtain ⟨f7, rf7, hf7pc, hf7m, hx18_f7, hf7r⟩ := step_li_nat_ex (idx := 951) (rd := .x18) (rd_nat := 8 * FP_L_DIV)
          (by omega) hf6pc dec_951 (by decide) (by decide) (by decide)
        obtain ⟨f8, rf8, hf8pc, hf8m, hx1_f8, hf8r⟩ := step_jal_ex (regions := regions) (s := f7)
          (idx := 952) (target := 511) (rd := .x1) (by omega) hf7pc dec_952
          (pc_jal_bwd (idx := 952) (off := 2095388) (target := 511) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hf8_e10 : f8.mem = e10.mem := hf8m.trans (hf7m.trans (hf6m.trans (hf5m.trans (hf4m.trans (hf3m.trans (hf2m.trans hf1m))))))
        have hf8_cs : ∀ r, IsCalleeSaved r → r ≠ .x9 → r ≠ .x18 → r ≠ .x1 → f8.getReg r = e10.getReg r := fun r hr h9 h18 h1 => by
          have hnex : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x5 ∧ r ≠ .x12 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hf8r r h1).trans ((hf7r r h18).trans ((hf6r r h9).trans ((hf5r r hnex.2.2.2).trans
            ((hf4r r hnex.2.2.1).trans ((hf3r r hnex.2.2.1).trans ((hf2r r hnex.2.1).trans (hf1r r hnex.1)))))))
        have hx9_f8 : f8.getReg .x9 = BitVec.ofNat 64 FP_L_DIV :=
          (hf8r .x9 (by decide)).trans ((hf7r .x9 (by decide)).trans hx9_f6)
        have hx18_f8 : f8.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_DIV) :=
          (hf8r .x18 (by decide)).trans hx18_f7
        have hx10_f8 : f8.getReg .x10 = BitVec.ofNat 64 (lay.slot 2) := by
          have h := (hf8r .x10 (by decide)).trans ((hf7r .x10 (by decide)).trans ((hf6r .x10 (by decide)).trans ((hf5r .x10 (by decide)).trans ((hf4r .x10 (by decide)).trans ((hf3r .x10 (by decide)).trans ((hf2r .x10 (by decide)).trans hx10_f1))))))
          simpa [FPLayout.slot] using h
        have hx11_f8 : f8.getReg .x11 = BitVec.ofNat 64 (lay.slot 0) := by
          have h := (hf8r .x11 (by decide)).trans ((hf7r .x11 (by decide)).trans ((hf6r .x11 (by decide)).trans ((hf5r .x11 (by decide)).trans ((hf4r .x11 (by decide)).trans ((hf3r .x11 (by decide)).trans hx11_f2)))))
          simpa [FPLayout.slot] using h
        have hx12_f8 : f8.getReg .x12 = BitVec.ofNat 64 (lay.dAddr j) := by
          have h := (hf8r .x12 (by decide)).trans ((hf7r .x12 (by decide)).trans ((hf6r .x12 (by decide)).trans hx12_f5))
          simpa [FPLayout.dAddr] using h
        have hdj_ok := (lay.dAddr_ok hj_lt_k).toRead
        have hdj_ge : lay.dBase ≤ lay.dAddr j := by simp only [FPLayout.dAddr]; omega
        have hdj_val : getS f8 (lay.dAddr j) FP_L_W = D j := by
          rw [getS_of_mem_eq hf8_e10 _ _,
              he10mem.getS_eq hdj_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdj_ge ⊢; omega),
              getS_of_mem_eq he9_d7 _ _,
              hd7mem.getS_eq hdj_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdj_ge ⊢; omega),
              getS_of_mem_eq hd6_l _ _,
              hmem_s_l.getS_eq hdj_ok.lt_pow64 (fun w hw h => not_fpCholLoopMod_dAddr lay hj_lt_k hw (by
                rcases h with h|h|h|h|h
                · exact Or.inl h
                · right; right; right; left; exact h
                · left; right; right; right; right; left; exact h
                · right; right; right; right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
                · exact hpre_l_to_loop _ (Or.inr (Or.inr h)))),
              hD_mem j hlt]
        have hdj_13 : getS f8 (lay.dAddr j) FP_L_DIV = D j := by
          have hfitD := hD_fit j hlt
          have htr := getS_trunc_eq (s := f8) (s' := f8) (dst := lay.dAddr j) (src := lay.dAddr j)
            (Ls := FP_L_W) (Ld := FP_L_DIV) (by decide) (by decide) (fun _ _ => rfl)
            (by rw [hdj_val]; exact hfitD.2.1) (by rw [hdj_val]; exact hfitD.2.2)
          exact htr.trans hdj_val
        have hta_f8 : getS f8 (lay.slot 0) (2 * FP_L_DIV) = fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          rw [getS_of_mem_eq hf8_e10 _ _, hta_val]
        have hpqL : BufOk regions (lay.slot 2) (2 * FP_L_DIV) true :=
          (lay.slot_ok (idx := 2) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_DIV) (by decide)
        have hpaL : BufOk regions (lay.slot 0) (2 * FP_L_DIV) false :=
          ((lay.slot_ok (idx := 0) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_DIV) (by decide)).toRead
        have hpbL : BufOk regions (lay.dAddr j) FP_L_DIV false := hdj_ok.sub (off := 0) (n := FP_L_DIV) (by decide)
        have hrrL : BufOk regions (lay.tb + 6 * (8 * FP_L_DIV)) (FP_L_DIV + 1) true := by
          have hkl : 32 + 6 * FP_L_DIV + (FP_L_DIV + 1) ≤
              32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W := by
            have a1 : 0 ≤ k * k * FP_L_B := Nat.zero_le _
            have a2 : 0 ≤ k * FP_L_BTMP := Nat.zero_le _
            have a3 : 0 ≤ 3 * k * FP_L_W := Nat.zero_le _
            simp only [FP_L_DIV, FP_L_W, FP_L_B, FP_L_BTMP] at a1 a2 a3 ⊢
            omega
          have h := lay.hsb_ok.sub (off := 32 + 6 * FP_L_DIV) (n := FP_L_DIV + 1) hkl
          have he : lay.sb + 8 * (32 + 6 * FP_L_DIV) = lay.tb + 6 * (8 * FP_L_DIV) := by
            simp only [FPLayout.tb]; ring
          simpa [he] using h
        have hscL : BufOk regions (lay.tb + 11 * (8 * FP_L_DIV)) (2 * FP_L_DIV) true := by
          have hkl : 32 + 11 * FP_L_DIV + 2 * FP_L_DIV ≤
              32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W := by
            have a1 : 0 ≤ k * k * FP_L_B := Nat.zero_le _
            have a2 : 0 ≤ k * FP_L_BTMP := Nat.zero_le _
            have a3 : 0 ≤ 3 * k * FP_L_W := Nat.zero_le _
            simp only [FP_L_DIV, FP_L_W, FP_L_B, FP_L_BTMP] at a1 a2 a3 ⊢
            omega
          have h := lay.hsb_ok.sub (off := 32 + 11 * FP_L_DIV) (n := 2 * FP_L_DIV) hkl
          have he : lay.sb + 8 * (32 + 11 * FP_L_DIV) = lay.tb + 11 * (8 * FP_L_DIV) := by
            simp only [FPLayout.tb]; ring
          simpa [he] using h
        have hdB : lay.bBase ≤ lay.dAddr j := by
          have h1 : lay.bBase ≤ lay.btmpBase := by rw [FPLayout.btmpBase]; exact Nat.le_add_right _ _
          have h2 : lay.btmpBase ≤ lay.dBase := by rw [FPLayout.dBase]; exact Nat.le_add_right _ _
          have h3 : lay.dBase ≤ lay.dAddr j := by rw [FPLayout.dAddr]; exact Nat.le_add_right _ _
          exact h1.trans (h2.trans h3)
        have hd_tb : lay.tb + 21 * (8 * FP_L_W) ≤ lay.dAddr j := by
          simpa only [FPLayout.bBase] using hdB
        obtain ⟨f9, rf9, hf9pc, hf9reg, hf9mem, hdiv_lo, hdiv_hi⟩ := run_bi_fdiv_pos (regions := regions) (s := f8)
          (pq := lay.slot 2) (pa := lay.slot 0) (pb := lay.dAddr j) (L := FP_L_DIV) (sb := lay.sb) (tb := lay.tb) (ret := 953)
          hpqL hpaL hpbL hrrL hscL hhdr (by decide) (by decide) (by omega)
          (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_DIV]; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_DIV]; omega))
          (Or.inl (by have h := hd_tb; simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_DIV] at h ⊢; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_DIV]; omega))
          (Or.inl (by have h := hd_tb; simp only [FPLayout.tb, FP_L_W, FP_L_DIV] at h ⊢; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_DIV]; omega))
          (Or.inr (by simp only [FPLayout.tb, FP_L_W, FP_L_DIV]; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_L_DIV]; omega))
          (Or.inl (by have h := hd_tb; simp only [FPLayout.tb, FP_L_W, FP_L_DIV] at h ⊢; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
          (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
          (Or.inr (by have h := hd_tb; simp only [FPLayout.tb, FP_L_W] at h ⊢; omega))
          (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
          (by rw [hdj_13]; exact (hD_fit j hlt).1)
          (by rw [hta_f8]; exact hRmul_lo j hlt)
          hf8pc hx1_f8
          hx10_f8 hx11_f8 hx12_f8 hx9_f8 hx18_f8
          ((hf8_cs .x21 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregse10.hx21)
          ((hf8_cs .x22 (by simp [IsCalleeSaved]) (by decide) (by decide) (by decide)).trans hregse10.hx22)
        have hq_exact : getS f9 (lay.slot 2) FP_L_W = fpCholMU B MU D i FP_P hi j := by
          have hq26 : getS f9 (lay.slot 2) (2 * FP_L_DIV) = fpCholMU B MU D i FP_P hi j := by
            rw [hdj_13, hta_f8] at hdiv_lo hdiv_hi
            exact int_ediv_eq_of_bounds (hD_fit j hlt).1 hdiv_lo hdiv_hi
          have hfitC := hMU_fit j hlt
          have hfit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
              fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1) := by
            have hle : (2 : Int) ^ (64 * FP_L_CHOLM - 1) ≤ (2 : Int) ^ (64 * FP_L_W - 1) := by
              rw [show 64 * FP_L_CHOLM - 1 = 447 by decide, show 64 * FP_L_W - 1 = 511 by decide]
              exact pow_le_pow_right₀ (by decide : (1 : Int) ≤ 2) (by decide : 447 ≤ 511)
            exact ⟨le_trans hle hfitC.1, lt_of_lt_of_le hfitC.2 hle⟩
          have htr := getS_trunc_eq (s := f9) (s' := f9) (dst := lay.slot 2) (src := lay.slot 2)
            (Ls := 2 * FP_L_DIV) (Ld := FP_L_W) (by decide) (by decide) (fun _ _ => rfl)
            (by rw [hq26]; exact hfit.1) (by rw [hq26]; exact hfit.2)
          exact htr.trans hq26
        have h72_f9 : rdW f9 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hf9mem (lay.sb + 72) (by omega) (by
            simp only [CdivMod, SdivHdr, InRange, FPLayout.slot, FPLayout.tb, FP_L_DIV]; intro h
            rcases h with h|h|h|h|h|h
            · omega
            · omega
            · rcases h with h|h|h <;> omega
            · omega
            · omega
            · omega),
            rdW_of_mem_eq hf8_e10 _, h72_e10]
        -- 953..960: restore callee-saved widths, then bi_copy(muRowAddr j, slot 2, FP_L_W)
        obtain ⟨g1, rg1, hg1pc, hg1m, hx18_g1, hg1r⟩ := step_li_nat_ex (idx := 953) (rd := .x18) (rd_nat := 8 * FP_L_W)
          (by omega) hf9pc dec_953 (by decide) (by decide) (by decide)
        obtain ⟨g2, rg2, hg2pc, hg2m, hx9_g2, hg2r⟩ := step_li_nat_ex (idx := 954) (rd := .x9) (rd_nat := FP_L_W)
          (by omega) hg1pc dec_954 (by decide) (by decide) (by decide)
        have hregs_g2 : FPRegs lay g2 :=
          FPRegs.of_sregs (fun r hr => by
            by_cases h9 : r = .x9
            · subst h9; rw [hx9_g2]; exact hregse10.hx9.symm
            · by_cases h18 : r = .x18
              · subst h18; rw [hg2r .x18 (by decide), hx18_g1]; exact hregse10.hx18.symm
              · have h1 : r ≠ .x1 := by
                  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hcs : IsCalleeSaved r := by
                  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                  · simp [IsCalleeSaved]
                  · exact (h9 rfl).elim
                  · exact (h18 rfl).elim
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                  · simp [IsCalleeSaved]
                have e9 : f9.getReg r = f8.getReg r := hf9reg r hcs
                have e8 : f8.getReg r = e10.getReg r := hf8_cs r hcs h9 h18 h1
                exact (hg2r r h9).trans ((hg1r r h18).trans (e9.trans e8))
          ) hregse10
        have h72_g2 : rdW g2 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [rdW_of_mem_eq (hg2m.trans hg1m) _]; exact h72_f9
        obtain ⟨g3, rg3, hg3pc, hg3m, hx5_g3, hg3r⟩ := step_ld_ex (regions := regions) (s := g2)
          (idx := 955) (addr := lay.sb + 72) (by omega) hg2pc dec_955
          (by rw [hregs_g2.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨g4, rg4, hg4pc, hg4m, hx5_g4, hg4r⟩ := step_mul_nat_ex (idx := 956) (rd := .x5)
          (by omega) hg3pc dec_956 (hx5_g3.trans h72_g2)
          ((hg3r .x18 (by decide)).trans hregs_g2.hx18) (by decide)
        obtain ⟨g5, rg5, hg5pc, hg5m, hx10_g5, hg5r⟩ := step_add_nat_ex (idx := 957) (rd := .x10)
          (by omega) hg4pc dec_957
          ((hg4r .x25 (by decide)).trans ((hg3r .x25 (by decide)).trans hregs_g2.hx25)) hx5_g4 (by decide)
        obtain ⟨g6, rg6, hg6pc, hg6m, hx11_g6, hg6r⟩ := step_addi_nat_ex (idx := 958) (rd := .x11) (off := 2 * (8 * FP_L_W))
          (by omega) hg5pc dec_958
          ((hg5r .x22 (by decide)).trans ((hg4r .x22 (by decide)).trans ((hg3r .x22 (by decide)).trans hregs_g2.hx22)))
          (by decide) (by decide) (by decide)
        obtain ⟨g7, rg7, hg7pc, hg7m, hx12_g7, hg7r⟩ := step_addi_nat_ex (idx := 959) (rd := .x12) (off := 0)
          (by omega) hg6pc dec_959
          ((hg6r .x9 (by decide)).trans ((hg5r .x9 (by decide)).trans ((hg4r .x9 (by decide)).trans ((hg3r .x9 (by decide)).trans hregs_g2.hx9))))
          (by decide) (by decide) (by decide)
        obtain ⟨g8, rg8, hg8pc, hg8m, hx1_g8, hg8r⟩ := step_jal_ex (regions := regions) (s := g7)
          (idx := 960) (target := 99) (rd := .x1) (by omega) hg7pc dec_960
          (pc_jal_bwd (idx := 960) (off := 2093708) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmur_j_ok := lay.muRowAddr_ok hj_lt_k
        have htq_lo_ok : BufOk regions (lay.slot 2) FP_L_W false := (hpqL.sub (off := 0) (n := FP_L_W) (by decide)).toRead
        have hmur_ge : lay.muRowBase ≤ lay.muRowAddr j := by simp only [FPLayout.muRowAddr]; omega
        obtain ⟨g9, rg9, hg9pc, hg9reg, hg9mem, hcp9⟩ := run_bi_copy (regions := regions) (s := g8)
          (dst := lay.muRowAddr j) (src := lay.slot 2) (L := FP_L_W) (ret := 961)
          hmur_j_ok htq_lo_ok
          (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
          (by decide) (by omega) hg8pc hx1_g8
          ((hg8r .x10 (by decide)).trans ((hg7r .x10 (by decide)).trans ((hg6r .x10 (by decide)).trans hx10_g5)))
          ((hg8r .x11 (by decide)).trans ((hg7r .x11 (by decide)).trans hx11_g6))
          ((hg8r .x12 (by decide)).trans hx12_g7)
        have hregs_g8 : FPRegs lay g8 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have e8 : g8.getReg r = g7.getReg r := hg8r r hne.2.2.2.2
            have e7 : g7.getReg r = g6.getReg r := hg7r r hne.2.2.2.1
            have e6 : g6.getReg r = g5.getReg r := hg6r r hne.2.2.1
            have e5 : g5.getReg r = g4.getReg r := hg5r r hne.2.1
            have e4 : g4.getReg r = g3.getReg r := hg4r r hne.1
            have e3 : g3.getReg r = g2.getReg r := hg3r r hne.1
            exact e8.trans (e7.trans (e6.trans (e5.trans (e4.trans e3)))))
          hregs_g2
        have hregsg9 : FPRegs lay g9 := FPRegs.of_leaf hg9reg hregs_g8
        have hg8_f9 : g8.mem = f9.mem := hg8m.trans (hg7m.trans (hg6m.trans (hg5m.trans (hg4m.trans (hg3m.trans (hg2m.trans hg1m))))))
        have hmur_val : getS g9 (lay.muRowAddr j) FP_L_W = fpCholMU B MU D i FP_P hi j := by
          have hq_g8 : getS g8 (lay.slot 2) FP_L_W = fpCholMU B MU D i FP_P hi j := by
            rw [getS_of_mem_eq hg8_f9 _ _, hq_exact]
          rw [hcp9.2, hq_g8]
        have hmem_div : MemExcept l_st g9 (fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
            InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) := by
          let Pdiv : Nat → Prop := fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
            InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)
          have h7m : MemExcept d6 d7 Pdiv := (MemExcept.of_memOnlyIn_range hd7mem).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega
          have h10m : MemExcept e9 e10 Pdiv := (MemExcept.of_memOnlyIn_range he10mem).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega
          have h9m : MemExcept f8 f9 Pdiv := hf9mem.mono fun a ha => by
            simp only [Pdiv, CdivMod, InRange, FPLayout.slot, FP_L_DIV, FP_L_W] at ha ⊢
            rcases ha with ha|ha|ha|ha|ha|ha
            · right; right; right; left; omega
            · right; right; right; left; omega
            · right; right; left; exact ha
            · left; exact ha
            · right; left; exact ha
            · right; right; right; left; omega
          have hgm : MemExcept g8 g9 Pdiv := (MemExcept.of_memOnlyIn_range hg9mem).mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha)))
          exact (((MemExcept.of_mem_eq hd6_l _).trans h7m).trans ((MemExcept.of_mem_eq he9_d7 _).trans h10m)).trans
            (((MemExcept.of_mem_eq hf8_e10 _).trans h9m).trans ((MemExcept.of_mem_eq hg8_f9 _).trans hgm))
        have hr_d1 := (((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6) |>.thenDo rd7
        have hr_e := (((((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo re10
        have hr_f := ((((((((GuardedRunsLe.of_exact rf1).thenDo (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo (GuardedRunsLe.of_exact rf4)).thenDo (GuardedRunsLe.of_exact rf5)).thenDo (GuardedRunsLe.of_exact rf6)).thenDo (GuardedRunsLe.of_exact rf7)).thenDo (GuardedRunsLe.of_exact rf8)).thenDo rf9
        have hr_g := ((((((((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3)).thenDo (GuardedRunsLe.of_exact rg4)).thenDo (GuardedRunsLe.of_exact rg5)).thenDo (GuardedRunsLe.of_exact rg6)).thenDo (GuardedRunsLe.of_exact rg7)).thenDo (GuardedRunsLe.of_exact rg8)).thenDo rg9
        refine ⟨g9, (((hr_d1.thenDo hr_e).thenDo hr_f).thenDo hr_g).mono (by omega) (by omega),
          hg9pc, hregsg9, hmem_div, fun _ => hmur_val⟩
      · -- j == i: 932 BGE taken -> 961
        obtain ⟨d3, rd3, hd3pc, hd3m, hd3r⟩ := step_br_ex (regions := regions) (s := d2)
          (idx := 932) (target := 961) (by omega) hd2pc dec_932
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]
            rw [(hd2r .x5 (by decide)).trans (hx5_d1.trans h72_l), hx6_d2,
              rdW_of_mem_eq hd1m _, h64_l,
              bv64_bge_true_of_ge (i := j) (L := i) (by omega) (by omega), hd2pc]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg (d2.setPC) (pc_branch_fwd (idx := 932) (off := 116) (target := 961) (by decide) (by omega)))
        have hregsd3 : FPRegs lay d3 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hd3r r).trans ((hd2r r hne.2).trans (hd1r r hne.1))) hregs_l
        have hr_d := ((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)
        exact ⟨d3, hr_d.mono (by omega) (by omega), hd3pc, hregsd3,
          MemExcept.of_mem_eq (hd3m.trans (hd2m.trans hd1m)) _, fun h => absurd h hlt⟩
    obtain ⟨d_st, rd_st, hpc_d, hregs_d, hmem_d, hmur_j_val⟩ := hpost_div
    -- 961..964: j := j + 1; J fc_j (853)
    have h72_d : rdW d_st (lay.sb + 72) = BitVec.ofNat 64 j := by
      have hmur_ge : lay.muRowBase ≤ lay.muRowAddr j := by simp only [FPLayout.muRowAddr]; omega
      rw [hmem_d (lay.sb + 72) (by omega) (by
        intro h; rcases h with h|h|h|h|h
        · omega
        · omega
        · simp only [SdivHdr, InRange] at h; rcases h with h|h|h <;> omega
        · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hmur_ge; omega), h72_l]
    obtain ⟨n1, rn1, hn1pc, hn1m, hx5_n1, hn1r⟩ := step_ld_ex (regions := regions) (s := d_st)
      (idx := 961) (addr := lay.sb + 72) (by omega) hpc_d dec_961
      (by rw [hregs_d.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨n2, rn2, hn2pc, hn2m, hx5_n2, hn2r⟩ := step_addi_nat_ex (idx := 962) (rd := .x5) (off := 1)
      (by omega) hn1pc dec_962 (hx5_n1.trans h72_d) (by decide) (by decide) (by decide)
    obtain ⟨n3, rn3, hn3pc, hn3wr, hn3fr, hn3r⟩ := step_sd_ex (regions := regions) (s := n2)
      (idx := 963) (addr := lay.sb + 72) (by omega) hn2pc dec_963
      (by rw [(hn2r .x21 (by decide)).trans ((hn1r .x21 (by decide)).trans hregs_d.hx21),
        show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨n4, rn4, hn4pc, hn4m, hn4r⟩ := step_j_ex (regions := regions) (s := n3)
      (idx := 964) (target := 853) (by omega) hn3pc dec_964
      (pc_jal_bwd (idx := 964) (off := 2096708) (target := 853) (by decide) (by decide) (by omega) (by omega))
    have hregsn4 : FPRegs lay n4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hn4r r).trans ((hn3r r).trans ((hn2r r hne5).trans (hn1r r hne5)))) hregs_d
    have hmem_step : MemExcept s n4 (FPCholLoopMod lay) := by
      have hm1 : MemExcept s l_st (FPCholLoopMod lay) := hmem_s_l.mono fun a h => by
        rcases h with h|h|h|h|h
        · exact Or.inl h
        · right; right; right; left; exact h
        · left; right; right; right; right; left; exact h
        · right; right; right; right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
        · exact hpre_l_to_loop _ (Or.inr (Or.inr h))
      have hm2 : MemExcept l_st d_st (FPCholLoopMod lay) := hmem_d.mono fun a h => by
        rcases h with h|h|h|h|h
        · right; left; exact h
        · right; right; right; right; left; exact h
        · right; right; right; right; right; left; exact h
        · right; right; right; right; right; right; left; exact h
        · right; right; right; right; right; right; right
          simp only [InRange, FPLayout.muRowAddr, FPLayout.muBase, FPLayout.muRowBase] at h ⊢
          have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj_lt_k
          rw [Nat.add_mul, one_mul] at h1; omega
      have hm3 : MemExcept n2 n3 (FPCholLoopMod lay) := fun a halt hnot =>
        hn3fr a halt (fun heq => hnot (by subst heq; right; right; left; rfl))
      exact (hm1.trans hm2).trans (((MemExcept.of_mem_eq (hn2m.trans hn1m) _).trans hm3).trans (MemExcept.of_mem_eq hn4m _))
    have hmem_l_n4 : MemExcept l_st n4 (fun a => a = lay.sb + 56 ∨ a = lay.sb + 72 ∨ a = lay.sb + 248 ∨
        SdivHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) :=
      (hmem_d.mono fun a h => by rcases h with h|h|h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))).trans
        (((MemExcept.of_mem_eq (hn2m.trans hn1m) _).trans (fun a halt hnot => hn3fr a halt (fun heq => hnot (by subst heq; right; left; rfl)))).trans (MemExcept.of_mem_eq hn4m _))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hRf, hMUrf⟩ := ih (j + 1) n4 (by omega) hn4pc hregsn4
      (by rw [hmem_step (lay.sb + 64) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h64])
      (by simp only [rdW, MachineState.getMem, hn4m]; exact hn3wr.trans hx5_n2)
      (by rw [hmem_step (lay.sb + 88) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), h88])
      (fun r c hr hc => by rw [hmem_step.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => not_fpCholLoopMod_bAddr lay hr hc hw)]; exact hB_mem r c hr hc)
      (fun a ha => by rw [hmem_step.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw => not_fpCholLoopMod_dAddr lay (by omega) hw)]; exact hD_mem a ha)
      (fun a b ha hb => by rw [hmem_step.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => not_fpCholLoopMod_muAddr lay (by omega) hb hw)]; exact hMU_mem a b ha hb)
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
    have hjk_le : j ≤ k := by omega
    have hcy_j : j * cyFPCholInner ≤ k * cyFPCholInner := Nat.mul_le_mul_right _ hjk_le
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [cyFCJSum_step]; unfold cyFPCholBase; omega) (by rw [cyFCJSum_step]; unfold cyFPCholBase; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hRf, hMUrf⟩

/-- Full verified `fp_chol_row` (`850..966`): computes `R_row[0..i+mode-1] = fpCholR` and `MU_row[0..i-1] = fpCholMU`. -/
theorem run_fp_chol_row_at {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i mode ret : Nat} (hi : i < k) (hmode : mode = 0 ∨ mode = 1)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1))
    (hgram_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1))
    (hD_fit : ∀ j < i, 0 < D j ∧ -(2 ^ (64 * FP_L_DIV - 1) : Int) ≤ D j ∧ D j < 2 ^ (64 * FP_L_DIV - 1))
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_CHOLM - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_DIV) - 1) : Int) + 1 < fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P)
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_CHOLM - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_chol_row))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (h88 : rdW s (lay.sb + 88) = BitVec.ofNat 64 mode)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPCholAt k i mode) (cyFPCholAt k i mode) ∧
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
    (idx := 850) (addr := lay.sb + 8) (by omega) hpc dec_850
    (by rw [hregs.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hs8w.1 hs8w.2.1 hs8w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_li_nat_ex (idx := 851) (rd := .x5) (rd_nat := 0)
    (by omega) hpc1 dec_851 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 852) (addr := lay.sb + 72) (by omega) hpc2 dec_852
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
    run_fc_j_loop lay B MU D hi hmode hBmax_nn hB_bnd hsum_fit hgram_fit hD_fit hpart_fit hterm_fit hRmul_lo hMU_fit
      (i + mode) 0 s3 (by omega) hpc3 hregs3
      (by rw [hmem_pre (lay.sb + 64) (by omega) (by omega), h64])
      (hwr3.trans hx5_2)
      (by rw [hmem_pre (lay.sb + 88) (by omega) (by omega), h88])
      (fun r c hr hc => by
        rw [hmem_pre.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]
        exact hB_mem r c hr hc)
      (fun a ha => by
        rw [hmem_pre.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
        exact hD_mem a ha)
      (fun a b ha hb => by
        rw [hmem_pre.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by
          have hhi := lay.muAddr_add_lt_sb (by omega) hb hw
          omega)]
        exact hMU_mem a b ha hb)
      (fun t ht => by omega) (fun t ht => by omega)
  -- 965..966: LD x1, 8(x21); RET
  obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 965) (addr := lay.sb + 8) (by omega) hpc4 dec_965
    (by rw [hregs4.hx21, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    hs8r.1 hs8r.2.1 hs8r.2.2 (by decide)
  have h8_4 : rdW s4 (lay.sb + 8) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem4 (lay.sb + 8) (by omega) (not_fpCholLoopMod_hdr lay (Or.inr (Or.inl rfl))), h8_3]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := s5)
    (idx := 966) (target := ret) (by omega) hpc5 dec_966 (hx1_5.trans h8_4) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hr5 r hne1)) hregs4
  have hmem_all : MemExcept s sf (FPCholMod lay) :=
    ((hmem_pre.mono fun a h => by rcases h with h|h; exact Or.inl h; right; right; right; left; exact h).trans
      (hmem4.mono fun _ h => Or.inr h)).trans (MemExcept.of_mem_eq (hmf.trans hm5) _)
  have hrun := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact rf)
  have hsum_mono : cyFCJSum k 0 (i + mode) + 15 ≤ cyFPCholAt k i mode := by
    rw [cyFCJSum_zero]; unfold cyFPCholAt; omega
  refine ⟨sf, hrun.mono (by omega) (by omega), hpcf, hregs_f, hmem_all,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hR4 t ht,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hMUr4 t ht⟩

-- Backwards-compatible uniform-position wrapper.
theorem run_fp_chol_row {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i mode ret : Nat} (hi : i < k) (hmode : mode = 0 ∨ mode = 1)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1))
    (hgram_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1))
    (hD_fit : ∀ j < i, 0 < D j ∧ -(2 ^ (64 * FP_L_DIV - 1) : Int) ≤ D j ∧ D j < 2 ^ (64 * FP_L_DIV - 1))
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_CHOLM - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_DIV) - 1) : Int) + 1 < fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P)
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_CHOLM - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_CHOLM - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_chol_row))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (h88 : rdW s (lay.sb + 88) = BitVec.ofNat 64 mode)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPChol k) (cyFPChol k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPCholMod lay) ∧
      (∀ t < i + mode, getS sf (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) := by
  obtain ⟨sf, hrun, hpc, hregs, hmem, hR, hMU⟩ :=
    run_fp_chol_row_at lay B MU D hi hmode hret hBmax_nn hB_bnd hsum_fit hgram_fit hD_fit
      hpart_fit hterm_fit hRmul_lo hMU_fit hpc hra hregs h64 h88 hB_mem hD_mem hMU_mem
  have hle : cyFPCholAt k i mode ≤ cyFPChol k :=
    cyFPCholAt_le (by rcases hmode with rfl | rfl <;> omega)
  exact ⟨sf, hrun.mono hle hle, hpc, hregs, hmem, hR, hMU⟩

end HermiteSVP.Gen
