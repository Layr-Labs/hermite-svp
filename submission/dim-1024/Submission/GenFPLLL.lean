import Submission.GenFPGram

section Submission_GenFPChol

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
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPCholLoopMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  simp only [FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange,
    FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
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
  65 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W) +
  (120 + 64 * FP_L_CHOL + FP_L_CHOL * (13 + 21 * FP_L_CHOL)) + (4 + 15 * FP_L_W)

def cyFPCholOuter (k : Nat) : Nat :=
  80 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (4 + 8 * (FP_L_W - FP_P_WORDS)) +
  k * cyFPCholInner +
  (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
  (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 8 * FP_L_W)

def cyFPChol (k : Nat) : Nat :=
  15 + (k + 1) * cyFPCholOuter k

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
    (hpart_fit : ∀ l ≤ j,
      let v := g_ij * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_prev t) * R_prev t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1))
    (hterm_fit : ∀ l < j,
      let q := ((if j < i then MU j l else MU_prev l) * R_prev l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hR_fit : ∀ l < j,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ R_prev l ∧ R_prev l < 2 ^ (64 * FP_L_CHOL - 1))
    (hMU_fit : j < i → ∀ l < j,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ MU j l ∧ MU j l < 2 ^ (64 * FP_L_CHOL - 1))
    (hMU_prev_fit : j = i → ∀ l < j,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ MU_prev l ∧ MU_prev l < 2 ^ (64 * FP_L_CHOL - 1)) :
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
  have hLMU_pos : 0 < FP_L_MU := by decide
  have hLMU_le_W : FP_L_MU ≤ FP_L_W := by decide
  have hLC_pos : 0 < FP_L_CHOL := by decide
  have hLC_le_W : FP_L_CHOL ≤ FP_L_W := by decide
  have hPW_pos : 0 < FP_P_WORDS := by decide
  have hPW_lt_W : FP_P_WORDS < FP_L_W := by decide
  have hse_ok : BufOk regions (lay.slot 14) FP_L_W true := lay.slot_ok (idx := 14) (w := 1) (by decide)
  have htg_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hsa_ok : BufOk regions (lay.slot 9) FP_L_W true := lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hsb_ok : BufOk regions (lay.slot 10) FP_L_W true := lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hrj_ok : BufOk regions (lay.rAddr j) FP_L_W true := lay.rAddr_ok hj_lt_k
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
        GuardedRunsLe regions s4 s_m (20 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W)) (20 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W)) ∧
        s_m.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fc_mul) ∧
        FPRegs lay s_m ∧
        MemOnlyIn s4 s_m (lay.slot 14) (lay.slot 14 + 8 * FP_L_W) ∧
        getS s_m (lay.slot 14) FP_L_W = if j < i then MU j l else MU_prev l := by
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
        -- 890..895: taddr(x10, 14), a2=FP_L_MU, a3=FP_L_W, JAL bi_sext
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
        obtain ⟨a13, ra13, ha13pc, ha13m, hx13_13, ha13r⟩ := step_addi_nat_ex (idx := 894) (rd := .x13) (off := 0)
          (by omega) ha12pc dec_894
          ((ha12r .x9 (by decide)).trans ((ha11r .x9 (by decide)).trans ((ha10r .x9 (by decide)).trans ((ha9r .x9 (by decide)).trans hregs8.hx9))))
          (by decide) (by decide) (by decide)
        obtain ⟨a14, ra14, ha14pc, ha14m, hx1_14, ha14r⟩ := step_jal_ex (regions := regions) (s := a13)
          (idx := 895) (target := 773) (rd := .x1) (by omega) ha13pc dec_895
          (pc_jal_bwd (idx := 895) (off := 2096664) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmu_ok := (lay.muAddr_ok hj_lt_k hl_lt_j).toRead
        have hdisj : lay.slot 14 + 8 * FP_L_W ≤ lay.muAddr j l := by
          simp only [FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase,
            FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega
        obtain ⟨a15, ra15, ha15pc, ha15reg, ha15mem, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := a14)
          (dst := lay.slot 14) (src := lay.muAddr j l) (Ls := FP_L_MU) (Ld := FP_L_W) (ret := 896)
          hse_ok hmu_ok (Or.inr (Or.inl hdisj)) hLMU_pos hLW_pos (by decide) (by decide) (by omega)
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
            hsext15 hLMU_le_W,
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
        obtain ⟨b7, rb7, hb7pc, hb7m, hx12_7, hb7r⟩ := step_addi_nat_ex (idx := 902) (rd := .x12) (off := 0)
          (by omega) hb6pc dec_902
          ((hb6r .x9 (by decide)).trans ((hb5r .x9 (by decide)).trans ((hb4r .x9 (by decide)).trans ((hb3r .x9 (by decide)).trans ((hb2r .x9 (by decide)).trans ((hb1r .x9).trans hregs4.hx9))))))
          (by decide) (by decide) (by decide)
        obtain ⟨b8, rb8, hb8pc, hb8m, hx1_8, hb8r⟩ := step_jal_ex (regions := regions) (s := b7)
          (idx := 903) (target := 99) (rd := .x1) (by omega) hb7pc dec_903
          (pc_jal_bwd (idx := 903) (off := 2093936) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmur_ok := (lay.muRowAddr_ok hl_lt_k).toRead
        have hdisj : lay.slot 14 + 8 * FP_L_W ≤ lay.muRowAddr l := by
          simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega
        obtain ⟨b9, rb9, hb9pc, hb9reg, hb9mem, hcp9⟩ := run_bi_copy (regions := regions) (s := b8)
          (dst := lay.slot 14) (src := lay.muRowAddr l) (L := FP_L_W) (ret := 904)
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
    obtain ⟨m1, rm1, hm1pc, hm1m, hx10_m1, hm1r⟩ := step_li_nat_ex (idx := 904) (rd := .x10) (rd_nat := 16)
      (by omega) hpcm dec_904 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hm2pc, hm2m, hx10_m2, hm2r⟩ := step_mul_nat_ex (idx := 905) (rd := .x10)
      (by omega) hm1pc dec_905 hx10_m1 ((hm1r .x18 (by decide)).trans hregsm.hx18) (by decide)
    obtain ⟨m3, rm3, hm3pc, hm3m, hx10_m3, hm3r⟩ := step_add_nat_ex (idx := 906) (rd := .x10)
      (by omega) hm2pc dec_906 ((hm2r .x22 (by decide)).trans ((hm1r .x22 (by decide)).trans hregsm.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hm4pc, hm4m, hx11_m4, hm4r⟩ := step_li_nat_ex (idx := 907) (rd := .x11) (rd_nat := 14)
      (by omega) hm3pc dec_907 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hm5pc, hm5m, hx11_m5, hm5r⟩ := step_mul_nat_ex (idx := 908) (rd := .x11)
      (by omega) hm4pc dec_908 hx11_m4
      ((hm4r .x18 (by decide)).trans ((hm3r .x18 (by decide)).trans ((hm2r .x18 (by decide)).trans ((hm1r .x18 (by decide)).trans hregsm.hx18)))) (by decide)
    obtain ⟨m6, rm6, hm6pc, hm6m, hx11_m6, hm6r⟩ := step_add_nat_ex (idx := 909) (rd := .x11)
      (by omega) hm5pc dec_909
      ((hm5r .x22 (by decide)).trans ((hm4r .x22 (by decide)).trans ((hm3r .x22 (by decide)).trans ((hm2r .x22 (by decide)).trans ((hm1r .x22 (by decide)).trans hregsm.hx22)))))
      hx11_m5 (by decide)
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
    obtain ⟨m10, rm10, hm10pc, hm10m, hx13_m10, hm10r⟩ := step_li_nat_ex (idx := 913) (rd := .x13) (rd_nat := FP_L_CHOL)
      (by omega) hm9pc dec_913 (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hm11pc, hm11m, hx1_m11, hm11r⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 914) (target := 269) (rd := .x1) (by omega) hm10pc dec_914
      (pc_jal_bwd (idx := 914) (off := 2094572) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hregsm11 : FPRegs lay m11 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hm11r r hne.2.2.2.2.2).trans ((hm10r r hne.2.2.2.2.1).trans ((hm9r r hne.2.2.2.1).trans ((hm8r r hne.2.2.1).trans ((hm7r r hne.2.2.1).trans ((hm6r r hne.2.1).trans ((hm5r r hne.2.1).trans ((hm4r r hne.2.1).trans ((hm3r r hne.1).trans ((hm2r r hne.1).trans (hm1r r hne.1))))))))))) hregsm
    have hrl_ge : lay.rBase ≤ lay.rAddr l := by simp only [FPLayout.rAddr]; omega
    have hse_chol : BufOk regions (lay.slot 14) FP_L_CHOL false :=
      ((lay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := FP_L_CHOL) (by decide)).toRead
    have hrl_chol : BufOk regions (lay.rAddr l) FP_L_CHOL false :=
      ((lay.rAddr_ok hl_lt_k).sub (off := 0) (n := FP_L_CHOL) (by decide)).toRead
    have htg_chol : BufOk regions (lay.slot 16) (2 * FP_L_CHOL) true :=
      htg_ok.sub (off := 0) (n := 2 * FP_L_CHOL) (by decide)
    have hsa_chol : BufOk regions (lay.slot 9) FP_L_CHOL true :=
      hsa_ok.sub (off := 0) (n := FP_L_CHOL) (by decide)
    have hsb_chol : BufOk regions (lay.slot 10) FP_L_CHOL true :=
      hsb_ok.sub (off := 0) (n := FP_L_CHOL) (by decide)
    obtain ⟨m12, rm12, hm12pc, hm12reg, hm12mem, hmul12⟩ := run_bi_mul_s_gen (regions := regions) (s := m11)
      (dst := lay.slot 16) (pa := lay.slot 14) (pb := lay.rAddr l) (L := FP_L_CHOL) (T := FP_L_W)
      (sb := lay.sb) (tb := lay.tb) (ret := 915)
      htg_chol hse_chol hrl_chol hLC_le_W hsa_chol hsb_chol hhdr
      hLC_pos (by decide) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrl_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.tb]; omega))
      hm11pc hx1_m11
      ((hm11r .x10 (by decide)).trans ((hm10r .x10 (by decide)).trans ((hm9r .x10 (by decide)).trans ((hm8r .x10 (by decide)).trans ((hm7r .x10 (by decide)).trans ((hm6r .x10 (by decide)).trans ((hm5r .x10 (by decide)).trans ((hm4r .x10 (by decide)).trans hx10_m3))))))))
      ((hm11r .x11 (by decide)).trans ((hm10r .x11 (by decide)).trans ((hm9r .x11 (by decide)).trans ((hm8r .x11 (by decide)).trans ((hm7r .x11 (by decide)).trans hx11_m6)))))
      ((hm11r .x12 (by decide)).trans ((hm10r .x12 (by decide)).trans hx12_m9))
      ((hm11r .x13 (by decide)).trans (by simpa using hx13_m10))
      hregsm11.hx18 hregsm11.hx21 hregsm11.hx22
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
      (idx := 915) (addr := lay.sb + 72) (by omega) hm12pc dec_915
      (by rw [hregsm12.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨u2, ru2, hu2pc, hu2m, hx5_u2, hu2r⟩ := step_mul_nat_ex (idx := 916) (rd := .x5)
      (by omega) hu1pc dec_916 (hx5_u1.trans h72_m12) ((hu1r .x18 (by decide)).trans hregsm12.hx18) (by decide)
    obtain ⟨u3, ru3, hu3pc, hu3m, hx10_u3, hu3r⟩ := step_add_nat_ex (idx := 917) (rd := .x10)
      (by omega) hu2pc dec_917 ((hu2r .x24 (by decide)).trans ((hu1r .x24 (by decide)).trans hregsm12.hx24)) hx5_u2 (by decide)
    obtain ⟨u4, ru4, hu4pc, hu4m, hx11_u4, hu4r⟩ := step_addi_nat_ex (idx := 918) (rd := .x11) (off := 0)
      (by omega) hu3pc dec_918 hx10_u3 (by decide) (by decide) (by decide)
    obtain ⟨u5, ru5, hu5pc, hu5m, hx6_u5, hu5r⟩ := step_li_nat_ex (idx := 919) (rd := .x6) (rd_nat := 16)
      (by omega) hu4pc dec_919 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hu6pc, hu6m, hx6_u6, hu6r⟩ := step_mul_nat_ex (idx := 920) (rd := .x6)
      (by omega) hu5pc dec_920 hx6_u5
      ((hu5r .x18 (by decide)).trans ((hu4r .x18 (by decide)).trans ((hu3r .x18 (by decide)).trans ((hu2r .x18 (by decide)).trans ((hu1r .x18 (by decide)).trans hregsm12.hx18))))) (by decide)
    obtain ⟨u7, ru7, hu7pc, hu7m, hx6_u7, hu7r⟩ := step_add_nat_ex (idx := 921) (rd := .x6)
      (by omega) hu6pc dec_921
      ((hu6r .x22 (by decide)).trans ((hu5r .x22 (by decide)).trans ((hu4r .x22 (by decide)).trans ((hu3r .x22 (by decide)).trans ((hu2r .x22 (by decide)).trans ((hu1r .x22 (by decide)).trans hregsm12.hx22))))))
      hx6_u6 (by decide)
    obtain ⟨u8, ru8, hu8pc, hu8m, hx7_u8, hu8r⟩ := step_li_nat_ex (idx := 922) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hu7pc dec_922 (by decide) (by decide) (by decide)
    obtain ⟨u9, ru9, hu9pc, hu9m, hx12_u9, hu9r⟩ := step_add_nat_ex (idx := 923) (rd := .x12)
      (by omega) hu8pc dec_923 ((hu8r .x6 (by decide)).trans hx6_u7) hx7_u8 (by decide)
    obtain ⟨u10, ru10, hu10pc, hu10m, hx13_u10, hu10r⟩ := step_addi_nat_ex (idx := 924) (rd := .x13) (off := 0)
      (by omega) hu9pc dec_924
      ((hu9r .x9 (by decide)).trans ((hu8r .x9 (by decide)).trans ((hu7r .x9 (by decide)).trans ((hu6r .x9 (by decide)).trans ((hu5r .x9 (by decide)).trans ((hu4r .x9 (by decide)).trans ((hu3r .x9 (by decide)).trans ((hu2r .x9 (by decide)).trans ((hu1r .x9 (by decide)).trans hregsm12.hx9)))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨u11, ru11, hu11pc, hu11m, hx1_u11, hu11r⟩ := step_jal_ex (regions := regions) (s := u10)
      (idx := 925) (target := 151) (rd := .x1) (by omega) hu10pc dec_925
      (pc_jal_bwd (idx := 925) (off := 2094056) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hshift_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
      (htg_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
    have hrj_ge : lay.rBase ≤ lay.rAddr j := by simp only [FPLayout.rAddr]; omega
    obtain ⟨u12, ru12, hu12pc, hu12reg, hu12mem, hsub12⟩ := run_bi_sub (regions := regions) (s := u11)
      (dst := lay.rAddr j) (pa := lay.rAddr j) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 926)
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
      have hprod_val : getS m12 (lay.slot 16) (2 * FP_L_CHOL) = (if j < i then MU j l else MU_prev l) * R_prev l := by
        have hrl_m11_W : getS m11 (lay.rAddr l) FP_L_W = R_prev l := by
          rw [getS_of_mem_eq hm11_sm _ _,
              hmemm.getS_eq hrl_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega),
              getS_of_mem_eq hm4_s _ _, hR_mem l hl_lt_j]
        have hrl_m11 : getS m11 (lay.rAddr l) FP_L_CHOL = R_prev l := by
          have h := getS_trunc_eq (s := m11) (s' := m11) (dst := lay.rAddr l) (src := lay.rAddr l)
            (Ls := FP_L_W) (Ld := FP_L_CHOL) (by decide) hLC_le_W (fun _ _ => rfl)
            (by rw [hrl_m11_W]; exact (hR_fit l hl_lt_j).1)
            (by rw [hrl_m11_W]; exact (hR_fit l hl_lt_j).2)
          exact h.trans hrl_m11_W
        have hse_val_m11 : getS m11 (lay.slot 14) FP_L_W = (if j < i then MU j l else MU_prev l) := by
          rw [getS_of_mem_eq hm11_sm _ _, hse_val]
        have hse_val_C : getS m11 (lay.slot 14) FP_L_CHOL = (if j < i then MU j l else MU_prev l) := by
          have h := getS_trunc_eq (s := m11) (s' := m11) (dst := lay.slot 14) (src := lay.slot 14)
            (Ls := FP_L_W) (Ld := FP_L_CHOL) (by decide) hLC_le_W (fun _ _ => rfl)
            (by rw [hse_val_m11]; split_ifs with hltji
                · exact (hMU_fit hltji l hl_lt_j).1
                · exact (hMU_prev_fit (by omega) l hl_lt_j).1)
            (by rw [hse_val_m11]; split_ifs with hltji
                · exact (hMU_fit hltji l hl_lt_j).2
                · exact (hMU_prev_fit (by omega) l hl_lt_j).2)
          exact h.trans hse_val_m11
        rw [hmul12, hse_val_C, hrl_m11]
      have hq_val : getS u11 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W =
          ((if j < i then MU j l else MU_prev l) * R_prev l) / ((2 : Int) ^ FP_P) := by
        have hfl := getS_floor_div_pow2_eq (s := u11) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_CHOL) (by decide)
        have hprod_u11 : getS u11 (lay.slot 16) (2 * FP_L_CHOL) = (if j < i then MU j l else MU_prev l) * R_prev l := by
          rw [getS_of_mem_eq hu11_m12 _ _, hprod_val]
        rw [hprod_u11] at hfl
        have hfit := hterm_fit l hl_lt_j
        have htr := getS_trunc_eq (s := u11) (s' := u11) (dst := lay.slot 16 + 8 * FP_P_WORDS)
          (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_CHOL - FP_P_WORDS) (Ld := FP_L_W)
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
      have hfit_next := hpart_fit (l + 1) (by omega)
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
    (hD_pos : ∀ j < i, 0 < D j)
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P)
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1))
    (hR_chol_fit : ∀ l < i,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ fpCholR B MU D i FP_P hi l ∧
        fpCholR B MU D i FP_P hi l < 2 ^ (64 * FP_L_CHOL - 1))
    (hMU_in_fit : ∀ a b, a < i → b < a →
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ MU a b ∧ MU a b < 2 ^ (64 * FP_L_CHOL - 1))
    (hMU_prev_fit : mode = 1 → ∀ l < i,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ fpCholMU B MU D i FP_P hi l ∧
        fpCholMU B MU D i FP_P hi l < 2 ^ (64 * FP_L_CHOL - 1)) :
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
      ∃ sf : State, GuardedRunsLe regions s sf (rem * cyFPCholOuter k + 5) (rem * cyFPCholOuter k + 5) ∧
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
    refine ⟨s5, hrun.mono (by omega) (by omega), hpc5, hregs5, MemExcept.of_mem_eq hm5_s _,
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
    obtain ⟨l_st, rl_st, hpc_l, hregs_l, hmem_l, hrj_val⟩ :=
      run_fc_l_loop lay (fpCholR B MU D i FP_P hi) (fpCholMU B MU D i FP_P hi) MU hi hj_le_i
        (gramMat B ⟨i, hi⟩ ⟨j, hj_lt_k⟩) (hpart_fit j hj_lt_im) (hterm_fit j hj_lt_im)
        (fun l hl => hR_chol_fit l (by omega))
        (fun hji l hl => hMU_in_fit j l hji hl)
        (fun hjeq l hl => by
          have hm1 : mode = 1 := by
            rcases hmode with h0 | h1
            · omega
            · exact h1
          exact hMU_prev_fit hm1 l (by omega))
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
            (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 8 * FP_L_W))
          (45 + (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
            (175 + 170 * FP_L_W + 128 * FP_L_W * (76 + 40 * FP_L_W)) + (4 + 8 * FP_L_W)) ∧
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
        have hta_val : getS e10 (lay.slot 0) (2 * FP_L_W) = fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          have hlo : getU e10 (lay.slot 0) FP_P_WORDS = 0 := by
            rw [he10mem.getU_eq (by have := hta_ok.lt_pow64; omega) (by omega), getU_of_mem_eq he9_d7 _ _, hzero7]
          have hhi : getS e10 (lay.slot 0 + 8 * FP_P_WORDS) (2 * FP_L_W - FP_P_WORDS) = fpCholR B MU D i FP_P hi j := by
            rw [hsext10 (by omega), getS_of_mem_eq he9_d7 _ _,
                hd7mem.getS_eq hrj_ok.lt_pow64 (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega),
                getS_of_mem_eq hd6_l _ _, hrj_exact]
          rw [getS_mul_pow2_eq (by omega) hlo, hhi]; rfl
        have h72_e10 : rdW e10 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [he10mem.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
              rdW_of_mem_eq he9_d7 _, h72_d7]
        -- 945..952: bi_fdiv_pos(slot 4, slot 0, dAddr j)
        obtain ⟨f1, rf1, hf1pc, hf1m, hx10_f1, hf1r⟩ := step_li_nat_ex (idx := 945) (rd := .x10) (rd_nat := 4)
          (by omega) he10pc dec_945 (by decide) (by decide) (by decide)
        obtain ⟨f2, rf2, hf2pc, hf2m, hx10_f2, hf2r⟩ := step_mul_nat_ex (idx := 946) (rd := .x10)
          (by omega) hf1pc dec_946 hx10_f1 ((hf1r .x18 (by decide)).trans hregse10.hx18) (by decide)
        obtain ⟨f3, rf3, hf3pc, hf3m, hx10_f3, hf3r⟩ := step_add_nat_ex (idx := 947) (rd := .x10)
          (by omega) hf2pc dec_947 ((hf2r .x22 (by decide)).trans ((hf1r .x22 (by decide)).trans hregse10.hx22)) hx10_f2 (by decide)
        obtain ⟨f4, rf4, hf4pc, hf4m, hx11_f4, hf4r⟩ := step_addi_nat_ex (idx := 948) (rd := .x11) (off := 0)
          (by omega) hf3pc dec_948
          ((hf3r .x22 (by decide)).trans ((hf2r .x22 (by decide)).trans ((hf1r .x22 (by decide)).trans hregse10.hx22)))
          (by decide) (by decide) (by decide)
        obtain ⟨f5, rf5, hf5pc, hf5m, hx5_f5, hf5r⟩ := step_ld_ex (regions := regions) (s := f4)
          (idx := 949) (addr := lay.sb + 72) (by omega) hf4pc dec_949
          (by rw [(hf4r .x21 (by decide)).trans ((hf3r .x21 (by decide)).trans ((hf2r .x21 (by decide)).trans ((hf1r .x21 (by decide)).trans hregse10.hx21))),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨f6, rf6, hf6pc, hf6m, hx5_f6, hf6r⟩ := step_mul_nat_ex (idx := 950) (rd := .x5)
          (by omega) hf5pc dec_950
          (hx5_f5.trans (by rw [rdW_of_mem_eq (hf4m.trans (hf3m.trans (hf2m.trans hf1m))) _]; exact h72_e10))
          ((hf5r .x18 (by decide)).trans ((hf4r .x18 (by decide)).trans ((hf3r .x18 (by decide)).trans ((hf2r .x18 (by decide)).trans ((hf1r .x18 (by decide)).trans hregse10.hx18))))) (by decide)
        obtain ⟨f7, rf7, hf7pc, hf7m, hx12_f7, hf7r⟩ := step_add_nat_ex (idx := 951) (rd := .x12)
          (by omega) hf6pc dec_951
          ((hf6r .x23 (by decide)).trans ((hf5r .x23 (by decide)).trans ((hf4r .x23 (by decide)).trans ((hf3r .x23 (by decide)).trans ((hf2r .x23 (by decide)).trans ((hf1r .x23 (by decide)).trans hregse10.hx23))))))
          hx5_f6 (by decide)
        obtain ⟨f8, rf8, hf8pc, hf8m, hx1_f8, hf8r⟩ := step_jal_ex (regions := regions) (s := f7)
          (idx := 952) (target := 511) (rd := .x1) (by omega) hf7pc dec_952
          (pc_jal_bwd (idx := 952) (off := 2095388) (target := 511) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hregsf8 : FPRegs lay f8 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hf8r r hne.2.2.2.2).trans ((hf7r r hne.2.2.2.1).trans ((hf6r r hne.2.2.1).trans ((hf5r r hne.2.2.1).trans ((hf4r r hne.2.1).trans ((hf3r r hne.1).trans ((hf2r r hne.1).trans (hf1r r hne.1)))))))) hregse10
        have hf8_e10 : f8.mem = e10.mem := hf8m.trans (hf7m.trans (hf6m.trans (hf5m.trans (hf4m.trans (hf3m.trans (hf2m.trans hf1m))))))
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
        have hta_f8 : getS f8 (lay.slot 0) (2 * FP_L_W) = fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          rw [getS_of_mem_eq hf8_e10 _ _, hta_val]
        obtain ⟨f9, rf9, hf9pc, hf9reg, hf9mem, hdiv_lo, hdiv_hi⟩ := run_bi_fdiv_pos (regions := regions) (s := f8)
          (pq := lay.slot 4) (pa := lay.slot 0) (pb := lay.dAddr j) (L := FP_L_W) (sb := lay.sb) (tb := lay.tb) (ret := 953)
          htq_ok hta_ok.toRead hdj_ok hrr_ok hsc_ok hhdr hLW_pos (by decide) (by omega)
          (Or.inl (by simp only [FPLayout.slot]; omega))
          (Or.inr (by simp only [FPLayout.slot]; omega))
          (Or.inl (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdj_ge ⊢; omega))
          (Or.inr (by simp only [FPLayout.slot]; omega))
          (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdj_ge ⊢; omega))
          (Or.inr (by simp only [FPLayout.slot]; omega))
          (Or.inr (by omega))
          (Or.inr (by simp only [FPLayout.slot]; omega))
          (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdj_ge ⊢; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
          (Or.inr (by simp only [FPLayout.tb]; omega))
          (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
          (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hdj_ge ⊢; omega))
          (Or.inr (by simp only [FPLayout.tb]; omega))
          (by rw [hdj_val]; exact hD_pos j hlt)
          (by rw [hta_f8]; exact hRmul_lo j hlt)
          hf8pc hx1_f8
          ((hf8r .x10 (by decide)).trans ((hf7r .x10 (by decide)).trans ((hf6r .x10 (by decide)).trans ((hf5r .x10 (by decide)).trans ((hf4r .x10 (by decide)).trans hx10_f3)))))
          ((hf8r .x11 (by decide)).trans ((hf7r .x11 (by decide)).trans ((hf6r .x11 (by decide)).trans ((hf5r .x11 (by decide)).trans (by simpa [FPLayout.slot] using hx11_f4)))))
          ((hf8r .x12 (by decide)).trans hx12_f7)
          hregsf8.hx9 hregsf8.hx18 hregsf8.hx21 hregsf8.hx22
        have hregsf9 : FPRegs lay f9 := FPRegs.of_calleeSaved hf9reg hregsf8
        have hq_exact : getS f9 (lay.slot 4) (2 * FP_L_W) = fpCholMU B MU D i FP_P hi j := by
          rw [hdj_val, hta_f8] at hdiv_lo hdiv_hi
          exact int_ediv_eq_of_bounds (hD_pos j hlt) hdiv_lo hdiv_hi
        have h72_f9 : rdW f9 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hf9mem (lay.sb + 72) (by omega) (by
            simp only [CdivMod, SdivHdr, InRange, FPLayout.slot, FPLayout.tb]; intro h
            rcases h with h|h|h|h|h|h
            · omega
            · omega
            · rcases h with h|h|h <;> omega
            · omega
            · omega
            · omega),
            rdW_of_mem_eq hf8_e10 _, h72_e10]
        -- 953..960: bi_copy(muRowAddr j, slot 4, FP_L_W)
        obtain ⟨g1, rg1, hg1pc, hg1m, hx5_g1, hg1r⟩ := step_ld_ex (regions := regions) (s := f9)
          (idx := 953) (addr := lay.sb + 72) (by omega) hf9pc dec_953
          (by rw [hregsf9.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        obtain ⟨g2, rg2, hg2pc, hg2m, hx5_g2, hg2r⟩ := step_mul_nat_ex (idx := 954) (rd := .x5)
          (by omega) hg1pc dec_954 (hx5_g1.trans h72_f9) ((hg1r .x18 (by decide)).trans hregsf9.hx18) (by decide)
        obtain ⟨g3, rg3, hg3pc, hg3m, hx10_g3, hg3r⟩ := step_add_nat_ex (idx := 955) (rd := .x10)
          (by omega) hg2pc dec_955 ((hg2r .x25 (by decide)).trans ((hg1r .x25 (by decide)).trans hregsf9.hx25)) hx5_g2 (by decide)
        obtain ⟨g4, rg4, hg4pc, hg4m, hx11_g4, hg4r⟩ := step_li_nat_ex (idx := 956) (rd := .x11) (rd_nat := 4)
          (by omega) hg3pc dec_956 (by decide) (by decide) (by decide)
        obtain ⟨g5, rg5, hg5pc, hg5m, hx11_g5, hg5r⟩ := step_mul_nat_ex (idx := 957) (rd := .x11)
          (by omega) hg4pc dec_957 hx11_g4
          ((hg4r .x18 (by decide)).trans ((hg3r .x18 (by decide)).trans ((hg2r .x18 (by decide)).trans ((hg1r .x18 (by decide)).trans hregsf9.hx18)))) (by decide)
        obtain ⟨g6, rg6, hg6pc, hg6m, hx11_g6, hg6r⟩ := step_add_nat_ex (idx := 958) (rd := .x11)
          (by omega) hg5pc dec_958
          ((hg5r .x22 (by decide)).trans ((hg4r .x22 (by decide)).trans ((hg3r .x22 (by decide)).trans ((hg2r .x22 (by decide)).trans ((hg1r .x22 (by decide)).trans hregsf9.hx22)))))
          hx11_g5 (by decide)
        obtain ⟨g7, rg7, hg7pc, hg7m, hx12_g7, hg7r⟩ := step_addi_nat_ex (idx := 959) (rd := .x12) (off := 0)
          (by omega) hg6pc dec_959
          ((hg6r .x9 (by decide)).trans ((hg5r .x9 (by decide)).trans ((hg4r .x9 (by decide)).trans ((hg3r .x9 (by decide)).trans ((hg2r .x9 (by decide)).trans ((hg1r .x9 (by decide)).trans hregsf9.hx9))))))
          (by decide) (by decide) (by decide)
        obtain ⟨g8, rg8, hg8pc, hg8m, hx1_g8, hg8r⟩ := step_jal_ex (regions := regions) (s := g7)
          (idx := 960) (target := 99) (rd := .x1) (by omega) hg7pc dec_960
          (pc_jal_bwd (idx := 960) (off := 2093708) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hmur_j_ok := lay.muRowAddr_ok hj_lt_k
        have htq_lo_ok : BufOk regions (lay.slot 4) FP_L_W false := (htq_ok.sub (off := 0) (n := FP_L_W) (by omega)).toRead
        have hmur_ge : lay.muRowBase ≤ lay.muRowAddr j := by simp only [FPLayout.muRowAddr]; omega
        obtain ⟨g9, rg9, hg9pc, hg9reg, hg9mem, hcp9⟩ := run_bi_copy (regions := regions) (s := g8)
          (dst := lay.muRowAddr j) (src := lay.slot 4) (L := FP_L_W) (ret := 961)
          hmur_j_ok htq_lo_ok
          (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
          (by decide) (by omega) hg8pc hx1_g8
          ((hg8r .x10 (by decide)).trans ((hg7r .x10 (by decide)).trans ((hg6r .x10 (by decide)).trans ((hg5r .x10 (by decide)).trans ((hg4r .x10 (by decide)).trans hx10_g3)))))
          ((hg8r .x11 (by decide)).trans ((hg7r .x11 (by decide)).trans hx11_g6))
          ((hg8r .x12 (by decide)).trans (by simpa using hx12_g7))
        have hregsg9 : FPRegs lay g9 :=
          FPRegs.of_leaf hg9reg (FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hg8r r hne.2.2.2.2).trans ((hg7r r hne.2.2.2.1).trans ((hg6r r hne.2.2.1).trans ((hg5r r hne.2.2.1).trans ((hg4r r hne.2.2.1).trans ((hg3r r hne.2.1).trans ((hg2r r hne.1).trans (hg1r r hne.1)))))))) hregsf9)
        have hg8_f9 : g8.mem = f9.mem := hg8m.trans (hg7m.trans (hg6m.trans (hg5m.trans (hg4m.trans (hg3m.trans (hg2m.trans hg1m))))))
        have hmur_val : getS g9 (lay.muRowAddr j) FP_L_W = fpCholMU B MU D i FP_P hi j := by
          have hq_g8 : getS g8 (lay.slot 4) (2 * FP_L_W) = fpCholMU B MU D i FP_P hi j := by
            rw [getS_of_mem_eq hg8_f9 _ _, hq_exact]
          have hfit := hMU_fit j hlt
          rw [hcp9.2, ← hq_g8]
          exact getS_trunc_eq hLW_pos (by omega) (fun _ _ => rfl) (by rw [hq_g8]; exact hfit.1) (by rw [hq_g8]; exact hfit.2)
        have hmem_div : MemExcept l_st g9 (fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
            InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) := by
          let Pdiv : Nat → Prop := fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
            InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)
          have h7m : MemExcept d6 d7 Pdiv := (MemExcept.of_memOnlyIn_range hd7mem).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega
          have h10m : MemExcept e9 e10 Pdiv := (MemExcept.of_memOnlyIn_range he10mem).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega
          have h9m : MemExcept f8 f9 Pdiv := hf9mem.mono fun a ha => by
            simp only [Pdiv, CdivMod, InRange, FPLayout.slot] at ha ⊢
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
      (fun a b ha hb => by rw [hmem_step.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => not_fpCholLoopMod_muAddr lay)]; exact hMU_mem a b ha hb)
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
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul]; unfold cyFPCholOuter; omega) (by rw [add_mul, one_mul]; unfold cyFPCholOuter; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hRf, hMUrf⟩

/-- Full verified `fp_chol_row` (`850..966`): computes `R_row[0..i+mode-1] = fpCholR` and `MU_row[0..i-1] = fpCholMU`. -/
theorem run_fp_chol_row {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i mode ret : Nat} (hi : i < k) (hmode : mode = 0 ∨ mode = 1)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    {Bmax : Int} (hBmax_nn : 0 ≤ Bmax)
    (hB_bnd : ∀ (r c : Fin k), |B r c| ≤ Bmax)
    (hsum_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1))
    (hgram_fit : (k : Int) * Bmax ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1))
    (hD_pos : ∀ j < i, 0 < D j)
    (hpart_fit : ∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU B MU D i FP_P hi t) * fpCholR B MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1))
    (hterm_fit : ∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU B MU D i FP_P hi l) * fpCholR B MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1))
    (hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P)
    (hMU_fit : ∀ j < i,
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholMU B MU D i FP_P hi j ∧
        fpCholMU B MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1))
    (hR_chol_fit : ∀ l < i,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ fpCholR B MU D i FP_P hi l ∧
        fpCholR B MU D i FP_P hi l < 2 ^ (64 * FP_L_CHOL - 1))
    (hMU_in_fit : ∀ a b, a < i → b < a →
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ MU a b ∧ MU a b < 2 ^ (64 * FP_L_CHOL - 1))
    (hMU_prev_fit : mode = 1 → ∀ l < i,
      -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ fpCholMU B MU D i FP_P hi l ∧
        fpCholMU B MU D i FP_P hi l < 2 ^ (64 * FP_L_CHOL - 1))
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
    run_fc_j_loop lay B MU D hi hmode hBmax_nn hB_bnd hsum_fit hgram_fit hD_pos hpart_fit hterm_fit hRmul_lo hMU_fit
      hR_chol_fit hMU_in_fit hMU_prev_fit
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
        rw [hmem_pre.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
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
  have him_le : i + mode ≤ k + 1 := by rcases hmode with rfl | rfl <;> omega
  have hcy_im : (i + mode) * cyFPCholOuter k ≤ (k + 1) * cyFPCholOuter k := Nat.mul_le_mul_right _ him_le
  refine ⟨sf, hrun.mono (by unfold cyFPChol; omega) (by unfold cyFPChol; omega), hpcf, hregs_f, hmem_all,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hR4 t ht,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hMUr4 t ht⟩

end HermiteSVP.Gen
end Submission_GenFPChol

section Submission_GenFPLLLSteps

/-!
# Verified Fixed-Point LLL Sub-Loops (`fl_ldtmp`, `fl_updb`, `fl_updm`, `fl_sr`, `fl_sttmp`)

100% parameterized by `FP_N, FP_P_WORDS, FP_P, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W, FP_DELTA_NUM, FP_DELTA_DEN`
and a track-level numeric certificate `FPParams` (reusable verbatim across `dim-512`, `dim-256`, ...).
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP

private theorem int_abs_lt_pow2_of_rat {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by
  exact_mod_cast h

-- =====================================================================
-- 1. Track-level numeric certificate (`FPParams`) & Cholesky overflow bridges
-- =====================================================================

/-- Track-level numeric bounds proved once via `norm_num` in `RiscvMain.lean`. -/
structure FPParams where
  alpha : ℚ
  M_sq_0 : ℚ
  S1_nat : Nat
  d_swap_num : Nat
  d_swap_den : Nat
  e_half : Nat
  hP_eq : FP_P = 64 * FP_P_WORDS
  hP_words_pos : 0 < FP_P_WORDS
  hLB_pos : 0 < FP_L_B
  hLB_lt_Btmp : FP_L_B < FP_L_BTMP
  hLBtmp_le_W : FP_L_BTMP ≤ FP_L_W
  h11Btmp_le_4W : 11 * FP_L_BTMP ≤ 4 * FP_L_W
  hLMU_le_W : FP_L_MU ≤ FP_L_W
  hP_lt_LMU : FP_P_WORDS < FP_L_MU
  hP_lt_W : FP_P_WORDS < FP_L_W
  h2LB1_le_W : 2 * FP_L_B + 1 ≤ FP_L_W
  hN_lt : FP_N < 2 ^ 20
  hW_lt : FP_L_W < 2 ^ 10
  hdelta_den_pos : 0 < FP_DELTA_DEN
  hdelta_le : FP_DELTA_NUM ≤ FP_DELTA_DEN
  halpha_ge : 1 ≤ alpha
  halpha_le : alpha ≤ 13773 / 10000
  hM_pos : 0 < M_sq_0
  hS1_pos : 1 ≤ S1_nat
  hM_S1 : (1 + (FP_N : ℚ)) * M_sq_0 ≤ (S1_nat : ℚ) ^ 2
  hP_big : (78 / 25 : ℚ) ^ FP_N * 1000000000 ≤ (2 : ℚ) ^ FP_P
  hP_unred : 650000 * (22893 / 6250 : ℚ) ^ FP_N * (S1_nat : ℚ) ≤ (2 : ℚ) ^ FP_P
  halpha_def : (FP_DELTA_NUM : ℚ) / (FP_DELTA_DEN : ℚ) - 1 / 100000 - (501 / 1000 : ℚ) ^ 2 ≥ 1 / alpha
  hd_swap_den_pos : 0 < d_swap_den
  hd_swap_lt : d_swap_num < d_swap_den
  hd_swap_ge : (FP_DELTA_NUM : ℚ) / (FP_DELTA_DEN : ℚ) + 1 / 100000 ≤ (d_swap_num : ℚ) / (d_swap_den : ℚ)
  he_half_pos : 0 < e_half
  hpow_half : 2 * d_swap_num ^ e_half < d_swap_den ^ e_half
  hS1_fit_B : (S1_nat : Int) < 2 ^ (64 * FP_L_B - 1)
  hGram_fit_sum : (FP_N : Int) * (S1_nat : Int) ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1)
  hGram_fit_shift : (FP_N : Int) * (S1_nat : Int) ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1)
  hChol_R_fit : (4 * (FP_N : ℚ) + 2) * (S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1)
  hR_chol_fit : 2 * (S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_CHOL - 1)
  hSR_q_fit : 3 * (88637 / 50000 : ℚ) ^ FP_N * (S1_nat : ℚ) < (2 : ℚ) ^ (64 * FP_L_BTMP - 1)
  hSR_q_fit_UPB : 3 * (88637 / 50000 : ℚ) ^ FP_N * (S1_nat : ℚ) < (2 : ℚ) ^ (64 * FP_L_UPB - 1)
  hS1_fit_UPB : (S1_nat : ℚ) < (2 : ℚ) ^ (64 * FP_L_UPB - 1)
  hSR_Btmp_fit : 7 * (88637 / 50000 : ℚ) ^ FP_N * (S1_nat : ℚ) ^ 2 < (2 : ℚ) ^ (64 * FP_L_BTMP - 1)
  hSR_MU_fit : 3 * (88637 / 50000 : ℚ) ^ FP_N * (S1_nat : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1)
  hSR_prod_fit : 7 * (88637 / 50000 : ℚ) ^ FP_N * (S1_nat : ℚ) * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1)
  hMU_store_fit : 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_MU - 1)
  hLov_fit : (4 * (FP_N : ℚ) + 2) * (S1_nat : ℚ) ^ 2 * (2 : ℚ) ^ FP_P * (FP_DELTA_DEN : ℚ) < (2 : ℚ) ^ (64 * FP_L_W - 1)

namespace FPParams

def S1 (p : FPParams) : ℚ := (p.S1_nat : ℚ)

theorem hS1_ge (p : FPParams) : (1 : ℚ) ≤ p.S1 := by
  unfold S1; exact_mod_cast p.hS1_pos

theorem hP_big_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) : (78 / 25 : ℚ) ^ k * 1000000000 ≤ (2 : ℚ) ^ FP_P := by
  have h1 : (78 / 25 : ℚ) ^ k ≤ (78 / 25 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) hk
  linarith [p.hP_big]

theorem hP_unred_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) :
    650000 * (22893 / 6250 : ℚ) ^ k * p.S1 ≤ (2 : ℚ) ^ FP_P := by
  have h1 : (22893 / 6250 : ℚ) ^ k ≤ (22893 / 6250 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) hk
  have h2 : 650000 * (22893 / 6250 : ℚ) ^ k * p.S1 ≤ 650000 * (22893 / 6250 : ℚ) ^ FP_N * p.S1 := by
    have hnn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
    nlinarith
  exact h2.trans p.hP_unred

theorem entry_abs_le (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) :
    ∀ r c : Fin k, |B r c| ≤ (p.S1_nat : Int) := by
  intro r c
  have hq := entry_abs_le_of_rowSqQ B r.isLt (by linarith [p.hS1_ge]) (hrows r.val r.isLt) c
  unfold S1 at hq
  exact_mod_cast hq

theorem gram_sum_fit_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) :
    (k : Int) * (p.S1_nat : Int) ^ 2 < 2 ^ (64 * (2 * FP_L_B + 1) - 1) := by
  have h1 : (k : Int) * (p.S1_nat : Int) ^ 2 ≤ (FP_N : Int) * (p.S1_nat : Int) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
  exact lt_of_le_of_lt h1 p.hGram_fit_sum

theorem gram_shift_fit_k (p : FPParams) {k : Nat} (hk : k ≤ FP_N) :
    (k : Int) * (p.S1_nat : Int) ^ 2 < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
  have h1 : (k : Int) * (p.S1_nat : Int) ^ 2 ≤ (FP_N : Int) * (p.S1_nat : Int) ^ 2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (sq_nonneg _)
  exact lt_of_le_of_lt h1 p.hGram_fit_shift

/-- Helper: `|gsMuQ B i j| ≤ S1 * (6/5)^j` under `FPCholeskyInv` and `rowSqQ B i ≤ S1^2`. -/
theorem gsMuQ_abs_le (p : FPParams) {k i j : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hi : i < k) (hj : j < i)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrow_i : rowSqQ B i hi ≤ p.S1 ^ 2) :
    |gsMuQ B i j hi (by omega)| ≤ p.S1 * (587 / 500 : ℚ) ^ j := by
  have hsq := gsR_sq_le_rowSqQ_mul_gsSqQ B hi (by omega : j < k)
  have hgs_pos := (bStar_props B inv.hdet j (by omega)).2.1
  have hlow := fp_gsSqQ_lower inv hj
  have hdiv_sq : (gsMuQ B i j hi (by omega)) ^ 2 ≤ rowSqQ B i hi / gsSqQ B j (by omega) := by
    have hmu_r : gsMuQ B i j hi (by omega) = gsR B i j hi (by omega) / gsSqQ B j (by omega) := by
      unfold gsMuQ gsR gsSqQ; rfl
    rw [hmu_r, div_pow, div_le_div_iff₀ (sq_pos_of_pos hgs_pos) hgs_pos]
    nlinarith
  have hinv_le : 1 / gsSqQ B j (by omega) ≤ p.alpha ^ j := by
    rw [div_le_iff₀ hgs_pos]; linarith
  have ha_sq : p.alpha ≤ (587 / 500 : ℚ) ^ 2 := by
    have hconst : (13773 / 10000 : ℚ) ≤ (587 / 500 : ℚ) ^ 2 := by norm_num
    linarith [inv.halpha_le]
  have ha_pow : p.alpha ^ j ≤ ((587 / 500 : ℚ) ^ j) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by linarith [inv.halpha_ge]) ha_sq j
  have hbound_sq : (gsMuQ B i j hi (by omega)) ^ 2 ≤ (p.S1 * (587 / 500 : ℚ) ^ j) ^ 2 := by
    calc (gsMuQ B i j hi (by omega)) ^ 2
        ≤ rowSqQ B i hi / gsSqQ B j (by omega) := hdiv_sq
      _ = rowSqQ B i hi * (1 / gsSqQ B j (by omega)) := by ring
      _ ≤ p.S1 ^ 2 * p.alpha ^ j :=
          mul_le_mul hrow_i hinv_le (by positivity) (sq_nonneg _)
      _ ≤ p.S1 ^ 2 * ((587 / 500 : ℚ) ^ j) ^ 2 :=
          mul_le_mul_of_nonneg_left ha_pow (sq_nonneg _)
      _ = (p.S1 * (587 / 500 : ℚ) ^ j) ^ 2 := by ring
  have h := sq_le_sq.mp hbound_sq
  have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
  rwa [abs_of_nonneg (mul_nonneg hS1_nn (by positivity))] at h

/-- Helper: `|MU a b| ≤ 2 ^ FP_P` for any stored entry `(a < i, b < a)` under `FPCholeskyInv`. -/
theorem mu_abs_le_powP (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha) {a b : Nat} (ha : a < i) (hb : b < a) :
    |(MU a b : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hmu := inv.hmu a b ha hb
  have herr := inv.hMU_err a b ha hb
  have h8 : (78 / 25 : ℚ) ^ b ≤ (78 / 25 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by have := inv.hi; omega)
  have hsmall : (189 : ℚ) * ((78 / 25 : ℚ) ^ b / (2 : ℚ) ^ FP_P) ≤ 1 / 100 := by
    have hYN : (0 : ℚ) ≤ (78 / 25 : ℚ) ^ FP_N := by positivity
    have hPZ : (0 : ℚ) ≤ (2 : ℚ) ^ FP_P := by positivity
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    linarith [h8, p.hP_big, hYN, hPZ]
  have habs : |(MU a b : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by
    have htri := abs_add_le ((MU a b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega))
      (gsMuQ B a b (by have := inv.hi; omega) (by have := inv.hi; omega))
    rw [sub_add_cancel] at htri
    linarith
  rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at habs
  exact habs

/-- Helper: `|gsR B i j| ≤ S1 ^ 2` when all rows satisfy `rowSqQ ≤ S1 ^ 2`. -/
theorem gsR_abs_le_S1_sq (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    {i j : Nat} (hi : i < k) (hj : j < k) :
    |gsR B i j hi hj| ≤ p.S1 ^ 2 := by
  have hsq := gsR_sq_le_rowSqQ_mul_gsSqQ B hi hj
  have hgs_le : gsSqQ B j hj ≤ rowSqQ B j hj := by
    rw [rowSqQ_eq_gsSqQ_add_sum B hdet hj]
    have hsum_nn : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val hj (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B hdet l.val (by omega)).2.1.le
    linarith
  have hprod : rowSqQ B i hi * gsSqQ B j hj ≤ p.S1 ^ 2 * p.S1 ^ 2 := by
    have hri_nn : 0 ≤ rowSqQ B i hi := by
      rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hgj_nn : 0 ≤ gsSqQ B j hj := (bStar_props B hdet j hj).2.1.le
    exact mul_le_mul (hrows i hi) (hgs_le.trans (hrows j hj)) hgj_nn (sq_nonneg _)
  have hsq2 : (gsR B i j hi hj) ^ 2 ≤ (p.S1 ^ 2) ^ 2 := by nlinarith
  have h := sq_le_sq.mp hsq2
  rwa [abs_of_nonneg (sq_nonneg p.S1)] at h

/-- Helper: `|gramMat B i j| ≤ k * S1 ^ 2`. -/
theorem gramMat_abs_le (p : FPParams) {k : Nat} {B : Fin k → Fin k → Int}
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) (i j : Fin k) :
    |(gramMat B i j : ℚ)| ≤ (k : ℚ) * p.S1 ^ 2 := by
  have hent := p.entry_abs_le hrows
  have h1 : |(gramMat B i j : ℚ)| ≤ ∑ c : Fin k, |(B i c : ℚ)| * |(B j c : ℚ)| := by
    unfold gramMat
    simp only [Matrix.of_apply]
    push_cast
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun c _ => by rw [abs_mul]
  have h2 : ∑ c : Fin k, |(B i c : ℚ)| * |(B j c : ℚ)| ≤ ∑ _c : Fin k, p.S1 ^ 2 := by
    refine Finset.sum_le_sum fun c _ => ?_
    have hi : |(B i c : ℚ)| ≤ p.S1 := by unfold S1; exact_mod_cast hent i c
    have hj : |(B j c : ℚ)| ≤ p.S1 := by unfold S1; exact_mod_cast hent j c
    have hnn : 0 ≤ p.S1 := by linarith [p.hS1_ge]
    nlinarith [abs_nonneg (B i c : ℚ), abs_nonneg (B j c : ℚ)]
  have h3 : ∑ _c : Fin k, p.S1 ^ 2 = (k : ℚ) * p.S1 ^ 2 := by simp
  linarith

/-- Helper: `|(a * b) / 2^P| ≤ |a| * |b| / 2^P + 1` in `ℚ`. -/
theorem int_mul_ediv_pow2_abs_le (a b : Int) (P : Nat) :
    |(((a * b) / ((2 : Int) ^ P) : Int) : ℚ)| ≤ |(a : ℚ)| * |(b : ℚ)| / (2 : ℚ) ^ P + 1 := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ P := by positivity
  have hP_posI : (0 : Int) < (2 : Int) ^ P := by positivity
  have hdiv := Int.mul_ediv_add_emod (a * b) ((2 : Int) ^ P)
  have hmnn := Int.emod_nonneg (a * b) hP_posI.ne'
  have hmlt := Int.emod_lt_of_pos (a * b) hP_posI
  have hQ : ((a : ℚ) * (b : ℚ)) = (2 : ℚ) ^ P * (((a * b) / ((2 : Int) ^ P) : Int) : ℚ) +
      (((a * b) % ((2 : Int) ^ P) : Int) : ℚ) := by exact_mod_cast hdiv.symm
  have hrem_lt : |(((a * b) % ((2 : Int) ^ P) : Int) : ℚ)| ≤ (2 : ℚ) ^ P := by
    rw [abs_of_nonneg (by exact_mod_cast hmnn)]; exact_mod_cast hmlt.le
  have hq : (((a * b) / ((2 : Int) ^ P) : Int) : ℚ) =
      (a : ℚ) * (b : ℚ) / (2 : ℚ) ^ P - (((a * b) % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P := by
    field_simp [hP_pos.ne']; linarith
  rw [hq]
  have htri := abs_sub ((a : ℚ) * (b : ℚ) / (2 : ℚ) ^ P) ((((a * b) % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P)
  have h1 : |(a : ℚ) * (b : ℚ) / (2 : ℚ) ^ P| = |(a : ℚ)| * |(b : ℚ)| / (2 : ℚ) ^ P := by
    rw [abs_div, abs_mul, abs_of_pos hP_pos]
  have h2 : |(((a * b) % ((2 : Int) ^ P) : Int) : ℚ) / (2 : ℚ) ^ P| ≤ 1 := by
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos]; exact hrem_lt
  linarith

/-- Helper: `|R_row| < 2^(64*FP_L_W - 1)` implies `-(2^(64*(2*FP_L_W)-1)) + 1 < R_row * 2^FP_P`. -/
theorem r_mul_powP_gt_lo (p : FPParams) {r : Int}
    (hr : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ r ∧ r < 2 ^ (64 * FP_L_W - 1)) :
    -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < r * (2 : Int) ^ FP_P := by
  have hP_le : FP_P ≤ 64 * FP_L_W - 64 := by have := p.hP_eq; have := p.hP_lt_W; omega
  have hpowP : (2 : Int) ^ FP_P ≤ (2 : Int) ^ (64 * FP_L_W - 64) :=
    pow_le_pow_right₀ (by decide) hP_le
  have hprod : (2 : Int) ^ (64 * FP_L_W - 1) * (2 : Int) ^ (64 * FP_L_W - 64) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) - 1 := by
    rw [← pow_add]
    have h1 : (2 : Int) ^ (64 * FP_L_W - 1 + (64 * FP_L_W - 64)) * 2 ≤ (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by
      rw [← pow_succ]
      exact pow_le_pow_right₀ (by decide) (by have := p.hP_lt_W; omega)
    have hpos : (2 : Int) ≤ (2 : Int) ^ (64 * FP_L_W - 1 + (64 * FP_L_W - 64)) := by
      calc (2 : Int) = (2 : Int) ^ 1 := by ring
        _ ≤ _ := pow_le_pow_right₀ (by decide) (by have := p.hP_lt_W; omega)
    linarith
  have hmul : -(2 ^ (64 * FP_L_W - 1) : Int) * (2 : Int) ^ (64 * FP_L_W - 64) ≤ r * (2 : Int) ^ FP_P := by
    have h1 : -(2 ^ (64 * FP_L_W - 1) : Int) * (2 : Int) ^ FP_P ≤ r * (2 : Int) ^ FP_P :=
      mul_le_mul_of_nonneg_right hr.1 (by positivity)
    have h2 : (2 : Int) ^ (64 * FP_L_W - 1) * (2 : Int) ^ FP_P ≤ (2 : Int) ^ (64 * FP_L_W - 1) * (2 : Int) ^ (64 * FP_L_W - 64) :=
      mul_le_mul_of_nonneg_left hpowP (by positivity)
    linarith
  linarith

/-- Bridge for `run_fp_chol_row` in UNREDUCED mode (`mode = 0`): proves ALL overflow bounds + accuracy! -/
theorem chol_unred_fits (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) :
    let R_row := fpCholR B MU D i FP_P hi
    let MU_row := fpCholMU B MU D i FP_P hi
    (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤
        166 * ((22893 / 6250 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)| ≤
        293 * ((22893 / 6250 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P)) := by
  intro R_row MU_row
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hS1_ge := p.hS1_ge
  have hD_pos : ∀ j < i, 0 < D j := fun j hj => (fp_D_pos inv hj).2
  have herr := fp_cholesky_unreduced_err inv hi hS1_ge (hrows i hi) R_row MU_row
    (fun j hj => by
      have h := fpCholR_eq B MU D i FP_P hi (j := j) (by omega)
      simp only [hj, ite_true] at h; exact h)
    (fun j _ => rfl)
  have hR_abs : ∀ j < i, |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    intro j hj
    have h1 := (herr j hj).1
    have h2 := p.gsR_abs_le_S1_sq inv.hdet hrows hi (by omega : j < k)
    have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
        rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
        have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        linarith
      exact hsub.trans (hrows j (by omega))
    have h4 : 166 * ((22893 / 6250 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have h4j : (22893 / 6250 : ℚ) ^ j ≤ (22893 / 6250 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
      have h4nn : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ j := by positivity
      have : 166 * ((22893 / 6250 : ℚ) ^ j * p.S1) ≤ 650000 * (22893 / 6250 : ℚ) ^ FP_N * p.S1 := by
        calc 166 * ((22893 / 6250 : ℚ) ^ j * p.S1) = (166 * (22893 / 6250 : ℚ) ^ j) * p.S1 := by ring
          _ ≤ (650000 * (22893 / 6250 : ℚ) ^ FP_N) * p.S1 :=
              mul_le_mul_of_nonneg_right (by linarith) hS1_nn
          _ = 650000 * (22893 / 6250 : ℚ) ^ FP_N * p.S1 := by ring
      exact this.trans p.hP_unred
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1.le
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hterm_abs : ∀ j < i, ∀ t < j,
      |(((MU j t * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
    intro j hj t ht
    have h1 := int_mul_ediv_pow2_abs_le (MU j t) (R_row t) FP_P
    have hmu := p.mu_abs_le_powP hk inv hj ht
    have hr := hR_abs t (by omega)
    have hprod : |(MU j t : ℚ)| * |(R_row t : ℚ)| / (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      rw [div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hmu hr (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hbig_R : (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := p.hChol_R_fit
  have hpart_fit : ∀ j (hj : j < i) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hlj v
    have hgram := p.gramMat_abs_le hrows ⟨i, hi⟩ ⟨j, by omega⟩
    have hsum : |((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ t ∈ Finset.range l,
          |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
          ∑ _t ∈ Finset.range l, (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) :=
        Finset.sum_le_sum fun t ht => by
          simp only [hj, ite_true]
          exact hterm_abs j hj t (by have := Finset.mem_range.mp ht; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have hv_abs : |(v : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have hvq : (v : ℚ) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P -
          ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ) := by
        dsimp only [v]; push_cast; rfl
      rw [hvq]
      have htri := abs_sub ((gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P)
        ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)
      have hgmul : |(gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P| ≤ (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        rw [abs_mul, abs_of_pos hP_pos]; exact mul_le_mul_of_nonneg_right hgram hP_pos.le
      have hlk : (l : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show l ≤ FP_N by omega)
      have hkk : (k : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast hk
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum2 : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ 3 * (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ (FP_N : ℚ) * (3 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
          mul_le_mul hlk (by linarith) (by positivity) (by positivity)
        linarith
      have hg2 : (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        nlinarith [sq_nonneg p.S1]
      linarith
    have habsI : |v| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hv_abs
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hterm_fit : ∀ j < i, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hl q
    have hq_abs : |(q : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
      dsimp only [q]; simp only [hj, ite_true]; exact hterm_abs j hj l hl
    have hlt : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hN1 : (0 : ℚ) ≤ (FP_N : ℚ) := Nat.cast_nonneg _
      have : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
        have hN_ge : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
        nlinarith
      linarith
    have habsI : |q| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P := by
    intro j hj
    have hr := hpart_fit j hj j le_rfl
    have hreq : R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) :=
      fpCholR_eq B MU D i FP_P hi (by omega)
    rw [← hreq] at hr
    exact p.r_mul_powP_gt_lo hr
  have hMU_fit : ∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj
    have hmu_err := (herr j hj).2
    have hmu_mag : |gsMuQ B i j hi (by omega)| ≤ p.S1 * (587 / 500 : ℚ) ^ j :=
      p.gsMuQ_abs_le hi hj inv (hrows i hi)
    have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
    have h4 : 293 * ((22893 / 6250 : ℚ) ^ j * p.S1 / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have h4j : (22893 / 6250 : ℚ) ^ j ≤ (22893 / 6250 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      have h4nn : (0 : ℚ) ≤ (22893 / 6250 : ℚ) ^ j := by positivity
      have : 293 * ((22893 / 6250 : ℚ) ^ j * p.S1) ≤ 650000 * (22893 / 6250 : ℚ) ^ FP_N * p.S1 := by
        calc 293 * ((22893 / 6250 : ℚ) ^ j * p.S1) = (293 * (22893 / 6250 : ℚ) ^ j) * p.S1 := by ring
          _ ≤ (650000 * (22893 / 6250 : ℚ) ^ FP_N) * p.S1 := mul_le_mul_of_nonneg_right (by linarith) hS1_nn
          _ = 650000 * (22893 / 6250 : ℚ) ^ FP_N * p.S1 := by ring
      exact this.trans p.hP_unred
    have htri := abs_add_le ((MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)) (gsMuQ B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hpow48 : (587 / 500 : ℚ) ^ j ≤ (88637 / 50000 : ℚ) ^ FP_N :=
      (pow_le_pow_left₀ (by norm_num) (by norm_num) j).trans (pow_le_pow_right₀ (by norm_num) (by omega))
    have h48_ge : (1 : ℚ) ≤ (88637 / 50000 : ℚ) ^ FP_N := one_le_pow₀ (by norm_num)
    have habsQ : |(MU_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1 : |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 := by
        have hps1 : p.S1 * (587 / 500 : ℚ) ^ j ≤ p.S1 * (88637 / 50000 : ℚ) ^ FP_N :=
          mul_le_mul_of_nonneg_left hpow48 hS1_nn
        have h1_le : (1 : ℚ) ≤ (88637 / 50000 : ℚ) ^ FP_N * p.S1 := by
          calc (1 : ℚ) = 1 * 1 := by ring
            _ ≤ (88637 / 50000 : ℚ) ^ FP_N * p.S1 := mul_le_mul h48_ge p.hS1_ge (by norm_num) (by positivity)
        linarith
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
      exact lt_of_le_of_lt h1 p.hSR_MU_fit
    have habsI : |MU_row j| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat habsQ
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  exact ⟨hD_pos, hpart_fit, hterm_fit, hRmul_lo, hMU_fit, herr⟩

/-- Bridge for `run_fp_chol_row` in REDUCED mode (`mode = 1`): proves ALL overflow bounds + accuracy! -/
theorem chol_red_fits (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000) :
    let R_row := fpCholR B MU D i FP_P hi
    let MU_row := fpCholMU B MU D i FP_P hi
    (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i + 1) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i + 1, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤
        125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ FP_P) * gsSqQ B j (by omega) ∧
      |(MU_row j : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i j hi (by omega)| ≤ 189 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ FP_P)) ∧
    (1 ≤ i → |(R_row i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      (1 / p.alpha) * (125 * ((78 / 25 : ℚ) ^ i / (2 : ℚ) ^ FP_P)) * gsSqQ B (i - 1) (by omega)) := by
  intro R_row MU_row
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hS1_ge := p.hS1_ge
  have hD_pos : ∀ j < i, 0 < D j := fun j hj => (fp_D_pos inv hj).2
  have herr := fp_cholesky_reduced_err inv hi hmu_i R_row MU_row
    (fun j hj => fpCholR_eq B MU D i FP_P hi hj) (fun j _ => rfl)
  have hR_abs : ∀ j < i, |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    intro j hj
    have h1 := (herr.1 j hj).1
    have h2 := p.gsR_abs_le_S1_sq inv.hdet hrows hi (by omega : j < k)
    have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
        rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
        have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
        linarith
      exact hsub.trans (hrows j (by omega))
    have hB : 125 * ((78 / 25 : ℚ) ^ j / (2 : ℚ) ^ FP_P) ≤ 1 := by
      rw [mul_div_assoc', div_le_one hP_pos]
      have hBj : (78 / 25 : ℚ) ^ j ≤ (78 / 25 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1.le
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by nlinarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hMUr_abs : ∀ t < i, |(MU_row t : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    intro t ht
    have h1 := (herr.1 t ht).2
    have h2 := hmu_i t ht
    have hB : 189 * ((78 / 25 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 100 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hBt : (78 / 25 : ℚ) ^ t ≤ (78 / 25 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith [p.hP_big]
    have htri := abs_add_le ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)) (gsMuQ B i t hi (by omega))
    rw [sub_add_cancel] at htri
    have habs : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at habs
    exact habs
  have hterm_abs : ∀ j < i + 1, ∀ t < j,
      |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := by
    intro j hj t ht
    have h1 := int_mul_ediv_pow2_abs_le (if j < i then MU j t else MU_row t) (R_row t) FP_P
    have hmu : |((if j < i then MU j t else MU_row t : Int) : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      split_ifs with hji
      · exact p.mu_abs_le_powP hk inv hji ht
      · exact hMUr_abs t (by omega)
    have hr := hR_abs t (by omega)
    have hprod : |((if j < i then MU j t else MU_row t : Int) : ℚ)| * |(R_row t : ℚ)| / (2 : ℚ) ^ FP_P ≤
        2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
      rw [div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hmu hr (abs_nonneg _) (by positivity)
      linarith
    linarith
  have hbig_R : (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := p.hChol_R_fit
  have hpart_fit : ∀ j (hj : j < i + 1) (l : Nat), l ≤ j →
      let v := gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hlj v
    have hgram := p.gramMat_abs_le hrows ⟨i, hi⟩ ⟨j, by omega⟩
    have hsum : |((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
        (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) := by
      push_cast
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hle : ∑ t ∈ Finset.range l,
          |((((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)| ≤
          ∑ _t ∈ Finset.range l, (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) :=
        Finset.sum_le_sum fun t ht =>
          hterm_abs j hj t (by have := Finset.mem_range.mp ht; omega)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
      exact hle
    have hv_abs : |(v : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have hvq : (v : ℚ) = (gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P -
          ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ) := by
        dsimp only [v]; push_cast; rfl
      rw [hvq]
      have htri := abs_sub ((gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P)
        ((∑ t ∈ Finset.range l, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) : Int) : ℚ)
      have hgmul : |(gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ : ℚ) * (2 : ℚ) ^ FP_P| ≤ (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        rw [abs_mul, abs_of_pos hP_pos]; exact mul_le_mul_of_nonneg_right hgram hP_pos.le
      have hlk : (l : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show l ≤ FP_N by omega)
      have hkk : (k : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast hk
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hsum2 : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ 3 * (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have : (l : ℚ) * (2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1) ≤ (FP_N : ℚ) * (3 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
          mul_le_mul hlk (by linarith) (by positivity) (by positivity)
        linarith
      have hg2 : (k : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (FP_N : ℚ) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        nlinarith [sq_nonneg p.S1]
      linarith
    have habsI : |v| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hv_abs
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hterm_fit : ∀ j < i + 1, ∀ l < j,
      let q := ((if j < i then MU j l else MU_row l) * R_row l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj l hl q
    have hq_abs : |(q : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 := hterm_abs j hj l hl
    have hlt : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h1le : (1 : ℚ) ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hS1sq : (1 : ℚ) ≤ p.S1 ^ 2 := by nlinarith
        have h2ge : (1 : ℚ) ≤ (2 : ℚ) ^ FP_P := one_le_pow₀ (by norm_num)
        nlinarith
      have hN_ge : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
      have : 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P + 1 ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
        have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
        nlinarith
      linarith
    have habsI : |q| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  have hRmul_lo : ∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < R_row j * (2 : Int) ^ FP_P := by
    intro j hj
    have hr := hpart_fit j (by omega) j le_rfl
    have hreq : R_row j = gramMat B ⟨i, hi⟩ ⟨j, by omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range j, ((if j < i then MU j t else MU_row t) * R_row t) / ((2 : Int) ^ FP_P) :=
      fpCholR_eq B MU D i FP_P hi (by omega)
    rw [← hreq] at hr
    exact p.r_mul_powP_gt_lo hr
  have hMU_fit : ∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_row j ∧ MU_row j < 2 ^ (64 * FP_L_W - 1) := by
    intro j hj
    have h1 := hMUr_abs j hj
    have hlt : |(MU_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      have h2 : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
        have h1' : (2 : ℚ) ^ FP_P < 2 * (2 : ℚ) ^ FP_P := by linarith
        have h2' : 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_MU - 1) := p.hMU_store_fit
        have h3' : (2 : ℚ) ^ (64 * FP_L_MU - 1) ≤ (2 : ℚ) ^ (64 * FP_L_W - 1) :=
          pow_le_pow_right₀ (by norm_num) (by have := p.hLMU_le_W; have := p.hP_lt_LMU; omega)
        linarith
      linarith
    have habsI : |MU_row j| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat hlt
    exact ⟨(abs_lt.mp habsI).1.le, (abs_lt.mp habsI).2⟩
  exact ⟨hD_pos, hpart_fit, hterm_fit, hRmul_lo, hMU_fit, herr.1, herr.2⟩



/-- Convert a `2^FP_P` absolute bound into a signed `FP_L_CHOL`-word fit. -/
theorem fits_LCHOL_of_abs {n : Nat} {x : Nat → Int}
    (h : ∀ j < n, |(x j : ℚ)| ≤ (2 : ℚ) ^ FP_P) :
    ∀ j < n, -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ x j ∧ x j < 2 ^ (64 * FP_L_CHOL - 1) := by
  intro j hj
  have hlt : |(x j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_CHOL - 1) :=
    lt_of_le_of_lt (h j hj) (pow_lt_pow_right₀ (by norm_num) (by decide))
  have hI : |x j| < 2 ^ (64 * FP_L_CHOL - 1) := int_abs_lt_pow2_of_rat hlt
  exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩

/-- Derive `FP_L_CHOL`-word fit of `R_row` from its relative error bound. -/
theorem R_fits_LCHOL_of_err {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (p : FPParams) (hk : k ≤ FP_N) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    {R_row : Nat → Int} (eps : Nat → ℚ)
    (herr : ∀ j (hj : j < i),
      |(R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)| ≤ eps j * gsSqQ B j (by omega))
    (heps : ∀ j < i, eps j ≤ 1) :
    ∀ j < i, -(2 ^ (64 * FP_L_CHOL - 1) : Int) ≤ R_row j ∧ R_row j < 2 ^ (64 * FP_L_CHOL - 1) := by
  intro j hj
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have h1 := herr j hj
  have h2 := p.gsR_abs_le_S1_sq inv.hdet hrows hi (by omega : j < k)
  have hgs_le : gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
    have hsub : gsSqQ B j (by omega) ≤ rowSqQ B j (by omega) := by
      rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet (by omega)]
      have : 0 ≤ ∑ l : Fin j, (gsMuQ B j l.val (by omega) (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
      linarith
    exact hsub.trans (hrows j (by omega))
  have hgs_nn : 0 ≤ gsSqQ B j (by omega) := (bStar_props B inv.hdet j (by omega)).2.1.le
  have heps_le : eps j * gsSqQ B j (by omega) ≤ p.S1 ^ 2 := by
      have hnn : 0 ≤ gsSqQ B j (by omega) := hgs_nn
      have hle1 : eps j * gsSqQ B j (by omega) ≤ 1 * gsSqQ B j (by omega) :=
        mul_le_mul_of_nonneg_right (heps j hj) hnn
      have hle2 : eps j * gsSqQ B j (by omega) ≤ gsSqQ B j (by omega) := by simpa using hle1
      exact hle2.trans hgs_le
  have hRabs : |(R_row j : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((R_row j : ℚ) / (2 : ℚ) ^ FP_P - gsR B i j hi (by omega)) (gsR B i j hi (by omega))
    rw [sub_add_cancel] at htri
    have habs : |(R_row j : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by linarith
    rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at habs
    exact habs
  have hltQ : |(R_row j : ℚ)| < (2 : ℚ) ^ (64 * FP_L_CHOL - 1) :=
    lt_of_le_of_lt hRabs p.hR_chol_fit
  have hI : |R_row j| < 2 ^ (64 * FP_L_CHOL - 1) := int_abs_lt_pow2_of_rat hltQ
  exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩

end FPParams

-- =====================================================================
-- 2. Cycle bounds & memory frames for size-reduction sub-loops
-- =====================================================================

def cyFPLdtmp (k : Nat) : Nat := 10 + k * (25 + (7 + 9 * FP_L_BTMP))

def cyFPUpdb (k : Nat) : Nat :=
  10 + k * (50 + (7 + 9 * FP_L_BTMP) +
    (120 + 64 * FP_L_UPB + FP_L_UPB * (13 + 21 * FP_L_UPB)) + (4 + 15 * FP_L_BTMP))

def cyFPUpdm (k : Nat) : Nat :=
  10 + k * (50 + (7 + 9 * FP_L_W) +
    (120 + 64 * FP_L_UPDM + FP_L_UPDM * (13 + 21 * FP_L_UPDM)) + (4 + 15 * FP_L_W))

def cyFPSR (k : Nat) : Nat :=
  15 + k * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) +
    (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k)

def cyFPSttmp (k : Nat) : Nat := 10 + k * (25 + (7 + 9 * FP_L_BTMP))

/-- Memory frame for `fl_updb` (`1053..1095`): touches only `sb+232`, `MulsHdr`, `tb..tb+11*8*FP_L_BTMP`,
`slot 14..17`, and `B_tmp` (leaves `slot 4` (`q`), `slot 13`, `B`, `D`, `MU`, `MU_row`, `T_ONE`, and `sb+0,64,72,96..120` untouched!). -/
def FPUpdbMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 232 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨
  InRange a (lay.slot 14) (lay.slot 18) ∨
  InRange a lay.btmpBase lay.dBase

/-- Memory frame for `fl_updm` (`1096..1137`): touches only `sb+80`, `MulsHdr`, `slot 9..17`, and `MU_row[0..j-1]`. -/
def FPUpdmMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (j : Nat) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ MulsHdr lay.sb a ∨
  InRange a (lay.slot 9) (lay.slot 18) ∨
  InRange a lay.muRowBase (lay.muRowAddr j)

/-- Body memory frame for `fl_sr` (leaves `sb + 72` untouched for the `j` decrement at `1138`). -/
def FPSRBodyMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 80 ∨ a = lay.sb + 232 ∨ MulsHdr lay.sb a ∨
  InRange a lay.tb (lay.slot 20) ∨
  InRange a lay.btmpBase lay.dBase ∨
  InRange a lay.muRowBase lay.muBase

/-- Memory frame for `fl_sr` (`1008..1141`): leaves `B`, `D`, `MU`, `T_ONE`, and `sb+0,64,96..120` untouched. -/
def FPSRMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 72 ∨ FPSRBodyMod lay a

theorem not_fpSRBodyMod_sb72 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPSRBodyMod lay (lay.sb + 72) := by
  intro h
  simp only [FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h <;> omega

theorem not_fpUpdbMod_slot4 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) {t : Nat} (ht : t < FP_L_W) :
    ¬FPUpdbMod lay (lay.slot 4 + 8 * t) := by
  intro h
  have h11 : 11 * FP_L_BTMP ≤ 4 * FP_L_W := p.h11Btmp_le_4W
  simp only [FPUpdbMod, MulsHdr, InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h <;> omega

/-- Global memory frame for `fplll_run` (`967..1320`): leaves `< lay.sb`, `T_ONE`, and `sb+96,104,112,120` untouched. -/
def FPLLLMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb ∨ a = lay.sb + 64 ∨ a = lay.sb + 88 ∨ FPCholMod lay a ∨
  InRange a lay.bBase lay.sbEnd

theorem not_fpSRMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPSRMod lay (lay.sb + off) := by
  intro h
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h|h|h|h <;> rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem not_fpSRMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPSRMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_fpSRMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPSRMod lay (lay.bAddr r c + 8 * t) := by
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
  have hbtmp_le : lay.btmpBase ≤ lay.muRowBase := by
    simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_fpSRMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPSRMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  have hd_le : lay.dBase ≤ lay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hsb_le : lay.sb + 256 ≤ lay.muBase := by
    simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
      FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

theorem not_fpSRMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    ¬FPSRMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.muRowBase := by
    have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hj
    rw [Nat.add_mul, one_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.muRowBase, FPLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hsb_le : lay.sb + 256 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange] at h
  rcases h with h|h|h|h|h|h|h
  · omega
  · omega
  · omega
  · rcases h with h|h|h|h <;> omega
  · omega
  · omega
  · omega

-- =====================================================================
-- 3. Verified `fl_ldtmp` (`988..1007` -> `1008`)
-- =====================================================================

private theorem fl_ldtmp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) →
      (∀ t (ht : t < c), getS s (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp_d) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) lay.dBase) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs h64 h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 990) (addr := lay.sb + 232) (by omega) hpc dec_990
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 991) (target := 1008) (by omega) hpc1 dec_991
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 991) (off := 68) (target := 1008) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h64 h232 hB_mem hdone
    have hck : c < k := by omega
    have hbtmp_ok := lay.btmpAddr_ok hck
    have hb_ok := lay.bAddr_ok hi hck
    -- 990: LD x5, 232(x21)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 990) (addr := lay.sb + 232) (by omega) hpc dec_990
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    -- 991: BGE x5, x8, fl_ldtmp_d (not taken)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 991) (target := 992) (by omega) hpc1 dec_991
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 992..994: x10 = btmpAddr c
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_li_nat_ex (idx := 992) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpc2 dec_992 (by decide) (by decide) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 993) (rd := .x6)
      (by omega) hpc3 dec_993 ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))) hx6_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 994) (rd := .x10)
      (by omega) hpc4 dec_994 ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)))) hx6_4 (by decide)
    -- 995..1000: x11 = bAddr i c
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_ld_ex (regions := regions) (s := s5)
      (idx := 995) (addr := lay.sb + 64) (by omega) hpc5 dec_995
      (by rw [(hr5 .x21 (by decide)).trans ((hr4 .x21 (by decide)).trans ((hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)))),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_5 : rdW s5 (lay.sb + 64) = BitVec.ofNat 64 i := by
      simp only [rdW, MachineState.getMem, hm5, hm4, hm3, hm2, hm1]; exact h64
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_mul_nat_ex (idx := 996) (rd := .x7)
      (by omega) hpc6 dec_996 (hx7_6.trans h64_5)
      ((hr6 .x27 (by decide)).trans ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_add_nat_ex (idx := 997) (rd := .x7)
      (by omega) hpc7 dec_997
      ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))))))
      hx7_7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx28_9, hr9⟩ := step_li_nat_ex (idx := 998) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc8 dec_998 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx28_10, hr10⟩ := step_mul_nat_ex (idx := 999) (rd := .x28)
      (by omega) hpc9 dec_999
      ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232)))))))))
      hx28_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 1000) (rd := .x11)
      (by omega) hpc10 dec_1000 ((hr10 .x7 (by decide)).trans ((hr9 .x7 (by decide)).trans hx7_8)) hx28_10 (by decide)
    -- 1001..1003: bi_sext(btmpAddr c, bAddr i c, FP_L_B, FP_L_BTMP)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1001) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_1001 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 1002) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpc12 dec_1002 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 1003) (target := 773) (rd := .x1) (by omega) hpc13 dec_1003
      (pc_jal_bwd (idx := 1003) (off := 2096232) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hdisj : lay.bAddr i c + 8 * FP_L_B ≤ lay.btmpAddr c := by
      have hrc : i * k + c + 1 ≤ k * k := by
        have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have h1 : (i * k + c + 1) * FP_L_B ≤ k * k * FP_L_B := Nat.mul_le_mul_right _ hrc
      have heq1 : lay.bAddr i c + 8 * FP_L_B = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
        simp only [FPLayout.bAddr, FPLayout.bStride]; ring
      have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
        simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
      simp only [FPLayout.btmpAddr]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.btmpAddr c) (src := lay.bAddr i c) (Ls := FP_L_B) (Ld := FP_L_BTMP) (ret := 1004)
      hbtmp_ok hb_ok.toRead (Or.inr (Or.inr hdisj)) p.hLB_pos (by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega)
      (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega)
      (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)))))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : FPRegs lay s14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.2.2.1).trans ((hr9 r hne.2.2.2.2.2.2.2.1).trans
            ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : FPRegs lay s15 := FPRegs.of_leaf hreg15 hregs14
    -- 1004..1007: c := c + 1; J fl_ldtmp
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
      (idx := 1004) (addr := lay.sb + 232) (by omega) hpc15 dec_1004
      (by rw [hregs15.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_15 : rdW s15 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem15.rdW_eq (by omega) (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        show rdW s14 (lay.sb + 232) = rdW s (lay.sb + 232) from by simp [rdW, MachineState.getMem, hm14_s], h232]
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_addi_nat_ex (idx := 1005) (rd := .x5) (off := 1)
      (by omega) hpc16 dec_1005 (hx5_16.trans h232_15) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
      (idx := 1006) (addr := lay.sb + 232) (by omega) hpc17 dec_1006
      (by rw [(hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans hregs15.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18)
      (idx := 1007) (target := 990) (by omega) hpc18 dec_1007
      (pc_jal_bwd (idx := 1007) (off := 2097084) (target := 990) (by decide) (by decide) (by omega) (by omega))
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r).trans ((hr17 r hne5).trans (hr16 r hne5)))) hregs15
    have hmem_step : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) := by
      have h1 : MemExcept s s15 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; simp only [InRange, FPLayout.btmpAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s15 s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) (lay.btmpAddr (c + 1))) :=
        ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
          (fun a halt hnot => hfr18 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hm19 _)
      exact h1.trans h2
    have hbtmp_c : getS s19 (lay.btmpAddr c) FP_L_BTMP = B ⟨i, hi⟩ ⟨c, hck⟩ := by
      have heq1 : getS s19 (lay.btmpAddr c) FP_L_BTMP = getS s15 (lay.btmpAddr c) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h18 := hfr18 (lay.btmpAddr c + 8 * t) (by have := hbtmp_ok.lt_pow64; omega)
          (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hm19, hm17, hm16] at h18 ⊢; exact h18
      rw [heq1, hsext15 p.hLB_lt_Btmp.le]
      rw [show getS s14 (lay.bAddr i c) FP_L_B = getS s (lay.bAddr i c) FP_L_B from
        getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
      exact hB_mem i c hi hck
    have hmem_step_wide : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.btmpAddr c) lay.dBase) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.btmpAddr, FPLayout.dBase] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ hck
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s19 (by omega) hpc19 hregs19
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64])
      (by rw [show rdW s19 (lay.sb + 232) = rdW s18 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hm19], hwr18, hx5_17])
      (fun r j hr hj => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => by
          intro h; rcases h with h|h
          · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
          · have hrc : r * k + j + 1 ≤ k * k := by
              have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
              omega
            have h1 : (r * k + j) * FP_L_B + t < k * k * FP_L_B := by
              have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
            have hhi : lay.bAddr r j + 8 * t < lay.btmpBase := by
              have heq1 : lay.bAddr r j + 8 * t = lay.bBase + 8 * ((r * k + j) * FP_L_B + t) := by
                simp only [FPLayout.bAddr, FPLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
              omega
            simp only [InRange, FPLayout.btmpAddr] at h; omega)]
        exact hB_mem r j hr hj)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hbtmp_c
        · rw [hmem_step.getS_eq (lay.btmpAddr_ok (by omega)).lt_pow64 (fun w hw => by
            intro h; rcases h with h|h
            · simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.btmpAddr] at h
              have h1 : (t + 1) * (8 * FP_L_BTMP) ≤ c * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hmax : max FP_L_B FP_L_BTMP = FP_L_BTMP := Nat.max_eq_right p.hLB_lt_Btmp.le
    have hr_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_post := (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hr_body := (hr_pre.thenDo r15).thenDo hr_post
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.btmpAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Full verified `fl_ldtmp` (`988..1007` -> `1008`): loads `B[i][0..k-1]` into `B_tmp[0..k-1]`. -/
theorem run_fl_ldtmp {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B : Fin k → Fin k → Int)
    {s : State} {i : Nat} (hi : i < k)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 988))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hB_mem : ∀ r j (hr : r < k) (hj : j < k), getS s (lay.bAddr r j) FP_L_B = B ⟨r, hr⟩ ⟨j, hj⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPLdtmp k) (cyFPLdtmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp_d) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 988) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_988 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 989) (addr := lay.sb + 232) (by omega) hpc1 dec_989
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := fl_ldtmp_loop lay p B hi k 0 s2 (by omega) hpc2 hregs2
    (by rw [hmem2 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64])
    (hwr2.trans hx5_1)
    (fun r j hr hj => by
      rw [hmem2.getS_eq (lay.bAddr_ok hr hj).lt_pow64 (fun t ht => by
        intro h; rcases h with h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · have hrc : r * k + j + 1 ≤ k * k := by
            have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
            omega
          have h1 : (r * k + j) * FP_L_B + t < k * k * FP_L_B := by
            have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
          have hhi : lay.bAddr r j + 8 * t < lay.btmpBase := by
            have heq1 : lay.bAddr r j + 8 * t = lay.bBase + 8 * ((r * k + j) * FP_L_B + t) := by
              simp only [FPLayout.bAddr, FPLayout.bStride]; ring
            have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
              simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
            omega
          simp only [InRange] at h; omega)]
      exact hB_mem r j hr hj)
    (fun t ht => by omega)
  have hmemf' : MemExcept s2 sf (fun a => a = lay.sb + 232 ∨ InRange a lay.btmpBase lay.dBase) :=
    hmemf.mono fun a ha => by
      rcases ha with rfl | ha; · left; rfl
      · right; simpa only [FPLayout.btmpAddr, zero_mul, add_zero] using ha
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPLdtmp; omega) (by unfold cyFPLdtmp; omega), hpcf, hregsf, hmem2.trans hmemf', hdonef⟩

-- =====================================================================
-- 4. Verified `fl_updb` (`1053..1095` -> `1096`)
-- =====================================================================

private theorem fl_updb_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B : Fin k → Fin k → Int)
    {j : Nat} (hj : j < k) (q : Int) (btmp0 : Fin k → Int)
    (hprod_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q * B ⟨j, hj⟩ c ∧
      q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hres_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ btmp0 c - q * B ⟨j, hj⟩ c ∧
      btmp0 c - q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hB_fit_upb : ∀ c : Fin k, -(2 ^ (64 * FP_L_UPB - 1) : Int) ≤ B ⟨j, hj⟩ c ∧
      B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_UPB - 1))
    (hq_fit_upb : -(2 ^ (64 * FP_L_UPB - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_UPB - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb) →
      FPRegs lay s →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      getS s (lay.slot 13) FP_L_BTMP = q →
      (∀ r u (hr : r < k) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ t (ht : t < c), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, by omega⟩ - q * B ⟨j, hj⟩ ⟨t, by omega⟩) →
      (∀ t (_ht1 : c ≤ t) (ht2 : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht2⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (50 + (7 + 9 * FP_L_BTMP) + (120 + 64 * FP_L_UPB + FP_L_UPB * (13 + 21 * FP_L_UPB)) + (4 + 15 * FP_L_BTMP)) + 2)
          (rem * (50 + (7 + 9 * FP_L_BTMP) + (120 + 64 * FP_L_UPB + FP_L_UPB * (13 + 21 * FP_L_UPB)) + (4 + 15 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb_d) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPUpdbMod lay) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩ - q * B ⟨j, hj⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  have hBtmp_le_W : FP_L_BTMP ≤ FP_L_W := p.hLBtmp_le_W
  have hUPB_pos : 0 < FP_L_UPB := by decide
  have hUPB_le_Btmp : FP_L_UPB ≤ FP_L_BTMP := by decide
  have hslot13_U_ok : BufOk regions (lay.slot 13) FP_L_UPB false :=
    ((lay.slot_ok (idx := 13) (w := 1) (by decide)).sub (off := 0) (n := FP_L_UPB) (by decide)).toRead
  have hslot14_U_ok : BufOk regions (lay.slot 14) FP_L_UPB false :=
    ((lay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := FP_L_UPB) (by decide)).toRead
  have hslot16_U_ok : BufOk regions (lay.slot 16) (2 * FP_L_UPB) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_UPB) (by decide)
  have htb_sa_U_ok : BufOk regions (lay.tb + 9 * (8 * FP_L_BTMP)) FP_L_UPB true := by
    have h := (lay.slot_ok (idx := 0) (w := 11) (by decide)).sub (off := 9 * FP_L_BTMP) (n := FP_L_UPB) (by decide)
    have haddr : lay.slot 0 + 8 * (9 * FP_L_BTMP) = lay.tb + 9 * (8 * FP_L_BTMP) := by
      simp only [FPLayout.slot]; ring
    rwa [haddr] at h
  have htb_sb_U_ok : BufOk regions (lay.tb + 10 * (8 * FP_L_BTMP)) FP_L_UPB true := by
    have h := (lay.slot_ok (idx := 0) (w := 11) (by decide)).sub (off := 10 * FP_L_BTMP) (n := FP_L_UPB) (by decide)
    have haddr : lay.slot 0 + 8 * (10 * FP_L_BTMP) = lay.tb + 10 * (8 * FP_L_BTMP) := by
      simp only [FPLayout.slot]; ring
    rwa [haddr] at h
  have hslot13_ok : BufOk regions (lay.slot 13) FP_L_BTMP true :=
    (lay.slot_ok (idx := 13) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by omega) |> fun h => by simpa using h
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_BTMP true :=
    (lay.slot_ok (idx := 14) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by omega) |> fun h => by simpa using h
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_BTMP) true :=
    (lay.slot_ok (idx := 16) (w := 2) (by decide)).sub (off := 0) (n := 2 * FP_L_BTMP) (by omega) |> fun h => by simpa using h
  have hslot16_1_ok : BufOk regions (lay.slot 16) FP_L_BTMP true :=
    (hslot16_ok.sub (off := 0) (n := FP_L_BTMP) (by omega)) |> fun h => by simpa using h
  have htb_sa_ok : BufOk regions (lay.tb + 9 * (8 * FP_L_BTMP)) FP_L_BTMP true := by
    have h := (lay.slot_ok (idx := 0) (w := 11) (by decide)).sub (off := 9 * FP_L_BTMP) (n := FP_L_BTMP) (by omega)
    have haddr : lay.slot 0 + 8 * (9 * FP_L_BTMP) = lay.tb + 9 * (8 * FP_L_BTMP) := by
      simp only [FPLayout.slot]; ring
    rwa [haddr] at h
  have htb_sb_ok : BufOk regions (lay.tb + 10 * (8 * FP_L_BTMP)) FP_L_BTMP true := by
    have h := (lay.slot_ok (idx := 0) (w := 11) (by decide)).sub (off := 10 * FP_L_BTMP) (n := FP_L_BTMP) (by omega)
    have haddr : lay.slot 0 + 8 * (10 * FP_L_BTMP) = lay.tb + 10 * (8 * FP_L_BTMP) := by
      simp only [FPLayout.slot]; ring
    rwa [haddr] at h
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs _ h232 _ _ hdone _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1055) (addr := lay.sb + 232) (by omega) hpc dec_1055
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1056) (target := 1096) (by omega) hpc1 dec_1056
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1056) (off := 160) (target := 1096) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h72 h232 hq_mem hB_mem hdone hrem
    have hck : c < k := by omega
    have hbtmp_ok := lay.btmpAddr_ok hck
    have hb_ok := lay.bAddr_ok hj hck
    -- 1055..1056: LD x5, 232(x21); BGE x5, x8, fl_updb_d (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1055) (addr := lay.sb + 232) (by omega) hpc dec_1055
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1056) (target := 1057) (by omega) hpc1 dec_1056
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 1057..1062: x11 = bAddr j c
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1057) (addr := lay.sb + 72) (by omega) hpc2 dec_1057
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_2 : rdW s2 (lay.sb + 72) = BitVec.ofNat 64 j := by
      simp only [rdW, MachineState.getMem, hm2, hm1]; exact h72
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_mul_nat_ex (idx := 1058) (rd := .x6)
      (by omega) hpc3 dec_1058 (hx6_3.trans h72_2)
      ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_add_nat_ex (idx := 1059) (rd := .x6)
      (by omega) hpc4 dec_1059
      ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19))))
      hx6_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_li_nat_ex (idx := 1060) (rd := .x7) (rd_nat := 8 * FP_L_B)
      (by omega) hpc5 dec_1060 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_mul_nat_ex (idx := 1061) (rd := .x7)
      (by omega) hpc6 dec_1061
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))))))
      hx7_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_add_nat_ex (idx := 1062) (rd := .x11)
      (by omega) hpc7 dec_1062 ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans hx6_5)) hx7_7 (by decide)
    -- 1063..1068: bi_sext(slot 14, bAddr j c, FP_L_B, FP_L_BTMP)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_li_nat_ex (idx := 1063) (rd := .x10) (rd_nat := 14)
      (by omega) hpc8 dec_1063 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_mul_nat_ex (idx := 1064) (rd := .x10)
      (by omega) hpc9 dec_1064 hx10_9
      ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))))) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_add_nat_ex (idx := 1065) (rd := .x10)
      (by omega) hpc10 dec_1065
      ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))
      hx10_10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1066) (rd := .x12) (rd_nat := FP_L_B)
      (by omega) hpc11 dec_1066 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 1067) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpc12 dec_1067 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 1068) (target := 773) (rd := .x1) (by omega) hpc13 dec_1068
      (pc_jal_bwd (idx := 1068) (off := 2095972) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.slot 14) (src := lay.bAddr j c) (Ls := FP_L_B) (Ld := FP_L_BTMP) (ret := 1069)
      hslot14_ok hb_ok.toRead
      (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.bAddr, FPLayout.bBase]; omega)))
      p.hLB_pos hBtmp_pos (by have := p.hW_lt; have := p.hLB_lt_Btmp; omega) (by have := p.hW_lt; omega)
      (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11)))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans hx11_8))))))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : FPRegs lay s14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.2.1).trans
            ((hr8 r hne.2.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : FPRegs lay s15 := FPRegs.of_leaf hreg15 hregs14
    -- 1069..1081: bi_mul_s(slot 16, slot 13, slot 14, FP_L_BTMP) with x18 = 8*FP_L_BTMP, then SLLI x18, x9, 3
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_li_nat_ex (idx := 1069) (rd := .x10) (rd_nat := 16)
      (by omega) hpc15 dec_1069 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_mul_nat_ex (idx := 1070) (rd := .x10)
      (by omega) hpcm1 dec_1070 hx10_m1 ((hrm1 .x18 (by decide)).trans hregs15.hx18) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_add_nat_ex (idx := 1071) (rd := .x10)
      (by omega) hpcm2 dec_1071 ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs15.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_li_nat_ex (idx := 1072) (rd := .x11) (rd_nat := 13)
      (by omega) hpcm3 dec_1072 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_mul_nat_ex (idx := 1073) (rd := .x11)
      (by omega) hpcm4 dec_1073 hx11_m4 ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs15.hx18)))) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_add_nat_ex (idx := 1074) (rd := .x11)
      (by omega) hpcm5 dec_1074 ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs15.hx22))))) hx11_m5 (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_li_nat_ex (idx := 1075) (rd := .x12) (rd_nat := 14)
      (by omega) hpcm6 dec_1075 (by decide) (by decide) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_mul_nat_ex (idx := 1076) (rd := .x12)
      (by omega) hpcm7 dec_1076 hx12_m7 ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs15.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_add_nat_ex (idx := 1077) (rd := .x12)
      (by omega) hpcm8 dec_1077 ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs15.hx22)))))))) hx12_m8 (by decide)
    obtain ⟨m10, rm10, hpcm10, hmm10, hx13_m10, hrm10⟩ := step_li_nat_ex (idx := 1078) (rd := .x13) (rd_nat := FP_L_UPB)
      (by omega) hpcm9 dec_1078 (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx18_m11, hrm11⟩ := step_li_nat_ex (idx := 1079) (rd := .x18) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpcm10 dec_1079 (by decide) (by decide) (by decide)
    obtain ⟨m12, rm12, hpcm12, hmm12, hx1_m12, hrm12⟩ := step_jal_ex (regions := regions) (s := m11)
      (idx := 1080) (target := 269) (rd := .x1) (by omega) hpcm11 dec_1080
      (pc_jal_bwd (idx := 1080) (off := 2093908) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm_m12_15 : m12.mem = s15.mem :=
      hmm12.trans (hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))))
    have hcs_m12_no18 : ∀ r, IsCalleeSaved r → r ≠ .x18 → r ≠ .x1 → m12.getReg r = s15.getReg r := fun r hr hne18 hne1 => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrm12 r hne1).trans ((hrm11 r hne18).trans ((hrm10 r hne.2.2.2).trans ((hrm9 r hne.2.2.1).trans
        ((hrm8 r hne.2.2.1).trans ((hrm7 r hne.2.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.1).trans
          ((hrm4 r hne.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1)))))))))))
    obtain ⟨m13, rm13, hpcm13, hreg_m13, hmem_m13, hmul_m13⟩ := run_bi_mul_s_gen (regions := regions) (s := m12)
      (dst := lay.slot 16) (pa := lay.slot 13) (pb := lay.slot 14) (L := FP_L_UPB) (T := FP_L_BTMP)
      (sb := lay.sb) (tb := lay.tb) (ret := 1081)
      hslot16_U_ok hslot13_U_ok hslot14_U_ok hUPB_le_Btmp htb_sa_U_ok htb_sb_U_ok hhdr
      hUPB_pos (by have := p.hW_lt; omega) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inl (by simp only [FPLayout.tb]; omega))
      hpcm12 hx1_m12
      ((hrm12 .x10 (by decide)).trans ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans hx10_m3)))))))))
      ((hrm12 .x11 (by decide)).trans ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6))))))
      ((hrm12 .x12 (by decide)).trans ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans hx12_m9)))
      ((hrm12 .x13 (by decide)).trans ((hrm11 .x13 (by decide)).trans hx13_m10))
      ((hrm12 .x18 (by decide)).trans hx18_m11)
      ((hcs_m12_no18 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx21)
      ((hcs_m12_no18 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx22)
    -- 1081: SLLI x18, x9, 3 (restores FPRegs!)
    obtain ⟨m14, rm14, hpcm14, hmm14, hx18_m14, hrm14⟩ := step_slli3_nat_ex (idx := 1081) (rd := .x18)
      (by omega) hpcm13 dec_1081 ((hreg_m13 .x9 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx9))
      (by have := p.hW_lt; omega) (by decide)
    have hregs_m14 : FPRegs lay m14 :=
      { hx8 := (hrm14 .x8 (by decide)).trans ((hreg_m13 .x8 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x8 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx8))
        hx9 := (hrm14 .x9 (by decide)).trans ((hreg_m13 .x9 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x9 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx9))
        hx18 := hx18_m14
        hx19 := (hrm14 .x19 (by decide)).trans ((hreg_m13 .x19 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x19 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx19))
        hx20 := (hrm14 .x20 (by decide)).trans ((hreg_m13 .x20 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x20 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx20))
        hx21 := (hrm14 .x21 (by decide)).trans ((hreg_m13 .x21 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x21 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx21))
        hx22 := (hrm14 .x22 (by decide)).trans ((hreg_m13 .x22 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x22 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx22))
        hx23 := (hrm14 .x23 (by decide)).trans ((hreg_m13 .x23 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x23 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx23))
        hx24 := (hrm14 .x24 (by decide)).trans ((hreg_m13 .x24 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x24 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx24))
        hx25 := (hrm14 .x25 (by decide)).trans ((hreg_m13 .x25 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x25 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx25))
        hx26 := (hrm14 .x26 (by decide)).trans ((hreg_m13 .x26 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x26 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx26))
        hx27 := (hrm14 .x27 (by decide)).trans ((hreg_m13 .x27 (by simp [IsCalleeSaved])).trans ((hcs_m12_no18 .x27 (by simp [IsCalleeSaved]) (by decide) (by decide)).trans hregs15.hx27)) }
    -- Exact product value in slot 16 (low FP_L_BTMP limbs)
    have hprod_val : getS m14 (lay.slot 16) FP_L_BTMP = q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
      have h13_btmp : getS m12 (lay.slot 13) FP_L_BTMP = q := by
        rw [show getS m12 (lay.slot 13) FP_L_BTMP = getS s15 (lay.slot 13) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m12_15]]
        rw [hmem15.getS_eq (by have := hslot13_ok.lt_pow64; omega) (Or.inl (by simp only [FPLayout.slot]; omega))]
        rw [show getS s14 (lay.slot 13) FP_L_BTMP = getS s (lay.slot 13) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
        exact hq_mem
      have h13_val : getS m12 (lay.slot 13) FP_L_UPB = q := by
        rw [← h13_btmp]
        exact (getS_trunc_eq (s := m12) (s' := m12) (dst := lay.slot 13) (src := lay.slot 13)
          (Ls := FP_L_BTMP) (Ld := FP_L_UPB) hUPB_pos hUPB_le_Btmp (fun _ _ => rfl)
          (by rw [h13_btmp]; exact hq_fit_upb.1) (by rw [h13_btmp]; exact hq_fit_upb.2))
      have h14_btmp : getS m12 (lay.slot 14) FP_L_BTMP = B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [show getS m12 (lay.slot 14) FP_L_BTMP = getS s15 (lay.slot 14) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m12_15], hsext15 p.hLB_lt_Btmp.le]
        rw [show getS s14 (lay.bAddr j c) FP_L_B = getS s (lay.bAddr j c) FP_L_B from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s]]
        exact hB_mem j c hj hck
      have h14_val : getS m12 (lay.slot 14) FP_L_UPB = B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [← h14_btmp]
        exact (getS_trunc_eq (s := m12) (s' := m12) (dst := lay.slot 14) (src := lay.slot 14)
          (Ls := FP_L_BTMP) (Ld := FP_L_UPB) hUPB_pos hUPB_le_Btmp (fun _ _ => rfl)
          (by rw [h14_btmp]; exact (hB_fit_upb ⟨c, hck⟩).1)
          (by rw [h14_btmp]; exact (hB_fit_upb ⟨c, hck⟩).2))
      have h2L : getS m13 (lay.slot 16) (2 * FP_L_UPB) = q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [hmul_m13, h13_val, h14_val]
      have htrunc := getS_trunc_eq (s := m13) (s' := m14) (dst := lay.slot 16) (src := lay.slot 16)
        (Ls := 2 * FP_L_UPB) (Ld := FP_L_BTMP) hBtmp_pos (by decide)
        (fun t _ => by simp [rdW, MachineState.getMem, hmm14])
        (by rw [h2L]; exact (hprod_fit ⟨c, hck⟩).1) (by rw [h2L]; exact (hprod_fit ⟨c, hck⟩).2)
      rw [htrunc, h2L]
    have hmem_m14_s : MemExcept s m14 (fun a => MulsHdr lay.sb a ∨
        InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨ InRange a (lay.slot 14) (lay.slot 18)) := by
      have h1 : MemExcept s s15 (fun a => MulsHdr lay.sb a ∨
          InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨ InRange a (lay.slot 14) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
      have h2 : MemExcept s15 m14 (fun a => MulsHdr lay.sb a ∨
          InRange a lay.tb (lay.tb + 11 * (8 * FP_L_BTMP)) ∨ InRange a (lay.slot 14) (lay.slot 18)) :=
        ((MemExcept.of_mem_eq hm_m12_15 _).trans (hmem_m13.mono fun a ha => by
          rcases ha with h|h|h
          · right; right; simp only [InRange, FPLayout.slot] at h ⊢; omega
          · left; exact h
          · right; left; simp only [InRange] at h ⊢; omega)).trans (MemExcept.of_mem_eq hmm14 _)
      exact h1.trans h2
    -- 1082..1091: bi_sub(btmpAddr c, btmpAddr c, slot 16, FP_L_BTMP)
    obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := m14)
      (idx := 1082) (addr := lay.sb + 232) (by omega) hpcm14 dec_1082
      (by rw [hregs_m14.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_m14 : rdW m14 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem_m14_s (lay.sb + 232) (by omega) (by
        simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.tb]; rintro (h|h)
        · rcases h with h|h|h|h <;> omega
        · omega), h232]
    obtain ⟨u2, ru2, hpcu2, hmu2, hx6_u2, hru2⟩ := step_li_nat_ex (idx := 1083) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpcu1 dec_1083 (by decide) (by decide) (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx6_u3, hru3⟩ := step_mul_nat_ex (idx := 1084) (rd := .x6)
      (by omega) hpcu2 dec_1084 ((hru2 .x5 (by decide)).trans (hx5_u1.trans h232_m14)) hx6_u2 (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx10_u4, hru4⟩ := step_add_nat_ex (idx := 1085) (rd := .x10)
      (by omega) hpcu3 dec_1085 ((hru3 .x20 (by decide)).trans ((hru2 .x20 (by decide)).trans ((hru1 .x20 (by decide)).trans hregs_m14.hx20))) hx6_u3 (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx11_u5, hru5⟩ := step_addi_nat_ex (idx := 1086) (rd := .x11) (off := 0)
      (by omega) hpcu4 dec_1086 hx10_u4 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_li_nat_ex (idx := 1087) (rd := .x12) (rd_nat := 16)
      (by omega) hpcu5 dec_1087 (by decide) (by decide) (by decide)
    obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_mul_nat_ex (idx := 1088) (rd := .x12)
      (by omega) hpcu6 dec_1088 hx12_u6
      ((hru6 .x18 (by decide)).trans ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_m14.hx18)))))) (by decide)
    obtain ⟨u8, ru8, hpcu8, hmu8, hx12_u8, hru8⟩ := step_add_nat_ex (idx := 1089) (rd := .x12)
      (by omega) hpcu7 dec_1089
      ((hru7 .x22 (by decide)).trans ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hregs_m14.hx22)))))))
      hx12_u7 (by decide)
    obtain ⟨u9, ru9, hpcu9, hmu9, hx13_u9, hru9⟩ := step_li_nat_ex (idx := 1090) (rd := .x13) (rd_nat := FP_L_BTMP)
      (by omega) hpcu8 dec_1090 (by decide) (by decide) (by decide)
    obtain ⟨u10, ru10, hpcu10, hmu10, hx1_u10, hru10⟩ := step_jal_ex (regions := regions) (s := u9)
      (idx := 1091) (target := 151) (rd := .x1) (by omega) hpcu9 dec_1091
      (pc_jal_bwd (idx := 1091) (off := 2093392) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmu10_m14 : u10.mem = m14.mem :=
      hmu10.trans (hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1))))))))
    obtain ⟨u11, ru11, hpcu11, hreg_u11, hmem_u11, hsub_u11⟩ := run_bi_sub (regions := regions) (s := u10)
      (dst := lay.btmpAddr c) (pa := lay.btmpAddr c) (pb := lay.slot 16) (L := FP_L_BTMP) (ret := 1092)
      hbtmp_ok hbtmp_ok.toRead hslot16_1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcu10 hx1_u10
      ((hru10 .x10 (by decide)).trans ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans hx10_u4))))))
      (((hru10 .x11 (by decide)).trans ((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans hx11_u5))))) |>.trans (by simp [FPLayout.btmpAddr]))
      ((hru10 .x12 (by decide)).trans ((hru9 .x12 (by decide)).trans hx12_u8))
      ((hru10 .x13 (by decide)).trans hx13_u9)
    have hregs_u10 : FPRegs lay u10 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru10 r hne.2.2.2.2.2.2).trans ((hru9 r hne.2.2.2.2.2.1).trans ((hru8 r hne.2.2.2.2.1).trans
          ((hru7 r hne.2.2.2.2.1).trans ((hru6 r hne.2.2.2.2.1).trans ((hru5 r hne.2.2.2.1).trans
            ((hru4 r hne.2.2.1).trans ((hru3 r hne.2.1).trans ((hru2 r hne.2.1).trans (hru1 r hne.1)))))))))) hregs_m14
    have hregs_u11 : FPRegs lay u11 := FPRegs.of_leaf hreg_u11 hregs_u10
    -- 1092..1095: c := c + 1; J fl_updb
    obtain ⟨u12, ru12, hpcu12, hmu12, hx5_u12, hru12⟩ := step_ld_ex (regions := regions) (s := u11)
      (idx := 1092) (addr := lay.sb + 232) (by omega) hpcu11 dec_1092
      (by rw [hregs_u11.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_u11 : rdW u11 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem_u11.rdW_eq (by omega) (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        show rdW u10 (lay.sb + 232) = rdW m14 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hmu10_m14], h232_m14]
    obtain ⟨u13, ru13, hpcu13, hmu13, hx5_u13, hru13⟩ := step_addi_nat_ex (idx := 1093) (rd := .x5) (off := 1)
      (by omega) hpcu12 dec_1093 (hx5_u12.trans h232_u11) (by decide) (by decide) (by decide)
    obtain ⟨u14, ru14, hpcu14, hwr_u14, hfr_u14, hru14⟩ := step_sd_ex (regions := regions) (s := u13)
      (idx := 1094) (addr := lay.sb + 232) (by omega) hpcu13 dec_1094
      (by rw [(hru13 .x21 (by decide)).trans ((hru12 .x21 (by decide)).trans hregs_u11.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨u15, ru15, hpcu15, hmu15, hru15⟩ := step_j_ex (regions := regions) (s := u14)
      (idx := 1095) (target := 1055) (by omega) hpcu14 dec_1095
      (pc_jal_bwd (idx := 1095) (off := 2096992) (target := 1055) (by decide) (by decide) (by omega) (by omega))
    have hregs_u15 : FPRegs lay u15 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru15 r).trans ((hru14 r).trans ((hru13 r hne5).trans (hru12 r hne5)))) hregs_u11
    have hmem_step : MemExcept s u15 (FPUpdbMod lay) := by
      have h1 : MemExcept s m14 (FPUpdbMod lay) := hmem_m14_s.mono fun a ha => by
        rcases ha with h|h|h
        · right; left; exact h
        · right; right; left; exact h
        · right; right; right; left; exact h
      have h2 : MemExcept m14 u11 (FPUpdbMod lay) := (MemExcept.of_mem_eq hmu10_m14 _).trans
        ((MemExcept.of_memOnlyIn_range hmem_u11).mono fun a ha => by
          right; right; right; right; simp only [InRange, FPLayout.btmpAddr, FPLayout.dBase] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ hck
          rw [Nat.add_mul, one_mul] at h1; omega)
      have h3 : MemExcept u11 u15 (FPUpdbMod lay) :=
        ((MemExcept.of_mem_eq (hmu13.trans hmu12) _).trans
          (fun a halt hnot => hfr_u14 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmu15 _)
      exact (h1.trans h2).trans h3
    have hbtmp_c_new : getS u15 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ - q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
      have h_u10_c : getS u10 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ := by
        rw [getS_of_mem_eq hmu10_m14]
        rw [hmem_m14_s.getS_eq hbtmp_ok.lt_pow64 (fun t ht => by
          intro h; rcases h with h|h|h
          · simp only [MulsHdr, InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase] at h; omega)]
        exact hrem c le_rfl hck
      have h_u10_p : getS u10 (lay.slot 16) FP_L_BTMP = q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
        rw [show getS u10 (lay.slot 16) FP_L_BTMP = getS m14 (lay.slot 16) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu10_m14]]
        exact hprod_val
      have h_u11 : getS u11 (lay.btmpAddr c) FP_L_BTMP = btmp0 ⟨c, hck⟩ - q * B ⟨j, hj⟩ ⟨c, hck⟩ := by
        have h := getS_sub_of_mod hBtmp_pos hsub_u11
          (by rw [h_u10_c, h_u10_p]; exact (hres_fit ⟨c, hck⟩).1)
          (by rw [h_u10_c, h_u10_p]; exact (hres_fit ⟨c, hck⟩).2)
        rwa [h_u10_c, h_u10_p] at h
      have h_u15 : getS u15 (lay.btmpAddr c) FP_L_BTMP = getS u11 (lay.btmpAddr c) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h14 := hfr_u14 (lay.btmpAddr c + 8 * t) (by have := hbtmp_ok.lt_pow64; omega)
          (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu15, hmu13, hmu12] at h14 ⊢; exact h14
      rw [h_u15, h_u11]
    have hq_u15 : getS u15 (lay.slot 13) FP_L_BTMP = q := by
      -- slot 13 is untouched by s15 (slot 14), m13 (slot 16..17, sa/sb <= slot 11), u11 (btmpAddr c), u14 (sb+232)
      have heq1 : getS m14 (lay.slot 13) FP_L_BTMP = getS s15 (lay.slot 13) FP_L_BTMP := by
        rw [show getS m14 (lay.slot 13) FP_L_BTMP = getS m13 (lay.slot 13) FP_L_BTMP from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmm14]]
        rw [hmem_m13.getS_eq (by have := hslot13_ok.lt_pow64; have := p.hLBtmp_le_W; omega) (fun t ht => by
          intro h; rcases h with h|h|h
          · simp only [InRange, FPLayout.slot] at h; omega
          · simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega
          · simp only [InRange, FPLayout.slot] at h; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m12_15]
      have heq2 : getS s15 (lay.slot 13) FP_L_BTMP = q := by
        rw [hmem15.getS_eq (by have := hslot13_ok.lt_pow64; omega) (Or.inl (by simp only [FPLayout.slot]; omega)),
          show getS s14 (lay.slot 13) FP_L_BTMP = getS s (lay.slot 13) FP_L_BTMP from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm14_s], hq_mem]
      have heq3 : getS u15 (lay.slot 13) FP_L_BTMP = getS m14 (lay.slot 13) FP_L_BTMP := by
        apply getS_congr; intro t ht
        have h14 := hfr_u14 (lay.slot 13 + 8 * t) (by have := hslot13_ok.lt_pow64; omega)
          (by simp only [FPLayout.slot, FPLayout.tb]; omega)
        have h11 := hmem_u11.rdW_eq (a := lay.slot 13 + 8 * t) (by have := hslot13_ok.lt_pow64; omega)
          (Or.inl (by simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase]; have := p.hLBtmp_le_W; omega))
        rw [rdW_of_mem_eq hmu15 _, h14, rdW_of_mem_eq (hmu13.trans hmu12) _, h11, rdW_of_mem_eq hmu10_m14 _]
      rw [heq3, heq1, heq2]
    have hbtmp_other : ∀ t (ht : t < k), t ≠ c → getS u15 (lay.btmpAddr t) FP_L_BTMP = getS s (lay.btmpAddr t) FP_L_BTMP := by
      intro t ht hne
      have h1 : getS u15 (lay.btmpAddr t) FP_L_BTMP = getS u11 (lay.btmpAddr t) FP_L_BTMP := by
        apply getS_congr; intro w hw
        have h14 := hfr_u14 (lay.btmpAddr t + 8 * w) (by have := (lay.btmpAddr_ok ht).lt_pow64; omega)
          (by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu15, hmu13, hmu12] at h14 ⊢; exact h14
      have h2 : getS u11 (lay.btmpAddr t) FP_L_BTMP = getS m14 (lay.btmpAddr t) FP_L_BTMP := by
        rw [hmem_u11.getS_eq (by have := (lay.btmpAddr_ok ht).lt_pow64; omega) (by
          simp only [FPLayout.btmpAddr]
          by_cases hlt : t < c
          · left; have h1 := Nat.mul_le_mul_right (8 * FP_L_BTMP) (show t + 1 ≤ c by omega); rw [Nat.add_mul, one_mul] at h1; omega
          · right; have h1 := Nat.mul_le_mul_right (8 * FP_L_BTMP) (show c + 1 ≤ t by omega); rw [Nat.add_mul, one_mul] at h1; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu10_m14]
      have h3 : getS m14 (lay.btmpAddr t) FP_L_BTMP = getS s (lay.btmpAddr t) FP_L_BTMP :=
        hmem_m14_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase] at h; omega)
      rw [h1, h2, h3]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) u15 (by omega) hpcu15 hregs_u15
      (by rw [hmem_step (lay.sb + 72) (by omega) (by
        simp only [FPUpdbMod, MulsHdr, InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
        rintro (h|h|h|h|h) <;> omega), h72])
      (by rw [show rdW u15 (lay.sb + 232) = rdW u14 (lay.sb + 232) from by simp [rdW, MachineState.getMem, hmu15], hwr_u14, hx5_u13])
      hq_u15
      (fun r u hr hu => by
        rw [hmem_step.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun w hw => by
          intro h
          have hru : r * k + u + 1 ≤ k * k := by
            have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
            omega
          have h1 : (r * k + u) * FP_L_B + w < k * k * FP_L_B := by
            have := Nat.mul_le_mul_right FP_L_B hru; rw [Nat.add_mul, one_mul] at this; omega
          have hhi : lay.bAddr r u + 8 * w < lay.btmpBase := by
            have heq1 : lay.bAddr r u + 8 * w = lay.bBase + 8 * ((r * k + u) * FP_L_B + w) := by
              simp only [FPLayout.bAddr, FPLayout.bStride]; ring
            have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
              simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
            omega
          simp only [FPUpdbMod, MulsHdr, InRange, FPLayout.slot, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h hhi
          rcases h with h|h|h|h|h <;> omega)]
        exact hB_mem r u hr hu)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hbtmp_c_new
        · rw [hbtmp_other t (by omega) htc]; exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hbtmp_other t ht2 (by omega)]; exact hrem t (by omega) ht2)
    have hmax : max FP_L_B FP_L_BTMP = FP_L_BTMP := Nat.max_eq_right p.hLB_lt_Btmp.le
    have hr1_14 := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hrm1_12 := (((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10)).thenDo (GuardedRunsLe.of_exact rm11)).thenDo (GuardedRunsLe.of_exact rm12)
    have hru1_10 := (((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)).thenDo (GuardedRunsLe.of_exact ru10)
    have hru12_15 := (((GuardedRunsLe.of_exact ru12).thenDo (GuardedRunsLe.of_exact ru13)).thenDo (GuardedRunsLe.of_exact ru14)).thenDo (GuardedRunsLe.of_exact ru15)
    have hr_body := (((((hr1_14.thenDo r15).thenDo hrm1_12).thenDo rm13).thenDo (GuardedRunsLe.of_exact rm14)).thenDo (hru1_10.thenDo ru11)).thenDo hru12_15
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hdonef⟩

/-- Full verified `fl_updb` (`1053..1095` -> `1096`). -/
theorem run_fl_updb {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B : Fin k → Fin k → Int)
    {s : State} {j : Nat} (hj : j < k) (q : Int) (btmp0 : Fin k → Int)
    (hprod_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q * B ⟨j, hj⟩ c ∧
      q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hres_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ btmp0 c - q * B ⟨j, hj⟩ c ∧
      btmp0 c - q * B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_BTMP - 1))
    (hB_fit_upb : ∀ c : Fin k, -(2 ^ (64 * FP_L_UPB - 1) : Int) ≤ B ⟨j, hj⟩ c ∧
      B ⟨j, hj⟩ c < 2 ^ (64 * FP_L_UPB - 1))
    (hq_fit_upb : -(2 ^ (64 * FP_L_UPB - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_UPB - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1053))
    (hregs : FPRegs lay s)
    (h72 : rdW s (lay.sb + 72) = BitVec.ofNat 64 j)
    (hq_mem : getS s (lay.slot 13) FP_L_BTMP = q)
    (hB_mem : ∀ r u (hr : r < k) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B ⟨r, hr⟩ ⟨u, hu⟩)
    (hbtmp_mem : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPUpdb k) (cyFPUpdb k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb_d) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPUpdbMod lay) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = btmp0 ⟨t, ht⟩ - q * B ⟨j, hj⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1053) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1053 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1054) (addr := lay.sb + 232) (by omega) hpc1 dec_1054
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (FPUpdbMod lay) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  have hmem2_eq : MemExcept s s2 (fun a => a = lay.sb + 232) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_updb_loop lay p B hj q btmp0 hprod_fit hres_fit hB_fit_upb hq_fit_upb k 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2_eq (lay.sb + 72) (by omega) (by omega), h72])
      (hwr2.trans hx5_1)
      (by rw [hmem2_eq.getS_eq (by have := (lay.slot_ok (idx := 13) (w := 1) (by decide)).lt_pow64; have := p.hLBtmp_le_W; omega) (fun t _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), hq_mem])
      (fun r u hr hu => by rw [hmem2_eq.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r u hr hu)
      (fun t ht => by omega)
      (fun t _ ht => by rw [hmem2_eq.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hbtmp_mem t ht)
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPUpdb; omega) (by unfold cyFPUpdb; omega), hpcf, hregsf, hmem2.trans hmemf, hdonef⟩

-- =====================================================================
-- 5. Verified `fl_updm` (`1096..1137` -> `1138`)
-- =====================================================================

private theorem fl_updm_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (MU : Nat → Nat → Int)
    {j : Nat} (hj : j < k) (q : Int) (MU_cur : Nat → Int)
    (hprod_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hres_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧ MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hq_fit : -(2 ^ (64 * FP_L_UPDM - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_UPDM - 1))
    (hMU_fit : ∀ l < j, -(2 ^ (64 * FP_L_UPDM - 1) : Int) ≤ MU j l ∧ MU j l < 2 ^ (64 * FP_L_UPDM - 1)) :
    ∀ (rem l : Nat) (s : State),
      l + rem = j →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updm) →
      FPRegs lay s →
      rdW s (lay.sb + 72) = BitVec.ofNat 64 j →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 l →
      getS s (lay.slot 4) FP_L_W = q →
      (∀ t < j, getS s (lay.muAddr j t) FP_L_MU = MU j t) →
      (∀ t < l, getS s (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) →
      (∀ t, l ≤ t → t < j → getS s (lay.muRowAddr t) FP_L_W = MU_cur t) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_UPDM + FP_L_UPDM * (13 + 21 * FP_L_UPDM)) + (4 + 15 * FP_L_W)) + 3)
          (rem * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_UPDM + FP_L_UPDM * (13 + 21 * FP_L_UPDM)) + (4 + 15 * FP_L_W)) + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srn) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPUpdmMod lay j) ∧
        (∀ t < j, getS sf (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hj_lt63 : j < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hLMU_pos : 0 < FP_L_MU := by have := p.hP_lt_LMU; omega
  have hLU_pos : 0 < FP_L_UPDM := by decide
  have hLU_le_W : FP_L_UPDM ≤ FP_L_W := by decide
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W true := by simpa using lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_W true := by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot16_1_ok : BufOk regions (lay.slot 16) FP_L_W true := by simpa using lay.slot_ok (idx := 16) (w := 1) (by decide)
  intro rem
  induction rem with
  | zero =>
    intro l s hl hpc hregs h72 h80 _ _ hdone _
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1098) (addr := lay.sb + 80) (by omega) hpc dec_1098
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1099) (addr := lay.sb + 72) (by omega) hpc1 dec_1099
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_1 : rdW s1 (lay.sb + 72) = BitVec.ofNat 64 j := by simp only [rdW, MachineState.getMem, hm1]; exact h72
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1100) (target := 1138) (by omega) hpc2 dec_1100
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2.trans h72_1, bv64_bge_true_of_ge (i := l) (L := j) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 1100) (off := 152) (target := 1138) (by decide) (by omega)))
    refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs,
      MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, fun t ht => by
        rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)) _ _]
        exact hdone t (by omega)⟩
  | succ rem ih =>
    intro l s hl hpc hregs h72 h80 hq_mem hMU_mem hdone hrem
    have hlj : l < j := by omega
    have hlk : l < k := by omega
    have hmu_ok := lay.muAddr_ok hj hlj
    have hmur_ok := lay.muRowAddr_ok hlk
    -- 1098..1100: LD x5, 80(x21); LD x6, 72(x21); BGE x5, x6, fl_srn (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1098) (addr := lay.sb + 80) (by omega) hpc dec_1098
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1099) (addr := lay.sb + 72) (by omega) hpc1 dec_1099
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_1 : rdW s1 (lay.sb + 72) = BitVec.ofNat 64 j := by simp only [rdW, MachineState.getMem, hm1]; exact h72
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1100) (target := 1101) (by omega) hpc2 dec_1100
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2.trans h72_1, bv64_bge_false_of_lt hlj hj_lt63, hpc2, pc_add4]; rfl)
    -- 1101..1107: x11 = lay.muAddr j l
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 1101) (rd := .x7)
      (by omega) hpc3 dec_1101 ((hr3 .x6).trans (hx6_2.trans h72_1)) (by omega) (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 1102) (rd := .x7)
      (by omega) hpc4 dec_1102 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans (hx6_2.trans h72_1))) hx7_4 (by decide)
    have hjj_lt : j * (j - 1) < 2 ^ 64 := by
      have h1 : j * (j - 1) ≤ FP_N * FP_N := Nat.mul_le_mul (by have := lay.hkN; omega) (by have := lay.hkN; omega)
      have := p.hN_lt
      have : FP_N * FP_N < 2 ^ 40 := by nlinarith
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 1103) (rd := .x7)
      (by omega) hpc5 dec_1103 hx7_5 hjj_lt (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 1104) (rd := .x7)
      (by omega) hpc6 dec_1104 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans ((hr2 .x5 (by decide)).trans (hx5_1.trans h80)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ := step_li_nat_ex (idx := 1105) (rd := .x11) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_1105 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 1106) (rd := .x7)
      (by omega) hpc8 dec_1106 ((hr8 .x7 (by decide)).trans hx7_7) hx11_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (idx := 1107) (rd := .x11)
      (by omega) hpc9 dec_1107
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    -- 1108..1113: bi_sext(slot 14, muAddr j l, FP_L_MU, FP_L_W)
    obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ := step_li_nat_ex (idx := 1108) (rd := .x10) (rd_nat := 14)
      (by omega) hpc10 dec_1108 (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ := step_mul_nat_ex (idx := 1109) (rd := .x10)
      (by omega) hpc11 dec_1109 hx10_11
      ((hr11 .x18 (by decide)).trans ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))))))))) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_add_nat_ex (idx := 1110) (rd := .x10)
      (by omega) hpc12 dec_1110
      ((hr12 .x22 (by decide)).trans ((hr11 .x22 (by decide)).trans ((hr10 .x22 (by decide)).trans ((hr9 .x22 (by decide)).trans ((hr8 .x22 (by decide)).trans ((hr7 .x22 (by decide)).trans ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22))))))))))))
      hx10_12 (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 1111) (rd := .x12) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_1111 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_addi_nat_ex (idx := 1112) (rd := .x13) (off := 0)
      (by omega) hpc14 dec_1112
      ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9))))))))))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (regions := regions) (s := s15)
      (idx := 1113) (target := 773) (rd := .x1) (by omega) hpc15 dec_1113
      (pc_jal_bwd (idx := 1113) (off := 2095792) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm16_s : s16.mem = s.mem :=
      hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))))
    have hregs16 : FPRegs lay s16 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 r hne.2.2.2.2.2.2.2).trans ((hr15 r hne.2.2.2.2.2.2.1).trans ((hr14 r hne.2.2.2.2.2.1).trans
          ((hr13 r hne.2.2.2.1).trans ((hr12 r hne.2.2.2.1).trans ((hr11 r hne.2.2.2.1).trans
            ((hr10 r hne.2.2.2.2.1).trans ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.2.2.1).trans
              ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans ((hr5 r hne.2.2.1).trans
                ((hr4 r hne.2.2.1).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1)))))))))))))))) hregs
    obtain ⟨s17, r17, hpc17, hreg17, hmem17, _, hsext17, _⟩ := run_bi_sext (regions := regions) (s := s16)
      (dst := lay.slot 14) (src := lay.muAddr j l) (Ls := FP_L_MU) (Ld := FP_L_W) (ret := 1114)
      hslot14_ok hmu_ok.toRead
      (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      hLMU_pos hW_pos (by have := p.hLMU_le_W; have := p.hW_lt; omega) (by have := p.hW_lt; omega)
      (by omega) hpc16 hx1_16
      ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13)))
      ((hr16 .x11 (by decide)).trans ((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))))))
      ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans hx12_14))
      ((hr16 .x13 (by decide)).trans (by simpa using hx13_15))
    have hregs17 : FPRegs lay s17 := FPRegs.of_leaf hreg17 hregs16
    -- 1114..1124: bi_mul_s(slot 16, slot 4, slot 14, FP_L_W)
    obtain ⟨m1, rm1, hpcm1, hmm1, hx10_m1, hrm1⟩ := step_li_nat_ex (idx := 1114) (rd := .x10) (rd_nat := 16)
      (by omega) hpc17 dec_1114 (by decide) (by decide) (by decide)
    obtain ⟨m2, rm2, hpcm2, hmm2, hx10_m2, hrm2⟩ := step_mul_nat_ex (idx := 1115) (rd := .x10)
      (by omega) hpcm1 dec_1115 hx10_m1 ((hrm1 .x18 (by decide)).trans hregs17.hx18) (by decide)
    obtain ⟨m3, rm3, hpcm3, hmm3, hx10_m3, hrm3⟩ := step_add_nat_ex (idx := 1116) (rd := .x10)
      (by omega) hpcm2 dec_1116 ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22)) hx10_m2 (by decide)
    obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_li_nat_ex (idx := 1117) (rd := .x11) (rd_nat := 4)
      (by omega) hpcm3 dec_1117 (by decide) (by decide) (by decide)
    obtain ⟨m5, rm5, hpcm5, hmm5, hx11_m5, hrm5⟩ := step_mul_nat_ex (idx := 1118) (rd := .x11)
      (by omega) hpcm4 dec_1118 hx11_m4 ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs17.hx18)))) (by decide)
    obtain ⟨m6, rm6, hpcm6, hmm6, hx11_m6, hrm6⟩ := step_add_nat_ex (idx := 1119) (rd := .x11)
      (by omega) hpcm5 dec_1119 ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22))))) hx11_m5 (by decide)
    obtain ⟨m7, rm7, hpcm7, hmm7, hx12_m7, hrm7⟩ := step_li_nat_ex (idx := 1120) (rd := .x12) (rd_nat := 14)
      (by omega) hpcm6 dec_1120 (by decide) (by decide) (by decide)
    obtain ⟨m8, rm8, hpcm8, hmm8, hx12_m8, hrm8⟩ := step_mul_nat_ex (idx := 1121) (rd := .x12)
      (by omega) hpcm7 dec_1121 hx12_m7 ((hrm7 .x18 (by decide)).trans ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs17.hx18))))))) (by decide)
    obtain ⟨m9, rm9, hpcm9, hmm9, hx12_m9, hrm9⟩ := step_add_nat_ex (idx := 1122) (rd := .x12)
      (by omega) hpcm8 dec_1122 ((hrm8 .x22 (by decide)).trans ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs17.hx22)))))))) hx12_m8 (by decide)
    obtain ⟨m10, rm10, hpcm10, hmm10, hx13_m10, hrm10⟩ := step_li_nat_ex (idx := 1123) (rd := .x13) (rd_nat := FP_L_UPDM)
      (by omega) hpcm9 dec_1123 (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hpcm11, hmm11, hx1_m11, hrm11⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 1124) (target := 269) (rd := .x1) (by omega) hpcm10 dec_1124
      (pc_jal_bwd (idx := 1124) (off := 2093732) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm_m11_17 : m11.mem = s17.mem :=
      hmm11.trans (hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1)))))))))
    have hregs_m11 : FPRegs lay m11 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrm11 r hne.2.2.2.2).trans ((hrm10 r hne.2.2.2.1).trans ((hrm9 r hne.2.2.1).trans
          ((hrm8 r hne.2.2.1).trans ((hrm7 r hne.2.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.1).trans
            ((hrm4 r hne.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1))))))))))) hregs17
    have hslot16_U : BufOk regions (lay.slot 16) (2 * FP_L_UPDM) true :=
      hslot16_ok.sub (off := 0) (n := 2 * FP_L_UPDM) (by decide)
    have hslot4_U : BufOk regions (lay.slot 4) FP_L_UPDM false :=
      (hslot4_ok.sub (off := 0) (n := FP_L_UPDM) (by decide)).toRead
    have hslot14_U : BufOk regions (lay.slot 14) FP_L_UPDM false :=
      (hslot14_ok.sub (off := 0) (n := FP_L_UPDM) (by decide)).toRead
    have hslot9_U : BufOk regions (lay.tb + 9 * (8 * FP_L_W)) FP_L_UPDM true :=
      hslot9_ok.sub (off := 0) (n := FP_L_UPDM) (by decide)
    have hslot10_U : BufOk regions (lay.tb + 10 * (8 * FP_L_W)) FP_L_UPDM true :=
      hslot10_ok.sub (off := 0) (n := FP_L_UPDM) (by decide)
    obtain ⟨m12, rm12, hpcm12, hreg_m12, hmem_m12, hmul_m12⟩ := run_bi_mul_s_gen (regions := regions) (s := m11)
      (dst := lay.slot 16) (pa := lay.slot 4) (pb := lay.slot 14) (L := FP_L_UPDM) (T := FP_L_W)
      (sb := lay.sb) (tb := lay.tb) (ret := 1125)
      hslot16_U hslot4_U hslot14_U hLU_le_W hslot9_U hslot10_U hhdr
      hLU_pos (by have := p.hW_lt; omega) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.slot]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inl (by simp only [FPLayout.tb]; omega))
      hpcm11 hx1_m11
      ((hrm11 .x10 (by decide)).trans ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans ((hrm8 .x10 (by decide)).trans ((hrm7 .x10 (by decide)).trans ((hrm6 .x10 (by decide)).trans ((hrm5 .x10 (by decide)).trans ((hrm4 .x10 (by decide)).trans hx10_m3))))))))
      ((hrm11 .x11 (by decide)).trans ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans hx11_m6)))))
      ((hrm11 .x12 (by decide)).trans ((hrm10 .x12 (by decide)).trans hx12_m9))
      ((hrm11 .x13 (by decide)).trans (by simpa using hx13_m10))
      hregs_m11.hx18 hregs_m11.hx21 hregs_m11.hx22
    have hregs_m12 : FPRegs lay m12 := FPRegs.of_calleeSaved hreg_m12 hregs_m11
    have hmem_m12_s : MemExcept s m12 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) := by
      have h1 : MemExcept s s17 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm16_s _).trans ((MemExcept.of_memOnlyIn_range hmem17).mono fun a ha => by
          right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
      have h2 : MemExcept s17 m12 (fun a => MulsHdr lay.sb a ∨ InRange a (lay.slot 9) (lay.slot 18)) :=
        (MemExcept.of_mem_eq hm_m11_17 _).trans (hmem_m12.mono fun a ha => by
          rcases ha with h|h|h
          · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
          · left; exact h
          · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
      exact h1.trans h2
    have hprod_val : getS m12 (lay.slot 16) FP_L_W = q * MU j l := by
      have h4_val_W : getS m11 (lay.slot 4) FP_L_W = q := by
        rw [show getS m11 (lay.slot 4) FP_L_W = getS s17 (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m11_17]]
        rw [hmem17.getS_eq (by have := hslot4_ok.lt_pow64; omega) (Or.inl (by simp only [FPLayout.slot]; omega))]
        rw [show getS s16 (lay.slot 4) FP_L_W = getS s (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm16_s]]
        exact hq_mem
      have h4_val : getS m11 (lay.slot 4) FP_L_UPDM = q := by
        have h := getS_trunc_eq (s := m11) (s' := m11) (dst := lay.slot 4) (src := lay.slot 4)
          (Ls := FP_L_W) (Ld := FP_L_UPDM) hLU_pos hLU_le_W (fun _ _ => rfl)
          (by rw [h4_val_W]; exact hq_fit.1) (by rw [h4_val_W]; exact hq_fit.2)
        exact h.trans h4_val_W
      have h14_val_W : getS m11 (lay.slot 14) FP_L_W = MU j l := by
        rw [show getS m11 (lay.slot 14) FP_L_W = getS s17 (lay.slot 14) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_m11_17], hsext17 p.hLMU_le_W]
        rw [show getS s16 (lay.muAddr j l) FP_L_MU = getS s (lay.muAddr j l) FP_L_MU from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm16_s]]
        exact hMU_mem l hlj
      have h14_val : getS m11 (lay.slot 14) FP_L_UPDM = MU j l := by
        have h := getS_trunc_eq (s := m11) (s' := m11) (dst := lay.slot 14) (src := lay.slot 14)
          (Ls := FP_L_W) (Ld := FP_L_UPDM) hLU_pos hLU_le_W (fun _ _ => rfl)
          (by rw [h14_val_W]; exact (hMU_fit l hlj).1) (by rw [h14_val_W]; exact (hMU_fit l hlj).2)
        exact h.trans h14_val_W
      have h2LU : getS m12 (lay.slot 16) (2 * FP_L_UPDM) = q * MU j l := by rw [hmul_m12, h4_val, h14_val]
      have htrunc := getS_trunc_eq (s := m12) (s' := m12) (dst := lay.slot 16) (src := lay.slot 16)
        (Ls := 2 * FP_L_UPDM) (Ld := FP_L_W) hW_pos (by decide) (fun _ _ => rfl)
        (by rw [h2LU]; exact (hprod_fit l hlj).1) (by rw [h2LU]; exact (hprod_fit l hlj).2)
      rw [htrunc, h2LU]
    -- 1125..1133: bi_sub(muRowAddr l, muRowAddr l, slot 16, FP_L_W)
    obtain ⟨u1, ru1, hpcu1, hmu1, hx5_u1, hru1⟩ := step_ld_ex (regions := regions) (s := m12)
      (idx := 1125) (addr := lay.sb + 80) (by omega) hpcm12 dec_1125
      (by rw [hregs_m12.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_m12 : rdW m12 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hmem_m12_s (lay.sb + 80) (by omega) (by
        simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.tb]; rintro (h|h)
        · rcases h with h|h|h|h <;> omega
        · omega), h80]
    obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_mul_nat_ex (idx := 1126) (rd := .x5)
      (by omega) hpcu1 dec_1126 (hx5_u1.trans h80_m12) ((hru1 .x18 (by decide)).trans hregs_m12.hx18) (by decide)
    obtain ⟨u3, ru3, hpcu3, hmu3, hx10_u3, hru3⟩ := step_add_nat_ex (idx := 1127) (rd := .x10)
      (by omega) hpcu2 dec_1127 ((hru2 .x25 (by decide)).trans ((hru1 .x25 (by decide)).trans hregs_m12.hx25)) hx5_u2 (by decide)
    obtain ⟨u4, ru4, hpcu4, hmu4, hx11_u4, hru4⟩ := step_addi_nat_ex (idx := 1128) (rd := .x11) (off := 0)
      (by omega) hpcu3 dec_1128 hx10_u3 (by decide) (by decide) (by decide)
    obtain ⟨u5, ru5, hpcu5, hmu5, hx12_u5, hru5⟩ := step_li_nat_ex (idx := 1129) (rd := .x12) (rd_nat := 16)
      (by omega) hpcu4 dec_1129 (by decide) (by decide) (by decide)
    obtain ⟨u6, ru6, hpcu6, hmu6, hx12_u6, hru6⟩ := step_mul_nat_ex (idx := 1130) (rd := .x12)
      (by omega) hpcu5 dec_1130 hx12_u5
      ((hru5 .x18 (by decide)).trans ((hru4 .x18 (by decide)).trans ((hru3 .x18 (by decide)).trans ((hru2 .x18 (by decide)).trans ((hru1 .x18 (by decide)).trans hregs_m12.hx18))))) (by decide)
    obtain ⟨u7, ru7, hpcu7, hmu7, hx12_u7, hru7⟩ := step_add_nat_ex (idx := 1131) (rd := .x12)
      (by omega) hpcu6 dec_1131
      ((hru6 .x22 (by decide)).trans ((hru5 .x22 (by decide)).trans ((hru4 .x22 (by decide)).trans ((hru3 .x22 (by decide)).trans ((hru2 .x22 (by decide)).trans ((hru1 .x22 (by decide)).trans hregs_m12.hx22))))))
      hx12_u6 (by decide)
    obtain ⟨u8, ru8, hpcu8, hmu8, hx13_u8, hru8⟩ := step_addi_nat_ex (idx := 1132) (rd := .x13) (off := 0)
      (by omega) hpcu7 dec_1132
      ((hru7 .x9 (by decide)).trans ((hru6 .x9 (by decide)).trans ((hru5 .x9 (by decide)).trans ((hru4 .x9 (by decide)).trans ((hru3 .x9 (by decide)).trans ((hru2 .x9 (by decide)).trans ((hru1 .x9 (by decide)).trans hregs_m12.hx9))))))) (by decide) (by decide) (by decide)
    obtain ⟨u9, ru9, hpcu9, hmu9, hx1_u9, hru9⟩ := step_jal_ex (regions := regions) (s := u8)
      (idx := 1133) (target := 151) (rd := .x1) (by omega) hpcu8 dec_1133
      (pc_jal_bwd (idx := 1133) (off := 2093224) (target := 151) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmu9_m12 : u9.mem = m12.mem :=
      hmu9.trans (hmu8.trans (hmu7.trans (hmu6.trans (hmu5.trans (hmu4.trans (hmu3.trans (hmu2.trans hmu1)))))))
    obtain ⟨u10, ru10, hpcu10, hreg_u10, hmem_u10, hsub_u10⟩ := run_bi_sub (regions := regions) (s := u9)
      (dst := lay.muRowAddr l) (pa := lay.muRowAddr l) (pb := lay.slot 16) (L := FP_L_W) (ret := 1134)
      hmur_ok hmur_ok.toRead hslot16_1_ok.toRead (Or.inl rfl)
      (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcu9 hx1_u9
      ((hru9 .x10 (by decide)).trans ((hru8 .x10 (by decide)).trans ((hru7 .x10 (by decide)).trans ((hru6 .x10 (by decide)).trans ((hru5 .x10 (by decide)).trans ((hru4 .x10 (by decide)).trans hx10_u3))))))
      (((hru9 .x11 (by decide)).trans ((hru8 .x11 (by decide)).trans ((hru7 .x11 (by decide)).trans ((hru6 .x11 (by decide)).trans ((hru5 .x11 (by decide)).trans hx11_u4))))) |>.trans (by simp [FPLayout.muRowAddr]))
      ((hru9 .x12 (by decide)).trans ((hru8 .x12 (by decide)).trans hx12_u7))
      ((hru9 .x13 (by decide)).trans (by simpa using hx13_u8))
    have hregs_u9 : FPRegs lay u9 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru9 r hne.2.2.2.2.2).trans ((hru8 r hne.2.2.2.2.1).trans ((hru7 r hne.2.2.2.1).trans
          ((hru6 r hne.2.2.2.1).trans ((hru5 r hne.2.2.2.1).trans ((hru4 r hne.2.2.1).trans
            ((hru3 r hne.2.1).trans ((hru2 r hne.1).trans (hru1 r hne.1))))))))) hregs_m12
    have hregs_u10 : FPRegs lay u10 := FPRegs.of_leaf hreg_u10 hregs_u9
    -- 1134..1137: l := l + 1; J fl_updm
    obtain ⟨u11, ru11, hpcu11, hmu11, hx5_u11, hru11⟩ := step_ld_ex (regions := regions) (s := u10)
      (idx := 1134) (addr := lay.sb + 80) (by omega) hpcu10 dec_1134
      (by rw [hregs_u10.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_u10 : rdW u10 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hmem_u10.rdW_eq (by omega) (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        show rdW u9 (lay.sb + 80) = rdW m12 (lay.sb + 80) from by simp [rdW, MachineState.getMem, hmu9_m12], h80_m12]
    obtain ⟨u12, ru12, hpcu12, hmu12, hx5_u12, hru12⟩ := step_addi_nat_ex (idx := 1135) (rd := .x5) (off := 1)
      (by omega) hpcu11 dec_1135 (hx5_u11.trans h80_u10) (by decide) (by decide) (by decide)
    obtain ⟨u13, ru13, hpcu13, hwr_u13, hfr_u13, hru13⟩ := step_sd_ex (regions := regions) (s := u12)
      (idx := 1136) (addr := lay.sb + 80) (by omega) hpcu12 dec_1136
      (by rw [(hru12 .x21 (by decide)).trans ((hru11 .x21 (by decide)).trans hregs_u10.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨u14, ru14, hpcu14, hmu14, hru14⟩ := step_j_ex (regions := regions) (s := u13)
      (idx := 1137) (target := 1098) (by omega) hpcu13 dec_1137
      (pc_jal_bwd (idx := 1137) (off := 2096996) (target := 1098) (by decide) (by decide) (by omega) (by omega))
    have hregs_u14 : FPRegs lay u14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hru14 r).trans ((hru13 r).trans ((hru12 r hne5).trans (hru11 r hne5)))) hregs_u10
    have hmem_step : MemExcept s u14 (FPUpdmMod lay j) := by
      have h1 : MemExcept s m12 (FPUpdmMod lay j) := hmem_m12_s.mono fun a ha => by
        rcases ha with h|h
        · right; left; exact h
        · right; right; left; exact h
      have h2 : MemExcept m12 u10 (FPUpdmMod lay j) := (MemExcept.of_mem_eq hmu9_m12 _).trans
        ((MemExcept.of_memOnlyIn_range hmem_u10).mono fun a ha => by
          right; right; right; simp only [InRange, FPLayout.muRowAddr] at ha ⊢
          have h1 : (l + 1) * (8 * FP_L_W) ≤ j * (8 * FP_L_W) := Nat.mul_le_mul_right _ hlj
          rw [Nat.add_mul, one_mul] at h1; omega)
      have h3 : MemExcept u10 u14 (FPUpdmMod lay j) :=
        ((MemExcept.of_mem_eq (hmu12.trans hmu11) _).trans
          (fun a halt hnot => hfr_u13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmu14 _)
      exact (h1.trans h2).trans h3
    have hmur_l_new : getS u14 (lay.muRowAddr l) FP_L_W = MU_cur l - q * MU j l := by
      have h_u9_l : getS u9 (lay.muRowAddr l) FP_L_W = MU_cur l := by
        rw [show getS u9 (lay.muRowAddr l) FP_L_W = getS m12 (lay.muRowAddr l) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]]
        rw [hmem_m12_s.getS_eq hmur_ok.lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega)]
        exact hrem l le_rfl hlj
      have h_u9_p : getS u9 (lay.slot 16) FP_L_W = q * MU j l := by
        rw [show getS u9 (lay.slot 16) FP_L_W = getS m12 (lay.slot 16) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]]
        exact hprod_val
      have h_u10 : getS u10 (lay.muRowAddr l) FP_L_W = MU_cur l - q * MU j l := by
        have h := getS_sub_of_mod hW_pos hsub_u10
          (by rw [h_u9_l, h_u9_p]; exact (hres_fit l hlj).1)
          (by rw [h_u9_l, h_u9_p]; exact (hres_fit l hlj).2)
        rwa [h_u9_l, h_u9_p] at h
      have h_u14 : getS u14 (lay.muRowAddr l) FP_L_W = getS u10 (lay.muRowAddr l) FP_L_W := by
        apply getS_congr; intro w hw
        have h13 := hfr_u13 (lay.muRowAddr l + 8 * w) (by have := hmur_ok.lt_pow64; omega)
          (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu14, hmu12, hmu11] at h13 ⊢; exact h13
      rw [h_u14, h_u10]
    have hmur_other : ∀ t (ht : t < j), t ≠ l → getS u14 (lay.muRowAddr t) FP_L_W = getS s (lay.muRowAddr t) FP_L_W := by
      intro t ht hne
      have htk : t < k := by omega
      have h1 : getS u14 (lay.muRowAddr t) FP_L_W = getS u10 (lay.muRowAddr t) FP_L_W := by
        apply getS_congr; intro w hw
        have h13 := hfr_u13 (lay.muRowAddr t + 8 * w) (by have := (lay.muRowAddr_ok htk).lt_pow64; omega)
          (by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hmu14, hmu12, hmu11] at h13 ⊢; exact h13
      have h2 : getS u10 (lay.muRowAddr t) FP_L_W = getS m12 (lay.muRowAddr t) FP_L_W := by
        rw [hmem_u10.getS_eq (by have := (lay.muRowAddr_ok htk).lt_pow64; omega) (by
          simp only [FPLayout.muRowAddr]
          by_cases hlt : t < l
          · left; have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show t + 1 ≤ l by omega); rw [Nat.add_mul, one_mul] at h1; omega
          · right; have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show l + 1 ≤ t by omega); rw [Nat.add_mul, one_mul] at h1; omega)]
        exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmu9_m12]
      have h3 : getS m12 (lay.muRowAddr t) FP_L_W = getS s (lay.muRowAddr t) FP_L_W :=
        hmem_m12_s.getS_eq (lay.muRowAddr_ok htk).lt_pow64 (fun w hw => by
          intro h; rcases h with h|h
          · simp only [MulsHdr, InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
            rcases h with h|h|h|h <;> omega
          · simp only [InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega)
      rw [h1, h2, h3]
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (l + 1) u14 (by omega) hpcu14 hregs_u14
      (by rw [hmem_step (lay.sb + 72) (by omega) (by
        simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
        rintro (h|h|h|h)
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega), h72])
      (by rw [show rdW u14 (lay.sb + 80) = rdW u13 (lay.sb + 80) from by simp [rdW, MachineState.getMem, hmu14], hwr_u13, hx5_u12])
      (by rw [hmem_step.getS_eq hslot4_ok.lt_pow64 (fun w hw => by
        simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
        rintro (h|h|h|h)
        · omega
        · rcases h with h|h|h|h <;> omega
        · omega
        · omega), hq_mem])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.muAddr_ok hj ht).lt_pow64 (fun w hw => by
          have hlo : lay.muBase ≤ lay.muAddr j t + 8 * w := by simp only [FPLayout.muAddr]; omega
          have hle_mu : lay.muRowAddr j ≤ lay.muBase := by
            simp only [FPLayout.muRowAddr, FPLayout.muBase]
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj.le) _
          simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hlo hle_mu ⊢
          rintro (h|h|h|h)
          · omega
          · rcases h with h|h|h|h <;> omega
          · omega
          · omega)]
        exact hMU_mem t ht)
      (fun t ht => by
        by_cases htl : t = l
        · subst htl; exact hmur_l_new
        · rw [hmur_other t (by omega) htl]; exact hdone t (by omega))
      (fun t ht1 ht2 => by
        rw [hmur_other t ht2 (by omega)]; exact hrem t (by omega) ht2)
    have hmax : max FP_L_MU FP_L_W = FP_L_W := Nat.max_eq_right p.hLMU_le_W
    have hr1_16 := (((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)
    have hrm1_11 := ((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10)).thenDo (GuardedRunsLe.of_exact rm11)
    have hru1_9 := ((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)
    have hru11_14 := (((GuardedRunsLe.of_exact ru11).thenDo (GuardedRunsLe.of_exact ru12)).thenDo (GuardedRunsLe.of_exact ru13)).thenDo (GuardedRunsLe.of_exact ru14)
    have hr_body := ((((hr1_16.thenDo r17).thenDo hrm1_11).thenDo rm12).thenDo (hru1_9.thenDo ru10)).thenDo hru11_14
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul] at *; omega) (by rw [hmax, add_mul, one_mul] at *; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hdonef⟩

/-- Full verified `fl_updm` (`1096..1137` -> `1138`). -/
theorem run_fl_updm {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (MU : Nat → Nat → Int)
    {s : State} {j : Nat} (hj : j < k) (q : Int) (MU_cur : Nat → Int)
    (hprod_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hres_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧ MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1))
    (hq_fit : -(2 ^ (64 * FP_L_UPDM - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_UPDM - 1))
    (hMU_fit : ∀ l < j, -(2 ^ (64 * FP_L_UPDM - 1) : Int) ≤ MU j l ∧ MU j l < 2 ^ (64 * FP_L_UPDM - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_updb_d))
    (hregs : FPRegs lay s)
    (h72 : rdW s (lay.sb + 72) = BitVec.ofNat 64 j)
    (hq_mem : getS s (lay.slot 4) FP_L_W = q)
    (hMU_mem : ∀ t < j, getS s (lay.muAddr j t) FP_L_MU = MU j t)
    (hMUr_mem : ∀ t < j, getS s (lay.muRowAddr t) FP_L_W = MU_cur t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPUpdm k) (cyFPUpdm k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srn) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPUpdmMod lay j) ∧
      (∀ t < j, getS sf (lay.muRowAddr t) FP_L_W = MU_cur t - q * MU j t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs80w := lay.hdr_ok.word (show 10 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1096) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1096 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1097) (addr := lay.sb + 80) (by omega) hpc1 dec_1097
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs80w.1 hs80w.2.1 hs80w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (FPUpdmMod lay j) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt (fun heq => hnot (by subst heq; left; rfl)))
  have hmem2_eq : MemExcept s s2 (fun a => a = lay.sb + 80) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_updm_loop lay p MU hj q MU_cur hprod_fit hres_fit hq_fit hMU_fit j 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2_eq (lay.sb + 72) (by omega) (by omega), h72])
      (hwr2.trans hx5_1)
      (by rw [hmem2_eq.getS_eq (by have := (lay.slot_ok (idx := 4) (w := 1) (by decide)).lt_pow64; omega) (fun t _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), hq_mem])
      (fun t ht => by rw [hmem2_eq.getS_eq (lay.muAddr_ok hj ht).lt_pow64 (fun w _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem t ht)
      (fun t ht => by omega)
      (fun t _ ht => by rw [hmem2_eq.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMUr_mem t ht)
  have hj_le_k : j ≤ k := hj.le
  have hmul : j * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_UPDM + FP_L_UPDM * (13 + 21 * FP_L_UPDM)) + (4 + 15 * FP_L_W)) ≤
      k * (50 + (7 + 9 * FP_L_W) + (120 + 64 * FP_L_UPDM + FP_L_UPDM * (13 + 21 * FP_L_UPDM)) + (4 + 15 * FP_L_W)) :=
    Nat.mul_le_mul_right _ hj_le_k
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPUpdm; omega) (by unfold cyFPUpdm; omega), hpcf, hregsf, hmem2.trans hmemf, hdonef⟩

-- =====================================================================
-- 6. Verified `fl_sr` (`1008..1141` -> `1142`): 1-pass backward size-reduction
-- =====================================================================

private theorem fl_sr_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B0 : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B0 MU D i FP_P p.alpha)
    (hrows_S1 : ∀ a (ha : a < k), rowSqQ B0 a ha ≤ p.S1 ^ 2) :
    ∀ (rem : Nat) (B_cur : Fin k → Fin k → Int) (MU_cur : Nat → Int) (s : State),
      FPSizeRedInv B0 B_cur MU MU_cur i rem FP_P hi p.S1 →
      (∀ r (_hr : i < r) (hrk : r < k), B_cur ⟨r, hrk⟩ = B0 ⟨r, hrk⟩) →
      (∀ m ≤ k, bD (gramMat B_cur) m = bD (gramMat B0) m) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sr) →
      FPRegs lay s →
      rdW s (lay.sb + 72) = (if rem = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (rem - 1)) →
      getS s (lay.slot 20) FP_L_W = 1 →
      (∀ r u (hr : r < k) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ ⟨u, hu⟩) →
      (∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      (∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = B_cur ⟨i, hi⟩ ⟨t, ht⟩) →
      (∀ t < rem, getS s (lay.muRowAddr t) FP_L_W = MU_cur t) →
      ∃ (sf : State) (B' : Fin k → Fin k → Int),
        GuardedRunsLe regions s sf
          (rem * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) + 2)
          (rem * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srdone) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPSRMod lay) ∧
        SameRowLat B' B0 ∧
        (Matrix.of B').det = (Matrix.of B0).det ∧
        (∀ a (ha : a < i), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
        (∀ a (_ha : i < a) (hak : a < k), B' ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
        (∀ m ≤ k, bD (gramMat B') m = bD (gramMat B0) m) ∧
        (∀ l (hl : l < i), |gsMuQ B' i l hi (by omega)| ≤ 501 / 1000) ∧
        (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B' ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs72r := hhdr.toRead.word (show 9 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  have hslot4_ok : BufOk regions (lay.slot 4) FP_L_W true := by simpa using lay.slot_ok (idx := 4) (w := 1) (by decide)
  have hslot4_btmp_ok : BufOk regions (lay.slot 4) FP_L_BTMP true :=
    (hslot4_ok.sub (off := 0) (n := FP_L_BTMP) p.hLBtmp_le_W) |> fun h => by simpa using h
  have hslot13_btmp_ok : BufOk regions (lay.slot 13) FP_L_BTMP true :=
    ((lay.slot_ok (idx := 13) (w := 1) (by decide)).sub (off := 0) (n := FP_L_BTMP) (by have := p.hLBtmp_le_W; omega)) |> fun h => by simpa using h
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  have hk_le_N : k ≤ FP_N := lay.hkN
  intro rem
  induction rem with
  | zero =>
    intro B_cur MU_cur s sri htail hbD hpc hregs h72 _ _ _ hbtmp _
    simp only [ite_true] at h72
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1011) (addr := lay.sb + 72) (by omega) hpc dec_1011
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1012) (target := 1142) (by omega) hpc1 dec_1012
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h72, getReg_x0, show (BitVec.ofInt 64 (-1)).slt 0#64 = true by decide, hpc1]
        simp only [ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1012) (off := 520) (target := 1142) (by decide) (by omega)))
    refine ⟨s2, B_cur, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _,
      sri.hlat, sri.hdet, sri.hpref, htail, hbD,
      fun l hl => sri.hred l (Nat.zero_le l) hl,
      fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _]
        exact hbtmp t ht⟩
  | succ j ih =>
    intro B_cur MU_cur s sri htail hbD hpc hregs h72 htone hB_mem hMU_mem hbtmp hMUr
    have hji : j < i := by have := sri.hrem; omega
    have hjk : j < k := by omega
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at h72
    have hstep := fp_size_reduce_step inv hi (by have := p.hP_eq; have := p.hP_words_pos; omega)
      p.hS1_ge (p.hP_unred_k hk_le_N) (fun a ha => hrows_S1 a (by omega)) sri
    set q : Int := (MU_cur j + (2 : Int) ^ (FP_P - 1)) / ((2 : Int) ^ FP_P)
    set B_next := rowUpdate B_cur ⟨i, hi⟩ ⟨j, hjk⟩ q
    set MU_next := fun l => if l < j then MU_cur l - q * MU j l else MU_cur l
    have hq_bnd : |(q : ℚ)| ≤ 3 * (88637 / 50000 : ℚ) ^ i * p.S1 := hstep.1
    have hMU_cur_bnd : ∀ l, l < j + 1 → |(MU_cur l : ℚ) / (2 : ℚ) ^ FP_P| ≤ 3 * (88637 / 50000 : ℚ) ^ i * p.S1 := hstep.2.1
    have hB_next_bnd : ∀ c : Fin k, |(B_next ⟨i, hi⟩ c : ℚ)| ≤ 7 * (88637 / 50000 : ℚ) ^ i * p.S1 ^ 2 := hstep.2.2.1
    have hsri_next : FPSizeRedInv B0 B_next MU MU_next i j FP_P hi p.S1 := hstep.2.2.2
    have hpow48_le : (88637 / 50000 : ℚ) ^ i ≤ (88637 / 50000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
    have hq_fit_btmp : -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_BTMP - 1) := by
      have h1 : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
        have h2 : 3 * (88637 / 50000 : ℚ) ^ i * p.S1 ≤ 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 := by
          have : 0 ≤ p.S1 := by linarith [p.hS1_ge]
          nlinarith
        exact lt_of_le_of_lt (hq_bnd.trans h2) p.hSR_q_fit
      have hI : |q| < 2 ^ (64 * FP_L_BTMP - 1) := by exact_mod_cast h1
      exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
    have hq_fit_W : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1) := by
      have hpow : (2 : Int) ^ (64 * FP_L_BTMP - 1) ≤ (2 : Int) ^ (64 * FP_L_W - 1) :=
        pow_le_pow_right₀ (by decide) (by have := p.hLBtmp_le_W; omega)
      omega
    have hmur_j_ok := lay.muRowAddr_ok hjk
    have hmur_hi_ok : BufOk regions (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hmur_j_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by have := p.hP_lt_W; omega)
    have hmur_rnd_w := hmur_j_ok.toRead.word (show FP_P_WORDS - 1 < FP_L_W by have := p.hP_words_pos; have := p.hP_lt_W; omega)
    -- 1011..1012: LD x5, 72(x21); BLT x5, x0, fl_srdone (not taken since 0 ≤ j < 2^63)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1011) (addr := lay.sb + 72) (by omega) hpc dec_1011
      (by rw [hregs.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have hj_slt0 : (BitVec.ofNat 64 j).slt 0#64 = false := by
      have hj_lt : j < 2 ^ 63 := by have := p.hN_lt; omega
      exact bv64_bge_true_of_ge (Nat.zero_le j) hj_lt
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1012) (target := 1013) (by omega) hpc1 dec_1012
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h72, getReg_x0, hj_slt0, hpc1, pc_add4]; rfl)
    -- 1013..1022: bi_sext(slot 4, muRowAddr j + 8*FP_P_WORDS, FP_L_W - FP_P_WORDS, FP_L_W)
    obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_mul_nat_ex (idx := 1013) (rd := .x6)
      (by omega) hpc2 dec_1013 ((hr2 .x5).trans (hx5_1.trans h72)) ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_add_nat_ex (idx := 1014) (rd := .x6)
      (by omega) hpc3 dec_1014 ((hr3 .x25 (by decide)).trans ((hr2 .x25).trans ((hr1 .x25 (by decide)).trans hregs.hx25))) hx6_3 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_li_nat_ex (idx := 1015) (rd := .x10) (rd_nat := 4)
      (by omega) hpc4 dec_1015 (by decide) (by decide) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_mul_nat_ex (idx := 1016) (rd := .x10)
      (by omega) hpc5 dec_1016 hx10_5 ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18 (by decide)).trans ((hr2 .x18).trans ((hr1 .x18 (by decide)).trans hregs.hx18))))) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 1017) (rd := .x10)
      (by omega) hpc6 dec_1017 ((hr6 .x22 (by decide)).trans ((hr5 .x22 (by decide)).trans ((hr4 .x22 (by decide)).trans ((hr3 .x22 (by decide)).trans ((hr2 .x22).trans ((hr1 .x22 (by decide)).trans hregs.hx22)))))) hx10_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx7_8, hr8⟩ := step_li_nat_ex (idx := 1018) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpc7 dec_1018 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_add_nat_ex (idx := 1019) (rd := .x11)
      (by omega) hpc8 dec_1019 ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans hx6_4)))) hx7_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx12_10, hr10⟩ := step_li_nat_ex (idx := 1020) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpc9 dec_1020 (by decide) (by decide) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx13_11, hr11⟩ := step_addi_nat_ex (idx := 1021) (rd := .x13) (off := 0)
      (by omega) hpc10 dec_1021 ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9).trans ((hr1 .x9 (by decide)).trans hregs.hx9)))))))))) (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
      (idx := 1022) (target := 773) (rd := .x1) (by omega) hpc11 dec_1022
      (pc_jal_bwd (idx := 1022) (off := 2096156) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))
    have hregs12 : FPRegs lay s12 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2.2.2.2.2.2).trans ((hr11 r hne.2.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.2.2.1).trans
          ((hr9 r hne.2.2.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.2.1).trans ((hr6 r hne.2.2.2.1).trans
            ((hr5 r hne.2.2.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r).trans (hr1 r hne.1)))))))))))) hregs
    obtain ⟨s13, r13, hpc13, hreg13, hmem13, _, hsext13, _⟩ := run_bi_sext (regions := regions) (s := s12)
      (dst := lay.slot 4) (src := lay.muRowAddr j + 8 * FP_P_WORDS) (Ls := FP_L_W - FP_P_WORDS) (Ld := FP_L_W) (ret := 1023)
      hslot4_ok hmur_hi_ok.toRead
      (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hP_lt_W; omega) hW_pos (by have := p.hW_lt; omega) (by have := p.hW_lt; omega)
      (by omega) hpc12 hx1_12
      ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7)))))
      ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans hx11_9)))
      ((hr12 .x12 (by decide)).trans ((hr11 .x12 (by decide)).trans hx12_10))
      ((hr12 .x13 (by decide)).trans (by simpa using hx13_11))
    have hregs13 : FPRegs lay s13 := FPRegs.of_leaf hreg13 hregs12
    have hfloor13 : getS s13 (lay.slot 4) FP_L_W = getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
      rw [hsext13 (by omega)]
      exact getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm12_s]
    -- 1023..1029: load rounding word MU_row[j][P_words - 1]; BGE x7, x0, fl_qok
    obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (regions := regions) (s := s13)
      (idx := 1023) (addr := lay.sb + 72) (by omega) hpc13 dec_1023
      (by rw [hregs13.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_13 : rdW s13 (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmem13.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega),
        show rdW s12 (lay.sb + 72) = rdW s (lay.sb + 72) from by simp [rdW, MachineState.getMem, hm12_s], h72]
    obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_mul_nat_ex (idx := 1024) (rd := .x6)
      (by omega) hpc14 dec_1024 (hx5_14.trans h72_13) ((hr14 .x18 (by decide)).trans hregs13.hx18) (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_add_nat_ex (idx := 1025) (rd := .x6)
      (by omega) hpc15 dec_1025 ((hr15 .x25 (by decide)).trans ((hr14 .x25 (by decide)).trans hregs13.hx25)) hx6_15 (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_li_nat_ex (idx := 1026) (rd := .x7) (rd_nat := 8 * (FP_P_WORDS - 1))
      (by omega) hpc16 dec_1026 (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hm18, hx6_18, hr18⟩ := step_add_nat_ex (idx := 1027) (rd := .x6)
      (by omega) hpc17 dec_1027 ((hr17 .x6 (by decide)).trans hx6_16) hx7_17 (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_ld_ex (regions := regions) (s := s18)
      (idx := 1028) (addr := lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) (by omega) hpc18 dec_1028
      (by rw [hx6_18, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero]; rfl)
      hmur_rnd_w.1 hmur_rnd_w.2.1 hmur_rnd_w.2.2 (by decide)
    have hm19_13 : s19.mem = s13.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14))))
    have hrnd_w_eq : rdW s18 (lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) = rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1)) := by
      rw [rdW_of_mem_eq (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14)))) _]
      rw [hmem13.rdW_eq (by have := hmur_j_ok.lt_pow64; have := p.hP_lt_W; have := p.hP_words_pos; omega) (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)]
      exact rdW_of_mem_eq hm12_s _
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r hne.2.2).trans ((hr18 r hne.2.1).trans ((hr17 r hne.2.2).trans ((hr16 r hne.2.1).trans ((hr15 r hne.2.1).trans (hr14 r hne.1)))))) hregs13
    -- Branch at 1029 -> reach lbl_fl_qok (1039) with getS (slot 4) FP_L_W = q!
    have hround_eq : q = if (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = true then
        getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) + 1
      else getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
      have h := getS_round_div_pow2_eq (s := s) (ptr := lay.muRowAddr j) p.hP_words_pos p.hP_lt_W
      rw [← p.hP_eq, hMUr j (by omega)] at h
      exact h
    have ⟨sq, rq, hpcq, hregsq, hmemq, hq_slot4⟩ :
        ∃ sq : State, GuardedRunsLe regions s19 sq (12 + (4 + 15 * FP_L_W)) (12 + (4 + 15 * FP_L_W)) ∧
          sq.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_qok) ∧
          FPRegs lay sq ∧
          MemOnlyIn s19 sq (lay.slot 4) (lay.slot 5) ∧
          getS sq (lay.slot 4) FP_L_W = q := by
      by_cases hneg : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = true
      · -- 1029 not taken, 1030..1038: bi_add(slot 4, slot 4, slot 20, FP_L_W)
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s19)
          (idx := 1029) (target := 1030) (by omega) hpc19 dec_1029
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx7_19, hrnd_w_eq, getReg_x0, hneg, hpc19, pc_add4]; rfl)
        obtain ⟨a2, ra2, ha2pc, ha2m, hx10_2, ha2r⟩ := step_li_nat_ex (idx := 1030) (rd := .x10) (rd_nat := 4)
          (by omega) ha1pc dec_1030 (by decide) (by decide) (by decide)
        obtain ⟨a3, ra3, ha3pc, ha3m, hx10_3, ha3r⟩ := step_mul_nat_ex (idx := 1031) (rd := .x10)
          (by omega) ha2pc dec_1031 hx10_2 ((ha2r .x18 (by decide)).trans ((ha1r .x18).trans hregs19.hx18)) (by decide)
        obtain ⟨a4, ra4, ha4pc, ha4m, hx10_4, ha4r⟩ := step_add_nat_ex (idx := 1032) (rd := .x10)
          (by omega) ha3pc dec_1032 ((ha3r .x22 (by decide)).trans ((ha2r .x22 (by decide)).trans ((ha1r .x22).trans hregs19.hx22))) hx10_3 (by decide)
        obtain ⟨a5, ra5, ha5pc, ha5m, hx11_5, ha5r⟩ := step_addi_nat_ex (idx := 1033) (rd := .x11) (off := 0)
          (by omega) ha4pc dec_1033 hx10_4 (by decide) (by decide) (by decide)
        obtain ⟨a6, ra6, ha6pc, ha6m, hx12_6, ha6r⟩ := step_li_nat_ex (idx := 1034) (rd := .x12) (rd_nat := 20)
          (by omega) ha5pc dec_1034 (by decide) (by decide) (by decide)
        obtain ⟨a7, ra7, ha7pc, ha7m, hx12_7, ha7r⟩ := step_mul_nat_ex (idx := 1035) (rd := .x12)
          (by omega) ha6pc dec_1035 hx12_6 ((ha6r .x18 (by decide)).trans ((ha5r .x18 (by decide)).trans ((ha4r .x18 (by decide)).trans ((ha3r .x18 (by decide)).trans ((ha2r .x18 (by decide)).trans ((ha1r .x18).trans hregs19.hx18)))))) (by decide)
        obtain ⟨a8, ra8, ha8pc, ha8m, hx12_8, ha8r⟩ := step_add_nat_ex (idx := 1036) (rd := .x12)
          (by omega) ha7pc dec_1036 ((ha7r .x22 (by decide)).trans ((ha6r .x22 (by decide)).trans ((ha5r .x22 (by decide)).trans ((ha4r .x22 (by decide)).trans ((ha3r .x22 (by decide)).trans ((ha2r .x22 (by decide)).trans ((ha1r .x22).trans hregs19.hx22))))))) hx12_7 (by decide)
        obtain ⟨a9, ra9, ha9pc, ha9m, hx13_9, ha9r⟩ := step_addi_nat_ex (idx := 1037) (rd := .x13) (off := 0)
          (by omega) ha8pc dec_1037 ((ha8r .x9 (by decide)).trans ((ha7r .x9 (by decide)).trans ((ha6r .x9 (by decide)).trans ((ha5r .x9 (by decide)).trans ((ha4r .x9 (by decide)).trans ((ha3r .x9 (by decide)).trans ((ha2r .x9 (by decide)).trans ((ha1r .x9).trans hregs19.hx9)))))))) (by decide) (by decide) (by decide)
        obtain ⟨a10, ra10, ha10pc, ha10m, hx1_10, ha10r⟩ := step_jal_ex (regions := regions) (s := a9)
          (idx := 1038) (target := 133) (rd := .x1) (by omega) ha9pc dec_1038
          (pc_jal_bwd (idx := 1038) (off := 2093532) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm_a10_19 : a10.mem = s19.mem :=
          ha10m.trans (ha9m.trans (ha8m.trans (ha7m.trans (ha6m.trans (ha5m.trans (ha4m.trans (ha3m.trans (ha2m.trans ha1m))))))))
        have hregs_a10 : FPRegs lay a10 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (ha10r r hne.2.2.2.2).trans ((ha9r r hne.2.2.2.1).trans ((ha8r r hne.2.2.1).trans
              ((ha7r r hne.2.2.1).trans ((ha6r r hne.2.2.1).trans ((ha5r r hne.2.1).trans
                ((ha4r r hne.1).trans ((ha3r r hne.1).trans ((ha2r r hne.1).trans (ha1r r)))))))))) hregs19
        obtain ⟨a11, ra11, ha11pc, hreg_a11, hmem_a11, hadd_a11⟩ := run_bi_add (regions := regions) (s := a10)
          (dst := lay.slot 4) (pa := lay.slot 4) (pb := lay.slot 20) (L := FP_L_W) (ret := 1039)
          hslot4_ok hslot4_ok.toRead hslot20_ok.toRead (Or.inl rfl)
          (Or.inr (Or.inl (by simp only [FPLayout.slot]; omega)))
          (by have := p.hW_lt; omega) (by omega) ha10pc hx1_10
          ((ha10r .x10 (by decide)).trans ((ha9r .x10 (by decide)).trans ((ha8r .x10 (by decide)).trans ((ha7r .x10 (by decide)).trans ((ha6r .x10 (by decide)).trans ((ha5r .x10 (by decide)).trans hx10_4))))))
          (((ha10r .x11 (by decide)).trans ((ha9r .x11 (by decide)).trans ((ha8r .x11 (by decide)).trans ((ha7r .x11 (by decide)).trans ((ha6r .x11 (by decide)).trans hx11_5))))) |>.trans (by simp [FPLayout.slot]))
          ((ha10r .x12 (by decide)).trans ((ha9r .x12 (by decide)).trans hx12_8))
          ((ha10r .x13 (by decide)).trans (by simpa using hx13_9))
        have h4_a10 : getS a10 (lay.slot 4) FP_L_W = getS s (lay.muRowAddr j + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) := by
          rw [show getS a10 (lay.slot 4) FP_L_W = getS s13 (lay.slot 4) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_a10_19, hm19_13], hfloor13]
        have h20_a10 : getS a10 (lay.slot 20) FP_L_W = 1 := by
          rw [show getS a10 (lay.slot 20) FP_L_W = getS s13 (lay.slot 20) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_a10_19, hm19_13]]
          rw [hmem13.getS_eq (by have := hslot20_ok.lt_pow64; omega) (Or.inr (by simp only [FPLayout.slot]; omega))]
          rw [show getS s12 (lay.slot 20) FP_L_W = getS s (lay.slot 20) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm12_s], htone]
        have hsum_eq : getS a10 (lay.slot 4) FP_L_W + getS a10 (lay.slot 20) FP_L_W = q := by
          rw [h4_a10, h20_a10, hround_eq, ite_eq_left_iff.mpr (fun h => (h hneg).elim)]
        have hq_a11 : getS a11 (lay.slot 4) FP_L_W = q := by
          have h := getS_add_of_bi_add hW_pos hadd_a11 (by rw [hsum_eq]; exact hq_fit_W.1) (by rw [hsum_eq]; exact hq_fit_W.2)
          rwa [hsum_eq] at h
        have hr_a := (((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo (GuardedRunsLe.of_exact ra9)).thenDo (GuardedRunsLe.of_exact ra10)
        refine ⟨a11, (hr_a.thenDo ra11).mono (by omega) (by omega), ha11pc,
          FPRegs.of_leaf hreg_a11 hregs_a10,
          (MemOnlyIn.of_mem_eq hm_a10_19 _ _).trans (hmem_a11.mono le_rfl (by simp only [FPLayout.slot]; omega)),
          hq_a11⟩
      · -- 1029 taken -> lbl_fl_qok (1039)
        have hnot_slt : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64 = false := by
          cases hb : (rdW s (lay.muRowAddr j + 8 * (FP_P_WORDS - 1))).slt 0#64
          · rfl
          · exact (hneg hb).elim
        obtain ⟨a1, ra1, ha1pc, ha1m, ha1r⟩ := step_br_ex (regions := regions) (s := s19)
          (idx := 1029) (target := 1039) (by omega) hpc19 dec_1029
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx7_19, hrnd_w_eq, getReg_x0, hnot_slt, hpc19]
            simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
            exact congrArg (s19.setPC) (pc_branch_fwd (idx := 1029) (off := 40) (target := 1039) (by decide) (by omega)))
        have hq_a1 : getS a1 (lay.slot 4) FP_L_W = q := by
          rw [show getS a1 (lay.slot 4) FP_L_W = getS s13 (lay.slot 4) FP_L_W from
            getS_congr fun _ _ => by simp [rdW, MachineState.getMem, ha1m, hm19_13], hfloor13,
            hround_eq, ite_eq_right_iff.mpr (fun h => (hneg h).elim)]
        refine ⟨a1, (GuardedRunsLe.of_exact ra1).mono (by omega) (by omega), ha1pc,
          FPRegs.of_calleeSaved (fun r _ => ha1r r) hregs19, MemOnlyIn.of_mem_eq ha1m _ _, hq_a1⟩
    have hmem_sq_s : MemOnlyIn s sq (lay.slot 4) (lay.slot 5) :=
      ((MemOnlyIn.of_mem_eq hm12_s _ _).trans (hmem13.mono le_rfl (by simp only [FPLayout.slot]; omega))).trans
        ((MemOnlyIn.of_mem_eq hm19_13 _ _).trans hmemq)
    -- 1039..1044: bi_is_zero(slot 4, FP_L_W); BNE x10, x0, fl_srn
    obtain ⟨z1, rz1, hpcz1, hmz1, hx10_z1, hrz1⟩ := step_li_nat_ex (idx := 1039) (rd := .x10) (rd_nat := 4)
      (by omega) hpcq dec_1039 (by decide) (by decide) (by decide)
    obtain ⟨z2, rz2, hpcz2, hmz2, hx10_z2, hrz2⟩ := step_mul_nat_ex (idx := 1040) (rd := .x10)
      (by omega) hpcz1 dec_1040 hx10_z1 ((hrz1 .x18 (by decide)).trans hregsq.hx18) (by decide)
    obtain ⟨z3, rz3, hpcz3, hmz3, hx10_z3, hrz3⟩ := step_add_nat_ex (idx := 1041) (rd := .x10)
      (by omega) hpcz2 dec_1041 ((hrz2 .x22 (by decide)).trans ((hrz1 .x22 (by decide)).trans hregsq.hx22)) hx10_z2 (by decide)
    obtain ⟨z4, rz4, hpcz4, hmz4, hx11_z4, hrz4⟩ := step_addi_nat_ex (idx := 1042) (rd := .x11) (off := 0)
      (by omega) hpcz3 dec_1042 ((hrz3 .x9 (by decide)).trans ((hrz2 .x9 (by decide)).trans ((hrz1 .x9 (by decide)).trans hregsq.hx9))) (by decide) (by decide) (by decide)
    obtain ⟨z5, rz5, hpcz5, hmz5, hx1_z5, hrz5⟩ := step_jal_ex (regions := regions) (s := z4)
      (idx := 1043) (target := 169) (rd := .x1) (by omega) hpcz4 dec_1043
      (pc_jal_bwd (idx := 1043) (off := 2093656) (target := 169) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmz5_q : z5.mem = sq.mem := hmz5.trans (hmz4.trans (hmz3.trans (hmz2.trans hmz1)))
    have hregs_z5 : FPRegs lay z5 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrz5 r hne.2.2).trans ((hrz4 r hne.2.1).trans ((hrz3 r hne.1).trans ((hrz2 r hne.1).trans (hrz1 r hne.1))))) hregsq
    obtain ⟨z6, rz6, hpcz6, hmz6, hreg_z6, hx10_z6⟩ := run_bi_is_zero (regions := regions) (s := z5)
      (pa := lay.slot 4) (L := FP_L_W) (ret := 1044)
      hslot4_ok.toRead (by have := p.hW_lt; omega) (by omega) hpcz5 hx1_z5
      ((hrz5 .x10 (by decide)).trans ((hrz4 .x10 (by decide)).trans hx10_z3))
      ((hrz5 .x11 (by decide)).trans (by simpa using hx11_z4))
    have hregs_z6 : FPRegs lay z6 :=
      { hx8  := (hreg_z6 .x8  (by decide) (by decide)).trans hregs_z5.hx8
        hx9  := (hreg_z6 .x9  (by decide) (by decide)).trans hregs_z5.hx9
        hx18 := (hreg_z6 .x18 (by decide) (by decide)).trans hregs_z5.hx18
        hx19 := (hreg_z6 .x19 (by decide) (by decide)).trans hregs_z5.hx19
        hx20 := (hreg_z6 .x20 (by decide) (by decide)).trans hregs_z5.hx20
        hx21 := (hreg_z6 .x21 (by decide) (by decide)).trans hregs_z5.hx21
        hx22 := (hreg_z6 .x22 (by decide) (by decide)).trans hregs_z5.hx22
        hx23 := (hreg_z6 .x23 (by decide) (by decide)).trans hregs_z5.hx23
        hx24 := (hreg_z6 .x24 (by decide) (by decide)).trans hregs_z5.hx24
        hx25 := (hreg_z6 .x25 (by decide) (by decide)).trans hregs_z5.hx25
        hx26 := (hreg_z6 .x26 (by decide) (by decide)).trans hregs_z5.hx26
        hx27 := (hreg_z6 .x27 (by decide) (by decide)).trans hregs_z5.hx27 }
    have hmz6_q : z6.mem = sq.mem := hmz6.trans hmz5_q
    have hq_zero_iff : getU z5 (lay.slot 4) FP_L_W = 0 ↔ q = 0 := by
      have hsq4 : getS z5 (lay.slot 4) FP_L_W = q := by
        rw [show getS z5 (lay.slot 4) FP_L_W = getS sq (lay.slot 4) FP_L_W from
          getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hmz5_q], hq_slot4]
      rw [← hsq4]; unfold getS; dsimp only
      have hlt := getU_lt z5 (lay.slot 4) FP_L_W
      have hpow_pos : 0 < 2 ^ (64 * FP_L_W - 1) := Nat.two_pow_pos _
      split_ifs with h
      · constructor <;> intro h0 <;> omega
      · have hne1 : getU z5 (lay.slot 4) FP_L_W ≠ 0 := by omega
        have hne2 : (getU z5 (lay.slot 4) FP_L_W : Int) - (2 ^ (64 * FP_L_W) : Nat) ≠ 0 := by
          have : (getU z5 (lay.slot 4) FP_L_W : Int) < (2 ^ (64 * FP_L_W) : Nat) := by exact_mod_cast hlt
          omega
        exact ⟨fun h0 => (hne1 h0).elim, fun h0 => (hne2 h0).elim⟩
    -- Branch at 1044 -> reach lbl_fl_srn (1138) with B_next in B_tmp and MU_next in MU_row!
    have ⟨sn, rn, hpcn, hregsn, hmemn, hbtmp_n, hMUr_n⟩ :
        ∃ sn : State, GuardedRunsLe regions z6 sn
            (15 + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k)
            (15 + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) ∧
          sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srn) ∧
          FPRegs lay sn ∧
          MemExcept z6 sn (FPSRBodyMod lay) ∧
          (∀ t (ht : t < k), getS sn (lay.btmpAddr t) FP_L_BTMP = B_next ⟨i, hi⟩ ⟨t, ht⟩) ∧
          (∀ t < j, getS sn (lay.muRowAddr t) FP_L_W = MU_next t) := by
      by_cases hq0 : q = 0
      · -- q = 0: BNE x10, x0, fl_srn is TAKEN!
        have hu0 : getU z5 (lay.slot 4) FP_L_W = 0 := hq_zero_iff.mpr hq0
        obtain ⟨b1, rb1, hb1pc, hb1m, hb1r⟩ := step_br_ex (regions := regions) (s := z6)
          (idx := 1044) (target := 1138) (by omega) hpcz6 dec_1044
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by
            dsimp only [execInstrBr]; rw [hx10_z6, ite_eq_left_iff.mpr (fun h => (h hu0).elim), getReg_x0, show (1#64 != 0#64) = true by decide, hpcz6]
            simp only [ite_true]
            exact congrArg (z6.setPC) (pc_branch_fwd (idx := 1044) (off := 376) (target := 1138) (by decide) (by omega)))
        have hBnext_eq : B_next = B_cur := by
          funext r c; dsimp only [B_next]; unfold rowUpdate
          by_cases hr : r = ⟨i, hi⟩ <;> simp [hr, hq0]
        have hMUnext_eq : ∀ t < j, MU_next t = MU_cur t := fun t ht => by
          dsimp only [MU_next]; simp only [ht, ite_true, hq0, zero_mul, sub_zero]
        refine ⟨b1, (GuardedRunsLe.of_exact rb1).mono (by omega) (by omega), hb1pc,
          FPRegs.of_calleeSaved (fun r _ => hb1r r) hregs_z6,
          MemExcept.of_mem_eq hb1m _,
          fun t ht => by
            rw [hBnext_eq, show getS b1 (lay.btmpAddr t) FP_L_BTMP = getS sq (lay.btmpAddr t) FP_L_BTMP from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hb1m, hmz6_q]]
            rw [hmem_sq_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64
              (Or.inr (by simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase]; omega))]
            exact hbtmp t ht,
          fun t ht => by
            rw [hMUnext_eq t ht, show getS b1 (lay.muRowAddr t) FP_L_W = getS sq (lay.muRowAddr t) FP_L_W from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hb1m, hmz6_q]]
            rw [hmem_sq_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64
              (Or.inr (by simp only [FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega))]
            exact hMUr t (by omega)⟩
      · -- q ≠ 0: 1044 not taken -> 1045..1052 bi_copy(slot 13, slot 4, FP_L_BTMP) -> run_fl_updb -> run_fl_updm!
        have hu_ne : getU z5 (lay.slot 4) FP_L_W ≠ 0 := fun h0 => hq0 (hq_zero_iff.mp h0)
        obtain ⟨c1, rc1, hc1pc, hc1m, hc1r⟩ := step_br_ex (regions := regions) (s := z6)
          (idx := 1044) (target := 1045) (by omega) hpcz6 dec_1044
          rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
          (by dsimp only [execInstrBr]; rw [hx10_z6, ite_eq_right_iff.mpr (fun h => (hu_ne h).elim), getReg_x0, show (0#64 != 0#64) = false by decide, hpcz6, pc_add4]; rfl)
        obtain ⟨c2, rc2, hc2pc, hc2m, hx10_c2, hc2r⟩ := step_li_nat_ex (idx := 1045) (rd := .x10) (rd_nat := 13)
          (by omega) hc1pc dec_1045 (by decide) (by decide) (by decide)
        obtain ⟨c3, rc3, hc3pc, hc3m, hx10_c3, hc3r⟩ := step_mul_nat_ex (idx := 1046) (rd := .x10)
          (by omega) hc2pc dec_1046 hx10_c2 ((hc2r .x18 (by decide)).trans ((hc1r .x18).trans hregs_z6.hx18)) (by decide)
        obtain ⟨c4, rc4, hc4pc, hc4m, hx10_c4, hc4r⟩ := step_add_nat_ex (idx := 1047) (rd := .x10)
          (by omega) hc3pc dec_1047 ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22).trans hregs_z6.hx22))) hx10_c3 (by decide)
        obtain ⟨c5, rc5, hc5pc, hc5m, hx11_c5, hc5r⟩ := step_li_nat_ex (idx := 1048) (rd := .x11) (rd_nat := 4)
          (by omega) hc4pc dec_1048 (by decide) (by decide) (by decide)
        obtain ⟨c6, rc6, hc6pc, hc6m, hx11_c6, hc6r⟩ := step_mul_nat_ex (idx := 1049) (rd := .x11)
          (by omega) hc5pc dec_1049 hx11_c5 ((hc5r .x18 (by decide)).trans ((hc4r .x18 (by decide)).trans ((hc3r .x18 (by decide)).trans ((hc2r .x18 (by decide)).trans ((hc1r .x18).trans hregs_z6.hx18))))) (by decide)
        obtain ⟨c7, rc7, hc7pc, hc7m, hx11_c7, hc7r⟩ := step_add_nat_ex (idx := 1050) (rd := .x11)
          (by omega) hc6pc dec_1050 ((hc6r .x22 (by decide)).trans ((hc5r .x22 (by decide)).trans ((hc4r .x22 (by decide)).trans ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22).trans hregs_z6.hx22)))))) hx11_c6 (by decide)
        obtain ⟨c8, rc8, hc8pc, hc8m, hx12_c8, hc8r⟩ := step_li_nat_ex (idx := 1051) (rd := .x12) (rd_nat := FP_L_BTMP)
          (by omega) hc7pc dec_1051 (by decide) (by decide) (by decide)
        obtain ⟨c9, rc9, hc9pc, hc9m, hx1_c9, hc9r⟩ := step_jal_ex (regions := regions) (s := c8)
          (idx := 1052) (target := 99) (rd := .x1) (by omega) hc8pc dec_1052
          (pc_jal_bwd (idx := 1052) (off := 2093340) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
        have hm_c9_z6 : c9.mem = z6.mem :=
          hc9m.trans (hc8m.trans (hc7m.trans (hc6m.trans (hc5m.trans (hc4m.trans (hc3m.trans (hc2m.trans hc1m)))))))
        have hregs_c9 : FPRegs lay c9 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hc9r r hne.2.2.2).trans ((hc8r r hne.2.2.1).trans ((hc7r r hne.2.1).trans
              ((hc6r r hne.2.1).trans ((hc5r r hne.2.1).trans ((hc4r r hne.1).trans
                ((hc3r r hne.1).trans ((hc2r r hne.1).trans (hc1r r))))))))) hregs_z6
        obtain ⟨c10, rc10, hc10pc, hreg_c10, hmem_c10, hcp_c10⟩ := run_bi_copy (regions := regions) (s := c9)
          (dst := lay.slot 13) (src := lay.slot 4) (L := FP_L_BTMP) (ret := 1053)
          hslot13_btmp_ok hslot4_btmp_ok.toRead
          (Or.inr (Or.inr (by simp only [FPLayout.slot]; have := p.hLBtmp_le_W; omega)))
          (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by omega) hc9pc hx1_c9
          ((hc9r .x10 (by decide)).trans ((hc8r .x10 (by decide)).trans ((hc7r .x10 (by decide)).trans ((hc6r .x10 (by decide)).trans ((hc5r .x10 (by decide)).trans hx10_c4)))))
          ((hc9r .x11 (by decide)).trans ((hc8r .x11 (by decide)).trans hx11_c7))
          ((hc9r .x12 (by decide)).trans hx12_c8)
        have hregs_c10 : FPRegs lay c10 := FPRegs.of_leaf hreg_c10 hregs_c9
        have hq_13_c10 : getS c10 (lay.slot 13) FP_L_BTMP = q := by
          have h4_c9 : getS c9 (lay.slot 4) FP_L_W = q := by
            rw [show getS c9 (lay.slot 4) FP_L_W = getS sq (lay.slot 4) FP_L_W from
              getS_congr fun _ _ => by simp [rdW, MachineState.getMem, hm_c9_z6, hmz6_q], hq_slot4]
          have htr := getS_trunc_eq (s := c9) (s' := c9) (dst := lay.slot 4) (src := lay.slot 4)
            (Ls := FP_L_W) (Ld := FP_L_BTMP) hBtmp_pos p.hLBtmp_le_W
            (fun _ _ => rfl) (by rw [h4_c9]; exact hq_fit_btmp.1) (by rw [h4_c9]; exact hq_fit_btmp.2)
          rw [hcp_c10.2, htr, h4_c9]
        -- Overflow bounds for run_fl_updb
        have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
        have hpow_le : (88637 / 50000 : ℚ) ^ i ≤ (88637 / 50000 : ℚ) ^ FP_N :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have hprod_b_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ q * B0 ⟨j, hjk⟩ c ∧
            q * B0 ⟨j, hjk⟩ c < 2 ^ (64 * FP_L_BTMP - 1) := by
          intro c
          have hent : |(B0 ⟨j, hjk⟩ c : ℚ)| ≤ p.S1 := by
            unfold FPParams.S1; exact_mod_cast p.entry_abs_le hrows_S1 ⟨j, hjk⟩ c
          have hprod : |((q * B0 ⟨j, hjk⟩ c : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
            push_cast; rw [abs_mul]
            have h1 : |(q : ℚ)| * |(B0 ⟨j, hjk⟩ c : ℚ)| ≤ 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * p.S1 :=
              mul_le_mul hq_bnd hent (abs_nonneg _) (by positivity)
            have h2 : 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * p.S1 ≤ 7 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 ^ 2 := by
              have h3 : 3 * (88637 / 50000 : ℚ) ^ i ≤ 7 * (88637 / 50000 : ℚ) ^ FP_N := by
                have : (0 : ℚ) ≤ (88637 / 50000 : ℚ) ^ i := by positivity
                linarith
              calc 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * p.S1
                  = (3 * (88637 / 50000 : ℚ) ^ i) * p.S1 ^ 2 := by ring
                _ ≤ (7 * (88637 / 50000 : ℚ) ^ FP_N) * p.S1 ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
            exact lt_of_le_of_lt (h1.trans h2) p.hSR_Btmp_fit
          have hI : |q * B0 ⟨j, hjk⟩ c| < 2 ^ (64 * FP_L_BTMP - 1) := int_abs_lt_pow2_of_rat hprod
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hres_b_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_BTMP - 1) : Int) ≤ B_cur ⟨i, hi⟩ c - q * B0 ⟨j, hjk⟩ c ∧
            B_cur ⟨i, hi⟩ c - q * B0 ⟨j, hjk⟩ c < 2 ^ (64 * FP_L_BTMP - 1) := by
          intro c
          have heq : B_cur ⟨i, hi⟩ c - q * B0 ⟨j, hjk⟩ c = B_next ⟨i, hi⟩ c := by
            dsimp only [B_next]; unfold rowUpdate
            simp only [ite_true, congrFun (sri.hpref j hji) c]
          rw [heq]
          have h1 : |(B_next ⟨i, hi⟩ c : ℚ)| < (2 : ℚ) ^ (64 * FP_L_BTMP - 1) := by
            have h2 : 7 * (88637 / 50000 : ℚ) ^ i * p.S1 ^ 2 ≤ 7 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 ^ 2 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (sq_nonneg _)
            exact lt_of_le_of_lt ((hB_next_bnd c).trans h2) p.hSR_Btmp_fit
          have hI : |B_next ⟨i, hi⟩ c| < 2 ^ (64 * FP_L_BTMP - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hq_fit_upb : -(2 ^ (64 * FP_L_UPB - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_UPB - 1) := by
          have h1 : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_UPB - 1) := by
            have h2 : 3 * (88637 / 50000 : ℚ) ^ i * p.S1 ≤ 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 := by
              have hS1nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
              calc 3 * (88637 / 50000 : ℚ) ^ i * p.S1
                  = (3 * (88637 / 50000 : ℚ) ^ i) * p.S1 := by ring
                _ ≤ (3 * (88637 / 50000 : ℚ) ^ FP_N) * p.S1 :=
                    mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_left hpow48_le (by norm_num)) hS1nn
                _ = 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 := by ring
            exact lt_of_le_of_lt (hq_bnd.trans h2) p.hSR_q_fit_UPB
          have hI : |q| < 2 ^ (64 * FP_L_UPB - 1) := by exact_mod_cast h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hB_fit_upb : ∀ c : Fin k, -(2 ^ (64 * FP_L_UPB - 1) : Int) ≤ B0 ⟨j, hjk⟩ c ∧
            B0 ⟨j, hjk⟩ c < 2 ^ (64 * FP_L_UPB - 1) := by
          intro c
          have hent : |(B0 ⟨j, hjk⟩ c : ℚ)| ≤ p.S1 := by
            unfold FPParams.S1; exact_mod_cast p.entry_abs_le hrows_S1 ⟨j, hjk⟩ c
          have hlt : |(B0 ⟨j, hjk⟩ c : ℚ)| < (2 : ℚ) ^ (64 * FP_L_UPB - 1) := lt_of_le_of_lt hent p.hS1_fit_UPB
          have hI : |B0 ⟨j, hjk⟩ c| < 2 ^ (64 * FP_L_UPB - 1) := int_abs_lt_pow2_of_rat hlt
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hmem_c10_s : MemExcept s c10 (fun a => InRange a (lay.slot 4) (lay.slot 5) ∨ InRange a (lay.slot 13) (lay.slot 14)) :=
          ((MemExcept.of_memOnlyIn_range hmem_sq_s).mono fun _ h => Or.inl h).trans
            ((MemExcept.of_mem_eq (hm_c9_z6.trans hmz6_q) _).trans
              ((MemExcept.of_memOnlyIn_range hmem_c10).mono fun a ha => by
                right; simp only [InRange, FPLayout.slot] at ha ⊢; have := p.hLBtmp_le_W; omega))
        -- Run fl_updb!
        obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hbtmp_u1⟩ :=
          run_fl_updb lay p B0 hjk q (fun c => B_cur ⟨i, hi⟩ c) hprod_b_fit hres_b_fit
            hB_fit_upb hq_fit_upb
            hc10pc hregs_c10
            (by rw [hmem_c10_s (lay.sb + 72) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h72])
            hq_13_c10
            (fun r u hr hu => by
              rw [hmem_c10_s.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun w hw => by simp only [InRange, FPLayout.slot, FPLayout.bAddr, FPLayout.bBase]; omega)]
              exact hB_mem r u hr hu)
            (fun t ht => by
              rw [hmem_c10_s.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by simp only [InRange, FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase]; omega)]
              exact hbtmp t ht)
        -- Overflow bounds for run_fl_updm
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        have hprod_m_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q * MU j l ∧ q * MU j l < 2 ^ (64 * FP_L_W - 1) := by
          intro l hl
          have hmu_le := p.mu_abs_le_powP hk_le_N inv hji hl
          have h1 : |((q * MU j l : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
            push_cast; rw [abs_mul]
            have h2 : |(q : ℚ)| * |(MU j l : ℚ)| ≤ 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P :=
              mul_le_mul hq_bnd hmu_le (abs_nonneg _) (by positivity)
            have h3 : 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P ≤ 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by
              have hnn : 0 ≤ p.S1 * (2 : ℚ) ^ FP_P := mul_nonneg hS1_nn hP_pos.le
              calc 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P
                  = (3 * (88637 / 50000 : ℚ) ^ i) * (p.S1 * (2 : ℚ) ^ FP_P) := by ring
                _ ≤ (3 * (88637 / 50000 : ℚ) ^ FP_N) * (p.S1 * (2 : ℚ) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
                _ = 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by ring
            exact lt_of_le_of_lt (h2.trans h3) p.hSR_MU_fit
          have hI : |q * MU j l| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hres_m_fit : ∀ l < j, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ MU_cur l - q * MU j l ∧
            MU_cur l - q * MU j l < 2 ^ (64 * FP_L_W - 1) := by
          intro l hl
          have hcur := hMU_cur_bnd l (by omega)
          rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hcur
          have hmu_le := p.mu_abs_le_powP hk_le_N inv hji hl
          have h1 : |((MU_cur l - q * MU j l : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
            push_cast
            have htri := abs_sub (MU_cur l : ℚ) ((q : ℚ) * (MU j l : ℚ))
            rw [abs_mul] at htri
            have hmul : |(q : ℚ)| * |(MU j l : ℚ)| ≤ 3 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P :=
              mul_le_mul hq_bnd hmu_le (abs_nonneg _) (by positivity)
            have h2 : 7 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P ≤ 7 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by
              have hnn : 0 ≤ p.S1 * (2 : ℚ) ^ FP_P := mul_nonneg hS1_nn hP_pos.le
              calc 7 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P
                  = (7 * (88637 / 50000 : ℚ) ^ i) * (p.S1 * (2 : ℚ) ^ FP_P) := by ring
                _ ≤ (7 * (88637 / 50000 : ℚ) ^ FP_N) * (p.S1 * (2 : ℚ) ^ FP_P) :=
                    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
                _ = 7 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 * (2 : ℚ) ^ FP_P := by ring
            have hsum : |(MU_cur l : ℚ)| + |(q : ℚ)| * |(MU j l : ℚ)| ≤ 7 * (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P := by
              have hA : (0 : ℚ) ≤ (88637 / 50000 : ℚ) ^ i * p.S1 * (2 : ℚ) ^ FP_P := by positivity
              linarith
            exact lt_of_le_of_lt ((htri.trans hsum).trans h2) p.hSR_prod_fit
          have hI : |MU_cur l - q * MU j l| < 2 ^ (64 * FP_L_W - 1) := int_abs_lt_pow2_of_rat h1
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hq4_u1 : getS u1 (lay.slot 4) FP_L_W = q := by
          rw [hmem_u1.getS_eq hslot4_ok.lt_pow64 (fun t ht => not_fpUpdbMod_slot4 lay p ht)]
          rw [hmem_c10.getS_eq hslot4_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot]; omega))]
          rw [getS_of_mem_eq (hm_c9_z6.trans hmz6_q), hq_slot4]
        -- Run fl_updm!
        have h72_u1 : rdW u1 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hmem_u1 (lay.sb + 72) (by omega) (by
            simp only [FPUpdbMod, MulsHdr, InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
            rintro (h|h|h|h|h) <;> omega)]
          rw [hmem_c10_s (lay.sb + 72) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h72]
        have hq_fit_U : -(2 ^ (64 * FP_L_UPDM - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_UPDM - 1) := by
          have hpowq : (2 : ℚ) ^ (64 * FP_L_BTMP - 1) ≤ (2 : ℚ) ^ (64 * FP_L_UPDM - 1) :=
            pow_le_pow_right₀ (by norm_num) (by decide)
          have hle : |(q : ℚ)| < (2 : ℚ) ^ (64 * FP_L_UPDM - 1) := by
            have h1 : |(q : ℚ)| ≤ 3 * (88637 / 50000 : ℚ) ^ i * p.S1 := hq_bnd
            have h2 : 3 * (88637 / 50000 : ℚ) ^ i * p.S1 ≤ 3 * (88637 / 50000 : ℚ) ^ FP_N * p.S1 := by
              have hnn : 0 ≤ p.S1 := by linarith [p.hS1_ge]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hnn
            exact lt_of_le_of_lt (h1.trans h2) (lt_of_lt_of_le p.hSR_q_fit hpowq)
          have hI : |q| < 2 ^ (64 * FP_L_UPDM - 1) := int_abs_lt_pow2_of_rat hle
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hMU_fit_U : ∀ l < j, -(2 ^ (64 * FP_L_UPDM - 1) : Int) ≤ MU j l ∧ MU j l < 2 ^ (64 * FP_L_UPDM - 1) := by
          intro l hl
          have hle : |(MU j l : ℚ)| ≤ (2 : ℚ) ^ FP_P := p.mu_abs_le_powP hk_le_N inv hji hl
          have hpowP : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_UPDM - 1) :=
            pow_lt_pow_right₀ (by norm_num) (by decide)
          have hlt : |(MU j l : ℚ)| < (2 : ℚ) ^ (64 * FP_L_UPDM - 1) := lt_of_le_of_lt hle hpowP
          have hI : |MU j l| < 2 ^ (64 * FP_L_UPDM - 1) := int_abs_lt_pow2_of_rat hlt
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        obtain ⟨u2, ru2, hpcu2, hregs_u2, hmem_u2, hmur_u2⟩ :=
          run_fl_updm lay p MU hjk q MU_cur hprod_m_fit hres_m_fit hq_fit_U hMU_fit_U
            hpcu1 hregs_u1 h72_u1 hq4_u1
            (fun t ht => by
              rw [hmem_u1.getS_eq (lay.muAddr_ok hjk ht).lt_pow64 (fun w hw => by
                have hlo : lay.muBase ≤ lay.muAddr j t + 8 * w := by simp only [FPLayout.muAddr]; omega
                have hle : lay.dBase ≤ lay.muBase := by simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega
                simp only [FPUpdbMod, MulsHdr, InRange, FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hlo hle ⊢
                have := p.hLBtmp_le_W
                rintro (h|h|h|h|h) <;> omega)]
              rw [hmem_c10_s.getS_eq (lay.muAddr_ok hjk ht).lt_pow64 (fun w hw => by simp only [InRange, FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)]
              exact hMU_mem j t hji ht)
            (fun t ht => by
              rw [hmem_u1.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => by
                have hlo : lay.dBase ≤ lay.muRowAddr t + 8 * w := by
                  simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase]; omega
                simp only [FPUpdbMod, MulsHdr, InRange, FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hlo ⊢
                have := p.hLBtmp_le_W
                rintro (h|h|h|h|h) <;> omega)]
              rw [hmem_c10_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw => by simp only [InRange, FPLayout.slot, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)]
              exact hMUr t (by omega))
        have hmem_z6_u2 : MemExcept z6 u2 (FPSRBodyMod lay) :=
          ((MemExcept.of_mem_eq hm_c9_z6 _).trans ((MemExcept.of_memOnlyIn_range hmem_c10).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; have := p.hLBtmp_le_W; omega)).trans
            ((hmem_u1.mono fun a ha => by
              rcases ha with h|h|h|h|h
              · right; left; exact h
              · right; right; left; exact h
              · right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; have := p.h11Btmp_le_4W; omega
              · right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
              · right; right; right; right; left; exact h).trans
              (hmem_u2.mono fun a ha => by
                rcases ha with h|h|h|h
                · left; exact h
                · right; right; left; exact h
                · right; right; right; left; simp only [InRange, FPLayout.slot] at h ⊢; omega
                · right; right; right; right; right
                  simp only [InRange, FPLayout.muRowAddr, FPLayout.muBase] at h ⊢
                  have := Nat.mul_le_mul_right (8 * FP_L_W) hjk.le; omega))
        have hrc1_9 := ((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)
        refine ⟨u2, (((hrc1_9.thenDo rc10).thenDo ru1).thenDo ru2).mono (by omega) (by omega),
          hpcu2, hregs_u2, hmem_z6_u2,
          fun t ht => by
            rw [hmem_u2.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w hw => by
              have hhi : lay.btmpAddr t + 8 * w < lay.dBase := by
                have h1 : (t + 1) * (8 * FP_L_BTMP) ≤ k * (8 * FP_L_BTMP) := Nat.mul_le_mul_right _ ht
                rw [Nat.add_mul, one_mul] at h1; simp only [FPLayout.btmpAddr, FPLayout.dBase]; omega
              have hlo : lay.slot 18 ≤ lay.btmpAddr t + 8 * w := by
                simp only [FPLayout.slot, FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase]; omega
              have hd_le : lay.dBase ≤ lay.muRowBase := by simp only [FPLayout.muRowBase, FPLayout.rBase]; omega
              simp only [FPUpdmMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at hhi hlo hd_le ⊢
              rintro (h|h|h|h) <;> omega)]
            rw [hbtmp_u1 t ht]; dsimp only [B_next]; unfold rowUpdate
            simp only [ite_true, congrFun (sri.hpref j hji) ⟨t, ht⟩],
          fun t ht => by dsimp only [MU_next]; simp only [ht, ite_true]; exact hmur_u2 t ht⟩
    -- 1138..1141: f_j := j - 1; J fl_sr (1011)
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5_n1, hrn1⟩ := step_ld_ex (regions := regions) (s := sn)
      (idx := 1138) (addr := lay.sb + 72) (by omega) hpcn dec_1138
      (by rw [hregsn.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
    have h72_sn : rdW sn (lay.sb + 72) = BitVec.ofNat 64 j := by
      rw [hmemn (lay.sb + 72) (by omega) (not_fpSRBodyMod_sb72 lay), rdW_of_mem_eq hmz6_q,
        hmem_sq_s.rdW_eq (by omega) (by simp only [FPLayout.slot, FPLayout.tb]; omega), h72]
    have hdec_val : BitVec.ofNat 64 j + signExtend12 (4095 : BitVec 12) =
        if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1) := by
      by_cases hj0 : j = 0
      · subst hj0; simp only [ite_true, sext12_neg1]; decide
      · simp only [hj0, ite_false]; exact bv64_sub_one (by omega) (by have := p.hN_lt; omega)
    obtain ⟨n2, rn2, hpcn2, hmn2, hx5_n2, hrn2⟩ := step_alu_ex (regions := regions) (s := n1)
      (idx := 1139) (rd := .x5) (val := if j = 0 then BitVec.ofInt 64 (-1) else BitVec.ofNat 64 (j - 1))
      (by omega) hpcn1 dec_1139 rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
      (by dsimp only [execInstrBr]; rw [hx5_n1, h72_sn, hdec_val]) (by decide)
    obtain ⟨n3, rn3, hpcn3, hwr_n3, hfr_n3, hrn3⟩ := step_sd_ex (regions := regions) (s := n2)
      (idx := 1140) (addr := lay.sb + 72) (by omega) hpcn2 dec_1140
      (by rw [(hrn2 .x21 (by decide)).trans ((hrn1 .x21 (by decide)).trans hregsn.hx21),
        show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      hs72w.1 hs72w.2.1 hs72w.2.2
    obtain ⟨n4, rn4, hpcn4, hmn4, hrn4⟩ := step_j_ex (regions := regions) (s := n3)
      (idx := 1141) (target := 1011) (by omega) hpcn3 dec_1141
      (pc_jal_bwd (idx := 1141) (off := 2096632) (target := 1011) (by decide) (by decide) (by omega) (by omega))
    have hregs_n4 : FPRegs lay n4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrn4 r).trans ((hrn3 r).trans ((hrn2 r hne5).trans (hrn1 r hne5)))) hregsn
    have hmem_step : MemExcept s n4 (FPSRMod lay) := by
      have h1 : MemExcept s z6 (FPSRMod lay) :=
        ((MemExcept.of_memOnlyIn_range hmem_sq_s).mono fun a ha => by
          right; right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega).trans
          (MemExcept.of_mem_eq hmz6_q _)
      have h2 : MemExcept z6 sn (FPSRMod lay) := hmemn.mono fun _ h => Or.inr h
      have h3 : MemExcept sn n4 (FPSRMod lay) :=
        ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans
          (fun a halt hnot => hfr_n3 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hmn4 _)
      exact (h1.trans h2).trans h3
    have hmem_n4_sn : MemExcept sn n4 (fun a => a = lay.sb + 72) :=
      ((MemExcept.of_mem_eq (hmn2.trans hmn1) _).trans (fun a halt hnot => hfr_n3 a halt hnot)).trans
        (MemExcept.of_mem_eq hmn4 _)
    have htail_next : ∀ r (hr : i < r) (hrk : r < k), B_next ⟨r, hrk⟩ = B0 ⟨r, hrk⟩ := by
      intro r hr hrk
      funext c; dsimp only [B_next]; unfold rowUpdate
      have hne : (⟨r, hrk⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      simp only [hne, ite_false]; exact congrFun (htail r hr hrk) c
    have hbD_next : ∀ m ≤ k, bD (gramMat B_next) m = bD (gramMat B0) m := fun m hm =>
      (bD_rowUpdate_eq B_cur hji hi q hm).trans (hbD m hm)
    obtain ⟨sf, B', rf, hpcf, hregsf, hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩ :=
      ih B_next MU_next n4 hsri_next htail_next hbD_next hpcn4 hregs_n4
        (by rw [rdW_of_mem_eq hmn4, hwr_n3, hx5_n2])
        (by rw [hmem_step.getS_eq hslot20_ok.lt_pow64 (fun t ht => not_fpSRMod_tone lay ht), htone])
        (fun r u hr hu => by
          rw [hmem_step.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t ht => not_fpSRMod_bAddr lay hr hu ht)]
          exact hB_mem r u hr hu)
        (fun a b ha hb => by
          rw [hmem_step.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t _ => not_fpSRMod_muAddr lay)]
          exact hMU_mem a b ha hb)
        (fun t ht => by
          rw [hmem_n4_sn.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
          exact hbtmp_n t ht)
        (fun t ht => by
          rw [hmem_n4_sn.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
          exact hMUr_n t ht)
    have hmax1 : max (FP_L_W - FP_P_WORDS) FP_L_W = FP_L_W := Nat.max_eq_right (by omega)
    have hr1_12 := (((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)
    have hr14_19 := (((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hrz1_5 := ((((GuardedRunsLe.of_exact rz1).thenDo (GuardedRunsLe.of_exact rz2)).thenDo (GuardedRunsLe.of_exact rz3)).thenDo (GuardedRunsLe.of_exact rz4)).thenDo (GuardedRunsLe.of_exact rz5)
    have hrn1_4 := (((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rn2)).thenDo (GuardedRunsLe.of_exact rn3)).thenDo (GuardedRunsLe.of_exact rn4)
    have hr_body := ((((((hr1_12.thenDo r13).thenDo hr14_19).thenDo rq).thenDo hrz1_5).thenDo rz6).thenDo rn).thenDo hrn1_4
    refine ⟨sf, B', (hr_body.thenDo rf).mono (by rw [hmax1, add_mul, one_mul]; omega) (by rw [hmax1, add_mul, one_mul]; simp only [instructionCycles]; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩

/-- Full verified `fl_sr` (`1008..1141` -> `1142`): 1-pass backward size-reduction of row `i`. -/
theorem run_fl_sr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B0 : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B0 MU D i FP_P p.alpha)
    (hrows_S1 : ∀ a (ha : a < k), rowSqQ B0 a ha ≤ p.S1 ^ 2)
    (hMU_init : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B0 i l hi (by omega)| ≤
        293 * ((22893 / 6250 : ℚ) ^ l * p.S1 / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_ldtmp_d))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r u (hr : r < k) (hu : u < k), getS s (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ ⟨u, hu⟩)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hbtmp : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = B0 ⟨i, hi⟩ ⟨t, ht⟩)
    (hMUr : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    ∃ (sf : State) (B' : Fin k → Fin k → Int),
      GuardedRunsLe regions s sf (cyFPSR k) (cyFPSR k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srdone) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPSRMod lay) ∧
      SameRowLat B' B0 ∧
      (Matrix.of B').det = (Matrix.of B0).det ∧
      (∀ a (ha : a < i), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
      (∀ a (_ha : i < a) (hak : a < k), B' ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
      (∀ m ≤ k, bD (gramMat B') m = bD (gramMat B0) m) ∧
      (∀ l (hl : l < i), |gsMuQ B' i l hi (by omega)| ≤ 501 / 1000) ∧
      (∀ t (ht : t < k), getS sf (lay.btmpAddr t) FP_L_BTMP = B' ⟨i, hi⟩ ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs72w := hhdr.word (show 9 < 32 by decide)
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  -- 1008..1010: LD x5, 64(x21); ADDI x5, x5, -1; SD x5, 72(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1008) (addr := lay.sb + 64) (by omega) hpc dec_1008
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_addi_neg1_ex (idx := 1009) (rd := .x5)
    (by omega) hpc1 dec_1009 (hx5_1.trans h64) hi1 (by have := lay.hkN; have := p.hN_lt; omega) (by decide)
  obtain ⟨s3, r3, hpc3, hwr3, hfr3, hr3⟩ := step_sd_ex (regions := regions) (s := s2)
    (idx := 1010) (addr := lay.sb + 72) (by omega) hpc2 dec_1010
    (by rw [(hr2 .x21 (by decide)).trans ((hr1 .x21 (by decide)).trans hregs.hx21),
      show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    hs72w.1 hs72w.2.1 hs72w.2.2
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r).trans ((hr2 r hne5).trans (hr1 r hne5))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 72) :=
    (MemExcept.of_mem_eq (hm2.trans hm1) _).trans (fun a halt hnot => hfr3 a halt hnot)
  have hsri0 : FPSizeRedInv B0 B0 MU MU_row i i FP_P hi p.S1 :=
    { hrem := le_rfl
      hlat := sameRowLat_refl B0
      hdet := rfl
      hpref := fun _ _ => rfl
      hred := fun t ht1 ht2 => by omega
      hmag := fun l hl => by
        have h1 := p.gsMuQ_abs_le hi hl inv (hrows_S1 i hi)
        have h2 : (587 / 500 : ℚ) ^ l ≤ (587 / 500 : ℚ) ^ i := pow_le_pow_right₀ (by norm_num) (by omega)
        have h3 : p.S1 * (587 / 500 : ℚ) ^ l ≤ p.S1 * (587 / 500 : ℚ) ^ i :=
          mul_le_mul_of_nonneg_left h2 (by linarith [p.hS1_ge])
        simp only [Nat.sub_self, pow_zero, one_mul]; linarith
      herr := fun l hl => by
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact hMU_init l hl
      hbnd := fun c => by
        simp only [Nat.sub_self, pow_zero, sub_self, mul_zero, zero_mul, add_zero]
        exact entry_abs_le_of_rowSqQ B0 hi (by linarith [p.hS1_ge]) (hrows_S1 i hi) c }
  obtain ⟨sf, B', rf, hpcf, hregsf, hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩ :=
    fl_sr_loop lay p B0 MU D hi1 hi inv hrows_S1 i B0 MU_row s3 hsri0 (fun _ _ _ => rfl) (fun _ _ => rfl) hpc3 hregs3
      (by simp only [show i ≠ 0 by omega, ite_false]; exact hwr3.trans hx5_2)
      (by rw [hmem3.getS_eq hslot20_ok.lt_pow64 (fun t _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone])
      (fun r u hr hu => by rw [hmem3.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun t _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r u hr hu)
      (fun a b ha hb => by rw [hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem a b ha hb)
      (fun t ht => by rw [hmem3.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hbtmp t ht)
      (fun t ht => by rw [hmem3.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMUr t ht)
  have hi_le_k : i ≤ k := hi.le
  have hmul : i * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) ≤
      k * (60 + (7 + 9 * FP_L_W) + (4 + 15 * FP_L_W) + (8 + 8 * FP_L_W) + (4 + 8 * FP_L_BTMP) + cyFPUpdb k + cyFPUpdm k) :=
    Nat.mul_le_mul_right _ hi_le_k
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)
  refine ⟨sf, B', (hr_pre.thenDo rf).mono (by unfold cyFPSR; omega) (by unfold cyFPSR; omega),
    hpcf, hregsf, (hmem3.mono fun _ h => Or.inl h).trans hmemf, hlatf, hdetf, hpreff, htailf, hbDf, hredf, hbtmpf⟩

-- =====================================================================
-- 7. Verified `fl_sttmp` (`1142..1161` -> `1162`): truncate `B_tmp` -> `B[i]`
-- =====================================================================

private theorem fl_sttmp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (rowI : Fin k → Int)
    {i : Nat} (hi : i < k)
    (hrow_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ rowI c ∧ rowI c < 2 ^ (64 * FP_L_B - 1)) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 232) = BitVec.ofNat 64 c →
      (∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = rowI ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (lay.bAddr i t) FP_L_B = rowI ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) (rem * (25 + (7 + 9 * FP_L_BTMP)) + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) ∧
        (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = rowI ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs232r := hhdr.toRead.word (show 29 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hBtmp_pos : 0 < FP_L_BTMP := by have := p.hLB_pos; have := p.hLB_lt_Btmp; omega
  intro rem
  induction rem with
  | zero =>
    intro c s hc hpc hregs _ h232 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1144) (addr := lay.sb + 232) (by omega) hpc dec_1144
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1145) (target := 1162) (by omega) hpc1 dec_1145
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc1]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s1.setPC) (pc_branch_fwd (idx := 1145) (off := 68) (target := 1162) (by decide) (by omega)))
    refine ⟨s2, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
      hpc2, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r).trans (hr1 r hne5)) hregs,
      MemExcept.of_mem_eq (hm2.trans hm1) _, fun t ht => by
        rw [getS_of_mem_eq (hm2.trans hm1)]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro c s hc hpc hregs h64 h232 hbtmp hdone
    have hck : c < k := by omega
    have hb_ok := lay.bAddr_ok hi hck
    have hbtmp_ok := lay.btmpAddr_ok hck
    -- 1144..1145: LD x5, 232(x21); BGE x5, x8, fl_sttmp_d (not taken)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1144) (addr := lay.sb + 232) (by omega) hpc dec_1144
      (by rw [hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
      (idx := 1145) (target := 1146) (by omega) hpc1 dec_1145
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_1, h232, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc1, pc_add4]; rfl)
    -- 1146..1151: x10 = lay.bAddr i c
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1146) (addr := lay.sb + 64) (by omega) hpc2 dec_1146
      (by rw [(hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have h64_2 : rdW s2 (lay.sb + 64) = BitVec.ofNat 64 i := by rw [rdW_of_mem_eq (hm2.trans hm1), h64]
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 1147) (rd := .x7)
      (by omega) hpc3 dec_1147 (hx7_3.trans h64_2) ((hr3 .x27 (by decide)).trans ((hr2 .x27).trans ((hr1 .x27 (by decide)).trans hregs.hx27))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 1148) (rd := .x7)
      (by omega) hpc4 dec_1148 ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans ((hr1 .x19 (by decide)).trans hregs.hx19)))) hx7_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx28_6, hr6⟩ := step_li_nat_ex (idx := 1149) (rd := .x28) (rd_nat := 8 * FP_L_B)
      (by omega) hpc5 dec_1149 (by decide) (by decide) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx28_7, hr7⟩ := step_mul_nat_ex (idx := 1150) (rd := .x28)
      (by omega) hpc6 dec_1150 ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232)))))) hx28_6 (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_add_nat_ex (idx := 1151) (rd := .x10)
      (by omega) hpc7 dec_1151 ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)) hx28_7 (by decide)
    -- 1152..1157: bi_sext(bAddr i c, btmpAddr c, FP_L_BTMP, FP_L_B)
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_li_nat_ex (idx := 1152) (rd := .x6) (rd_nat := 8 * FP_L_BTMP)
      (by omega) hpc8 dec_1152 (by decide) (by decide) (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ := step_mul_nat_ex (idx := 1153) (rd := .x6)
      (by omega) hpc9 dec_1153 ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5).trans (hx5_1.trans h232))))))))) hx6_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_add_nat_ex (idx := 1154) (rd := .x11)
      (by omega) hpc10 dec_1154 ((hr10 .x20 (by decide)).trans ((hr9 .x20 (by decide)).trans ((hr8 .x20 (by decide)).trans ((hr7 .x20 (by decide)).trans ((hr6 .x20 (by decide)).trans ((hr5 .x20 (by decide)).trans ((hr4 .x20 (by decide)).trans ((hr3 .x20 (by decide)).trans ((hr2 .x20).trans ((hr1 .x20 (by decide)).trans hregs.hx20)))))))))) hx6_10 (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1155) (rd := .x12) (rd_nat := FP_L_BTMP)
      (by omega) hpc11 dec_1155 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_li_nat_ex (idx := 1156) (rd := .x13) (rd_nat := FP_L_B)
      (by omega) hpc12 dec_1156 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
      (idx := 1157) (target := 773) (rd := .x1) (by omega) hpc13 dec_1157
      (pc_jal_bwd (idx := 1157) (off := 2095616) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm14_s : s14.mem = s.mem :=
      hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))))))
    have hdisj : lay.bAddr i c + 8 * FP_L_B ≤ lay.btmpAddr c := by
      have hrc : i * k + c + 1 ≤ k * k := by
        have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
        omega
      have h1 : (i * k + c + 1) * FP_L_B ≤ k * k * FP_L_B := Nat.mul_le_mul_right _ hrc
      have heq1 : lay.bAddr i c + 8 * FP_L_B = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
        simp only [FPLayout.bAddr, FPLayout.bStride]; ring
      have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
        simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
      simp only [FPLayout.btmpAddr]; omega
    obtain ⟨s15, r15, hpc15, hreg15, hmem15, _, _, htrunc15⟩ := run_bi_sext (regions := regions) (s := s14)
      (dst := lay.bAddr i c) (src := lay.btmpAddr c) (Ls := FP_L_BTMP) (Ld := FP_L_B) (ret := 1158)
      hb_ok hbtmp_ok.toRead (Or.inr (Or.inl hdisj)) hBtmp_pos p.hLB_pos
      (by have := p.hLBtmp_le_W; have := p.hW_lt; omega) (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega)
      (by omega) hpc14 hx1_14
      ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))))
      ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)))
      ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
      ((hr14 .x13 (by decide)).trans hx13_13)
    have hregs14 : FPRegs lay s14 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr14 r hne.2.2.2.2.2.2.2.2).trans ((hr13 r hne.2.2.2.2.2.2.1).trans ((hr12 r hne.2.2.2.2.2.1).trans
          ((hr11 r hne.2.2.2.2.1).trans ((hr10 r hne.2.1).trans ((hr9 r hne.2.1).trans
            ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.2.2.2.2.2.1).trans ((hr6 r hne.2.2.2.2.2.2.2.1).trans
              ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.2.1).trans
                ((hr2 r).trans (hr1 r hne.1)))))))))))))) hregs
    have hregs15 : FPRegs lay s15 := FPRegs.of_leaf hreg15 hregs14
    -- 1158..1161: c := c + 1; J fl_sttmp
    obtain ⟨s16, r16, hpc16, hm16, hx5_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
      (idx := 1158) (addr := lay.sb + 232) (by omega) hpc15 dec_1158
      (by rw [hregs15.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232r.1 hs232r.2.1 hs232r.2.2 (by decide)
    have h232_15 : rdW s15 (lay.sb + 232) = BitVec.ofNat 64 c := by
      rw [hmem15.rdW_eq (by omega) (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
        rdW_of_mem_eq hm14_s, h232]
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_addi_nat_ex (idx := 1159) (rd := .x5) (off := 1)
      (by omega) hpc16 dec_1159 (hx5_16.trans h232_15) (by decide) (by decide) (by decide)
    obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
      (idx := 1160) (addr := lay.sb + 232) (by omega) hpc17 dec_1160
      (by rw [(hr17 .x21 (by decide)).trans ((hr16 .x21 (by decide)).trans hregs15.hx21),
        show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
      hs232w.1 hs232w.2.1 hs232w.2.2
    obtain ⟨s19, r19, hpc19, hm19, hr19⟩ := step_j_ex (regions := regions) (s := s18)
      (idx := 1161) (target := 1144) (by omega) hpc18 dec_1161
      (pc_jal_bwd (idx := 1161) (off := 2097084) (target := 1144) (by decide) (by decide) (by omega) (by omega))
    have hregs19 : FPRegs lay s19 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 r).trans ((hr18 r).trans ((hr17 r hne5).trans (hr16 r hne5)))) hregs15
    have hmem_step : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) := by
      have h1 : MemExcept s s15 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        (MemExcept.of_mem_eq hm14_s _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun a ha => by
          right; simp only [InRange, FPLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega)
      have h2 : MemExcept s15 s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bAddr i (c + 1))) :=
        ((MemExcept.of_mem_eq (hm17.trans hm16) _).trans
          (fun a halt hnot => hfr18 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
            (MemExcept.of_mem_eq hm19 _)
      exact h1.trans h2
    have hb_ic_new : getS s19 (lay.bAddr i c) FP_L_B = rowI ⟨c, hck⟩ := by
      have h1 : getS s19 (lay.bAddr i c) FP_L_B = getS s15 (lay.bAddr i c) FP_L_B := by
        apply getS_congr; intro t ht
        have h18 := hfr18 (lay.bAddr i c + 8 * t) (by have := hb_ok.lt_pow64; omega)
          (by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)
        simp only [rdW, MachineState.getMem, hm19, hm17, hm16] at h18 ⊢; exact h18
      have hsrc_val : getS s14 (lay.btmpAddr c) FP_L_BTMP = rowI ⟨c, hck⟩ := by
        rw [getS_of_mem_eq hm14_s]; exact hbtmp c hck
      rw [h1, htrunc15 p.hLB_lt_Btmp (by rw [hsrc_val]; exact (hrow_fit ⟨c, hck⟩).1) (by rw [hsrc_val]; exact (hrow_fit ⟨c, hck⟩).2), hsrc_val]
    have hmem_step_wide : MemExcept s s19 (fun a => a = lay.sb + 232 ∨ InRange a (lay.bAddr i c) (lay.bBase + (i + 1) * lay.bStride)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.bAddr, FPLayout.bStride] at ha ⊢
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
          have h2 : lay.bBase + (i + 1) * (8 * FP_L_B * k) = lay.bBase + i * (8 * FP_L_B * k) + k * (8 * FP_L_B) := by ring
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (c + 1) s19 (by omega) hpc19 hregs19
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), h64])
      (by rw [rdW_of_mem_eq hm19, hwr18, hx5_17])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by
          intro h; rcases h with h|h
          · simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · have hhi : lay.bAddr i (c + 1) ≤ lay.btmpBase := by
              have hrc : i * k + c + 1 ≤ k * k := by
                have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
                omega
              have h1 : (i * k + c + 1) * FP_L_B ≤ k * k * FP_L_B := Nat.mul_le_mul_right _ hrc
              have heq1 : lay.bAddr i (c + 1) = lay.bBase + 8 * ((i * k + c + 1) * FP_L_B) := by
                simp only [FPLayout.bAddr, FPLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
              omega
            simp only [InRange, FPLayout.btmpAddr] at h; omega)]
        exact hbtmp t ht)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hb_ic_new
        · rw [hmem_step.getS_eq (lay.bAddr_ok hi (by omega)).lt_pow64 (fun w hw => by
            intro h; rcases h with h|h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.bAddr] at h
              have h1 : (t + 1) * (8 * FP_L_B) ≤ c * (8 * FP_L_B) := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hmax : max FP_L_BTMP FP_L_B = FP_L_BTMP := Nat.max_eq_left p.hLB_lt_Btmp.le
    have hr_pre := (((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)
    have hr_post := (((GuardedRunsLe.of_exact r16).thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)
    have hr_body := (hr_pre.thenDo r15).thenDo hr_post
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; omega) (by rw [hmax, add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.bAddr, Nat.add_mul, one_mul] at ha ⊢; omega),
      hdonef⟩

/-- Full verified `fl_sttmp` (`1142..1161` -> `1162`): writes `B_tmp` (`FP_L_BTMP`) back into row `i` of `B` (`FP_L_B`). -/
theorem run_fl_sttmp {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (rowI : Fin k → Int)
    {s : State} {i : Nat} (hi : i < k)
    (hrow_fit : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ rowI c ∧ rowI c < 2 ^ (64 * FP_L_B - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_srdone))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (hbtmp : ∀ t (ht : t < k), getS s (lay.btmpAddr t) FP_L_BTMP = rowI ⟨t, ht⟩) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyFPSttmp k) (cyFPSttmp k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d) ∧
      FPRegs lay sf ∧
      MemExcept s sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) ∧
      (∀ t (ht : t < k), getS sf (lay.bAddr i t) FP_L_B = rowI ⟨t, ht⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hs232w := lay.hdr_ok.word (show 29 < 32 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1142) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1142 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1143) (addr := lay.sb + 232) (by omega) hpc1 dec_1143
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (232 : BitVec 12) = BitVec.ofNat 12 232 from rfl, bv64_add_sext12_nat (by decide)])
    hs232w.1 hs232w.2.1 hs232w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 232) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ :=
    fl_sttmp_loop lay p rowI hi hrow_fit k 0 s2 (by omega) hpc2 hregs2
      (by rw [hmem2 (lay.sb + 64) (by omega) (by omega), h64])
      (hwr2.trans hx5_1)
      (fun t ht => by rw [hmem2.getS_eq (lay.btmpAddr_ok ht).lt_pow64 (fun w _ => by simp only [FPLayout.btmpAddr, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hbtmp t ht)
      (fun t ht => by omega)
  have hmemf' : MemExcept s2 sf (fun a => a = lay.sb + 232 ∨ InRange a (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) :=
    hmemf.mono fun a ha => by
      rcases ha with rfl | ha; · left; rfl
      · right; simpa only [FPLayout.bAddr, zero_mul, add_zero] using ha
  refine ⟨sf, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo rf).mono
    (by unfold cyFPSttmp; omega) (by unfold cyFPSttmp; omega), hpcf, hregsf,
    (hmem2.mono fun _ h => Or.inl h).trans hmemf', hdonef⟩

end HermiteSVP.Gen
end Submission_GenFPLLLSteps
