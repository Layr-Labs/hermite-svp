import Submission.GenFPGram

/-!
# Verified Fixed-Point Cholesky Row Computation (`fp_chol_row`, 850..966)

Defines the pure mathematical recurrence `fpCholR` / `fpCholMU` (independent of RV64IM state)
and proves `run_fp_chol_row` computes `R_row[0..i+mode-1] = fpCholR` and `MU_row[0..i-1] = fpCholMU`
for BOTH `mode = 0` (unreduced pass) and `mode = 1` (reduced pass).
-/


set_option maxHeartbeats 1000000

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
  have hhi := lay.muAddr_hi ha hb
  have hw8 : 8 * t < 8 * FP_L_MU := Nat.mul_lt_mul_of_pos_left ht (by decide)
  simp only [FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange,
    FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h|h|h|h|h|h|h|h <;> omega

/-- Exact cycle bounds for `fp_chol_row`. -/
def cyFPCholInner : Nat :=
  65 + max (7 + 9 * FP_L_W) (4 + 8 * FP_L_W) +
  (88 + 56 * FP_L_MUL + FP_L_MUL * (13 + 21 * FP_L_MUL)) + (4 + 15 * FP_L_W) + 7 + 350

def cyFPCholBase (k : Nat) : Nat :=
  80 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (4 + 8 * (FP_L_W - FP_P_WORDS)) +
  (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
  (182 + 170 * FP_L_MUL + 128 * FP_L_MUL * (64 + 36 * FP_L_MUL)) + (4 + 8 * FP_L_W)

def cyFPCholOuter (k : Nat) : Nat := cyFPCholBase k + k * cyFPCholInner

def cyFPChol (k : Nat) : Nat :=
  30 + k * cyFPCholBase k + (k * (k - 1) / 2) * cyFPCholInner

/-- Position-sharpened Cholesky-row bound at row `i` with `mode ∈ {0,1}`. -/
def cyFPCholAt (k i mode : Nat) : Nat :=
  30 + (i + mode) * cyFPCholBase k + ((i + mode) * (i + mode - 1) / 2) * cyFPCholInner

theorem cyFPCholAt_le {k i mode : Nat} (h : i + mode ≤ k) :
    cyFPCholAt k i mode ≤ cyFPChol k := by
  unfold cyFPCholAt cyFPChol
  have hb : (i + mode) * cyFPCholBase k ≤ k * cyFPCholBase k :=
    Nat.mul_le_mul_right _ h
  have htri : (i + mode) * (i + mode - 1) / 2 ≤ k * (k - 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))
  have ht : ((i + mode) * (i + mode - 1) / 2) * cyFPCholInner ≤
      (k * (k - 1) / 2) * cyFPCholInner := Nat.mul_le_mul_right _ htri
  omega

private theorem chol_mul_pred_div2_mul (n : Nat) :
    2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd

private theorem chol_succ_mul_div2_mul (n : Nat) :
    2 * ((n + 1) * n / 2) = (n + 1) * n := by
  have h := chol_mul_pred_div2_mul (n + 1)
  simpa [Nat.add_sub_cancel] using h

private theorem chol_rem_half (rem : Nat) :
    rem + rem * (rem - 1) / 2 = (rem + 1) * rem / 2 := by
  apply Nat.mul_left_cancel (by decide : 0 < 2)
  rw [Nat.mul_add, chol_mul_pred_div2_mul rem, chol_succ_mul_div2_mul rem]
  have h : rem * (rem - 1) + 2 * rem = (rem + 1) * rem := by
    cases rem with
    | zero => simp
    | succ n => simp [Nat.mul_add, Nat.add_mul]; ring
  omega

private theorem chol_seg_step (j rem B I : Nat) :
    (B + j * I) + (rem * B + ((j + 1) * rem + rem * (rem - 1) / 2) * I + 5)
      ≤ (rem + 1) * B + (j * (rem + 1) + (rem + 1) * rem / 2) * I + 5 := by
  have h := chol_rem_half rem
  nlinarith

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
    (hR36 : ∀ t < j, |R_prev t| < (2 : Int) ^ (64 * FP_L_MUL - 1))
    (hMU36 : ∀ t < j, |(if j < i then MU j t else MU_prev t)| < (2 : Int) ^ (64 * FP_L_MUL - 1)) :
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
        have hdisj : lay.muAddr j l + 8 * FP_L_MU ≤ lay.slot 14 := by
          have hhi := lay.muAddr_hi hj_lt_k hl_lt_j
          simp only [FPLayout.slot, FPLayout.tb] at *
          omega
        obtain ⟨a15, ra15, ha15pc, ha15reg, ha15mem, _, hsext15, _⟩ := run_bi_sext (regions := regions) (s := a14)
          (dst := lay.slot 14) (src := lay.muAddr j l) (Ls := FP_L_MU) (Ld := FP_L_W) (ret := 896)
          hse_ok hmu_ok (Or.inr (Or.inr hdisj)) hLMU_pos hLW_pos (by decide) (by decide) (by omega)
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
    -- Narrowed operand facts for the `bi_mul_s` inner step (`L = FP_L_MUL`)
    have hRl_abs : |R_prev l| < (2 : Int) ^ (64 * FP_L_MUL - 1) := hR36 l hl_lt_j
    have hMUl_abs : |(if j < i then MU j l else MU_prev l)| < (2 : Int) ^ (64 * FP_L_MUL - 1) := hMU36 l hl_lt_j
    have hRl_lo : -(2 ^ (64 * FP_L_MUL - 1) : Int) ≤ R_prev l := (abs_lt.mp hRl_abs).1.le
    have hRl_hi : R_prev l < 2 ^ (64 * FP_L_MUL - 1) := (abs_lt.mp hRl_abs).2
    have hMUl_lo : -(2 ^ (64 * FP_L_MUL - 1) : Int) ≤ (if j < i then MU j l else MU_prev l) := (abs_lt.mp hMUl_abs).1.le
    have hMUl_hi : (if j < i then MU j l else MU_prev l) < 2 ^ (64 * FP_L_MUL - 1) := (abs_lt.mp hMUl_abs).2
    have h14_sm36 : getS sm (lay.slot 14) FP_L_MUL = (if j < i then MU j l else MU_prev l) := by
      have hhi : getS sm (lay.slot 14) FP_L_W < (2 : Int) ^ (64 * FP_L_MUL - 1) := by rw [hse_val]; exact hMUl_hi
      have hlo : -(2 ^ (64 * FP_L_MUL - 1) : Int) ≤ getS sm (lay.slot 14) FP_L_W := by rw [hse_val]; exact hMUl_lo
      have h := getS_trunc_eq (s := sm) (s' := sm) (dst := lay.slot 14) (src := lay.slot 14)
        (Ls := FP_L_W) (Ld := FP_L_MUL) (by unfold FP_L_MUL; decide) (by unfold FP_L_MUL; decide)
        (fun _ _ => rfl) hlo hhi
      rw [h, hse_val]
    have hdisj_rslot : lay.rAddr l + 8 * FP_L_W ≤ lay.slot 14 ∨ lay.slot 14 + 8 * FP_L_W ≤ lay.rAddr l := by
      simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase,
        FPLayout.bBase, FPLayout.tb]; omega
    have hR_smW : getS sm (lay.rAddr l) FP_L_W = R_prev l := by
      rw [hmemm.getS_eq hrl_ok.lt_pow64 hdisj_rslot, getS_of_mem_eq hm4_s _ _, hR_mem l hl_lt_j]
    have hR_sm36 : getS sm (lay.rAddr l) FP_L_MUL = R_prev l := by
      have hhi : getS sm (lay.rAddr l) FP_L_W < (2 : Int) ^ (64 * FP_L_MUL - 1) := by rw [hR_smW]; exact hRl_hi
      have hlo : -(2 ^ (64 * FP_L_MUL - 1) : Int) ≤ getS sm (lay.rAddr l) FP_L_W := by rw [hR_smW]; exact hRl_lo
      have h := getS_trunc_eq (s := sm) (s' := sm) (dst := lay.rAddr l) (src := lay.rAddr l)
        (Ls := FP_L_W) (Ld := FP_L_MUL) (by unfold FP_L_MUL; decide) (by unfold FP_L_MUL; decide)
        (fun _ _ => rfl) hlo hhi
      rw [h, hR_smW]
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
    obtain ⟨m10, rm10, hm10pc, hm10m, hx13_m10, hm10r⟩ := step_li_nat_ex (idx := 913) (rd := .x13) (rd_nat := 25)
      (by omega) hm9pc dec_913 (by decide) (by decide) (by decide)
    -- 914: jump to dead-NOP trampoline at 8
    obtain ⟨m10b, rm10b, hm10bpc, hm10bm, hx1_m10b, hm10br⟩ := step_jal_ex (regions := regions) (s := m10)
      (idx := 914) (target := 8) (rd := .x1) (by omega) hm10pc dec_914
      (pc_jal_bwd (idx := 914) (off := 2093528) (target := 8) (by decide) (by decide) (by omega) (by omega)) (by decide)
    -- trampoline 8/9/10: save callback pc in x9, x18 := 288, call bi_mul_s (ret 11)
    obtain ⟨mh1, rmh1, hmh1pc, hmh1m, hx9_mh1, hmh1r⟩ := step_addi_nat_ex (idx := 8) (a := 4096 + 4 * 915) (off := 0)
      (rd := .x9) (rs1 := .x1) (by omega) hm10bpc dec_8 hx1_m10b (by decide) (by decide) (by decide)
    obtain ⟨mh2, rmh2, hmh2pc, hmh2m, hx18_mh2, hmh2r⟩ := step_li_nat_ex (idx := 9) (rd := .x18) (rd_nat := 200)
      (by omega) hmh1pc dec_9 (by decide) (by decide) (by decide)
    obtain ⟨m11, rm11, hm11pc, hm11m, hx1_m11, hm11r⟩ := step_jal_ex (regions := regions) (s := mh2)
      (idx := 10) (target := 269) (rd := .x1) (by omega) hmh2pc dec_10
      (pc_jal_fwd (idx := 10) (off := 1036) (target := 269) (by decide) (by decide)) (by decide)
    have hx9_mh1' : mh1.getReg .x9 = BitVec.ofNat 64 (4096 + 4 * 915) := by simpa using hx9_mh1
    have h10b_sm : ∀ r, IsSReg r → m10b.getReg r = sm.getReg r := by
      intro r hr
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x5 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hm10br r hne.2.2.2.2.2).trans ((hm10r r hne.2.2.2.2.1).trans ((hm9r r hne.2.2.2.1).trans
        ((hm8r r hne.2.2.1).trans ((hm7r r hne.2.2.1).trans ((hm6r r hne.2.1).trans
        ((hm5r r hne.2.1).trans ((hm4r r hne.2.1).trans ((hm3r r hne.1).trans
        ((hm2r r hne.1).trans (hm1r r hne.1))))))))))
    have hregsm10b : FPRegs lay m10b := FPRegs.of_sregs h10b_sm hregsm
    have hx10_m11 := (hm11r .x10 (by decide)).trans ((hmh2r .x10 (by decide)).trans ((hmh1r .x10 (by decide)).trans
      ((hm10br .x10 (by decide)).trans ((hm10r .x10 (by decide)).trans ((hm9r .x10 (by decide)).trans
      ((hm8r .x10 (by decide)).trans ((hm7r .x10 (by decide)).trans ((hm6r .x10 (by decide)).trans
      ((hm5r .x10 (by decide)).trans ((hm4r .x10 (by decide)).trans hx10_m3))))))))))
    have hx11_m11 := (hm11r .x11 (by decide)).trans ((hmh2r .x11 (by decide)).trans ((hmh1r .x11 (by decide)).trans
      ((hm10br .x11 (by decide)).trans ((hm10r .x11 (by decide)).trans ((hm9r .x11 (by decide)).trans
      ((hm8r .x11 (by decide)).trans ((hm7r .x11 (by decide)).trans hx11_m6)))))))
    have hx12_m11 := (hm11r .x12 (by decide)).trans ((hmh2r .x12 (by decide)).trans ((hmh1r .x12 (by decide)).trans
      ((hm10br .x12 (by decide)).trans ((hm10r .x12 (by decide)).trans hx12_m9))))
    have hx13_m11 := (hm11r .x13 (by decide)).trans ((hmh2r .x13 (by decide)).trans ((hmh1r .x13 (by decide)).trans
      ((hm10br .x13 (by decide)).trans hx13_m10)))
    have hx18_m11 : m11.getReg .x18 = BitVec.ofNat 64 200 :=
      (hm11r .x18 (by decide)).trans hx18_mh2
    have hx21_m11 : m11.getReg .x21 = BitVec.ofNat 64 lay.sb :=
      (hm11r .x21 (by decide)).trans ((hmh2r .x21 (by decide)).trans ((hmh1r .x21 (by decide)).trans hregsm10b.hx21))
    have hx22_m11 : m11.getReg .x22 = BitVec.ofNat 64 lay.tb :=
      (hm11r .x22 (by decide)).trans ((hmh2r .x22 (by decide)).trans ((hmh1r .x22 (by decide)).trans hregsm10b.hx22))
    have hLMpos : 0 < FP_L_MUL := by unfold FP_L_MUL; decide
    have htgM_ok : BufOk regions (lay.slot 16) (2 * FP_L_MUL) true :=
      htg_ok.sub (off := 0) (n := 2 * FP_L_MUL) (by decide)
    have hseM_ok : BufOk regions (lay.slot 14) FP_L_MUL false :=
      (hse_ok.sub (off := 0) (n := FP_L_MUL) (by decide)).toRead
    have hrlM_ok : BufOk regions (lay.rAddr l) FP_L_MUL false :=
      hrl_ok.sub (off := 0) (n := FP_L_MUL) (by decide)
    have htb12 : BufOk regions lay.tb (12 * FP_L_W) true := by
      have h := lay.slot_ok (idx := 0) (w := 12) (by decide)
      simpa [FPLayout.slot] using h
    have hsaM : BufOk regions (lay.tb + 9 * (8 * FP_L_MUL)) FP_L_MUL true := by
      have h := htb12.sub (off := 9 * FP_L_MUL) (n := FP_L_MUL) (by decide)
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have hsbM : BufOk regions (lay.tb + 10 * (8 * FP_L_MUL)) FP_L_MUL true := by
      have h := htb12.sub (off := 10 * FP_L_MUL) (n := FP_L_MUL) (by decide)
      simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
    have hrl_ge : lay.rBase ≤ lay.rAddr l := by simp only [FPLayout.rAddr]; omega
    obtain ⟨mraw, rmraw, hmrawpc, hmrawreg, hmrawmem, hmulraw⟩ := run_bi_mul_s (regions := regions) (s := m11)
      (dst := lay.slot 16) (pa := lay.slot 14) (pb := lay.rAddr l) (L := FP_L_MUL)
      (sb := lay.sb) (tb := lay.tb) (ret := 11)
      htgM_ok hseM_ok hrlM_ok hsaM hsbM hhdr hLMpos (by unfold FP_L_MUL; decide) (by omega)
      (Or.inr (by simp only [FP_L_MUL, FP_L_W, FPLayout.slot, FPLayout.tb]; omega))
      (Or.inl (by simp only [FP_L_MUL, FP_L_W, FPLayout.slot, FPLayout.tb]; omega))
      (Or.inl (by simp only [FP_L_MUL, FP_L_W, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inl (by simp only [FP_L_MUL, FP_L_W, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrl_ge ⊢; omega))
      (Or.inr (by simp only [FP_L_MUL, FP_L_W, FPLayout.tb]; omega))
      (Or.inr (by simp only [FP_L_MUL, FP_L_W, FPLayout.tb]; omega))
      (Or.inr (by simp only [FP_L_MUL, FP_L_W, FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FP_L_MUL, FP_L_W, FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FP_L_MUL, FP_L_W, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrl_ge ⊢; omega))
      (by simpa only [lbl_bi_mul_s] using hm11pc) hx1_m11 hx10_m11 hx11_m11 hx12_m11 hx13_m11
      (by simpa [FP_L_MUL] using hx18_m11) hx21_m11 hx22_m11
    -- trampoline 11..14: compute slot 16 + 8*P and route through NOP-area sign-extension block 51..58
    obtain ⟨mh3, rmh3, hmh3pc, hmh3m, hx18_mh3, hmh3r⟩ := step_li_nat_ex (regions := regions) (idx := 11) (rd := .x18) (rd_nat := 288)
      (by omega) hmrawpc dec_11 (by decide) (by decide) (by decide)
    have hx9_mh3 : mh3.getReg .x9 = BitVec.ofNat 64 (4096 + 4 * 915) :=
      (hmh3r .x9 (by decide)).trans ((hmrawreg .x9 (by simp [IsCalleeSaved])).trans
        ((hm11r .x9 (by decide)).trans ((hmh2r .x9 (by decide)).trans hx9_mh1')))
    have hx22_mh3 : mh3.getReg .x22 = BitVec.ofNat 64 lay.tb :=
      (hmh3r .x22 (by decide)).trans ((hmrawreg .x22 (by simp [IsCalleeSaved])).trans hx22_m11)
    obtain ⟨mh4, rmh4, hmh4pc, hmh4m, hx10_mh4, hmh4r⟩ := step_li_nat_ex (regions := regions) (idx := 12) (rd := .x10) (rd_nat := 16)
      (by omega) hmh3pc dec_12 (by decide) (by decide) (by decide)
    obtain ⟨mh5, rmh5, hmh5pc, hmh5m, hx10_mh5, hmh5r⟩ := step_mul_nat_ex (regions := regions) (idx := 13) (rd := .x10)
      (by omega) hmh4pc dec_13 hx10_mh4 ((hmh4r .x18 (by decide)).trans hx18_mh3) (by decide)
    have hx10_mh5' : mh5.getReg .x10 = BitVec.ofNat 64 4608 := by simpa using hx10_mh5
    obtain ⟨mh6, rmh6, hmh6pc, hmh6m, hmh6r⟩ := step_j_ex (regions := regions) (idx := 14) (target := 51)
      (by omega) hmh5pc dec_14 (pc_jal_fwd (off := 148) (by decide) (by decide))
    obtain ⟨t1, rt1, ht1pc, ht1m, hx10_t1, ht1r⟩ := step_add_nat_ex (regions := regions) (idx := 51) (rd := .x10)
      (by omega) hmh6pc dec_51
      ((hmh6r .x22).trans ((hmh5r .x22 (by decide)).trans ((hmh4r .x22 (by decide)).trans hx22_mh3)))
      ((hmh6r .x10).trans hx10_mh5') (by decide)
    obtain ⟨t2, rt2, ht2pc, ht2m, hx10_t2, ht2r⟩ := step_addi_nat_ex (regions := regions) (idx := 52) (rd := .x10) (rs1 := .x10)
      (a := lay.tb + 4608) (off := 160) (by omega) ht1pc dec_52 hx10_t1 (by decide) (by decide) (by decide)
    have hdst_eq : lay.tb + 4608 + 160 = lay.slot 16 + 8 * FP_P_WORDS := by
      simp only [FPLayout.slot, FPLayout.tb, FP_L_W, FP_P_WORDS]
    have hx10_t2' : t2.getReg .x10 = BitVec.ofNat 64 (lay.slot 16 + 8 * FP_P_WORDS) := by
      simpa [hdst_eq] using hx10_t2
    obtain ⟨t3, rt3, ht3pc, ht3m, hx11_t3, ht3r⟩ := step_addi_nat_ex (regions := regions) (idx := 53) (rd := .x11) (rs1 := .x10)
      (a := lay.slot 16 + 8 * FP_P_WORDS) (off := 0) (by omega) ht2pc dec_53 hx10_t2' (by decide) (by decide) (by decide)
    have hx11_t3' : t3.getReg .x11 = BitVec.ofNat 64 (lay.slot 16 + 8 * FP_P_WORDS) := by simpa using hx11_t3
    obtain ⟨t4, rt4, ht4pc, ht4m, hx12_t4, ht4r⟩ := step_li_nat_ex (regions := regions) (idx := 54) (rd := .x12) (rd_nat := 30)
      (by omega) ht3pc dec_54 (by decide) (by decide) (by decide)
    obtain ⟨t5, rt5, ht5pc, ht5m, hx13_t5, ht5r⟩ := step_li_nat_ex (regions := regions) (idx := 55) (rd := .x13) (rd_nat := 36)
      (by omega) ht4pc dec_55 (by decide) (by decide) (by decide)
    have hx9_t5 : t5.getReg .x9 = BitVec.ofNat 64 (4096 + 4 * 915) := by
      have e1 := (ht5r .x9 (by decide)).trans (ht4r .x9 (by decide))
      have e2 := e1.trans (ht3r .x9 (by decide))
      have e3 := e2.trans (ht2r .x9 (by decide))
      have e4 := e3.trans (ht1r .x9 (by decide))
      have e5 := e4.trans (hmh6r .x9)
      have e6 := e5.trans (hmh5r .x9 (by decide))
      have e7 := e6.trans (hmh4r .x9 (by decide))
      exact e7.trans hx9_mh3
    obtain ⟨t6, rt6, ht6pc, ht6m, hx1_t6, ht6r⟩ := step_addi_nat_ex (regions := regions) (idx := 56) (rd := .x1) (rs1 := .x9)
      (a := 4096 + 4 * 915) (off := 0) (by omega) ht5pc dec_56 hx9_t5 (by decide) (by decide) (by decide)
    have hx1_t6' : t6.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 915) := by simpa using hx1_t6
    obtain ⟨t7, rt7, ht7pc, ht7m, hx9_t7, ht7r⟩ := step_li_nat_ex (regions := regions) (idx := 57) (rd := .x9) (rd_nat := 36)
      (by omega) ht6pc dec_57 (by decide) (by decide) (by decide)
    obtain ⟨t8, rt8, ht8pc, ht8m, ht8r⟩ := step_j_ex (regions := regions) (idx := 58) (target := 773)
      (by omega) ht7pc dec_58 (pc_jal_fwd (off := 2860) (by decide) (by decide))
    have ht8_mraw : t8.mem = mraw.mem := by
      have a1 := ht8m.trans ht7m
      have a2 := a1.trans ht6m
      have a3 := a2.trans ht5m
      have a4 := a3.trans ht4m
      have a5 := a4.trans ht3m
      have a6 := a5.trans ht2m
      have a7 := a6.trans ht1m
      have a8 := a7.trans hmh6m
      have a9 := a8.trans hmh5m
      have a10 := a9.trans hmh4m
      exact a10.trans hmh3m
    have hx10_t8 : t8.getReg .x10 = BitVec.ofNat 64 (lay.slot 16 + 8 * FP_P_WORDS) :=
      (ht8r .x10).trans ((ht7r .x10 (by decide)).trans ((ht6r .x10 (by decide)).trans ((ht5r .x10 (by decide)).trans
        ((ht4r .x10 (by decide)).trans ((ht3r .x10 (by decide)).trans hx10_t2')))))
    have hx11_t8 : t8.getReg .x11 = BitVec.ofNat 64 (lay.slot 16 + 8 * FP_P_WORDS) :=
      (ht8r .x11).trans ((ht7r .x11 (by decide)).trans ((ht6r .x11 (by decide)).trans ((ht5r .x11 (by decide)).trans
        ((ht4r .x11 (by decide)).trans hx11_t3'))))
    have hx12_t8 : t8.getReg .x12 = BitVec.ofNat 64 30 :=
      (ht8r .x12).trans ((ht7r .x12 (by decide)).trans ((ht6r .x12 (by decide)).trans ((ht5r .x12 (by decide)).trans hx12_t4)))
    have hx13_t8 : t8.getReg .x13 = BitVec.ofNat 64 36 :=
      (ht8r .x13).trans ((ht7r .x13 (by decide)).trans ((ht6r .x13 (by decide)).trans hx13_t5))
    have hx1_t8 : t8.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 915) :=
      (ht8r .x1).trans ((ht7r .x1 (by decide)).trans hx1_t6')
    have hshift_dst_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W true :=
      htg_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)
    have hshift_src_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) (2 * FP_L_MUL - FP_P_WORDS) false :=
      (htg_ok.sub (off := FP_P_WORDS) (n := 2 * FP_L_MUL - FP_P_WORDS)
        (by unfold FP_P_WORDS FP_L_MUL FP_L_W; omega)).toRead
    have hshift_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false := hshift_dst_ok.toRead
    obtain ⟨m12, rm12, hm12pc, hsextreg, hsextmem, _, hsextget, _⟩ :=
      run_bi_sext (regions := regions) (s := t8)
        (dst := lay.slot 16 + 8 * FP_P_WORDS) (src := lay.slot 16 + 8 * FP_P_WORDS)
        (Ls := 2 * FP_L_MUL - FP_P_WORDS) (Ld := FP_L_W) (ret := 915)
        hshift_dst_ok hshift_src_ok (Or.inl rfl)
        (by unfold FP_L_MUL FP_P_WORDS; decide) (by decide)
        (by unfold FP_L_MUL FP_P_WORDS; decide) (by unfold FP_L_W; decide) (by omega)
        (by simpa only [lbl_bi_sext] using ht8pc) hx1_t8
        hx10_t8 hx11_t8 (by simpa [FP_L_MUL, FP_P_WORDS] using hx12_t8)
        (by simpa [FP_L_W] using hx13_t8)
    have hm12mem : MemExcept m11 m12
        (fun a => InRange a (lay.slot 16) (lay.slot 16 + 8 * (FP_P_WORDS + FP_L_W)) ∨
          MulsHdr lay.sb a ∨ InRange a (lay.tb + 9 * (8 * FP_L_MUL)) (lay.tb + 11 * (8 * FP_L_MUL))) := by
      refine (hmrawmem.mono ?_).trans ((MemExcept.of_mem_eq ht8_mraw _).trans ?_)
      · intro a ha
        rcases ha with ha | ha | ha
        · left; simp only [InRange, FPLayout.slot, FPLayout.tb, FP_L_MUL, FP_L_W, FP_P_WORDS] at ha ⊢; omega
        · exact Or.inr (Or.inl ha)
        · exact Or.inr (Or.inr ha)
      · refine MemExcept.of_memOnlyIn hsextmem ?_
        intro a hlo hhi
        left
        simp only [InRange, FPLayout.slot, FPLayout.tb, FP_L_W, FP_P_WORDS] at hlo hhi ⊢
        omega
    have hm11_sm0 : m11.mem = sm.mem :=
      hm11m.trans (hmh2m.trans (hmh1m.trans (hm10bm.trans (hm10m.trans (hm9m.trans (hm8m.trans
        (hm7m.trans (hm6m.trans (hm5m.trans (hm4m.trans (hm3m.trans (hm2m.trans hm1m))))))))))))
    have hx9_m12 : m12.getReg .x9 = BitVec.ofNat 64 36 :=
      (hsextreg .x9 (by decide)).trans ((ht8r .x9).trans hx9_t7)
    have hx18_m12 : m12.getReg .x18 = BitVec.ofNat 64 288 := by
      have e0 := hsextreg .x18 (by decide)
      have e1 := e0.trans (ht8r .x18)
      have e2 := e1.trans (ht7r .x18 (by decide))
      have e3 := e2.trans (ht6r .x18 (by decide))
      have e4 := e3.trans (ht5r .x18 (by decide))
      have e5 := e4.trans (ht4r .x18 (by decide))
      have e6 := e5.trans (ht3r .x18 (by decide))
      have e7 := e6.trans (ht2r .x18 (by decide))
      have e8 := e7.trans (ht1r .x18 (by decide))
      have e9 := e8.trans (hmh6r .x18)
      have e10 := e9.trans (hmh5r .x18 (by decide))
      have e11 := e10.trans (hmh4r .x18 (by decide))
      exact e11.trans hx18_mh3
    have hregsm12 : FPRegs lay m12 :=
      FPRegs.of_sregs (fun r hr => by
        by_cases h18 : r = .x18
        · subst h18
          have hsm : sm.getReg .x18 = BitVec.ofNat 64 288 := by simpa [FP_L_W] using hregsm.hx18
          exact hx18_m12.trans hsm.symm
        · by_cases h9 : r = .x9
          · subst h9
            have hsm : sm.getReg .x9 = BitVec.ofNat 64 36 := by simpa [FP_L_W] using hregsm.hx9
            exact hx9_m12.trans hsm.symm
          · have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            have hcal : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
            have hregraw := (hmrawreg r hcal).trans ((hm11r r hne.1).trans ((hmh2r r h18).trans
              ((hmh1r r h9).trans (h10b_sm r hr))))
            have e_mh3 := (hmh3r r h18).trans hregraw
            have e_mh4 := (hmh4r r hne.2.2.1).trans e_mh3
            have e_mh5 := (hmh5r r hne.2.2.1).trans e_mh4
            have e_mh6 := (hmh6r r).trans e_mh5
            have e_t1 := (ht1r r hne.2.2.1).trans e_mh6
            have e_t2 := (ht2r r hne.2.2.1).trans e_t1
            have e_t3 := (ht3r r hne.2.2.2.1).trans e_t2
            have e_t4 := (ht4r r hne.2.2.2.2.1).trans e_t3
            have e_t5 := (ht5r r hne.2.2.2.2.2).trans e_t4
            have e_t6 := (ht6r r hne.1).trans e_t5
            have e_t7 := (ht7r r h9).trans e_t6
            have e_t8 := (ht8r r).trans e_t7
            exact (hsextreg r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans e_t8) hregsm
    -- 915..925: bi_sub(rAddr j, rAddr j, slot 16 + 8*FP_P_WORDS, FP_L_W)
    have h72_m12 : rdW m12 (lay.sb + 72) = BitVec.ofNat 64 j := by
      have hm11_sm : m11.mem = sm.mem := hm11_sm0
      rw [hm12mem (lay.sb + 72) (by omega) (by
            simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb, FP_L_MUL, FP_L_W, FP_P_WORDS]; intro h; rcases h with h|h|h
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
    have hm11_sm : m11.mem = sm.mem := hm11_sm0
    have h80_u12 : rdW u12 (lay.sb + 80) = BitVec.ofNat 64 l := by
      rw [hu12mem.rdW_eq (by omega) (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢; omega),
          rdW_of_mem_eq hu11_m12 _,
          hm12mem (lay.sb + 80) (by omega) (by
            simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb, FP_L_MUL, FP_L_W, FP_P_WORDS]; intro h; rcases h with h|h|h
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
        simp only [FP_L_MUL, FP_L_W, FP_P_WORDS, FPCholInnerMod, InRange, FPLayout.slot] at ha ⊢; right; right; left; omega
      have hm_12 : MemExcept m11 m12 (FPCholInnerMod lay j) := hm12mem.mono fun a ha => by
        simp only [FP_L_MUL, FP_L_W, FP_P_WORDS, FPCholInnerMod, InRange, FPLayout.slot] at ha ⊢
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
      have hfl_raw := getS_floor_div_pow2_eq (s := mraw) (ptr := lay.slot 16) (P_words := FP_P_WORDS)
        (M := 2 * FP_L_MUL) (by unfold FP_L_MUL FP_P_WORDS; omega)
      rw [hmulraw, getS_of_mem_eq hm11_sm0 _ _, getS_of_mem_eq hm11_sm0 _ _, h14_sm36, hR_sm36] at hfl_raw
      have ht8_dst_eq : getS t8 (lay.slot 16 + 8 * FP_P_WORDS) (2 * FP_L_MUL - FP_P_WORDS) =
          getS mraw (lay.slot 16 + 8 * FP_P_WORDS) (2 * FP_L_MUL - FP_P_WORDS) := by
        apply getS_of_rdW_eq; intro t ht; exact rdW_of_mem_eq ht8_mraw _
      have hq_val : getS u11 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W =
          ((if j < i then MU j l else MU_prev l) * R_prev l) / ((2 : Int) ^ FP_P) := by
        rw [getS_of_mem_eq hu11_m12 _ _]
        rw [hsextget (by unfold FP_L_MUL FP_P_WORDS FP_L_W; omega)]
        rw [ht8_dst_eq]
        exact hfl_raw
      have hrj_u11 : getS u11 (lay.rAddr j) FP_L_W = getS s (lay.rAddr j) FP_L_W := by
        rw [getS_of_mem_eq hu11_m12 _ _,
            hm12mem.getS_eq hrj_ok.lt_pow64 (fun t ht => by
              simp only [FP_L_MUL, FP_L_W, FP_P_WORDS, InRange, MulsHdr, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrj_ge ⊢
              intro h; rcases h with h|h|h
              · omega
              · rcases h with h|h|h|h <;> omega
              · omega),
            getS_of_mem_eq hm11_sm _ _,
            hmemm.getS_eq hrj_ok.lt_pow64 (by simp only [FP_L_MUL, FP_L_W, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrj_ge ⊢; omega),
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
        rw [hmem_step.getS_eq (lay.muAddr_ok hj_lt_k ht).lt_pow64 (fun w hw => fun h => not_fpCholLoopMod_muAddr lay hj_lt_k ht hw (fpCholInnerMod_to_loop lay hj_lt_k h))]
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
    have hrun_m0 := ((((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10))
    have hrun_m := (((hrun_m0.thenDo (GuardedRunsLe.of_exact rm10b)).thenDo (GuardedRunsLe.of_exact rmh1)).thenDo (GuardedRunsLe.of_exact rmh2)).thenDo (GuardedRunsLe.of_exact rm11)
    have hrun_u := ((((((((((GuardedRunsLe.of_exact ru1).thenDo (GuardedRunsLe.of_exact ru2)).thenDo (GuardedRunsLe.of_exact ru3)).thenDo (GuardedRunsLe.of_exact ru4)).thenDo (GuardedRunsLe.of_exact ru5)).thenDo (GuardedRunsLe.of_exact ru6)).thenDo (GuardedRunsLe.of_exact ru7)).thenDo (GuardedRunsLe.of_exact ru8)).thenDo (GuardedRunsLe.of_exact ru9)).thenDo (GuardedRunsLe.of_exact ru10)).thenDo (GuardedRunsLe.of_exact ru11)
    have hrun_v := (((GuardedRunsLe.of_exact rv1).thenDo (GuardedRunsLe.of_exact rv2)).thenDo (GuardedRunsLe.of_exact rv3)).thenDo (GuardedRunsLe.of_exact rv4)
    have hrun_51a := (GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)
    have hrun_51b := hrun_51a.thenDo (GuardedRunsLe.of_exact rt3)
    have hrun_51c := hrun_51b.thenDo (GuardedRunsLe.of_exact rt4)
    have hrun_51d := hrun_51c.thenDo (GuardedRunsLe.of_exact rt5)
    have hrun_51e := hrun_51d.thenDo (GuardedRunsLe.of_exact rt6)
    have hrun_51f := hrun_51e.thenDo (GuardedRunsLe.of_exact rt7)
    have hrun_51 := hrun_51f.thenDo (GuardedRunsLe.of_exact rt8)
    have hrun_n1 := (GuardedRunsLe.of_exact rmh3).thenDo (GuardedRunsLe.of_exact rmh4)
    have hrun_n2 := hrun_n1.thenDo (GuardedRunsLe.of_exact rmh5)
    have hrun_n3 := hrun_n2.thenDo (GuardedRunsLe.of_exact rmh6)
    have hrun_n := (hrun_n3.thenDo hrun_51).thenDo rm12
    have hrun_body := (((((((hrun_1.thenDo rm).thenDo hrun_m).thenDo rmraw).thenDo hrun_n).thenDo hrun_u).thenDo ru12).thenDo hrun_v)
    refine ⟨sf, (hrun_body.thenDo rf).mono (by rw [add_mul, one_mul]; unfold cyFPCholInner FP_L_MUL FP_L_W FP_P_WORDS; omega) (by rw [add_mul, one_mul]; unfold cyFPCholInner FP_L_MUL FP_L_W FP_P_WORDS; omega),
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
    (hD36 : ∀ j < i, |D j| < (2 : Int) ^ (64 * FP_L_MUL - 1))
    (hR36 : ∀ t < i,
      |fpCholR B MU D i FP_P hi t| < (2 : Int) ^ (64 * FP_L_MUL - 1))
    (hMU36 : ∀ j' < i + mode, ∀ l < j',
      |(if j' < i then MU j' l else fpCholMU B MU D i FP_P hi l)| <
        (2 : Int) ^ (64 * FP_L_MUL - 1)) :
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
      ∃ sf : State, GuardedRunsLe regions s sf
        (rem * cyFPCholBase k + (j * rem + rem * (rem - 1) / 2) * cyFPCholInner + 5)
        (rem * cyFPCholBase k + (j * rem + rem * (rem - 1) / 2) * cyFPCholInner + 5) ∧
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
        (fun t ht => hR36 t (by rcases hmode with rfl | rfl <;> omega)) (fun t ht => hMU36 j hj_lt_im t ht)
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
          rw [hmem_pre_l.getS_eq (lay.muAddr_ok hj_lt_k ht).lt_pow64 (fun w hw h => not_fpCholLoopMod_muAddr lay hj_lt_k ht hw (hpre_l_to_loop _ h))]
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
            (182 + 170 * FP_L_MUL + 128 * FP_L_MUL * (64 + 36 * FP_L_MUL)) + (4 + 8 * FP_L_W))
          (45 + (4 + 6 * FP_P_WORDS) + (7 + 9 * (2 * FP_L_W - FP_P_WORDS)) +
            (182 + 170 * FP_L_MUL + 128 * FP_L_MUL * (64 + 36 * FP_L_MUL)) + (4 + 8 * FP_L_W)) ∧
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
        -- 945 -> helper1 at 15..29: division setup with L = FP_L_MUL = 36
        obtain ⟨h0, rh0, hh0pc, hh0m, hh0r⟩ := step_j_ex (regions := regions) (s := e10)
          (idx := 945) (target := 15) (by omega) he10pc dec_945
          (pc_jal_bwd (idx := 945) (off := 2093432) (target := 15) (by decide) (by decide) (by omega) (by omega))
        obtain ⟨h1, rh1, hh1pc, hh1m, hx18_h1, hh1r⟩ := step_li_nat_ex (idx := 15) (rd := .x18) (rd_nat := 200)
          (by omega) hh0pc dec_15 (by decide) (by decide) (by decide)
        obtain ⟨h2, rh2, hh2pc, hh2m, hx9_h2, hh2r⟩ := step_li_nat_ex (idx := 16) (rd := .x9) (rd_nat := 25)
          (by omega) hh1pc dec_16 (by decide) (by decide) (by decide)
        obtain ⟨h3, rh3, hh3pc, hh3m, hx10_h3, hh3r⟩ := step_li_nat_ex (idx := 17) (rd := .x10) (rd_nat := 4)
          (by omega) hh2pc dec_17 (by decide) (by decide) (by decide)
        obtain ⟨h4, rh4, hh4pc, hh4m, hx10_h4raw, hh4r⟩ := step_mul_nat_ex (idx := 18) (rd := .x10)
          (by omega) hh3pc dec_18 hx10_h3 ((hh3r .x18 (by decide)).trans ((hh2r .x18 (by decide)).trans hx18_h1)) (by decide)
        have hx10_h4 : h4.getReg .x10 = BitVec.ofNat 64 800 := by simpa using hx10_h4raw
        have hx22_h4 : h4.getReg .x22 = BitVec.ofNat 64 lay.tb :=
          (hh4r .x22 (by decide)).trans ((hh3r .x22 (by decide)).trans ((hh2r .x22 (by decide)).trans
            ((hh1r .x22 (by decide)).trans ((hh0r .x22).trans hregse10.hx22))))
        obtain ⟨h5, rh5, hh5pc, hh5m, hx10_h5raw, hh5r⟩ := step_add_nat_ex (idx := 19) (rd := .x10)
          (by omega) hh4pc dec_19 hx10_h4 hx22_h4 (by decide)
        have hx10_h5 : h5.getReg .x10 = BitVec.ofNat 64 (lay.tb + 800) := by
          have heq : 800 + lay.tb = lay.tb + 800 := Nat.add_comm _ _
          rw [heq] at hx10_h5raw; exact hx10_h5raw
        have hx22_h5 : h5.getReg .x22 = BitVec.ofNat 64 lay.tb :=
          (hh5r .x22 (by decide)).trans hx22_h4
        obtain ⟨h6, rh6, hh6pc, hh6m, hx11_h6raw, hh6r⟩ := step_addi_nat_ex (idx := 20) (rd := .x11) (rs1 := .x22) (a := lay.tb) (off := 0)
          (by omega) hh5pc dec_20 hx22_h5 (by decide) (by decide) (by decide)
        have hx11_h6 : h6.getReg .x11 = BitVec.ofNat 64 lay.tb := by simpa using hx11_h6raw
        have hm6_e10 : h6.mem = e10.mem :=
          hh6m.trans (hh5m.trans (hh4m.trans (hh3m.trans (hh2m.trans (hh1m.trans (hh0m))))))
        have hx21_h6 : h6.getReg .x21 = BitVec.ofNat 64 lay.sb :=
          (hh6r .x21 (by decide)).trans ((hh5r .x21 (by decide)).trans ((hh4r .x21 (by decide)).trans
            ((hh3r .x21 (by decide)).trans ((hh2r .x21 (by decide)).trans ((hh1r .x21 (by decide)).trans
              ((hh0r .x21).trans hregse10.hx21))))))
        obtain ⟨h7, rh7, hh7pc, hh7m, hx5_h7raw, hh7r⟩ := step_ld_ex (regions := regions) (s := h6)
          (idx := 21) (addr := lay.sb + 72) (by omega) hh6pc dec_21
          (by rw [hx21_h6, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        have hx5_h7 : h7.getReg .x5 = BitVec.ofNat 64 j := by
          rw [hx5_h7raw, rdW_of_mem_eq hm6_e10 _]; exact h72_e10
        obtain ⟨h8, rh8, hh8pc, hh8m, hx18_h8, hh8r⟩ := step_li_nat_ex (idx := 22) (rd := .x18) (rd_nat := 288)
          (by omega) hh7pc dec_22 (by decide) (by decide) (by decide)
        obtain ⟨h9, rh9, hh9pc, hh9m, hx5_h9raw, hh9r⟩ := step_mul_nat_ex (idx := 23) (rd := .x5)
          (by omega) hh8pc dec_23 ((hh8r .x5 (by decide)).trans hx5_h7) hx18_h8 (by decide)
        have hx5_h9 : h9.getReg .x5 = BitVec.ofNat 64 (j * 288) := by
          have := hx5_h9raw
          simpa [FP_L_W] using this
        have hx23_h9 : h9.getReg .x23 = BitVec.ofNat 64 lay.dBase :=
          (hh9r .x23 (by decide)).trans ((hh8r .x23 (by decide)).trans ((hh7r .x23 (by decide)).trans
            ((hh6r .x23 (by decide)).trans ((hh5r .x23 (by decide)).trans ((hh4r .x23 (by decide)).trans
              ((hh3r .x23 (by decide)).trans ((hh2r .x23 (by decide)).trans ((hh1r .x23 (by decide)).trans
                ((hh0r .x23).trans hregse10.hx23)))))))))
        obtain ⟨h10, rh10, hh10pc, hh10m, hx12_h10raw, hh10r⟩ := step_add_nat_ex (idx := 24) (rd := .x12)
          (by omega) hh9pc dec_24 hx5_h9 hx23_h9 (by decide)
        have hx12_h10 : h10.getReg .x12 = BitVec.ofNat 64 (lay.dAddr j) := by
          have heq : j * 288 + lay.dBase = lay.dAddr j := by simp only [FPLayout.dAddr, FP_L_W]; omega
          rw [heq] at hx12_h10raw; exact hx12_h10raw
        obtain ⟨h11, rh11, hh11pc, hh11m, hx18_h11, hh11r⟩ := step_li_nat_ex (idx := 25) (rd := .x18) (rd_nat := 200)
          (by omega) hh10pc dec_25 (by decide) (by decide) (by decide)
        obtain ⟨f8, rf8, hf8pc, hf8m, hx1_f8, hf8r⟩ := step_jal_ex (regions := regions) (s := h11)
          (idx := 26) (target := 511) (rd := .x1) (by omega) hh11pc dec_26
          (pc_jal_fwd (idx := 26) (off := 1940) (target := 511) (by decide) (by omega)) (by decide)
        have hf8_e10 : f8.mem = e10.mem :=
          hf8m.trans (hh11m.trans (hh10m.trans (hh9m.trans (hh8m.trans (hh7m.trans (hh6m.trans
            (hh5m.trans (hh4m.trans (hh3m.trans (hh2m.trans (hh1m.trans hh0m)))))))))))
        have hx10_f8 : f8.getReg .x10 = BitVec.ofNat 64 (lay.tb + 800) :=
          (hf8r .x10 (by decide)).trans ((hh11r .x10 (by decide)).trans ((hh10r .x10 (by decide)).trans
            ((hh9r .x10 (by decide)).trans ((hh8r .x10 (by decide)).trans ((hh7r .x10 (by decide)).trans
              ((hh6r .x10 (by decide)).trans hx10_h5))))))
        have hx11_f8 : f8.getReg .x11 = BitVec.ofNat 64 lay.tb :=
          (hf8r .x11 (by decide)).trans ((hh11r .x11 (by decide)).trans ((hh10r .x11 (by decide)).trans
            ((hh9r .x11 (by decide)).trans ((hh8r .x11 (by decide)).trans ((hh7r .x11 (by decide)).trans hx11_h6)))))
        have hx12_f8 : f8.getReg .x12 = BitVec.ofNat 64 (lay.dAddr j) :=
          (hf8r .x12 (by decide)).trans ((hh11r .x12 (by decide)).trans hx12_h10)
        have hx9_f8 : f8.getReg .x9 = BitVec.ofNat 64 25 :=
          (hf8r .x9 (by decide)).trans ((hh11r .x9 (by decide)).trans ((hh10r .x9 (by decide)).trans
            ((hh9r .x9 (by decide)).trans ((hh8r .x9 (by decide)).trans ((hh7r .x9 (by decide)).trans
              ((hh6r .x9 (by decide)).trans ((hh5r .x9 (by decide)).trans ((hh4r .x9 (by decide)).trans
                ((hh3r .x9 (by decide)).trans hx9_h2)))))))))
        have hx18_f8 : f8.getReg .x18 = BitVec.ofNat 64 200 :=
          (hf8r .x18 (by decide)).trans hx18_h11
        have hf8_sreg : ∀ (r : Reg), r ≠ .x1 → r ≠ .x5 → r ≠ .x9 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x18 →
            f8.getReg r = e10.getReg r := by
          intro r h1 h5 h9 h10 h11 h12 h18
          exact (hf8r r h1).trans ((hh11r r h18).trans ((hh10r r h12).trans ((hh9r r h5).trans
            ((hh8r r h18).trans ((hh7r r h5).trans ((hh6r r h11).trans ((hh5r r h10).trans
              ((hh4r r h10).trans ((hh3r r h10).trans ((hh2r r h9).trans ((hh1r r h18).trans (hh0r r))))))))))))
        have hx21_f8 : f8.getReg .x21 = BitVec.ofNat 64 lay.sb :=
          (hf8_sreg .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregse10.hx21
        have hx22_f8 : f8.getReg .x22 = BitVec.ofNat 64 lay.tb :=
          (hf8_sreg .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hregse10.hx22
        -- 945..952 equivalent operand facts for the L=36 division
        have hRj_abs : |fpCholR B MU D i FP_P hi j| < (2 : Int) ^ (64 * FP_L_MUL - 1) := hR36 j hlt
        have hRj_lo : -(2 ^ (64 * FP_L_MUL - 1) : Int) < fpCholR B MU D i FP_P hi j := (abs_lt.mp hRj_abs).1
        have hRj_hi : fpCholR B MU D i FP_P hi j < 2 ^ (64 * FP_L_MUL - 1) := (abs_lt.mp hRj_abs).2
        have hpow2pos : (0 : Int) < (2 : Int) ^ FP_P := by positivity
        have hpow2small : (2 : Int) ^ (64 * FP_L_MUL - 1) * (2 : Int) ^ FP_P <
            (2 : Int) ^ (64 * (2 * FP_L_MUL) - 1) - 1 := by
          have hrew : (2 : Int) ^ (64 * FP_L_MUL - 1) * (2 : Int) ^ FP_P =
              (2 : Int) ^ (64 * FP_L_MUL - 1 + FP_P) := by rw [← pow_add]
          rw [hrew]
          have h2lt : (2 : Int) ^ (64 * FP_L_MUL - 1 + FP_P) * 2 <
              (2 : Int) ^ (64 * (2 * FP_L_MUL) - 1) := by
            rw [← pow_succ]
            exact pow_lt_pow_right₀ (by norm_num) (by unfold FP_L_MUL FP_P; omega)
          have hXpos : (0 : Int) < (2 : Int) ^ (64 * FP_L_MUL - 1 + FP_P) := by positivity
          omega
        have hRmulLo : -(2 ^ (64 * (2 * FP_L_MUL) - 1) : Int) + 1 <
            fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          have h1 := mul_lt_mul_of_pos_right hRj_lo hpow2pos
          linarith
        have hRmulHi : fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P <
            (2 : Int) ^ (64 * (2 * FP_L_MUL) - 1) - 1 := by
          have h1 := mul_lt_mul_of_pos_right hRj_hi hpow2pos
          linarith
        have hta72_e10 : getS e10 (lay.slot 0) (2 * FP_L_MUL) =
            fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          have h := getS_trunc_eq (s := e10) (s' := e10) (dst := lay.slot 0) (src := lay.slot 0)
            (Ls := 2 * FP_L_W) (Ld := 2 * FP_L_MUL) (by decide) (by decide) (fun _ _ => rfl)
            (by rw [hta_val]; linarith)
            (by rw [hta_val]; linarith)
          exact h.trans hta_val
        have hta_f8 : getS f8 (lay.slot 0) (2 * FP_L_W) =
            fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          rw [getS_of_mem_eq hf8_e10 _ _, hta_val]
        have hta_f8_36 : getS f8 (lay.slot 0) (2 * FP_L_MUL) =
            fpCholR B MU D i FP_P hi j * (2 : Int) ^ FP_P := by
          rw [getS_of_mem_eq hf8_e10 _ _, hta72_e10]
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
        have hdj_val36 : getS f8 (lay.dAddr j) FP_L_MUL = D j := by
          have hDabs := hD36 j hlt
          have hlo : -(2 ^ (64 * FP_L_MUL - 1) : Int) ≤ D j := (abs_lt.mp hDabs).1.le
          have hhi : D j < 2 ^ (64 * FP_L_MUL - 1) := (abs_lt.mp hDabs).2
          have h := getS_trunc_eq (s := f8) (s' := f8) (dst := lay.dAddr j) (src := lay.dAddr j)
            (Ls := FP_L_W) (Ld := FP_L_MUL) (by decide) (by decide) (fun _ _ => rfl)
            (by rw [hdj_val]; exact hlo) (by rw [hdj_val]; exact hhi)
          exact h.trans hdj_val
        have htb12 : BufOk regions lay.tb (12 * FP_L_W) true := by
          have h := lay.slot_ok (idx := 0) (w := 12) (by decide)
          simpa [FPLayout.slot] using h
        have hpq_ok : BufOk regions (lay.tb + 4 * (8 * FP_L_MUL)) (2 * FP_L_MUL) true := by
          have h := htb12.sub (off := 4 * FP_L_MUL) (n := 2 * FP_L_MUL) (by unfold FP_L_MUL FP_L_W; omega)
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
        have hpa36_ok : BufOk regions (lay.slot 0) (2 * FP_L_MUL) false :=
          (hta_ok.toRead).sub (off := 0) (n := 2 * FP_L_MUL) (by unfold FP_L_MUL FP_L_W; omega)
        have hpb36_ok : BufOk regions (lay.dAddr j) FP_L_MUL false :=
          hdj_ok.sub (off := 0) (n := FP_L_MUL) (by unfold FP_L_MUL FP_L_W; omega)
        have hrr_ok : BufOk regions (lay.tb + 6 * (8 * FP_L_MUL)) (FP_L_MUL + 1) true := by
          have h := htb12.sub (off := 6 * FP_L_MUL) (n := FP_L_MUL + 1) (by unfold FP_L_MUL FP_L_W; omega)
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
        have hsc_ok : BufOk regions (lay.tb + 11 * (8 * FP_L_MUL)) (2 * FP_L_MUL) true := by
          have h := htb12.sub (off := 11 * FP_L_MUL) (n := 2 * FP_L_MUL) (by unfold FP_L_MUL FP_L_W; omega)
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
        obtain ⟨f9a, rf9a, hf9apc, hf9areg, hf9amem, hdiv_lo, hdiv_hi⟩ :=
          run_bi_fdiv_pos (regions := regions) (s := f8)
            (pq := lay.tb + 4 * (8 * FP_L_MUL)) (pa := lay.slot 0) (pb := lay.dAddr j)
            (L := FP_L_MUL) (sb := lay.sb) (tb := lay.tb) (ret := 27)
            hpq_ok hpa36_ok hpb36_ok hrr_ok hsc_ok hhdr (by unfold FP_L_MUL; decide) (by decide) (by decide)
            (Or.inl (by unfold FP_L_MUL; omega))
            (Or.inr (by simp only [FPLayout.slot]; unfold FP_L_MUL; omega))
            (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FP_L_MUL, FP_L_W] at hdj_ge ⊢; omega))
            (Or.inr (by simp only [FPLayout.slot]; unfold FP_L_MUL; omega))
            (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FP_L_MUL, FP_L_W] at hdj_ge ⊢; omega))
            (Or.inr (by unfold FP_L_MUL; omega))
            (Or.inr (by unfold FP_L_MUL; omega))
            (Or.inr (by simp only [FPLayout.slot]; unfold FP_L_MUL; omega))
            (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FP_L_MUL, FP_L_W] at hdj_ge ⊢; omega))
            (Or.inr (by simp only [FPLayout.tb, FP_L_MUL, FP_L_W]; omega))
            (Or.inr (by simp only [FPLayout.tb, FP_L_MUL, FP_L_W]; omega))
            (Or.inr (by simp only [FPLayout.tb, FPLayout.slot, FP_L_MUL, FP_L_W]; omega))
            (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb, FP_L_MUL, FP_L_W] at hdj_ge ⊢; omega))
            (Or.inr (by simp only [FPLayout.tb, FP_L_MUL, FP_L_W]; omega))
            (by rw [hdj_val36]; exact hD_pos j hlt)
            (by rw [hta_f8_36]; linarith)
            hf8pc hx1_f8 hx10_f8 hx11_f8 hx12_f8 hx9_f8 hx18_f8 hx21_f8 hx22_f8
        have hq_exact : getS f9a (lay.tb + 4 * (8 * FP_L_MUL)) (2 * FP_L_MUL) =
            fpCholMU B MU D i FP_P hi j := by
          rw [hdj_val36, hta_f8_36] at hdiv_lo hdiv_hi
          exact int_ediv_eq_of_bounds (hD_pos j hlt) hdiv_lo hdiv_hi
        -- 27..29: restore FP regs x18 := 328, x9 := 41; jump 953
        obtain ⟨r27, rr27, hr27pc, hr27m, hx18_r27, hr27r⟩ := step_li_nat_ex (idx := 27) (rd := .x18) (rd_nat := 288)
          (by omega) hf9apc dec_27 (by decide) (by decide) (by decide)
        obtain ⟨r28, rr28, hr28pc, hr28m, hx9_r28, hr28r⟩ := step_li_nat_ex (idx := 28) (rd := .x9) (rd_nat := 36)
          (by omega) hr27pc dec_28 (by decide) (by decide) (by decide)
        obtain ⟨f9, rf9, hf9pc, hf9m, hf9r⟩ := step_j_ex (regions := regions) (s := r28)
          (idx := 29) (target := 953) (by omega) hr28pc dec_29
          (pc_jal_fwd (idx := 29) (off := 3696) (target := 953) (by decide) (by omega))
        have hm_f9 : f9.mem = f9a.mem := hf9m.trans (hr28m.trans hr27m)
        have hregsf9 : FPRegs lay f9 :=
          FPRegs.of_sregs (fun r hr => by
            by_cases h9 : r = .x9
            · subst h9
              have hv : f9.getReg .x9 = BitVec.ofNat 64 36 := (hf9r .x9).trans hx9_r28
              have hb := hregse10.hx9
              simpa [FP_L_W] using hv.trans hb.symm
            · by_cases h18 : r = .x18
              · subst h18
                have hv : f9.getReg .x18 = BitVec.ofNat 64 288 := by
                  rw [hf9r .x18, hr28r .x18 (by decide), hx18_r27]
                have hb := hregse10.hx18
                simpa [FP_L_W] using hv.trans hb.symm
              · have hnot1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hnot5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hnot10 : r ≠ .x10 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hnot11 : r ≠ .x11 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hnot12 : r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                have hcal : IsCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved]
                calc f9.getReg r = r28.getReg r := hf9r r
                  _ = r27.getReg r := hr28r r h9
                  _ = f9a.getReg r := hr27r r h18
                  _ = f8.getReg r := hf9areg r hcal
                  _ = e10.getReg r := hf8_sreg r hnot1 hnot5 h9 hnot10 hnot11 hnot12 h18) hregse10
        have hf9mem : MemExcept f8 f9 (CdivMod (lay.tb + 4 * (8 * FP_L_MUL)) FP_L_MUL lay.sb lay.tb) :=
          hf9amem.trans (MemExcept.of_mem_eq hm_f9 _)
        have h72_f9 : rdW f9 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [hf9mem (lay.sb + 72) (by omega) (by
            simp only [CdivMod, SdivHdr, InRange, FPLayout.slot, FPLayout.tb, FP_L_MUL, FP_L_W]; intro h
            rcases h with h|h|h|h|h|h
            · omega
            · omega
            · rcases h with h|h|h <;> omega
            · omega
            · omega
            · omega),
            rdW_of_mem_eq hf8_e10 _, h72_e10]
        -- 953 -> helper2 at 30..36: copy from pqM to muRowAddr j
        obtain ⟨g0, rg0, hg0pc, hg0m, hg0r⟩ := step_j_ex (regions := regions) (s := f9)
          (idx := 953) (target := 30) (by omega) hf9pc dec_953
          (pc_jal_bwd (idx := 953) (off := 2093460) (target := 30) (by decide) (by decide) (by omega) (by omega))
        have h72_g0 : rdW g0 (lay.sb + 72) = BitVec.ofNat 64 j := by
          rw [rdW_of_mem_eq hg0m _]; exact h72_f9
        obtain ⟨g30, rg30, hg30pc, hg30m, hx5_g30raw, hg30r⟩ := step_ld_ex (regions := regions) (s := g0)
          (idx := 30) (addr := lay.sb + 72) (by omega) hg0pc dec_30
          (by rw [(hg0r .x21).trans hregsf9.hx21, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
          hs72r.1 hs72r.2.1 hs72r.2.2 (by decide)
        have hx5_g30 : g30.getReg .x5 = BitVec.ofNat 64 j := by rw [hx5_g30raw, h72_g0]
        obtain ⟨g31, rg31, hg31pc, hg31m, hx5_g31raw, hg31r⟩ := step_mul_nat_ex (idx := 31) (rd := .x5)
          (by omega) hg30pc dec_31 hx5_g30 ((hg30r .x18 (by decide)).trans ((hg0r .x18).trans hregsf9.hx18)) (by decide)
        have hx5_g31 : g31.getReg .x5 = BitVec.ofNat 64 (j * 288) := by
          simpa [FP_L_W] using hx5_g31raw
        have hx25_g31 : g31.getReg .x25 = BitVec.ofNat 64 lay.muRowBase :=
          (hg31r .x25 (by decide)).trans ((hg30r .x25 (by decide)).trans ((hg0r .x25).trans hregsf9.hx25))
        obtain ⟨g32, rg32, hg32pc, hg32m, hx10_g32raw, hg32r⟩ := step_add_nat_ex (idx := 32) (rd := .x10)
          (by omega) hg31pc dec_32 hx5_g31 hx25_g31 (by decide)
        have hx10_g32 : g32.getReg .x10 = BitVec.ofNat 64 (lay.muRowAddr j) := by
          have heq : j * 288 + lay.muRowBase = lay.muRowAddr j := by simp only [FPLayout.muRowAddr, FP_L_W]; omega
          rw [heq] at hx10_g32raw; exact hx10_g32raw
        have hx22_g32 : g32.getReg .x22 = BitVec.ofNat 64 lay.tb :=
          (hg32r .x22 (by decide)).trans ((hg31r .x22 (by decide)).trans ((hg30r .x22 (by decide)).trans
            ((hg0r .x22).trans hregsf9.hx22)))
        obtain ⟨g33, rg33, hg33pc, hg33m, hx11_g33raw, hg33r⟩ := step_addi_nat_ex (idx := 33) (rd := .x11) (rs1 := .x22) (a := lay.tb) (off := 800)
          (by omega) hg32pc dec_33 hx22_g32 (by decide) (by decide) (by decide)
        have hx11_g33 : g33.getReg .x11 = BitVec.ofNat 64 (lay.tb + 800) := hx11_g33raw
        obtain ⟨g34, rg34, hg34pc, hg34m, hx12_g34, hg34r⟩ := step_li_nat_ex (idx := 34) (rd := .x12) (rd_nat := 36)
          (by omega) hg33pc dec_34 (by decide) (by decide) (by decide)
        obtain ⟨g8, rg8, hg8pc, hg8m, hx1_g8, hg8r⟩ := step_jal_ex (regions := regions) (s := g34)
          (idx := 35) (target := 99) (rd := .x1) (by omega) hg34pc dec_35
          (pc_jal_fwd (idx := 35) (off := 256) (target := 99) (by decide) (by omega)) (by decide)
        have hx10_g8 : g8.getReg .x10 = BitVec.ofNat 64 (lay.muRowAddr j) :=
          (hg8r .x10 (by decide)).trans ((hg34r .x10 (by decide)).trans ((hg33r .x10 (by decide)).trans hx10_g32))
        have hx11_g8 : g8.getReg .x11 = BitVec.ofNat 64 (lay.tb + 800) :=
          (hg8r .x11 (by decide)).trans ((hg34r .x11 (by decide)).trans hx11_g33)
        have hx12_g8 : g8.getReg .x12 = BitVec.ofNat 64 36 :=
          (hg8r .x12 (by decide)).trans hx12_g34
        have hmur_j_ok := lay.muRowAddr_ok hj_lt_k
        have htq_lo_ok : BufOk regions (lay.tb + 4 * (8 * FP_L_MUL)) FP_L_W false :=
          (htb12.sub (off := 4 * FP_L_MUL) (n := FP_L_W) (by unfold FP_L_MUL FP_L_W; omega)).toRead
        have hmur_ge : lay.muRowBase ≤ lay.muRowAddr j := by simp only [FPLayout.muRowAddr]; omega
        obtain ⟨g9a, rg9a, hg9apc, hg9reg, hg9mem, hcp9⟩ := run_bi_copy (regions := regions) (s := g8)
          (dst := lay.muRowAddr j) (src := lay.tb + 4 * (8 * FP_L_MUL)) (L := FP_L_W) (ret := 36)
          hmur_j_ok htq_lo_ok
          (Or.inr (Or.inr (by simp only [FPLayout.tb, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
            FPLayout.btmpBase, FPLayout.bBase, FP_L_MUL, FP_L_W] at hmur_ge ⊢; omega)))
          (by unfold FP_L_W; decide) (by decide) hg8pc hx1_g8 hx10_g8 hx11_g8 hx12_g8
        obtain ⟨g9, rg9, hg9pc, hg9m, hg9r⟩ := step_j_ex (regions := regions) (s := g9a)
          (idx := 36) (target := 961) (by omega) hg9apc dec_36
          (pc_jal_fwd (idx := 36) (off := 3700) (target := 961) (by decide) (by omega))
        have hregsg8 : FPRegs lay g8 :=
          FPRegs.of_sregs (fun r hr => by
            have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
              rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            calc g8.getReg r = g34.getReg r := hg8r r hne.2.2.2.2
              _ = g33.getReg r := hg34r r hne.2.2.2.1
              _ = g32.getReg r := hg33r r hne.2.2.1
              _ = g31.getReg r := hg32r r hne.2.1
              _ = g30.getReg r := hg31r r hne.1
              _ = g0.getReg r := hg30r r hne.1
              _ = f9.getReg r := hg0r r) hregsf9
        have hregsg9a : FPRegs lay g9a :=
          FPRegs.of_leaf hg9reg hregsg8
        have hregsg9 : FPRegs lay g9 :=
          FPRegs.of_sregs (fun r hr => hg9r r) hregsg9a
        have hm_g9 : g9.mem = g9a.mem := hg9m
        have hm_g8_f9a : g8.mem = f9a.mem :=
          hg8m.trans (hg34m.trans (hg33m.trans (hg32m.trans (hg31m.trans (hg30m.trans (hg0m.trans hm_f9))))))
        have hq_g8 : getS g8 (lay.tb + 4 * (8 * FP_L_MUL)) FP_L_W = fpCholMU B MU D i FP_P hi j := by
          have hfit := hMU_fit j hlt
          have h41 : getS f9a (lay.tb + 4 * (8 * FP_L_MUL)) FP_L_W = fpCholMU B MU D i FP_P hi j := by
            have htr := getS_trunc_eq (s := f9a) (s' := f9a) (dst := lay.tb + 4 * (8 * FP_L_MUL))
              (src := lay.tb + 4 * (8 * FP_L_MUL)) (Ls := 2 * FP_L_MUL) (Ld := FP_L_W)
              hLW_pos (by unfold FP_L_MUL FP_L_W; omega) (fun _ _ => rfl)
              (by rw [hq_exact]; exact hfit.1) (by rw [hq_exact]; exact hfit.2)
            exact htr.trans hq_exact
          rw [getS_of_mem_eq hm_g8_f9a _ _]; exact h41
        have hmur_val : getS g9 (lay.muRowAddr j) FP_L_W = fpCholMU B MU D i FP_P hi j := by
          rw [getS_of_mem_eq hm_g9 _ _, hcp9.2, hq_g8]
        have hmem_div : MemExcept l_st g9 (fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
            InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)) := by
          let Pdiv : Nat → Prop := fun a => a = lay.sb + 56 ∨ a = lay.sb + 248 ∨ SdivHdr lay.sb a ∨
            InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.muRowAddr j) (lay.muRowAddr j + 8 * FP_L_W)
          have h7m : MemExcept d6 d7 Pdiv := (MemExcept.of_memOnlyIn_range hd7mem).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega
          have h10m : MemExcept e9 e10 Pdiv := (MemExcept.of_memOnlyIn_range he10mem).mono fun a ha => by
            right; right; right; left; simp only [InRange, FPLayout.slot] at ha ⊢; omega
          have hm_f9_g8 : g8.mem = f9.mem :=
            hg8m.trans (hg34m.trans (hg33m.trans (hg32m.trans (hg31m.trans (hg30m.trans hg0m)))))
          have hdivP : MemExcept f8 g8 Pdiv :=
            (hf9mem.trans (MemExcept.of_mem_eq hm_f9_g8 _)).mono fun a ha => by
              simp only [Pdiv, CdivMod, InRange, FPLayout.slot, FPLayout.tb, FP_L_MUL, FP_L_W] at ha ⊢
              rcases ha with ha|ha|ha|ha|ha|ha
              · right; right; right; left; omega
              · right; right; right; left; omega
              · right; right; left; exact ha
              · left; exact ha
              · right; left; exact ha
              · right; right; right; left; omega
          have hcopyP : MemExcept g8 g9a Pdiv :=
            (MemExcept.of_memOnlyIn_range hg9mem).mono fun a ha => Or.inr (Or.inr (Or.inr (Or.inr ha)))
          have h9m : MemExcept f8 g9 Pdiv := (hdivP.trans hcopyP).trans (MemExcept.of_mem_eq hm_g9 _)
          exact (((MemExcept.of_mem_eq hd6_l _).trans h7m).trans ((MemExcept.of_mem_eq he9_d7 _).trans h10m)).trans
            ((MemExcept.of_mem_eq hf8_e10 _).trans h9m)
        have hr_d1 := (((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6) |>.thenDo rd7
        have hr_e := (((((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo re10
        have hr_f := ((((((((((((((((((((((((((GuardedRunsLe.of_exact rh0).thenDo (GuardedRunsLe.of_exact rh1)).thenDo (GuardedRunsLe.of_exact rh2)).thenDo (GuardedRunsLe.of_exact rh3)).thenDo (GuardedRunsLe.of_exact rh4)).thenDo (GuardedRunsLe.of_exact rh5)).thenDo (GuardedRunsLe.of_exact rh6)).thenDo (GuardedRunsLe.of_exact rh7)).thenDo (GuardedRunsLe.of_exact rh8)).thenDo (GuardedRunsLe.of_exact rh9)).thenDo (GuardedRunsLe.of_exact rh10)).thenDo (GuardedRunsLe.of_exact rh11)).thenDo (GuardedRunsLe.of_exact rf8)).thenDo rf9a).thenDo (GuardedRunsLe.of_exact rr27)).thenDo (GuardedRunsLe.of_exact rr28)).thenDo (GuardedRunsLe.of_exact rf9)).thenDo (GuardedRunsLe.of_exact rg0)).thenDo (GuardedRunsLe.of_exact rg30)).thenDo (GuardedRunsLe.of_exact rg31)).thenDo (GuardedRunsLe.of_exact rg32)).thenDo (GuardedRunsLe.of_exact rg33)).thenDo (GuardedRunsLe.of_exact rg34)).thenDo (GuardedRunsLe.of_exact rg8)).thenDo rg9a).thenDo (GuardedRunsLe.of_exact rg9))
        refine ⟨g9, ((hr_d1.thenDo hr_e).thenDo hr_f).mono (by omega) (by omega),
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
    have hr_body' : GuardedRunsLe regions s n4
        (cyFPCholBase k + j * cyFPCholInner) (cyFPCholBase k + j * cyFPCholInner) :=
      hr_body.mono (by unfold cyFPCholBase; omega) (by unfold cyFPCholBase; omega)
    refine ⟨sf, (hr_body'.thenDo rf).mono ?_ ?_,
      hpcf, hregsf, hmem_step.trans hmemf, hRf, hMUrf⟩
    · simpa [Nat.add_sub_cancel] using chol_seg_step j rem (cyFPCholBase k) cyFPCholInner
    · simpa [Nat.add_sub_cancel] using chol_seg_step j rem (cyFPCholBase k) cyFPCholInner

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
    (hD36 : ∀ j < i, |D j| < (2 : Int) ^ (64 * FP_L_MUL - 1))
    (hR36 : ∀ t < i,
      |fpCholR B MU D i FP_P hi t| < (2 : Int) ^ (64 * FP_L_MUL - 1))
    (hMU36 : ∀ j' < i + mode, ∀ l < j',
      |(if j' < i then MU j' l else fpCholMU B MU D i FP_P hi l)| <
        (2 : Int) ^ (64 * FP_L_MUL - 1))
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
    run_fc_j_loop lay B MU D hi hmode hBmax_nn hB_bnd hsum_fit hgram_fit hD_pos hpart_fit hterm_fit hRmul_lo hMU_fit
      hD36 hR36 (fun j' hj' l hl => hMU36 j' hj' l hl)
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
          have hhi := lay.muAddr_hi (by omega : a < k) hb
          have hw8 : 8 * w < 8 * FP_L_MU := Nat.mul_lt_mul_of_pos_left hw (by decide)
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
  refine ⟨sf, hrun.mono (by unfold cyFPCholAt; simp only [Nat.zero_mul, Nat.zero_add]; omega)
    (by unfold cyFPCholAt; simp only [Nat.zero_mul, Nat.zero_add]; omega), hpcf, hregs_f, hmem_all,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hR4 t ht,
    fun t ht => by rw [getS_of_mem_eq (hmf.trans hm5) _ _]; exact hMUr4 t ht⟩

end HermiteSVP.Gen
