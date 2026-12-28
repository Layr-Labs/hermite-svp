import Submission.FPSlideDualLayout
import Submission.BlockLocalPotential

/-!
# Verified Fixed-Point Cholesky LLL Main Loop & Entrypoint (`GenFPLLL.lean`)

100% parameterized by `FP_N, FP_P_WORDS, FP_P, FP_L_B, FP_L_BTMP, FP_L_MU, FP_L_W,
FP_DELTA_NUM, FP_DELTA_DEN` and `FPParams` (reusable verbatim across `dim-512`, `dim-256`, ...).

Certifies:
1. `run_fl_lovasz` (`1162..1253` -> `1254` [swap] or `1288` [pass])
2. `run_fl_swap` (`1254..1287` -> `983` `fl_lp`, including `fl_sw` row swap & `fl_sw1` `D[0]` refresh)
3. `run_fl_pass` (`1288..1318` -> `983` `fl_lp`, storing `MU[i][0..i-1]` & `D[i]`)
4. `run_fplll_run` (`967..1320`, complete LLL loop with exact swap-potential termination)
5. `run_fplll_main` (`0`, `1321..1405`, full ABI transpose -> LLL -> output -> `ECALL`)
-/

namespace HermiteSVP.Gen

open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP

-- =====================================================================
-- 1. Pure helpers & exact cycle bounds
-- =====================================================================

private theorem int_abs_lt_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| < (2 : ℚ) ^ n) :
    |x| < (2 : Int) ^ n := by
  exact_mod_cast h

private theorem int_abs_le_pow2_of_rat' {x : Int} {n : Nat} (h : |(x : ℚ)| ≤ (2 : ℚ) ^ n) :
    |x| ≤ (2 : Int) ^ n := by
  exact_mod_cast h

private theorem getS_of_rdW_eq' {s s' : State} {dst src L : Nat}
    (h : ∀ t < L, rdW s' (dst + 8 * t) = rdW s (src + 8 * t)) :
    getS s' dst L = getS s src L := by
  unfold getS; rw [getU_eq_of_rdW_eq h]

/-- Exact cycle bound for `fl_lovasz` (`1162..1253`, including `lbl_fplll_lov_chk` hook). -/
def cyLov (k : Nat) : Nat :=
  150 + cyFPChol k +
  4 * (120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) +
  (3 + 8 * FP_L_W) + (4 + 15 * FP_L_W) + 2 * (5 + 6 * FP_L_W) + (14 + 20 * FP_L_W)

/-- Exact cycle bound for `fl_swap` (`1254..1287`, including 88-cycle `run_hook_fl_swap`). -/
def cySwap (k : Nat) : Nat :=
  140 + 9 * (k * FP_L_B) + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS))

/-- Exact cycle bound for `fl_pass` (`1288..1318`). -/
def cyPass (k : Nat) : Nat :=
  25 + k * (25 + (7 + 9 * FP_L_W)) + (3 + 8 * FP_L_W)

/-- Exact cycle bound for one full iteration of `fl_lp` (`983..983`, including `lbl_fplll_bound`). -/
def cyIter (k : Nat) : Nat :=
  45 + cyFPChol k + cyFPLdtmp k + cyFPSR k + cyFPSttmp k + cyLov k + max (cySwap k) (cyPass k)

/-- Exact cycle bound for `fplll_run` (`967..1320`, including `lbl_fplll_entry` & `lbl_fplll_bound`). -/
def cyFPLLL (k maxIters : Nat) : Nat :=
  95 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS)) + maxIters * cyIter k

/-- Exact cycle bound for `fplll_main` (`0`, `1321..1405`). -/
def cyMain (k inL outL maxIters : Nat) : Nat :=
  80 + (5 + 6 * FP_L_W) +
  k * (15 + k * (30 + (7 + 9 * max inL FP_L_B))) +
  cyFPLLL k maxIters +
  k * (20 + (7 + 9 * max FP_L_B outL))

-- =====================================================================
-- 2. Memory frames & factored non-interference lemmas
-- =====================================================================

/-- Memory frame for `fl_lovasz` (`1162..1253`): preserves `B`, `D`, `MU`, `T_ONE`, `sb+0, 64, 96..120`. -/
def FPLovMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 88 ∨ FPCholMod lay a ∨ MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

private theorem not_fpLovMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPLovMod lay (lay.sb + off) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h | h
    · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
        · rcases h with h|h|h|h|h|h
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
          · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem not_fpLovMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPLovMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private theorem not_fpLovMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPLovMod lay (lay.bAddr r c + 8 * t) := by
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
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private theorem not_fpLovMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} (hj : j < k) (ht : t < FP_L_W) :
    ¬FPLovMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  have hhi : lay.dAddr j + 8 * t < lay.rBase := by
    have h1 := Nat.mul_le_mul_right (8 * FP_L_W) hj
    rw [Nat.succ_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.rBase]; omega
  have hslot_le : lay.slot 20 ≤ lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo hslot_le
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

private theorem not_fpLovMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPLovMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr,
    InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
      · rcases h with h|h
        · omega
        · rcases h with h|h|h|h|h|h <;> omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
      · omega
  · omega
  · omega

/-- Loop-internal memory frame for `fl_lp` (same as `FPLLLMod` minus `lay.sb + 0`, so saved `ra` at `sb+0` is preserved!). -/
def FPLLPLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 64 ∨ a = lay.sb + 88 ∨ FPCholMod lay a ∨ InRange a lay.bBase lay.sbEnd

private theorem fpllpLoopMod_to_fplllMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPLLPLoopMod lay a) :
    FPLLLMod lay a := Or.inr h

private theorem fpLovMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPLovMod lay a) :
    FPLLPLoopMod lay a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))

private theorem fpGramMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPGramMod lay a) :
    FPLLPLoopMod lay a :=
  Or.inr (Or.inr (Or.inl (Or.inr (Or.inl h))))

private theorem not_fpllpLoopMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPLLPLoopMod lay (lay.sb + off) := by
  intro h
  rcases h with h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega
  · exact not_fpLovMod_hdr lay (by rcases hoff with rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))); exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (Or.inr (Or.inl h))
  · simp only [InRange, FPLayout.bBase, FPLayout.tb] at h
    rcases hoff with rfl|rfl|rfl|rfl|rfl <;> omega

/-- Memory frame for `fl_lp` and `fplll_run` including the `fl_swap` dirty-tracking hook (`DirtyMod`). -/
def FPLLPLoopHookMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a : Nat) : Prop :=
  FPLLPLoopMod dlay.toFPLayout a ∨ DirtyMod dlay a

def FPLLLHookMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (a : Nat) : Prop :=
  FPLLLMod dlay.toFPLayout a ∨ DirtyMod dlay a

theorem fpllpLoopHookMod_to_fplllHookMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat} (h : FPLLPLoopHookMod dlay a) :
    FPLLLHookMod dlay a :=
  h.imp (fpllpLoopMod_to_fplllMod dlay.toFPLayout) id

theorem not_fpllpLoopMod_ge_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (ha : lay.sbEnd ≤ a) :
    ¬ FPLLPLoopMod lay a := by
  intro h
  have hord : lay.sb + 256 ≤ lay.slot 20 ∧ lay.slot 20 = lay.sb + 256 + 20 * (8 * FP_L_W) ∧
      lay.slot 20 ≤ lay.bBase ∧ lay.bBase ≤ lay.dBase ∧
      lay.dBase ≤ lay.rBase ∧ lay.rBase ≤ lay.muRowBase ∧ lay.muRowBase ≤ lay.muBase ∧ lay.muBase ≤ lay.sbEnd := by
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            rfl,
            by simp only [FPLayout.slot, FPLayout.bBase]; omega,
            by simp only [FPLayout.dBase, FPLayout.btmpBase]; omega,
            by simp only [FPLayout.rBase]; omega,
            by simp only [FPLayout.muRowBase]; omega,
            by simp only [FPLayout.muBase]; omega,
            by simp only [FPLayout.sbEnd]; omega⟩
  have hr_le : lay.rBase + k * (8 * FP_L_W) = lay.muRowBase := rfl
  have hmr_le : lay.muRowBase + k * (8 * FP_L_W) = lay.muBase := rfl
  rcases h with h | h | h | h
  · omega
  · omega
  · simp only [FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange, FPLayout.slot, FPLayout.tb] at h
    rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h|h|h|h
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
  · simp only [InRange] at h; omega

theorem not_fplllMod_ge_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (ha : lay.sbEnd ≤ a) :
    ¬ FPLLLMod lay a := by
  intro h
  rcases h with h | h
  · have : lay.sb + 256 ≤ lay.sbEnd := by
      simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
    omega
  · exact not_fpllpLoopMod_ge_sbEnd lay ha h

theorem not_dirtyMod_lt_sbEnd {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat} (ha : a < dlay.sbEnd) :
    ¬ DirtyMod dlay a := by
  have heq := dlay.enumEnd_eq
  have hge : dlay.sbEnd ≤ dlay.db := by
    change dlay.toEnumLayout.eb ≤ dlay.toEnumLayout.enumEnd; omega
  intro h; unfold DirtyMod FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr at h
  rcases h with rfl | rfl | rfl | rfl | rfl <;> omega

theorem fplllHookMod_to_sdLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {a : Nat} (h : FPLLLHookMod dlay a) :
    SDLoopMod dlay a := by
  have hord : dlay.sb + 256 ≤ dlay.slot 20 ∧ dlay.slot 20 = dlay.sb + 256 + 20 * (8 * FP_L_W) ∧
      dlay.slot 20 + 8 * FP_L_W = dlay.bBase ∧
      dlay.bBase ≤ dlay.sbEnd ∧ dlay.sbEnd ≤ dlay.db := by
    have he := dlay.enumEnd_eq
    refine ⟨by simp only [FPLayout.slot, FPLayout.tb]; omega,
            rfl,
            by simp only [FPLayout.slot, FPLayout.bBase]; ring,
            by simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
              FPLayout.dBase, FPLayout.btmpBase]; omega,
            by change dlay.toEnumLayout.eb ≤ dlay.toEnumLayout.enumEnd; omega⟩
  have hmr_le : dlay.muRowBase + k * (8 * FP_L_W) ≤ dlay.sbEnd := by
    simp only [FPLayout.sbEnd, FPLayout.muBase]; omega
  have hr_ge : dlay.bBase ≤ dlay.rBase := by
    simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega
  have hmu_le : dlay.muBase ≤ dlay.sbEnd := by
    simp only [FPLayout.sbEnd]; omega
  rcases h with h | h
  · unfold SDLoopMod InRange
    rcases h with h | h
    · exact Or.inl ⟨by omega, by omega⟩
    · rcases h with h | h | h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inl ⟨by omega, by omega⟩
      · simp only [FPCholMod, FPCholLoopMod, FPGramMod, FPGramLoopMod, MulsHdr, SdivHdr, InRange, FPLayout.slot, FPLayout.tb] at h
        rcases h with h | h
        · exact Or.inl ⟨by omega, by omega⟩
        · rcases h with h|h|h|h|h|h|h|h
          · rcases h with h|h
            · exact Or.inl ⟨by omega, by omega⟩
            · rcases h with h|h|h|h|h|h
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · rcases h with h|h|h|h
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · rcases h with h|h|h
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
      · simp only [InRange] at h; exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  · exact dirtyMod_to_sdLoopMod dlay h

theorem hasSDStack_of_fpllpLoopMod {regions : MemoryRegions} {k inL outL sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries} {s s' : State}
    (hstk : HasSDStack dlay sp frs s) (hmem : MemExcept s s' (FPLLPLoopMod dlay.toFPLayout)) :
    HasSDStack dlay sp frs s' := by
  have he := dlay.enumEnd_eq
  have hge : dlay.sbEnd ≤ dlay.db := by change dlay.toEnumLayout.eb ≤ dlay.toEnumLayout.enumEnd; omega
  have hlt := dlay.db_lt_pow64
  refine ⟨hstk.hsp_le,
    (hmem _ (by omega) (not_fpllpLoopMod_ge_sbEnd dlay.toFPLayout (by omega))).trans hstk.hsp_w,
    fun sl hsl => (hmem _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (not_fpllpLoopMod_ge_sbEnd dlay.toFPLayout (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hbase sl hsl),
    fun sl hsl => (hmem _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (not_fpllpLoopMod_ge_sbEnd dlay.toFPLayout (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hstop sl hsl),
    fun sl hsl => (hmem _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
      (not_fpllpLoopMod_ge_sbEnd dlay.toFPLayout (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hcut sl hsl)⟩

theorem frameDirty_eq_of_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {s s' : State}
    (hmem : MemExcept s s' (FPLLPLoopMod dlay.toFPLayout)) (slot : Fin 5) :
    rdW s' (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) := by
  have he := dlay.enumEnd_eq
  have hge : dlay.sbEnd ≤ dlay.db := by change dlay.toEnumLayout.eb ≤ dlay.toEnumLayout.enumEnd; omega
  have hlt := dlay.db_lt_pow64
  exact hmem _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega)
    (not_fpllpLoopMod_ge_sbEnd dlay.toFPLayout (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))

-- =====================================================================
-- 2b. Prefix-Span Preservation, `SpanOrDropB` & Transitive `DirtyTrack`
-- =====================================================================

/-- Size-reduction of row `i` by rows `< i` preserves `PrefixSpanEqB` at EVERY `r ≤ k`. -/
theorem prefixSpanEqB_of_sr {k i : Nat} {B0 B1 : Fin k → Fin k → Int} (hi : i < k)
    (hpref : ∀ a (ha : a < i), B1 ⟨a, by omega⟩ = B0 ⟨a, by omega⟩)
    (htail : ∀ a (_ha : i < a) (hak : a < k), B1 ⟨a, hak⟩ = B0 ⟨a, hak⟩)
    (hcomb : ∃ coef : Fin i → Int, ∀ col : Fin k,
      B1 ⟨i, hi⟩ col = B0 ⟨i, hi⟩ col + ∑ t : Fin i, coef t * B0 ⟨t.val, by omega⟩ col)
    (r : Nat) (hr : r ≤ k) : PrefixSpanEqB B0 B1 r hr := by
  obtain ⟨coef, hcoef⟩ := hcomb
  by_cases hri : r ≤ i
  · intro v; constructor <;> (rintro ⟨c, hc⟩; refine ⟨c, fun col => ?_⟩; rw [hc col]; refine Finset.sum_congr rfl fun t _ => ?_)
    · rw [congrFun (hpref t.val (by omega)) col]
    · rw [congrFun (hpref t.val (by omega)) col]
  · have hir : i < r := by omega
    let iR : Fin r := ⟨i, hir⟩
    have hrow_ne : ∀ t : Fin r, t ≠ iR → B1 ⟨t.val, by omega⟩ = B0 ⟨t.val, by omega⟩ := fun t ht => by
      have hne : t.val ≠ i := fun h => ht (Fin.ext h)
      by_cases hlt : t.val < i
      · exact hpref t.val hlt
      · exact htail t.val (by omega) (by omega)
    have hB1_i : ∀ col : Fin k, B1 ⟨i, hi⟩ col = B0 ⟨i, hi⟩ col +
        ∑ t : Fin r, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B0 ⟨t.val, by omega⟩ col := fun col => by
      rw [hcoef col]; congr 1
      symm
      rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun t : Fin r => t.val < i)) (Finset.subset_univ _)]
      · refine Finset.sum_bij (fun t ht => (⟨t.val, (Finset.mem_filter.mp ht).2⟩ : Fin i)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t1 _ t2 _ h; exact Fin.ext (Fin.mk.inj h)
        · intro u _
          exact ⟨⟨u.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isLt⟩, rfl⟩
        · intro t ht; have h1 := (Finset.mem_filter.mp ht).2; simp [h1]
      · intro t _ hnot; have hge : ¬(t.val < i) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        rw [dif_neg hge, zero_mul]
    have hB0_i : ∀ col : Fin k, B0 ⟨i, hi⟩ col = B1 ⟨i, hi⟩ col -
        ∑ t : Fin r, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B1 ⟨t.val, by omega⟩ col := fun col => by
      have heq_sum : (∑ t : Fin r, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B1 ⟨t.val, by omega⟩ col) =
          ∑ t : Fin r, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B0 ⟨t.val, by omega⟩ col :=
        Finset.sum_congr rfl fun t _ => by
          by_cases h : t.val < i
          · simp only [dif_pos h, congrFun (hpref t.val h) col]
          · simp only [dif_neg h, zero_mul]
      rw [heq_sum, hB1_i col]; ring
    intro v; constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun t => c t - c iR * (if h : t.val < i then coef ⟨t.val, h⟩ else 0), fun col => ?_⟩
      rw [hc col]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iR),
          ← Finset.add_sum_erase (f := fun t : Fin r => (c t - c iR * (if h : t.val < i then coef ⟨t.val, h⟩ else 0)) * B1 ⟨t.val, by omega⟩ col) _ (Finset.mem_univ iR)]
      have hne_i : ¬(iR.val < i) := by dsimp [iR]; omega
      rw [dif_neg hne_i, mul_zero, sub_zero]
      have hrest : ∑ t ∈ Finset.univ.erase iR, (c t - c iR * (if h : t.val < i then coef ⟨t.val, h⟩ else 0)) * B1 ⟨t.val, by omega⟩ col =
          (∑ t ∈ Finset.univ.erase iR, c t * B0 ⟨t.val, by omega⟩ col) -
          c iR * ∑ t ∈ Finset.univ.erase iR, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B1 ⟨t.val, by omega⟩ col := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne := (Finset.mem_erase.mp ht).1
        rw [congrFun (hrow_ne t hne) col]; ring
      rw [hrest]
      have hfull : ∑ t : Fin r, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B1 ⟨t.val, by omega⟩ col =
          ∑ t ∈ Finset.univ.erase iR, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B1 ⟨t.val, by omega⟩ col := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iR), dif_neg hne_i, zero_mul, zero_add]
      have hbi : B0 ⟨iR.val, by omega⟩ col = B1 ⟨iR.val, by omega⟩ col -
          ∑ t ∈ Finset.univ.erase iR, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B1 ⟨t.val, by omega⟩ col := by
        rw [← hfull]; exact hB0_i col
      rw [hbi]; ring
    · rintro ⟨c, hc⟩
      refine ⟨fun t => c t + c iR * (if h : t.val < i then coef ⟨t.val, h⟩ else 0), fun col => ?_⟩
      rw [hc col]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iR),
          ← Finset.add_sum_erase (f := fun t : Fin r => (c t + c iR * (if h : t.val < i then coef ⟨t.val, h⟩ else 0)) * B0 ⟨t.val, by omega⟩ col) _ (Finset.mem_univ iR)]
      have hne_i : ¬(iR.val < i) := by dsimp [iR]; omega
      rw [dif_neg hne_i, mul_zero, add_zero]
      have hrest : ∑ t ∈ Finset.univ.erase iR, (c t + c iR * (if h : t.val < i then coef ⟨t.val, h⟩ else 0)) * B0 ⟨t.val, by omega⟩ col =
          (∑ t ∈ Finset.univ.erase iR, c t * B1 ⟨t.val, by omega⟩ col) +
          c iR * ∑ t ∈ Finset.univ.erase iR, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B0 ⟨t.val, by omega⟩ col := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne := (Finset.mem_erase.mp ht).1
        rw [congrFun (hrow_ne t hne) col]; ring
      rw [hrest]
      have hfull : ∑ t : Fin r, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B0 ⟨t.val, by omega⟩ col =
          ∑ t ∈ Finset.univ.erase iR, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B0 ⟨t.val, by omega⟩ col := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iR), dif_neg hne_i, zero_mul, zero_add]
      have hbi : B1 ⟨iR.val, by omega⟩ col = B0 ⟨iR.val, by omega⟩ col +
          ∑ t ∈ Finset.univ.erase iR, (if h : t.val < i then coef ⟨t.val, h⟩ else 0) * B0 ⟨t.val, by omega⟩ col := by
        rw [← hfull]; exact hB1_i col
      rw [hbi]; ring

/-- Adjacent row swap `(i - 1, i)` preserves `PrefixSpanEqB` at every `r ≠ i`. -/
theorem prefixSpanEqB_rowSwap_adj_ne {k i : Nat} (B : Fin k → Fin k → Int)
    (hi1 : 1 ≤ i) (hi : i < k) {r : Nat} (hr : r ≤ k) (hne : r ≠ i) :
    PrefixSpanEqB B (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩) r hr := by
  by_cases hlt : r < i
  · intro v; constructor <;> (rintro ⟨c, hc⟩; refine ⟨c, fun col => ?_⟩; rw [hc col]; refine Finset.sum_congr rfl fun t _ => ?_)
    · dsimp only [rowSwap]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
    · dsimp only [rowSwap]
      rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
  · have hir : i < r := by omega
    let pR : Equiv.Perm (Fin r) := Equiv.swap ⟨i - 1, by omega⟩ ⟨i, hir⟩
    have hrow : ∀ t : Fin r, rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩ ⟨t.val, by omega⟩ = B ⟨(pR t).val, by omega⟩ := by
      intro t; unfold rowSwap; apply congrArg B; apply Fin.ext
      by_cases h1 : t.val = i - 1
      · have hta : (⟨t.val, by omega⟩ : Fin k) = ⟨i - 1, by omega⟩ := Fin.ext h1
        have htr : t = (⟨i - 1, by omega⟩ : Fin r) := Fin.ext h1
        rw [hta, Equiv.swap_apply_left, htr]; dsimp only [pR]; rw [Equiv.swap_apply_left]
      · by_cases h2 : t.val = i
        · have hta : (⟨t.val, by omega⟩ : Fin k) = ⟨i, hi⟩ := Fin.ext h2
          have htr : t = (⟨i, hir⟩ : Fin r) := Fin.ext h2
          rw [hta, Equiv.swap_apply_right, htr]; dsimp only [pR]; rw [Equiv.swap_apply_right]
        · have hne1k : (⟨t.val, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne h1
          have hne2k : (⟨t.val, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne h2
          have hne1r : t ≠ (⟨i - 1, by omega⟩ : Fin r) := Fin.ne_of_val_ne h1
          have hne2r : t ≠ (⟨i, hir⟩ : Fin r) := Fin.ne_of_val_ne h2
          rw [Equiv.swap_apply_of_ne_of_ne hne1k hne2k]; dsimp only [pR]
          rw [Equiv.swap_apply_of_ne_of_ne hne1r hne2r]
    intro v; constructor
    · rintro ⟨c, hc⟩
      refine ⟨fun t => c (pR t), fun col => ?_⟩
      rw [hc col, ← Equiv.sum_comp pR (fun t : Fin r => c t * B ⟨t.val, by omega⟩ col)]
      refine Finset.sum_congr rfl fun t _ => by rw [congrFun (hrow t) col]
    · rintro ⟨c, hc⟩
      refine ⟨fun t => c (pR t), fun col => ?_⟩
      rw [hc col, ← Equiv.sum_comp pR (fun t : Fin r => c t * rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩ ⟨t.val, by omega⟩ col)]
      refine Finset.sum_congr rfl fun t _ => by
        rw [congrFun (hrow (pR t)) col]; simp only [pR, Equiv.swap_apply_self]

/-- Prefix dichotomy: either `bD r` and `PrefixSpanEqB r` are both preserved, OR `den * bD' r < num * bD r`. -/
def SpanOrDropB {k : Nat} (num den : Nat) (B0 B : Fin k → Fin k → Int) (r : Nat) (hr : r ≤ k) : Prop :=
  (bD (gramMat B) r = bD (gramMat B0) r ∧ PrefixSpanEqB B0 B r hr) ∨
  (den : Int) * bD (gramMat B) r < (num : Int) * bD (gramMat B0) r

theorem SpanOrDropB.refl {k : Nat} (num den : Nat) (B : Fin k → Fin k → Int) (r : Nat) (hr : r ≤ k) :
    SpanOrDropB num den B B r hr := Or.inl ⟨rfl, PrefixSpanEqB.refl B r hr⟩

theorem SpanOrDropB.le {k num den : Nat} {B0 B : Fin k → Fin k → Int} {r : Nat} {hr : r ≤ k}
    (hden : 0 < den) (hnd : num ≤ den) (hpos : 0 < bD (gramMat B0) r)
    (h : SpanOrDropB num den B0 B r hr) : bD (gramMat B) r ≤ bD (gramMat B0) r := by
  rcases h with ⟨heq, _⟩ | hlt
  · exact heq.le
  · have hdenI : (0 : Int) < den := by exact_mod_cast hden
    have hndI : (num : Int) ≤ den := by exact_mod_cast hnd
    have h1 : (den : Int) * bD (gramMat B) r < (den : Int) * bD (gramMat B0) r :=
      hlt.trans_le (mul_le_mul_of_nonneg_right hndI hpos.le)
    exact (lt_of_mul_lt_mul_left h1 hdenI.le).le

theorem SpanOrDropB.trans {k num den : Nat} {B0 B1 B2 : Fin k → Fin k → Int} {r : Nat} {hr : r ≤ k}
    (hden : 0 < den) (hnd : num ≤ den) (hpos0 : 0 < bD (gramMat B0) r) (hpos1 : 0 < bD (gramMat B1) r)
    (h01 : SpanOrDropB num den B0 B1 r hr) (h12 : SpanOrDropB num den B1 B2 r hr) :
    SpanOrDropB num den B0 B2 r hr := by
  rcases h01 with ⟨heq01, hsp01⟩ | hlt01
  · rcases h12 with ⟨heq12, hsp12⟩ | hlt12
    · exact Or.inl ⟨heq12.trans heq01, hsp01.trans hsp12⟩
    · exact Or.inr (by rwa [heq01] at hlt12)
  · have hle12 := h12.le hden hnd hpos1
    have hdenI : (0 : Int) < den := by exact_mod_cast hden
    exact Or.inr ((mul_le_mul_of_nonneg_left hle12 hdenI.le).trans_lt hlt01)

/-- Exact transitive dirty-flag tracking across `fplll_run` and `SlideDual` child calls:
for every active frame `slot < sp`, `dirty = 1` stays `1`; if `dirty` started at `0`, either it stayed `0`
with exact `(bD, PrefixSpanEqB)` invariance at ALL three boundaries `{base, cut, stop}`, OR it flipped to `1`
with a strict `(num / den)` drop at one of `{base, cut, stop}`. -/
def DirtyTrack {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (num den : Nat)
    (sp : Nat) (frs : Fin 5 → SDBoundaries)
    (B0 B : Fin k → Fin k → Int) (s0 s : State) : Prop :=
  ∀ slot : Fin 5, slot.val < sp →
    let fr := frs slot
    (rdW s0 (dlay.frameDirty slot.val) = BitVec.ofNat 64 1 →
      rdW s (dlay.frameDirty slot.val) = BitVec.ofNat 64 1) ∧
    (rdW s0 (dlay.frameDirty slot.val) = BitVec.ofNat 64 0 →
      (rdW s (dlay.frameDirty slot.val) = BitVec.ofNat 64 0 ∧
        ∀ r (hr : r ≤ k), (r = fr.base ∨ r = fr.cut ∨ r = fr.stop) →
          bD (gramMat B) r = bD (gramMat B0) r ∧ PrefixSpanEqB B0 B r hr) ∨
      (rdW s (dlay.frameDirty slot.val) = BitVec.ofNat 64 1 ∧
        ∃ r, r ≤ k ∧ (r = fr.base ∨ r = fr.cut ∨ r = fr.stop) ∧
          (den : Int) * bD (gramMat B) r < (num : Int) * bD (gramMat B0) r))

theorem DirtyTrack.refl {regions : MemoryRegions} {k inL outL num den sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (frs : Fin 5 → SDBoundaries)
    (B : Fin k → Fin k → Int) (s : State) :
    DirtyTrack dlay num den sp frs B B s s := fun _ _ =>
  ⟨id, fun h0 => Or.inl ⟨h0, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl B r hr⟩⟩⟩

theorem DirtyTrack.trans {regions : MemoryRegions} {k inL outL num den sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {B0 B1 B2 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (hden : 0 < den)
    (hle12 : ∀ r ≤ k, bD (gramMat B2) r ≤ bD (gramMat B1) r)
    (h01 : DirtyTrack dlay num den sp frs B0 B1 s0 s1)
    (h12 : DirtyTrack dlay num den sp frs B1 B2 s1 s2) :
    DirtyTrack dlay num den sp frs B0 B2 s0 s2 := by
  intro slot hsl
  obtain ⟨h1_01, h0_01⟩ := h01 slot hsl
  obtain ⟨h1_12, h0_12⟩ := h12 slot hsl
  refine ⟨fun hs1 => h1_12 (h1_01 hs1), fun hs0 => ?_⟩
  rcases h0_01 hs0 with ⟨hd1, hpres01⟩ | ⟨hd1, r, hrk, hrmem, hdrop01⟩
  · rcases h0_12 hd1 with ⟨hd2, hpres12⟩ | ⟨hd2, r, hrk, hrmem, hdrop12⟩
    · exact Or.inl ⟨hd2, fun r hr hrm =>
        ⟨(hpres12 r hr hrm).1.trans (hpres01 r hr hrm).1, (hpres01 r hr hrm).2.trans (hpres12 r hr hrm).2⟩⟩
    · refine Or.inr ⟨hd2, r, hrk, hrmem, ?_⟩
      rwa [(hpres01 r hrk hrmem).1] at hdrop12
  · refine Or.inr ⟨h1_12 hd1, r, hrk, hrmem, ?_⟩
    have hdenI : (0 : Int) < den := by exact_mod_cast hden
    exact (mul_le_mul_of_nonneg_left (hle12 r hrk) hdenI.le).trans_lt hdrop01

theorem DirtyTrack.mono_ratio {regions : MemoryRegions} {k inL outL num1 den1 num2 den2 sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 5 → SDBoundaries}
    {B0 B : Fin k → Fin k → Int} {s0 s : State}
    (hdet0 : (Matrix.of B0).det ≠ 0) (hden1 : 0 < den1) (hden2 : 0 < den2)
    (hratio : num1 * den2 ≤ num2 * den1)
    (h : DirtyTrack dlay num1 den1 sp frs B0 B s0 s) :
    DirtyTrack dlay num2 den2 sp frs B0 B s0 s := by
  intro slot hsl
  obtain ⟨h1, h0⟩ := h slot hsl
  refine ⟨h1, fun hs0 => (h0 hs0).imp id fun ⟨hd1, r, hrk, hrm, hdrop⟩ => ⟨hd1, r, hrk, hrm, ?_⟩⟩
  have hpos := bD_gram_pos B0 hdet0 hrk
  have hd1I : (0 : Int) < den1 := by exact_mod_cast hden1
  have hd2I : (0 : Int) < den2 := by exact_mod_cast hden2
  have hratI : (num1 : Int) * den2 ≤ num2 * den1 := by exact_mod_cast hratio
  have hmul : (den1 : Int) * ((den2 : Int) * bD (gramMat B) r) < (den1 : Int) * ((num2 : Int) * bD (gramMat B0) r) := by
    have hstep1 : (den2 : Int) * ((den1 : Int) * bD (gramMat B) r) < (den2 : Int) * ((num1 : Int) * bD (gramMat B0) r) :=
      mul_lt_mul_of_pos_left hdrop hd2I
    have hstep2 : (num1 : Int) * den2 * bD (gramMat B0) r ≤ (num2 : Int) * den1 * bD (gramMat B0) r :=
      mul_le_mul_of_nonneg_right hratI hpos.le
    linarith
  exact lt_of_mul_lt_mul_left hmul hd1I.le

/-- Helper: `t1`, `mu2_d`, `R_i + mu2_d` bounds for Lovasz arithmetic (`1166..1253`) under `FPCholeskyInvGap`. -/
private theorem lovasz_arith_bounds_gap (p : FPParams) {k lo i : Nat} {Cg : ℚ}
    {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hk : k ≤ FP_N) (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInvGap B MU D lo Cg i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000) :
    let R_i := fpCholR B MU D i FP_P hi i
    let MU_im1 := fpCholMU B MU D i FP_P hi (i - 1)
    let t1 := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
    let mu2_d := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ t1 ∧ t1 < 2 ^ (64 * FP_L_W - 1)) ∧
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ mu2_d ∧ mu2_d < 2 ^ (64 * FP_L_W - 1)) ∧
    (-(2 ^ (64 * FP_L_W - 1) : Int) ≤ R_i + mu2_d ∧ R_i + mu2_d < 2 ^ (64 * FP_L_W - 1)) := by
  intro R_i MU_im1 t1 mu2_d
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
  have hP_posI : (0 : Int) < (2 : Int) ^ FP_P := by positivity
  have hC_nn : 0 ≤ Cg := by linarith [inv.hC_ge]
  have hfit := p.chol_red_fits_gap hk hi inv hrows hmu_i
  have hMU_err := (hfit.2.2.2.2.2.1 (i - 1) (by omega)).2
  have hRi_err := hfit.2.2.2.2.2.2 hi1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hBi : (163 / 50 : ℚ) ^ i ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hBim1 : (163 / 50 : ℚ) ^ (i - 1) ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
  have hgf_im1 := gapFac_le (lo := lo) (a := i - 1) inv.hC_ge
  have heps_i : gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P) ≤ 1 / 10000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hmul := mul_le_mul hgf_im1 hBi (by positivity) hC_nn
    linarith [inv.hP_big]
  have heps_im1 : gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P) ≤ 1 / 10000 := by
    rw [mul_div_assoc', div_le_iff₀ hP_pos]
    have hmul := mul_le_mul hgf_im1 hBim1 (by positivity) hC_nn
    linarith [inv.hP_big]
  have hMU_abs : |(MU_im1 : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i (i - 1) hi (by omega))
      (gsMuQ B i (i - 1) hi (by omega))
    rw [sub_add_cancel] at htri
    have h152 : gapFac lo (i - 1) Cg * 152 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hgf_im1 hBim1 (by positivity) hC_nn
      linarith [inv.hP_big]
    have h1 : |(MU_im1 : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by linarith [hmu_i (i - 1) (by omega)]
    rw [abs_div, abs_of_pos hP_pos, div_le_one hP_pos] at h1
    exact h1
  have hMU_sq : (MU_im1 : Int) * MU_im1 ≤ ((2 : Int) ^ FP_P) * ((2 : Int) ^ FP_P) := by
    have h2 : |MU_im1| ≤ (2 : Int) ^ FP_P := int_abs_le_pow2_of_rat' hMU_abs
    calc (MU_im1 : Int) * MU_im1 = |MU_im1| * |MU_im1| := (abs_mul_abs_self _).symm
      _ ≤ (2 : Int) ^ FP_P * (2 : Int) ^ FP_P := mul_le_mul h2 h2 (abs_nonneg _) (by positivity)
  have ht1_nn : 0 ≤ t1 := Int.ediv_nonneg (mul_self_nonneg _) hP_posI.le
  have ht1_le : t1 ≤ (2 : Int) ^ FP_P := by
    have h := Int.ediv_le_ediv hP_posI hMU_sq
    rwa [Int.mul_ediv_cancel _ hP_posI.ne'] at h
  have h2P_lt_W : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
    have h1 : (2 : ℚ) ^ FP_P < 2 * (2 : ℚ) ^ FP_P := by linarith
    have h2 : (2 : ℚ) ^ (64 * FP_L_MU - 1) ≤ (2 : ℚ) ^ (64 * FP_L_W - 1) :=
      pow_le_pow_right₀ (by norm_num) (by have := p.hLMU_le_W; have := p.hP_lt_LMU; omega)
    linarith [p.hMU_store_fit]
  have ht1_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ t1 ∧ t1 < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |(t1 : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      rw [abs_of_nonneg (by exact_mod_cast ht1_nn)]
      have ht1Q : (t1 : ℚ) ≤ (2 : ℚ) ^ FP_P := by exact_mod_cast ht1_le
      linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  have hgs_le_S1 : ∀ a (ha : a < k), gsSqQ B a ha ≤ p.S1 ^ 2 := fun a ha => by
    have hsub : gsSqQ B a ha ≤ rowSqQ B a ha := by
      rw [rowSqQ_eq_gsSqQ_add_sum B inv.hdet ha]
      have : 0 ≤ ∑ l : Fin a, (gsMuQ B a l.val ha (by omega)) ^ 2 * gsSqQ B l.val (by omega) :=
        Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B inv.hdet l.val (by omega)).2.1.le
      linarith
    exact hsub.trans (hrows a ha)
  have hgs_im1_nn : 0 ≤ gsSqQ B (i - 1) (by omega) := (bStar_props B inv.hdet (i - 1) (by omega)).2.1.le
  have hgs_i_nn : 0 ≤ gsSqQ B i hi := (bStar_props B inv.hdet i hi).2.1.le
  have hD_pos : 0 < D (i - 1) := hfit.1 (i - 1) (by omega)
  have hD_le : (D (i - 1) : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have h1 : (D (i - 1) : ℚ) / (2 : ℚ) ^ FP_P ≤ 2 * p.S1 ^ 2 := by
      have htri := (abs_le.mp hD_err).2
      have hgs := hgs_le_S1 (i - 1) (by omega)
      have hmul : gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P) * gsSqQ B (i - 1) (by omega) ≤ (1 / 10000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_im1 hgs hgs_im1_nn (by norm_num)
      linarith
    rwa [div_le_iff₀ hP_pos] at h1
  have hmu2d_nn : 0 ≤ mu2_d := Int.ediv_nonneg (mul_nonneg ht1_nn hD_pos.le) hP_posI.le
  have hmu2d_le : (mu2_d : ℚ) ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have h1 : t1 * D (i - 1) ≤ (2 : Int) ^ FP_P * D (i - 1) := mul_le_mul_of_nonneg_right ht1_le hD_pos.le
    have h2 : mu2_d ≤ D (i - 1) := by
      have h := Int.ediv_le_ediv hP_posI h1
      rwa [Int.mul_ediv_cancel_left _ hP_posI.ne'] at h
    exact (show (mu2_d : ℚ) ≤ (D (i - 1) : ℚ) by exact_mod_cast h2).trans hD_le
  have hRi_abs : |(R_i : ℚ)| ≤ 2 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi) (gsSqQ B i hi)
    rw [sub_add_cancel, abs_of_nonneg hgs_i_nn] at htri
    have h1 : |(R_i : ℚ) / (2 : ℚ) ^ FP_P| ≤ 2 * p.S1 ^ 2 := by
      have hgi := hgs_le_S1 i hi
      have hgim1 := hgs_le_S1 (i - 1) (by omega)
      have ha_ge1 : (1 : ℚ) ≤ p.alpha := inv.halpha_ge
      have hinv_le1 : 1 / p.alpha ≤ 1 := by
        rw [div_le_one (by linarith)]; exact ha_ge1
      have hRi_err' : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
          gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B (i - 1) (by omega) := by
        have hre : gapFac lo (i - 1) Cg * (1 / p.alpha) * (100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P)) * gsSqQ B (i - 1) (by omega) =
            (1 / p.alpha) * (gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P)) * gsSqQ B (i - 1) (by omega) := by ring
        have hstep : (1 / p.alpha) * (gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P)) * gsSqQ B (i - 1) (by omega) ≤
            1 * (gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P)) * gsSqQ B (i - 1) (by omega) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le1
            (mul_nonneg (mul_nonneg (gapFac_pos inv.hC_ge).le (by norm_num)) (by positivity))) hgs_im1_nn
        linarith [hRi_err, hre, hstep]
      have hmul : gapFac lo (i - 1) Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B (i - 1) (by omega) ≤ (1 / 10000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_i hgim1 hgs_im1_nn (by norm_num)
      linarith
    rwa [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at h1
  have hnn : 0 ≤ p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by positivity
  have h4_le : 4 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
    have hN1 : (1 : ℚ) ≤ (FP_N : ℚ) := by exact_mod_cast (show 1 ≤ FP_N by omega)
    have hmul : 4 * (p.S1 ^ 2 * (2 : ℚ) ^ FP_P) ≤ (4 * (FP_N : ℚ) + 2) * (p.S1 ^ 2 * (2 : ℚ) ^ FP_P) :=
      mul_le_mul_of_nonneg_right (by linarith) hnn
    have hre : 4 * p.S1 ^ 2 * (2 : ℚ) ^ FP_P ≤ (4 * (FP_N : ℚ) + 2) * p.S1 ^ 2 * (2 : ℚ) ^ FP_P := by linarith
    exact lt_of_le_of_lt hre p.hChol_R_fit
  have hmu2d_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ mu2_d ∧ mu2_d < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |(mu2_d : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      rw [abs_of_nonneg (by exact_mod_cast hmu2d_nn)]; linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  have hsum_fit : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ R_i + mu2_d ∧ R_i + mu2_d < 2 ^ (64 * FP_L_W - 1) := by
    have h1 : |((R_i + mu2_d : Int) : ℚ)| < (2 : ℚ) ^ (64 * FP_L_W - 1) := by
      push_cast
      have htri := abs_add_le (R_i : ℚ) (mu2_d : ℚ)
      have hnn_q : (0 : ℚ) ≤ (mu2_d : ℚ) := by exact_mod_cast hmu2d_nn
      rw [abs_of_nonneg hnn_q] at htri
      linarith
    have hI := int_abs_lt_pow2_of_rat' h1
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  exact ⟨ht1_fit, hmu2d_fit, hsum_fit⟩

-- =====================================================================
-- 2c. Verified EOF Block-Local LLL Hooks (`3691..3718`)
-- =====================================================================

/-- Execute `lbl_fplll_entry` (`PC 968 → 3691..3699`):
if `sp = 0 ∨ F[0].base = 0`, falls back to global `D[0]` init at `PC 969` with `x10 = 0`;
if `0 < sp ∧ 0 < F[0].base`, stores `sb+64 := F[0].base` and jumps to `fl_lp` (`PC 983`). -/
private theorem run_hook_fplll_entry {regions : MemoryRegions} {k inL outL sp : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {s : State}
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 968))
    (hregs : FPRegs dlay.toFPLayout s)
    (hstk : HasSDStack dlay sp frs s) :
    ∃ sf : State, GuardedRunsLe regions s sf 26 26 ∧
      FPRegs dlay.toFPLayout sf ∧
      ((sp = 0 ∨ (frs 0).base = 0) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 969) ∧
        sf.mem = s.mem ∧
        sf.getReg .x10 = BitVec.ofNat 64 0 ∨
       (0 < sp ∧ 0 < (frs 0).base) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
        MemExcept s sf (fun a => a = dlay.sb + 64) ∧
        rdW sf (dlay.sb + 64) = BitVec.ofNat 64 (frs 0).base) := by
  have hsp_r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  have hlo_r := dlay.dbHdr82_ok.toRead.word (show 34 < 82 by decide)
  have hs64w := dlay.hdr_ok.word (show 8 < 32 by decide)
  have hsp_lt64 : sp < 2 ^ 64 := lt_of_le_of_lt hstk.hsp_le (by decide)
  -- 968: J 3691; 3691: call_load_db; 3692: LD x6, 192(x5)
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_j_ex (idx := 968) (target := 3691) (by omega) hpc dec_968
    (pc_jal_fwd (idx := 968) (off := 10892) (target := 3691) (by decide) (by omega))
  have hregs1 : FPRegs dlay.toFPLayout s1 := FPRegs.of_sregs (fun r _ => hr1 r) hregs
  obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, _⟩ := call_load_db dlay (idx := 3691) (by omega) hpc1 dec_3691
    (pc_jal_bwd (idx := 3691) (off := 2090016) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs1
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 3692) (addr := dlay.db + 192) (by omega) hpc2 dec_3692
    (by rw [hx5_2, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    hsp_r.1 hsp_r.2.1 hsp_r.2.2 (by decide)
  have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
  have hx6_3v : s3.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr3 .x5 (by decide)).trans hx5_2
  have hregs3 : FPRegs dlay.toFPLayout s3 :=
    FPRegs.of_sregs (fun r hr => hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs2
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)
  have hglob : ∀ (sg : State), sg.pc = BitVec.ofNat 64 (4096 + 4 * 3698) → FPRegs dlay.toFPLayout sg →
      ∃ sf : State, GuardedRunsLe regions sg sf 2 2 ∧ FPRegs dlay.toFPLayout sf ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 969) ∧ sf.mem = sg.mem ∧ sf.getReg .x10 = BitVec.ofNat 64 0 := by
    intro sg hpcg hregsg
    obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_li_nat_ex (idx := 3698) (rd := .x10) (rd_nat := 0)
      (by omega) hpcg dec_3698 (by decide) (by decide) (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (idx := 3699) (target := 969) (by omega) hpcg1 dec_3699
      (pc_jal_bwd (idx := 3699) (off := 2086232) (target := 969) (by decide) (by decide) (by omega) (by omega))
    exact ⟨sf, ((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      FPRegs.of_sregs (fun r hr => (hrf r).trans (hrg1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregsg,
      hpcf, hmf.trans hmg1, (hrf .x10).trans hx10_g1⟩
  by_cases hsp0 : sp = 0
  · obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := 3693) (target := 3698) (by omega) hpc3 dec_3693
      (Or.inl ⟨by rw [hx6_3v, hsp0, getReg_x0], pc_branch_fwd (idx := 3693) (off := 20) (target := 3698) (by decide) (by omega)⟩)
    obtain ⟨sf, rf, hregsf, hpcf, hmf, hx10f⟩ := hglob s4 hpc4 (FPRegs.of_sregs (fun r _ => hr4 r) hregs3)
    exact ⟨sf, ((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo rf).mono (by omega) (by omega),
      hregsf, Or.inl ⟨Or.inl hsp0, hpcf, hmf.trans (hm4.trans hm3_s), hx10f⟩⟩
  · have hsp_ne : s3.getReg .x6 ≠ s3.getReg .x0 := by
      rw [hx6_3v, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq hsp_lt64, BitVec.toNat_zero] at this; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_beq_ex (idx := 3693) (target := 3694) (by omega) hpc3 dec_3693 (Or.inr ⟨hsp_ne, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_ld_ex (idx := 3694) (addr := dlay.db + 272) (by omega) hpc4 dec_3694
      (by rw [(hr4 .x5).trans hx5_3, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (by decide)])
      hlo_r.1 hlo_r.2.1 hlo_r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans hm3_s)
    have hlo_w : rdW s4 (dlay.db + 272) = BitVec.ofNat 64 (frs 0).base := by
      rw [rdW_of_mem_eq (hm4.trans hm3_s)]
      simpa [FPSlideDualLayout.frameAddr] using hstk.hbase 0 (by omega)
    have hx6_5v : s5.getReg .x6 = BitVec.ofNat 64 (frs 0).base := hx6_5.trans hlo_w
    have hregs5 : FPRegs dlay.toFPLayout s5 :=
      FPRegs.of_sregs (fun r hr => (hr5 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr4 r)) hregs3
    have hlo_lt64 : (frs 0).base < 2 ^ 64 := lt_trans (frs 0).h_lt.1 (by decide)
    by_cases hlo0 : (frs 0).base = 0
    · obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_beq_ex (idx := 3695) (target := 3698) (by omega) hpc5 dec_3695
        (Or.inl ⟨by rw [hx6_5v, hlo0, getReg_x0], pc_branch_fwd (idx := 3695) (off := 12) (target := 3698) (by decide) (by omega)⟩)
      obtain ⟨sf, rf, hregsf, hpcf, hmf, hx10f⟩ := hglob s6 hpc6 (FPRegs.of_sregs (fun r _ => hr6 r) hregs5)
      exact ⟨sf, ((((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo rf).mono (by omega) (by omega),
        hregsf, Or.inl ⟨Or.inr hlo0, hpcf, hmf.trans (hm6.trans hm5_s), hx10f⟩⟩
    · have hlo_ne : s5.getReg .x6 ≠ s5.getReg .x0 := by
        rw [hx6_5v, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq hlo_lt64, BitVec.toNat_zero] at this; omega
      obtain ⟨s6, r6, hpc6, hm6, hr6⟩ := step_beq_ex (idx := 3695) (target := 3696) (by omega) hpc5 dec_3695 (Or.inr ⟨hlo_ne, rfl⟩)
      obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (idx := 3696) (addr := dlay.sb + 64) (by omega) hpc6 dec_3696
        (by rw [(hr6 .x21).trans hregs5.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64w.1 hs64w.2.1 hs64w.2.2
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (idx := 3697) (target := 983) (by omega) hpc7 dec_3697
        (pc_jal_bwd (idx := 3697) (off := 2086296) (target := 983) (by decide) (by decide) (by omega) (by omega))
      have hmem_sf : MemExcept s sf (fun a => a = dlay.sb + 64) :=
        ((MemExcept.of_mem_eq (hm6.trans hm5_s) _).trans (fun a ha hnot => hfr7 a ha hnot)).trans (MemExcept.of_mem_eq hmf _)
      exact ⟨sf, (((((hr_pre.thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo
          (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
        FPRegs.of_sregs (fun r _ => (hrf r).trans ((hr7 r).trans (hr6 r))) hregs5,
        Or.inr ⟨⟨by omega, by omega⟩, hpcf, hmem_sf, by rw [rdW_of_mem_eq hmf, hwr7, hr6 .x6, hx6_5v]⟩⟩

/-- Execute `lbl_fplll_bound` (`PC 984 → 3700..3709`): compares `i` (`x5`) against `hi = if sp = 0 then k else F[0].stop`;
jumps to `lbl_fl_done` (`1319`) if `i = hi`, or to `985` if `i < hi`. -/
private theorem run_hook_fplll_bound {regions : MemoryRegions} {k inL outL sp i hi : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {s : State}
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hi_le : i ≤ hi) (hhi_lt63 : hi < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 984))
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 i)
    (hregs : FPRegs dlay.toFPLayout s)
    (hstk : HasSDStack dlay sp frs s) :
    ∃ sf : State, GuardedRunsLe regions s sf 26 26 ∧
      sf.mem = s.mem ∧
      FPRegs dlay.toFPLayout sf ∧
      ((i = hi ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_done)) ∨
       (i < hi ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * 985))) := by
  have hsp_r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  have hhi_r := dlay.dbHdr82_ok.toRead.word (show 35 < 82 by decide)
  have hsp_lt64 : sp < 2 ^ 64 := lt_of_le_of_lt hstk.hsp_le (by decide)
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_j_ex (idx := 984) (target := 3700) (by omega) hpc dec_984
    (pc_jal_fwd (idx := 984) (off := 10864) (target := 3700) (by decide) (by omega))
  obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_addi_nat_ex (idx := 3700) (rd := .x7) (off := 0)
    (by omega) hpc1 dec_3700 ((hr1 .x5).trans hx5) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx7_2
  have hregs2 : FPRegs dlay.toFPLayout s2 :=
    FPRegs.of_sregs (fun r hr => (hr2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr1 r)) hregs
  obtain ⟨s3, r3, hpc3, hm3, hregs3, hx5_3, hr3⟩ := call_load_db dlay (idx := 3701) (by omega) hpc2 dec_3701
    (pc_jal_bwd (idx := 3701) (off := 2089976) (target := 1907) (by decide) (by decide) (by omega) (by omega)) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_ld_ex (idx := 3702) (addr := dlay.db + 192) (by omega) hpc3 dec_3702
    (by rw [hx5_3, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    hsp_r.1 hsp_r.2.1 hsp_r.2.2 (by decide)
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx6_4v : s4.getReg .x6 = BitVec.ofNat 64 sp := by rw [hx6_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hstk.hsp_w]
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr4 .x5 (by decide)).trans hx5_3
  have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 i :=
    (hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide) (by decide) (by decide)).trans hx7_2)
  have hregs4 : FPRegs dlay.toFPLayout s4 :=
    FPRegs.of_sregs (fun r hr => hr4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs3
  have hr_pre := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo (GuardedRunsLe.of_exact r4)
  -- Reach PC 3707 (`fplll_bound_cmp`) with `x7 = i`, `x6 = hi`
  have hreach : ∃ sc : State, GuardedRunsLe regions s4 sc 3 3 ∧
      sc.pc = BitVec.ofNat 64 (4096 + 4 * 3707) ∧ sc.mem = s4.mem ∧ FPRegs dlay.toFPLayout sc ∧
      sc.getReg .x7 = BitVec.ofNat 64 i ∧ sc.getReg .x6 = BitVec.ofNat 64 hi := by
    by_cases hsp0 : sp = 0
    · obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_beq_ex (idx := 3703) (target := 3706) (by omega) hpc4 dec_3703
        (Or.inl ⟨by rw [hx6_4v, hsp0, getReg_x0], pc_branch_fwd (idx := 3703) (off := 12) (target := 3706) (by decide) (by omega)⟩)
      obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_addi_nat_ex (idx := 3706) (rd := .x6) (off := 0)
        (by omega) hpca1 dec_3706 ((hra1 .x8).trans hregs4.hx8) (by decide) (by decide) (by decide)
      rw [Nat.add_zero, ← hhi_def.1 hsp0] at hx6_a2
      exact ⟨a2, ((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).mono (by omega) (by omega),
        hpca2, hma2.trans hma1,
        FPRegs.of_sregs (fun r hr => (hra2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hra1 r)) hregs4,
        (hra2 .x7 (by decide)).trans ((hra1 .x7).trans hx7_4), hx6_a2⟩
    · have hsp_ne : s4.getReg .x6 ≠ s4.getReg .x0 := by
        rw [hx6_4v, getReg_x0]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq hsp_lt64, BitVec.toNat_zero] at this; omega
      obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_beq_ex (idx := 3703) (target := 3704) (by omega) hpc4 dec_3703 (Or.inr ⟨hsp_ne, rfl⟩)
      obtain ⟨a2, ra2, hpca2, hma2, hx6_a2, hra2⟩ := step_ld_ex (idx := 3704) (addr := dlay.db + 280) (by omega) hpca1 dec_3704
        (by rw [(hra1 .x5).trans hx5_4, show (280 : BitVec 12) = BitVec.ofNat 12 280 from rfl, bv64_add_sext12_nat (by decide)])
        hhi_r.1 hhi_r.2.1 hhi_r.2.2 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hra3⟩ := step_j_ex (idx := 3705) (target := 3707) (by omega) hpca2 dec_3705
        (pc_jal_fwd (idx := 3705) (off := 8) (target := 3707) (by decide) (by omega))
      have hx6_a2v : a2.getReg .x6 = BitVec.ofNat 64 hi := by
        rw [hx6_a2, rdW_of_mem_eq (hma1.trans hm4_s), hhi_def.2 (by omega)]
        simpa [FPSlideDualLayout.frameAddr] using hstk.hstop 0 (by omega)
      exact ⟨a3, (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).mono (by omega) (by omega),
        hpca3, hma3.trans (hma2.trans hma1),
        FPRegs.of_sregs (fun r hr => (hra3 r).trans ((hra2 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hra1 r))) hregs4,
        (hra3 .x7).trans ((hra2 .x7 (by decide)).trans ((hra1 .x7).trans hx7_4)), (hra3 .x6).trans hx6_a2v⟩
  obtain ⟨sc, rc, hpcc, hmc, hregsc, hx7c, hx6c⟩ := hreach
  by_cases hlt : i < hi
  · obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_blt_ex (idx := 3707) (target := 3709) (by omega) hpcc dec_3707
      (Or.inl ⟨by rw [hx7c, hx6c]; exact (bv64_slt_of_nat_lt63_sd (by omega) hhi_lt63).mpr hlt,
        pc_branch_fwd (idx := 3707) (off := 8) (target := 3709) (by decide) (by omega)⟩)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (idx := 3709) (target := 985) (by omega) hpcb1 dec_3709
      (pc_jal_bwd (idx := 3709) (off := 2086256) (target := 985) (by decide) (by decide) (by omega) (by omega))
    exact ⟨sf, ((hr_pre.thenDo rc).thenDo ((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rf))).mono (by omega) (by omega),
      hmf.trans (hmb1.trans (hmc.trans hm4_s)),
      FPRegs.of_sregs (fun r _ => (hrf r).trans (hrb1 r)) hregsc, Or.inr ⟨hlt, hpcf⟩⟩
  · have heq : i = hi := by omega
    obtain ⟨b1, rb1, hpcb1, hmb1, hrb1⟩ := step_blt_ex (idx := 3707) (target := 3708) (by omega) hpcc dec_3707
      (Or.inr ⟨by rw [hx7c, hx6c]; intro h; have := (bv64_slt_of_nat_lt63_sd (by omega) hhi_lt63).mp h; omega, rfl⟩)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (idx := 3708) (target := 1319) (by omega) hpcb1 dec_3708
      (pc_jal_bwd (idx := 3708) (off := 2087596) (target := 1319) (by decide) (by decide) (by omega) (by omega))
    exact ⟨sf, ((hr_pre.thenDo rc).thenDo ((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rf))).mono (by omega) (by omega),
      hmf.trans (hmb1.trans (hmc.trans hm4_s)),
      FPRegs.of_sregs (fun r _ => (hrf r).trans (hrb1 r)) hregsc, Or.inl ⟨heq, hpcf⟩⟩

/-- Execute `lbl_fplll_lov_chk` (`PC 1165 → 3710..3718`):
if `0 < sp ∧ i = F[0].base`, skips Lovasz and jumps to `lbl_fl_pass` (`1288`);
otherwise sets `x5 := i` and jumps to `1166`. -/
private theorem run_hook_fplll_lov_chk {regions : MemoryRegions} {k inL outL sp i lo : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) {frs : Fin 5 → SDBoundaries} {s : State}
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hi1 : 1 ≤ i) (hi_lt63 : i < 2 ^ 63)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1165))
    (hregs : FPRegs dlay.toFPLayout s)
    (h64 : rdW s (dlay.sb + 64) = BitVec.ofNat 64 i)
    (hstk : HasSDStack dlay sp frs s) :
    ∃ sf : State, GuardedRunsLe regions s sf 26 26 ∧
      sf.mem = s.mem ∧
      FPRegs dlay.toFPLayout sf ∧
      ((0 < sp ∧ i = lo ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass)) ∨
       (i ≠ lo ∧ sf.pc = BitVec.ofNat 64 (4096 + 4 * 1166) ∧ sf.getReg .x5 = BitVec.ofNat 64 i)) := by
  have hsp_r := dlay.dbHdr82_ok.toRead.word (show 24 < 82 by decide)
  have hlo_r := dlay.dbHdr82_ok.toRead.word (show 34 < 82 by decide)
  have hs64r := dlay.hdr_ok.toRead.word (show 8 < 32 by decide)
  have hsp_lt64 : sp < 2 ^ 64 := lt_of_le_of_lt hstk.hsp_le (by decide)
  obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_j_ex (idx := 1165) (target := 3710) (by omega) hpc dec_1165
    (pc_jal_fwd (idx := 1165) (off := 10180) (target := 3710) (by decide) (by omega))
  obtain ⟨s2, r2, hpc2, hm2, hregs2, hx5_2, _⟩ := call_load_db dlay (idx := 3710) (by omega) hpc1 dec_3710
    (pc_jal_bwd (idx := 3710) (off := 2089940) (target := 1907) (by decide) (by decide) (by omega) (by omega))
    (FPRegs.of_sregs (fun r _ => hr1 r) hregs)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 3711) (addr := dlay.db + 192) (by omega) hpc2 dec_3711
    (by rw [hx5_2, show (192 : BitVec 12) = BitVec.ofNat 12 192 from rfl, bv64_add_sext12_nat (by decide)])
    hsp_r.1 hsp_r.2.1 hsp_r.2.2 (by decide)
  have hregs3 : FPRegs dlay.toFPLayout s3 :=
    FPRegs.of_sregs (fun r hr => hr3 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs2
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (idx := 3712) (addr := dlay.sb + 64) (by omega) hpc3 dec_3712
    (by rw [hregs3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 dlay.db := (hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2)
  have hx6_4 : s4.getReg .x6 = BitVec.ofNat 64 sp := by
    rw [hr4 .x6 (by decide), hx6_3, rdW_of_mem_eq (hm2.trans hm1), hstk.hsp_w]
  have hx7_4v : s4.getReg .x7 = BitVec.ofNat 64 i := by
    rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), h64]
  have hregs4 : FPRegs dlay.toFPLayout s4 :=
    FPRegs.of_sregs (fun r hr => hr4 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs3
  have hr_pre := (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  have hnorm : ∀ (sn : State), sn.pc = BitVec.ofNat 64 (4096 + 4 * 3717) → FPRegs dlay.toFPLayout sn →
      sn.getReg .x7 = BitVec.ofNat 64 i →
      ∃ sf : State, GuardedRunsLe regions sn sf 2 2 ∧ sn.mem = sf.mem ∧ FPRegs dlay.toFPLayout sf ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 1166) ∧ sf.getReg .x5 = BitVec.ofNat 64 i := by
    intro sn hpcn hregsn hx7n
    obtain ⟨n1, rn1, hpcn1, hmn1, hx5n1, hrn1⟩ := step_addi_nat_ex (idx := 3717) (rd := .x5) (off := 0)
      (by omega) hpcn dec_3717 hx7n (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx5n1
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (idx := 3718) (target := 1166) (by omega) hpcn1 dec_3718
      (pc_jal_bwd (idx := 3718) (off := 2086944) (target := 1166) (by decide) (by decide) (by omega) (by omega))
    exact ⟨sf, ((GuardedRunsLe.of_exact rn1).thenDo (GuardedRunsLe.of_exact rf)).mono (by omega) (by omega),
      (hmf.trans hmn1).symm,
      FPRegs.of_sregs (fun r hr => (hrf r).trans (hrn1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide))) hregsn,
      hpcf, (hrf .x5).trans hx5n1⟩
  by_cases hsp0 : sp = 0
  · have hne_lo : i ≠ lo := by have := hlo_def.1 hsp0; omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 3713) (target := 3717) (by omega) hpc4 dec_3713
      (Or.inl ⟨by rw [hx6_4, hsp0, getReg_x0], pc_branch_fwd (idx := 3713) (off := 16) (target := 3717) (by decide) (by omega)⟩)
    obtain ⟨sf, rf, hmf, hregsf, hpcf, hx5f⟩ := hnorm s5 hpc5 (FPRegs.of_sregs (fun r _ => hr5 r) hregs4) ((hr5 .x7).trans hx7_4v)
    exact ⟨sf, ((hr_pre.thenDo (GuardedRunsLe.of_exact r5)).thenDo rf).mono (by omega) (by omega),
      hmf.symm.trans (hm5.trans hm4_s), hregsf, Or.inr ⟨hne_lo, hpcf, hx5f⟩⟩
  · have hsp_ne : s4.getReg .x6 ≠ s4.getReg .x0 := by
      rw [hx6_4, getReg_x0]; intro h; have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq hsp_lt64, BitVec.toNat_zero] at this; omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_beq_ex (idx := 3713) (target := 3714) (by omega) hpc4 dec_3713 (Or.inr ⟨hsp_ne, rfl⟩)
    obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ := step_ld_ex (idx := 3714) (addr := dlay.db + 272) (by omega) hpc5 dec_3714
      (by rw [(hr5 .x5).trans hx5_4, show (272 : BitVec 12) = BitVec.ofNat 12 272 from rfl, bv64_add_sext12_nat (by decide)])
      hlo_r.1 hlo_r.2.1 hlo_r.2.2 (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans hm4_s)
    have hx6_6v : s6.getReg .x6 = BitVec.ofNat 64 lo := by
      rw [hx6_6, rdW_of_mem_eq (hm5.trans hm4_s), hlo_def.2 (by omega)]
      simpa [FPSlideDualLayout.frameAddr] using hstk.hbase 0 (by omega)
    have hx7_6 : s6.getReg .x7 = BitVec.ofNat 64 i := (hr6 .x7 (by decide)).trans ((hr5 .x7).trans hx7_4v)
    have hregs6 : FPRegs dlay.toFPLayout s6 :=
      FPRegs.of_sregs (fun r hr => (hr6 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (hr5 r)) hregs4
    have hlo_lt64 : lo < 2 ^ 64 := by rw [hlo_def.2 (by omega)]; exact lt_trans (frs 0).h_lt.1 (by decide)
    by_cases hilo : i = lo
    · obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 3715) (target := 3716) (by omega) hpc6 dec_3715
        (Or.inr ⟨by rw [hx7_6, hx6_6v, hilo], rfl⟩)
      obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (idx := 3716) (target := 1288) (by omega) hpc7 dec_3716
        (pc_jal_bwd (idx := 3716) (off := 2087440) (target := 1288) (by decide) (by decide) (by omega) (by omega))
      exact ⟨sf, (((((hr_pre.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
          (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact rf))).mono (by omega) (by omega),
        hmf.trans (hm7.trans hm6_s), FPRegs.of_sregs (fun r _ => (hrf r).trans (hr7 r)) hregs6,
        Or.inl ⟨by omega, hilo, hpcf⟩⟩
    · have hne_bv : s6.getReg .x7 ≠ s6.getReg .x6 := by
        rw [hx7_6, hx6_6v]; intro h; have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq hlo_lt64] at this; exact hilo this
      obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_bne_ex (idx := 3715) (target := 3717) (by omega) hpc6 dec_3715
        (Or.inl ⟨hne_bv, pc_branch_fwd (idx := 3715) (off := 8) (target := 3717) (by decide) (by omega)⟩)
      obtain ⟨sf, rf, hmf, hregsf, hpcf, hx5f⟩ := hnorm s7 hpc7 (FPRegs.of_sregs (fun r _ => hr7 r) hregs6) ((hr7 .x7).trans hx7_6)
      exact ⟨sf, ((((hr_pre.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
          (GuardedRunsLe.of_exact r7)).thenDo rf).mono (by omega) (by omega),
        hmf.symm.trans (hm7.trans hm6_s), hregsf, Or.inr ⟨hilo, hpcf, hx5f⟩⟩

-- =====================================================================
-- 3. Verified `fl_lovasz` (`1162..1253` -> `1254` [swap] or `1288` [pass])
-- =====================================================================

private abbrev FPLovPostCholMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

private theorem not_fpLovPostCholMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat} (hoff : off = 64) :
    ¬FPLovPostCholMod lay (lay.sb + off) := by
  intro h; subst hoff
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_dAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPLovPostCholMod lay (lay.dAddr j + 8 * t) := by
  intro h
  have hlo : lay.dBase ≤ lay.dAddr j + 8 * t := by simp only [FPLayout.dAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_rAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPLovPostCholMod lay (lay.rAddr j + 8 * t) := by
  intro h
  have hlo : lay.rBase ≤ lay.rAddr j + 8 * t := by simp only [FPLayout.rAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_muRowAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {j t : Nat} :
    ¬FPLovPostCholMod lay (lay.muRowAddr j + 8 * t) := by
  intro h
  have hlo : lay.muRowBase ≤ lay.muRowAddr j + 8 * t := by simp only [FPLayout.muRowAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase,
    FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

/-- Full verified `fl_lovasz` (`1162..1253`, with `lbl_fplll_lov_chk` hook at `PC 1165`):
runs reduced Cholesky (`mode = 1`); if `0 < sp ∧ i = lo`, skips Lovasz and jumps to `fl_pass` (`1288`);
otherwise evaluates the fixed-point Lovasz inequality and branches to `1254` (swap) or `1288` (`fl_pass`). -/
theorem run_fl_lovasz_gap {regions : MemoryRegions} {k inL outL sp lo : Nat} {Cg : ℚ}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {frs : Fin 5 → SDBoundaries} {s : State} {i : Nat}
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInvGap B MU D lo Cg i FP_P p.alpha)
    (hgap_at_lo : 0 < sp → i = lo → gsSqQ B (i - 1) (by omega) ≤ Cg * p.alpha * gsSqQ B i hi)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d))
    (hregs : FPRegs dlay.toFPLayout s)
    (hstk : HasSDStack dlay sp frs s)
    (h64 : rdW s (dlay.sb + 64) = BitVec.ofNat 64 i)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (dlay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (dlay.muAddr a b) FP_L_MU = MU a b) :
    let lay := dlay.toFPLayout
    ∃ sf : State, GuardedRunsLe regions s sf (cyLov k) (cyLov k) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLovMod lay) ∧
      getS sf (lay.rAddr i) FP_L_W = fpCholR B MU D i FP_P hi i ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 1254) ∧ i ≠ lo ∧
          gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
            ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega)) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass) ∧
          (i ≠ lo → gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi ∧
            (1 / p.alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B (i - 1) (by omega) ≤
              gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega)) ∧
          (i = lo → gsSqQ B (i - 1) (by omega) ≤ Cg * p.alpha * gsSqQ B i hi) ∧
          |((fpCholR B MU D i FP_P hi i : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
            gapFac lo i Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi ∧
          (∀ t (ht : t < i),
            |((fpCholMU B MU D i FP_P hi t : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)| ≤
              gapFac lo t Cg * 152 * ((163 / 50 : ℚ) ^ t / (2 : ℚ) ^ FP_P)))) := by
  intro lay
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
  have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
  have hslot14_ok : BufOk regions (lay.slot 14) FP_L_W true := by simpa using lay.slot_ok (idx := 14) (w := 1) (by decide)
  have hslot15_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
  have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
  have hslot18_ok : BufOk regions (lay.slot 18) (2 * FP_L_W) true := lay.slot_ok (idx := 18) (w := 2) (by decide)
  have hslot16_sh_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
    (hslot16_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
  have hfit := p.chol_red_fits_gap hkN hi inv hrows hmu_i
  have harith := lovasz_arith_bounds_gap p hkN hi1 hi inv hrows hmu_i
  let R_i : Int := fpCholR B MU D i FP_P hi i
  let MU_im1 : Int := fpCholMU B MU D i FP_P hi (i - 1)
  let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
  let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
  -- 1162..1164: mode := 1; JAL fp_chol_row
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (idx := 1162) (rd := .x5) (rd_nat := 1)
    (by omega) hpc dec_1162 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1163) (addr := lay.sb + 88) (by omega) hpc1 dec_1163
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs88w.1 hs88w.2.1 hs88w.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 1164) (target := 850) (rd := .x1) (by omega) hpc2 dec_1164
    (pc_jal_bwd (idx := 1164) (off := 2095896) (target := 850) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r hne.2).trans ((hr2 r).trans (hr1 r hne.1))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 88) :=
    ((MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)).trans (MemExcept.of_mem_eq hm3 _)
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hR4, hMUr4⟩ :=
    run_fp_chol_row lay B MU D hi (Or.inr rfl) (by omega)
      (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (p.entry_abs_le hrows) (p.gram_sum_fit_k hkN) (p.gram_shift_fit_k hkN)
      hfit.1 hfit.2.1 hfit.2.2.1 hfit.2.2.2.1 hfit.2.2.2.2.1 hpc3 hx1_3 hregs3
      (by rw [hmem3 (lay.sb + 64) (by omega) (by omega), h64])
      (by rw [rdW_of_mem_eq hm3 _, hwr2, hx5_1])
      (fun r c hr hc => by rw [hmem3.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r c hr hc)
      (fun a ha => by rw [hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hD_mem a ha)
      (fun a b ha hb => by rw [hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem a b ha hb)
  have h64_4 : rdW s4 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem4 (lay.sb + 64) (by omega) (fun h => not_fpLovMod_hdr lay (Or.inr (Or.inl rfl)) (Or.inr (Or.inl h))),
        hmem3 (lay.sb + 64) (by omega) (by omega), h64]
  have hD_im1_4 : getS s4 (lay.dAddr (i - 1)) FP_L_W = D (i - 1) := by
    rw [hmem4.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => not_fpLovMod_dAddr lay (by omega) hw (Or.inr (Or.inl h))),
        hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        hD_mem (i - 1) (by omega)]
  have hmem4_s : MemExcept s s4 (FPLovMod lay) :=
    (hmem3.mono fun _ h => Or.inl h).trans (hmem4.mono fun _ h => Or.inr (Or.inl h))
  have hstk4 : HasSDStack dlay sp frs s4 :=
    hasSDStack_of_fpllpLoopMod hstk (hmem4_s.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h)
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3) |>.thenDo r4
  -- 1165: lbl_fplll_lov_chk hook (`3710..3718`): skip Lovasz if `0 < sp ∧ i = lo`, else `x5 := i, pc := 1166`
  obtain ⟨m1, rm1, hmm1, hregs_m1, hchk⟩ := run_hook_fplll_lov_chk dlay hlo_def hi1 (by have := p.hN_lt; omega) hpc4 hregs4 h64_4 hstk4
  by_cases hskip : 0 < sp ∧ i = lo
  · -- Skipped Lovasz at boundary `i = lo > 0`: immediately jump to `fl_pass` (1288)
    obtain ⟨hsp_pos, hilo⟩ := hskip
    have hpc_skip : m1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass) := by
      rcases hchk with ⟨_, _, hpc⟩ | ⟨hne, _, _⟩
      · exact hpc
      · exact absurd hilo hne
    have hgap_i : gsSqQ B (i - 1) (by omega) ≤ Cg * p.alpha * gsSqQ B i hi := hgap_at_lo hsp_pos hilo
    have hRi_err_lo : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
        gapFac lo i Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi := by
      subst hilo
      exact fp_diag_err_at_gap hi1 hi (by linarith [inv.halpha_ge]) (hfit.2.2.2.2.2.2 hi1) hgap_i
    exact ⟨m1, (hr_pre.thenDo rm1).mono (by unfold cyLov; omega) (by unfold cyLov; omega),
      hregs_m1, hmem4_s.trans (MemExcept.of_mem_eq hmm1 _),
      by rw [getS_of_mem_eq hmm1 _ _, hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmm1 _ _, hMUr4 t ht],
      Or.inr ⟨hpc_skip, fun hne => absurd hilo hne, fun _ => hgap_i, hRi_err_lo,
        fun t ht => (hfit.2.2.2.2.2.1 t ht).2⟩⟩
  obtain ⟨hne_lo, hpcm1, hx5_m1⟩ : i ≠ lo ∧ m1.pc = BitVec.ofNat 64 (4096 + 4 * 1166) ∧ m1.getReg .x5 = BitVec.ofNat 64 i := by
    rcases hchk with ⟨h1, h2, _⟩ | h2
    · exact absurd ⟨h1, h2⟩ hskip
    · exact h2
  -- Normal Lovasz check (`i ≠ lo`): 1166..1174: bi_mul_s(slot 16, muRowAddr (i - 1), muRowAddr (i - 1), FP_L_W)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_addi_neg1_ex (idx := 1166) (rd := .x5)
    (by omega) hpcm1 dec_1166 hx5_m1 (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_mul_nat_ex (idx := 1167) (rd := .x5)
    (by omega) hpcm2 dec_1167 hx5_m2 ((hrm2 .x18 (by decide)).trans hregs_m1.hx18) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_add_nat_ex (idx := 1168) (rd := .x11)
    (by omega) hpcm3 dec_1168 ((hrm3 .x25 (by decide)).trans ((hrm2 .x25 (by decide)).trans hregs_m1.hx25)) hx5_m3 (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_addi_nat_ex (idx := 1169) (rd := .x12) (off := 0)
    (by omega) hpcm4 dec_1169 hx11_m4 (by decide) (by decide) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx10_m6, hrm6⟩ := step_li_nat_ex (idx := 1170) (rd := .x10) (rd_nat := 16)
    (by omega) hpcm5 dec_1170 (by decide) (by decide) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx10_m7, hrm7⟩ := step_mul_nat_ex (idx := 1171) (rd := .x10)
    (by omega) hpcm6 dec_1171 hx10_m6
    ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans hregs_m1.hx18))))) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_add_nat_ex (idx := 1172) (rd := .x10)
    (by omega) hpcm7 dec_1172
    ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans hregs_m1.hx22)))))) hx10_m7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx13_m9, hrm9⟩ := step_addi_nat_ex (idx := 1173) (rd := .x13) (off := 0)
    (by omega) hpcm8 dec_1173
    ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans hregs_m1.hx9)))))))
    (by decide) (by decide) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx1_m10, hrm10⟩ := step_jal_ex (regions := regions) (s := m9)
    (idx := 1174) (target := 269) (rd := .x1) (by omega) hpcm9 dec_1174
    (pc_jal_bwd (idx := 1174) (off := 2093532) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm_m10_4 : m10.mem = s4.mem :=
    hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))
  have hregs_m10 : FPRegs lay m10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrm10 r hne.2.2.2.2.2).trans ((hrm9 r hne.2.2.2.2.1).trans ((hrm8 r hne.2.1).trans
        ((hrm7 r hne.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.2.2.1).trans
          ((hrm4 r hne.2.2.1).trans ((hrm3 r hne.1).trans (hrm2 r hne.1))))))))) hregs_m1
  have hmur_im1_ok := (lay.muRowAddr_ok (by omega : i - 1 < k)).toRead
  have hmur_ge : lay.muRowBase ≤ lay.muRowAddr (i - 1) := by simp only [FPLayout.muRowAddr]; omega
  obtain ⟨m11, rm11, hpcm11, hreg_m11, hmem_m11, hmul_m11⟩ := run_bi_mul_s (regions := regions) (s := m10)
    (dst := lay.slot 16) (pa := lay.muRowAddr (i - 1)) (pb := lay.muRowAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1175)
    hslot16_ok hmur_im1_ok hmur_im1_ok hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hmur_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hmur_ge ⊢; omega))
    hpcm10 hx1_m10
    ((hrm10 .x10 (by decide)).trans ((hrm9 .x10 (by decide)).trans hx10_m8))
    ((hrm10 .x11 (by decide)).trans ((hrm9 .x11 (by decide)).trans ((hrm8 .x11 (by decide)).trans ((hrm7 .x11 (by decide)).trans ((hrm6 .x11 (by decide)).trans ((hrm5 .x11 (by decide)).trans hx11_m4))))))
    (((hrm10 .x12 (by decide)).trans ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans ((hrm7 .x12 (by decide)).trans ((hrm6 .x12 (by decide)).trans hx12_m5))))) |>.trans (by simp [lay, FPLayout.muRowAddr]))
    ((hrm10 .x13 (by decide)).trans (by simpa using hx13_m9))
    hregs_m10.hx18 hregs_m10.hx21 hregs_m10.hx22
  have hregs_m11 : FPRegs lay m11 := FPRegs.of_calleeSaved hreg_m11 hregs_m10
  have hmem_m11_4 : MemExcept s4 m11 (FPLovPostCholMod lay) :=
    (MemExcept.of_mem_eq hm_m10_4 _).trans (hmem_m11.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hsq_m11 : getS m11 (lay.slot 16) (2 * FP_L_W) = MU_im1 * MU_im1 := by
    rw [hmul_m11, getS_of_mem_eq hm_m10_4 _ _, hMUr4 (i - 1) (by omega)]
  -- 1175..1184: bi_copy(slot 14, slot 16 + 8 * FP_P_WORDS, FP_L_W) -> slot 14 = t1
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_li_nat_ex (idx := 1175) (rd := .x10) (rd_nat := 14)
    (by omega) hpcm11 dec_1175 (by decide) (by decide) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_mul_nat_ex (idx := 1176) (rd := .x10)
    (by omega) hpcc1 dec_1176 hx10_c1 ((hrc1 .x18 (by decide)).trans hregs_m11.hx18) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_add_nat_ex (idx := 1177) (rd := .x10)
    (by omega) hpcc2 dec_1177 ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22)) hx10_c2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx6_c4, hrc4⟩ := step_li_nat_ex (idx := 1178) (rd := .x6) (rd_nat := 16)
    (by omega) hpcc3 dec_1178 (by decide) (by decide) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx6_c5, hrc5⟩ := step_mul_nat_ex (idx := 1179) (rd := .x6)
    (by omega) hpcc4 dec_1179 hx6_c4
    ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hregs_m11.hx18)))) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx6_c6, hrc6⟩ := step_add_nat_ex (idx := 1180) (rd := .x6)
    (by omega) hpcc5 dec_1180
    ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22))))) hx6_c5 (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx7_c7, hrc7⟩ := step_li_nat_ex (idx := 1181) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpcc6 dec_1181 (by decide) (by decide) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_add_nat_ex (idx := 1182) (rd := .x11)
    (by omega) hpcc7 dec_1182 ((hrc7 .x6 (by decide)).trans hx6_c6) hx7_c7 (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_addi_nat_ex (idx := 1183) (rd := .x12) (off := 0)
    (by omega) hpcc8 dec_1183
    ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hregs_m11.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9)
    (idx := 1184) (target := 99) (rd := .x1) (by omega) hpcc9 dec_1184
    (pc_jal_bwd (idx := 1184) (off := 2092812) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmc10_m11 : c10.mem = m11.mem :=
    hmc10.trans (hmc9.trans (hmc8.trans (hmc7.trans (hmc6.trans (hmc5.trans (hmc4.trans (hmc3.trans (hmc2.trans hmc1))))))))
  have hregs_c10 : FPRegs lay c10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrc10 r hne.2.2.2.2.2).trans ((hrc9 r hne.2.2.2.2.1).trans ((hrc8 r hne.2.2.2.1).trans
        ((hrc7 r hne.2.1).trans ((hrc6 r hne.1).trans ((hrc5 r hne.1).trans
          ((hrc4 r hne.1).trans ((hrc3 r hne.2.2.1).trans ((hrc2 r hne.2.2.1).trans (hrc1 r hne.2.2.1)))))))))) hregs_m11
  obtain ⟨c11, rc11, hpcc11, hreg_c11, hmem_c11, hcp_c11⟩ := run_bi_copy (regions := regions) (s := c10)
    (dst := lay.slot 14) (src := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 1185)
    hslot14_ok hslot16_sh_ok (Or.inr (Or.inl (by simp only [FPLayout.slot]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpcc10 hx1_c10
    ((hrc10 .x10 (by decide)).trans ((hrc9 .x10 (by decide)).trans ((hrc8 .x10 (by decide)).trans ((hrc7 .x10 (by decide)).trans ((hrc6 .x10 (by decide)).trans ((hrc5 .x10 (by decide)).trans ((hrc4 .x10 (by decide)).trans hx10_c3)))))))
    ((hrc10 .x11 (by decide)).trans ((hrc9 .x11 (by decide)).trans hx11_c8))
    ((hrc10 .x12 (by decide)).trans (by simpa using hx12_c9))
  have hregs_c11 : FPRegs lay c11 := FPRegs.of_leaf hreg_c11 hregs_c10
  have hmem_c11_4 : MemExcept s4 c11 (FPLovPostCholMod lay) :=
    (hmem_m11_4.trans (MemExcept.of_mem_eq hmc10_m11 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_c11).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  have ht1_c11 : getS c11 (lay.slot 14) FP_L_W = t1 := by
    have hfl := getS_floor_div_pow2_eq (s := c10) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
    rw [getS_of_mem_eq hmc10_m11 (lay.slot 16) (2 * FP_L_W), hsq_m11, ← p.hP_eq] at hfl
    have htr := getS_trunc_eq (s := c10) (s' := c10) (dst := lay.slot 16 + 8 * FP_P_WORDS)
      (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
      hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact harith.1.1) (by rw [hfl]; exact harith.1.2)
    rw [hcp_c11.2, htr, hfl]
  -- 1185..1196: bi_mul_s(slot 16, slot 14, dAddr (i - 1), FP_L_W) -> slot 16 = t1 * D (i - 1)
  have h64_c11 : rdW c11 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_c11_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay rfl), h64_4]
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := c11)
    (idx := 1185) (addr := lay.sb + 64) (by omega) hpcc11 dec_1185
    (by rw [hregs_c11.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_addi_neg1_ex (idx := 1186) (rd := .x5)
    (by omega) hpcd1 dec_1186 (hx5_d1.trans h64_c11) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx5_d3, hrd3⟩ := step_mul_nat_ex (idx := 1187) (rd := .x5)
    (by omega) hpcd2 dec_1187 hx5_d2 ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx12_d4, hrd4⟩ := step_add_nat_ex (idx := 1188) (rd := .x12)
    (by omega) hpcd3 dec_1188 ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hregs_c11.hx23))) hx5_d3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_li_nat_ex (idx := 1189) (rd := .x10) (rd_nat := 16)
    (by omega) hpcd4 dec_1189 (by decide) (by decide) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx10_d6, hrd6⟩ := step_mul_nat_ex (idx := 1190) (rd := .x10)
    (by omega) hpcd5 dec_1190 hx10_d5
    ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18))))) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx10_d7, hrd7⟩ := step_add_nat_ex (idx := 1191) (rd := .x10)
    (by omega) hpcd6 dec_1191
    ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22)))))) hx10_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx11_d8, hrd8⟩ := step_li_nat_ex (idx := 1192) (rd := .x11) (rd_nat := 14)
    (by omega) hpcd7 dec_1192 (by decide) (by decide) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx11_d9, hrd9⟩ := step_mul_nat_ex (idx := 1193) (rd := .x11)
    (by omega) hpcd8 dec_1193 hx11_d8
    ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)))))))) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx11_d10, hrd10⟩ := step_add_nat_ex (idx := 1194) (rd := .x11)
    (by omega) hpcd9 dec_1194
    ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22))))))))) hx11_d9 (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx13_d11, hrd11⟩ := step_addi_nat_ex (idx := 1195) (rd := .x13) (off := 0)
    (by omega) hpcd10 dec_1195
    ((hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans hregs_c11.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (s := d11)
    (idx := 1196) (target := 269) (rd := .x1) (by omega) hpcd11 dec_1196
    (pc_jal_bwd (idx := 1196) (off := 2093444) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmd12_c11 : d12.mem = c11.mem :=
    hmd12.trans (hmd11.trans (hmd10.trans (hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans hmd1))))))))))
  have hregs_d12 : FPRegs lay d12 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrd12 r hne.2.2.2.2.2).trans ((hrd11 r hne.2.2.2.2.1).trans ((hrd10 r hne.2.2.1).trans
        ((hrd9 r hne.2.2.1).trans ((hrd8 r hne.2.2.1).trans ((hrd7 r hne.2.1).trans
          ((hrd6 r hne.2.1).trans ((hrd5 r hne.2.1).trans ((hrd4 r hne.2.2.2.1).trans
            ((hrd3 r hne.1).trans ((hrd2 r hne.1).trans (hrd1 r hne.1)))))))))))) hregs_c11
  have hdim1_ok := (lay.dAddr_ok (by omega : i - 1 < k)).toRead
  have hdim1_ge : lay.dBase ≤ lay.dAddr (i - 1) := by simp only [FPLayout.dAddr]; omega
  obtain ⟨d13, rd13, hpcd13, hreg_d13, hmem_d13, hmul_d13⟩ := run_bi_mul_s (regions := regions) (s := d12)
    (dst := lay.slot 16) (pa := lay.slot 14) (pb := lay.dAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1197)
    hslot16_ok hslot14_ok.toRead hdim1_ok hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hdim1_ge ⊢; omega))
    hpcd12 hx1_d12
    ((hrd12 .x10 (by decide)).trans ((hrd11 .x10 (by decide)).trans ((hrd10 .x10 (by decide)).trans ((hrd9 .x10 (by decide)).trans ((hrd8 .x10 (by decide)).trans hx10_d7)))))
    ((hrd12 .x11 (by decide)).trans ((hrd11 .x11 (by decide)).trans hx11_d10))
    ((hrd12 .x12 (by decide)).trans ((hrd11 .x12 (by decide)).trans ((hrd10 .x12 (by decide)).trans ((hrd9 .x12 (by decide)).trans ((hrd8 .x12 (by decide)).trans ((hrd7 .x12 (by decide)).trans ((hrd6 .x12 (by decide)).trans ((hrd5 .x12 (by decide)).trans hx12_d4))))))))
    ((hrd12 .x13 (by decide)).trans (by simpa using hx13_d11))
    hregs_d12.hx18 hregs_d12.hx21 hregs_d12.hx22
  have hregs_d13 : FPRegs lay d13 := FPRegs.of_calleeSaved hreg_d13 hregs_d12
  have hmem_d13_4 : MemExcept s4 d13 (FPLovPostCholMod lay) :=
    (hmem_c11_4.trans (MemExcept.of_mem_eq hmd12_c11 _)).trans (hmem_d13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hprod_d13 : getS d13 (lay.slot 16) (2 * FP_L_W) = t1 * D (i - 1) := by
    rw [hmul_d13, getS_of_mem_eq hmd12_c11 _ _, ht1_c11, getS_of_mem_eq hmd12_c11 _ _,
        hmem_c11_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_dAddr lay), hD_im1_4]
  -- 1197..1209: bi_add(slot 15, rAddr i, slot 16 + 8 * FP_P_WORDS, FP_L_W) -> slot 15 = R_i + mu2_d
  have h64_d13 : rdW d13 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_d13_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay rfl), h64_4]
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := d13)
    (idx := 1197) (addr := lay.sb + 64) (by omega) hpcd13 dec_1197
    (by rw [hregs_d13.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_mul_nat_ex (idx := 1198) (rd := .x5)
    (by omega) hpce1 dec_1198 (hx5_e1.trans h64_d13) ((hre1 .x18 (by decide)).trans hregs_d13.hx18) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx11_e3, hre3⟩ := step_add_nat_ex (idx := 1199) (rd := .x11)
    (by omega) hpce2 dec_1199 ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans hregs_d13.hx24)) hx5_e2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx6_e4, hre4⟩ := step_li_nat_ex (idx := 1200) (rd := .x6) (rd_nat := 16)
    (by omega) hpce3 dec_1200 (by decide) (by decide) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_mul_nat_ex (idx := 1201) (rd := .x6)
    (by omega) hpce4 dec_1201 hx6_e4
    ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18)))) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_e6, hre6⟩ := step_add_nat_ex (idx := 1202) (rd := .x6)
    (by omega) hpce5 dec_1202
    ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22))))) hx6_e5 (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx7_e7, hre7⟩ := step_li_nat_ex (idx := 1203) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpce6 dec_1203 (by decide) (by decide) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx12_e8, hre8⟩ := step_add_nat_ex (idx := 1204) (rd := .x12)
    (by omega) hpce7 dec_1204 ((hre7 .x6 (by decide)).trans hx6_e6) hx7_e7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx10_e9, hre9⟩ := step_li_nat_ex (idx := 1205) (rd := .x10) (rd_nat := 15)
    (by omega) hpce8 dec_1205 (by decide) (by decide) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx10_e10, hre10⟩ := step_mul_nat_ex (idx := 1206) (rd := .x10)
    (by omega) hpce9 dec_1206 hx10_e9
    ((hre9 .x18 (by decide)).trans ((hre8 .x18 (by decide)).trans ((hre7 .x18 (by decide)).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18))))))))) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx10_e11, hre11⟩ := step_add_nat_ex (idx := 1207) (rd := .x10)
    (by omega) hpce10 dec_1207
    ((hre10 .x22 (by decide)).trans ((hre9 .x22 (by decide)).trans ((hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22)))))))))) hx10_e10 (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx13_e12, hre12⟩ := step_addi_nat_ex (idx := 1208) (rd := .x13) (off := 0)
    (by omega) hpce11 dec_1208
    ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hregs_d13.hx9)))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx1_e13, hre13⟩ := step_jal_ex (regions := regions) (s := e12)
    (idx := 1209) (target := 133) (rd := .x1) (by omega) hpce12 dec_1209
    (pc_jal_bwd (idx := 1209) (off := 2092848) (target := 133) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hme13_d13 : e13.mem = d13.mem :=
    hme13.trans (hme12.trans (hme11.trans (hme10.trans (hme9.trans (hme8.trans (hme7.trans (hme6.trans (hme5.trans (hme4.trans (hme3.trans (hme2.trans hme1)))))))))))
  have hregs_e13 : FPRegs lay e13 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hre13 r hne.2.2.2.2.2.2.2).trans ((hre12 r hne.2.2.2.2.2.2.1).trans ((hre11 r hne.2.2.2.1).trans
        ((hre10 r hne.2.2.2.1).trans ((hre9 r hne.2.2.2.1).trans ((hre8 r hne.2.2.2.2.2.1).trans
          ((hre7 r hne.2.2.1).trans ((hre6 r hne.2.1).trans ((hre5 r hne.2.1).trans
            ((hre4 r hne.2.1).trans ((hre3 r hne.2.2.2.2.1).trans ((hre2 r hne.1).trans (hre1 r hne.1))))))))))))) hregs_d13
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hri_ge : lay.rBase ≤ lay.rAddr i := by simp only [FPLayout.rAddr]; omega
  obtain ⟨e14, re14, hpce14, hreg_e14, hmem_e14, hadd_e14⟩ := run_bi_add (regions := regions) (s := e13)
    (dst := lay.slot 15) (pa := lay.rAddr i) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 1210)
    hslot15_ok hri_ok hslot16_sh_ok
    (Or.inr (Or.inl (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hri_ge ⊢; omega)))
    (Or.inr (Or.inl (by simp only [FPLayout.slot]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpce13 hx1_e13
    ((hre13 .x10 (by decide)).trans ((hre12 .x10 (by decide)).trans hx10_e11))
    ((hre13 .x11 (by decide)).trans ((hre12 .x11 (by decide)).trans ((hre11 .x11 (by decide)).trans ((hre10 .x11 (by decide)).trans ((hre9 .x11 (by decide)).trans ((hre8 .x11 (by decide)).trans ((hre7 .x11 (by decide)).trans ((hre6 .x11 (by decide)).trans ((hre5 .x11 (by decide)).trans ((hre4 .x11 (by decide)).trans hx11_e3))))))))))
    ((hre13 .x12 (by decide)).trans ((hre12 .x12 (by decide)).trans ((hre11 .x12 (by decide)).trans ((hre10 .x12 (by decide)).trans ((hre9 .x12 (by decide)).trans hx12_e8)))))
    ((hre13 .x13 (by decide)).trans (by simpa using hx13_e12))
  have hregs_e14 : FPRegs lay e14 := FPRegs.of_leaf hreg_e14 hregs_e13
  have hmem_e14_4 : MemExcept s4 e14 (FPLovPostCholMod lay) :=
    (hmem_d13_4.trans (MemExcept.of_mem_eq hme13_d13 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_e14).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  have hsf_e14 : getS e14 (lay.slot 15) FP_L_W = R_i + mu2_d := by
    have hri_e13 : getS e13 (lay.rAddr i) FP_L_W = R_i := by
      rw [getS_of_mem_eq hme13_d13 _ _, hmem_d13_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay),
          hR4 i (by omega)]
    have hmu2_e13 : getS e13 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W = mu2_d := by
      have hfl := getS_floor_div_pow2_eq (s := e13) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
      rw [getS_of_mem_eq hme13_d13 (lay.slot 16) (2 * FP_L_W), hprod_d13, ← p.hP_eq] at hfl
      have htr := getS_trunc_eq (s := e13) (s' := e13) (dst := lay.slot 16 + 8 * FP_P_WORDS)
        (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
        hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact harith.2.1.1) (by rw [hfl]; exact harith.2.1.2)
      rw [htr, hfl]
    have h := getS_add_of_bi_add hW_pos hadd_e14 (by rw [hri_e13, hmu2_e13]; exact harith.2.2.1) (by rw [hri_e13, hmu2_e13]; exact harith.2.2.2)
    rwa [hri_e13, hmu2_e13] at h
  -- 1210..1215: bi_set_i64(slot 14, FP_DELTA_DEN, FP_L_W)
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_li_nat_ex (idx := 1210) (rd := .x10) (rd_nat := 14)
    (by omega) hpce14 dec_1210 (by decide) (by decide) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx10_f2, hrf2⟩ := step_mul_nat_ex (idx := 1211) (rd := .x10)
    (by omega) hpcf1 dec_1211 hx10_f1 ((hrf1 .x18 (by decide)).trans hregs_e14.hx18) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx10_f3, hrf3⟩ := step_add_nat_ex (idx := 1212) (rd := .x10)
    (by omega) hpcf2 dec_1212 ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hregs_e14.hx22)) hx10_f2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx11_f4, hrf4⟩ := step_li_nat_ex (idx := 1213) (rd := .x11) (rd_nat := FP_DELTA_DEN)
    (by omega) hpcf3 dec_1213 (by decide) (by decide) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx12_f5, hrf5⟩ := step_addi_nat_ex (idx := 1214) (rd := .x12) (off := 0)
    (by omega) hpcf4 dec_1214
    ((hrf4 .x9 (by decide)).trans ((hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9 (by decide)).trans hregs_e14.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx1_f6, hrf6⟩ := step_jal_ex (regions := regions) (s := f5)
    (idx := 1215) (target := 109) (rd := .x1) (by omega) hpcf5 dec_1215
    (pc_jal_bwd (idx := 1215) (off := 2092728) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmf6_e14 : f6.mem = e14.mem := hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))
  have hregs_f6 : FPRegs lay f6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf6 r hne.2.2.2).trans ((hrf5 r hne.2.2.1).trans ((hrf4 r hne.2.1).trans
        ((hrf3 r hne.1).trans ((hrf2 r hne.1).trans (hrf1 r hne.1)))))) hregs_e14
  obtain ⟨f7, rf7, hpcf7, hreg_f7, hmem_f7, hset_f7⟩ := run_bi_set_i64 (regions := regions) (s := f6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 1216) (val := BitVec.ofNat 64 FP_DELTA_DEN)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpcf6 hx1_f6
    ((hrf6 .x10 (by decide)).trans ((hrf5 .x10 (by decide)).trans ((hrf4 .x10 (by decide)).trans hx10_f3)))
    ((hrf6 .x11 (by decide)).trans ((hrf5 .x11 (by decide)).trans hx11_f4))
    ((hrf6 .x12 (by decide)).trans (by simpa using hx12_f5))
  have hregs_f7 : FPRegs lay f7 := FPRegs.of_leaf hreg_f7 hregs_f6
  have hden_f7 : getS f7 (lay.slot 14) FP_L_W = (FP_DELTA_DEN : Int) := by
    rw [hset_f7]; exact by decide
  have hsf_f7 : getS f7 (lay.slot 15) FP_L_W = R_i + mu2_d := by
    rw [hmem_f7.getS_eq hslot15_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hmf6_e14 _ _, hsf_e14]
  have hmem_f7_4 : MemExcept s4 f7 (FPLovPostCholMod lay) :=
    (hmem_e14_4.trans (MemExcept.of_mem_eq hmf6_e14 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_f7).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  -- 1216..1226: bi_mul_s(slot 16, slot 15, slot 14, FP_L_W) -> slot 16 = (R_i + mu2_d) * FP_DELTA_DEN
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_li_nat_ex (idx := 1216) (rd := .x10) (rd_nat := 16)
    (by omega) hpcf7 dec_1216 (by decide) (by decide) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx10_g2, hrg2⟩ := step_mul_nat_ex (idx := 1217) (rd := .x10)
    (by omega) hpcg1 dec_1217 hx10_g1 ((hrg1 .x18 (by decide)).trans hregs_f7.hx18) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx10_g3, hrg3⟩ := step_add_nat_ex (idx := 1218) (rd := .x10)
    (by omega) hpcg2 dec_1218 ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)) hx10_g2 (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx11_g4, hrg4⟩ := step_li_nat_ex (idx := 1219) (rd := .x11) (rd_nat := 15)
    (by omega) hpcg3 dec_1219 (by decide) (by decide) (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx11_g5, hrg5⟩ := step_mul_nat_ex (idx := 1220) (rd := .x11)
    (by omega) hpcg4 dec_1220 hx11_g4
    ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18)))) (by decide)
  obtain ⟨g6, rg6, hpcg6, hmg6, hx11_g6, hrg6⟩ := step_add_nat_ex (idx := 1221) (rd := .x11)
    (by omega) hpcg5 dec_1221
    ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22))))) hx11_g5 (by decide)
  obtain ⟨g7, rg7, hpcg7, hmg7, hx12_g7, hrg7⟩ := step_li_nat_ex (idx := 1222) (rd := .x12) (rd_nat := 14)
    (by omega) hpcg6 dec_1222 (by decide) (by decide) (by decide)
  obtain ⟨g8, rg8, hpcg8, hmg8, hx12_g8, hrg8⟩ := step_mul_nat_ex (idx := 1223) (rd := .x12)
    (by omega) hpcg7 dec_1223 hx12_g7
    ((hrg7 .x18 (by decide)).trans ((hrg6 .x18 (by decide)).trans ((hrg5 .x18 (by decide)).trans ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18))))))) (by decide)
  obtain ⟨g9, rg9, hpcg9, hmg9, hx12_g9, hrg9⟩ := step_add_nat_ex (idx := 1224) (rd := .x12)
    (by omega) hpcg8 dec_1224
    ((hrg8 .x22 (by decide)).trans ((hrg7 .x22 (by decide)).trans ((hrg6 .x22 (by decide)).trans ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)))))))) hx12_g8 (by decide)
  obtain ⟨g10, rg10, hpcg10, hmg10, hx13_g10, hrg10⟩ := step_addi_nat_ex (idx := 1225) (rd := .x13) (off := 0)
    (by omega) hpcg9 dec_1225
    ((hrg9 .x9 (by decide)).trans ((hrg8 .x9 (by decide)).trans ((hrg7 .x9 (by decide)).trans ((hrg6 .x9 (by decide)).trans ((hrg5 .x9 (by decide)).trans ((hrg4 .x9 (by decide)).trans ((hrg3 .x9 (by decide)).trans ((hrg2 .x9 (by decide)).trans ((hrg1 .x9 (by decide)).trans hregs_f7.hx9)))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨g11, rg11, hpcg11, hmg11, hx1_g11, hrg11⟩ := step_jal_ex (regions := regions) (s := g10)
    (idx := 1226) (target := 269) (rd := .x1) (by omega) hpcg10 dec_1226
    (pc_jal_bwd (idx := 1226) (off := 2093324) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmg11_f7 : g11.mem = f7.mem :=
    hmg11.trans (hmg10.trans (hmg9.trans (hmg8.trans (hmg7.trans (hmg6.trans (hmg5.trans (hmg4.trans (hmg3.trans (hmg2.trans hmg1)))))))))
  have hregs_g11 : FPRegs lay g11 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrg11 r hne.2.2.2.2).trans ((hrg10 r hne.2.2.2.1).trans ((hrg9 r hne.2.2.1).trans
        ((hrg8 r hne.2.2.1).trans ((hrg7 r hne.2.2.1).trans ((hrg6 r hne.2.1).trans
          ((hrg5 r hne.2.1).trans ((hrg4 r hne.2.1).trans ((hrg3 r hne.1).trans
            ((hrg2 r hne.1).trans (hrg1 r hne.1))))))))))) hregs_f7
  obtain ⟨g12, rg12, hpcg12, hreg_g12, hmem_g12, hmul_g12⟩ := run_bi_mul_s (regions := regions) (s := g11)
    (dst := lay.slot 16) (pa := lay.slot 15) (pb := lay.slot 14) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1227)
    hslot16_ok hslot15_ok.toRead hslot14_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    hpcg11 hx1_g11
    ((hrg11 .x10 (by decide)).trans ((hrg10 .x10 (by decide)).trans ((hrg9 .x10 (by decide)).trans ((hrg8 .x10 (by decide)).trans ((hrg7 .x10 (by decide)).trans ((hrg6 .x10 (by decide)).trans ((hrg5 .x10 (by decide)).trans ((hrg4 .x10 (by decide)).trans hx10_g3))))))))
    ((hrg11 .x11 (by decide)).trans ((hrg10 .x11 (by decide)).trans ((hrg9 .x11 (by decide)).trans ((hrg8 .x11 (by decide)).trans ((hrg7 .x11 (by decide)).trans hx11_g6)))))
    ((hrg11 .x12 (by decide)).trans ((hrg10 .x12 (by decide)).trans hx12_g9))
    ((hrg11 .x13 (by decide)).trans (by simpa using hx13_g10))
    hregs_g11.hx18 hregs_g11.hx21 hregs_g11.hx22
  have hregs_g12 : FPRegs lay g12 := FPRegs.of_calleeSaved hreg_g12 hregs_g11
  have hmem_g12_4 : MemExcept s4 g12 (FPLovPostCholMod lay) :=
    (hmem_f7_4.trans (MemExcept.of_mem_eq hmg11_f7 _)).trans (hmem_g12.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hlhs_g12 : getS g12 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmul_g12, getS_of_mem_eq hmg11_f7 _ _, hsf_f7, getS_of_mem_eq hmg11_f7 _ _, hden_f7]; ring
  -- 1227..1232: bi_set_i64(slot 14, FP_DELTA_NUM, FP_L_W)
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_li_nat_ex (idx := 1227) (rd := .x10) (rd_nat := 14)
    (by omega) hpcg12 dec_1227 (by decide) (by decide) (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx10_h2, hrh2⟩ := step_mul_nat_ex (idx := 1228) (rd := .x10)
    (by omega) hpch1 dec_1228 hx10_h1 ((hrh1 .x18 (by decide)).trans hregs_g12.hx18) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx10_h3, hrh3⟩ := step_add_nat_ex (idx := 1229) (rd := .x10)
    (by omega) hpch2 dec_1229 ((hrh2 .x22 (by decide)).trans ((hrh1 .x22 (by decide)).trans hregs_g12.hx22)) hx10_h2 (by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx11_h4, hrh4⟩ := step_li_nat_ex (idx := 1230) (rd := .x11) (rd_nat := FP_DELTA_NUM)
    (by omega) hpch3 dec_1230 (by decide) (by decide) (by decide)
  obtain ⟨h5, rh5, hpch5, hmh5, hx12_h5, hrh5⟩ := step_addi_nat_ex (idx := 1231) (rd := .x12) (off := 0)
    (by omega) hpch4 dec_1231
    ((hrh4 .x9 (by decide)).trans ((hrh3 .x9 (by decide)).trans ((hrh2 .x9 (by decide)).trans ((hrh1 .x9 (by decide)).trans hregs_g12.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨h6, rh6, hpch6, hmh6, hx1_h6, hrh6⟩ := step_jal_ex (regions := regions) (s := h5)
    (idx := 1232) (target := 109) (rd := .x1) (by omega) hpch5 dec_1232
    (pc_jal_bwd (idx := 1232) (off := 2092660) (target := 109) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmh6_g12 : h6.mem = g12.mem := hmh6.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1))))
  have hregs_h6 : FPRegs lay h6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrh6 r hne.2.2.2).trans ((hrh5 r hne.2.2.1).trans ((hrh4 r hne.2.1).trans
        ((hrh3 r hne.1).trans ((hrh2 r hne.1).trans (hrh1 r hne.1)))))) hregs_g12
  obtain ⟨h7, rh7, hpch7, hreg_h7, hmem_h7, hset_h7⟩ := run_bi_set_i64 (regions := regions) (s := h6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 1233) (val := BitVec.ofNat 64 FP_DELTA_NUM)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpch6 hx1_h6
    ((hrh6 .x10 (by decide)).trans ((hrh5 .x10 (by decide)).trans ((hrh4 .x10 (by decide)).trans hx10_h3)))
    ((hrh6 .x11 (by decide)).trans ((hrh5 .x11 (by decide)).trans hx11_h4))
    ((hrh6 .x12 (by decide)).trans (by simpa using hx12_h5))
  have hregs_h7 : FPRegs lay h7 := FPRegs.of_leaf hreg_h7 hregs_h6
  have hnum_h7 : getS h7 (lay.slot 14) FP_L_W = (FP_DELTA_NUM : Int) := by
    rw [hset_h7]; exact by decide
  have hlhs_h7 : getS h7 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmem_h7.getS_eq hslot16_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hmh6_g12 _ _, hlhs_g12]
  have hmem_h7_4 : MemExcept s4 h7 (FPLovPostCholMod lay) :=
    (hmem_g12_4.trans (MemExcept.of_mem_eq hmh6_g12 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_h7).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  -- 1233..1244: bi_mul_s(slot 18, dAddr (i - 1), slot 14, FP_L_W) -> slot 18 = FP_DELTA_NUM * D (i - 1)
  have h64_h7 : rdW h7 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_h7_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay rfl), h64_4]
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := h7)
    (idx := 1233) (addr := lay.sb + 64) (by omega) hpch7 dec_1233
    (by rw [hregs_h7.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_addi_neg1_ex (idx := 1234) (rd := .x5)
    (by omega) hpcp1 dec_1234 (hx5_p1.trans h64_h7) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_mul_nat_ex (idx := 1235) (rd := .x5)
    (by omega) hpcp2 dec_1235 hx5_p2 ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_add_nat_ex (idx := 1236) (rd := .x11)
    (by omega) hpcp3 dec_1236 ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23 (by decide)).trans hregs_h7.hx23))) hx5_p3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx10_p5, hrp5⟩ := step_li_nat_ex (idx := 1237) (rd := .x10) (rd_nat := 18)
    (by omega) hpcp4 dec_1237 (by decide) (by decide) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx10_p6, hrp6⟩ := step_mul_nat_ex (idx := 1238) (rd := .x10)
    (by omega) hpcp5 dec_1238 hx10_p5
    ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18))))) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx10_p7, hrp7⟩ := step_add_nat_ex (idx := 1239) (rd := .x10)
    (by omega) hpcp6 dec_1239
    ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22)))))) hx10_p6 (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx12_p8, hrp8⟩ := step_li_nat_ex (idx := 1240) (rd := .x12) (rd_nat := 14)
    (by omega) hpcp7 dec_1240 (by decide) (by decide) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx12_p9, hrp9⟩ := step_mul_nat_ex (idx := 1241) (rd := .x12)
    (by omega) hpcp8 dec_1241 hx12_p8
    ((hrp8 .x18 (by decide)).trans ((hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)))))))) (by decide)
  obtain ⟨p10, rp10, hpcp10, hmp10, hx12_p10, hrp10⟩ := step_add_nat_ex (idx := 1242) (rd := .x12)
    (by omega) hpcp9 dec_1242
    ((hrp9 .x22 (by decide)).trans ((hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22))))))))) hx12_p9 (by decide)
  obtain ⟨p11, rp11, hpcp11, hmp11, hx13_p11, hrp11⟩ := step_addi_nat_ex (idx := 1243) (rd := .x13) (off := 0)
    (by omega) hpcp10 dec_1243
    ((hrp10 .x9 (by decide)).trans ((hrp9 .x9 (by decide)).trans ((hrp8 .x9 (by decide)).trans ((hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans hregs_h7.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨p12, rp12, hpcp12, hmp12, hx1_p12, hrp12⟩ := step_jal_ex (regions := regions) (s := p11)
    (idx := 1244) (target := 269) (rd := .x1) (by omega) hpcp11 dec_1244
    (pc_jal_bwd (idx := 1244) (off := 2093252) (target := 269) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmp12_h7 : p12.mem = h7.mem :=
    hmp12.trans (hmp11.trans (hmp10.trans (hmp9.trans (hmp8.trans (hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1))))))))))
  have hregs_p12 : FPRegs lay p12 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrp12 r hne.2.2.2.2.2).trans ((hrp11 r hne.2.2.2.2.1).trans ((hrp10 r hne.2.2.2.1).trans
        ((hrp9 r hne.2.2.2.1).trans ((hrp8 r hne.2.2.2.1).trans ((hrp7 r hne.2.1).trans
          ((hrp6 r hne.2.1).trans ((hrp5 r hne.2.1).trans ((hrp4 r hne.2.2.1).trans
            ((hrp3 r hne.1).trans ((hrp2 r hne.1).trans (hrp1 r hne.1)))))))))))) hregs_h7
  obtain ⟨p13, rp13, hpcp13, hreg_p13, hmem_p13, hmul_p13⟩ := run_bi_mul_s (regions := regions) (s := p12)
    (dst := lay.slot 18) (pa := lay.dAddr (i - 1)) (pb := lay.slot 14) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 1245)
    hslot18_ok hdim1_ok hslot14_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hdim1_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    hpcp12 hx1_p12
    ((hrp12 .x10 (by decide)).trans ((hrp11 .x10 (by decide)).trans ((hrp10 .x10 (by decide)).trans ((hrp9 .x10 (by decide)).trans ((hrp8 .x10 (by decide)).trans hx10_p7)))))
    ((hrp12 .x11 (by decide)).trans ((hrp11 .x11 (by decide)).trans ((hrp10 .x11 (by decide)).trans ((hrp9 .x11 (by decide)).trans ((hrp8 .x11 (by decide)).trans ((hrp7 .x11 (by decide)).trans ((hrp6 .x11 (by decide)).trans ((hrp5 .x11 (by decide)).trans hx11_p4))))))))
    ((hrp12 .x12 (by decide)).trans ((hrp11 .x12 (by decide)).trans hx12_p10))
    ((hrp12 .x13 (by decide)).trans (by simpa using hx13_p11))
    hregs_p12.hx18 hregs_p12.hx21 hregs_p12.hx22
  have hregs_p13 : FPRegs lay p13 := FPRegs.of_calleeSaved hreg_p13 hregs_p12
  have hmem_p13_4 : MemExcept s4 p13 (FPLovPostCholMod lay) :=
    (hmem_h7_4.trans (MemExcept.of_mem_eq hmp12_h7 _)).trans (hmem_p13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hrhs_p13 : getS p13 (lay.slot 18) (2 * FP_L_W) = (FP_DELTA_NUM : Int) * D (i - 1) := by
    rw [hmul_p13, getS_of_mem_eq hmp12_h7 _ _, hmem_h7_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_dAddr lay),
        hD_im1_4, getS_of_mem_eq hmp12_h7 _ _, hnum_h7]; ring
  have hlhs_p13 : getS p13 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmem_p13.getS_eq hslot16_ok.lt_pow64 (fun t ht h => by
      simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb] at h
      rcases h with h|h|h <;> omega), getS_of_mem_eq hmp12_h7 _ _, hlhs_h7]
  -- 1245..1252: bi_cmp_s(slot 16, slot 18, 2 * FP_L_W)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_li_nat_ex (idx := 1245) (rd := .x10) (rd_nat := 16)
    (by omega) hpcp13 dec_1245 (by decide) (by decide) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_mul_nat_ex (idx := 1246) (rd := .x10)
    (by omega) hpcq1 dec_1246 hx10_q1 ((hrq1 .x18 (by decide)).trans hregs_p13.hx18) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_add_nat_ex (idx := 1247) (rd := .x10)
    (by omega) hpcq2 dec_1247 ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22)) hx10_q2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_li_nat_ex (idx := 1248) (rd := .x11) (rd_nat := 18)
    (by omega) hpcq3 dec_1248 (by decide) (by decide) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx11_q5, hrq5⟩ := step_mul_nat_ex (idx := 1249) (rd := .x11)
    (by omega) hpcq4 dec_1249 hx11_q4
    ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hregs_p13.hx18)))) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx11_q6, hrq6⟩ := step_add_nat_ex (idx := 1250) (rd := .x11)
    (by omega) hpcq5 dec_1250
    ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22))))) hx11_q5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx12_q7, hrq7⟩ := step_slli1_nat_ex (idx := 1251) (rd := .x12)
    (by omega) hpcq6 dec_1251
    ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hregs_p13.hx9))))))
    (by have := p.hW_lt; omega) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx1_q8, hrq8⟩ := step_jal_ex (regions := regions) (s := q7)
    (idx := 1252) (target := 181) (rd := .x1) (by omega) hpcq7 dec_1252
    (pc_jal_bwd (idx := 1252) (off := 2092868) (target := 181) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmq8_p13 : q8.mem = p13.mem :=
    hmq8.trans (hmq7.trans (hmq6.trans (hmq5.trans (hmq4.trans (hmq3.trans (hmq2.trans hmq1))))))
  have hregs_q8 : FPRegs lay q8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrq8 r hne.2.2.2).trans ((hrq7 r hne.2.2.1).trans ((hrq6 r hne.2.1).trans
        ((hrq5 r hne.2.1).trans ((hrq4 r hne.2.1).trans ((hrq3 r hne.1).trans
          ((hrq2 r hne.1).trans (hrq1 r hne.1)))))))) hregs_p13
  obtain ⟨q9, rq9, hpcq9, hmq9, hreg_q9, hx10_q9⟩ := run_bi_cmp_s (regions := regions) (s := q8)
    (pa := lay.slot 16) (pb := lay.slot 18) (L := 2 * FP_L_W) (ret := 1253)
    hslot16_ok.toRead hslot18_ok.toRead (by omega) (by have := p.hW_lt; omega) (by omega) hpcq8 hx1_q8
    ((hrq8 .x10 (by decide)).trans ((hrq7 .x10 (by decide)).trans ((hrq6 .x10 (by decide)).trans ((hrq5 .x10 (by decide)).trans ((hrq4 .x10 (by decide)).trans hx10_q3)))))
    ((hrq8 .x11 (by decide)).trans ((hrq7 .x11 (by decide)).trans hx11_q6))
    ((hrq8 .x12 (by decide)).trans hx12_q7)
  have hregs_q9 : FPRegs lay q9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : IsNotLeafTemp r ∧ r ≠ .x10 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by simp [IsNotLeafTemp], by decide⟩
      exact hreg_q9 r hne.1 hne.2) hregs_q8
  have hmem_q9_4 : MemExcept s4 q9 (FPLovPostCholMod lay) :=
    hmem_p13_4.trans (MemExcept.of_mem_eq (hmq9.trans hmq8_p13) _)
  have hmem_q9_s : MemExcept s q9 (FPLovMod lay) :=
    ((hmem3.mono fun _ h => Or.inl h).trans (hmem4.mono fun _ h => Or.inr (Or.inl h))).trans
      (hmem_q9_4.mono fun _ h => Or.inr (Or.inr h))
  rw [getS_of_mem_eq hmq8_p13 _ _, hlhs_p13, getS_of_mem_eq hmq8_p13 _ _, hrhs_p13] at hx10_q9
  have hlov := fp_lovasz_sound_gap inv hi1 hi hne_lo p.hdelta_den_pos p.hdelta_le
    (by linarith [p.halpha_def]) (hmu_i (i - 1) (by omega)) R_i MU_im1
    (hfit.2.2.2.2.2.1 (i - 1) (by omega)).2 (hfit.2.2.2.2.2.2 hi1)
  -- Assemble prefix run up to q9 (1162..1252)
  have hr_m := ((((((((rm1.thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10) |>.thenDo rm11
  have hr_c := (((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10) |>.thenDo rc11
  have hr_d := (((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo (GuardedRunsLe.of_exact rd9)).thenDo (GuardedRunsLe.of_exact rd10)).thenDo (GuardedRunsLe.of_exact rd11)).thenDo (GuardedRunsLe.of_exact rd12) |>.thenDo rd13
  have hr_e := ((((((((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo (GuardedRunsLe.of_exact re10)).thenDo (GuardedRunsLe.of_exact re11)).thenDo (GuardedRunsLe.of_exact re12)).thenDo (GuardedRunsLe.of_exact re13) |>.thenDo re14
  have hr_f := (((((GuardedRunsLe.of_exact rf1).thenDo (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo (GuardedRunsLe.of_exact rf4)).thenDo (GuardedRunsLe.of_exact rf5)).thenDo (GuardedRunsLe.of_exact rf6) |>.thenDo rf7
  have hr_g := ((((((((((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3)).thenDo (GuardedRunsLe.of_exact rg4)).thenDo (GuardedRunsLe.of_exact rg5)).thenDo (GuardedRunsLe.of_exact rg6)).thenDo (GuardedRunsLe.of_exact rg7)).thenDo (GuardedRunsLe.of_exact rg8)).thenDo (GuardedRunsLe.of_exact rg9)).thenDo (GuardedRunsLe.of_exact rg10)).thenDo (GuardedRunsLe.of_exact rg11) |>.thenDo rg12
  have hr_h := (((((GuardedRunsLe.of_exact rh1).thenDo (GuardedRunsLe.of_exact rh2)).thenDo (GuardedRunsLe.of_exact rh3)).thenDo (GuardedRunsLe.of_exact rh4)).thenDo (GuardedRunsLe.of_exact rh5)).thenDo (GuardedRunsLe.of_exact rh6) |>.thenDo rh7
  have hr_p := (((((((((((GuardedRunsLe.of_exact rp1).thenDo (GuardedRunsLe.of_exact rp2)).thenDo (GuardedRunsLe.of_exact rp3)).thenDo (GuardedRunsLe.of_exact rp4)).thenDo (GuardedRunsLe.of_exact rp5)).thenDo (GuardedRunsLe.of_exact rp6)).thenDo (GuardedRunsLe.of_exact rp7)).thenDo (GuardedRunsLe.of_exact rp8)).thenDo (GuardedRunsLe.of_exact rp9)).thenDo (GuardedRunsLe.of_exact rp10)).thenDo (GuardedRunsLe.of_exact rp11)).thenDo (GuardedRunsLe.of_exact rp12) |>.thenDo rp13
  have hr_q := (((((((GuardedRunsLe.of_exact rq1).thenDo (GuardedRunsLe.of_exact rq2)).thenDo (GuardedRunsLe.of_exact rq3)).thenDo (GuardedRunsLe.of_exact rq4)).thenDo (GuardedRunsLe.of_exact rq5)).thenDo (GuardedRunsLe.of_exact rq6)).thenDo (GuardedRunsLe.of_exact rq7)).thenDo (GuardedRunsLe.of_exact rq8) |>.thenDo rq9
  have hr_all := ((((((((hr_pre.thenDo hr_m).thenDo hr_c).thenDo hr_d).thenDo hr_e).thenDo hr_f).thenDo hr_g).thenDo hr_h).thenDo hr_p).thenDo hr_q
  -- 1253: BGE x10, x0, fl_pass (1288)
  by_cases hlt : (FP_DELTA_DEN : Int) * (R_i + mu2_d) < (FP_DELTA_NUM : Int) * D (i - 1)
  · -- Swap branch: x10 = -1, BGE not taken -> pc = 1254
    have hx10_neg : q9.getReg .x10 = BitVec.ofInt 64 (-1) := by
      rw [hx10_q9, ite_eq_left_iff.mpr (fun h => (h hlt).elim)]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 1253) (target := 1254) (by omega) hpcq9 dec_1253
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_neg, getReg_x0, bv64_blt_neg1_zero, hpcq9, pc_add4]; rfl)
    have hsw_strict := hlov.1 hlt
    have hsw : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) := by
      have hpos := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
      have hle : ((FP_DELTA_NUM : ℚ) / (FP_DELTA_DEN : ℚ) + 1 / 100000) * gsSqQ B (i - 1) (by omega) ≤
          ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) :=
        mul_le_mul_of_nonneg_right p.hd_swap_ge hpos.le
      exact lt_of_lt_of_le hsw_strict hle
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyLov; omega) (by unfold cyLov; omega),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_s.trans (MemExcept.of_mem_eq hmf _),
      by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay), hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inl ⟨hpcf, hne_lo, hsw⟩⟩
  · -- Pass branch: x10 = 0 or 1, BGE taken -> pc = 1288 (fl_pass)
    have hge : (FP_DELTA_NUM : Int) * D (i - 1) ≤ (FP_DELTA_DEN : Int) * (R_i + mu2_d) := le_of_not_gt hlt
    have hslt_false : (q9.getReg .x10).slt 0#64 = false := by
      rw [hx10_q9, ite_eq_right_iff.mpr (fun h => (hlt h).elim)]
      split_ifs <;> decide
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 1253) (target := 1288) (by omega) hpcq9 dec_1253
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [getReg_x0, hslt_false, hpcq9]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (q9.setPC) (pc_branch_fwd (idx := 1253) (off := 140) (target := 1288) (by decide) (by omega)))
    have hpass := hlov.2 hge
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyLov; omega) (by unfold cyLov; omega),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_s.trans (MemExcept.of_mem_eq hmf _),
      by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq hri_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay), hR4 i (by omega)],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inr ⟨hpcf, fun _ => ⟨hpass.1, hpass.2.1⟩, fun heq => absurd heq hne_lo, hpass.2.2,
        fun t ht => (hfit.2.2.2.2.2.1 t ht).2⟩⟩

-- =====================================================================
-- 4. Prefix invariance of `FPCholeskyInv` & Verified `fl_swap` (`1254..1287`)
-- =====================================================================

private theorem bStar_eq_of_prefix_eq {k m : Nat} {B1 B2 : Fin k → Fin k → Int}
    (hm : m ≤ k) (hpref : ∀ a (ha : a < m), B1 ⟨a, by omega⟩ = B2 ⟨a, by omega⟩) :
    ∀ l (hl : l < m), bStar B1 l (by omega) = bStar B2 l (by omega) := by
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hl
    funext c
    conv_lhs => rw [bStar]
    conv_rhs => rw [bStar]
    dsimp only
    have hrow : B1 ⟨l, by omega⟩ c = B2 ⟨l, by omega⟩ c := congrFun (hpref l hl) c
    rw [hrow]
    congr 1
    refine Finset.sum_congr rfl fun t _ => ?_
    have hbt := ih t.val t.isLt (by omega)
    have hdot : gsDot (fun r => (B1 ⟨l, by omega⟩ r : ℚ)) (bStar B1 t.val (by omega)) =
        gsDot (fun r => (B2 ⟨l, by omega⟩ r : ℚ)) (bStar B2 t.val (by omega)) := by
      unfold gsDot
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only
      rw [congrFun (hpref l hl) r, hbt]
    rw [hdot, hbt]

private theorem fpCholeskyInvGap_of_prefix_eq {k lo m i P : Nat} {Cg alpha : ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInvGap B1 MU D lo Cg i P alpha) (hmi : m ≤ i)
    (hdet2 : (Matrix.of B2).det ≠ 0)
    (hpref : ∀ a (ha : a < m), B2 ⟨a, by have := inv.hi; omega⟩ = B1 ⟨a, by have := inv.hi; omega⟩) :
    FPCholeskyInvGap B2 MU D lo Cg m P alpha := by
  have hik := inv.hi
  have hbs := bStar_eq_of_prefix_eq (m := m) (by omega) hpref
  have hgs : ∀ a (ha : a < m), gsSqQ B2 a (by omega) = gsSqQ B1 a (by omega) := fun a ha => by
    unfold gsSqQ; rw [hbs a ha]
  have hmu : ∀ a b (ha : a < m) (hb : b < a), gsMuQ B2 a b (by omega) (by omega) = gsMuQ B1 a b (by omega) (by omega) := by
    intro a b ha hb
    unfold gsMuQ gsDot
    have h1 : (∑ r : Fin k, (B2 ⟨a, by omega⟩ r : ℚ) * bStar B2 b (by omega) r) =
        ∑ r : Fin k, (B1 ⟨a, by omega⟩ r : ℚ) * bStar B1 b (by omega) r :=
      Finset.sum_congr rfl fun r _ => by rw [congrFun (hpref a ha) r, hbs b (by omega)]
    rw [h1, hbs b (by omega)]
  refine ⟨by omega, hdet2, inv.halpha_ge, inv.halpha_le, inv.hC_ge, inv.hP_big, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hmu a b (by omega) hb
  · intro a ha hne; rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact inv.hlov a (by omega) hne
  · intro a ha hne; rw [hgs a (by omega), hgs (a + 1) (by omega), hmu (a + 1) a (by omega) (by omega)]; exact inv.hlov_mu a (by omega) hne
  · intro hlo0 hlom; rw [hgs (lo - 1) (by omega), hgs lo hlom]; exact inv.hgap hlo0 (by omega)
  · intro a ha; rw [hgs a ha]; exact inv.hD_err a (by omega)
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hMU_err a b (by omega) hb

/-- Local swap potential drop on `[lo, hi)` for an adjacent swap `(i - 1, i)` with `lo < i < hi`. -/
private theorem lllPhiLocal_swap_drop {k lo i hi d_num d_den : Nat} {B : Fin k → Fin k → Int}
    (hdet : (Matrix.of B).det ≠ 0) (hlo_lt : lo < i) (hi_lt : i < hi) (hhi_k : hi ≤ k)
    (hden : 0 < d_den)
    (hsw_cond : gsSqQ B i (by omega) + (gsMuQ B i (i - 1) (by omega) (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((d_num : ℚ) / (d_den : ℚ)) * gsSqQ B (i - 1) (by omega)) :
    (d_den : Int) * lllPhiLocal (rowSwap B ⟨i - 1, by omega⟩ ⟨i, by omega⟩) lo hi <
      (d_num : Int) * lllPhiLocal B lo hi := by
  let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, by omega⟩
  have hmem : i ∈ Finset.Ico (lo + 1) hi := Finset.mem_Ico.mpr ⟨by omega, hi_lt⟩
  have hbD_drop : (d_den : Int) * bD (gramMat B') i < (d_num : Int) * bD (gramMat B) i :=
    lll_swap_decreases_bD B hdet (by omega) (by omega) hden (fp_swap_cond_to_bD B hdet (by omega) (by omega) hden hsw_cond)
  have hprod_eq : ∏ m ∈ (Finset.Ico (lo + 1) hi).erase i, bD (gramMat B') m =
      ∏ m ∈ (Finset.Ico (lo + 1) hi).erase i, bD (gramMat B) m :=
    Finset.prod_congr rfl fun m hm =>
      bD_rowSwap_adj_ne B (by omega) (by omega) (by have := (Finset.mem_Ico.mp (Finset.mem_erase.mp hm).2).2; omega)
        (Finset.mem_erase.mp hm).1
  have hrest_pos : 0 < ∏ m ∈ (Finset.Ico (lo + 1) hi).erase i, bD (gramMat B) m :=
    Finset.prod_pos fun m hm =>
      bD_gram_pos B hdet (by have := (Finset.mem_Ico.mp (Finset.mem_erase.mp hm).2).2; omega)
  unfold lllPhiLocal
  rw [← Finset.mul_prod_erase _ (fun m => bD (gramMat B') m) hmem, ← Finset.mul_prod_erase _ (fun m => bD (gramMat B) m) hmem, hprod_eq]
  have hmul := mul_lt_mul_of_pos_right hbD_drop hrest_pos
  linarith

/-- Helper: `rowSwap` preserves `rowSqQ` on all rows (just permutes `i-1` and `i`). -/
private theorem rowSqQ_rowSwap_le {k : Nat} {B : Fin k → Fin k → Int} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    {M : ℚ} (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ M) :
    ∀ r (hr : r < k), rowSqQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩) r hr ≤ M := by
  intro r hr
  unfold rowSqQ
  rw [gramMat_rowSwap]
  generalize Equiv.swap (⟨i - 1, by omega⟩ : Fin k) ⟨i, hi⟩ ⟨r, hr⟩ = j
  rcases j with ⟨jv, hjv⟩
  exact hrows jv hjv

/-- Word-by-word row swap loop `fl_sw` (`1259..1267` -> `1268`). -/
private theorem fl_sw_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (s0 : State) :
    let rowA := lay.bBase + i * lay.bStride
    let rowB := lay.bBase + (i - 1) * lay.bStride
    ∀ (rem w : Nat) (s : State),
      (hwr : w + rem = k * FP_L_B) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sw) →
      FPRegs lay s →
      s.getReg .x6 = BitVec.ofNat 64 rowA →
      s.getReg .x7 = BitVec.ofNat 64 rowB →
      s.getReg .x28 = BitVec.ofNat 64 (8 * w) →
      (∀ t < w, rdW s (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
        rdW s (rowB + 8 * t) = rdW s0 (rowA + 8 * t)) →
      (∀ a < 2 ^ 64, ¬InRange a rowB (rowB + 8 * w) → ¬InRange a rowA (rowA + 8 * w) →
        rdW s a = rdW s0 a) →
      ∃ sf : State, GuardedRunsLe regions s sf (9 * rem + 1) (9 * rem + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_swd) ∧
        FPRegs lay sf ∧
        (∀ t < k * FP_L_B, rdW sf (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
          rdW sf (rowB + 8 * t) = rdW s0 (rowA + 8 * t)) ∧
        (∀ a < 2 ^ 64, ¬InRange a rowB (rowB + lay.bStride) → ¬InRange a rowA (rowA + lay.bStride) →
          rdW sf a = rdW s0 a) := by
  intro rowA rowB
  have hkN := lay.hkN
  have hstride_eq : lay.bStride = 8 * (k * FP_L_B) := by simp only [FPLayout.bStride]; ring
  have hstride_lt63 : lay.bStride < 2 ^ 63 := by
    rw [hstride_eq]
    have h1 : k * FP_L_B ≤ FP_N * FP_L_W := Nat.mul_le_mul hkN (by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; omega)
    have h2 : FP_N * FP_L_W < 2 ^ 20 * 2 ^ 10 := Nat.mul_lt_mul_of_lt_of_lt p.hN_lt p.hW_lt
    omega
  have hrowB_lt_A : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  have hrowA_ok : BufOk regions rowA (k * FP_L_B) true := by
    have h1 := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + i * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : (i + 1) * (k * FP_L_B) ≤ k * (k * FP_L_B) := Nat.mul_le_mul_right _ hi
      have hkk : k * (k * FP_L_B) = k * k * FP_L_B := by ring
      rw [Nat.add_mul, one_mul, hkk] at hmul; omega)
    have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + i * (k * FP_L_B)) = rowA := by
      dsimp only [rowA]; simp only [FPLayout.bBase, FPLayout.tb, FPLayout.bStride]; ring
    rwa [haddr] at h1
  have hrowB_ok : BufOk regions rowB (k * FP_L_B) true := by
    have h1 := lay.hsb_ok.sub (off := 32 + 21 * FP_L_W + (i - 1) * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : i * (k * FP_L_B) ≤ k * (k * FP_L_B) := Nat.mul_le_mul_right _ hi.le
      have hkk : k * (k * FP_L_B) = k * k * FP_L_B := by ring
      have h2 : (i - 1) * (k * FP_L_B) + k * FP_L_B = i * (k * FP_L_B) := by
        have := Nat.sub_add_cancel hi1
        calc (i - 1) * (k * FP_L_B) + k * FP_L_B = (i - 1 + 1) * (k * FP_L_B) := by ring
          _ = i * (k * FP_L_B) := by rw [this]
      omega)
    have haddr : lay.sb + 8 * (32 + 21 * FP_L_W + (i - 1) * (k * FP_L_B)) = rowB := by
      dsimp only [rowB]; simp only [FPLayout.bBase, FPLayout.tb, FPLayout.bStride]; ring
    rwa [haddr] at h1
  intro rem
  induction rem with
  | zero =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hweq : 8 * w = lay.bStride := by rw [hstride_eq]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1259) (target := 1268) (by omega) hpc dec_1259
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx28, hregs.hx27, bv64_bge_true_of_ge (i := 8 * w) (L := lay.bStride) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 1259) (off := 36) (target := 1268) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs,
      fun t ht => by
        rw [rdW_of_mem_eq hm1 _, rdW_of_mem_eq hm1 _]
        exact hsw t (by omega),
      fun a ha hnb hna => by
        rw [rdW_of_mem_eq hm1 _]
        exact hfr a ha (by rwa [hweq]) (by rwa [hweq])⟩
  | succ rem ih =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hw_lt : w < k * FP_L_B := by omega
    have h8w_lt : 8 * w < lay.bStride := by rw [hstride_eq]; omega
    have hwA := hrowA_ok.word hw_lt
    have hwAr := hrowA_ok.toRead.word hw_lt
    have hwB := hrowB_ok.word hw_lt
    have hwBr := hrowB_ok.toRead.word hw_lt
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 1259) (target := 1260) (by omega) hpc dec_1259
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hregs.hx27, bv64_bge_false_of_lt h8w_lt hstride_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_add_nat_ex (idx := 1260) (rd := .x29)
      (by omega) hpc1 dec_1260 ((hr1 .x6).trans hx6) ((hr1 .x28).trans hx28) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 1261) (addr := rowA + 8 * w) (by omega) hpc2 dec_1261
      (by rw [hx29_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwAr.1 hwAr.2.1 hwAr.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_add_nat_ex (idx := 1262) (rd := .x31)
      (by omega) hpc3 dec_1262
      ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))
      ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 1263) (addr := rowB + 8 * w) (by omega) hpc4 dec_1263
      (by rw [hx31_4, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwBr.1 hwBr.2.1 hwBr.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
      (idx := 1264) (addr := rowA + 8 * w) (by omega) hpc5 dec_1264
      (by rw [(hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hx29_2)),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwA.1 hwA.2.1 hwA.2.2
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 1265) (addr := rowB + 8 * w) (by omega) hpc6 dec_1265
      (by rw [(hr6 .x31).trans ((hr5 .x31 (by decide)).trans hx31_4),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwB.1 hwB.2.1 hwB.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_addi_nat_ex (idx := 1266) (rd := .x28) (off := 8)
      (by omega) hpc7 dec_1266
      ((hr7 .x28).trans ((hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 1267) (target := 1259) (by omega) hpc8 dec_1267
      (pc_jal_bwd (idx := 1267) (off := 2097120) (target := 1259) (by decide) (by decide) (by omega) (by omega))
    have hregs9 : FPRegs lay s9 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 ∧ r ≠ .x10 ∧ r ≠ .x28 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr9 r).trans ((hr8 r hne.2.2.2.2).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r hne.2.2.2.1).trans
          ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r))))))))) hregs
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hm9_7 : s9.mem = s7.mem := hm9.trans hm8
    have hne_AB : rowA + 8 * w ≠ rowB + 8 * w := by omega
    have hmem_other : ∀ a < 2 ^ 64, a ≠ rowA + 8 * w → a ≠ rowB + 8 * w → rdW s9 a = rdW s a := by
      intro a ha hna hnb
      rw [rdW_of_mem_eq hm9_7 _, hfr7 a ha hnb, hfr6 a ha hna, rdW_of_mem_eq hm5_s _]
    have hA_orig : rdW s (rowA + 8 * w) = rdW s0 (rowA + 8 * w) :=
      hfr (rowA + 8 * w) (by have := hrowA_ok.lt_pow64; omega) (by simp only [InRange]; omega) (by simp only [InRange]; omega)
    have hB_orig : rdW s (rowB + 8 * w) = rdW s0 (rowB + 8 * w) :=
      hfr (rowB + 8 * w) (by have := hrowB_ok.lt_pow64; omega) (by simp only [InRange]; omega) (by simp only [InRange]; omega)
    have hsw_next : ∀ t < w + 1, rdW s9 (rowA + 8 * t) = rdW s0 (rowB + 8 * t) ∧
        rdW s9 (rowB + 8 * t) = rdW s0 (rowA + 8 * t) := by
      intro t ht
      by_cases htw : t = w
      · subst htw
        constructor
        · rw [rdW_of_mem_eq hm9_7 _, hfr7 (rowA + 8 * t) (by have := hrowA_ok.lt_pow64; omega) hne_AB,
              hwr6, hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))) _, hB_orig]
        · rw [rdW_of_mem_eq hm9_7 _, hwr7,
              (hr6 .x30).trans ((hr5 .x30 (by decide)).trans ((hr4 .x30 (by decide)).trans hx30_3)),
              rdW_of_mem_eq (hm2.trans hm1) _, hA_orig]
      · constructor
        · rw [hmem_other (rowA + 8 * t) (by have := hrowA_ok.lt_pow64; omega) (by omega) (by omega)]
          exact (hsw t (by omega)).1
        · rw [hmem_other (rowB + 8 * t) (by have := hrowB_ok.lt_pow64; omega) (by omega) (by omega)]
          exact (hsw t (by omega)).2
    have hfr_next : ∀ a < 2 ^ 64, ¬InRange a rowB (rowB + 8 * (w + 1)) → ¬InRange a rowA (rowA + 8 * (w + 1)) →
        rdW s9 a = rdW s0 a := by
      intro a ha hnb hna
      have hnb1 : ¬InRange a rowB (rowB + 8 * w) := fun h => hnb (by simp only [InRange] at h ⊢; omega)
      have hna1 : ¬InRange a rowA (rowA + 8 * w) := fun h => hna (by simp only [InRange] at h ⊢; omega)
      have hneb : a ≠ rowB + 8 * w := fun h => hnb (by subst h; simp only [InRange]; omega)
      have hnea : a ≠ rowA + 8 * w := fun h => hna (by subst h; simp only [InRange]; omega)
      rw [hmem_other a ha hnea hneb, hfr a ha hnb1 hna1]
    obtain ⟨sf, rf, hpcf, hregsf, hswf, hfrf⟩ := ih (w + 1) s9 (by omega) hpc9 hregs9
      ((hr9 .x6).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6).trans ((hr6 .x6).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))))))
      ((hr9 .x7).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7).trans ((hr6 .x7).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))))))))
      (by rw [hr9 .x28, hx28_8]; exact congrArg (BitVec.ofNat 64) (by ring))
      hsw_next hfr_next
    have hr_body := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    exact ⟨sf, (hr_body.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hswf, hfrf⟩

/-- Full verified `fl_swap` (`1254..1287` -> `983` `fl_lp`, with `run_hook_fl_swap` at `PC 1254`):
marks dirty frames, swaps rows `i` and `i-1` (`lo < i < hi`), decrements `f_i` (or recomputes `D[0]` if `i = 1`),
and re-establishes `FPCholeskyInvGap` at `i' = max 1 (i - 1) ≥ lo` with exact `lllPhiLocal` drop and `DirtyTrack`! -/
theorem run_fl_swap_gap {regions : MemoryRegions} {k inL outL lo hi sp : Nat} {Cg : ℚ}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} {frs : Fin 5 → SDBoundaries}
    (hlo_lt_i : lo < i) (hi_lt_hi : i < hi) (hhi_k : hi ≤ k)
    (inv : FPCholeskyInvGap B MU D lo Cg i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hsw_cond : gsSqQ B i (by omega) + (gsMuQ B i (i - 1) (by omega) (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1254))
    (hregs : FPRegs dlay.toFPLayout s)
    (hstk : HasSDStack dlay sp frs s)
    (h64 : rdW s (dlay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (dlay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (dlay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (dlay.muAddr a b) FP_L_MU = MU a b) :
    let lay := dlay.toFPLayout
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, by omega⟩
    let i' := if i = 1 then 1 else i - 1
    ∃ (sf : State) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cySwap k) (cySwap k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopHookMod dlay) ∧
      HasSDStack dlay sp frs sf ∧
      DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B B' s sf ∧
      1 ≤ i' ∧ lo ≤ i' ∧ i' < hi ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      SameRowLat B' B ∧
      FPCholeskyInvGap B' MU D' lo Cg i' FP_P p.alpha ∧
      (∀ r (hr : r < k), rowSqQ B' r hr ≤ p.S1 ^ 2) ∧
      (p.d_swap_den : Int) * lllPhiLocal B' lo hi < (p.d_swap_num : Int) * lllPhiLocal B lo hi ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i', getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i' → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU a b) := by
  intro lay B' i'
  have hi1 : 1 ≤ i := by omega
  have hi_k : i < k := by omega
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hdet' : (Matrix.of B').det ≠ 0 := by
    have hne : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hi_k⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [show B' = rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi_k⟩ from rfl, det_rowSwap B hne]
    exact neg_ne_zero.mpr inv.hdet
  have hlat' : SameRowLat B' B := (sameRowLat_rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi_k⟩).symm
  have hrows' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ p.S1 ^ 2 := rowSqQ_rowSwap_le hi1 hi_k hrows
  have hphi' : (p.d_swap_den : Int) * lllPhiLocal B' lo hi < (p.d_swap_num : Int) * lllPhiLocal B lo hi :=
    lllPhiLocal_swap_drop inv.hdet hlo_lt_i hi_lt_hi hhi_k p.hd_swap_den_pos hsw_cond
  have hbD_drop_i : (p.d_swap_den : Int) * bD (gramMat B') i < (p.d_swap_num : Int) * bD (gramMat B) i :=
    lll_swap_decreases_bD B inv.hdet hi1 hi_k p.hd_swap_den_pos (fp_swap_cond_to_bD B inv.hdet hi1 hi_k p.hd_swap_den_pos hsw_cond)
  -- 1254..1258: hook_fl_swap (sets x5 := i & marks dirty); rowA = bBase + i * bStride; rowB = rowA - bStride; x28 = 0
  let rowA := lay.bBase + i * lay.bStride
  let rowB := lay.bBase + (i - 1) * lay.bStride
  have hrowB_add : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  obtain ⟨s1, r1, hpc1, hregs1, hdm1, hstk1, hx5_1, hdir1⟩ := run_hook_fl_swap dlay (i := i) (sp := sp) (frs := frs)
    (by have := p.hN_lt; omega) hpc hregs h64 hstk
  have hdm1_lt : ∀ a < lay.sbEnd, rdW s1 a = rdW s a := fun a ha =>
    hdm1 a (lt_trans ha lay.sbEnd_lt_pow64) (not_dirtyMod_lt_sbEnd dlay ha)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 1255) (rd := .x6)
    (by omega) hpc1 dec_1255 hx5_1 hregs1.hx27 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_add_nat_ex (idx := 1256) (rd := .x6)
    (by omega) hpc2 dec_1256 ((hr2 .x19 (by decide)).trans hregs1.hx19) hx6_2 (by decide)
  have hrowA_lt64 : rowA < 2 ^ 64 := by
    have h1 : i * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi_k.le
    have h2 : lay.btmpBase ≤ lay.sbEnd := by
      simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega
    have h3 := lay.sbEnd_lt_pow64
    dsimp only [rowA]; simp only [FPLayout.btmpBase] at h2; omega
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_sub_nat_ex (idx := 1257) (rd := .x7)
    (by omega) hpc3 dec_1257 hx6_3
    ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans hregs1.hx27))
    (by change lay.bStride ≤ rowA; omega) hrowA_lt64 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (idx := 1258) (rd := .x28) (rd_nat := 0)
    (by omega) hpc4 dec_1258 (by decide) (by decide) (by decide)
  have hm5_1 : s5.mem = s1.mem := hm5.trans (hm4.trans (hm3.trans hm2))
  have hregs5 : FPRegs lay s5 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2).trans ((hr4 r hne.2.1).trans ((hr3 r hne.1).trans (hr2 r hne.1)))) hregs1
  have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 rowB := by
    rw [hr5 .x7 (by decide), hx7_4]
    exact congrArg (BitVec.ofNat 64) (Nat.sub_eq_of_eq_add hrowB_add.symm)
  obtain ⟨s6, r6, hpc6, hregs6, hsw6, hfr6⟩ := fl_sw_loop lay p hi1 hi_k s5 (k * FP_L_B) 0 s5 (by omega)
    hpc5 hregs5 ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)) hx7_5 hx28_5
    (fun _ ht => by omega) (fun _ _ _ _ => rfl)
  have hmem6_1 : MemExcept s1 s6 (fun a => InRange a lay.bBase lay.btmpBase) :=
    (MemExcept.of_mem_eq hm5_1 _).trans (fun a ha hnot => hfr6 a ha
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowB := by dsimp only [rowB]; omega
        have hhi : rowB + lay.bStride ≤ lay.btmpBase := by
          rw [hrowB_add]; dsimp only [rowA]; simp only [FPLayout.btmpBase]
          have : i * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi_k.le
          omega
        omega))
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowA := by dsimp only [rowA]; omega
        have hhi : rowA + lay.bStride ≤ lay.btmpBase := by
          dsimp only [rowA]; simp only [FPLayout.btmpBase]
          have : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi_k
          rw [Nat.add_mul, one_mul] at this; omega
        omega)))
  have hbtmp_le_end : lay.btmpBase ≤ lay.sbEnd := by
    simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega
  have hB_s6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro r c hr hc
    have hlo_c : c * FP_L_B + FP_L_B ≤ k * FP_L_B := by
      have := Nat.mul_le_mul_right FP_L_B hc; rw [Nat.succ_mul] at this; omega
    have hstride_eq : lay.bStride = k * (8 * FP_L_B) := by simp only [FPLayout.bStride]; ring
    have hrow_lt_end : ∀ (rr : Nat), rr < k → ∀ t < FP_L_B, lay.bAddr rr c + 8 * t < lay.sbEnd := fun rr hrr t ht => by
      have hrc : rr * k + c + 1 ≤ k * k := by
        have : rr * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hrr
        omega
      have h1 : (rr * k + c) * FP_L_B + t < k * k * FP_L_B := by
        have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
      have heq1 : lay.bAddr rr c + 8 * t = lay.bBase + 8 * ((rr * k + c) * FP_L_B + t) := by
        simp only [FPLayout.bAddr, FPLayout.bStride]; ring
      have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
        simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
      omega
    by_cases hri : r = i
    · subst hri
      have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr (r - 1) c) FP_L_B := by
        apply getS_of_rdW_eq'; intro t ht
        have haddrA : lay.bAddr r c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
          dsimp only [rowA]; simp only [FPLayout.bAddr]; ring
        have haddrB : lay.bAddr (r - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
          dsimp only [rowB]; simp only [FPLayout.bAddr]; ring
        rw [haddrA, haddrB, (hsw6 (c * FP_L_B + t) (by omega)).1, rdW_of_mem_eq hm5_1 _, ← haddrB, hdm1_lt _ (hrow_lt_end (r - 1) (by omega) t ht)]
      rw [h1, hB_mem (r - 1) c (by omega) hc]
      dsimp only [B', rowSwap]; simp
    · by_cases hrim1 : r = i - 1
      · subst hrim1
        have h1 : getS s6 (lay.bAddr (i - 1) c) FP_L_B = getS s (lay.bAddr i c) FP_L_B := by
          apply getS_of_rdW_eq'; intro t ht
          have haddrA : lay.bAddr i c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
            dsimp only [rowA]; simp only [FPLayout.bAddr]; ring
          have haddrB : lay.bAddr (i - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
            dsimp only [rowB]; simp only [FPLayout.bAddr]; ring
          rw [haddrB, haddrA, (hsw6 (c * FP_L_B + t) (by omega)).2, rdW_of_mem_eq hm5_1 _, ← haddrA, hdm1_lt _ (hrow_lt_end i hi_k t ht)]
        rw [h1, hB_mem i c hi_k hc]
        dsimp only [B', rowSwap]; simp
      · have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr r c) FP_L_B := by
          apply getS_congr; intro t ht
          have hlt64 : lay.bAddr r c + 8 * t < 2 ^ 64 := by have := (lay.bAddr_ok hr hc).lt_pow64; omega
          have hnb : ¬InRange (lay.bAddr r c + 8 * t) rowB (rowB + lay.bStride) := by
            intro h; simp only [InRange, FPLayout.bAddr] at h; dsimp only [rowB] at h
            by_cases hlt : r < i - 1
            · have hle : (r + 1) * lay.bStride ≤ (i - 1) * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at hle
              have : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                rw [Nat.add_mul, one_mul] at hc1; omega
              omega
            · have hge : i * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              have hi_eq : i * lay.bStride = (i - 1) * lay.bStride + lay.bStride := by
                have := Nat.sub_add_cancel hi1
                calc i * lay.bStride = (i - 1 + 1) * lay.bStride := by rw [this]
                  _ = (i - 1) * lay.bStride + lay.bStride := by ring
              omega
          have hna : ¬InRange (lay.bAddr r c + 8 * t) rowA (rowA + lay.bStride) := by
            intro h; simp only [InRange, FPLayout.bAddr] at h; dsimp only [rowA] at h
            by_cases hlt : r < i
            · have hle : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ hlt
              rw [Nat.add_mul, one_mul] at hle
              have : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                have hc1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                rw [Nat.add_mul, one_mul] at hc1; omega
              omega
            · have hge : (i + 1) * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at hge; omega
          rw [hfr6 _ hlt64 hnb hna, rdW_of_mem_eq hm5_1 _, hdm1_lt _ (hrow_lt_end r hr t ht)]
        rw [h1, hB_mem r c hr hc]
        dsimp only [B', rowSwap]
        have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hi_k⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h64_6 : rdW s6 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem6_1 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega),
        hdm1_lt (lay.sb + 64) (by simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64]
  have htone_6 : getS s6 (lay.slot 20) FP_L_W = 1 := by
    have hb_le : lay.bBase ≤ lay.sbEnd := by
      simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega
    rw [hmem6_1.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
          (fun t ht => by simp only [InRange, FPLayout.slot, FPLayout.bBase]; omega),
        getS_congr fun t ht => hdm1_lt _ (by simp only [FPLayout.slot, FPLayout.bBase] at *; omega), htone]
  -- Helper: given `MemExcept s1 sf (FPLLPLoopMod lay)`, build `HasSDStack`, `MemExcept s sf (FPLLPLoopHookMod dlay)`, and `DirtyTrack`!
  have hmk_hook : ∀ (sf : State), MemExcept s1 sf (FPLLPLoopMod lay) →
      MemExcept s sf (FPLLPLoopHookMod dlay) ∧
      HasSDStack dlay sp frs sf ∧
      DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B B' s sf := by
    intro sf hmem1_f
    refine ⟨(hdm1.mono fun _ h => Or.inr h).trans (hmem1_f.mono fun _ h => Or.inl h),
      hasSDStack_of_fpllpLoopMod hstk1 hmem1_f, ?_⟩
    intro slot hsl
    have hdir_f : rdW sf (dlay.frameDirty slot.val) = rdW s1 (dlay.frameDirty slot.val) :=
      frameDirty_eq_of_fpllpLoopMod hmem1_f slot
    let fr := frs slot
    by_cases hhit : i = fr.base ∨ i = fr.cut ∨ i = fr.stop
    · have h1 := (hdir1 slot hsl).1 hhit
      refine ⟨fun _ => hdir_f.trans h1, fun _ => Or.inr ⟨hdir_f.trans h1, i, hi_k.le, hhit, hbD_drop_i⟩⟩
    · have hmiss : i ≠ fr.base ∧ i ≠ fr.cut ∧ i ≠ fr.stop :=
        ⟨fun h => hhit (Or.inl h), fun h => hhit (Or.inr (Or.inl h)), fun h => hhit (Or.inr (Or.inr h))⟩
      have heq_d := (hdir1 slot hsl).2 hmiss
      refine ⟨fun hs1 => (hdir_f.trans heq_d).trans hs1, fun hs0 => Or.inl ⟨(hdir_f.trans heq_d).trans hs0, ?_⟩⟩
      intro r hr hrm
      have hne_ri : r ≠ i := by
        rcases hrm with rfl|rfl|rfl
        · exact hmiss.1.symm
        · exact hmiss.2.1.symm
        · exact hmiss.2.2.symm
      exact ⟨bD_rowSwap_adj_ne B hi1 hi_k hr hne_ri, prefixSpanEqB_rowSwap_adj_ne B hi1 hi_k hr hne_ri⟩
  -- 1268..1270: LD x5, 64(x21); LI x6, 1; BEQ x5, x6, fl_sw1 (1274)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 1268) (addr := lay.sb + 64) (by omega) hpc6 dec_1268
    (by rw [hregs6.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_li_nat_ex (idx := 1269) (rd := .x6) (rd_nat := 1)
    (by omega) hpc7 dec_1269 (by decide) (by decide) (by decide)
  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 i := (hr8 .x5 (by decide)).trans (hx5_7.trans h64_6)
  have hm8_6 : s8.mem = s6.mem := hm8.trans hm7
  have hregs8 : FPRegs lay s8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2).trans (hr7 r hne.1)) hregs6
  have hr_pre := (((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo ((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8))
  by_cases hi_eq1 : i = 1
  · -- Branch i = 1: BEQ taken -> 1274..1287: recompute D[0] = gram(0, 0) * 2^P; J fl_lp (983)
    have hi'_eq : i' = 1 := by dsimp only [i']; simp [hi_eq1]
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 1270) (target := 1274) (by omega) hpc8 dec_1270
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hi_eq1, hpc8]
        simp only [beq_self_eq_true, ite_true]
        exact congrArg (s8.setPC) (pc_branch_fwd (idx := 1270) (off := 16) (target := 1274) (by decide) (by omega)))
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_li_nat_ex (idx := 1274) (rd := .x10) (rd_nat := 0)
      (by omega) hpca1 dec_1274 (by decide) (by decide) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 1275) (rd := .x11) (rd_nat := 0)
      (by omega) hpca2 dec_1275 (by decide) (by decide) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (s := a3)
      (idx := 1276) (target := 792) (rd := .x1) (by omega) hpca3 dec_1276
      (pc_jal_bwd (idx := 1276) (off := 2095216) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hma4_s6 : a4.mem = s6.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans hm8_6)))
    have hregs_a4 : FPRegs lay a4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra4 r hne.2.2).trans ((hra3 r hne.2.1).trans ((hra2 r hne.1).trans (hra1 r)))) hregs8
    obtain ⟨a5, ra5, hpca5, hregs_a5, hmem_a5, hgram_a5⟩ := run_fp_gram_dot lay B' (ra := 0) (rb := 0) (ret := 1277)
      (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (p.entry_abs_le hrows') (p.gram_sum_fit_k hkN) hpca4 hx1_a4
      ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))
      ((hra4 .x11 (by decide)).trans hx11_a3) hregs_a4
      (fun r c hr hc => by rw [getS_of_mem_eq hma4_s6 _ _]; exact hB_s6 r c hr hc)
    -- 1277..1279: bi_zero(dAddr 0, FP_P_WORDS)
    obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_addi_nat_ex (idx := 1277) (rd := .x10) (off := 0)
      (by omega) hpca5 dec_1277 hregs_a5.hx23 (by decide) (by decide) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_li_nat_ex (idx := 1278) (rd := .x11) (rd_nat := FP_P_WORDS)
      (by omega) hpca6 dec_1278 (by decide) (by decide) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (s := a7)
      (idx := 1279) (target := 91) (rd := .x1) (by omega) hpca7 dec_1279
      (pc_jal_bwd (idx := 1279) (off := 2092400) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hd0_ok := lay.dAddr_ok (by omega : 0 < k)
    have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
      simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
    have hregs_a8 : FPRegs lay a8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra8 r hne.2.2).trans ((hra7 r hne.2.1).trans (hra6 r hne.1))) hregs_a5
    obtain ⟨a9, ra9, hpca9, hreg_a9, hmem_a9, hzero_a9⟩ := run_bi_zero (regions := regions) (s := a8)
      (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 1280) hd0_lo_ok
      (by have := p.hW_lt; omega) (by omega) hpca8 hx1_a8
      (((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6)).trans (by simp [FPLayout.dAddr]))
      ((hra8 .x11 (by decide)).trans hx11_a7)
    have hregs_a9 : FPRegs lay a9 := FPRegs.of_leaf hreg_a9 hregs_a8
    have hma8_a5 : a8.mem = a5.mem := hma8.trans (hma7.trans hma6)
    -- 1280..1286: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_li_nat_ex (idx := 1280) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpca9 dec_1280 (by decide) (by decide) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_add_nat_ex (idx := 1281) (rd := .x10)
      (by omega) hpcb1 dec_1281 ((hrb1 .x23 (by decide)).trans hregs_a9.hx23) hx5_b1 (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_li_nat_ex (idx := 1282) (rd := .x11) (rd_nat := 15)
      (by omega) hpcb2 dec_1282 (by decide) (by decide) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_mul_nat_ex (idx := 1283) (rd := .x11)
      (by omega) hpcb3 dec_1283 hx11_b3
      ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hregs_a9.hx18))) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_add_nat_ex (idx := 1284) (rd := .x11)
      (by omega) hpcb4 dec_1284
      ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hregs_a9.hx22)))) hx11_b4 (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_li_nat_ex (idx := 1285) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpcb5 dec_1285 (by decide) (by decide) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6)
      (idx := 1286) (target := 99) (rd := .x1) (by omega) hpcb6 dec_1286
      (pc_jal_bwd (idx := 1286) (off := 2092404) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hmb7_a9 : b7.mem = a9.mem := hmb7.trans (hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1)))))
    have hregs_b7 : FPRegs lay b7 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrb7 r hne.2.2.2.2).trans ((hrb6 r hne.2.2.2.1).trans ((hrb5 r hne.2.2.1).trans
          ((hrb4 r hne.2.2.1).trans ((hrb3 r hne.2.2.1).trans ((hrb2 r hne.2.1).trans (hrb1 r hne.1))))))) hregs_a9
    have hd0_hi_ok : BufOk regions (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
      hd0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
    have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
    have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false := by
      simpa using (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
    obtain ⟨b8, rb8, hpcb8, hreg_b8, hmem_b8, hcp_b8⟩ := run_bi_copy (regions := regions) (s := b7)
      (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 1287)
      hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcb7 hx1_b7
      (((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans hx10_b2))))).trans (by simp [FPLayout.dAddr]))
      ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans hx11_b5))
      ((hrb7 .x12 (by decide)).trans hx12_b6)
    have hregs_b8 : FPRegs lay b8 := FPRegs.of_leaf hreg_b8 hregs_b7
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := b8)
      (idx := 1287) (target := 983) (by omega) hpcb8 dec_1287
      (pc_jal_bwd (idx := 1287) (off := 2095936) (target := 983) (by decide) (by decide) (by omega) (by omega))
    have hd0_val : getS sf (lay.dAddr 0) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
      have hlo : getU b8 (lay.dAddr 0) FP_P_WORDS = 0 := by
        rw [hmem_b8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
            getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hmb7_a9 _, hzero_a9]
      have hsf_b7 : getS b7 (lay.slot 15) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        rw [getS_of_mem_eq hmb7_a9 _ _,
            hmem_a9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)),
            getS_of_mem_eq hma8_a5 _ _, hgram_a5]
      have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
          gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
        have h1 := p.gramMat_abs_le hrows' ⟨0, by omega⟩ ⟨0, by omega⟩
        have h2 : |(gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          have h3 : (k : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
            unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k hkN
          exact lt_of_le_of_lt h1 h3
        have hI := int_abs_lt_pow2_of_rat' h2
        exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
      have hhi : getS b8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
        rw [hcp_b8.2, ← hsf_b7]
        exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_b7]; exact hg_fit.1) (by rw [hsf_b7]; exact hg_fit.2)
      rw [getS_of_mem_eq hmf _ _, getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
    have hmem_s6_sf : MemExcept s6 sf (fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
      let P1 : Nat → Prop := fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
      have h1 : MemExcept a4 a5 P1 := hmem_a5.mono fun _ h => Or.inl h
      have h2 : MemExcept a8 a9 P1 := (MemExcept.of_memOnlyIn_range hmem_a9).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      have h3 : MemExcept b7 b8 P1 := (MemExcept.of_memOnlyIn_range hmem_b8).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      exact (((MemExcept.of_mem_eq hma4_s6 _).trans h1).trans ((MemExcept.of_mem_eq hma8_a5 _).trans h2)).trans
        (((MemExcept.of_mem_eq hmb7_a9 _).trans h3).trans (MemExcept.of_mem_eq hmf _))
    have hmem_1_sf : MemExcept s1 sf (FPLLPLoopMod lay) :=
      (hmem6_1.mono fun a h => by
        right; right; right
        simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase] at h ⊢; omega).trans
        (hmem_s6_sf.mono fun a h => by
          rcases h with h | h
          · exact fpGramMod_to_fpllpLoopMod lay h
          · right; right; right
            have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
    obtain ⟨hmem_all, hstk_f, hdt_f⟩ := hmk_hook sf hmem_1_sf
    let D' : Nat → Int := fun a => if a = 0 then gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P else D a
    have hinv' : FPCholeskyInvGap B' MU D' lo Cg 1 FP_P p.alpha := {
      hi := by omega
      hdet := hdet'
      halpha_ge := inv.halpha_ge
      halpha_le := inv.halpha_le
      hC_ge := inv.hC_ge
      hP_big := inv.hP_big
      hmu := fun _ _ ha hb => by omega
      hlov := fun _ ha _ => by omega
      hlov_mu := fun _ ha _ => by omega
      hgap := fun hlo0 _ => by omega
      hD_err := fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0
        have hgs0 : gsSqQ B' 0 (by omega) = (gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
          rw [← gsR_self B' hdet' (by omega), gsR_eq_cholesky B' (by omega) (by omega)]
          simp
        dsimp only [D']; simp only [ite_true]
        push_cast
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        rw [mul_div_cancel_right₀ _ hP_pos.ne', hgs0, sub_self, abs_zero, ← hgs0]
        have h0 := (bStar_props B' hdet' 0 (by omega)).2.1.le
        exact mul_nonneg (mul_nonneg (mul_nonneg (gapFac_pos inv.hC_ge).le (by norm_num)) (by positivity)) h0
      hMU_err := fun _ _ ha hb => by omega }
    have hr_a := ((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo ra5
    have hr_a2 := (((GuardedRunsLe.of_exact ra6).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo ra9
    have hr_b := (((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo (GuardedRunsLe.of_exact rb7)).thenDo rb8 |>.thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D', (((hr_pre.thenDo hr_a).thenDo hr_a2).thenDo hr_b).mono (by unfold cySwap; omega) (by unfold cySwap; omega),
      hpcf, FPRegs.of_sregs (fun r _ => hrf r) hregs_b8, hmem_all, hstk_f, hdt_f,
      by omega, by omega, by omega,
      by rw [hi'_eq, hmem_s6_sf (lay.sb + 64) (by omega) (fun h => by
            rcases h with h | h
            · exact not_fpLovMod_hdr lay (Or.inr (Or.inl rfl)) (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega), h64_6, hi_eq1],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht h => by
            rcases h with h | h
            · exact not_fpLovMod_tone lay ht (Or.inr (Or.inl (Or.inr (Or.inl h))))
            · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
          rcases h with h | h
          · exact not_fpLovMod_bAddr lay hr hc ht (Or.inr (Or.inl (Or.inr (Or.inl h))))
          · have hrc : r * k + c + 1 ≤ k * k := by
              have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
              omega
            have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
              have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
            have hhi : lay.bAddr r c + 8 * t < lay.dBase := by
              have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                simp only [FPLayout.bAddr, FPLayout.bStride]; ring
              have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
              simp only [FPLayout.dBase]; omega
            simp only [InRange, FPLayout.dAddr] at h; omega), hB_s6 r c hr hc],
      fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0; dsimp only [D']; simp only [ite_true]; exact hd0_val,
      fun a b ha hb => by omega⟩
  · -- Branch i > 1: BEQ not taken -> 1271..1273: f_i := i - 1; J fl_lp (983)
    have hi'_eq : i' = i - 1 := by dsimp only [i']; simp [hi_eq1]
    have hne_bv : (BitVec.ofNat 64 i == BitVec.ofNat 64 1) = false := by
      cases h : (BitVec.ofNat 64 i == BitVec.ofNat 64 1)
      · rfl
      · exfalso
        have heq := eq_of_beq h
        have hv := congrArg BitVec.toNat heq
        rw [bv64_toNat_eq (by have := p.hN_lt; omega), bv64_toNat_eq (by decide)] at hv; omega
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 1270) (target := 1271) (by omega) hpc8 dec_1270
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hne_bv, hpc8, pc_add4]; rfl)
    obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_addi_neg1_ex (idx := 1271) (rd := .x5)
      (by omega) hpca1 dec_1271 ((hra1 .x5).trans hx5_8) (by omega) (by have := p.hN_lt; omega) (by decide)
    obtain ⟨a3, ra3, hpca3, hwr_a3, hfr_a3, hra3⟩ := step_sd_ex (regions := regions) (s := a2)
      (idx := 1272) (addr := lay.sb + 64) (by omega) hpca2 dec_1272
      (by rw [(hra2 .x21 (by decide)).trans ((hra1 .x21).trans hregs8.hx21),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := a3)
      (idx := 1273) (target := 983) (by omega) hpca3 dec_1273
      (pc_jal_bwd (idx := 1273) (off := 2095992) (target := 983) (by decide) (by decide) (by omega) (by omega))
    have hmem_s6_sf : MemExcept s6 sf (fun a => a = lay.sb + 64) :=
      ((MemExcept.of_mem_eq (hma2.trans (hma1.trans hm8_6)) _).trans
        (fun a ha hnot => hfr_a3 a ha hnot)).trans (MemExcept.of_mem_eq hmf _)
    have hmem_1_sf : MemExcept s1 sf (FPLLPLoopMod lay) :=
      (hmem6_1.mono fun a h => by
        right; right; right
        simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase] at h ⊢; omega).trans
        (hmem_s6_sf.mono fun a h => by left; exact h)
    obtain ⟨hmem_all, hstk_f, hdt_f⟩ := hmk_hook sf hmem_1_sf
    have hinv' : FPCholeskyInvGap B' MU D lo Cg (i - 1) FP_P p.alpha :=
      fpCholeskyInvGap_of_prefix_eq inv (by omega) hdet' (fun a ha => by
        funext c; dsimp only [B', rowSwap]
        have hne1 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi_k⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2])
    have hr_tail := (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D, (hr_pre.thenDo hr_tail).mono (by unfold cySwap; omega) (by unfold cySwap; omega),
      hpcf, FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hrf r).trans ((hra3 r).trans ((hra2 r hne5).trans (hra1 r)))) hregs8,
      hmem_all, hstk_f, hdt_f, by omega, by omega, by omega,
      by rw [hi'_eq, rdW_of_mem_eq hmf _, hwr_a3, hx5_a2],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega), hB_s6 r c hr hc],
      fun a ha => by
        have hda_lt : ∀ t < FP_L_W, lay.dAddr a + 8 * t < lay.sbEnd := fun t ht => by
          have h1 : (a + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, one_mul] at h1
          simp only [FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase]; omega
        rw [hmem_s6_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_1.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.dAddr, FPLayout.dBase]; omega),
            getS_congr fun t ht => hdm1_lt _ (hda_lt t ht),
            hD_mem a (by omega)],
      fun a b ha hb => by
        have hmu_lt : ∀ t < FP_L_MU, lay.muAddr a b + 8 * t < lay.sbEnd := fun t ht => by
          have htri : lay.muTriIdx a b + 1 ≤ k * (k - 1) / 2 := by
            unfold FPLayout.muTriIdx
            have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
              have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
                cases a with | zero => omega | succ n => simp; ring
              rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
            have hle : (a + 1) * a / 2 ≤ k * (k - 1) / 2 :=
              Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            omega
          have h1 := Nat.mul_le_mul_right (8 * FP_L_MU) htri
          rw [Nat.add_mul, one_mul] at h1
          simp only [FPLayout.muAddr, FPLayout.sbEnd]; omega
        rw [hmem_s6_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_1.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase]; omega),
            getS_congr fun t ht => hdm1_lt _ (hmu_lt t ht),
            hMU_mem a b (by omega) hb]⟩


-- =====================================================================
-- 5. Verified `fl_pass` (`1288..1318` -> `983` `fl_lp`)
-- =====================================================================

/-- Copy/truncate loop `fl_cmu` (`1290..1308` -> `1309`): writes `MU_row[0..i-1]` into `MU[i][0..i-1]`. -/
private theorem fl_cmu_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (MU_row : Nat → Int) {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (hMU_fit : ∀ t < i, -(2 ^ (64 * FP_L_MU - 1) : Int) ≤ MU_row t ∧ MU_row t < 2 ^ (64 * FP_L_MU - 1)) :
    ∀ (rem j : Nat) (s : State),
      (hjr : j + rem = i) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_cmu) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 j →
      (∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) →
      (∀ t < j, getS s (lay.muAddr i t) FP_L_MU = MU_row t) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (25 + (7 + 9 * FP_L_W)) + 3) (rem * (25 + (7 + 9 * FP_L_W)) + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_cmud) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) ∧
        (∀ t < i, getS sf (lay.muAddr i t) FP_L_MU = MU_row t) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hi_lt63 : i < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hMU_pos : 0 < FP_L_MU := by have := p.hP_words_pos; have := p.hP_lt_LMU; omega
  have hMU_le_W : FP_L_MU ≤ FP_L_W := p.hLMU_le_W
  have hmax : max FP_L_W FP_L_MU = FP_L_W := Nat.max_eq_left hMU_le_W
  intro rem
  induction rem with
  | zero =>
    intro j s hjr hpc hregs h64 h80 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1290) (addr := lay.sb + 80) (by omega) hpc dec_1290
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1291) (addr := lay.sb + 64) (by omega) hpc1 dec_1291
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1292) (target := 1309) (by omega) hpc2 dec_1292
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2, rdW_of_mem_eq hm1 _, h64,
          bv64_bge_true_of_ge (i := j) (L := i) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 1292) (off := 68) (target := 1309) (by decide) (by omega)))
    have hm3_s : s3.mem = s.mem := hm3.trans (hm2.trans hm1)
    have hregs3 : FPRegs lay s3 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 r).trans ((hr2 r hne.2).trans (hr1 r hne.1))) hregs
    refine ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono (by omega) (by omega),
      hpc3, hregs3, MemExcept.of_mem_eq hm3_s _,
      fun t ht => by rw [getS_of_mem_eq hm3_s _ _]; exact hdone t (by omega)⟩
  | succ rem ih =>
    intro j s hjr hpc hregs h64 h80 hMUr hdone
    have hji : j < i := by omega
    have hmu_ok := lay.muAddr_ok hi hji
    have hmur_ok := (lay.muRowAddr_ok (by omega : j < k)).toRead
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1290) (addr := lay.sb + 80) (by omega) hpc dec_1290
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1291) (addr := lay.sb + 64) (by omega) hpc1 dec_1291
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 j := (hr2 .x5 (by decide)).trans (hx5_1.trans h80)
    have hx6_2' : s2.getReg .x6 = BitVec.ofNat 64 i := hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1292) (target := 1293) (by omega) hpc2 dec_1292
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_2, hx6_2', bv64_bge_false_of_lt hji hi_lt63, hpc2, pc_add4]; rfl)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 1293) (rd := .x7)
      (by omega) hpc3 dec_1293 ((hr3 .x6).trans hx6_2') hi1 (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 1294) (rd := .x7)
      (by omega) hpc4 dec_1294 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans hx6_2')) hx7_4 (by decide)
    have hprod_lt64 : i * (i - 1) < 2 ^ 64 := by
      have h1 : i < 2 ^ 20 := by have := lay.hkN; have := p.hN_lt; omega
      have : i * (i - 1) ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 1295) (rd := .x7)
      (by omega) hpc5 dec_1295 hx7_5 hprod_lt64 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 1296) (rd := .x7)
      (by omega) hpc6 dec_1296 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2)))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (idx := 1297) (rd := .x10) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_1297 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 1298) (rd := .x7)
      (by omega) hpc8 dec_1298 ((hr8 .x7 (by decide)).trans hx7_7) hx10_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_nat_ex (idx := 1299) (rd := .x10)
      (by omega) hpc9 dec_1299
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_mul_nat_ex (idx := 1300) (rd := .x28)
      (by omega) hpc10 dec_1300
      ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2))))))))
      ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))))))))) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 1301) (rd := .x11)
      (by omega) hpc11 dec_1301
      ((hr11 .x25 (by decide)).trans ((hr10 .x25 (by decide)).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans hregs.hx25)))))))))))
      hx28_11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_li_nat_ex (idx := 1302) (rd := .x12) (rd_nat := FP_L_W)
      (by omega) hpc12 dec_1302 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_li_nat_ex (idx := 1303) (rd := .x13) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_1303 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
      (idx := 1304) (target := 773) (rd := .x1) (by omega) hpc14 dec_1304
      (pc_jal_bwd (idx := 1304) (off := 2095028) (target := 773) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm15_s : s15.mem = s.mem :=
      hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))))))))
    have hregs15 : FPRegs lay s15 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x28 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr15 r hne.2.2.2.2.2.2.2.2).trans ((hr14 r hne.2.2.2.2.2.2.1).trans ((hr13 r hne.2.2.2.2.2.1).trans
          ((hr12 r hne.2.2.2.2.1).trans ((hr11 r hne.2.2.2.2.2.2.2.1).trans ((hr10 r hne.2.2.2.1).trans
            ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans ((hr6 r hne.2.2.1).trans
              ((hr5 r hne.2.2.1).trans ((hr4 r hne.2.2.1).trans ((hr3 r).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))))))))))))) hregs
    have hmur_hi : lay.muRowAddr j + 8 * FP_L_W ≤ lay.muAddr i j := by
      have h1 : (j + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1
      simp only [FPLayout.muRowAddr, FPLayout.muAddr, FPLayout.muBase]; omega
    obtain ⟨s16, r16, hpc16, hreg16, hmem16, _, hsext16_le, hsext16_lt⟩ := run_bi_sext (regions := regions) (s := s15)
      (dst := lay.muAddr i j) (src := lay.muRowAddr j) (Ls := FP_L_W) (Ld := FP_L_MU) (ret := 1305)
      hmu_ok hmur_ok (Or.inr (Or.inr hmur_hi)) hW_pos hMU_pos (by have := p.hW_lt; omega) (by have := p.hW_lt; omega) (by omega)
      hpc15 hx1_15
      (((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))))).trans (by simp [FPLayout.muAddr, FPLayout.muTriIdx]))
      (((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12))).trans (by simp [FPLayout.muRowAddr]))
      ((hr15 .x12 (by decide)).trans ((hr14 .x12 (by decide)).trans hx12_13))
      ((hr15 .x13 (by decide)).trans hx13_14)
    have hregs16 : FPRegs lay s16 := FPRegs.of_leaf hreg16 hregs15
    have hmu_val16 : getS s16 (lay.muAddr i j) FP_L_MU = MU_row j := by
      have hsrc : getS s15 (lay.muRowAddr j) FP_L_W = MU_row j := by
        rw [getS_of_mem_eq hm15_s _ _]; exact hMUr j hji
      by_cases heq : FP_L_W ≤ FP_L_MU
      · rw [hsext16_le heq, hsrc]
      · rw [hsext16_lt (by omega) (by rw [hsrc]; exact (hMU_fit j hji).1) (by rw [hsrc]; exact (hMU_fit j hji).2), hsrc]
    -- 1305..1308: f_j := j + 1; J fl_cmu (1290)
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 1305) (addr := lay.sb + 80) (by omega) hpc16 dec_1305
      (by rw [hregs16.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_16 : rdW s16 (lay.sb + 80) = BitVec.ofNat 64 j := by
      rw [hmem16.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm15_s _, h80]
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (idx := 1306) (rd := .x5) (off := 1)
      (by omega) hpc17 dec_1306 (hx5_17.trans h80_16) (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hwr19, hfr19, hr19⟩ := step_sd_ex (regions := regions) (s := s18)
      (idx := 1307) (addr := lay.sb + 80) (by omega) hpc18 dec_1307
      (by rw [(hr18 .x21 (by decide)).trans ((hr17 .x21 (by decide)).trans hregs16.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_j_ex (regions := regions) (s := s19)
      (idx := 1308) (target := 1290) (by omega) hpc19 dec_1308
      (pc_jal_bwd (idx := 1308) (off := 2097080) (target := 1290) (by decide) (by decide) (by omega) (by omega))
    have hregs20 : FPRegs lay s20 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr20 r).trans ((hr19 r).trans ((hr18 r hne5).trans (hr17 r hne5)))) hregs16
    have hmem_step : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) := by
      have h1 : MemExcept s s16 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        (MemExcept.of_mem_eq hm15_s _).trans ((MemExcept.of_memOnlyIn_range hmem16).mono fun a ha => by
          right; simp only [InRange, FPLayout.muAddr, FPLayout.muTriIdx] at ha ⊢
          have heq : (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) = (i * (i - 1) / 2 + j) * (8 * FP_L_MU) + 8 * FP_L_MU := by ring
          omega)
      have h2 : MemExcept s16 s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        ((MemExcept.of_mem_eq (hm18.trans hm17) _).trans
          (fun a halt hnot => hfr19 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm20 _)
      exact h1.trans h2
    have hmu_val20 : getS s20 (lay.muAddr i j) FP_L_MU = MU_row j := by
      have h1 : getS s20 (lay.muAddr i j) FP_L_MU = getS s16 (lay.muAddr i j) FP_L_MU := by
        apply getS_congr; intro w hw
        rw [rdW_of_mem_eq hm20 _, hfr19 (lay.muAddr i j + 8 * w) (by have := hmu_ok.lt_pow64; omega)
          (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
          rdW_of_mem_eq (hm18.trans hm17) _]
      rw [h1, hmu_val16]
    have hmem_step_wide : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) :=
      hmem_step.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.muAddr, FPLayout.muTriIdx] at ha ⊢
          have h1 : (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + i) * (8 * FP_L_MU) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (j + 1) s20 (by omega) hpc20 hregs20
      (by rw [hmem_step (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64])
      (by rw [rdW_of_mem_eq hm20 _, hwr19, hx5_18])
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h | h
          · simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · have h1 : (t + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.muRowAddr, FPLayout.muAddr, FPLayout.muBase] at h; omega)]
        exact hMUr t ht)
      (fun t ht => by
        by_cases htj : t = j
        · subst htj; exact hmu_val20
        · rw [hmem_step.getS_eq (lay.muAddr_ok hi (by omega)).lt_pow64 (fun w hw h => by
            rcases h with h | h
            · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.muAddr, FPLayout.muTriIdx] at h
              have h1 : (i * (i - 1) / 2 + t + 1) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + j) * (8 * FP_L_MU) :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone t (by omega))
    have hr1_15 := ((((((((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)
    have hr17_20 := (((GuardedRunsLe.of_exact r17).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)
    have hr_body := (hr1_15.thenDo r16).thenDo hr17_20
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [hmax, add_mul, one_mul]; omega) (by rw [hmax, add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.muAddr, FPLayout.muTriIdx] at ha ⊢
          have h1 : (i * (i - 1) / 2 + j) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) :=
            Nat.mul_le_mul_right _ (by omega)
          omega),
      hdonef⟩

/-- Full verified `fl_pass` (`1288..1318` -> `983` `fl_lp`): stores `MU[i][0..i-1]`, copies `R[i] -> D[i]`,
advances `i -> i + 1`, and extends `FPCholeskyInvGap` to `i + 1`! -/
theorem run_fl_pass_gap {regions : MemoryRegions} {k inL outL lo : Nat} {Cg : ℚ}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (R_i : Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInvGap B MU D lo Cg i FP_P p.alpha)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 501 / 1000)
    (hlov_i : i ≠ lo → gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi)
    (hlov_mu_i : i ≠ lo → (1 / p.alpha + (501 / 1000 : ℚ) ^ 2) * gsSqQ B (i - 1) (by omega) ≤
      gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega))
    (hgap_i : i = lo → gsSqQ B (i - 1) (by omega) ≤ Cg * p.alpha * gsSqQ B i hi)
    (hR_err : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      gapFac lo i Cg * 100 * ((163 / 50 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi)
    (hMUr_err : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i l hi (by omega)| ≤
        gapFac lo l Cg * 152 * ((163 / 50 : ℚ) ^ l / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass))
    (hregs : FPRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hRi_mem : getS s (lay.rAddr i) FP_L_W = R_i)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    let MU' : Nat → Nat → Int := fun a b => if a = i ∧ b < i then MU_row b else MU a b
    let D' : Nat → Int := fun a => if a = i then R_i else D a
    ∃ sf : State, GuardedRunsLe regions s sf (cyPass k) (cyPass k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 (i + 1) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      FPCholeskyInvGap B MU' D' lo Cg (i + 1) FP_P p.alpha ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i + 1, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a b, a < i + 1 → b < a → getS sf (lay.muAddr a b) FP_L_MU = MU' a b) := by
  intro MU' D'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hMU_fit : ∀ t < i, -(2 ^ (64 * FP_L_MU - 1) : Int) ≤ MU_row t ∧ MU_row t < 2 ^ (64 * FP_L_MU - 1) := by
    intro t ht
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have hB : (163 / 50 : ℚ) ^ t ≤ (163 / 50 : ℚ) ^ k := pow_le_pow_right₀ (by norm_num) (by omega)
    have hgf := gapFac_le (lo := lo) (a := t) inv.hC_ge
    have h4 : gapFac lo t Cg * 152 * ((163 / 50 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
      rw [mul_div_assoc', div_le_iff₀ hP_pos]
      have hmul := mul_le_mul hgf hB (by positivity) (by linarith [inv.hC_ge])
      linarith [inv.hP_big]
    have hq : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| ≤ 1 := by
      have h1 := hMUr_err t ht
      have h2 := hmu_i t ht
      have htri := abs_sub_abs_le_abs_sub ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P) (gsMuQ B i t hi (by omega))
      linarith
    have hmu_le : |(MU_row t : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
      rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos] at hq; linarith
    have hlt : |(MU_row t : ℚ)| < (2 : ℚ) ^ (64 * FP_L_MU - 1) := by linarith [p.hMU_store_fit]
    have hI := int_abs_lt_pow2_of_rat' hlt
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  -- 1288..1289: LI x5, 0; SD x5, 80(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (s := s) (idx := 1288) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_1288 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 1289) (addr := lay.sb + 80) (by omega) hpc1 dec_1289
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    hs80w.1 hs80w.2.1 hs80w.2.2
  have hregs2 : FPRegs lay s2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr2 r).trans (hr1 r hne5)) hregs
  have hmem2 : MemExcept s s2 (fun a => a = lay.sb + 80) :=
    (MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, hMU_i3⟩ := fl_cmu_loop lay p MU_row hi1 hi hMU_fit i 0 s2 (by omega) hpc2 hregs2
    (by rw [hmem2 (lay.sb + 64) (by omega) (by omega), h64])
    (hwr2.trans hx5_1)
    (fun t ht => by
      rw [hmem2.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
      exact hMUr_mem t ht)
    (fun t ht => by omega)
  have hmem3_s : MemExcept s s3 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem2.mono fun _ h => Or.inl h).trans hmem3
  -- 1309..1314: bi_copy(dAddr i, rAddr i, FP_L_W)
  obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
    (idx := 1309) (addr := lay.sb + 64) (by omega) hpc3 dec_1309
    (by rw [hregs3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_3 : rdW s3 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem3_s (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4) (idx := 1310) (rd := .x5)
    (by omega) hpc4 dec_1310 (hx5_4.trans h64_3) ((hr4 .x18 (by decide)).trans hregs3.hx18) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5) (idx := 1311) (rd := .x10)
    (by omega) hpc5 dec_1311 ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans hregs3.hx23)) hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6) (idx := 1312) (rd := .x11)
    (by omega) hpc6 dec_1312 ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans hregs3.hx24)))
    ((hr6 .x5 (by decide)).trans hx5_5) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7) (idx := 1313) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_1313
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hregs3.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 1314) (target := 99) (rd := .x1) (by omega) hpc8 dec_1314
    (pc_jal_bwd (idx := 1314) (off := 2092292) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm9_3 : s9.mem = s3.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4))))
  have hregs9 : FPRegs lay s9 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr9 r hne.2.2.2.2).trans ((hr8 r hne.2.2.2.1).trans ((hr7 r hne.2.2.1).trans
        ((hr6 r hne.2.1).trans ((hr5 r hne.1).trans (hr4 r hne.1)))))) hregs3
  have hdi_ok := lay.dAddr_ok hi
  have hri_ok := (lay.rAddr_ok hi).toRead
  have hdi_lt_ri : lay.dAddr i + 8 * FP_L_W ≤ lay.rAddr i := by
    have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at h1
    simp only [FPLayout.dAddr, FPLayout.rAddr, FPLayout.rBase]; omega
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hcp10⟩ := run_bi_copy (regions := regions) (s := s9)
    (dst := lay.dAddr i) (src := lay.rAddr i) (L := FP_L_W) (ret := 1315)
    hdi_ok hri_ok (Or.inr (Or.inl hdi_lt_ri)) (by have := p.hW_lt; omega) (by omega) hpc9 hx1_9
    (((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6))).trans (by simp [FPLayout.dAddr]))
    (((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)).trans (by simp [FPLayout.rAddr]))
    ((hr9 .x12 (by decide)).trans (by simpa using hx12_8))
  have hregs10 : FPRegs lay s10 := FPRegs.of_leaf hreg10 hregs9
  -- 1315..1318: f_i := i + 1; J fl_lp (983)
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 1315) (addr := lay.sb + 64) (by omega) hpc10 dec_1315
    (by rw [hregs10.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem10.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
        rdW_of_mem_eq hm9_3 _, h64_3]
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11) (idx := 1316) (rd := .x5) (off := 1)
    (by omega) hpc11 dec_1316 (hx5_11.trans h64_10) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 1317) (addr := lay.sb + 64) (by omega) hpc12 dec_1317
    (by rw [(hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans hregs10.hx21),
      show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := s13)
    (idx := 1318) (target := 983) (by omega) hpc13 dec_1318
    (pc_jal_bwd (idx := 1318) (off := 2095812) (target := 983) (by decide) (by decide) (by omega) (by omega))
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans ((hr13 r).trans ((hr12 r hne5).trans (hr11 r hne5)))) hregs10
  have hmem_s3_sf : MemExcept s3 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) := by
    have h1 : MemExcept s3 s10 (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      (MemExcept.of_mem_eq hm9_3 _).trans ((MemExcept.of_memOnlyIn_range hmem10).mono fun _ ha => Or.inr ha)
    have h2 : MemExcept s10 sf (fun a => a = lay.sb + 64 ∨ InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
      ((MemExcept.of_mem_eq (hm12.trans hm11) _).trans
        (fun a halt hnot => hfr13 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
        (MemExcept.of_mem_eq hmf _)
    exact h1.trans h2
  have hmem_s_sf : MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 80 ∨
      InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W) ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem3_s.mono fun a h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h))).trans
      (hmem_s3_sf.mono fun a h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)))
  have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
    hmem_s_sf.mono fun a h => by
      rcases h with h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
      · right; right; right
        have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1
        simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
      · right; right; right
        have htri : lay.muTriIdx i i ≤ k * (k - 1) / 2 := by
          unfold FPLayout.muTriIdx
          have hstep : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
            have hprod : (i + 1) * i = i * (i - 1) + 2 * i := by
              cases i with | zero => omega | succ n => simp; ring
            rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
          rw [hstep]
          exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        have h1 : lay.muTriIdx i i * (8 * FP_L_MU) ≤ (k * (k - 1) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
        simp only [InRange, FPLayout.muAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
  have hinv' : FPCholeskyInvGap B MU' D' lo Cg (i + 1) FP_P p.alpha := {
    hi := by omega
    hdet := inv.hdet
    halpha_ge := inv.halpha_ge
    halpha_le := inv.halpha_le
    hC_ge := inv.hC_ge
    hP_big := inv.hP_big
    hmu := fun a b ha hb => by
      by_cases hai : a = i
      · subst hai; exact hmu_i b hb
      · exact inv.hmu a b (by omega) hb
    hlov := fun a ha hne => by
      by_cases hai : a + 1 = i
      · have hae : a = i - 1 := by omega
        subst hae; simpa [Nat.sub_add_cancel hi1] using hlov_i (by omega)
      · exact inv.hlov a (by omega) hne
    hlov_mu := fun a ha hne => by
      by_cases hai : a + 1 = i
      · have hae : a = i - 1 := by omega
        subst hae; simpa [Nat.sub_add_cancel hi1] using hlov_mu_i (by omega)
      · exact inv.hlov_mu a (by omega) hne
    hgap := fun hlo0 hlo_lt => by
      by_cases hloi : lo = i
      · subst hloi; exact hgap_i rfl
      · exact inv.hgap hlo0 (by omega)
    hD_err := fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hR_err
      · simp only [hai, ite_false]; exact inv.hD_err a (by omega)
    hMU_err := fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]; exact hMUr_err b hb
      · simp only [hai, false_and, ite_false]; exact inv.hMU_err a b (by omega) hb }
  have hdi_val : getS sf (lay.dAddr i) FP_L_W = R_i := by
    have h1 : getS sf (lay.dAddr i) FP_L_W = getS s10 (lay.dAddr i) FP_L_W := by
      apply getS_congr; intro w hw
      rw [rdW_of_mem_eq hmf _, hfr13 (lay.dAddr i + 8 * w) (by have := hdi_ok.lt_pow64; omega)
        (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        rdW_of_mem_eq (hm12.trans hm11) _]
    have hri_3 : getS s3 (lay.rAddr i) FP_L_W = R_i := by
      rw [hmem3_s.getS_eq hri_ok.lt_pow64 (fun w hw h => by
        rcases h with h|h
        · simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
        · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, one_mul] at h1
          simp only [InRange, FPLayout.rAddr, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase] at h; omega),
        hRi_mem]
    rw [h1, hcp10.2, getS_of_mem_eq hm9_3 _ _, hri_3]
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3
  have hr_mid := (((((((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10)
  have hr_post := (((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact rf)
  have hi_le_k : i ≤ k := hi.le
  have hcy_i : i * (25 + (7 + 9 * FP_L_W)) ≤ k * (25 + (7 + 9 * FP_L_W)) := Nat.mul_le_mul_right _ hi_le_k
  refine ⟨sf, ((hr_pre.thenDo hr_mid).thenDo hr_post).mono (by unfold cyPass; omega) (by unfold cyPass; omega),
    hpcf, hregs_f, hmem_all,
    by rw [rdW_of_mem_eq hmf _, hwr13, hx5_12],
    by rw [hmem_s_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega), htone],
    hinv',
    fun r c hr hc => by
      rw [hmem_s_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
        have hrc : r * k + c + 1 ≤ k * k := by
          have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
          omega
        have h1 : (r * k + c) * FP_L_B + w < k * k * FP_L_B := by
          have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
        have hhi : lay.bAddr r c + 8 * w < lay.dBase := by
          have heq1 : lay.bAddr r c + 8 * w = lay.bBase + 8 * ((r * k + c) * FP_L_B + w) := by
            simp only [FPLayout.bAddr, FPLayout.bStride]; ring
          have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
            simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
          simp only [FPLayout.dBase]; omega
        rcases h with h|h|h|h
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.dAddr] at h; omega
        · simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega), hB_mem r c hr hc],
    fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hdi_val
      · simp only [hai, ite_false]
        rw [hmem_s_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.dAddr] at h
            have h1 : (a + 1) * (8 * FP_L_W) ≤ i * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          · have h1 : (a + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.dAddr, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega),
          hD_mem a (by omega)],
    fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        rw [hmem_s3_sf.getS_eq (lay.muAddr_ok hi hb).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.dAddr, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega),
          hMU_i3 b hb]
      · simp only [hai, false_and, ite_false]
        rw [hmem_s_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.dAddr, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega
          · have htri : lay.muTriIdx a b + 1 ≤ lay.muTriIdx i 0 := by
              unfold FPLayout.muTriIdx
              have hstep : a * (a - 1) / 2 + a = (a + 1) * a / 2 := by
                have hprod : (a + 1) * a = a * (a - 1) + 2 * a := by
                  cases a with | zero => omega | succ n => simp; ring
                rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
              have hle : (a + 1) * a / 2 ≤ i * (i - 1) / 2 :=
                Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
              omega
            have h1 : (lay.muTriIdx a b + 1) * (8 * FP_L_MU) ≤ lay.muTriIdx i 0 * (8 * FP_L_MU) :=
              Nat.mul_le_mul_right _ htri
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.muAddr] at h; omega),
          hMU_mem a b (by omega) hb]⟩

-- =====================================================================
-- 6. Verified `fl_lp` & `fplll_run` (`967..1320`)
-- =====================================================================

private theorem fpllpLoopMod_of_srMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPSRMod lay a) : FPLLPLoopMod lay a := by
  have hslot20 : ∀ x, InRange x lay.tb (lay.slot 20) → FPLLPLoopMod lay x :=
    fun _ hx => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))))
  have hmuls : ∀ x, MulsHdr lay.sb x → FPLLPLoopMod lay x :=
    fun _ hx => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx)))))))))
  have h232 : ∀ x, x = lay.sb + 232 → FPLLPLoopMod lay x :=
    fun _ hx => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl hx))))))))
  rcases h with h | h
  · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · rcases h with h|h|h|h|h|h
    · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
    · exact h232 a h
    · exact hmuls a h
    · exact hslot20 a h
    · right; right; right
      simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
    · right; right; right
      simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega

private theorem swap_potential_step_q {d_num d_den s_rem : Nat} {phi phi' phiMin : ℚ}
    (hden : 0 < d_den) (hphiMin_pos : 0 < phiMin)
    (hdrop : (d_den : ℚ) * phi' < (d_num : ℚ) * phi)
    (hbnd : (d_num : ℚ) ^ (s_rem + 1) * phi < (d_den : ℚ) ^ (s_rem + 1) * phiMin) :
    (d_num : ℚ) ^ s_rem * phi' < (d_den : ℚ) ^ s_rem * phiMin := by
  have hdenQ : (0 : ℚ) < d_den := by exact_mod_cast hden
  by_cases hnum0 : d_num = 0
  · subst hnum0
    cases s_rem with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, pow_zero, one_mul] at hdrop ⊢
      have hphi'_lt : phi' < 0 := by nlinarith
      linarith
    | succ m =>
      simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero m), zero_mul]
      positivity
  · have hnum_pos : (0 : ℚ) < (d_num : ℚ) ^ s_rem := by
      have : (0 : ℚ) < d_num := by exact_mod_cast (show 0 < d_num by omega)
      positivity
    have hmul : (d_den : ℚ) * ((d_num : ℚ) ^ s_rem * phi') < (d_den : ℚ) * ((d_den : ℚ) ^ s_rem * phiMin) := by
      have h1 : (d_num : ℚ) ^ s_rem * ((d_den : ℚ) * phi') < (d_num : ℚ) ^ s_rem * ((d_num : ℚ) * phi) :=
        mul_lt_mul_of_pos_left hdrop hnum_pos
      have hL : (d_num : ℚ) ^ s_rem * ((d_den : ℚ) * phi') = (d_den : ℚ) * ((d_num : ℚ) ^ s_rem * phi') := by ring
      have hR : (d_num : ℚ) ^ s_rem * ((d_num : ℚ) * phi) = (d_num : ℚ) ^ (s_rem + 1) * phi := by
        rw [pow_succ]; ring
      have hD : (d_den : ℚ) ^ (s_rem + 1) * phiMin = (d_den : ℚ) * ((d_den : ℚ) ^ s_rem * phiMin) := by
        rw [pow_succ]; ring
      linarith
    exact lt_of_mul_lt_mul_left hmul hdenQ.le

/-- Generalized LLL loop `fl_lp` (`983..1319`, with `lbl_fplll_bound` and `lbl_fplll_lov_chk` hooks):
supports both global (`sp = 0, lo = 0, hi = k`) and `F[0]`-Local (`sp > 0, lo = F[0].base, hi = F[0].stop`)
reductions with exact `FPCholeskyInvGap`, `PrefixSpanEqB`, row preservation outside `[lo, hi)`,
`SpanOrDropB`, and `DirtyTrack` invariants! -/
private theorem fl_lp_loop_gen {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams)
    (sp lo hi : Nat) (Cg Sg phiMin : ℚ) (frs : Fin 5 → SDBoundaries)
    (B0 : Fin k → Fin k → Int)
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_hi : lo < hi) (hhi_k : hi ≤ k) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hphiMin_pos : 0 < phiMin)
    (hphi_lb : ∀ B' : Fin k → Fin k → Int, (Matrix.of B').det ≠ 0 →
      PrefixSpanEqB B0 B' lo (by omega) → PrefixSpanEqB B0 B' hi hhi_k → phiMin ≤ (lllPhiLocal B' lo hi : ℚ))
    (hgap_lb : ∀ B' : Fin k → Fin k → Int, (Matrix.of B').det ≠ 0 →
      PrefixSpanEqB B0 B' lo (by omega) → PrefixSpanEqB B0 B' hi hhi_k →
      (∀ a (ha : a < lo), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) →
      0 < sp → (hlo0 : 0 < lo) →
      gsSqQ B' (lo - 1) (by omega) ≤ Cg * p.alpha * gsSqQ B' lo (by omega)) :
    let lay := dlay.toFPLayout
    ∀ (budget swaps_rem i : Nat) (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      1 ≤ i → lo ≤ i → i ≤ hi →
      2 * swaps_rem + (hi - i) ≤ budget →
      PrefixSpanEqB B0 B lo (by omega) →
      PrefixSpanEqB B0 B hi hhi_k →
      (∀ a (ha : a < lo), B ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) →
      (∀ a (_ha : hi ≤ a) (hak : a < k), B ⟨a, hak⟩ = B0 ⟨a, hak⟩) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) →
      FPRegs lay s →
      HasSDStack dlay sp frs s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      getS s (lay.slot 20) FP_L_W = 1 →
      FPCholeskyInvGap B MU D lo Cg i FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ B r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) →
      (p.d_swap_num : ℚ) ^ swaps_rem * (lllPhiLocal B lo hi : ℚ) < (p.d_swap_den : ℚ) ^ swaps_rem * phiMin →
      (∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ a < i, getS s (lay.dAddr a) FP_L_W = D a) →
      (∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (budget * cyIter k + 28) (budget * cyIter k + 28) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPLLPLoopHookMod dlay) ∧
        HasSDStack dlay sp frs sf ∧
        SameRowLat Bf B ∧
        (∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B Bf m hm) ∧
        DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B Bf s sf ∧
        PrefixSpanEqB B0 Bf lo (by omega) ∧
        PrefixSpanEqB B0 Bf hi hhi_k ∧
        (∀ a (ha : a < lo), Bf ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
        (∀ a (_ha : hi ≤ a) (hak : a < k), Bf ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
        FPCholeskyInvGap Bf MUf Df lo Cg hi FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) ∧
        getS sf (lay.slot 20) FP_L_W = 1 ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ a < hi, getS sf (lay.dAddr a) FP_L_W = Df a) ∧
        (∀ a b, a < hi → b < a → getS sf (lay.muAddr a b) FP_L_MU = MUf a b) := by
  intro lay
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hhi_lt63 : hi < 2 ^ 63 := by have := p.hN_lt; omega
  have hS1_nnI : (0 : Int) ≤ (p.S1_nat : Int) := by exact_mod_cast (show 0 ≤ p.S1_nat by omega)
  intro budget
  induction budget with
  | zero =>
    intro swaps_rem i B MU D s _ _ _ hbud hpref_lo hpref_hi _ _ _ _ _ _ _ inv _ _ hphi _ _ _
    have hsw0 : swaps_rem = 0 := by omega
    subst hsw0
    have hlb := hphi_lb B inv.hdet hpref_lo hpref_hi
    simp only [pow_zero, one_mul] at hphi
    linarith
  | succ budget ih =>
    intro swaps_rem i B MU D s hi1 hlo_i hi_hi hbud hpref_lo hpref_hi hrows_lt_lo hrows_ge_hi
      hpc hregs hstk h64 htone inv hgs_le hrows hphi hB_mem hD_mem hMU_mem
    -- 983..984: LD x5, 64(x21); lbl_fplll_bound hook (`3700..3709`) -> 1319 (if i = hi) or 985 (if i < hi)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 983) (addr := lay.sb + 64) (by omega) hpc dec_983
      (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hregs1 : FPRegs lay s1 :=
      FPRegs.of_sregs (fun r hr => hr1 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs
    have hstk1 : HasSDStack dlay sp frs s1 := hasSDStack_of_fpllpLoopMod hstk (MemExcept.of_mem_eq hm1 _)
    obtain ⟨s2, r2, hm2, hregs2, hbd⟩ := run_hook_fplll_bound dlay hhi_def hi_hi hhi_lt63 hpc1 (hx5_1.trans h64) hregs1 hstk1
    have hm2_s : s2.mem = s.mem := hm2.trans hm1
    by_cases hihi_eq : i = hi
    · -- Termination: i = hi -> lbl_fl_done (1319)
      subst hihi_eq
      have hpc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_done) := by
        rcases hbd with ⟨_, hpc⟩ | ⟨hlt, _⟩
        · exact hpc
        · omega
      have hstk2 : HasSDStack dlay sp frs s2 := hasSDStack_of_fpllpLoopMod hstk (MemExcept.of_mem_eq hm2_s _)
      have hdt2 : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B B s s2 := fun slot _ =>
        ⟨fun h => (rdW_of_mem_eq hm2_s _).trans h, fun h0 => Or.inl ⟨(rdW_of_mem_eq hm2_s _).trans h0, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl B r hr⟩⟩⟩
      refine ⟨s2, B, MU, D, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by omega) (by omega),
        hpc2, hregs2, MemExcept.of_mem_eq hm2_s _, hstk2, sameRowLat_refl B,
        fun m hm => SpanOrDropB.refl _ _ B m hm, hdt2, hpref_lo, hpref_hi, hrows_lt_lo, hrows_ge_hi,
        inv, hgs_le, hrows,
        by rw [getS_of_mem_eq hm2_s _ _]; exact htone,
        fun r c hr hc => by rw [getS_of_mem_eq hm2_s _ _]; exact hB_mem r c hr hc,
        fun a ha => by rw [getS_of_mem_eq hm2_s _ _]; exact hD_mem a ha,
        fun a b ha hb => by rw [getS_of_mem_eq hm2_s _ _]; exact hMU_mem a b ha hb⟩
    · -- Loop body: i < hi
      have hi_lt_hi : i < hi := by omega
      have hi_k : i < k := by omega
      have hpc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 985) := by
        rcases hbd with ⟨heq, _⟩ | ⟨_, hpc⟩
        · omega
        · exact hpc
      have hsw_pos : 1 ≤ swaps_rem := by
        by_contra h0
        have hsw0 : swaps_rem = 0 := by omega
        subst hsw0
        have hlb := hphi_lb B inv.hdet hpref_lo hpref_hi
        simp only [pow_zero, one_mul] at hphi
        linarith
      -- 985..987: sb+88 := 0; JAL fp_chol_row(ret=988)
      obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 985) (rd := .x5) (rd_nat := 0)
        (by omega) hpc2 dec_985 (by decide) (by decide) (by decide)
      obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
        (idx := 986) (addr := lay.sb + 88) (by omega) hpc3 dec_986
        (by rw [(hr3 .x21 (by decide)).trans hregs2.hx21,
          show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
        hs88w.1 hs88w.2.1 hs88w.2.2
      obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4)
        (idx := 987) (target := 850) (rd := .x1) (by omega) hpc4 dec_987
        (pc_jal_bwd (idx := 987) (off := 2096604) (target := 850) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hregs5 : FPRegs lay s5 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr5 r hne.2).trans ((hr4 r).trans (hr3 r hne.1))) hregs2
      have hmem5_s : MemExcept s s5 (fun a => a = lay.sb + 88) :=
        ((MemExcept.of_mem_eq (hm3.trans hm2_s) _).trans (fun a halt hnot => hfr4 a halt hnot)).trans
          (MemExcept.of_mem_eq hm5 _)
      -- Unreduced Cholesky row (mode = 0)
      have hfit0 := p.chol_unred_fits_gap hkN hi_k inv hCg_le hSg1 hSg_le hCS hrows
      obtain ⟨s6, r6, hpc6, hregs6, hmem6, _, hMUr6⟩ := run_fp_chol_row lay B MU D hi_k (mode := 0) (ret := 988)
        (Or.inl rfl) (by omega) hS1_nnI (p.entry_abs_le hrows) (p.gram_sum_fit_k hkN) (p.gram_shift_fit_k hkN)
        hfit0.1 hfit0.2.1 hfit0.2.2.1 hfit0.2.2.2.1 hfit0.2.2.2.2.1 hpc5 hx1_5 hregs5
        (by rw [hmem5_s (lay.sb + 64) (by omega) (by omega), h64])
        (by rw [rdW_of_mem_eq hm5 _, hwr4, hx5_3])
        (fun r c hr hc => by rw [hmem5_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r c hr hc)
        (fun a ha => by rw [hmem5_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hD_mem a ha)
        (fun a b ha hb => by rw [hmem5_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem a b ha hb)
      have hmem6_s : MemExcept s s6 (FPLovMod lay) :=
        (hmem5_s.mono fun _ h => Or.inl h).trans (hmem6.mono fun _ h => Or.inr (Or.inl h))
      -- fl_ldtmp (988..1007 -> 1008)
      obtain ⟨s7, r7, hpc7, hregs7, hmem7, hbtmp7⟩ := run_fl_ldtmp lay p B hi_k hpc6 hregs6
        (by rw [hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
        (fun r c hr hc => by rw [hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht)]; exact hB_mem r c hr hc)
      -- fl_sr (1008..1141 -> 1142)
      obtain ⟨s8, B1, r8, hpc8, hregs8, hmem8, hlat1, hdet1, hpref1, htail1, hcomb1, hbD1, hred1, hbtmp8⟩ :=
        run_fl_sr_gap lay p B MU D (fpCholMU B MU D i FP_P hi_k) hi1 hi_k inv hCg_le hSg1 hSg_le hCS hrows
          (fun l hl => (hfit0.2.2.2.2.2 l hl).2.trans (by
            have hgf := gapFac_le (lo := lo) (a := l) inv.hC_ge
            have heq : gapFac lo l Cg * 603 * ((98 / 25 : ℚ) ^ l * (Sg * p.S1) / (2 : ℚ) ^ FP_P) =
                gapFac lo l Cg * (603 * ((98 / 25 : ℚ) ^ l * (Sg * p.S1) / (2 : ℚ) ^ FP_P)) := by ring
            rw [heq]; exact mul_le_mul_of_nonneg_right hgf (by have := p.hS1_ge; positivity)))
          hpc7 hregs7
          (by rw [hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                  hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
          (by rw [hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                  hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone])
          (fun r c hr hc => by
            rw [hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
              rcases h with h|h
              · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
              · have hrc : r * k + c + 1 ≤ k * k := by
                  have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                  omega
                have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
                  have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
                have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
                  have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                    simp only [FPLayout.bAddr, FPLayout.bStride]; ring
                  have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                    simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
                  omega
                simp only [InRange] at h; omega),
              hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht)]
            exact hB_mem r c hr hc)
          (fun a b ha hb => by
            rw [hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpLovMod_muAddr lay)]
            exact hMU_mem a b ha hb)
          hbtmp7
          (fun t ht => by
            rw [hmem7.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]
            exact hMUr6 t ht)
      -- Properties of B1 after size-reduction of row i
      have hdet1_nz : (Matrix.of B1).det ≠ 0 := by rw [hdet1]; exact inv.hdet
      have hspan1 : ∀ r (hr : r ≤ k), PrefixSpanEqB B B1 r hr :=
        prefixSpanEqB_of_sr hi_k hpref1 htail1 hcomb1
      have hpref_lo1 : PrefixSpanEqB B0 B1 lo (by omega) := hpref_lo.trans (hspan1 lo (by omega))
      have hpref_hi1 : PrefixSpanEqB B0 B1 hi hhi_k := hpref_hi.trans (hspan1 hi hhi_k)
      have hrows_lt_lo1 : ∀ a (ha : a < lo), B1 ⟨a, by omega⟩ = B0 ⟨a, by omega⟩ := fun a ha =>
        (hpref1 a (by omega)).trans (hrows_lt_lo a ha)
      have hrows_ge_hi1 : ∀ a (_ha : hi ≤ a) (hak : a < k), B1 ⟨a, hak⟩ = B0 ⟨a, hak⟩ := fun a ha hak =>
        (htail1 a (by omega) hak).trans (hrows_ge_hi a ha hak)
      have hinv1 : FPCholeskyInvGap B1 MU D lo Cg i FP_P p.alpha :=
        fpCholeskyInvGap_of_prefix_eq inv le_rfl hdet1_nz hpref1
      have hgs1_eq : ∀ r (hr : r < k), gsSqQ B1 r hr = gsSqQ B r hr := fun r hr => by
        rw [gsSqQ_eq_bD_div B1 hdet1_nz hr, gsSqQ_eq_bD_div B inv.hdet hr, hbD1 (r + 1) (by omega), hbD1 r (by omega)]
      have hgs1_le : ∀ r (hr : r < k), gsSqQ B1 r hr ≤ p.M_sq_0 := fun r hr => by
        rw [hgs1_eq r hr]; exact hgs_le r hr
      have hphi1_eq : lllPhiLocal B1 lo hi = lllPhiLocal B lo hi :=
        Finset.prod_congr rfl fun m hm => hbD1 m (by have := (Finset.mem_Ico.mp hm).2; omega)
      have hrows1 : ∀ r (hr : r < k), rowSqQ B1 r hr ≤ p.S1 ^ 2 := by
        intro r hr
        by_cases hri : r = i
        · subst hri
          have h1 := rowSqQ_reduced_le B1 hdet1_nz hr p.hM_pos.le hgs1_le hred1
          have h2 : (1 + (r : ℚ)) * p.M_sq_0 ≤ (1 + (FP_N : ℚ)) * p.M_sq_0 :=
            mul_le_mul_of_nonneg_right (by have : (r : ℚ) ≤ (FP_N : ℚ) := Nat.cast_le.mpr (by omega); linarith) p.hM_pos.le
          exact (h1.trans h2).trans p.hM_S1
        · unfold rowSqQ gramMat; simp only [Matrix.of_apply]
          have hrow_eq : B1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
            by_cases hlt : r < i
            · exact hpref1 r hlt
            · exact htail1 r (by omega) hr
          have hsum_eq : ∑ c : Fin k, B1 ⟨r, hr⟩ c * B1 ⟨r, hr⟩ c = ∑ c : Fin k, B ⟨r, hr⟩ c * B ⟨r, hr⟩ c :=
            Finset.sum_congr rfl fun c _ => by rw [congrFun hrow_eq c]
          rw [hsum_eq]; exact hrows r hr
      have hB1_fit_B : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ B1 ⟨i, hi_k⟩ c ∧ B1 ⟨i, hi_k⟩ c < 2 ^ (64 * FP_L_B - 1) := by
        intro c
        have h1 := p.entry_abs_le hrows1 ⟨i, hi_k⟩ c
        have h2 : |B1 ⟨i, hi_k⟩ c| < 2 ^ (64 * FP_L_B - 1) := lt_of_le_of_lt h1 p.hS1_fit_B
        exact ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2⟩
      -- fl_sttmp (1142..1161 -> 1162)
      obtain ⟨s9, r9, hpc9, hregs9, hmem9, hBi9⟩ := run_fl_sttmp lay p (B1 ⟨i, hi_k⟩) hi_k hB1_fit_B hpc8 hregs8
        (by rw [hmem8 (lay.sb + 64) (by omega) (not_fpSRMod_hdr lay (Or.inr (Or.inl rfl))),
                hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64])
        hbtmp8
      have hmem8_6 : MemExcept s6 s8 (FPLLPLoopMod lay) :=
        (hmem7.mono fun a h => by
          rcases h with rfl | h
          · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
          · right; right; right
            simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega).trans
          (hmem8.mono fun _ h => fpllpLoopMod_of_srMod lay h)
      have hmem9_s : MemExcept s s9 (FPLLPLoopMod lay) :=
        ((hmem6_s.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h).trans hmem8_6).trans
          (hmem9.mono fun a h => by
            rcases h with rfl | h
            · exact Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
            · right; right; right
              have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi_k
              simp only [InRange, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
      have hB1_mem9 : ∀ r c (hr : r < k) (hc : c < k), getS s9 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩ := by
        intro r c hr hc
        by_cases hri : r = i
        · subst hri; exact hBi9 c hc
        · have hne_row : ∀ t < FP_L_B, ¬(lay.bAddr r c + 8 * t = lay.sb + 232 ∨
              InRange (lay.bAddr r c + 8 * t) (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) := by
            intro t ht h
            rcases h with h | h
            · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.bAddr] at h
              by_cases hlt : r < i
              · have h1 : (r + 1) * lay.bStride ≤ i * lay.bStride := Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, one_mul] at h1
                have h2 : c * (8 * FP_L_B) + 8 * t < lay.bStride := by
                  have h3 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hc
                  have h4 : lay.bStride = k * (8 * FP_L_B) := by simp only [FPLayout.bStride]; ring
                  rw [Nat.add_mul, one_mul] at h3; omega
                omega
              · have h1 : (i + 1) * lay.bStride ≤ r * lay.bStride := Nat.mul_le_mul_right _ (by omega)
                omega
          rw [hmem9.getS_eq (lay.bAddr_ok hr hc).lt_pow64 hne_row,
              hmem8.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpSRMod_bAddr lay hr hc ht),
              hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
                rcases h with h|h
                · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
                · have hrc : r * k + c + 1 ≤ k * k := by
                    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                    omega
                  have h1 : (r * k + c) * FP_L_B + t < k * k * FP_L_B := by
                    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
                  have hhi : lay.bAddr r c + 8 * t < lay.btmpBase := by
                    have heq1 : lay.bAddr r c + 8 * t = lay.bBase + 8 * ((r * k + c) * FP_L_B + t) := by
                      simp only [FPLayout.bAddr, FPLayout.bStride]; ring
                    have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                      simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
                    omega
                  simp only [InRange] at h; omega),
              hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht),
              hB_mem r c hr hc]
          have hrow_eq : B1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
            by_cases hlt : r < i; · exact hpref1 r hlt
            · exact htail1 r (by omega) hr
          exact (congrFun hrow_eq ⟨c, hc⟩).symm
      have h64_9 : rdW s9 (lay.sb + 64) = BitVec.ofNat 64 i := by
        rw [hmem9 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.bBase, FPLayout.tb]; omega),
            hmem8 (lay.sb + 64) (by omega) (not_fpSRMod_hdr lay (Or.inr (Or.inl rfl))),
            hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64]
      have htone_9 : getS s9 (lay.slot 20) FP_L_W = 1 := by
        rw [hmem9.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.bBase, FPLayout.tb]; omega),
            hmem8.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpSRMod_tone lay ht),
            hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone]
      have hD_mem9 : ∀ a < i, getS s9 (lay.dAddr a) FP_L_W = D a := fun a ha => by
        have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.dAddr a := by
          have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi_k
          simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase]; omega
        rw [hmem9.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
              rcases h with h|h
              · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
              · simp only [InRange] at h; omega),
            hmem8.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpSRMod_dAddr lay (by omega) ht),
            hmem7.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
              rcases h with h|h
              · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
              · simp only [InRange, FPLayout.dAddr] at h; omega),
            hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpLovMod_dAddr lay (by omega) ht),
            hD_mem a ha]
      have hMU_mem9 : ∀ a b, a < i → b < a → getS s9 (lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
        have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.muAddr a b := by
          have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi_k
          simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase]; omega
        rw [hmem9.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ h => by
              rcases h with h|h
              · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
              · simp only [InRange] at h; omega),
            hmem8.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpSRMod_muAddr lay),
            hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ h => by
              rcases h with h|h
              · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
              · simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega),
            hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpLovMod_muAddr lay),
            hMU_mem a b ha hb]
      have hstk9 : HasSDStack dlay sp frs s9 := hasSDStack_of_fpllpLoopMod hstk hmem9_s
      -- fl_lovasz (1162..1253 -> 1254 or 1288)
      obtain ⟨s10, r10, hregs10, hmem10, hRi10, hMUr10, hbr⟩ :=
        run_fl_lovasz_gap dlay p B1 MU D hlo_def hi1 hi_k hinv1
          (fun hsp hilo => by subst hilo; exact hgap_lb B1 hdet1_nz hpref_lo1 hpref_hi1 hrows_lt_lo1 hsp (by omega))
          hrows1 hred1 hpc9 hregs9 hstk9 h64_9 hB1_mem9 hD_mem9 hMU_mem9
      have hmem10_s : MemExcept s s10 (FPLLPLoopMod lay) :=
        hmem9_s.trans (hmem10.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h)
      have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
        rw [hmem10 (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h64_9]
      have htone_10 : getS s10 (lay.slot 20) FP_L_W = 1 := by
        rw [hmem10.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone_9]
      have hB1_mem10 : ∀ r c (hr : r < k) (hc : c < k), getS s10 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩ := fun r c hr hc => by
        rw [hmem10.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht), hB1_mem9 r c hr hc]
      have hD_mem10 : ∀ a < i, getS s10 (lay.dAddr a) FP_L_W = D a := fun a ha => by
        rw [hmem10.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpLovMod_dAddr lay (by omega) ht), hD_mem9 a ha]
      have hMU_mem10 : ∀ a b, a < i → b < a → getS s10 (lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
        rw [hmem10.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpLovMod_muAddr lay), hMU_mem9 a b ha hb]
      have hstk10 : HasSDStack dlay sp frs s10 := hasSDStack_of_fpllpLoopMod hstk hmem10_s
      have hdt10 : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B B1 s s10 := fun slot _ =>
        ⟨fun h => (frameDirty_eq_of_fpllpLoopMod hmem10_s slot).trans h,
         fun h0 => Or.inl ⟨(frameDirty_eq_of_fpllpLoopMod hmem10_s slot).trans h0, fun r hr _ => ⟨hbD1 r hr, hspan1 r hr⟩⟩⟩
      have hsod1 : ∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B B1 m hm :=
        fun m hm => Or.inl ⟨hbD1 m hm, hspan1 m hm⟩
      have hr_pre := (((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6
      have hr_mid := (((hr_pre.thenDo r7).thenDo r8).thenDo r9).thenDo r10
      rcases hbr with ⟨hpc_sw, hne_lo, hsw_cond⟩ | ⟨hpc_pa, hlov_i, hgap_i, hR_err, hMUr_err⟩
      · -- SWAP branch -> run_fl_swap_gap -> ih with swaps_rem - 1
        have hlo_lt_i : lo < i := by omega
        obtain ⟨s11, D2, r11, hpc11, hregs11, hmem11, hstk11, hdt11, hi2_1, hlo_i2, hi2_lt, h64_11, htone_11, hlat2, hinv2, hrows2, hphi_drop, hB2_mem, hD2_mem, hMU2_mem⟩ :=
          run_fl_swap_gap dlay p B1 MU D hlo_lt_i hi_lt_hi hhi_k hinv1 hrows1 hsw_cond hpc_sw hregs10 hstk10 h64_10 htone_10 hB1_mem10 hD_mem10 hMU_mem10
        let B2 := rowSwap B1 ⟨i - 1, by omega⟩ ⟨i, hi_k⟩
        let i2 := if i = 1 then 1 else i - 1
        have hgs2_le : ∀ r (hr : r < k), gsSqQ B2 r hr ≤ p.M_sq_0 := fun r hr => by
          have h1 := (fp_swap_decreases_phi_and_preserves_max B1 hdet1_nz hi1 hi_k p.hd_swap_den_pos p.hd_swap_lt.le hsw_cond).2 r hr
          exact h1.trans (max_le (hgs1_le (i - 1) (by omega)) (hgs1_le r hr))
        have hphi_drop_q : (p.d_swap_den : ℚ) * (lllPhiLocal B2 lo hi : ℚ) < (p.d_swap_num : ℚ) * (lllPhiLocal B1 lo hi : ℚ) := by
          exact_mod_cast hphi_drop
        have hphi2 : (p.d_swap_num : ℚ) ^ (swaps_rem - 1) * (lllPhiLocal B2 lo hi : ℚ) < (p.d_swap_den : ℚ) ^ (swaps_rem - 1) * phiMin :=
          swap_potential_step_q p.hd_swap_den_pos hphiMin_pos hphi_drop_q
            (by rw [Nat.sub_add_cancel hsw_pos, hphi1_eq]; exact hphi)
        have hpref_lo2 : PrefixSpanEqB B0 B2 lo (by omega) :=
          hpref_lo1.trans (prefixSpanEqB_rowSwap_adj_ne B1 hi1 hi_k (by omega) hne_lo.symm)
        have hpref_hi2 : PrefixSpanEqB B0 B2 hi hhi_k :=
          hpref_hi1.trans (prefixSpanEqB_rowSwap_adj_ne B1 hi1 hi_k hhi_k (by omega))
        have hrows_lt_lo2 : ∀ a (ha : a < lo), B2 ⟨a, by omega⟩ = B0 ⟨a, by omega⟩ := fun a ha => by
          funext c; dsimp only [B2, rowSwap]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
          exact congrFun (hrows_lt_lo1 a ha) c
        have hrows_ge_hi2 : ∀ a (_ha : hi ≤ a) (hak : a < k), B2 ⟨a, hak⟩ = B0 ⟨a, hak⟩ := fun a ha hak => by
          funext c; dsimp only [B2, rowSwap]
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))]
          exact congrFun (hrows_ge_hi1 a ha hak) c
        have hsod2 : ∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B1 B2 m hm := fun m hm => by
          by_cases hmi : m = i
          · subst hmi
            exact Or.inr (lll_swap_decreases_bD B1 hdet1_nz hi1 hi_k p.hd_swap_den_pos (fp_swap_cond_to_bD B1 hdet1_nz hi1 hi_k p.hd_swap_den_pos hsw_cond))
          · exact Or.inl ⟨bD_rowSwap_adj_ne B1 hi1 hi_k hm hmi, prefixSpanEqB_rowSwap_adj_ne B1 hi1 hi_k hm hmi⟩
        have hbud2 : 2 * (swaps_rem - 1) + (hi - i2) ≤ budget := by dsimp only [i2]; split_ifs <;> omega
        obtain ⟨sf, Bf, MUf, Df, rf, hpcf, hregsf, hmemf, hstkf, hlatf, hsodf, hdtf, hpref_lof, hpref_hif, hlt_lof, hge_hif, hinvf, hgsf, hrowsf, htonef, hBf, hDf, hMUf⟩ :=
          ih (swaps_rem - 1) i2 B2 MU D2 s11 hi2_1 hlo_i2 (by omega) hbud2 hpref_lo2 hpref_hi2 hrows_lt_lo2 hrows_ge_hi2
            hpc11 hregs11 hstk11 h64_11 htone_11 hinv2 hgs2_le hrows2 hphi2 hB2_mem hD2_mem hMU2_mem
        have hle12 : ∀ r ≤ k, bD (gramMat B2) r ≤ bD (gramMat B1) r := fun r hr =>
          (hsod2 r hr).le p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B1 hdet1_nz hr)
        have hle2f : ∀ r ≤ k, bD (gramMat Bf) r ≤ bD (gramMat B2) r := fun r hr =>
          (hsodf r hr).le p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B2 hinv2.hdet hr)
        have hsod_all : ∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B Bf m hm := fun m hm =>
          ((hsod1 m hm).trans p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B inv.hdet hm) (bD_gram_pos B1 hdet1_nz hm) (hsod2 m hm)).trans
            p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B inv.hdet hm) (bD_gram_pos B2 hinv2.hdet hm) (hsodf m hm)
        have hdt_all : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B Bf s sf :=
          (hdt10.trans p.hd_swap_den_pos hle12 hdt11).trans p.hd_swap_den_pos hle2f hdtf
        have hmax_sw : cySwap k ≤ max (cySwap k) (cyPass k) := le_max_left _ _
        refine ⟨sf, Bf, MUf, Df, ((hr_mid.thenDo r11).thenDo rf).mono
          (by unfold cyIter at *; rw [add_mul, one_mul]; omega)
          (by unfold cyIter at *; rw [add_mul, one_mul]; omega),
          hpcf, hregsf, ((hmem10_s.mono fun _ h => Or.inl h).trans hmem11).trans hmemf, hstkf,
          sameRowLat_trans hlatf (sameRowLat_trans hlat2 hlat1), hsod_all, hdt_all,
          hpref_lof, hpref_hif, hlt_lof, hge_hif, hinvf, hgsf, hrowsf, htonef, hBf, hDf, hMUf⟩
      · -- PASS branch -> run_fl_pass_gap -> ih with i + 1
        obtain ⟨s11, r11, hpc11, hregs11, hmem11, h64_11, htone_11, hinv2, hB2_mem, hD2_mem, hMU2_mem⟩ :=
          run_fl_pass_gap lay p B1 MU D (fpCholR B1 MU D i FP_P hi_k i) (fpCholMU B1 MU D i FP_P hi_k)
            hi1 hi_k hinv1 hred1 (fun hne => (hlov_i hne).1) (fun hne => (hlov_i hne).2) hgap_i hR_err hMUr_err
            hpc_pa hregs10 h64_10 htone_10 hB1_mem10 hD_mem10 hMU_mem10 hRi10 hMUr10
        have hstk11 : HasSDStack dlay sp frs s11 := hasSDStack_of_fpllpLoopMod hstk10 hmem11
        have hbud2 : 2 * swaps_rem + (hi - (i + 1)) ≤ budget := by omega
        obtain ⟨sf, Bf, MUf, Df, rf, hpcf, hregsf, hmemf, hstkf, hlatf, hsodf, hdtf, hpref_lof, hpref_hif, hlt_lof, hge_hif, hinvf, hgsf, hrowsf, htonef, hBf, hDf, hMUf⟩ :=
          ih swaps_rem (i + 1) B1 _ _ s11 (by omega) (by omega) (by omega) hbud2 hpref_lo1 hpref_hi1 hrows_lt_lo1 hrows_ge_hi1
            hpc11 hregs11 hstk11 h64_11 htone_11 hinv2 hgs1_le hrows1 (by rw [hphi1_eq]; exact hphi) hB2_mem hD2_mem hMU2_mem
        have hdt11 : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B1 B1 s10 s11 := fun slot _ =>
          ⟨fun h => (frameDirty_eq_of_fpllpLoopMod hmem11 slot).trans h,
           fun h0 => Or.inl ⟨(frameDirty_eq_of_fpllpLoopMod hmem11 slot).trans h0, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl B1 r hr⟩⟩⟩
        have hle1f : ∀ r ≤ k, bD (gramMat Bf) r ≤ bD (gramMat B1) r := fun r hr =>
          (hsodf r hr).le p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B1 hdet1_nz hr)
        have hsod_all : ∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B Bf m hm := fun m hm =>
          (hsod1 m hm).trans p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B inv.hdet hm) (bD_gram_pos B1 hdet1_nz hm) (hsodf m hm)
        have hdt_all : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B Bf s sf :=
          (hdt10.trans p.hd_swap_den_pos (fun _ _ => le_rfl) hdt11).trans p.hd_swap_den_pos hle1f hdtf
        have hmax_pa : cyPass k ≤ max (cySwap k) (cyPass k) := le_max_right _ _
        refine ⟨sf, Bf, MUf, Df, ((hr_mid.thenDo r11).thenDo rf).mono
          (by unfold cyIter at *; rw [add_mul, one_mul]; omega)
          (by unfold cyIter at *; rw [add_mul, one_mul]; omega),
          hpcf, hregsf, ((hmem10_s.trans hmem11).mono fun _ h => Or.inl h).trans hmemf, hstkf,
          sameRowLat_trans hlatf hlat1, hsod_all, hdt_all,
          hpref_lof, hpref_hif, hlt_lof, hge_hif, hinvf, hgsf, hrowsf, htonef, hBf, hDf, hMUf⟩

/-- Generalized `fplll_run` (`967..1320`, with `lbl_fplll_entry`, `lbl_fplll_bound`, `lbl_fplll_lov_chk` hooks):
handles BOTH global (`sp = 0, lo = 0, hi = k`) and `F[0]`-Local (`sp > 0, lo = F[0].base, hi = F[0].stop`)
LLL reductions with `FPCholeskyInvGap`, `PrefixSpanEqB`, row preservation outside `[lo, hi)`,
`SpanOrDropB`, and `DirtyTrack`! -/
theorem run_fplll_run_gen {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {s : State} {maxSwaps ret sp lo hi : Nat} {Cg Sg phiMin : ℚ} {frs : Fin 5 → SDBoundaries}
    (hlo_def : (sp = 0 → lo = 0) ∧ (0 < sp → lo = (frs 0).base))
    (hhi_def : (sp = 0 → hi = k) ∧ (0 < sp → hi = (frs 0).stop))
    (hlo_hi : lo + 2 ≤ hi) (hhi_k : hi ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hCg_ge : 1 ≤ Cg) (hCg_le : Cg ≤ p.C_gap) (hSg1 : 1 ≤ Sg) (hSg_le : Sg ≤ p.S_gap) (hCS : Cg ≤ Sg ^ 2)
    (hphiMin_pos : 0 < phiMin)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hgs0 : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ p.M_sq_0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.S1 ^ 2)
    (hphi0 : (p.d_swap_num : ℚ) ^ maxSwaps * (lllPhiLocal B0 lo hi : ℚ) < (p.d_swap_den : ℚ) ^ maxSwaps * phiMin)
    (hphi_lb : ∀ B' : Fin k → Fin k → Int, (Matrix.of B').det ≠ 0 →
      PrefixSpanEqB B0 B' lo (by omega) → PrefixSpanEqB B0 B' hi hhi_k → phiMin ≤ (lllPhiLocal B' lo hi : ℚ))
    (hgap_lb : ∀ B' : Fin k → Fin k → Int, (Matrix.of B').det ≠ 0 →
      PrefixSpanEqB B0 B' lo (by omega) → PrefixSpanEqB B0 B' hi hhi_k →
      (∀ a (ha : a < lo), B' ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) →
      0 < sp → (hlo0 : 0 < lo) →
      gsSqQ B' (lo - 1) (by omega) ≤ Cg * p.alpha * gsSqQ B' lo (by omega))
    (hinit_lo : 0 < sp → 0 < lo → ∃ (MU0 : Nat → Nat → Int) (D0 : Nat → Int),
      FPCholeskyInvGap B0 MU0 D0 lo Cg lo FP_P p.alpha ∧
      (∀ a < lo, getS s (dlay.dAddr a) FP_L_W = D0 a) ∧
      (∀ a b, a < lo → b < a → getS s (dlay.muAddr a b) FP_L_MU = MU0 a b))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fplll_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs dlay.toFPLayout s)
    (hstk : HasSDStack dlay sp frs s)
    (htone : getS s (dlay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) :
    let lay := dlay.toFPLayout
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cyFPLLL k (2 * maxSwaps + (hi - lo))) (cyFPLLL k (2 * maxSwaps + (hi - lo))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLLHookMod dlay) ∧
      HasSDStack dlay sp frs sf ∧
      SameRowLat Bf B0 ∧
      (∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B0 Bf m hm) ∧
      (∀ m ≤ k, bD (gramMat Bf) m ≤ bD (gramMat B0) m) ∧
      DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B0 Bf s sf ∧
      PrefixSpanEqB B0 Bf lo (by omega) ∧
      PrefixSpanEqB B0 Bf hi hhi_k ∧
      (∀ a (ha : a < lo), Bf ⟨a, by omega⟩ = B0 ⟨a, by omega⟩) ∧
      (∀ a (_ha : hi ≤ a) (hak : a < k), Bf ⟨a, hak⟩ = B0 ⟨a, hak⟩) ∧
      FPCholeskyInvGap Bf MUf Df lo Cg hi FP_P p.alpha ∧
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < hi, getS sf (lay.dAddr a) FP_L_W = Df a) ∧
      (∀ a b, a < hi → b < a → getS sf (lay.muAddr a b) FP_L_MU = MUf a b) := by
  intro lay
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs0w := hhdr.word (show 0 < 32 by decide)
  have hs0r := hhdr.toRead.word (show 0 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hsbEnd_le_db : lay.sbEnd ≤ dlay.db := by
    have he := dlay.enumEnd_eq
    change dlay.toEnumLayout.eb ≤ dlay.toEnumLayout.enumEnd; omega
  -- 967: SD x1, 0(x21); 968: lbl_fplll_entry hook (`3691..3699`)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 967) (addr := lay.sb + 0) (by omega) hpc dec_967
    (by rw [hregs.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0w.1 hs0w.2.1 hs0w.2.2
  have hregs1 : FPRegs lay s1 := FPRegs.of_sregs (fun r _ => hr1 r) hregs
  have hmem1_s : MemExcept s s1 (fun a => a = lay.sb + 0) := fun a halt hnot => hfr1 a halt hnot
  have hstk1 : HasSDStack dlay sp frs s1 := by
    have hlt := dlay.db_lt_pow64
    have hge : lay.sb + 256 ≤ dlay.db := by
      have : lay.sb + 256 ≤ lay.sbEnd := by
        simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
          FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
      omega
    refine ⟨hstk.hsp_le,
      (hmem1_s _ (by omega) (by omega)).trans hstk.hsp_w,
      fun sl hsl => (hmem1_s _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hbase sl hsl),
      fun sl hsl => (hmem1_s _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hstop sl hsl),
      fun sl hsl => (hmem1_s _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (by unfold FPSlideDualLayout.frameAddr; omega)).trans (hstk.hcut sl hsl)⟩
  obtain ⟨s2, r2, hregs2, hentry⟩ := run_hook_fplll_entry dlay hpc1 hregs1 hstk1
  -- Unify both entry paths to reach `fl_lp` (`PC 983`) with `i0, MU0, D0`
  have hreach_lp : ∃ (a_lp : State) (i0 : Nat) (MU0 : Nat → Nat → Int) (D0 : Nat → Int),
      GuardedRunsLe regions s a_lp (60 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS)))
        (60 + cyFPGram k + (4 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS))) ∧
      a_lp.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay a_lp ∧
      MemExcept s a_lp (FPLLLMod lay) ∧
      rdW a_lp (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      1 ≤ i0 ∧ lo ≤ i0 ∧ i0 ≤ hi ∧
      rdW a_lp (lay.sb + 64) = BitVec.ofNat 64 i0 ∧
      getS a_lp (lay.slot 20) FP_L_W = 1 ∧
      FPCholeskyInvGap B0 MU0 D0 lo Cg i0 FP_P p.alpha ∧
      (∀ r c (hr : r < k) (hc : c < k), getS a_lp (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i0, getS a_lp (lay.dAddr a) FP_L_W = D0 a) ∧
      (∀ a b, a < i0 → b < a → getS a_lp (lay.muAddr a b) FP_L_MU = MU0 a b) := by
    rcases hentry with ⟨hglob, hpc2, hm2, hx10_2⟩ | ⟨⟨hsp_pos, hfb_pos⟩, hpc2, hmem2, h64_2⟩
    · -- Global / `lo = 0` entry: `PC 969..982` initializes `D[0] = gram(0, 0) * 2^P`, `i0 = 1`
      have hlo0 : lo = 0 := by
        rcases hglob with hsp0 | hfb0
        · exact hlo_def.1 hsp0
        · by_cases hsp0 : sp = 0
          · exact hlo_def.1 hsp0
          · rw [hlo_def.2 (by omega), hfb0]
      obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (idx := 969) (rd := .x11) (rd_nat := 0)
        (by omega) hpc2 dec_969 (by decide) (by decide) (by decide)
      obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := s3)
        (idx := 970) (target := 792) (rd := .x1) (by omega) hpc3 dec_970
        (pc_jal_bwd (idx := 970) (off := 2096440) (target := 792) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hregs4 : FPRegs lay s4 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr4 r hne.2).trans (hr3 r hne.1)) hregs2
      have hmem4_s : MemExcept s s4 (fun a => a = lay.sb + 0) :=
        hmem1_s.trans (MemExcept.of_mem_eq (hm4.trans (hm3.trans hm2)) _)
      have h0_4 : rdW s4 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
        rw [rdW_of_mem_eq (hm4.trans (hm3.trans hm2)) _, hwr1, hra]
      obtain ⟨s5, r5, hpc5, hregs5, hmem5, hgram5⟩ := run_fp_gram_dot lay B0 (ra := 0) (rb := 0) (ret := 971)
        (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
        (p.entry_abs_le hrows0) (p.gram_sum_fit_k hkN) hpc4 hx1_4
        ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))
        ((hr4 .x11 (by decide)).trans hx11_3) hregs4
        (fun r c hr hc => by rw [hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega)]; exact hB_mem r c hr hc)
      -- 971..973: bi_zero(dAddr 0, FP_P_WORDS)
      obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_addi_nat_ex (idx := 971) (rd := .x10) (off := 0)
        (by omega) hpc5 dec_971 hregs5.hx23 (by decide) (by decide) (by decide)
      obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_li_nat_ex (idx := 972) (rd := .x11) (rd_nat := FP_P_WORDS)
        (by omega) hpc6 dec_972 (by decide) (by decide) (by decide)
      obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
        (idx := 973) (target := 91) (rd := .x1) (by omega) hpc7 dec_973
        (pc_jal_bwd (idx := 973) (off := 2093624) (target := 91) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hd0_ok := lay.dAddr_ok (by omega : 0 < k)
      have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
        simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
      have hregs8 : FPRegs lay s8 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
      obtain ⟨s9, r9, hpc9, hreg9, hmem9, hzero9⟩ := run_bi_zero (regions := regions) (s := s8)
        (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 974) hd0_lo_ok (by have := p.hW_lt; omega) (by omega) hpc8 hx1_8
        (((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)).trans (by simp [FPLayout.dAddr]))
        ((hr8 .x11 (by decide)).trans hx11_7)
      have hregs9 : FPRegs lay s9 := FPRegs.of_leaf hreg9 hregs8
      have hm8_5 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
      -- 974..980: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
      obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_li_nat_ex (idx := 974) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
        (by omega) hpc9 dec_974 (by decide) (by decide) (by decide)
      obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_add_nat_ex (idx := 975) (rd := .x10)
        (by omega) hpca1 dec_975 ((hra1 .x23 (by decide)).trans hregs9.hx23) hx5_a1 (by decide)
      obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 976) (rd := .x11) (rd_nat := 15)
        (by omega) hpca2 dec_976 (by decide) (by decide) (by decide)
      obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_mul_nat_ex (idx := 977) (rd := .x11)
        (by omega) hpca3 dec_977 hx11_a3
        ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hregs9.hx18))) (by decide)
      obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_add_nat_ex (idx := 978) (rd := .x11)
        (by omega) hpca4 dec_978
        ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hregs9.hx22)))) hx11_a4 (by decide)
      obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_li_nat_ex (idx := 979) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
        (by omega) hpca5 dec_979 (by decide) (by decide) (by decide)
      obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6)
        (idx := 980) (target := 99) (rd := .x1) (by omega) hpca6 dec_980
        (pc_jal_bwd (idx := 980) (off := 2093628) (target := 99) (by decide) (by decide) (by omega) (by omega)) (by decide)
      have hma7_9 : a7.mem = s9.mem := hma7.trans (hma6.trans (hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))))
      have hregs_a7 : FPRegs lay a7 :=
        FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hra7 r hne.2.2.2.2).trans ((hra6 r hne.2.2.2.1).trans ((hra5 r hne.2.2.1).trans
            ((hra4 r hne.2.2.1).trans ((hra3 r hne.2.2.1).trans ((hra2 r hne.2.1).trans (hra1 r hne.1))))))) hregs9
      have hd0_hi_ok : BufOk regions (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) true :=
        hd0_ok.sub (off := FP_P_WORDS) (n := FP_L_W - FP_P_WORDS) (by omega)
      have hsf_ok : BufOk regions (lay.slot 15) FP_L_W true := by simpa using lay.slot_ok (idx := 15) (w := 1) (by decide)
      have hsf_sub_ok : BufOk regions (lay.slot 15) (FP_L_W - FP_P_WORDS) false := by
        simpa using (hsf_ok.sub (off := 0) (n := FP_L_W - FP_P_WORDS) (by omega)).toRead
      obtain ⟨a8, ra8, hpca8, hreg_a8, hmem_a8, hcp_a8⟩ := run_bi_copy (regions := regions) (s := a7)
        (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 981)
        hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
        (by have := p.hW_lt; omega) (by omega) hpca7 hx1_a7
        (((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))))).trans (by simp [FPLayout.dAddr]))
        ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans hx11_a5))
        ((hra7 .x12 (by decide)).trans hx12_a6)
      have hregs_a8 : FPRegs lay a8 := FPRegs.of_leaf hreg_a8 hregs_a7
      -- 981..982: sb+64 := 1
      obtain ⟨a9, ra9, hpca9, hma9, hx5_a9, hra9⟩ := step_li_nat_ex (idx := 981) (rd := .x5) (rd_nat := 1)
        (by omega) hpca8 dec_981 (by decide) (by decide) (by decide)
      obtain ⟨a10, ra10, hpca10, hwr_a10, hfr_a10, hra10⟩ := step_sd_ex (regions := regions) (s := a9)
        (idx := 982) (addr := lay.sb + 64) (by omega) hpca9 dec_982
        (by rw [(hra9 .x21 (by decide)).trans hregs_a8.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64w.1 hs64w.2.1 hs64w.2.2
      have hregs_a10 : FPRegs lay a10 :=
        FPRegs.of_sregs (fun r hr => by
          have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hra10 r).trans (hra9 r hne5)) hregs_a8
      have hmem_s4_a10 : MemExcept s4 a10 (fun a => FPGramMod lay a ∨ a = lay.sb + 64 ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
        let P1 : Nat → Prop := fun a => FPGramMod lay a ∨ a = lay.sb + 64 ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
        have h1 : MemExcept s4 s5 P1 := hmem5.mono fun _ h => Or.inl h
        have h2 : MemExcept s8 s9 P1 := (MemExcept.of_memOnlyIn_range hmem9).mono fun a ha => by
          right; right; simp only [InRange] at ha ⊢; omega
        have h3 : MemExcept a7 a8 P1 := (MemExcept.of_memOnlyIn_range hmem_a8).mono fun a ha => by
          right; right; simp only [InRange] at ha ⊢; omega
        have h4 : MemExcept a8 a10 P1 := (MemExcept.of_mem_eq hma9 _).trans
          (fun a halt hnot => hfr_a10 a halt (fun heq => hnot (by subst heq; right; left; rfl)))
        exact ((h1.trans ((MemExcept.of_mem_eq hm8_5 _).trans h2)).trans ((MemExcept.of_mem_eq hma7_9 _).trans h3)).trans h4
      have hmem_s_a10 : MemExcept s a10 (FPLLLMod lay) :=
        (hmem4_s.mono fun a h => Or.inl (by simpa using h)).trans (hmem_s4_a10.mono fun a h => by
          rcases h with h | h | h
          · exact fpllpLoopMod_to_fplllMod lay (fpGramMod_to_fpllpLoopMod lay h)
          · exact Or.inr (Or.inl h)
          · right; right; right; right
            have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
      have hd0_val : getS a10 (lay.dAddr 0) FP_L_W = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
        have hlo : getU a8 (lay.dAddr 0) FP_P_WORDS = 0 := by
          rw [hmem_a8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
              getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hma7_9 _, hzero9]
        have hsf_a7 : getS a7 (lay.slot 15) FP_L_W = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          rw [getS_of_mem_eq hma7_9 _ _,
              hmem9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)),
              getS_of_mem_eq hm8_5 _ _, hgram5]
        have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
            gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          have h1 := p.gramMat_abs_le hrows0 ⟨0, by omega⟩ ⟨0, by omega⟩
          have h2 : |(gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
            have h3 : (k : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
              unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k hkN
            exact lt_of_le_of_lt h1 h3
          have hI := int_abs_lt_pow2_of_rat' h2
          exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
        have hhi : getS a8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          rw [hcp_a8.2, ← hsf_a7]
          exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_a7]; exact hg_fit.1) (by rw [hsf_a7]; exact hg_fit.2)
        have heq_a10 : getS a10 (lay.dAddr 0) FP_L_W = getS a8 (lay.dAddr 0) FP_L_W := by
          apply getS_congr; intro w hw
          rw [hfr_a10 (lay.dAddr 0 + 8 * w) (by have := hd0_ok.lt_pow64; omega)
            (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            rdW_of_mem_eq hma9 _]
        rw [heq_a10, getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
      let D0 : Nat → Int := fun _ => gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P
      let MU0 : Nat → Nat → Int := fun _ _ => 0
      have hinv0 : FPCholeskyInvGap B0 MU0 D0 lo Cg 1 FP_P p.alpha := {
        hi := by omega
        hdet := hdet0
        halpha_ge := p.halpha_ge
        halpha_le := p.halpha_le
        hC_ge := hCg_ge
        hP_big := p.hP_big_k_gap hkN hCg_le
        hmu := fun _ _ ha hb => by omega
        hlov := fun _ ha _ => by omega
        hlov_mu := fun _ ha _ => by omega
        hgap := fun hlo_p _ => by omega
        hD_err := fun a ha => by
          have ha0 : a = 0 := by omega
          subst ha0
          have hgs0_eq : gsSqQ B0 0 (by omega) = (gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
            rw [← gsR_self B0 hdet0 (by omega), gsR_eq_cholesky B0 (by omega) (by omega)]; simp
          dsimp only [D0]; push_cast
          have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
          rw [mul_div_cancel_right₀ _ hP_pos.ne', hgs0_eq, sub_self, abs_zero, ← hgs0_eq]
          have h0 := (bStar_props B0 hdet0 0 (by omega)).2.1.le
          exact mul_nonneg (mul_nonneg (mul_nonneg (gapFac_pos hCg_ge).le (by norm_num)) (by positivity)) h0
        hMU_err := fun _ _ ha hb => by omega }
      have hr_init1 := ((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5
      have hr_init2 := (((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9
      have hr_init3 := (((((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo ra8).thenDo ((GuardedRunsLe.of_exact ra9).thenDo (GuardedRunsLe.of_exact ra10)))
      refine ⟨a10, 1, MU0, D0, ((hr_init1.thenDo hr_init2).thenDo hr_init3).mono (by omega) (by omega),
        hpca10, hregs_a10, hmem_s_a10,
        by rw [hmem_s4_a10 (lay.sb + 0) (by omega) (fun h => by
              rcases h with h|h|h
              · exact not_fpLovMod_hdr lay (Or.inl rfl) (Or.inr (Or.inl (Or.inr (Or.inl h))))
              · omega
              · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega), h0_4],
        le_rfl, by omega, by omega, hwr_a10.trans hx5_a9,
        by change getS a10 (lay.slot 20) FP_L_W = 1
           rw [hmem_s4_a10.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
               rcases h with h|h|h
               · exact not_fpLovMod_tone lay hw (Or.inr (Or.inl (Or.inr (Or.inl h))))
               · simp only [FPLayout.slot, FPLayout.tb] at h; omega
               · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega),
               hmem4_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone],
        hinv0,
        fun r c hr hc => by
          rw [hmem_s4_a10.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
                rcases h with h|h|h
                · exact not_fpLovMod_bAddr lay hr hc hw (Or.inr (Or.inl (Or.inr (Or.inl h))))
                · simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega
                · have hrc : r * k + c + 1 ≤ k * k := by
                    have : r * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hr
                    omega
                  have h1 : (r * k + c) * FP_L_B + w < k * k * FP_L_B := by
                    have := Nat.mul_le_mul_right FP_L_B hrc; rw [Nat.add_mul, one_mul] at this; omega
                  have hhi : lay.bAddr r c + 8 * w < lay.dBase := by
                    have heq1 : lay.bAddr r c + 8 * w = lay.bBase + 8 * ((r * k + c) * FP_L_B + w) := by
                      simp only [FPLayout.bAddr, FPLayout.bStride]; ring
                    have heq2 : lay.btmpBase = lay.bBase + 8 * (k * k * FP_L_B) := by
                      simp only [FPLayout.btmpBase, FPLayout.bStride]; ring
                    simp only [FPLayout.dBase]; omega
                  simp only [InRange, FPLayout.dAddr] at h; omega),
              hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun _ _ => by simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb]; omega),
              hB_mem r c hr hc],
        fun a ha => by have ha0 : a = 0 := (by omega); subst ha0; exact hd0_val,
        fun a b ha hb => by omega⟩
    · -- Block-local entry (`0 < sp ∧ 0 < lo`): jumps directly to `fl_lp` at `i0 = lo` preserving `D[0..lo-1], MU[0..lo-1]`!
      have hlo_eq : lo = (frs 0).base := hlo_def.2 hsp_pos
      have hlo_pos : 0 < lo := by omega
      obtain ⟨MU0, D0, hinv0, hD0_mem, hMU0_mem⟩ := hinit_lo hsp_pos hlo_pos
      have hmem2_s : MemExcept s s2 (fun a => a = lay.sb + 0 ∨ a = lay.sb + 64) :=
        (hmem1_s.mono fun _ h => Or.inl h).trans (hmem2.mono fun _ h => Or.inr h)
      refine ⟨s2, lo, MU0, D0, ((GuardedRunsLe.of_exact r1).thenDo r2).mono (by omega) (by omega),
        hpc2, hregs2,
        hmem2_s.mono fun _ h => by rcases h with h|h; exact Or.inl (by simpa using h); exact Or.inr (Or.inl h),
        by rw [hmem2 (lay.sb + 0) (by omega) (by dsimp only [lay]; omega), hwr1, hra],
        by omega, le_rfl, by omega, by rw [h64_2, hlo_eq],
        by rw [hmem2_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
              (fun _ _ h => by rcases h with h|h <;> (simp only [FPLayout.slot, FPLayout.tb] at h; omega)), htone],
        hinv0,
        fun r c hr hc => by
          rw [hmem2_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64
            (fun _ _ h => by rcases h with h|h <;> (simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.tb] at h; omega)),
            hB_mem r c hr hc],
        fun a ha => by
          rw [hmem2_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64
            (fun _ _ h => by rcases h with h|h <;> (simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega)),
            hD0_mem a ha],
        fun a b ha hb => by
          rw [hmem2_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64
            (fun _ _ h => by rcases h with h|h <;> (simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega)),
            hMU0_mem a b ha hb]⟩
  obtain ⟨a_lp, i0, MU0, D0, r_init, hpc_lp, hregs_lp, hmem_s_lp, h0_lp, hi0_1, hlo_i0, hi0_hi, h64_lp, htone_lp, hinv0, hB_lp, hD_lp, hMU_lp⟩ := hreach_lp
  have hstk_lp : HasSDStack dlay sp frs a_lp := by
    have hlt := dlay.db_lt_pow64
    refine ⟨hstk.hsp_le,
      (hmem_s_lp _ (by omega) (not_fplllMod_ge_sbEnd lay (by omega))).trans hstk.hsp_w,
      fun sl hsl => (hmem_s_lp _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (not_fplllMod_ge_sbEnd lay (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hbase sl hsl),
      fun sl hsl => (hmem_s_lp _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (not_fplllMod_ge_sbEnd lay (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hstop sl hsl),
      fun sl hsl => (hmem_s_lp _ (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)
        (not_fplllMod_ge_sbEnd lay (by unfold FPSlideDualLayout.frameAddr; omega))).trans (hstk.hcut sl hsl)⟩
  obtain ⟨b1, Bf, MUf, Df, rb1, hpcb1, hregs_b1, hmem_b1, hstk_b1, hlatf, hsodf, hdt_b1, hpref_lof, hpref_hif, hlt_lof, hge_hif, hinvf, hgsf, hrowsf, htonef, hBf, hDf, hMUf⟩ :=
    fl_lp_loop_gen dlay p sp lo hi Cg Sg phiMin frs B0 hlo_def hhi_def (by omega) hhi_k hCg_le hSg1 hSg_le hCS hphiMin_pos hphi_lb hgap_lb
      (2 * maxSwaps + (hi - lo)) maxSwaps i0 B0 MU0 D0 a_lp hi0_1 hlo_i0 hi0_hi (by omega)
      (PrefixSpanEqB.refl B0 lo (by omega)) (PrefixSpanEqB.refl B0 hi hhi_k) (fun _ _ => rfl) (fun _ _ _ => rfl)
      hpc_lp hregs_lp hstk_lp h64_lp htone_lp hinv0 hgs0 hrows0 hphi0 hB_lp hD_lp hMU_lp
  -- 1319..1320: LD x1, 0(x21); RET
  obtain ⟨b2, rb2, hpcb2, hmb2, hx1_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := b1)
    (idx := 1319) (addr := lay.sb + 0) (by omega) hpcb1 dec_1319
    (by rw [hregs_b1.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0r.1 hs0r.2.1 hs0r.2.2 (by decide)
  have h0_b1 : rdW b1 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_b1 (lay.sb + 0) (by omega) (fun h => by
          rcases h with h | h
          · exact not_fpllpLoopMod_hdr lay (Or.inl rfl) h
          · exact not_dirtyMod_lt_sbEnd dlay (by change lay.sb + 0 < lay.sbEnd; simp only [FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega) h),
        h0_lp]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := b2)
    (idx := 1320) (target := ret) (by omega) hpcb2 dec_1320 (hx1_b2.trans h0_b1) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hrb2 r hne1)) hregs_b1
  have hstkf : HasSDStack dlay sp frs sf := hasSDStack_of_fpllpLoopMod hstk_b1 (MemExcept.of_mem_eq (hmf.trans hmb2) _)
  have hbDf : ∀ m ≤ k, bD (gramMat Bf) m ≤ bD (gramMat B0) m := fun m hm =>
    (hsodf m hm).le p.hd_swap_den_pos p.hd_swap_lt.le (bD_gram_pos B0 hdet0 hm)
  have hdt_all : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B0 Bf s sf := by
    have hlt := dlay.db_lt_pow64
    have hdt_pre : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs B0 B0 s a_lp := fun slot _ =>
      have hfd : rdW a_lp (dlay.frameDirty slot.val) = rdW s (dlay.frameDirty slot.val) :=
        hmem_s_lp _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := slot.isLt; omega)
          (not_fplllMod_ge_sbEnd lay (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega))
      ⟨fun h => hfd.trans h, fun h0 => Or.inl ⟨hfd.trans h0, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl B0 r hr⟩⟩⟩
    have hdt_post : DirtyTrack dlay p.d_swap_num p.d_swap_den sp frs Bf Bf b1 sf := fun slot _ =>
      ⟨fun h => (rdW_of_mem_eq (hmf.trans hmb2) _).trans h,
       fun h0 => Or.inl ⟨(rdW_of_mem_eq (hmf.trans hmb2) _).trans h0, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl Bf r hr⟩⟩⟩
    exact (hdt_pre.trans p.hd_swap_den_pos hbDf hdt_b1).trans p.hd_swap_den_pos (fun _ _ => le_rfl) hdt_post
  have hr_all := (r_init.thenDo rb1).thenDo ((GuardedRunsLe.of_exact rb2).thenDo (GuardedRunsLe.of_exact rf))
  refine ⟨sf, Bf, MUf, Df, hr_all.mono (by unfold cyFPLLL; omega) (by unfold cyFPLLL; omega),
    hpcf, hregs_f,
    ((hmem_s_lp.mono fun _ h => Or.inl h).trans (hmem_b1.mono fun _ h => fpllpLoopHookMod_to_fplllHookMod dlay h)).trans (MemExcept.of_mem_eq (hmf.trans hmb2) _),
    hstkf, hlatf, hsodf, hbDf, hdt_all, hpref_lof, hpref_hif, hlt_lof, hge_hif, hinvf, hgsf, hrowsf,
    by rw [getS_of_mem_eq (hmf.trans hmb2) _ _]; exact htonef,
    fun r c hr hc => by rw [getS_of_mem_eq (hmf.trans hmb2) _ _]; exact hBf r c hr hc,
    fun a ha => by rw [getS_of_mem_eq (hmf.trans hmb2) _ _]; exact hDf a ha,
    fun a b ha hb => by rw [getS_of_mem_eq (hmf.trans hmb2) _ _]; exact hMUf a b ha hb⟩

/-- Global `fplll_run` (`sp = 0`) wrapper returning full `FPCholeskyInv`. -/
theorem run_fplll_run {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {s : State} {maxSwaps ret : Nat} {frs : Fin 5 → SDBoundaries}
    (hk2 : 2 ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.M_sq_0)
    (hphi0 : (p.d_swap_num : Int) ^ maxSwaps * lllPhi (gramMat B0) < (p.d_swap_den : Int) ^ maxSwaps)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fplll_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs dlay.toFPLayout s)
    (hstk : HasSDStack dlay 0 frs s)
    (htone : getS s (dlay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) :
    let lay := dlay.toFPLayout
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cyFPLLL k (2 * maxSwaps + k)) (cyFPLLL k (2 * maxSwaps + k)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLLHookMod dlay) ∧
      HasSDStack dlay 0 frs sf ∧
      SameRowLat Bf B0 ∧
      (∀ m (hm : m ≤ k), SpanOrDropB p.d_swap_num p.d_swap_den B0 Bf m hm) ∧
      (∀ m ≤ k, bD (gramMat Bf) m ≤ bD (gramMat B0) m) ∧
      DirtyTrack dlay p.d_swap_num p.d_swap_den 0 frs B0 Bf s sf ∧
      FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < k, getS sf (lay.dAddr a) FP_L_W = Df a) ∧
      (∀ a b, a < k → b < a → getS sf (lay.muAddr a b) FP_L_MU = MUf a b) := by
  have hrows0_S1 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.S1 ^ 2 := fun r hr => by
    have h1 : p.M_sq_0 ≤ (1 + (FP_N : ℚ)) * p.M_sq_0 :=
      le_mul_of_one_le_left p.hM_pos.le (by have hN_nn : (0 : ℚ) ≤ (FP_N : ℚ) := Nat.cast_nonneg _; linarith)
    exact ((hrows0 r hr).trans h1).trans p.hM_S1
  have hgs0_le : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ p.M_sq_0 := fun r hr => by
    have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 hr
    have hsum_nn : 0 ≤ ∑ l : Fin r, (gsMuQ B0 r l.val hr (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
      Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
    linarith [hrows0 r hr]
  obtain ⟨sf, Bf, MUf, Df, hrun, hpc_f, hregs_f, hmem_f, hstk_f, hlat_f, hsod_f, hbD_f, hdt_f, _, _, _, _, hinv_f, hgs_f, hrows_f, htone_f, hB_f, hD_f, hMU_f⟩ :=
    run_fplll_run_gen dlay p B0 (sp := 0) (lo := 0) (hi := k) (Cg := 1) (Sg := 1) (phiMin := 1) (frs := frs)
      ⟨fun _ => rfl, fun h => by omega⟩ ⟨fun _ => rfl, fun h => by omega⟩ (by omega) le_rfl hret
      le_rfl p.hC_gap_ge le_rfl p.hS_gap_ge (by norm_num) zero_lt_one hdet0 hgs0_le hrows0_S1
      (by rw [lllPhiLocal_eq_lllPhi, mul_one]; exact_mod_cast hphi0)
      (fun B' hdet' _ _ => by
        have hpos := lllPhiLocal_pos B' hdet' 0 k le_rfl
        have h1 : (1 : Int) ≤ lllPhiLocal B' 0 k := by omega
        exact_mod_cast h1)
      (fun _ _ _ _ _ h => by omega) (fun h => by omega)
      hpc hra hregs hstk htone hB_mem
  exact ⟨sf, Bf, MUf, Df, by simpa using hrun, hpc_f, hregs_f, hmem_f, hstk_f, hlat_f, hsod_f, hbD_f, hdt_f,
    hinv_f.toGlobal, hgs_f, hrows_f, htone_f, hB_f, hD_f, hMU_f⟩



end HermiteSVP.Gen
