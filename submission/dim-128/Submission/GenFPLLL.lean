import Submission.GenFPLLLSteps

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

set_option maxRecDepth 65536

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

/-- Exact cycle bound for Lovasz check (`1165..1253`, excluding Cholesky). -/
def cyLovChk : Nat :=
  109 + 4 * cyBiMulS10 +
  (3 + 8 * FP_L_W) + (4 + 15 * FP_L_W) + 2 * (5 + 6 * FP_L_W) + (14 + 20 * FP_L_W)

/-- Exact per-index cycle bound for full `fl_lovasz` (`1162..1253`) at cursor `i`. -/
def cyLovAt (k i : Nat) : Nat :=
  3 + cyFPCholAt k 1 i + cyLovChk

/-- Exact cycle bound for `fl_swap` when `i = 1` (row swap + `D[0]` + `comp_invd(0)`). -/
def cySwap1 (k : Nat) : Nat :=
  28 + 9 * (k * FP_L_B) + cyFPGram k + (3 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS)) + cyCompInvD

/-- Exact cycle bound for `fl_swap` when `i ≥ 2` (row swap + exact Swap-Cascade `1459..1473`). -/
def cySwapCas (k : Nat) : Nat :=
  30 + 9 * (k * FP_L_B) + cyBiMulS10 + (4 + 15 * FP_L_W)

/-- Exact per-index swap cost for `fl_swap` (`i = 1` recomputes `D[0]`/`invD[0]`; `i ≥ 2` runs the cheap Swap-Cascade). -/
def cySwapAt (k i : Nat) : Nat := if i = 1 then cySwap1 k else cySwapCas k

/-- Exact per-index cycle bound for `fl_pass` (`1288..1315` + `lbl_pass_invdi`) at cursor `i`. -/
def cyPassAt (i : Nat) : Nat :=
  19 + i * 49 + (3 + 8 * FP_L_W) + cyCompInvD

/-- Per-swap budget charge: actual swap cost plus the extra future pass at `i - 1` that the swap creates. -/
def cySwapCharge (k i : Nat) : Nat :=
  cySwapAt k i + (if 2 ≤ i then cyPassAt (i - 1) else 0)

/-- Exact base cycle bound for one FRESH iteration of `fl_lp` (`983 → 1162`+Lovasz, excluding the final swap/pass action). -/
def cyFreshAt (k i : Nat) : Nat :=
  5 + cyFPCholAt k 0 i + cyFPLdtmp k + cyFPSRAt k i + cyFPSttmp k + cyLovAt k i

/-- Exact base cycle bound for one CACHED Swap-Cascade iteration (`1165 → 1253`, excluding the final swap/pass action). -/
def cyCachedAt (k i : Nat) : Nat :=
  cyLovChk

/-- Exact telescoping per-index weighted remaining-cycle potential for `fl_lp`,
with swap and pass costs charged separately by exact counts. -/
def cyPhi (k i : Nat) (cached : Bool) (sw : Nat → Nat) : Nat :=
  (∑ j ∈ Finset.Ico (if cached then i + 1 else i) k, cyFreshAt k j) +
  (∑ j ∈ Finset.Ico 1 k, sw j * (cyFreshAt k j + cySwapCharge k j)) +
  (∑ j ∈ Finset.Ico 2 k, sw j * cyCachedAt k (j - 1)) +
  (if cached then cyCachedAt k i else 0) +
  (∑ j ∈ Finset.Ico i k, cyPassAt j)

/-- Exact per-index cycle bound for `fplll_run` (`967..1320`) given per-index swap budget `sw`. -/
def cyFPLLLAt (k : Nat) (sw : Nat → Nat) : Nat :=
  25 + cyFPGram k + (3 + 6 * FP_P_WORDS) + (3 + 8 * (FP_L_W - FP_P_WORDS)) + cyCompInvD +
  cyPhi k 1 false sw

/-- Exact cycle bound for single-stage `fplll_main` (`0`, `1321..1786`, in-place `reuse-io` transpose). -/
def cyMain2 (k outL : Nat) (sw1 _sw2 : Nat → Nat) : Nat :=
  132 + (5 + 6 * FP_L_W) +
  (2 + k * (5 + 17 * k)) +
  cyFPLLLAt k sw1 +
  k * (22 + 9 * max FP_L_B outL)

-- =====================================================================
-- 2. Memory frames & factored non-interference lemmas
-- =====================================================================

/-- Memory frame for `fl_lovasz` (`1162..1253`): preserves `B`, `D`, `MU`, `invD`, `T_ONE`, `sb+0, 48, 64, 96..120, 240`. -/
def FPLovMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 88 ∨ FPCholMod lay a ∨ MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

private theorem not_fpLovMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 48 ∨ off = 64 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPLovMod lay (lay.sb + off) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases h with h | h
    · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · rcases h with h|h|h|h|h
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem not_fpLovMod_240 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPLovMod lay (lay.sb + 240) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpLovMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPLovMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpLovMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPLovMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hlt := lay.bAddr_lt_sb hr hc ht
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h <;> omega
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
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo hslot_le
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpLovMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPLovMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpLovMod_invDAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a t : Nat} :
    ¬FPLovMod lay (lay.invDAddr a + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.invDAddr a + 8 * t := by simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
  simp only [FPLovMod, FPCholMod, FPCholLoopMod, MulsHdr,
    InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
    FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h | h | h
  · omega
  · rcases h with h | h
    · omega
    · rcases h with h|h|h|h|h <;> omega
  · omega
  · omega

private theorem not_fpSRMod_48 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPSRMod lay (lay.sb + 48) := by
  intro h
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot,
    FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
  rcases h with h | h
  · omega
  · rcases h with h|h|h|h|h|h <;> omega

private theorem not_fpSRMod_invDAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a t : Nat} : ¬FPSRMod lay (lay.invDAddr a + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.invDAddr a + 8 * t := by simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
  simp only [FPSRMod, FPSRBodyMod, MulsHdr, InRange, FPLayout.slot,
    FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h
  · omega
  · rcases h with h|h|h|h|h|h <;> omega

/-- Loop-internal memory frame for `fl_lp` (preserves `sb+0, 48, 96, 104, 112, 120, 240` and `T_ONE`). -/
def FPLLPLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb + 16 ∨ a = lay.sb + 40 ∨ a = lay.sb + 56 ∨ a = lay.sb + 64 ∨ a = lay.sb + 88 ∨ a = lay.sb + 232 ∨
  InRange a (lay.sb + 160) (lay.sb + 208) ∨ FPCholMod lay a ∨
  InRange a lay.bBase (lay.bBase + k * lay.bStride) ∨ InRange a lay.dBase lay.sbEnd

/-- Global memory frame for `fplll_run` (`967..1320`): `sb + 0` plus `FPLLPLoopMod`. -/
def FPLLLRunMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  a = lay.sb ∨ FPLLPLoopMod lay a

private theorem fpLovMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPLovMod lay a) :
    FPLLPLoopMod lay a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))))

private theorem fpGramMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a : Nat} (h : FPGramMod lay a) :
    FPLLPLoopMod lay a := by
  apply fpLovMod_to_fpllpLoopMod
  right; right; right
  simp only [FPGramMod, InRange, FPLayout.slot] at h ⊢; omega

private theorem compInvDMod_to_fpllpLoopMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {idx : Nat} (hidx : idx < k) {a : Nat}
    (h : CompInvDMod lay idx a) : FPLLPLoopMod lay a := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · apply fpLovMod_to_fpllpLoopMod; right; right; right
    simp only [InRange, FPLayout.slot] at h ⊢; omega
  · right; right; right; right; right; right; right; right; right
    have h1 : (idx + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hidx
    rw [Nat.add_mul, one_mul] at h1
    simp only [InRange, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.sbEnd, FPLayout.muBase,
      FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase] at h ⊢; omega

private theorem not_fpllpLoopMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat}
    (hoff : off = 0 ∨ off = 48 ∨ off = 96 ∨ off = 104 ∨ off = 112 ∨ off = 120) :
    ¬FPLLPLoopMod lay (lay.sb + off) := by
  intro h
  have hle_sb := lay.bBase_end_le_sb
  rcases h with h | h | h | h | h | h | h | h | h | h
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · simp only [InRange] at h; rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · exact not_fpLovMod_hdr lay (by
      rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (Or.inr (Or.inl h))
  · simp only [InRange] at h; rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · simp only [InRange, FPLayout.dBase, FPLayout.tb] at h
    rcases hoff with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

private theorem not_fpllpLoopMod_240 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPLLPLoopMod lay (lay.sb + 240) := by
  intro h
  have hle_sb := lay.bBase_end_le_sb
  rcases h with h | h | h | h | h | h | h | h | h | h
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · simp only [InRange] at h; omega
  · exact not_fpLovMod_240 lay (Or.inr (Or.inl h))
  · simp only [InRange] at h; omega
  · simp only [InRange, FPLayout.dBase, FPLayout.tb] at h; omega

private theorem not_fpllpLoopMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPLLPLoopMod lay (lay.slot 20 + 8 * t) := by
  intro h
  have hle_sb := lay.bBase_end_le_sb
  rcases h with h | h | h | h | h | h | h | h | h | h
  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega
  · exact not_fpLovMod_tone lay ht (Or.inr (Or.inl h))
  · simp only [InRange, FPLayout.slot, FPLayout.tb] at h; omega
  · simp only [InRange, FPLayout.slot, FPLayout.dBase] at h; omega

/-- Helper: `t1`, `mu2_d`, `R_i + mu2_d` bounds for Lovasz arithmetic (`1165..1253`). -/
private theorem lovasz_arith_bounds (p : FPParams) {k i : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} (hk : k ≤ FP_N) (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500) :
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
  have hfit := p.chol_red_fits hk hi inv hrows hmu_i
  have hMU_err := (hfit.2.2.2.2.2.2.1 (i - 1) (by omega)).2
  have hRi_err := hfit.2.2.2.2.2.2.2 hi1
  have hD_err := inv.hD_err (i - 1) (by omega)
  have hKi : (16579 / 5000 : ℚ) ^ i ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
  have hKim1 : (16579 / 5000 : ℚ) ^ (i - 1) ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
  have heps_i : (16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P ≤ 1 / 45000000 := by
    rw [div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have heps_im1 : (16579 / 5000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P ≤ 1 / 45000000 := by
    rw [div_le_iff₀ hP_pos]; linarith [p.hP_big]
  have hMU_abs : |(MU_im1 : ℚ)| ≤ (2 : ℚ) ^ FP_P := by
    have htri := abs_add_le ((MU_im1 : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i (i - 1) hi (by omega))
      (gsMuQ B i (i - 1) hi (by omega))
    rw [sub_add_cancel] at htri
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
  have h2P_lt_W : (2 : ℚ) ^ FP_P < (2 : ℚ) ^ (64 * FP_L_W - 1) :=
    pow_lt_pow_right₀ (by norm_num) (by have := p.hP_eq; have := p.hP_lt_W; omega)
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
      have hmul : (16579 / 5000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega) ≤ (1 / 45000000 : ℚ) * p.S1 ^ 2 :=
        mul_le_mul heps_im1 hgs hgs_im1_nn (by norm_num)
      have h69 : 95 * ((16579 / 5000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P) * gsSqQ B (i - 1) (by omega) =
          95 * ((16579 / 5000 : ℚ) ^ (i - 1) / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega)) := by ring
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
      have hRi_err' : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
          68 * ((16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega)) := by
        simpa only [R_i, mul_assoc] using hRi_err
      have hmul : (16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P * gsSqQ B (i - 1) (by omega) ≤ (1 / 45000000 : ℚ) * p.S1 ^ 2 :=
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
-- 3. Verified `fl_lovasz` (`1162..1253` -> `1254` [swap] or `1288` [pass])
-- =====================================================================

private abbrev FPLovPostCholMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (a : Nat) : Prop :=
  MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20)

private theorem not_fpLovPostCholMod_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {off : Nat} (hoff : off = 48 ∨ off = 64) :
    ¬FPLovPostCholMod lay (lay.sb + off) := by
  intro h
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
  rcases hoff with rfl | rfl <;> (rcases h with h | h <;> omega)

private theorem not_fpLovPostCholMod_240 {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) : ¬FPLovPostCholMod lay (lay.sb + 240) := by
  intro h
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_tone {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {t : Nat} (ht : t < FP_L_W) :
    ¬FPLovPostCholMod lay (lay.slot 20 + 8 * t) := by
  intro h
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.tb] at h
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_bAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r c t : Nat} (hr : r < k) (hc : c < k) (ht : t < FP_L_B) :
    ¬FPLovPostCholMod lay (lay.bAddr r c + 8 * t) := by
  intro h
  have hlt := lay.bAddr_lt_sb hr hc ht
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

private theorem not_fpLovPostCholMod_muAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a b t : Nat} :
    ¬FPLovPostCholMod lay (lay.muAddr a b + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

private theorem not_fpLovPostCholMod_invDAddr {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {a t : Nat} :
    ¬FPLovPostCholMod lay (lay.invDAddr a + 8 * t) := by
  intro h
  have hlo : lay.muBase ≤ lay.invDAddr a + 8 * t := by simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
  simp only [FPLovPostCholMod, MulsHdr, InRange, FPLayout.slot, FPLayout.muBase, FPLayout.muRowBase,
    FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo
  rcases h with h | h <;> omega

/-- Verified Lovasz inequality check (`1165..1253`, excluding Cholesky!): takes already-computed
`R_row[0..i]` and `MU_row[0..i-1]`, runs in `cyLovChk` cycles, and branches to `1254` (swap) or `1288` (`fl_pass`). -/
theorem run_fl_lovasz_chk {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s4 : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500)
    (hmu_s : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 48469 / 96750)
    (hpc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lovasz_chk))
    (hregs4 : FPRegs lay s4)
    (h64_4 : rdW s4 (lay.sb + 64) = BitVec.ofNat 64 i)
    (h240_4 : rdW s4 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num)
    (hD_im1_4 : getS s4 (lay.dAddr (i - 1)) FP_L_W = D (i - 1))
    (hR4 : ∀ t ≤ i, getS s4 (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t)
    (hMUr4 : ∀ t < i, getS s4 (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) :
    ∃ sf : State, GuardedRunsLe regions s4 sf cyLovChk cyLovChk ∧
      FPRegs lay sf ∧
      MemExcept s4 sf (FPLovPostCholMod lay) ∧
      (∀ t ≤ i, getS sf (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 779) ∧
          gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
            ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega)) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass) ∧
          gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi ∧
          |((fpCholR B MU D i FP_P hi i : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
            95 * ((16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi ∧
          (∀ t (ht : t < i),
            |((fpCholMU B MU D i FP_P hi t : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)| ≤
              117 * ((16579 / 5000 : ℚ) ^ t / (2 : ℚ) ^ FP_P)))) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs240r := hhdr.toRead.word (show 30 < 32 by decide)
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
  have hfit := p.chol_red_fits hkN hi inv hrows hmu_i
  have harith := lovasz_arith_bounds p hkN hi1 hi inv hrows hmu_i
  let R_i : Int := fpCholR B MU D i FP_P hi i
  let MU_im1 : Int := fpCholMU B MU D i FP_P hi (i - 1)
  let t1 : Int := (MU_im1 * MU_im1) / ((2 : Int) ^ FP_P)
  let mu2_d : Int := (t1 * D (i - 1)) / ((2 : Int) ^ FP_P)
  -- 1165..1174: bi_mul_s(slot 16, muRowAddr (i - 1), muRowAddr (i - 1), FP_L_W)
  obtain ⟨m1, rm1, hpcm1, hmm1, hx5_m1, hrm1⟩ := step_ld_ex (regions := regions) (s := s4)
    (idx := 690) (addr := lay.sb + 64) (by omega) hpc4 dec_690
    (by rw [hregs4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨m2, rm2, hpcm2, hmm2, hx5_m2, hrm2⟩ := step_addi_neg1_ex (idx := 691) (rd := .x5)
    (by omega) hpcm1 dec_691 (hx5_m1.trans h64_4) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨m3, rm3, hpcm3, hmm3, hx5_m3, hrm3⟩ := step_mul_nat_ex (idx := 692) (rd := .x5)
    (by omega) hpcm2 dec_692 hx5_m2 ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs4.hx18)) (by decide)
  obtain ⟨m4, rm4, hpcm4, hmm4, hx11_m4, hrm4⟩ := step_add_nat_ex (idx := 693) (rd := .x11)
    (by omega) hpcm3 dec_693 ((hrm3 .x25 (by decide)).trans ((hrm2 .x25 (by decide)).trans ((hrm1 .x25 (by decide)).trans hregs4.hx25))) hx5_m3 (by decide)
  obtain ⟨m5, rm5, hpcm5, hmm5, hx12_m5, hrm5⟩ := step_addi_nat_ex (idx := 694) (rd := .x12) (off := 0)
    (by omega) hpcm4 dec_694 hx11_m4 (by decide) (by decide) (by decide)
  obtain ⟨m6, rm6, hpcm6, hmm6, hx10_m6, hrm6⟩ := step_li_nat_ex (idx := 695) (rd := .x10) (rd_nat := 16)
    (by omega) hpcm5 dec_695 (by decide) (by decide) (by decide)
  obtain ⟨m7, rm7, hpcm7, hmm7, hx10_m7, hrm7⟩ := step_mul_nat_ex (idx := 696) (rd := .x10)
    (by omega) hpcm6 dec_696 hx10_m6
    ((hrm6 .x18 (by decide)).trans ((hrm5 .x18 (by decide)).trans ((hrm4 .x18 (by decide)).trans ((hrm3 .x18 (by decide)).trans ((hrm2 .x18 (by decide)).trans ((hrm1 .x18 (by decide)).trans hregs4.hx18)))))) (by decide)
  obtain ⟨m8, rm8, hpcm8, hmm8, hx10_m8, hrm8⟩ := step_add_nat_ex (idx := 697) (rd := .x10)
    (by omega) hpcm7 dec_697
    ((hrm7 .x22 (by decide)).trans ((hrm6 .x22 (by decide)).trans ((hrm5 .x22 (by decide)).trans ((hrm4 .x22 (by decide)).trans ((hrm3 .x22 (by decide)).trans ((hrm2 .x22 (by decide)).trans ((hrm1 .x22 (by decide)).trans hregs4.hx22))))))) hx10_m7 (by decide)
  obtain ⟨m9, rm9, hpcm9, hmm9, hx13_m9, hrm9⟩ := step_addi_nat_ex (idx := 698) (rd := .x13) (off := 0)
    (by omega) hpcm8 dec_698
    ((hrm8 .x9 (by decide)).trans ((hrm7 .x9 (by decide)).trans ((hrm6 .x9 (by decide)).trans ((hrm5 .x9 (by decide)).trans ((hrm4 .x9 (by decide)).trans ((hrm3 .x9 (by decide)).trans ((hrm2 .x9 (by decide)).trans ((hrm1 .x9 (by decide)).trans hregs4.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨m10, rm10, hpcm10, hmm10, hx1_m10, hrm10⟩ := step_jal_ex (regions := regions) (s := m9)
    (idx := 699) (target := 107) (rd := .x1) (by omega) hpcm9 dec_699
    (pc_jal_bwd (idx := 699) (off := 2094784) (target := 107) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm_m10_4 : m10.mem = s4.mem :=
    hmm10.trans (hmm9.trans (hmm8.trans (hmm7.trans (hmm6.trans (hmm5.trans (hmm4.trans (hmm3.trans (hmm2.trans hmm1))))))))
  have hregs_m10 : FPRegs lay m10 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrm10 r hne.2.2.2.2.2).trans ((hrm9 r hne.2.2.2.2.1).trans ((hrm8 r hne.2.1).trans
        ((hrm7 r hne.2.1).trans ((hrm6 r hne.2.1).trans ((hrm5 r hne.2.2.2.1).trans
          ((hrm4 r hne.2.2.1).trans ((hrm3 r hne.1).trans ((hrm2 r hne.1).trans (hrm1 r hne.1)))))))))) hregs4
  have hmur_im1_ok := (lay.muRowAddr_ok (by omega : i - 1 < k)).toRead
  have hmur_ge : lay.muRowBase ≤ lay.muRowAddr (i - 1) := by simp only [FPLayout.muRowAddr]; omega
  obtain ⟨m11, rm11, hpcm11, hreg_m11, hmem_m11, hmul_m11⟩ := run_bi_mul_s (regions := regions) (s := m10)
    (dst := lay.slot 16) (pa := lay.muRowAddr (i - 1)) (pb := lay.muRowAddr (i - 1)) (L := FP_L_W)
    (sb := lay.sb) (tb := lay.tb) (ret := 700)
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
    (((hrm10 .x12 (by decide)).trans ((hrm9 .x12 (by decide)).trans ((hrm8 .x12 (by decide)).trans ((hrm7 .x12 (by decide)).trans ((hrm6 .x12 (by decide)).trans hx12_m5))))) |>.trans (by simp [FPLayout.muRowAddr]))
    ((hrm10 .x13 (by decide)).trans (by simpa using hx13_m9))
    hregs_m10.hx18 hregs_m10.hx21 hregs_m10.hx22
    (Or.inl (by simp only [FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at hmur_ge ⊢; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at hmur_ge ⊢; omega))
    (by have := lay.sbEnd_lt_pow64; have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
        have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
          have := Nat.sub_add_cancel hi1; calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
            _ = i * (8 * FP_L_W) := by rw [this]
        simp only [FPLayout.muRowAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase] at *; omega)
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
  obtain ⟨c1, rc1, hpcc1, hmc1, hx10_c1, hrc1⟩ := step_li_nat_ex (idx := 700) (rd := .x10) (rd_nat := 14)
    (by omega) hpcm11 dec_700 (by decide) (by decide) (by decide)
  obtain ⟨c2, rc2, hpcc2, hmc2, hx10_c2, hrc2⟩ := step_mul_nat_ex (idx := 701) (rd := .x10)
    (by omega) hpcc1 dec_701 hx10_c1 ((hrc1 .x18 (by decide)).trans hregs_m11.hx18) (by decide)
  obtain ⟨c3, rc3, hpcc3, hmc3, hx10_c3, hrc3⟩ := step_add_nat_ex (idx := 702) (rd := .x10)
    (by omega) hpcc2 dec_702 ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22)) hx10_c2 (by decide)
  obtain ⟨c4, rc4, hpcc4, hmc4, hx6_c4, hrc4⟩ := step_li_nat_ex (idx := 703) (rd := .x6) (rd_nat := 16)
    (by omega) hpcc3 dec_703 (by decide) (by decide) (by decide)
  obtain ⟨c5, rc5, hpcc5, hmc5, hx6_c5, hrc5⟩ := step_mul_nat_ex (idx := 704) (rd := .x6)
    (by omega) hpcc4 dec_704 hx6_c4
    ((hrc4 .x18 (by decide)).trans ((hrc3 .x18 (by decide)).trans ((hrc2 .x18 (by decide)).trans ((hrc1 .x18 (by decide)).trans hregs_m11.hx18)))) (by decide)
  obtain ⟨c6, rc6, hpcc6, hmc6, hx6_c6, hrc6⟩ := step_add_nat_ex (idx := 705) (rd := .x6)
    (by omega) hpcc5 dec_705
    ((hrc5 .x22 (by decide)).trans ((hrc4 .x22 (by decide)).trans ((hrc3 .x22 (by decide)).trans ((hrc2 .x22 (by decide)).trans ((hrc1 .x22 (by decide)).trans hregs_m11.hx22))))) hx6_c5 (by decide)
  obtain ⟨c7, rc7, hpcc7, hmc7, hx7_c7, hrc7⟩ := step_li_nat_ex (idx := 706) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpcc6 dec_706 (by decide) (by decide) (by decide)
  obtain ⟨c8, rc8, hpcc8, hmc8, hx11_c8, hrc8⟩ := step_add_nat_ex (idx := 707) (rd := .x11)
    (by omega) hpcc7 dec_707 ((hrc7 .x6 (by decide)).trans hx6_c6) hx7_c7 (by decide)
  obtain ⟨c9, rc9, hpcc9, hmc9, hx12_c9, hrc9⟩ := step_addi_nat_ex (idx := 708) (rd := .x12) (off := 0)
    (by omega) hpcc8 dec_708
    ((hrc8 .x9 (by decide)).trans ((hrc7 .x9 (by decide)).trans ((hrc6 .x9 (by decide)).trans ((hrc5 .x9 (by decide)).trans ((hrc4 .x9 (by decide)).trans ((hrc3 .x9 (by decide)).trans ((hrc2 .x9 (by decide)).trans ((hrc1 .x9 (by decide)).trans hregs_m11.hx9))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨c10, rc10, hpcc10, hmc10, hx1_c10, hrc10⟩ := step_jal_ex (regions := regions) (s := c9)
    (idx := 709) (target := 13) (rd := .x1) (by omega) hpcc9 dec_709
    (pc_jal_bwd (idx := 709) (off := 2094368) (target := 13) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (dst := lay.slot 14) (src := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 710)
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
    rw [hmem_c11_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inr rfl)), h64_4]
  obtain ⟨d1, rd1, hpcd1, hmd1, hx5_d1, hrd1⟩ := step_ld_ex (regions := regions) (s := c11)
    (idx := 710) (addr := lay.sb + 64) (by omega) hpcc11 dec_710
    (by rw [hregs_c11.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨d2, rd2, hpcd2, hmd2, hx5_d2, hrd2⟩ := step_addi_neg1_ex (idx := 711) (rd := .x5)
    (by omega) hpcd1 dec_711 (hx5_d1.trans h64_c11) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨d3, rd3, hpcd3, hmd3, hx5_d3, hrd3⟩ := step_mul_nat_ex (idx := 712) (rd := .x5)
    (by omega) hpcd2 dec_712 hx5_d2 ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)) (by decide)
  obtain ⟨d4, rd4, hpcd4, hmd4, hx12_d4, hrd4⟩ := step_add_nat_ex (idx := 713) (rd := .x12)
    (by omega) hpcd3 dec_713 ((hrd3 .x23 (by decide)).trans ((hrd2 .x23 (by decide)).trans ((hrd1 .x23 (by decide)).trans hregs_c11.hx23))) hx5_d3 (by decide)
  obtain ⟨d5, rd5, hpcd5, hmd5, hx10_d5, hrd5⟩ := step_li_nat_ex (idx := 714) (rd := .x10) (rd_nat := 16)
    (by omega) hpcd4 dec_714 (by decide) (by decide) (by decide)
  obtain ⟨d6, rd6, hpcd6, hmd6, hx10_d6, hrd6⟩ := step_mul_nat_ex (idx := 715) (rd := .x10)
    (by omega) hpcd5 dec_715 hx10_d5
    ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18))))) (by decide)
  obtain ⟨d7, rd7, hpcd7, hmd7, hx10_d7, hrd7⟩ := step_add_nat_ex (idx := 716) (rd := .x10)
    (by omega) hpcd6 dec_716
    ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22)))))) hx10_d6 (by decide)
  obtain ⟨d8, rd8, hpcd8, hmd8, hx11_d8, hrd8⟩ := step_li_nat_ex (idx := 717) (rd := .x11) (rd_nat := 14)
    (by omega) hpcd7 dec_717 (by decide) (by decide) (by decide)
  obtain ⟨d9, rd9, hpcd9, hmd9, hx11_d9, hrd9⟩ := step_mul_nat_ex (idx := 718) (rd := .x11)
    (by omega) hpcd8 dec_718 hx11_d8
    ((hrd8 .x18 (by decide)).trans ((hrd7 .x18 (by decide)).trans ((hrd6 .x18 (by decide)).trans ((hrd5 .x18 (by decide)).trans ((hrd4 .x18 (by decide)).trans ((hrd3 .x18 (by decide)).trans ((hrd2 .x18 (by decide)).trans ((hrd1 .x18 (by decide)).trans hregs_c11.hx18)))))))) (by decide)
  obtain ⟨d10, rd10, hpcd10, hmd10, hx11_d10, hrd10⟩ := step_add_nat_ex (idx := 719) (rd := .x11)
    (by omega) hpcd9 dec_719
    ((hrd9 .x22 (by decide)).trans ((hrd8 .x22 (by decide)).trans ((hrd7 .x22 (by decide)).trans ((hrd6 .x22 (by decide)).trans ((hrd5 .x22 (by decide)).trans ((hrd4 .x22 (by decide)).trans ((hrd3 .x22 (by decide)).trans ((hrd2 .x22 (by decide)).trans ((hrd1 .x22 (by decide)).trans hregs_c11.hx22))))))))) hx11_d9 (by decide)
  obtain ⟨d11, rd11, hpcd11, hmd11, hx13_d11, hrd11⟩ := step_addi_nat_ex (idx := 720) (rd := .x13) (off := 0)
    (by omega) hpcd10 dec_720
    ((hrd10 .x9 (by decide)).trans ((hrd9 .x9 (by decide)).trans ((hrd8 .x9 (by decide)).trans ((hrd7 .x9 (by decide)).trans ((hrd6 .x9 (by decide)).trans ((hrd5 .x9 (by decide)).trans ((hrd4 .x9 (by decide)).trans ((hrd3 .x9 (by decide)).trans ((hrd2 .x9 (by decide)).trans ((hrd1 .x9 (by decide)).trans hregs_c11.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨d12, rd12, hpcd12, hmd12, hx1_d12, hrd12⟩ := step_jal_ex (regions := regions) (s := d11)
    (idx := 721) (target := 107) (rd := .x1) (by omega) hpcd11 dec_721
    (pc_jal_bwd (idx := 721) (off := 2094696) (target := 107) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (sb := lay.sb) (tb := lay.tb) (ret := 722)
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
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase] at hdim1_ge ⊢; omega))
    (by have := hslot16_ok.lt_pow64; simp only [FPLayout.slot] at *; omega)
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
    rw [hmem_d13_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inr rfl)), h64_4]
  obtain ⟨e1, re1, hpce1, hme1, hx5_e1, hre1⟩ := step_ld_ex (regions := regions) (s := d13)
    (idx := 722) (addr := lay.sb + 64) (by omega) hpcd13 dec_722
    (by rw [hregs_d13.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨e2, re2, hpce2, hme2, hx5_e2, hre2⟩ := step_mul_nat_ex (idx := 723) (rd := .x5)
    (by omega) hpce1 dec_723 (hx5_e1.trans h64_d13) ((hre1 .x18 (by decide)).trans hregs_d13.hx18) (by decide)
  obtain ⟨e3, re3, hpce3, hme3, hx11_e3, hre3⟩ := step_add_nat_ex (idx := 724) (rd := .x11)
    (by omega) hpce2 dec_724 ((hre2 .x24 (by decide)).trans ((hre1 .x24 (by decide)).trans hregs_d13.hx24)) hx5_e2 (by decide)
  obtain ⟨e4, re4, hpce4, hme4, hx6_e4, hre4⟩ := step_li_nat_ex (idx := 725) (rd := .x6) (rd_nat := 16)
    (by omega) hpce3 dec_725 (by decide) (by decide) (by decide)
  obtain ⟨e5, re5, hpce5, hme5, hx6_e5, hre5⟩ := step_mul_nat_ex (idx := 726) (rd := .x6)
    (by omega) hpce4 dec_726 hx6_e4
    ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18)))) (by decide)
  obtain ⟨e6, re6, hpce6, hme6, hx6_e6, hre6⟩ := step_add_nat_ex (idx := 727) (rd := .x6)
    (by omega) hpce5 dec_727
    ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22))))) hx6_e5 (by decide)
  obtain ⟨e7, re7, hpce7, hme7, hx7_e7, hre7⟩ := step_li_nat_ex (idx := 728) (rd := .x7) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpce6 dec_728 (by decide) (by decide) (by decide)
  obtain ⟨e8, re8, hpce8, hme8, hx12_e8, hre8⟩ := step_add_nat_ex (idx := 729) (rd := .x12)
    (by omega) hpce7 dec_729 ((hre7 .x6 (by decide)).trans hx6_e6) hx7_e7 (by decide)
  obtain ⟨e9, re9, hpce9, hme9, hx10_e9, hre9⟩ := step_li_nat_ex (idx := 730) (rd := .x10) (rd_nat := 15)
    (by omega) hpce8 dec_730 (by decide) (by decide) (by decide)
  obtain ⟨e10, re10, hpce10, hme10, hx10_e10, hre10⟩ := step_mul_nat_ex (idx := 731) (rd := .x10)
    (by omega) hpce9 dec_731 hx10_e9
    ((hre9 .x18 (by decide)).trans ((hre8 .x18 (by decide)).trans ((hre7 .x18 (by decide)).trans ((hre6 .x18 (by decide)).trans ((hre5 .x18 (by decide)).trans ((hre4 .x18 (by decide)).trans ((hre3 .x18 (by decide)).trans ((hre2 .x18 (by decide)).trans ((hre1 .x18 (by decide)).trans hregs_d13.hx18))))))))) (by decide)
  obtain ⟨e11, re11, hpce11, hme11, hx10_e11, hre11⟩ := step_add_nat_ex (idx := 732) (rd := .x10)
    (by omega) hpce10 dec_732
    ((hre10 .x22 (by decide)).trans ((hre9 .x22 (by decide)).trans ((hre8 .x22 (by decide)).trans ((hre7 .x22 (by decide)).trans ((hre6 .x22 (by decide)).trans ((hre5 .x22 (by decide)).trans ((hre4 .x22 (by decide)).trans ((hre3 .x22 (by decide)).trans ((hre2 .x22 (by decide)).trans ((hre1 .x22 (by decide)).trans hregs_d13.hx22)))))))))) hx10_e10 (by decide)
  obtain ⟨e12, re12, hpce12, hme12, hx13_e12, hre12⟩ := step_addi_nat_ex (idx := 733) (rd := .x13) (off := 0)
    (by omega) hpce11 dec_733
    ((hre11 .x9 (by decide)).trans ((hre10 .x9 (by decide)).trans ((hre9 .x9 (by decide)).trans ((hre8 .x9 (by decide)).trans ((hre7 .x9 (by decide)).trans ((hre6 .x9 (by decide)).trans ((hre5 .x9 (by decide)).trans ((hre4 .x9 (by decide)).trans ((hre3 .x9 (by decide)).trans ((hre2 .x9 (by decide)).trans ((hre1 .x9 (by decide)).trans hregs_d13.hx9)))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨e13, re13, hpce13, hme13, hx1_e13, hre13⟩ := step_jal_ex (regions := regions) (s := e12)
    (idx := 734) (target := 33) (rd := .x1) (by omega) hpce12 dec_734
    (pc_jal_bwd (idx := 734) (off := 2094348) (target := 33) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (dst := lay.slot 15) (pa := lay.rAddr i) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 735)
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
  obtain ⟨f1, rf1, hpcf1, hmf1, hx10_f1, hrf1⟩ := step_li_nat_ex (idx := 735) (rd := .x10) (rd_nat := 14)
    (by omega) hpce14 dec_735 (by decide) (by decide) (by decide)
  obtain ⟨f2, rf2, hpcf2, hmf2, hx10_f2, hrf2⟩ := step_mul_nat_ex (idx := 736) (rd := .x10)
    (by omega) hpcf1 dec_736 hx10_f1 ((hrf1 .x18 (by decide)).trans hregs_e14.hx18) (by decide)
  obtain ⟨f3, rf3, hpcf3, hmf3, hx10_f3, hrf3⟩ := step_add_nat_ex (idx := 737) (rd := .x10)
    (by omega) hpcf2 dec_737 ((hrf2 .x22 (by decide)).trans ((hrf1 .x22 (by decide)).trans hregs_e14.hx22)) hx10_f2 (by decide)
  obtain ⟨f4, rf4, hpcf4, hmf4, hx11_f4, hrf4⟩ := step_li_nat_ex (idx := 738) (rd := .x11) (rd_nat := FP_DELTA_DEN)
    (by omega) hpcf3 dec_738 (by decide) (by decide) (by decide)
  obtain ⟨f5, rf5, hpcf5, hmf5, hx12_f5, hrf5⟩ := step_addi_nat_ex (idx := 739) (rd := .x12) (off := 0)
    (by omega) hpcf4 dec_739
    ((hrf4 .x9 (by decide)).trans ((hrf3 .x9 (by decide)).trans ((hrf2 .x9 (by decide)).trans ((hrf1 .x9 (by decide)).trans hregs_e14.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨f6, rf6, hpcf6, hmf6, hx1_f6, hrf6⟩ := step_jal_ex (regions := regions) (s := f5)
    (idx := 740) (target := 23) (rd := .x1) (by omega) hpcf5 dec_740
    (pc_jal_bwd (idx := 740) (off := 2094284) (target := 23) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmf6_e14 : f6.mem = e14.mem := hmf6.trans (hmf5.trans (hmf4.trans (hmf3.trans (hmf2.trans hmf1))))
  have hregs_f6 : FPRegs lay f6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf6 r hne.2.2.2).trans ((hrf5 r hne.2.2.1).trans ((hrf4 r hne.2.1).trans
        ((hrf3 r hne.1).trans ((hrf2 r hne.1).trans (hrf1 r hne.1)))))) hregs_e14
  obtain ⟨f7, rf7, hpcf7, hreg_f7, hmem_f7, hset_f7⟩ := run_bi_set_i64 (regions := regions) (s := f6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 741) (val := BitVec.ofNat 64 FP_DELTA_DEN)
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
  obtain ⟨g1, rg1, hpcg1, hmg1, hx10_g1, hrg1⟩ := step_li_nat_ex (idx := 741) (rd := .x10) (rd_nat := 16)
    (by omega) hpcf7 dec_741 (by decide) (by decide) (by decide)
  obtain ⟨g2, rg2, hpcg2, hmg2, hx10_g2, hrg2⟩ := step_mul_nat_ex (idx := 742) (rd := .x10)
    (by omega) hpcg1 dec_742 hx10_g1 ((hrg1 .x18 (by decide)).trans hregs_f7.hx18) (by decide)
  obtain ⟨g3, rg3, hpcg3, hmg3, hx10_g3, hrg3⟩ := step_add_nat_ex (idx := 743) (rd := .x10)
    (by omega) hpcg2 dec_743 ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)) hx10_g2 (by decide)
  obtain ⟨g4, rg4, hpcg4, hmg4, hx11_g4, hrg4⟩ := step_li_nat_ex (idx := 744) (rd := .x11) (rd_nat := 15)
    (by omega) hpcg3 dec_744 (by decide) (by decide) (by decide)
  obtain ⟨g5, rg5, hpcg5, hmg5, hx11_g5, hrg5⟩ := step_mul_nat_ex (idx := 745) (rd := .x11)
    (by omega) hpcg4 dec_745 hx11_g4
    ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18)))) (by decide)
  obtain ⟨g6, rg6, hpcg6, hmg6, hx11_g6, hrg6⟩ := step_add_nat_ex (idx := 746) (rd := .x11)
    (by omega) hpcg5 dec_746
    ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22))))) hx11_g5 (by decide)
  obtain ⟨g7, rg7, hpcg7, hmg7, hx12_g7, hrg7⟩ := step_li_nat_ex (idx := 747) (rd := .x12) (rd_nat := 14)
    (by omega) hpcg6 dec_747 (by decide) (by decide) (by decide)
  obtain ⟨g8, rg8, hpcg8, hmg8, hx12_g8, hrg8⟩ := step_mul_nat_ex (idx := 748) (rd := .x12)
    (by omega) hpcg7 dec_748 hx12_g7
    ((hrg7 .x18 (by decide)).trans ((hrg6 .x18 (by decide)).trans ((hrg5 .x18 (by decide)).trans ((hrg4 .x18 (by decide)).trans ((hrg3 .x18 (by decide)).trans ((hrg2 .x18 (by decide)).trans ((hrg1 .x18 (by decide)).trans hregs_f7.hx18))))))) (by decide)
  obtain ⟨g9, rg9, hpcg9, hmg9, hx12_g9, hrg9⟩ := step_add_nat_ex (idx := 749) (rd := .x12)
    (by omega) hpcg8 dec_749
    ((hrg8 .x22 (by decide)).trans ((hrg7 .x22 (by decide)).trans ((hrg6 .x22 (by decide)).trans ((hrg5 .x22 (by decide)).trans ((hrg4 .x22 (by decide)).trans ((hrg3 .x22 (by decide)).trans ((hrg2 .x22 (by decide)).trans ((hrg1 .x22 (by decide)).trans hregs_f7.hx22)))))))) hx12_g8 (by decide)
  obtain ⟨g10, rg10, hpcg10, hmg10, hx13_g10, hrg10⟩ := step_addi_nat_ex (idx := 750) (rd := .x13) (off := 0)
    (by omega) hpcg9 dec_750
    ((hrg9 .x9 (by decide)).trans ((hrg8 .x9 (by decide)).trans ((hrg7 .x9 (by decide)).trans ((hrg6 .x9 (by decide)).trans ((hrg5 .x9 (by decide)).trans ((hrg4 .x9 (by decide)).trans ((hrg3 .x9 (by decide)).trans ((hrg2 .x9 (by decide)).trans ((hrg1 .x9 (by decide)).trans hregs_f7.hx9)))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨g11, rg11, hpcg11, hmg11, hx1_g11, hrg11⟩ := step_jal_ex (regions := regions) (s := g10)
    (idx := 751) (target := 107) (rd := .x1) (by omega) hpcg10 dec_751
    (pc_jal_bwd (idx := 751) (off := 2094576) (target := 107) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (sb := lay.sb) (tb := lay.tb) (ret := 752)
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
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (by have := hslot16_ok.lt_pow64; simp only [FPLayout.slot] at *; omega)
  have hregs_g12 : FPRegs lay g12 := FPRegs.of_calleeSaved hreg_g12 hregs_g11
  have hmem_g12_4 : MemExcept s4 g12 (FPLovPostCholMod lay) :=
    (hmem_f7_4.trans (MemExcept.of_mem_eq hmg11_f7 _)).trans (hmem_g12.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hlhs_g12 : getS g12 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmul_g12, getS_of_mem_eq hmg11_f7 _ _, hsf_f7, getS_of_mem_eq hmg11_f7 _ _, hden_f7]; ring
  -- 1227..1232: bi_set_i64(slot 14, p.delta_num [loaded from sb+240], FP_L_W)
  have h240_g12 : rdW g12 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
    rw [hmem_g12_4 (lay.sb + 240) (by omega) (not_fpLovPostCholMod_240 lay), h240_4]
  obtain ⟨h1, rh1, hpch1, hmh1, hx10_h1, hrh1⟩ := step_li_nat_ex (idx := 752) (rd := .x10) (rd_nat := 14)
    (by omega) hpcg12 dec_752 (by decide) (by decide) (by decide)
  obtain ⟨h2, rh2, hpch2, hmh2, hx10_h2, hrh2⟩ := step_mul_nat_ex (idx := 753) (rd := .x10)
    (by omega) hpch1 dec_753 hx10_h1 ((hrh1 .x18 (by decide)).trans hregs_g12.hx18) (by decide)
  obtain ⟨h3, rh3, hpch3, hmh3, hx10_h3, hrh3⟩ := step_add_nat_ex (idx := 754) (rd := .x10)
    (by omega) hpch2 dec_754 ((hrh2 .x22 (by decide)).trans ((hrh1 .x22 (by decide)).trans hregs_g12.hx22)) hx10_h2 (by decide)
  obtain ⟨h4, rh4, hpch4, hmh4, hx11_h4, hrh4⟩ := step_ld_ex (regions := regions) (s := h3)
    (idx := 755) (addr := lay.sb + 240) (by omega) hpch3 dec_755
    (by rw [(hrh3 .x21 (by decide)).trans ((hrh2 .x21 (by decide)).trans ((hrh1 .x21 (by decide)).trans hregs_g12.hx21)),
      show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240r.1 hs240r.2.1 hs240r.2.2 (by decide)
  obtain ⟨h5, rh5, hpch5, hmh5, hx12_h5, hrh5⟩ := step_addi_nat_ex (idx := 756) (rd := .x12) (off := 0)
    (by omega) hpch4 dec_756
    ((hrh4 .x9 (by decide)).trans ((hrh3 .x9 (by decide)).trans ((hrh2 .x9 (by decide)).trans ((hrh1 .x9 (by decide)).trans hregs_g12.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨h6, rh6, hpch6, hmh6, hx1_h6, hrh6⟩ := step_jal_ex (regions := regions) (s := h5)
    (idx := 757) (target := 23) (rd := .x1) (by omega) hpch5 dec_757
    (pc_jal_bwd (idx := 757) (off := 2094216) (target := 23) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmh6_g12 : h6.mem = g12.mem := hmh6.trans (hmh5.trans (hmh4.trans (hmh3.trans (hmh2.trans hmh1))))
  have hregs_h6 : FPRegs lay h6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrh6 r hne.2.2.2).trans ((hrh5 r hne.2.2.1).trans ((hrh4 r hne.2.1).trans
        ((hrh3 r hne.1).trans ((hrh2 r hne.1).trans (hrh1 r hne.1)))))) hregs_g12
  obtain ⟨h7, rh7, hpch7, hreg_h7, hmem_h7, hset_h7⟩ := run_bi_set_i64 (regions := regions) (s := h6)
    (dst := lay.slot 14) (L := FP_L_W) (ret := 758) (val := BitVec.ofNat 64 p.delta_num)
    hslot14_ok hW_pos (by have := p.hW_lt; omega) (by omega) hpch6 hx1_h6
    ((hrh6 .x10 (by decide)).trans ((hrh5 .x10 (by decide)).trans ((hrh4 .x10 (by decide)).trans hx10_h3)))
    ((hrh6 .x11 (by decide)).trans ((hrh5 .x11 (by decide)).trans (hx11_h4.trans ((rdW_of_mem_eq (hmh3.trans (hmh2.trans hmh1)) _).trans h240_g12))))
    ((hrh6 .x12 (by decide)).trans (by simpa using hx12_h5))
  have hregs_h7 : FPRegs lay h7 := FPRegs.of_leaf hreg_h7 hregs_h6
  have hnum_h7 : getS h7 (lay.slot 14) FP_L_W = (p.delta_num : Int) := by
    rw [hset_h7, BitVec.toInt_eq_toNat_cond]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.hdelta_lt63; omega : p.delta_num < 2 ^ 64)]
    have := p.hdelta_lt63
    split_ifs <;> omega
  have hlhs_h7 : getS h7 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmem_h7.getS_eq hslot16_ok.lt_pow64 (Or.inr (by simp only [FPLayout.slot]; omega)),
        getS_of_mem_eq hmh6_g12 _ _, hlhs_g12]
  have hmem_h7_4 : MemExcept s4 h7 (FPLovPostCholMod lay) :=
    (hmem_g12_4.trans (MemExcept.of_mem_eq hmh6_g12 _)).trans
      ((MemExcept.of_memOnlyIn_range hmem_h7).mono fun a ha => by
        right; simp only [InRange, FPLayout.slot] at ha ⊢; omega)
  -- 1233..1244: bi_mul_s(slot 18, dAddr (i - 1), slot 14, FP_L_W) -> slot 18 = p.delta_num * D (i - 1)
  have h64_h7 : rdW h7 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_h7_4 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inr rfl)), h64_4]
  obtain ⟨p1, rp1, hpcp1, hmp1, hx5_p1, hrp1⟩ := step_ld_ex (regions := regions) (s := h7)
    (idx := 758) (addr := lay.sb + 64) (by omega) hpch7 dec_758
    (by rw [hregs_h7.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨p2, rp2, hpcp2, hmp2, hx5_p2, hrp2⟩ := step_addi_neg1_ex (idx := 759) (rd := .x5)
    (by omega) hpcp1 dec_759 (hx5_p1.trans h64_h7) (by omega) (by have := p.hN_lt; omega) (by decide)
  obtain ⟨p3, rp3, hpcp3, hmp3, hx5_p3, hrp3⟩ := step_mul_nat_ex (idx := 760) (rd := .x5)
    (by omega) hpcp2 dec_760 hx5_p2 ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)) (by decide)
  obtain ⟨p4, rp4, hpcp4, hmp4, hx11_p4, hrp4⟩ := step_add_nat_ex (idx := 761) (rd := .x11)
    (by omega) hpcp3 dec_761 ((hrp3 .x23 (by decide)).trans ((hrp2 .x23 (by decide)).trans ((hrp1 .x23 (by decide)).trans hregs_h7.hx23))) hx5_p3 (by decide)
  obtain ⟨p5, rp5, hpcp5, hmp5, hx10_p5, hrp5⟩ := step_li_nat_ex (idx := 762) (rd := .x10) (rd_nat := 18)
    (by omega) hpcp4 dec_762 (by decide) (by decide) (by decide)
  obtain ⟨p6, rp6, hpcp6, hmp6, hx10_p6, hrp6⟩ := step_mul_nat_ex (idx := 763) (rd := .x10)
    (by omega) hpcp5 dec_763 hx10_p5
    ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18))))) (by decide)
  obtain ⟨p7, rp7, hpcp7, hmp7, hx10_p7, hrp7⟩ := step_add_nat_ex (idx := 764) (rd := .x10)
    (by omega) hpcp6 dec_764
    ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22)))))) hx10_p6 (by decide)
  obtain ⟨p8, rp8, hpcp8, hmp8, hx12_p8, hrp8⟩ := step_li_nat_ex (idx := 765) (rd := .x12) (rd_nat := 14)
    (by omega) hpcp7 dec_765 (by decide) (by decide) (by decide)
  obtain ⟨p9, rp9, hpcp9, hmp9, hx12_p9, hrp9⟩ := step_mul_nat_ex (idx := 766) (rd := .x12)
    (by omega) hpcp8 dec_766 hx12_p8
    ((hrp8 .x18 (by decide)).trans ((hrp7 .x18 (by decide)).trans ((hrp6 .x18 (by decide)).trans ((hrp5 .x18 (by decide)).trans ((hrp4 .x18 (by decide)).trans ((hrp3 .x18 (by decide)).trans ((hrp2 .x18 (by decide)).trans ((hrp1 .x18 (by decide)).trans hregs_h7.hx18)))))))) (by decide)
  obtain ⟨p10, rp10, hpcp10, hmp10, hx12_p10, hrp10⟩ := step_add_nat_ex (idx := 767) (rd := .x12)
    (by omega) hpcp9 dec_767
    ((hrp9 .x22 (by decide)).trans ((hrp8 .x22 (by decide)).trans ((hrp7 .x22 (by decide)).trans ((hrp6 .x22 (by decide)).trans ((hrp5 .x22 (by decide)).trans ((hrp4 .x22 (by decide)).trans ((hrp3 .x22 (by decide)).trans ((hrp2 .x22 (by decide)).trans ((hrp1 .x22 (by decide)).trans hregs_h7.hx22))))))))) hx12_p9 (by decide)
  obtain ⟨p11, rp11, hpcp11, hmp11, hx13_p11, hrp11⟩ := step_addi_nat_ex (idx := 768) (rd := .x13) (off := 0)
    (by omega) hpcp10 dec_768
    ((hrp10 .x9 (by decide)).trans ((hrp9 .x9 (by decide)).trans ((hrp8 .x9 (by decide)).trans ((hrp7 .x9 (by decide)).trans ((hrp6 .x9 (by decide)).trans ((hrp5 .x9 (by decide)).trans ((hrp4 .x9 (by decide)).trans ((hrp3 .x9 (by decide)).trans ((hrp2 .x9 (by decide)).trans ((hrp1 .x9 (by decide)).trans hregs_h7.hx9))))))))))
    (by decide) (by decide) (by decide)
  obtain ⟨p12, rp12, hpcp12, hmp12, hx1_p12, hrp12⟩ := step_jal_ex (regions := regions) (s := p11)
    (idx := 769) (target := 107) (rd := .x1) (by omega) hpcp11 dec_769
    (pc_jal_bwd (idx := 769) (off := 2094504) (target := 107) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (sb := lay.sb) (tb := lay.tb) (ret := 770)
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
    (Or.inl (by simp only [FPLayout.slot, FPLayout.dBase, FPLayout.btmpBase] at hdim1_ge ⊢; omega))
    (Or.inr (by simp only [FPLayout.slot]; omega))
    (by have := lay.sbEnd_lt_pow64; have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
        have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
          have := Nat.sub_add_cancel hi1; calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
            _ = i * (8 * FP_L_W) := by rw [this]
        simp only [FPLayout.dAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at *; omega)
  have hregs_p13 : FPRegs lay p13 := FPRegs.of_calleeSaved hreg_p13 hregs_p12
  have hmem_p13_4 : MemExcept s4 p13 (FPLovPostCholMod lay) :=
    (hmem_h7_4.trans (MemExcept.of_mem_eq hmp12_h7 _)).trans (hmem_p13.mono fun a ha => by
      rcases ha with h|h|h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega
      · left; exact h
      · right; simp only [InRange, FPLayout.slot] at h ⊢; omega)
  have hrhs_p13 : getS p13 (lay.slot 18) (2 * FP_L_W) = (p.delta_num : Int) * D (i - 1) := by
    rw [hmul_p13, getS_of_mem_eq hmp12_h7 _ _, hmem_h7_4.getS_eq hdim1_ok.lt_pow64 (fun _ _ => not_fpLovPostCholMod_dAddr lay),
        hD_im1_4, getS_of_mem_eq hmp12_h7 _ _, hnum_h7]; ring
  have hlhs_p13 : getS p13 (lay.slot 16) (2 * FP_L_W) = (FP_DELTA_DEN : Int) * (R_i + mu2_d) := by
    rw [hmem_p13.getS_eq hslot16_ok.lt_pow64 (fun t ht h => by
      simp only [InRange, MulsHdr, FPLayout.slot, FPLayout.tb] at h
      rcases h with h|h|h <;> omega), getS_of_mem_eq hmp12_h7 _ _, hlhs_h7]
  -- 1245..1252: bi_cmp_s(slot 16, slot 18, 2 * FP_L_W)
  obtain ⟨q1, rq1, hpcq1, hmq1, hx10_q1, hrq1⟩ := step_li_nat_ex (idx := 770) (rd := .x10) (rd_nat := 16)
    (by omega) hpcp13 dec_770 (by decide) (by decide) (by decide)
  obtain ⟨q2, rq2, hpcq2, hmq2, hx10_q2, hrq2⟩ := step_mul_nat_ex (idx := 771) (rd := .x10)
    (by omega) hpcq1 dec_771 hx10_q1 ((hrq1 .x18 (by decide)).trans hregs_p13.hx18) (by decide)
  obtain ⟨q3, rq3, hpcq3, hmq3, hx10_q3, hrq3⟩ := step_add_nat_ex (idx := 772) (rd := .x10)
    (by omega) hpcq2 dec_772 ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22)) hx10_q2 (by decide)
  obtain ⟨q4, rq4, hpcq4, hmq4, hx11_q4, hrq4⟩ := step_li_nat_ex (idx := 773) (rd := .x11) (rd_nat := 18)
    (by omega) hpcq3 dec_773 (by decide) (by decide) (by decide)
  obtain ⟨q5, rq5, hpcq5, hmq5, hx11_q5, hrq5⟩ := step_mul_nat_ex (idx := 774) (rd := .x11)
    (by omega) hpcq4 dec_774 hx11_q4
    ((hrq4 .x18 (by decide)).trans ((hrq3 .x18 (by decide)).trans ((hrq2 .x18 (by decide)).trans ((hrq1 .x18 (by decide)).trans hregs_p13.hx18)))) (by decide)
  obtain ⟨q6, rq6, hpcq6, hmq6, hx11_q6, hrq6⟩ := step_add_nat_ex (idx := 775) (rd := .x11)
    (by omega) hpcq5 dec_775
    ((hrq5 .x22 (by decide)).trans ((hrq4 .x22 (by decide)).trans ((hrq3 .x22 (by decide)).trans ((hrq2 .x22 (by decide)).trans ((hrq1 .x22 (by decide)).trans hregs_p13.hx22))))) hx11_q5 (by decide)
  obtain ⟨q7, rq7, hpcq7, hmq7, hx12_q7, hrq7⟩ := step_slli1_nat_ex (idx := 776) (rd := .x12)
    (by omega) hpcq6 dec_776
    ((hrq6 .x9 (by decide)).trans ((hrq5 .x9 (by decide)).trans ((hrq4 .x9 (by decide)).trans ((hrq3 .x9 (by decide)).trans ((hrq2 .x9 (by decide)).trans ((hrq1 .x9 (by decide)).trans hregs_p13.hx9))))))
    (by have := p.hW_lt; omega) (by decide)
  obtain ⟨q8, rq8, hpcq8, hmq8, hx1_q8, hrq8⟩ := step_jal_ex (regions := regions) (s := q7)
    (idx := 777) (target := 64) (rd := .x1) (by omega) hpcq7 dec_777
    (pc_jal_bwd (idx := 777) (off := 2094300) (target := 64) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (pa := lay.slot 16) (pb := lay.slot 18) (L := 2 * FP_L_W) (ret := 778)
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
  rw [getS_of_mem_eq hmq8_p13 _ _, hlhs_p13, getS_of_mem_eq hmq8_p13 _ _, hrhs_p13] at hx10_q9
  have hlov := fp_lovasz_sound inv hi1 hi (hmu_s (i - 1) (by omega))
    (hfit.2.2.2.2.2.2.2 hi1) (hfit.2.2.2.2.2.2.1 (i - 1) (by omega)).2
    (by exact_mod_cast p.hdelta_den_pos) (by exact_mod_cast p.hdelta_le) p.halpha_def
  -- Assemble check run up to q9 (1165..1252)
  have hr_m := (((((((((GuardedRunsLe.of_exact rm1).thenDo (GuardedRunsLe.of_exact rm2)).thenDo (GuardedRunsLe.of_exact rm3)).thenDo (GuardedRunsLe.of_exact rm4)).thenDo (GuardedRunsLe.of_exact rm5)).thenDo (GuardedRunsLe.of_exact rm6)).thenDo (GuardedRunsLe.of_exact rm7)).thenDo (GuardedRunsLe.of_exact rm8)).thenDo (GuardedRunsLe.of_exact rm9)).thenDo (GuardedRunsLe.of_exact rm10) |>.thenDo rm11
  have hr_c := (((((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7)).thenDo (GuardedRunsLe.of_exact rc8)).thenDo (GuardedRunsLe.of_exact rc9)).thenDo (GuardedRunsLe.of_exact rc10) |>.thenDo rc11
  have hr_d := (((((((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo (GuardedRunsLe.of_exact rd7)).thenDo (GuardedRunsLe.of_exact rd8)).thenDo (GuardedRunsLe.of_exact rd9)).thenDo (GuardedRunsLe.of_exact rd10)).thenDo (GuardedRunsLe.of_exact rd11)).thenDo (GuardedRunsLe.of_exact rd12) |>.thenDo rd13
  have hr_e := ((((((((((((GuardedRunsLe.of_exact re1).thenDo (GuardedRunsLe.of_exact re2)).thenDo (GuardedRunsLe.of_exact re3)).thenDo (GuardedRunsLe.of_exact re4)).thenDo (GuardedRunsLe.of_exact re5)).thenDo (GuardedRunsLe.of_exact re6)).thenDo (GuardedRunsLe.of_exact re7)).thenDo (GuardedRunsLe.of_exact re8)).thenDo (GuardedRunsLe.of_exact re9)).thenDo (GuardedRunsLe.of_exact re10)).thenDo (GuardedRunsLe.of_exact re11)).thenDo (GuardedRunsLe.of_exact re12)).thenDo (GuardedRunsLe.of_exact re13) |>.thenDo re14
  have hr_f := (((((GuardedRunsLe.of_exact rf1).thenDo (GuardedRunsLe.of_exact rf2)).thenDo (GuardedRunsLe.of_exact rf3)).thenDo (GuardedRunsLe.of_exact rf4)).thenDo (GuardedRunsLe.of_exact rf5)).thenDo (GuardedRunsLe.of_exact rf6) |>.thenDo rf7
  have hr_g := ((((((((((GuardedRunsLe.of_exact rg1).thenDo (GuardedRunsLe.of_exact rg2)).thenDo (GuardedRunsLe.of_exact rg3)).thenDo (GuardedRunsLe.of_exact rg4)).thenDo (GuardedRunsLe.of_exact rg5)).thenDo (GuardedRunsLe.of_exact rg6)).thenDo (GuardedRunsLe.of_exact rg7)).thenDo (GuardedRunsLe.of_exact rg8)).thenDo (GuardedRunsLe.of_exact rg9)).thenDo (GuardedRunsLe.of_exact rg10)).thenDo (GuardedRunsLe.of_exact rg11) |>.thenDo rg12
  have hr_h := (((((GuardedRunsLe.of_exact rh1).thenDo (GuardedRunsLe.of_exact rh2)).thenDo (GuardedRunsLe.of_exact rh3)).thenDo (GuardedRunsLe.of_exact rh4)).thenDo (GuardedRunsLe.of_exact rh5)).thenDo (GuardedRunsLe.of_exact rh6) |>.thenDo rh7
  have hr_p := (((((((((((GuardedRunsLe.of_exact rp1).thenDo (GuardedRunsLe.of_exact rp2)).thenDo (GuardedRunsLe.of_exact rp3)).thenDo (GuardedRunsLe.of_exact rp4)).thenDo (GuardedRunsLe.of_exact rp5)).thenDo (GuardedRunsLe.of_exact rp6)).thenDo (GuardedRunsLe.of_exact rp7)).thenDo (GuardedRunsLe.of_exact rp8)).thenDo (GuardedRunsLe.of_exact rp9)).thenDo (GuardedRunsLe.of_exact rp10)).thenDo (GuardedRunsLe.of_exact rp11)).thenDo (GuardedRunsLe.of_exact rp12) |>.thenDo rp13
  have hr_q := (((((((GuardedRunsLe.of_exact rq1).thenDo (GuardedRunsLe.of_exact rq2)).thenDo (GuardedRunsLe.of_exact rq3)).thenDo (GuardedRunsLe.of_exact rq4)).thenDo (GuardedRunsLe.of_exact rq5)).thenDo (GuardedRunsLe.of_exact rq6)).thenDo (GuardedRunsLe.of_exact rq7)).thenDo (GuardedRunsLe.of_exact rq8) |>.thenDo rq9
  have hr_all := (((((((hr_m.thenDo hr_c).thenDo hr_d).thenDo hr_e).thenDo hr_f).thenDo hr_g).thenDo hr_h).thenDo hr_p).thenDo hr_q
  -- 1253: BGE x10, x0, fl_pass (1288)
  by_cases hlt : (FP_DELTA_DEN : Int) * (R_i + mu2_d) < (p.delta_num : Int) * D (i - 1)
  · -- Swap branch: x10 = -1, BGE not taken -> pc = 1254
    have hx10_neg : q9.getReg .x10 = BitVec.ofInt 64 (-1) := by
      rw [hx10_q9, ite_eq_left_iff.mpr (fun h => (h hlt).elim)]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 778) (target := 779) (by omega) hpcq9 dec_778
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx10_neg, getReg_x0, bv64_blt_neg1_zero, hpcq9, pc_add4]; rfl)
    have hsw_strict := hlov.1 hlt
    have hsw : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
        ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) := by
      have hpos := (bStar_props B inv.hdet (i - 1) (by omega)).2.1
      have hle : ((p.delta_num : ℚ) / (FP_DELTA_DEN : ℚ) + 1 / 100000) * gsSqQ B (i - 1) (by omega) ≤
          ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega) :=
        mul_le_mul_of_nonneg_right p.hd_swap_ge hpos.le
      exact lt_of_lt_of_le hsw_strict hle
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyLovChk; omega) (by unfold cyLovChk; omega),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_4.trans (MemExcept.of_mem_eq hmf _),
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay), hR4 t ht],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inl ⟨hpcf, hsw⟩⟩
  · -- Pass branch: x10 = 0 or 1, BGE taken -> pc = 1288 (fl_pass)
    have hge : (p.delta_num : Int) * D (i - 1) ≤ (FP_DELTA_DEN : Int) * (R_i + mu2_d) := le_of_not_gt hlt
    have hslt_false : (q9.getReg .x10).slt 0#64 = false := by
      rw [hx10_q9, ite_eq_right_iff.mpr (fun h => (hlt h).elim)]
      split_ifs <;> decide
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_br_ex (regions := regions) (s := q9)
      (idx := 778) (target := 813) (by omega) hpcq9 dec_778
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [getReg_x0, hslt_false, hpcq9]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (q9.setPC) (pc_branch_fwd (idx := 778) (off := 140) (target := 813) (by decide) (by omega)))
    have hpass := hlov.2 hge
    refine ⟨sf, (hr_all.thenDo (GuardedRunsLe.of_exact rf)).mono (by unfold cyLovChk; omega) (by unfold cyLovChk; omega),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_q9,
      hmem_q9_4.trans (MemExcept.of_mem_eq hmf _),
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_rAddr lay), hR4 t ht],
      fun t ht => by rw [getS_of_mem_eq hmf _ _, hmem_q9_4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muRowAddr lay), hMUr4 t ht],
      Or.inr ⟨hpcf, hpass.1, hpass.2, fun t ht => (hfit.2.2.2.2.2.2.1 t ht).2⟩⟩

/-- Full verified `fl_lovasz` (`1162..1253`): runs reduced Cholesky (`mode = 1`), then `run_fl_lovasz_chk`. -/
theorem run_fl_lovasz {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500)
    (hmu_s : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 48469 / 96750)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_sttmp_d))
    (hregs : FPRegs lay s)
    (h48 : rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (h240 : rdW s (lay.sb + 240) = BitVec.ofNat 64 p.delta_num)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hinvD_mem : ∀ a < i, getS s (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D a)
    (hMU_mem : ∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyLovAt k i) (cyLovAt k i) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLovMod lay) ∧
      (∀ t ≤ i, getS sf (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t) ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) ∧
      ((sf.pc = BitVec.ofNat 64 (4096 + 4 * 779) ∧
          gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
            ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega)) ∨
       (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass) ∧
          gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi ∧
          |((fpCholR B MU D i FP_P hi i : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
            95 * ((16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi ∧
          (∀ t (ht : t < i),
            |((fpCholMU B MU D i FP_P hi t : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i t hi (by omega)| ≤
              117 * ((16579 / 5000 : ℚ) ^ t / (2 : ℚ) ^ FP_P)))) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hfit := p.chol_red_fits hkN hi inv hrows hmu_i
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (idx := 687) (rd := .x5) (rd_nat := 1)
    (by omega) hpc dec_687 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 688) (addr := lay.sb + 88) (by omega) hpc1 dec_688
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    hs88w.1 hs88w.2.1 hs88w.2.2
  obtain ⟨s3, r3, hpc3, hm3, hx1_3, hr3⟩ := step_jal_ex (regions := regions) (s := s2)
    (idx := 689) (target := 447) (rd := .x1) (by omega) hpc2 dec_689
    (pc_jal_bwd (idx := 689) (off := 2096184) (target := 447) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r hne.2).trans ((hr2 r).trans (hr1 r hne.1))) hregs
  have hmem3 : MemExcept s s3 (fun a => a = lay.sb + 88) :=
    ((MemExcept.of_mem_eq hm1 _).trans (fun a halt hnot => hfr2 a halt hnot)).trans (MemExcept.of_mem_eq hm3 _)
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hR4, hMUr4⟩ :=
    run_fp_chol_row lay B MU D hi (mode := 1) (ret := 690) (Or.inr rfl) (by omega)
      (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (p.entry_abs_le hrows) (p.gram_sum_fit_k hkN) (p.gram_shift_fit_k hkN)
      hfit.2.1 hfit.2.2.1 hfit.2.2.2.2.2.1 hpc3 hx1_3 hregs3
      (by rw [hmem3 (lay.sb + 48) (by omega) (by omega), h48])
      (by rw [hmem3 (lay.sb + 64) (by omega) (by omega), h64])
      (by rw [rdW_of_mem_eq hm3 _, hwr2, hx5_1])
      (fun r c hr hc => by rw [hmem3.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => by have := lay.bAddr_lt_sb hr hc ht; omega)]; exact hB_mem r c hr hc)
      (fun a ha => by rw [hmem3.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hinvD_mem a ha)
      (fun a b ha hb => by rw [hmem3.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem a b ha hb)
  obtain ⟨sf, rf, hregsf, hmemf, hRf, hMUrf, hbr⟩ := run_fl_lovasz_chk lay p B MU D hi1 hi inv hrows hmu_i hmu_s
    hpc4 hregs4
    (by rw [hmem4 (lay.sb + 64) (by omega) (fun h => not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inl h))), hmem3 (lay.sb + 64) (by omega) (by omega), h64])
    (by rw [hmem4 (lay.sb + 240) (by omega) (fun h => not_fpLovMod_240 lay (Or.inr (Or.inl h))), hmem3 (lay.sb + 240) (by omega) (by omega), h240])
    (by rw [hmem4.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => not_fpLovMod_dAddr lay (by omega) hw (Or.inr (Or.inl h))),
            hmem3.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), hD_mem (i - 1) (by omega)])
    (fun t ht => hR4 t (by omega)) hMUr4
  have hr_pre := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo r4
  exact ⟨sf, (hr_pre.thenDo rf).mono (by unfold cyLovAt; omega) (by unfold cyLovAt; omega),
    hregsf, ((hmem3.mono fun _ h => Or.inl h).trans (hmem4.mono fun _ h => Or.inr (Or.inl h))).trans (hmemf.mono fun _ h => Or.inr (Or.inr h)),
    hRf, hMUrf, hbr⟩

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

private theorem fpCholeskyInv_of_prefix_eq {k m i P : Nat} {alpha : ℚ}
    {B1 B2 : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (inv : FPCholeskyInv B1 MU D i P alpha) (hmi : m ≤ i)
    (hdet2 : (Matrix.of B2).det ≠ 0)
    (hpref : ∀ a (ha : a < m), B2 ⟨a, by have := inv.hi; omega⟩ = B1 ⟨a, by have := inv.hi; omega⟩) :
    FPCholeskyInv B2 MU D m P alpha := by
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
  refine ⟨by omega, hdet2, inv.halpha_ge, inv.halpha_le, inv.hP_big, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hmu a b (by omega) hb
  · intro a ha; rw [hgs a (by omega), hgs (a + 1) (by omega)]; exact inv.hlov a (by omega)
  · intro a ha; rw [hgs a ha]; exact inv.hD_err a (by omega)
  · intro a b ha hb; rw [hmu a b ha hb]; exact inv.hMU_err a b (by omega) hb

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
    have hin : BufOk regions (lay.inBase + 8) (k * k * FP_L_B) true := by
      have h := lay.hin_ok; have hlen : k * k * inL = k * k * FP_L_B := congrArg (k * k * ·) lay.hinLB_eq; rwa [hlen] at h
    have h1 := hin.sub (off := i * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : (i + 1) * (k * FP_L_B) ≤ k * (k * FP_L_B) := Nat.mul_le_mul_right _ hi
      have hkk : k * (k * FP_L_B) = k * k * FP_L_B := by ring
      rw [Nat.add_mul, one_mul, hkk] at hmul; omega)
    have haddr : lay.inBase + 8 + 8 * (i * (k * FP_L_B)) = rowA := by
      dsimp only [rowA]; simp only [FPLayout.bBase, FPLayout.bStride]; ring
    rwa [haddr] at h1
  have hrowB_ok : BufOk regions rowB (k * FP_L_B) true := by
    have hin : BufOk regions (lay.inBase + 8) (k * k * FP_L_B) true := by
      have h := lay.hin_ok; have hlen : k * k * inL = k * k * FP_L_B := congrArg (k * k * ·) lay.hinLB_eq; rwa [hlen] at h
    have h1 := hin.sub (off := (i - 1) * (k * FP_L_B)) (n := k * FP_L_B) (by
      have hmul : i * (k * FP_L_B) ≤ k * (k * FP_L_B) := Nat.mul_le_mul_right _ hi.le
      have hkk : k * (k * FP_L_B) = k * k * FP_L_B := by ring
      have h2 : (i - 1) * (k * FP_L_B) + k * FP_L_B = i * (k * FP_L_B) := by
        have := Nat.sub_add_cancel hi1
        calc (i - 1) * (k * FP_L_B) + k * FP_L_B = (i - 1 + 1) * (k * FP_L_B) := by ring
          _ = i * (k * FP_L_B) := by rw [this]
      omega)
    have haddr : lay.inBase + 8 + 8 * ((i - 1) * (k * FP_L_B)) = rowB := by
      dsimp only [rowB]; simp only [FPLayout.bBase, FPLayout.bStride]; ring
    rwa [haddr] at h1
  intro rem
  induction rem with
  | zero =>
    intro w s hwr hpc hregs hx6 hx7 hx28 hsw hfr
    have hweq : 8 * w = lay.bStride := by rw [hstride_eq]; omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 784) (target := 793) (by omega) hpc dec_784
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx28, hregs.hx27, bv64_bge_true_of_ge (i := 8 * w) (L := lay.bStride) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 784) (off := 36) (target := 793) (by decide) (by omega)))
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
      (idx := 784) (target := 785) (by omega) hpc dec_784
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx28, hregs.hx27, bv64_bge_false_of_lt h8w_lt hstride_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ := step_add_nat_ex (idx := 785) (rd := .x29)
      (by omega) hpc1 dec_785 ((hr1 .x6).trans hx6) ((hr1 .x28).trans hx28) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ := step_ld_ex (regions := regions) (s := s2)
      (idx := 786) (addr := rowA + 8 * w) (by omega) hpc2 dec_786
      (by rw [hx29_2, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwAr.1 hwAr.2.1 hwAr.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ := step_add_nat_ex (idx := 787) (rd := .x31)
      (by omega) hpc3 dec_787
      ((hr3 .x7 (by decide)).trans ((hr2 .x7 (by decide)).trans ((hr1 .x7).trans hx7)))
      ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28))) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (regions := regions) (s := s4)
      (idx := 788) (addr := rowB + 8 * w) (by omega) hpc4 dec_788
      (by rw [hx31_4, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwBr.1 hwBr.2.1 hwBr.2.2 (by decide)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (regions := regions) (s := s5)
      (idx := 789) (addr := rowA + 8 * w) (by omega) hpc5 dec_789
      (by rw [(hr5 .x29 (by decide)).trans ((hr4 .x29 (by decide)).trans ((hr3 .x29 (by decide)).trans hx29_2)),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwA.1 hwA.2.1 hwA.2.2
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 790) (addr := rowB + 8 * w) (by omega) hpc6 dec_790
      (by rw [(hr6 .x31).trans ((hr5 .x31 (by decide)).trans hx31_4),
        show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide), add_zero])
      hwB.1 hwB.2.1 hwB.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_addi_nat_ex (idx := 791) (rd := .x28) (off := 8)
      (by omega) hpc7 dec_791
      ((hr7 .x28).trans ((hr6 .x28).trans ((hr5 .x28 (by decide)).trans ((hr4 .x28 (by decide)).trans ((hr3 .x28 (by decide)).trans ((hr2 .x28 (by decide)).trans ((hr1 .x28).trans hx28)))))))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 792) (target := 784) (by omega) hpc8 dec_792
      (pc_jal_bwd (idx := 792) (off := 2097120) (target := 784) (by decide) (by decide) (by omega) (by omega))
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

private theorem swap_mu_i_le {k i : Nat} {B : Fin k → Fin k → Int}
    (hi1 : 1 ≤ i) (hi : i < k)
    (hpref' : ∀ a (ha : a < i - 1), rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩ ⟨a, by omega⟩ = B ⟨a, by omega⟩)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 48469 / 96750) :
    ∀ l (hl : l < i - 1), |gsMuQ (rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩) (i - 1) l (by omega) (by omega)| ≤ 48469 / 96750 := by
  intro l hl
  let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
  have hbs := bStar_eq_of_prefix_eq (B1 := B') (B2 := B) (m := i - 1) (by omega) hpref' l hl
  have hrow_eq : B' ⟨i - 1, by omega⟩ = B ⟨i, hi⟩ := by
    funext c; simp [B', rowSwap]
  have heq : gsMuQ B' (i - 1) l (by omega) (by omega) = gsMuQ B i l hi (by omega) := by
    unfold gsMuQ gsDot
    rw [hbs]
    exact congrArg (· / ∑ x : Fin k, bStar B l (by omega) x * bStar B l (by omega) x)
      (Finset.sum_congr rfl fun r _ => by dsimp only; rw [congrFun hrow_eq r])
  rw [heq]; exact hmu_i l (by omega)

set_option maxHeartbeats 800000 in
/-- Full verified `fl_swap` (`1254..1287` + `lbl_sw1_invd0` + `lbl_swap_cascade`):
swaps rows `i` and `i - 1`, and:
- if `i = 1`: recomputes `D[0]` & `invD[0]` and jumps to `lbl_fl_lp` (`983`, `cached' = false`);
- if `i ≥ 2`: decrements `f_i := i - 1`, executes exact bit-for-bit Swap-Cascade (`1459..1473`)
  updating `R_row[i - 1] := R_row[i] + floor(MU_row[i - 1] * R_row[i - 1] / 2^FP_P)`,
  and jumps directly to `lbl_fl_lovasz_chk` (`1165`, `cached' = true`)! -/
theorem run_fl_swap {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 48469 / 96750)
    (hsw_cond : gsSqQ B i hi + (gsMuQ B i (i - 1) hi (by omega)) ^ 2 * gsSqQ B (i - 1) (by omega) <
      ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B (i - 1) (by omega))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 779))
    (hregs : FPRegs lay s)
    (h48 : rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hinvD_mem : ∀ a < i, getS s (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D a)
    (hMU_mem : ∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hR_mem : ∀ t ≤ i, getS s (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t) :
    let B' := rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩
    let i' := if i = 1 then 1 else i - 1
    let cached' : Bool := decide (2 ≤ i)
    ∃ (sf : State) (D' : Nat → Int),
      GuardedRunsLe regions s sf (cySwapAt k i) (cySwapAt k i) ∧
      (cached' = false → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp)) ∧
      (cached' = true → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lovasz_chk) ∧
        (∀ l (hl : l < i'), |gsMuQ B' i' l (by dsimp only [i']; split_ifs <;> omega) (Nat.lt_trans hl (by dsimp only [i']; split_ifs <;> omega))| ≤ 48469 / 96750) ∧
        (∀ t ≤ i', getS sf (lay.rAddr t) FP_L_W = fpCholR B' MU D' i' FP_P (by dsimp only [i']; split_ifs <;> omega) t) ∧
        (∀ t < i', getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B' MU D' i' FP_P (by dsimp only [i']; split_ifs <;> omega) t)) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      1 ≤ i' ∧ i' < k ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 i' ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      SameRowLat B' B ∧
      FPCholeskyInv B' MU D' i' FP_P p.alpha ∧
      (∀ r (hr : r < k), rowSqQ B' r hr ≤ p.S1 ^ 2) ∧
      (p.d_swap_den : Int) * bD (gramMat B') i < (p.d_swap_num : Int) * bD (gramMat B) i ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i', getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (∀ a < i', getS sf (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D' a) ∧
      (∀ a b, a < i' → b < a → 2 * getS sf (lay.muAddr a b) FP_L_MU = MU a b) := by
  intro B' i' cached'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  have hdet' : (Matrix.of B').det ≠ 0 := by
    have hne : (⟨i - 1, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
    rw [show B' = rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩ from rfl, det_rowSwap B hne]
    exact neg_ne_zero.mpr inv.hdet
  have hlat' : SameRowLat B' B := (sameRowLat_rowSwap B ⟨i - 1, by omega⟩ ⟨i, hi⟩).symm
  have hrows' : ∀ r (hr : r < k), rowSqQ B' r hr ≤ p.S1 ^ 2 := rowSqQ_rowSwap_le hi1 hi hrows
  have hphi' : (p.d_swap_den : Int) * bD (gramMat B') i < (p.d_swap_num : Int) * bD (gramMat B) i :=
    lll_swap_decreases_bD B inv.hdet hi1 hi p.hd_swap_den_pos
      (fp_swap_cond_to_bD B inv.hdet hi1 hi p.hd_swap_den_pos hsw_cond)
  -- 1254..1258: rowA = bBase + i * bStride; rowB = rowA - bStride; x28 = 0
  let rowA := lay.bBase + i * lay.bStride
  let rowB := lay.bBase + (i - 1) * lay.bStride
  have hrowB_add : rowB + lay.bStride = rowA := by
    dsimp only [rowA, rowB]
    have : (i - 1 + 1) * lay.bStride = i * lay.bStride := by rw [Nat.sub_add_cancel hi1]
    rw [Nat.add_mul, one_mul] at this; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 779) (addr := lay.sb + 64) (by omega) hpc dec_779
    (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_mul_nat_ex (idx := 780) (rd := .x6)
    (by omega) hpc1 dec_780 (hx5_1.trans h64) ((hr1 .x27 (by decide)).trans hregs.hx27) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_add_nat_ex (idx := 781) (rd := .x6)
    (by omega) hpc2 dec_781 ((hr2 .x19 (by decide)).trans ((hr1 .x19 (by decide)).trans hregs.hx19)) hx6_2 (by decide)
  have hrowA_lt64 : rowA < 2 ^ 64 := by
    have h1 : i * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi.le
    have h2 := lay.bBase_end_le_sb
    have h3 := lay.sb_lt_pow64
    dsimp only [rowA]; omega
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_sub_nat_ex (idx := 782) (rd := .x7)
    (by omega) hpc3 dec_782 hx6_3
    ((hr3 .x27 (by decide)).trans ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans hregs.hx27)))
    (by dsimp only [rowA] at hrowB_add; omega) hrowA_lt64 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_li_nat_ex (idx := 783) (rd := .x28) (rd_nat := 0)
    (by omega) hpc4 dec_783 (by decide) (by decide) (by decide)
  have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
  have hregs5 : FPRegs lay s5 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x28 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.2.2.2).trans ((hr4 r hne.2.2.1).trans ((hr3 r hne.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))) hregs
  have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 rowB := by
    rw [hr5 .x7 (by decide), hx7_4]
    exact congrArg (BitVec.ofNat 64) (Nat.sub_eq_of_eq_add hrowB_add.symm)
  obtain ⟨s6, r6, hpc6, hregs6, hsw6, hfr6⟩ := fl_sw_loop lay p hi1 hi s5 (k * FP_L_B) 0 s5 (by omega)
    hpc5 hregs5 ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans hx6_3)) hx7_5 hx28_5
    (fun _ ht => by omega) (fun _ _ _ _ => rfl)
  have hmem6_s : MemExcept s s6 (fun a => InRange a lay.bBase (lay.bBase + k * lay.bStride)) :=
    (MemExcept.of_mem_eq hm5_s _).trans (fun a ha hnot => hfr6 a ha
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowB := by dsimp only [rowB]; omega
        have hhi : rowB + lay.bStride ≤ lay.bBase + k * lay.bStride := by
          rw [hrowB_add]; dsimp only [rowA]
          have : i * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi.le
          omega
        omega))
      (fun h => hnot (by
        simp only [InRange] at h ⊢
        have hlo : lay.bBase ≤ rowA := by dsimp only [rowA]; omega
        have hhi : rowA + lay.bStride ≤ lay.bBase + k * lay.bStride := by
          dsimp only [rowA]
          have : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, one_mul] at this; omega
        omega)))
  have hB_s6 : ∀ r c (hr : r < k) (hc : c < k), getS s6 (lay.bAddr r c) FP_L_B = B' ⟨r, hr⟩ ⟨c, hc⟩ := by
    intro r c hr hc
    have hlo_c : c * FP_L_B + FP_L_B ≤ k * FP_L_B := by
      have := Nat.mul_le_mul_right FP_L_B hc; rw [Nat.succ_mul] at this; omega
    have hstride_eq : lay.bStride = k * (8 * FP_L_B) := by simp only [FPLayout.bStride]; ring
    by_cases hri : r = i
    · subst hri
      have h1 : getS s6 (lay.bAddr r c) FP_L_B = getS s (lay.bAddr (r - 1) c) FP_L_B := by
        apply getS_of_rdW_eq'; intro t ht
        have haddrA : lay.bAddr r c + 8 * t = rowA + 8 * (c * FP_L_B + t) := by
          dsimp only [rowA]; simp only [FPLayout.bAddr]; ring
        have haddrB : lay.bAddr (r - 1) c + 8 * t = rowB + 8 * (c * FP_L_B + t) := by
          dsimp only [rowB]; simp only [FPLayout.bAddr]; ring
        rw [haddrA, haddrB, (hsw6 (c * FP_L_B + t) (by omega)).1, rdW_of_mem_eq hm5_s _]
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
          rw [haddrB, haddrA, (hsw6 (c * FP_L_B + t) (by omega)).2, rdW_of_mem_eq hm5_s _]
        rw [h1, hB_mem i c hi hc]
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
          rw [hfr6 _ hlt64 hnb hna, rdW_of_mem_eq hm5_s _]
        rw [h1, hB_mem r c hr hc]
        dsimp only [B', rowSwap]
        have hne1 : (⟨r, hr⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        have hne2 : (⟨r, hr⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
  have h64_6 : rdW s6 (lay.sb + 64) = BitVec.ofNat 64 i := by
    have hle_sb := lay.bBase_end_le_sb
    rw [hmem6_s (lay.sb + 64) (by omega) (by simp only [InRange]; omega), h64]
  have htone_6 : getS s6 (lay.slot 20) FP_L_W = 1 := by
    have hle_sb := lay.bBase_end_le_sb
    rw [hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega)
      (fun t ht => by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), htone]
  -- 1268..1270: LD x5, 64(x21); LI x6, 1; BEQ x5, x6, fl_sw1 (1274)
  obtain ⟨s7, r7, hpc7, hm7, hx5_7, hr7⟩ := step_ld_ex (regions := regions) (s := s6)
    (idx := 793) (addr := lay.sb + 64) (by omega) hpc6 dec_793
    (by rw [hregs6.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_li_nat_ex (idx := 794) (rd := .x6) (rd_nat := 1)
    (by omega) hpc7 dec_794 (by decide) (by decide) (by decide)
  have hx5_8 : s8.getReg .x5 = BitVec.ofNat 64 i := (hr8 .x5 (by decide)).trans (hx5_7.trans h64_6)
  have hm8_6 : s8.mem = s6.mem := hm8.trans hm7
  have hregs8 : FPRegs lay s8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2).trans (hr7 r hne.1)) hregs6
  have hr_pre := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6).thenDo ((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8))
  by_cases hi_eq1 : i = 1
  · -- Branch i = 1: BEQ taken -> 1274..1287: recompute D[0] = gram(0, 0) * 2^P; J fl_lp (983)
    have hi'_eq : i' = 1 := by dsimp only [i']; simp [hi_eq1]
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 795) (target := 799) (by omega) hpc8 dec_795
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hi_eq1, hpc8]
        simp only [beq_self_eq_true, ite_true]
        exact congrArg (s8.setPC) (pc_branch_fwd (idx := 795) (off := 16) (target := 799) (by decide) (by omega)))
    obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_li_nat_ex (idx := 799) (rd := .x10) (rd_nat := 0)
      (by omega) hpca1 dec_799 (by decide) (by decide) (by decide)
    obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 800) (rd := .x11) (rd_nat := 0)
      (by omega) hpca2 dec_800 (by decide) (by decide) (by decide)
    obtain ⟨a4, ra4, hpca4, hma4, hx1_a4, hra4⟩ := step_jal_ex (regions := regions) (s := a3)
      (idx := 801) (target := 416) (rd := .x1) (by omega) hpca3 dec_801
      (pc_jal_bwd (idx := 801) (off := 2095612) (target := 416) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hma4_s6 : a4.mem = s6.mem := hma4.trans (hma3.trans (hma2.trans (hma1.trans hm8_6)))
    have hregs_a4 : FPRegs lay a4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra4 r hne.2.2).trans ((hra3 r hne.2.1).trans ((hra2 r hne.1).trans (hra1 r)))) hregs8
    obtain ⟨a5, ra5, hpca5, hregs_a5, hmem_a5, hgram_a5⟩ := run_fp_gram_dot lay B' (ra := 0) (rb := 0) (ret := 802)
      (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
      (p.entry_abs_le hrows') (p.gram_sum_fit_k hkN) hpca4 hx1_a4
      ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))
      ((hra4 .x11 (by decide)).trans hx11_a3) hregs_a4
      (fun r c hr hc => by rw [getS_of_mem_eq hma4_s6 _ _]; exact hB_s6 r c hr hc)
    -- 1277..1279: bi_zero(dAddr 0, FP_P_WORDS)
    obtain ⟨a6, ra6, hpca6, hma6, hx10_a6, hra6⟩ := step_addi_nat_ex (idx := 802) (rd := .x10) (off := 0)
      (by omega) hpca5 dec_802 hregs_a5.hx23 (by decide) (by decide) (by decide)
    obtain ⟨a7, ra7, hpca7, hma7, hx11_a7, hra7⟩ := step_li_nat_ex (idx := 803) (rd := .x11) (rd_nat := FP_P_WORDS)
      (by omega) hpca6 dec_803 (by decide) (by decide) (by decide)
    obtain ⟨a8, ra8, hpca8, hma8, hx1_a8, hra8⟩ := step_jal_ex (regions := regions) (s := a7)
      (idx := 804) (target := 5) (rd := .x1) (by omega) hpca7 dec_804
      (pc_jal_bwd (idx := 804) (off := 2093956) (target := 5) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hd0_ok := lay.dAddr_ok (by omega : 0 < k)
    have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
      simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
    have hregs_a8 : FPRegs lay a8 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra8 r hne.2.2).trans ((hra7 r hne.2.1).trans (hra6 r hne.1))) hregs_a5
    obtain ⟨a9, ra9, hpca9, hreg_a9, hmem_a9, hzero_a9⟩ := run_bi_zero (regions := regions) (s := a8)
      (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 805) hd0_lo_ok
      (by have := p.hW_lt; omega) (by omega) hpca8 hx1_a8
      (((hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans hx10_a6)).trans (by simp [FPLayout.dAddr]))
      ((hra8 .x11 (by decide)).trans hx11_a7)
    have hregs_a9 : FPRegs lay a9 := FPRegs.of_leaf hreg_a9 hregs_a8
    have hma8_a5 : a8.mem = a5.mem := hma8.trans (hma7.trans hma6)
    -- 1280..1286: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
    obtain ⟨b1, rb1, hpcb1, hmb1, hx5_b1, hrb1⟩ := step_li_nat_ex (idx := 805) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
      (by omega) hpca9 dec_805 (by decide) (by decide) (by decide)
    obtain ⟨b2, rb2, hpcb2, hmb2, hx10_b2, hrb2⟩ := step_add_nat_ex (idx := 806) (rd := .x10)
      (by omega) hpcb1 dec_806 ((hrb1 .x23 (by decide)).trans hregs_a9.hx23) hx5_b1 (by decide)
    obtain ⟨b3, rb3, hpcb3, hmb3, hx11_b3, hrb3⟩ := step_li_nat_ex (idx := 807) (rd := .x11) (rd_nat := 15)
      (by omega) hpcb2 dec_807 (by decide) (by decide) (by decide)
    obtain ⟨b4, rb4, hpcb4, hmb4, hx11_b4, hrb4⟩ := step_mul_nat_ex (idx := 808) (rd := .x11)
      (by omega) hpcb3 dec_808 hx11_b3
      ((hrb3 .x18 (by decide)).trans ((hrb2 .x18 (by decide)).trans ((hrb1 .x18 (by decide)).trans hregs_a9.hx18))) (by decide)
    obtain ⟨b5, rb5, hpcb5, hmb5, hx11_b5, hrb5⟩ := step_add_nat_ex (idx := 809) (rd := .x11)
      (by omega) hpcb4 dec_809
      ((hrb4 .x22 (by decide)).trans ((hrb3 .x22 (by decide)).trans ((hrb2 .x22 (by decide)).trans ((hrb1 .x22 (by decide)).trans hregs_a9.hx22)))) hx11_b4 (by decide)
    obtain ⟨b6, rb6, hpcb6, hmb6, hx12_b6, hrb6⟩ := step_li_nat_ex (idx := 810) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
      (by omega) hpcb5 dec_810 (by decide) (by decide) (by decide)
    obtain ⟨b7, rb7, hpcb7, hmb7, hx1_b7, hrb7⟩ := step_jal_ex (regions := regions) (s := b6)
      (idx := 811) (target := 13) (rd := .x1) (by omega) hpcb6 dec_811
      (pc_jal_bwd (idx := 811) (off := 2093960) (target := 13) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
      (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 812)
      hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
      (by have := p.hW_lt; omega) (by omega) hpcb7 hx1_b7
      (((hrb7 .x10 (by decide)).trans ((hrb6 .x10 (by decide)).trans ((hrb5 .x10 (by decide)).trans ((hrb4 .x10 (by decide)).trans ((hrb3 .x10 (by decide)).trans hx10_b2))))).trans (by simp [FPLayout.dAddr]))
      ((hrb7 .x11 (by decide)).trans ((hrb6 .x11 (by decide)).trans hx11_b5))
      ((hrb7 .x12 (by decide)).trans hx12_b6)
    have hregs_b8 : FPRegs lay b8 := FPRegs.of_leaf hreg_b8 hregs_b7
    have hd0_b8 : getS b8 (lay.dAddr 0) FP_L_W = gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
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
      rw [getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
    have hmem_s6_b8 : MemExcept s6 b8 (fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
      let P1 : Nat → Prop := fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
      have h1 : MemExcept a4 a5 P1 := hmem_a5.mono fun _ h => Or.inl h
      have h2 : MemExcept a8 a9 P1 := (MemExcept.of_memOnlyIn_range hmem_a9).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      have h3 : MemExcept b7 b8 P1 := (MemExcept.of_memOnlyIn_range hmem_b8).mono fun a ha => by
        right; simp only [InRange] at ha ⊢; omega
      exact (((MemExcept.of_mem_eq hma4_s6 _).trans h1).trans ((MemExcept.of_mem_eq hma8_a5 _).trans h2)).trans
        ((MemExcept.of_mem_eq hmb7_a9 _).trans h3)
    let D' : Nat → Int := fun a => if a = 0 then gramMat B' ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P else D a
    have hinv' : FPCholeskyInv B' MU D' 1 FP_P p.alpha := {
      hi := by omega
      hdet := hdet'
      halpha_ge := inv.halpha_ge
      halpha_le := inv.halpha_le
      hP_big := inv.hP_big
      hmu := fun _ _ ha hb => by omega
      hlov := fun _ ha => by omega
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
        exact mul_nonneg (by positivity) h0
      hMU_err := fun _ _ ha hb => by omega }
    have hinvd_bnd0 := p.invD_bounds hkN (by omega : 0 < 1) hinv' hrows'
    -- 1287 -> 1449..1451: J lbl_sw1_invd0; LI x10, 0; JAL comp_invd; J 983
    obtain ⟨v1, rv1, hv1pc, hv1m, hv1r⟩ := step_j_ex (regions := regions) (s := b8)
      (idx := 812) (target := 957) (by omega) hpcb8 dec_812
      (pc_jal_fwd (idx := 812) (off := 580) (target := 957) (by decide) (by decide))
    obtain ⟨v2, rv2, hv2pc, hv2m, hx10_v2, hv2r⟩ := step_li_nat_ex (regions := regions) (idx := 957) (rd := .x10) (rd_nat := 0)
      (by omega) hv1pc dec_957 (by decide) (by decide) (by decide)
    obtain ⟨v3, rv3, hv3pc, hv3m, hx1_v3, hv3r⟩ := step_jal_ex (regions := regions) (s := v2)
      (idx := 958) (target := lbl_comp_invd) (rd := .x1) (by omega) hv2pc dec_958
      (pc_jal_bwd (idx := 958) (off := 2097024) (target := lbl_comp_invd) (by decide) (by decide) (by omega) (by simp [lbl_comp_invd])) (by decide)
    have hv3_b8 : v3.mem = b8.mem := hv3m.trans (hv2m.trans hv1m)
    have hregs_v3 : FPRegs lay v3 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x10 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hv3r r hne.2).trans ((hv2r r hne.1).trans (hv1r r))) hregs_b8
    have h48_b8 : rdW b8 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
      rw [hmem_s6_b8 (lay.sb + 48) (by omega) (fun h => by
            rcases h with h|h
            · simp only [FPGramMod, InRange, FPLayout.slot, FPLayout.tb] at h; omega
            · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega),
          hmem6_s (lay.sb + 48) (by omega) (by have := lay.bBase_end_le_sb; simp only [InRange]; omega), h48]
    obtain ⟨v4, rv4, hv4pc, hregs_v4, hmem_v4, hinvd_v4⟩ := run_comp_invd lay (idx := 0) (ret := 959) (dVal := D' 0)
      (by omega) (by omega) hinvd_bnd0.1 hinvd_bnd0.2.1 hinvd_bnd0.2.2 hv3pc hx1_v3
      ((hv3r .x10 (by decide)).trans hx10_v2) hregs_v3
      (by rw [rdW_of_mem_eq hv3_b8]; exact h48_b8)
      (by rw [getS_of_mem_eq hv3_b8 _ _]; exact hd0_b8)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := v4)
      (idx := 959) (target := 558) (by omega) hv4pc dec_959
      (pc_jal_bwd (idx := 959) (off := 2095548) (target := 558) (by decide) (by decide) (by omega) (by omega))
    have hmem_s6_b8_lp : MemExcept s6 b8 (FPLLPLoopMod lay) :=
      hmem_s6_b8.mono fun a h => by
        rcases h with h | h
        · exact fpGramMod_to_fpllpLoopMod lay h
        · right; right; right; right; right; right; right; right; right
          have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
          simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
    have hmem_b8_sf : MemExcept b8 sf (CompInvDMod lay 0) :=
      ((MemExcept.of_mem_eq hv3_b8 _).trans hmem_v4).trans (MemExcept.of_mem_eq hmf _)
    have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
      ((hmem6_s.mono fun a h => by
        right; right; right; right; right; right; right; right; left; exact h).trans hmem_s6_b8_lp).trans
        (hmem_b8_sf.mono fun _ h => compInvDMod_to_fpllpLoopMod lay (by omega) h)
    have hr_a := ((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo ra5
    have hr_a2 := (((GuardedRunsLe.of_exact ra6).thenDo (GuardedRunsLe.of_exact ra7)).thenDo (GuardedRunsLe.of_exact ra8)).thenDo ra9
    have hr_b := (((((((GuardedRunsLe.of_exact rb1).thenDo (GuardedRunsLe.of_exact rb2)).thenDo (GuardedRunsLe.of_exact rb3)).thenDo (GuardedRunsLe.of_exact rb4)).thenDo (GuardedRunsLe.of_exact rb5)).thenDo (GuardedRunsLe.of_exact rb6)).thenDo (GuardedRunsLe.of_exact rb7)).thenDo rb8
    have hr_v := ((((GuardedRunsLe.of_exact rv1).thenDo (GuardedRunsLe.of_exact rv2)).thenDo (GuardedRunsLe.of_exact rv3)).thenDo rv4).thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D', ((((hr_pre.thenDo hr_a).thenDo hr_a2).thenDo hr_b).thenDo hr_v).mono
      (by unfold cySwapAt cySwap1; simp [hi_eq1]; omega)
      (by unfold cySwapAt cySwap1; simp [hi_eq1]; omega),
      fun _ => hpcf,
      fun hc => absurd hc (by dsimp only [cached']; simp [hi_eq1]),
      FPRegs.of_sregs (fun r _ => hrf r) hregs_v4, hmem_all,
      by omega, by omega,
      by rw [hi'_eq, hmem_b8_sf (lay.sb + 64) (by omega) (by simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
             hmem_s6_b8 (lay.sb + 64) (by omega) (fun h => by rcases h with h|h; simp only [FPGramMod, InRange, FPLayout.slot, FPLayout.tb] at h; omega; simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega), h64_6, hi_eq1],
      by rw [hmem_b8_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
             hmem_s6_b8.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ h => by rcases h with h|h; simp only [FPGramMod, InRange, FPLayout.slot] at h; omega; simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase] at h; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_b8_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => by
              have hlt := lay.bAddr_lt_sb hr hc ht
              simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
            hmem_s6_b8.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
              have hlt := lay.bAddr_lt_sb hr hc ht
              rcases h with h|h
              · simp only [FPGramMod, InRange, FPLayout.slot, FPLayout.tb] at h; omega
              · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega), hB_s6 r c hr hc],
      fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0; dsimp only [D']; simp only [ite_true]
        rw [hmem_b8_sf.getS_eq hd0_ok.lt_pow64 (fun t ht => by
              have hhi : lay.dAddr 0 + 8 * t < lay.rBase := by
                have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
                simp only [FPLayout.dAddr, FPLayout.rBase]; omega
              have hlo : lay.dBase ≤ lay.dAddr 0 + 8 * t := by simp only [FPLayout.dAddr]; omega
              simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hhi hlo ⊢; omega)]
        exact hd0_b8,
      fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0; rw [getS_of_mem_eq hmf _ _]; exact hinvd_v4,
      fun a b ha hb => by omega⟩
  · -- Branch i ≥ 2: BEQ not taken -> 1271..1273 -> lbl_swap_cascade (1459..1473) -> 1165 (cached' = true)!
    have hi2 : 2 ≤ i := by omega
    have hi'_eq : i' = i - 1 := by dsimp only [i']; simp [hi_eq1]
    have hne_bv : (BitVec.ofNat 64 i == BitVec.ofNat 64 1) = false := by
      cases h : (BitVec.ofNat 64 i == BitVec.ofNat 64 1)
      · rfl
      · exfalso
        have heq := eq_of_beq h
        have hv := congrArg BitVec.toNat heq
        rw [bv64_toNat_eq (by have := p.hN_lt; omega), bv64_toNat_eq (by decide)] at hv; omega
    obtain ⟨a1, ra1, hpca1, hma1, hra1⟩ := step_br_ex (regions := regions) (s := s8)
      (idx := 795) (target := 796) (by omega) hpc8 dec_795
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_8, hx6_8, hne_bv, hpc8, pc_add4]; rfl)
    obtain ⟨a2, ra2, hpca2, hma2, hx5_a2, hra2⟩ := step_addi_neg1_ex (regions := regions) (idx := 796) (rd := .x5)
      (by omega) hpca1 dec_796 ((hra1 .x5).trans hx5_8) (by omega) (by have := p.hN_lt; omega) (by decide)
    obtain ⟨a3, ra3, hpca3, hwr_a3, hfr_a3, hra3⟩ := step_sd_ex (regions := regions) (s := a2)
      (idx := 797) (addr := lay.sb + 64) (by omega) hpca2 dec_797
      (by rw [(hra2 .x21 (by decide)).trans ((hra1 .x21).trans hregs8.hx21),
        show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64w.1 hs64w.2.1 hs64w.2.2
    obtain ⟨a4, ra4, hpca4, hma4, hra4⟩ := step_j_ex (regions := regions) (s := a3)
      (idx := 798) (target := 966) (by omega) hpca3 dec_798
      (pc_jal_fwd (idx := 798) (off := 672) (target := 966) (by decide) (by decide))
    have hregs_a4 : FPRegs lay a4 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra4 r).trans ((hra3 r).trans ((hra2 r hne5).trans (hra1 r)))) hregs8
    have hmem_s6_a4 : MemExcept s6 a4 (fun a => a = lay.sb + 64) :=
      ((MemExcept.of_mem_eq (hma2.trans (hma1.trans hm8_6)) _).trans (fun a ha hnot => hfr_a3 a ha hnot)).trans
        (MemExcept.of_mem_eq hma4 _)
    have h64_a4 : rdW a4 (lay.sb + 64) = BitVec.ofNat 64 (i - 1) := by
      rw [rdW_of_mem_eq hma4 _, hwr_a3, hx5_a2]
    -- 1458..1464: bi_mul_s(slot 16, muRowAddr (i - 1), rAddr (i - 1), 10)
    obtain ⟨c1, rc1, hc1pc, hc1m, hx5_c1, hc1r⟩ := step_ld_ex (regions := regions) (s := a4)
      (idx := 966) (addr := lay.sb + 64) (by omega) hpca4 dec_966
      (by rw [hregs_a4.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨c2, rc2, hc2pc, hc2m, hx5_c2, hc2r⟩ := step_mul_nat_ex (regions := regions) (idx := 967) (rd := .x5)
      (by omega) hc1pc dec_967 (hx5_c1.trans h64_a4) ((hc1r .x18 (by decide)).trans hregs_a4.hx18) (by decide)
    obtain ⟨c3, rc3, hc3pc, hc3m, hx11_c3, hc3r⟩ := step_add_nat_ex (regions := regions) (idx := 968) (rd := .x11)
      (by omega) hc2pc dec_968 ((hc2r .x25 (by decide)).trans ((hc1r .x25 (by decide)).trans hregs_a4.hx25)) hx5_c2 (by decide)
    obtain ⟨c4, rc4, hc4pc, hc4m, hx12_c4, hc4r⟩ := step_add_nat_ex (regions := regions) (idx := 969) (rd := .x12)
      (by omega) hc3pc dec_969 ((hc3r .x24 (by decide)).trans ((hc2r .x24 (by decide)).trans ((hc1r .x24 (by decide)).trans hregs_a4.hx24)))
      ((hc3r .x5 (by decide)).trans hx5_c2) (by decide)
    obtain ⟨c5, rc5, hc5pc, hc5m, hx10_c5, hc5r⟩ := step_addi_nat_ex (regions := regions) (idx := 970) (rd := .x10) (off := 1024)
      (by omega) hc4pc dec_970
      ((hc4r .x22 (by decide)).trans ((hc3r .x22 (by decide)).trans ((hc2r .x22 (by decide)).trans ((hc1r .x22 (by decide)).trans hregs_a4.hx22))))
      (by decide) (by decide) (by decide)
    obtain ⟨c6, rc6, hc6pc, hc6m, hx13_c6, hc6r⟩ := step_addi_nat_ex (regions := regions) (idx := 971) (rd := .x13) (off := 0)
      (by omega) hc5pc dec_971
      ((hc5r .x9 (by decide)).trans ((hc4r .x9 (by decide)).trans ((hc3r .x9 (by decide)).trans ((hc2r .x9 (by decide)).trans ((hc1r .x9 (by decide)).trans hregs_a4.hx9)))))
      (by decide) (by decide) (by decide)
    obtain ⟨c7, rc7, hc7pc, hc7m, hx1_c7, hc7r⟩ := step_jal_ex (regions := regions) (s := c6)
      (idx := 972) (target := 107) (rd := .x1) (by omega) hc6pc dec_972
      (pc_jal_bwd (idx := 972) (off := 2093692) (target := 107) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hc7_a4 : c7.mem = a4.mem := hc7m.trans (hc6m.trans (hc5m.trans (hc4m.trans (hc3m.trans (hc2m.trans hc1m)))))
    have hregsc7 : FPRegs lay c7 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hc7r r hne.2.2.2.2.2).trans ((hc6r r hne.2.2.2.2.1).trans ((hc5r r hne.2.1).trans
          ((hc4r r hne.2.2.2.1).trans ((hc3r r hne.2.2.1).trans ((hc2r r hne.1).trans (hc1r r hne.1))))))) hregs_a4
    have hslot9_ok : BufOk regions (lay.slot 9) FP_L_W true := by simpa using lay.slot_ok (idx := 9) (w := 1) (by decide)
    have hslot10_ok : BufOk regions (lay.slot 10) FP_L_W true := by simpa using lay.slot_ok (idx := 10) (w := 1) (by decide)
    have hslot16_ok : BufOk regions (lay.slot 16) (2 * FP_L_W) true := lay.slot_ok (idx := 16) (w := 2) (by decide)
    have hslot16_sh_ok : BufOk regions (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W false :=
      (hslot16_ok.sub (off := FP_P_WORDS) (n := FP_L_W) (by omega)).toRead
    have hmur_ok := (lay.muRowAddr_ok (by omega : i - 1 < k)).toRead
    have hrm1_ok := lay.rAddr_ok (by omega : i - 1 < k)
    have hri_ok := (lay.rAddr_ok hi).toRead
    have hmur_ge : lay.muRowBase ≤ lay.muRowAddr (i - 1) := by simp only [FPLayout.muRowAddr]; omega
    have hrm1_ge : lay.rBase ≤ lay.rAddr (i - 1) := by simp only [FPLayout.rAddr]; omega
    have hs16_eq : lay.tb + 1024 = lay.slot 16 := by simp only [FPLayout.slot, FP_L_W]
    obtain ⟨c8, rc8, hc8pc, hc8reg, hc8mem, hmul8⟩ := run_bi_mul_s (regions := regions) (s := c7)
      (dst := lay.slot 16) (pa := lay.muRowAddr (i - 1)) (pb := lay.rAddr (i - 1)) (L := FP_L_W)
      (sb := lay.sb) (tb := lay.tb) (ret := 973)
      hslot16_ok hmur_ok hrm1_ok.toRead hslot9_ok hslot10_ok hhdr hW_pos (by have := p.hW_lt; omega) (by omega)
      (Or.inr (by simp only [FPLayout.slot]; omega))
      (Or.inl (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hmur_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrm1_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrm1_ge ⊢; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
      (Or.inr (by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hmur_ge ⊢; omega))
      (Or.inr (by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hrm1_ge ⊢; omega))
      hc7pc hx1_c7
      ((hc7r .x10 (by decide)).trans ((hc6r .x10 (by decide)).trans (hs16_eq ▸ hx10_c5)))
      ((hc7r .x11 (by decide)).trans ((hc6r .x11 (by decide)).trans ((hc5r .x11 (by decide)).trans ((hc4r .x11 (by decide)).trans hx11_c3))))
      ((hc7r .x12 (by decide)).trans ((hc6r .x12 (by decide)).trans ((hc5r .x12 (by decide)).trans hx12_c4)))
      ((hc7r .x13 (by decide)).trans (by simpa using hx13_c6))
      hregsc7.hx18 hregsc7.hx21 hregsc7.hx22
      (Or.inl (by simp only [FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at hmur_ge ⊢; omega))
      (Or.inl (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at hrm1_ge ⊢; omega))
      (by have := lay.sbEnd_lt_pow64; have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
          have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
            have := Nat.sub_add_cancel hi1; calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
              _ = i * (8 * FP_L_W) := by rw [this]
          simp only [FPLayout.muRowAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase] at *; omega)
    have hregsc8 : FPRegs lay c8 := FPRegs.of_calleeSaved hc8reg hregsc7
    have h64_c8 : rdW c8 (lay.sb + 64) = BitVec.ofNat 64 (i - 1) := by
      rw [hc8mem (lay.sb + 64) (by omega) (by simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.tb]; intro h; rcases h with h|h|h; omega; rcases h with h|h|h|h <;> omega; omega),
          rdW_of_mem_eq hc7_a4 _, h64_a4]
    -- 1465..1472: bi_add(rAddr (i - 1), rAddr i, slot 16 + 48, 10); J 1165
    obtain ⟨d1, rd1, hd1pc, hd1m, hx5_d1, hd1r⟩ := step_ld_ex (regions := regions) (s := c8)
      (idx := 973) (addr := lay.sb + 64) (by omega) hc8pc dec_973
      (by rw [hregsc8.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨d2, rd2, hd2pc, hd2m, hx5_d2, hd2r⟩ := step_mul_nat_ex (regions := regions) (idx := 974) (rd := .x5)
      (by omega) hd1pc dec_974 (hx5_d1.trans h64_c8) ((hd1r .x18 (by decide)).trans hregsc8.hx18) (by decide)
    obtain ⟨d3, rd3, hd3pc, hd3m, hx10_d3, hd3r⟩ := step_add_nat_ex (regions := regions) (idx := 975) (rd := .x10)
      (by omega) hd2pc dec_975 ((hd2r .x24 (by decide)).trans ((hd1r .x24 (by decide)).trans hregsc8.hx24)) hx5_d2 (by decide)
    obtain ⟨d4, rd4, hd4pc, hd4m, hx11_d4, hd4r⟩ := step_add_nat_ex (regions := regions) (idx := 976) (rd := .x11)
      (by omega) hd3pc dec_976 hx10_d3
      ((hd3r .x18 (by decide)).trans ((hd2r .x18 (by decide)).trans ((hd1r .x18 (by decide)).trans hregsc8.hx18))) (by decide)
    obtain ⟨d5, rd5, hd5pc, hd5m, hx12_d5, hd5r⟩ := step_addi_nat_ex (regions := regions) (idx := 977) (rd := .x12) (off := 1064)
      (by omega) hd4pc dec_977
      ((hd4r .x22 (by decide)).trans ((hd3r .x22 (by decide)).trans ((hd2r .x22 (by decide)).trans ((hd1r .x22 (by decide)).trans hregsc8.hx22))))
      (by decide) (by decide) (by decide)
    obtain ⟨d6, rd6, hd6pc, hd6m, hx13_d6, hd6r⟩ := step_addi_nat_ex (regions := regions) (idx := 978) (rd := .x13) (off := 0)
      (by omega) hd5pc dec_978
      ((hd5r .x9 (by decide)).trans ((hd4r .x9 (by decide)).trans ((hd3r .x9 (by decide)).trans ((hd2r .x9 (by decide)).trans ((hd1r .x9 (by decide)).trans hregsc8.hx9)))))
      (by decide) (by decide) (by decide)
    obtain ⟨d7, rd7, hd7pc, hd7m, hx1_d7, hd7r⟩ := step_jal_ex (regions := regions) (s := d6)
      (idx := 979) (target := 33) (rd := .x1) (by omega) hd6pc dec_979
      (pc_jal_bwd (idx := 979) (off := 2093368) (target := 33) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hd7_c8 : d7.mem = c8.mem := hd7m.trans (hd6m.trans (hd5m.trans (hd4m.trans (hd3m.trans (hd2m.trans hd1m)))))
    have hregsd7 : FPRegs lay d7 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hd7r r hne.2.2.2.2.2).trans ((hd6r r hne.2.2.2.2.1).trans ((hd5r r hne.2.2.2.1).trans
          ((hd4r r hne.2.2.1).trans ((hd3r r hne.2.1).trans ((hd2r r hne.1).trans (hd1r r hne.1))))))) hregsc8
    have hr_succ : lay.rAddr (i - 1) + 8 * FP_L_W = lay.rAddr i := by
      simp only [FPLayout.rAddr]
      have h1 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
        have := Nat.sub_add_cancel hi1
        calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
          _ = i * (8 * FP_L_W) := by rw [this]
      omega
    have hs16sh_eq : lay.tb + 1064 = lay.slot 16 + 8 * FP_P_WORDS := by simp only [FPLayout.slot, FP_L_W, FP_P_WORDS]
    obtain ⟨d8, rd8, hd8pc, hd8reg, hd8mem, hadd8⟩ := run_bi_add (regions := regions) (s := d7)
      (dst := lay.rAddr (i - 1)) (pa := lay.rAddr i) (pb := lay.slot 16 + 8 * FP_P_WORDS) (L := FP_L_W) (ret := 980)
      hrm1_ok hri_ok hslot16_sh_ok
      (Or.inr (Or.inl hr_succ.le))
      (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at hrm1_ge ⊢; omega)))
      (by have := p.hW_lt; omega) (by omega) hd7pc hx1_d7
      ((hd7r .x10 (by decide)).trans ((hd6r .x10 (by decide)).trans ((hd5r .x10 (by decide)).trans ((hd4r .x10 (by decide)).trans hx10_d3))))
      (((hd7r .x11 (by decide)).trans ((hd6r .x11 (by decide)).trans ((hd5r .x11 (by decide)).trans hx11_d4))).trans (by exact congrArg (BitVec.ofNat 64) hr_succ))
      ((hd7r .x12 (by decide)).trans ((hd6r .x12 (by decide)).trans (hs16sh_eq ▸ hx12_d5)))
      ((hd7r .x13 (by decide)).trans (by simpa using hx13_d6))
    have hregsd8 : FPRegs lay d8 := FPRegs.of_leaf hd8reg hregsd7
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := d8)
      (idx := 980) (target := lbl_fl_lovasz_chk) (by omega) hd8pc dec_980
      (pc_jal_bwd (idx := 980) (off := 2095992) (target := lbl_fl_lovasz_chk) (by decide) (by decide) (by omega) (by simp [lbl_fl_lovasz_chk]))
    have hmem_a4_sf : MemExcept a4 sf (fun a => MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20) ∨
        InRange a (lay.rAddr (i - 1)) (lay.rAddr (i - 1) + 8 * FP_L_W)) := by
      let Pc : Nat → Prop := fun a => MulsHdr lay.sb a ∨ InRange a lay.tb (lay.slot 20) ∨
        InRange a (lay.rAddr (i - 1)) (lay.rAddr (i - 1) + 8 * FP_L_W)
      have h1 : MemExcept c7 c8 Pc := hc8mem.mono fun a h => by
        simp only [Pc, InRange, FPLayout.slot] at h ⊢
        rcases h with h|h|h
        · right; left; omega
        · left; exact h
        · right; left; omega
      have h2 : MemExcept d7 d8 Pc := (MemExcept.of_memOnlyIn_range hd8mem).mono fun _ h => Or.inr (Or.inr h)
      exact (((MemExcept.of_mem_eq hc7_a4 _).trans h1).trans ((MemExcept.of_mem_eq hd7_c8 _).trans h2)).trans
        (MemExcept.of_mem_eq hmf _)
    have hmem_s6_sf : MemExcept s6 sf (fun a => a = lay.sb + 64 ∨ MulsHdr lay.sb a ∨
        InRange a lay.tb (lay.slot 20) ∨ InRange a (lay.rAddr (i - 1)) (lay.rAddr (i - 1) + 8 * FP_L_W)) :=
      (hmem_s6_a4.mono fun _ h => Or.inl h).trans (hmem_a4_sf.mono fun _ h => Or.inr h)
    have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
      (hmem6_s.mono fun a h => by
        right; right; right; right; right; right; right; right; left; exact h).trans
        (hmem_s6_sf.mono fun a h => by
          rcases h with h | h | h | h
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inr (Or.inl h)))
          · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inr (Or.inr h)))
          · right; right; right; right; right; right; right; right; right
            have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
            have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
              have := Nat.sub_add_cancel hi1
              calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
                _ = i * (8 * FP_L_W) := by rw [this]
            simp only [InRange, FPLayout.rAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega)
    have hpref' : ∀ a (ha : a < i - 1), B' ⟨a, by omega⟩ = B ⟨a, by omega⟩ := fun a ha => by
      funext c; dsimp only [B', rowSwap]
      have hne1 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      have hne2 : (⟨a, by omega⟩ : Fin k) ≠ ⟨i, hi⟩ := Fin.ne_of_val_ne (by dsimp; omega)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
    have hinv' : FPCholeskyInv B' MU D (i - 1) FP_P p.alpha :=
      fpCholeskyInv_of_prefix_eq inv (by omega) hdet' hpref'
    have hmu_i' : ∀ l (hl : l < i - 1), |gsMuQ B' (i - 1) l (by omega) (by omega)| ≤ 48469 / 96750 :=
      swap_mu_i_le hi1 hi hpref' hmu_i
    -- Prove exact Swap-Cascade R_row & MU_row postconditions!
    have hR_c7 : ∀ t ≤ i, getS c7 (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi t := fun t ht => by
      rw [getS_of_mem_eq hc7_a4 _ _,
          hmem_s6_a4.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
          hmem6_s.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun _ _ => by have := lay.bBase_end_le_sb; simp only [InRange, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
          hR_mem t ht]
    have hMUr_c7 : ∀ t < i, getS c7 (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi t := fun t ht => by
      rw [getS_of_mem_eq hc7_a4 _ _,
          hmem_s6_a4.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
          hmem6_s.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun _ _ => by have := lay.bBase_end_le_sb; simp only [InRange, FPLayout.muRowAddr, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
          hMUr_mem t ht]
    have hprod_d7 : getS d7 (lay.slot 16) (2 * FP_L_W) =
        fpCholMU B MU D i FP_P hi (i - 1) * fpCholR B MU D i FP_P hi (i - 1) := by
      rw [getS_of_mem_eq hd7_c8 _ _, hmul8, hMUr_c7 (i - 1) (by omega), hR_c7 (i - 1) (by omega)]
    have hmu_i_w : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500 :=
      fun l hl => le_trans (hmu_i l hl) (by norm_num)
    have hmu_i'_w : ∀ l (hl : l < i - 1), |gsMuQ B' (i - 1) l (by omega) (by omega)| ≤ 251 / 500 :=
      fun l hl => le_trans (hmu_i' l hl) (by norm_num)
    have hfit_old := p.chol_red_fits hkN hi inv hrows hmu_i_w
    have hfit_new := p.chol_red_fits hkN (by omega : i - 1 < k) hinv' hrows' hmu_i'_w
    have hterm_bnd : -(2 ^ (64 * FP_L_W - 1) : Int) ≤
          (fpCholMU B MU D i FP_P hi (i - 1) * fpCholR B MU D i FP_P hi (i - 1)) / ((2 : Int) ^ FP_P) ∧
        (fpCholMU B MU D i FP_P hi (i - 1) * fpCholR B MU D i FP_P hi (i - 1)) / ((2 : Int) ^ FP_P) <
          2 ^ (64 * FP_L_W - 1) := by
      have h := hfit_old.2.2.1 i (by omega) (i - 1) (by omega)
      simpa only [lt_self_iff_false, ite_false] using h
    have hdiag_bnd : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholR B' MU D (i - 1) FP_P (by omega) (i - 1) ∧
        fpCholR B' MU D (i - 1) FP_P (by omega) (i - 1) < 2 ^ (64 * FP_L_W - 1) := by
      have h := hfit_new.2.1 (i - 1) (by omega) (i - 1) le_rfl
      rwa [← fpCholR_eq B' MU D (i - 1) FP_P (by omega) le_rfl] at h
    have hdiag_eq := fpCholR_swap_diag B MU D hi hi2 (P := FP_P)
    have hrm1_sf : getS sf (lay.rAddr (i - 1)) FP_L_W = fpCholR B' MU D (i - 1) FP_P (by omega) (i - 1) := by
      have hri_d7 : getS d7 (lay.rAddr i) FP_L_W = fpCholR B MU D i FP_P hi i := by
        rw [getS_of_mem_eq hd7_c8 _ _, hc8mem.getS_eq hri_ok.lt_pow64 (fun _ _ => by
          have hge : lay.rBase ≤ lay.rAddr i := by simp only [FPLayout.rAddr]; omega
          simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hge ⊢
          intro h; rcases h with h|h|h; omega; rcases h with h|h|h|h <;> omega; omega), hR_c7 i le_rfl]
      have hsh_d7 : getS d7 (lay.slot 16 + 8 * FP_P_WORDS) FP_L_W =
          (fpCholMU B MU D i FP_P hi (i - 1) * fpCholR B MU D i FP_P hi (i - 1)) / ((2 : Int) ^ FP_P) := by
        have hfl := getS_floor_div_pow2_eq (s := d7) (ptr := lay.slot 16) (P_words := FP_P_WORDS) (M := 2 * FP_L_W) (by omega)
        rw [hprod_d7, ← p.hP_eq] at hfl
        have htr := getS_trunc_eq (s := d7) (s' := d7) (dst := lay.slot 16 + 8 * FP_P_WORDS)
          (src := lay.slot 16 + 8 * FP_P_WORDS) (Ls := 2 * FP_L_W - FP_P_WORDS) (Ld := FP_L_W)
          hW_pos (by omega) (fun _ _ => rfl) (by rw [hfl]; exact hterm_bnd.1) (by rw [hfl]; exact hterm_bnd.2)
        rw [htr, hfl]
      rw [getS_of_mem_eq hmf _ _]
      have h := getS_add_of_bi_add hW_pos hadd8
        (by rw [hri_d7, hsh_d7, ← hdiag_eq]; exact hdiag_bnd.1)
        (by rw [hri_d7, hsh_d7, ← hdiag_eq]; exact hdiag_bnd.2)
      rw [hri_d7, hsh_d7, ← hdiag_eq] at h; exact h
    have hR_sf : ∀ t ≤ i - 1, getS sf (lay.rAddr t) FP_L_W = fpCholR B' MU D (i - 1) FP_P (by omega) t := by
      intro t ht
      by_cases hteq : t = i - 1
      · subst hteq; exact hrm1_sf
      · have hlt : t < i - 1 := by omega
        rw [hmem_a4_sf.getS_eq (lay.rAddr_ok (by omega)).lt_pow64 (fun w hw h => by
              have hlo : lay.rBase ≤ lay.rAddr t + 8 * w := by simp only [FPLayout.rAddr]; omega
              rcases h with h|h|h
              · simp only [MulsHdr, InRange, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; rcases h with h|h|h|h <;> omega
              · simp only [InRange, FPLayout.slot, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
              · simp only [InRange, FPLayout.rAddr] at h
                have h1 : (t + 1) * (8 * FP_L_W) ≤ (i - 1) * (8 * FP_L_W) := Nat.mul_le_mul_right _ hlt
                rw [Nat.add_mul, one_mul] at h1; omega),
            ← getS_of_mem_eq hc7_a4 _ _, hR_c7 t (by omega)]
        exact (fpCholR_swap_pred B MU D hi hi2 t hlt).symm
    have hMUr_sf : ∀ t < i - 1, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU B' MU D (i - 1) FP_P (by omega) t := by
      intro t ht
      rw [hmem_a4_sf.getS_eq (lay.muRowAddr_ok (by omega)).lt_pow64 (fun w hw h => by
            have hlo : lay.muRowBase ≤ lay.muRowAddr t + 8 * w := by simp only [FPLayout.muRowAddr]; omega
            rcases h with h|h|h
            · simp only [MulsHdr, InRange, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; rcases h with h|h|h|h <;> omega
            · simp only [InRange, FPLayout.slot, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
            · have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
              have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
                have := Nat.sub_add_cancel hi1
                calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
                  _ = i * (8 * FP_L_W) := by rw [this]
              simp only [InRange, FPLayout.rAddr, FPLayout.muRowBase] at h hlo; omega),
          ← getS_of_mem_eq hc7_a4 _ _, hMUr_c7 t (by omega)]
      exact (fpCholMU_swap_pred B MU D hi hi2 t ht).symm
    have hr_a := (((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)
    have hr_c := ((((((GuardedRunsLe.of_exact rc1).thenDo (GuardedRunsLe.of_exact rc2)).thenDo (GuardedRunsLe.of_exact rc3)).thenDo (GuardedRunsLe.of_exact rc4)).thenDo (GuardedRunsLe.of_exact rc5)).thenDo (GuardedRunsLe.of_exact rc6)).thenDo (GuardedRunsLe.of_exact rc7) |>.thenDo rc8
    have hr_d := ((((((GuardedRunsLe.of_exact rd1).thenDo (GuardedRunsLe.of_exact rd2)).thenDo (GuardedRunsLe.of_exact rd3)).thenDo (GuardedRunsLe.of_exact rd4)).thenDo (GuardedRunsLe.of_exact rd5)).thenDo (GuardedRunsLe.of_exact rd6)).thenDo (GuardedRunsLe.of_exact rd7) |>.thenDo rd8 |>.thenDo (GuardedRunsLe.of_exact rf)
    refine ⟨sf, D, (((hr_pre.thenDo hr_a).thenDo hr_c).thenDo hr_d).mono
      (by unfold cySwapAt cySwapCas; simp [show i ≠ 1 by omega]; omega)
      (by unfold cySwapAt cySwapCas; simp [show i ≠ 1 by omega]; omega),
      fun hc => absurd hc (by dsimp only [cached']; simp [hi2]),
      fun _ => ⟨hpcf, by simpa only [hi'_eq] using hmu_i', by simpa only [hi'_eq] using hR_sf, by simpa only [hi'_eq] using hMUr_sf⟩,
      FPRegs.of_sregs (fun r _ => hrf r) hregsd8, hmem_all,
      by omega, by omega,
      by rw [hi'_eq, hmem_a4_sf (lay.sb + 64) (by omega) (by
            simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]
            intro h; rcases h with h|h|h; rcases h with h|h|h|h <;> omega; omega; omega), h64_a4],
      by rw [hmem_s6_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ h => by
            simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h
            rcases h with h|h|h|h; omega; rcases h with h|h|h|h <;> omega; omega; omega), htone_6],
      hlat', by simpa [hi'_eq] using hinv', hrows', hphi',
      fun r c hr hc => by
        rw [hmem_s6_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
              have hlt := lay.bAddr_lt_sb hr hc ht
              simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h
              rcases h with h|h|h|h; omega; rcases h with h|h|h|h <;> omega; omega; omega), hB_s6 r c hr hc],
      fun a ha => by
        have hle_sb := lay.bBase_end_le_sb
        rw [hmem_s6_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht h => by
              have hhi : lay.dAddr a + 8 * t < lay.rBase := by
                have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show a < k by omega); rw [Nat.succ_mul] at h1
                simp only [FPLayout.dAddr, FPLayout.rBase]; omega
              have hlo : lay.dBase ≤ lay.dAddr a + 8 * t := by simp only [FPLayout.dAddr]; omega
              simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h hlo hhi
              rcases h with h|h|h|h; omega; rcases h with h|h|h|h <;> omega; omega; omega),
            hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
            hD_mem a (by omega)],
      fun a ha => by
        have hle_sb := lay.bBase_end_le_sb
        rw [hmem_s6_sf.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun t ht h => by
              have hlo : lay.muBase ≤ lay.invDAddr a + 8 * t := by simp only [FPLayout.invDAddr, FPLayout.invDBase]; omega
              have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
              have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
                have := Nat.sub_add_cancel hi1
                calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
                  _ = i * (8 * FP_L_W) := by rw [this]
              simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h hlo
              rcases h with h|h|h|h; omega; rcases h with h|h|h|h <;> omega; omega; omega),
            hmem6_s.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
            hinvD_mem a (by omega)],
      fun a b ha hb => by
        have hle_sb := lay.bBase_end_le_sb
        rw [hmem_s6_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun t ht h => by
              have hlo : lay.muBase ≤ lay.muAddr a b + 8 * t := by simp only [FPLayout.muAddr]; omega
              have h1 : i * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi.le
              have h2 : (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = i * (8 * FP_L_W) := by
                have := Nat.sub_add_cancel hi1
                calc (i - 1) * (8 * FP_L_W) + 8 * FP_L_W = (i - 1 + 1) * (8 * FP_L_W) := by ring
                  _ = i * (8 * FP_L_W) := by rw [this]
              simp only [MulsHdr, InRange, FPLayout.slot, FPLayout.rAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h hlo
              rcases h with h|h|h|h; omega; rcases h with h|h|h|h <;> omega; omega; omega),
            hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
            hMU_mem a b (by omega) hb]⟩


-- =====================================================================
-- 5. Verified `fl_pass` (`1288..1318` -> `983` `fl_lp`)
-- =====================================================================

/-- Copy/shift loop `fl_cmu` (`1290..1308` -> `1309`): writes `MU_row[0..i-1] / 2` into `MU[i][0..i-1]` via `mu_store_shr1`. -/
private theorem fl_cmu_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (MU_row : Nat → Int) {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (hMU_fit : ∀ t < i, -(2 ^ 320 : Int) ≤ MU_row t ∧ MU_row t < 2 ^ 320) :
    ∀ (rem j : Nat) (s : State),
      (hjr : j + rem = i) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_cmu) →
      FPRegs lay s →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 80) = BitVec.ofNat 64 j →
      (∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) →
      (∀ t < j, getS s (lay.muAddr i t) FP_L_MU = MU_row t / 2) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * 49 + 3) (rem * 49 + 3) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_cmud) ∧
        FPRegs lay sf ∧
        MemExcept s sf (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i i)) ∧
        (∀ t < i, getS sf (lay.muAddr i t) FP_L_MU = MU_row t / 2) := by
  have hsb_lt := lay.sb_lt_pow64
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs80r := hhdr.toRead.word (show 10 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hi_lt63 : i < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hMU_pos : 0 < FP_L_MU := by have := p.hP_words_pos; have := p.hP_le_LMU; omega
  have hMU_le_W : FP_L_MU ≤ FP_L_W := p.hLMU_le_W
  intro rem
  induction rem with
  | zero =>
    intro j s hjr hpc hregs h64 h80 _ hdone
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 815) (addr := lay.sb + 80) (by omega) hpc dec_815
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 816) (addr := lay.sb + 64) (by omega) hpc1 dec_816
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 817) (target := 834) (by omega) hpc2 dec_817
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [(hr2 .x5 (by decide)).trans (hx5_1.trans h80), hx6_2, rdW_of_mem_eq hm1 _, h64,
          bv64_bge_true_of_ge (i := j) (L := i) (by omega) (by omega), hpc2]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s2.setPC) (pc_branch_fwd (idx := 817) (off := 68) (target := 834) (by decide) (by omega)))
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
      (idx := 815) (addr := lay.sb + 80) (by omega) hpc dec_815
      (by rw [hregs.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 816) (addr := lay.sb + 64) (by omega) hpc1 dec_816
      (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
    have hx5_2 : s2.getReg .x5 = BitVec.ofNat 64 j := (hr2 .x5 (by decide)).trans (hx5_1.trans h80)
    have hx6_2' : s2.getReg .x6 = BitVec.ofNat 64 i := hx6_2.trans (by rw [rdW_of_mem_eq hm1 _]; exact h64)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 817) (target := 818) (by omega) hpc2 dec_817
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5_2, hx6_2', bv64_bge_false_of_lt hji hi_lt63, hpc2, pc_add4]; rfl)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_addi_neg1_ex (idx := 818) (rd := .x7)
      (by omega) hpc3 dec_818 ((hr3 .x6).trans hx6_2') hi1 (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_mul_nat_ex (idx := 819) (rd := .x7)
      (by omega) hpc4 dec_819 ((hr4 .x6 (by decide)).trans ((hr3 .x6).trans hx6_2')) hx7_4 (by decide)
    have hprod_lt64 : i * (i - 1) < 2 ^ 64 := by
      have h1 : i < 2 ^ 20 := by have := lay.hkN; have := p.hN_lt; omega
      have : i * (i - 1) ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
      omega
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_srli1_nat_ex (idx := 820) (rd := .x7)
      (by omega) hpc5 dec_820 hx7_5 hprod_lt64 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ := step_add_nat_ex (idx := 821) (rd := .x7)
      (by omega) hpc6 dec_821 hx7_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2)))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_li_nat_ex (idx := 822) (rd := .x10) (rd_nat := 8 * FP_L_MU)
      (by omega) hpc7 dec_822 (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx7_9, hr9⟩ := step_mul_nat_ex (idx := 823) (rd := .x7)
      (by omega) hpc8 dec_823 ((hr8 .x7 (by decide)).trans hx7_7) hx10_8 (by decide)
    obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_add_nat_ex (idx := 824) (rd := .x10)
      (by omega) hpc9 dec_824
      ((hr9 .x26 (by decide)).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26).trans ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans hregs.hx26)))))))))
      hx7_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx28_11, hr11⟩ := step_mul_nat_ex (idx := 825) (rd := .x28)
      (by omega) hpc10 dec_825
      ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5).trans hx5_2))))))))
      ((hr10 .x18 (by decide)).trans ((hr9 .x18 (by decide)).trans ((hr8 .x18 (by decide)).trans ((hr7 .x18 (by decide)).trans ((hr6 .x18 (by decide)).trans ((hr5 .x18 (by decide)).trans ((hr4 .x18 (by decide)).trans ((hr3 .x18).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))))))))) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 826) (rd := .x11)
      (by omega) hpc11 dec_826
      ((hr11 .x25 (by decide)).trans ((hr10 .x25 (by decide)).trans ((hr9 .x25 (by decide)).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25).trans ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans hregs.hx25)))))))))))
      hx28_11 (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ := step_li_nat_ex (idx := 827) (rd := .x12) (rd_nat := FP_L_W)
      (by omega) hpc12 dec_827 (by decide) (by decide) (by decide)
    obtain ⟨s14, r14, hpc14, hm14, hx13_14, hr14⟩ := step_li_nat_ex (idx := 828) (rd := .x13) (rd_nat := FP_L_MU)
      (by omega) hpc13 dec_828 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hx1_15, hr15⟩ := step_jal_ex (regions := regions) (s := s14)
      (idx := 829) (target := lbl_mu_store_shr1) (rd := .x1) (by omega) hpc14 dec_829
      (pc_jal_bwd (idx := 829) (off := 2095260) (target := lbl_mu_store_shr1) (by decide) (by decide) (by omega) (by simp [lbl_mu_store_shr1])) (by decide)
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
    have hsrc15 : getS s15 (lay.muRowAddr j) 8 = MU_row j := by
      rw [getS_of_mem_eq hm15_s _ _]; exact hMUr j hji
    obtain ⟨s16, r16, hpc16, hreg16, hmem16, hshr16⟩ := run_mu_store_shr1 (regions := regions) (s := s15)
      (dst := lay.muAddr i j) (src := lay.muRowAddr j) (ret := 830)
      hmu_ok hmur_ok (Or.inr hmur_hi) (by omega)
      (by rw [hsrc15]; exact (hMU_fit j hji).1) (by rw [hsrc15]; exact (hMU_fit j hji).2)
      hpc15 hx1_15
      (((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))))).trans (by simp [FPLayout.muAddr, FPLayout.muTriIdx]))
      (((hr15 .x11 (by decide)).trans ((hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12))).trans (by simp [FPLayout.muRowAddr]))
    have hregs16 : FPRegs lay s16 := FPRegs.of_leaf hreg16 hregs15
    have hmu_val16 : getS s16 (lay.muAddr i j) FP_L_MU = MU_row j / 2 := by
      simpa only [FP_L_MU, hsrc15] using hshr16
    -- 1305..1308: f_j := j + 1; J fl_cmu (1290)
    obtain ⟨s17, r17, hpc17, hm17, hx5_17, hr17⟩ := step_ld_ex (regions := regions) (s := s16)
      (idx := 830) (addr := lay.sb + 80) (by omega) hpc16 dec_830
      (by rw [hregs16.hx21, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80r.1 hs80r.2.1 hs80r.2.2 (by decide)
    have h80_16 : rdW s16 (lay.sb + 80) = BitVec.ofNat 64 j := by
      rw [hmem16.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
          rdW_of_mem_eq hm15_s _, h80]
    obtain ⟨s18, r18, hpc18, hm18, hx5_18, hr18⟩ := step_addi_nat_ex (idx := 831) (rd := .x5) (off := 1)
      (by omega) hpc17 dec_831 (hx5_17.trans h80_16) (by decide) (by decide) (by decide)
    obtain ⟨s19, r19, hpc19, hwr19, hfr19, hr19⟩ := step_sd_ex (regions := regions) (s := s18)
      (idx := 832) (addr := lay.sb + 80) (by omega) hpc18 dec_832
      (by rw [(hr18 .x21 (by decide)).trans ((hr17 .x21 (by decide)).trans hregs16.hx21),
        show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
      hs80w.1 hs80w.2.1 hs80w.2.2
    obtain ⟨s20, r20, hpc20, hm20, hr20⟩ := step_j_ex (regions := regions) (s := s19)
      (idx := 833) (target := 815) (by omega) hpc19 dec_833
      (pc_jal_bwd (idx := 833) (off := 2097080) (target := 815) (by decide) (by decide) (by omega) (by omega))
    have hregs20 : FPRegs lay s20 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr20 r).trans ((hr19 r).trans ((hr18 r hne5).trans (hr17 r hne5)))) hregs16
    have hmem_step : MemExcept s s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) := by
      have h1 : MemExcept s s16 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        (MemExcept.of_mem_eq hm15_s _).trans ((MemExcept.of_memOnlyIn_range hmem16).mono fun a ha => by
          right; simp only [InRange, FPLayout.muAddr, FPLayout.muTriIdx, FP_L_MU] at ha ⊢
          have heq : (i * (i - 1) / 2 + (j + 1)) * (8 * 5) = (i * (i - 1) / 2 + j) * (8 * 5) + 8 * 5 := by ring
          omega)
      have h2 : MemExcept s16 s20 (fun a => a = lay.sb + 80 ∨ InRange a (lay.muAddr i j) (lay.muAddr i (j + 1))) :=
        ((MemExcept.of_mem_eq (hm18.trans hm17) _).trans
          (fun a halt hnot => hfr19 a halt (fun heq => hnot (by subst heq; left; rfl)))).trans
          (MemExcept.of_mem_eq hm20 _)
      exact h1.trans h2
    have hmu_val20 : getS s20 (lay.muAddr i j) FP_L_MU = MU_row j / 2 := by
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
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step_wide.trans (hmemf.mono fun a ha => by
        rcases ha with rfl | ha
        · left; rfl
        · right; simp only [InRange, FPLayout.muAddr, FPLayout.muTriIdx] at ha ⊢
          have h1 : (i * (i - 1) / 2 + j) * (8 * FP_L_MU) ≤ (i * (i - 1) / 2 + (j + 1)) * (8 * FP_L_MU) :=
            Nat.mul_le_mul_right _ (by omega)
          omega),
      hdonef⟩

/-- Full verified `fl_pass` (`1288..1315` -> `lbl_pass_invdi` `1453..1458` -> `983` `fl_lp`):
stores `MU[i][0..i-1]`, copies `R[i] -> D[i]`, computes `invD[i] = floor(2^(FP_P+272)/D[i])`,
advances `i -> i + 1`, and extends `FPCholeskyInv` to `i + 1`! -/
theorem run_fl_pass {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams)
    (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    (R_i : Int) (MU_row : Nat → Int)
    {s : State} {i : Nat} (hi1 : 1 ≤ i) (hi : i < k)
    (inv : FPCholeskyInv B MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2)
    (hmu_i : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500)
    (hlov_i : gsSqQ B (i - 1) (by omega) ≤ p.alpha * gsSqQ B i hi)
    (hR_err : |(R_i : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B i hi| ≤
      95 * ((16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B i hi)
    (hMUr_err : ∀ l (hl : l < i),
      |(MU_row l : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i l hi (by omega)| ≤
        117 * ((16579 / 5000 : ℚ) ^ l / (2 : ℚ) ^ FP_P))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass))
    (hregs : FPRegs lay s)
    (h48 : rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hinvD_mem : ∀ a < i, getS s (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D a)
    (hMU_mem : ∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b)
    (hRi_mem : getS s (lay.rAddr i) FP_L_W = R_i)
    (hMUr_mem : ∀ t < i, getS s (lay.muRowAddr t) FP_L_W = MU_row t) :
    let MU' : Nat → Nat → Int := fun a b => if a = i ∧ b < i then 2 * (MU_row b / 2) else MU a b
    let D' : Nat → Int := fun a => if a = i then R_i else D a
    ∃ sf : State, GuardedRunsLe regions s sf (cyPassAt i) (cyPassAt i) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLPLoopMod lay) ∧
      rdW sf (lay.sb + 64) = BitVec.ofNat 64 (i + 1) ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ a < i + 1, getS sf (lay.dAddr a) FP_L_W = D' a) ∧
      (i + 1 < k → ∀ a < i + 1, getS sf (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D' a) ∧
      (∀ a b, a < i + 1 → b < a → 2 * getS sf (lay.muAddr a b) FP_L_MU = MU' a b) := by
  intro MU' D'
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hs80w := hhdr.word (show 10 < 32 by decide)
  have hMU_fit : ∀ t < i, -(2 ^ 320 : Int) ≤ MU_row t ∧ MU_row t < 2 ^ 320 := by
    intro t ht
    have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
    have hK : (16579 / 5000 : ℚ) ^ t ≤ (16579 / 5000 : ℚ) ^ FP_N := pow_le_pow_right₀ (by norm_num) (by omega)
    have h86 : 117 * ((16579 / 5000 : ℚ) ^ t / (2 : ℚ) ^ FP_P) ≤ 1 / 1000 := by
      rw [← mul_div_assoc, div_le_iff₀ hP_pos]; linarith [p.hP_big]
    have hq : |(MU_row t : ℚ) / (2 : ℚ) ^ FP_P| < 1 := by
      have h1 := hMUr_err t ht
      have h2 := hmu_i t ht
      have htri := abs_sub_abs_le_abs_sub ((MU_row t : ℚ) / (2 : ℚ) ^ FP_P) (gsMuQ B i t hi (by omega))
      linarith
    have hmu_lt : |(MU_row t : ℚ)| < (2 : ℚ) ^ 320 := by
      rw [abs_div, abs_of_pos hP_pos, div_lt_one hP_pos] at hq
      simpa only [FP_P] using hq
    have hI := int_abs_lt_pow2_of_rat' hmu_lt
    exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
  -- 1288..1289: LI x5, 0; SD x5, 80(x21)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_li_nat_ex (regions := regions) (s := s) (idx := 813) (rd := .x5) (rd_nat := 0)
    (by omega) hpc dec_813 (by decide) (by decide) (by decide)
  obtain ⟨s2, r2, hpc2, hwr2, hfr2, hr2⟩ := step_sd_ex (regions := regions) (s := s1)
    (idx := 814) (addr := lay.sb + 80) (by omega) hpc1 dec_814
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
    (idx := 834) (addr := lay.sb + 64) (by omega) hpc3 dec_834
    (by rw [hregs3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  have h64_3 : rdW s3 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem3_s (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h64]
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4) (idx := 835) (rd := .x5)
    (by omega) hpc4 dec_835 (hx5_4.trans h64_3) ((hr4 .x18 (by decide)).trans hregs3.hx18) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (regions := regions) (s := s5) (idx := 836) (rd := .x10)
    (by omega) hpc5 dec_836 ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans hregs3.hx23)) hx5_5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6) (idx := 837) (rd := .x11)
    (by omega) hpc6 dec_837 ((hr6 .x24 (by decide)).trans ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans hregs3.hx24)))
    ((hr6 .x5 (by decide)).trans hx5_5) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (regions := regions) (s := s7) (idx := 838) (rd := .x12) (off := 0)
    (by omega) hpc7 dec_838
    ((hr7 .x9 (by decide)).trans ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans ((hr4 .x9 (by decide)).trans hregs3.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (regions := regions) (s := s8)
    (idx := 839) (target := 13) (rd := .x1) (by omega) hpc8 dec_839
    (pc_jal_bwd (idx := 839) (off := 2093848) (target := 13) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (dst := lay.dAddr i) (src := lay.rAddr i) (L := FP_L_W) (ret := 840)
    hdi_ok hri_ok (Or.inr (Or.inl hdi_lt_ri)) (by have := p.hW_lt; omega) (by omega) hpc9 hx1_9
    (((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6))).trans (by simp [FPLayout.dAddr]))
    (((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)).trans (by simp [FPLayout.rAddr]))
    ((hr9 .x12 (by decide)).trans (by simpa using hx12_8))
  have hregs10 : FPRegs lay s10 := FPRegs.of_leaf hreg10 hregs9
  have hinv' : FPCholeskyInv B MU' D' (i + 1) FP_P p.alpha := {
    hi := by omega
    hdet := inv.hdet
    halpha_ge := inv.halpha_ge
    halpha_le := inv.halpha_le
    hP_big := inv.hP_big
    hmu := fun a b ha hb => by
      by_cases hai : a = i
      · subst hai; exact hmu_i b hb
      · exact inv.hmu a b (by omega) hb
    hlov := fun a ha => by
      by_cases hai : a + 1 = i
      · have hae : a = i - 1 := by omega
        subst hae; simpa [Nat.sub_add_cancel hi1] using hlov_i
      · exact inv.hlov a (by omega)
    hD_err := fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hR_err
      · simp only [hai, ite_false]; exact inv.hD_err a (by omega)
    hMU_err := fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
        have hmod_le : |(2 * (MU_row b / 2) : Int) - MU_row b| ≤ 1 := by
          have hdiv := Int.mul_ediv_add_emod (MU_row b) 2
          have h0 := Int.emod_nonneg (MU_row b) (by decide : (2 : Int) ≠ 0)
          have h2 : MU_row b % 2 < 2 := Int.emod_lt_of_pos (MU_row b) (by decide)
          rw [abs_le]; omega
        have hround : |((2 * (MU_row b / 2) : Int) : ℚ) / (2 : ℚ) ^ FP_P - (MU_row b : ℚ) / (2 : ℚ) ^ FP_P| ≤
            1 / (2 : ℚ) ^ FP_P := by
          rw [← sub_div, abs_div, abs_of_pos hP_pos]
          apply div_le_div_of_nonneg_right _ hP_pos.le
          have hq : |((2 * (MU_row b / 2) : Int) : ℚ) - (MU_row b : ℚ)| ≤ 1 := by exact_mod_cast hmod_le
          exact hq
        have hKge1 : (1 : ℚ) ≤ (16579 / 5000 : ℚ) ^ b := one_le_pow₀ (by norm_num)
        have h1leK : 1 / (2 : ℚ) ^ FP_P ≤ (16579 / 5000 : ℚ) ^ b / (2 : ℚ) ^ FP_P :=
          div_le_div_of_nonneg_right hKge1 hP_pos.le
        have htri := abs_add_le
          (((2 * (MU_row b / 2) : Int) : ℚ) / (2 : ℚ) ^ FP_P - (MU_row b : ℚ) / (2 : ℚ) ^ FP_P)
          ((MU_row b : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B i b hi (by omega))
        rw [sub_add_sub_cancel] at htri
        linarith [hMUr_err b hb]
      · simp only [hai, false_and, ite_false]; exact inv.hMU_err a b (by omega) hb }
  have hdi_s10 : getS s10 (lay.dAddr i) FP_L_W = R_i := by
    have hri_3 : getS s3 (lay.rAddr i) FP_L_W = R_i := by
      rw [hmem3_s.getS_eq hri_ok.lt_pow64 (fun w hw h => by
        rcases h with h|h
        · simp only [FPLayout.rAddr, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
        · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
          rw [Nat.add_mul, one_mul] at h1
          simp only [InRange, FPLayout.rAddr, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase] at h; omega),
        hRi_mem]
    rw [hcp10.2, getS_of_mem_eq hm9_3 _ _, hri_3]
  have h64_10 : rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem10.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
        rdW_of_mem_eq hm9_3 _, h64_3]
  have h48_10 : rdW s10 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
    rw [hmem10.rdW_eq (by omega) (Or.inl (by simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)),
        rdW_of_mem_eq hm9_3 _,
        hmem3_s (lay.sb + 48) (by omega) (by simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega), h48]
  -- 1315 -> lbl_pass_invdi (1452..1457): comp_invd(i), f_i := i + 1, J 983
  have hinvd_bndi := p.invD_bounds hkN (by omega : i < i + 1) hinv' hrows
  obtain ⟨v0, rv0, hv0pc, hv0m, hv0r⟩ := step_j_ex (regions := regions) (s := s10)
    (idx := 840) (target := 960) (by omega) hpc10 dec_840
    (pc_jal_fwd (idx := 840) (off := 480) (target := 960) (by decide) (by decide))
  obtain ⟨v1, rv1, hv1pc, hv1m, hx10_v1, hv1r⟩ := step_ld_ex (regions := regions) (s := v0)
    (idx := 960) (addr := lay.sb + 64) (by omega) hv0pc dec_960
    (by rw [(hv0r .x21).trans hregs10.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨v2, rv2, hv2pc, hv2m, hx1_v2, hv2r⟩ := step_jal_ex (regions := regions) (s := v1)
    (idx := 961) (target := lbl_comp_invd) (rd := .x1) (by omega) hv1pc dec_961
    (pc_jal_bwd (idx := 961) (off := 2097012) (target := lbl_comp_invd) (by decide) (by decide) (by omega) (by simp [lbl_comp_invd])) (by decide)
  have hv2_10 : v2.mem = s10.mem := hv2m.trans (hv1m.trans hv0m)
  have hregs_v2 : FPRegs lay v2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hv2r r hne.2).trans ((hv1r r hne.1).trans (hv0r r))) hregs10
  obtain ⟨v3, rv3, hv3pc, hregs_v3, hmem_v3, hinvd_v3⟩ := run_comp_invd lay (idx := i) (ret := 962) (dVal := D' i)
    hi (by omega) hinvd_bndi.1 hinvd_bndi.2.1 hinvd_bndi.2.2 hv2pc hx1_v2
    ((hv2r .x10 (by decide)).trans (hx10_v1.trans (by rw [rdW_of_mem_eq hv0m]; exact h64_10))) hregs_v2
    (by rw [rdW_of_mem_eq hv2_10]; exact h48_10)
    (by rw [getS_of_mem_eq hv2_10 _ _]; dsimp only [D']; simp only [ite_true]; exact hdi_s10)
  have h64_v3 : rdW v3 (lay.sb + 64) = BitVec.ofNat 64 i := by
    rw [hmem_v3 (lay.sb + 64) (by omega) (by simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
        rdW_of_mem_eq hv2_10, h64_10]
  obtain ⟨s11, r11, hpc11, hm11, hx5_11, hr11⟩ := step_ld_ex (regions := regions) (s := v3)
    (idx := 962) (addr := lay.sb + 64) (by omega) hv3pc dec_962
    (by rw [hregs_v3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_addi_nat_ex (regions := regions) (s := s11) (idx := 963) (rd := .x5) (off := 1)
    (by omega) hpc11 dec_963 (hx5_11.trans h64_v3) (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 964) (addr := lay.sb + 64) (by omega) hpc12 dec_964
    (by rw [(hr12 .x21 (by decide)).trans ((hr11 .x21 (by decide)).trans hregs_v3.hx21),
      show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_j_ex (regions := regions) (s := s13)
    (idx := 965) (target := 558) (by omega) hpc13 dec_965
    (pc_jal_bwd (idx := 965) (off := 2095524) (target := 558) (by decide) (by decide) (by omega) (by omega))
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans ((hr13 r).trans ((hr12 r hne5).trans (hr11 r hne5)))) hregs_v3
  have hmem_s10_sf : MemExcept s10 sf (fun a => a = lay.sb + 64 ∨ CompInvDMod lay i a) :=
    (((MemExcept.of_mem_eq hv2_10 _).trans (hmem_v3.mono fun _ h => Or.inr h)).trans
      ((MemExcept.of_mem_eq (hm12.trans hm11) _).trans
        (fun a halt hnot => hfr13 a halt (fun heq => hnot (by subst heq; left; rfl))))).trans
      (MemExcept.of_mem_eq hmf _)
  have hmem_s3_sf : MemExcept s3 sf (fun a => a = lay.sb + 64 ∨ CompInvDMod lay i a ∨
      InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W)) :=
    ((MemExcept.of_mem_eq hm9_3 _).trans ((MemExcept.of_memOnlyIn_range hmem10).mono fun _ ha => Or.inr (Or.inr ha))).trans
      (hmem_s10_sf.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have hmem_s_sf : MemExcept s sf (fun a => a = lay.sb + 64 ∨ a = lay.sb + 80 ∨ CompInvDMod lay i a ∨
      InRange a (lay.dAddr i) (lay.dAddr i + 8 * FP_L_W) ∨ InRange a (lay.muAddr i 0) (lay.muAddr i i)) :=
    (hmem3_s.mono fun a h => by rcases h with h|h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr (Or.inr h)))).trans
      (hmem_s3_sf.mono fun a h => by rcases h with h|h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr (Or.inl h))))
  have hmem_all : MemExcept s sf (FPLLPLoopMod lay) :=
    hmem_s_sf.mono fun a h => by
      rcases h with h|h|h|h|h
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
      · exact compInvDMod_to_fpllpLoopMod lay hi h
      · right; right; right; right; right; right; right; right; right
        have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
        rw [Nat.add_mul, one_mul] at h1
        simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
      · right; right; right; right; right; right; right; right; right
        have htri : lay.muTriIdx i i ≤ k * (k - 1) / 2 := by
          unfold FPLayout.muTriIdx
          have hstep : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
            have hprod : (i + 1) * i = i * (i - 1) + 2 * i := by
              cases i with | zero => omega | succ n => simp; ring
            rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
          rw [hstep]
          exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
        have hsplit : k * (k - 1) / 2 = (k - 1) * (k - 2) / 2 + (k - 1) := by
          have hk2 : 2 ≤ k := by omega
          exact FPLayout.tri_entries_split k hk2
        have htri' : lay.muTriIdx i i ≤ (k - 1) * (k - 2) / 2 + (k - 1) := by
          rw [← hsplit]; exact htri
        have h1 : lay.muTriIdx i i * (8 * FP_L_MU) ≤
            (((k - 1) * (k - 2) / 2) + (k - 1)) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri'
        rw [Nat.add_mul] at h1
        simp only [InRange, FPLayout.muAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FP_L_MU, FP_L_W] at h h1 ⊢
        have hk1 := lay.hk1
        omega
  have hdi_val : getS sf (lay.dAddr i) FP_L_W = R_i := by
    rw [hmem_s10_sf.getS_eq hdi_ok.lt_pow64 (fun w hw => by
      have hhi : lay.dAddr i + 8 * w < lay.rBase := by
        have h1 := Nat.mul_le_mul_right (8 * FP_L_W) hi; rw [Nat.succ_mul] at h1
        simp only [FPLayout.dAddr, FPLayout.rBase]; omega
      have hlo : lay.dBase ≤ lay.dAddr i + 8 * w := by simp only [FPLayout.dAddr]; omega
      simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hhi hlo ⊢; omega), hdi_s10]
  have hr_pre := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3
  have hr_mid := (((((((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo r10)
  have hr_invd := (((GuardedRunsLe.of_exact rv0).thenDo (GuardedRunsLe.of_exact rv1)).thenDo (GuardedRunsLe.of_exact rv2)).thenDo rv3
  have hr_post := (((GuardedRunsLe.of_exact r11).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact rf)
  refine ⟨sf, (((hr_pre.thenDo hr_mid).thenDo hr_invd).thenDo hr_post).mono (by unfold cyPassAt; omega) (by unfold cyPassAt; omega),
    hpcf, hregs_f, hmem_all,
    by rw [rdW_of_mem_eq hmf _, hwr13, hx5_12],
    by rw [hmem_s_sf.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw h => by
          rcases h with h|h|h|h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega
          · simp only [InRange, FPLayout.slot, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h; omega), htone],
    hinv',
    fun r c hr hc => by
      rw [hmem_s_sf.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
        have hlt_sb := lay.bAddr_lt_sb hr hc hw
        rcases h with h|h|h|h|h
        · omega
        · omega
        · simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
        · simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega), hB_mem r c hr hc],
    fun a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]; exact hdi_val
      · simp only [hai, ite_false]
        rw [hmem_s_sf.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          have hhi : lay.dAddr a + 8 * w < lay.rBase := by
            have h1 := Nat.mul_le_mul_right (8 * FP_L_W) (show a < k by omega); rw [Nat.succ_mul] at h1
            simp only [FPLayout.dAddr, FPLayout.rBase]; omega
          have hlo : lay.dBase ≤ lay.dAddr a + 8 * w := by simp only [FPLayout.dAddr]; omega
          rcases h with h|h|h|h|h
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega
          · simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo hhi; omega
          · simp only [InRange, FPLayout.dAddr] at h
            have h1 : (a + 1) * (8 * FP_L_W) ≤ i * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega
          · simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase] at h; omega),
          hD_mem a (by omega)],
    fun hlt a ha => by
      dsimp only [D']
      by_cases hai : a = i
      · subst hai; simp only [ite_true]
        have heq_f : getS sf (lay.invDAddr a) FP_L_W = getS v3 (lay.invDAddr a) FP_L_W := by
          apply getS_congr; intro w hw
          rw [rdW_of_mem_eq hmf _, hfr13 (lay.invDAddr a + 8 * w) (by have := (lay.invDAddr_ok hi).lt_pow64; omega)
            (by simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            rdW_of_mem_eq (hm12.trans hm11) _]
        rw [heq_f]; simpa [D'] using hinvd_v3
      · simp only [hai, ite_false]
        have hlt_i : a < i := by omega
        rw [hmem_s_sf.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          have hlo : lay.invDBase ≤ lay.invDAddr a + 8 * w := by simp only [FPLayout.invDAddr]; omega
          rcases h with h|h|h|h|h
          · simp only [FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
          · simp only [FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
          · rcases h with h|h|h|h|h|h|h
            · simp only [FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
            · simp only [FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
            · simp only [FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
            · simp only [FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
            · simp only [InRange, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo; omega
            · simp only [InRange, FPLayout.slot, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h hlo; omega
            · simp only [InRange, FPLayout.invDAddr] at h
              have h1 : (a + 1) * (8 * FP_L_W) ≤ i * (8 * FP_L_W) := Nat.mul_le_mul_right _ hlt_i
              rw [Nat.add_mul, one_mul] at h1; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.dAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h hlo; omega
          · have htri : lay.muTriIdx i i ≤ (k - 1) * (k - 2) / 2 := by
              unfold FPLayout.muTriIdx
              have hstep : i * (i - 1) / 2 + i = (i + 1) * i / 2 := by
                have hprod : (i + 1) * i = i * (i - 1) + 2 * i := by
                  cases i with | zero => omega | succ n => simp; ring
                rw [hprod, Nat.add_mul_div_left _ _ (by decide)]
              rw [hstep]
              exact Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
            have h1 : lay.muTriIdx i i * (8 * FP_L_MU) ≤ ((k - 1) * (k - 2) / 2) * (8 * FP_L_MU) := Nat.mul_le_mul_right _ htri
            simp only [InRange, FPLayout.muAddr, FPLayout.invDBase] at h hlo; omega),
          hinvD_mem a hlt_i],
    fun a b ha hb => by
      dsimp only [MU']
      by_cases hai : a = i
      · subst a; simp only [true_and, hb, ite_true]
        rw [hmem_s3_sf.getS_eq (lay.muAddr_ok hi hb).lt_pow64 (fun w hw h => by
          have hhi_mu : lay.muAddr i b + 8 * w < lay.invDAddr i := by
            have hw4 : w ≤ 4 := by unfold FP_L_MU at hw; omega
            by_cases hlast : i = k - 1
            · have hb1 : b + 1 ≤ i := by omega
              have hk1' : k - 1 = i := by omega
              have hk2' : k - 2 = i - 1 := by omega
              have hi_pos : 1 ≤ i := hi1
              unfold FPLayout.muAddr FPLayout.invDAddr FPLayout.muTriIdx FPLayout.invDBase
              rw [hk1', hk2']
              generalize hD : i * (i - 1) / 2 = D
              simp only [FP_L_MU, FP_L_W]
              omega
            · have htri := lay.muTriIdx_lt_pred (a := i) (b := b) (by omega) hb
              have htri2 : lay.muTriIdx i b + 1 ≤ (k - 1) * (k - 2) / 2 := by omega
              have h1 := Nat.mul_le_mul_right (8 * FP_L_MU) htri2
              rw [Nat.add_mul, one_mul] at h1
              simp only [FPLayout.muAddr, FPLayout.invDAddr, FPLayout.invDBase, FP_L_MU, FP_L_W] at h1 ⊢
              omega
          have hlo_mu : lay.muBase ≤ lay.muAddr i b + 8 * w := by simp only [FPLayout.muAddr]; omega
          rcases h with h|h|h
          · simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo_mu; omega
          · simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo_mu hhi_mu; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.dAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h hlo_mu; omega),
          hMU_i3 b hb]
      · simp only [hai, false_and, ite_false]
        rw [hmem_s_sf.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun w hw h => by
          have hhi_mu : lay.muAddr a b + 8 * w < lay.invDBase := by
            have htri := lay.muTriIdx_lt_pred (a := a) (b := b) (by omega) hb
            have htri2 : lay.muTriIdx a b + 1 ≤ (k - 1) * (k - 2) / 2 := by omega
            have h1 := Nat.mul_le_mul_right (8 * FP_L_MU) htri2
            rw [Nat.add_mul, one_mul] at h1
            simp only [FPLayout.muAddr, FPLayout.invDBase]
            omega
          have hlo_mu : lay.muBase ≤ lay.muAddr a b + 8 * w := by simp only [FPLayout.muAddr]; omega
          rcases h with h|h|h|h|h
          · simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo_mu; omega
          · simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo_mu; omega
          · simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h hlo_mu hhi_mu; omega
          · have h1 : (i + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ hi
            rw [Nat.add_mul, one_mul] at h1
            simp only [InRange, FPLayout.dAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h hlo_mu; omega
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
  rcases h with h | h
  · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inl (Or.inr (Or.inl h))))
  · rcases h with h|h|h|h|h|h
    · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inr (Or.inl h)))
    · exact fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inr (Or.inr h)))
    · right; right; right; right; right; right; right; right; right
      simp only [InRange, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega
    · right; right; right; right; right; right; right; right; right
      simp only [InRange, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega

private theorem swap_potential_step {d_num d_den : Nat} {s_rem : Nat} {phi phi' phiMin : ℚ}
    (hden : 0 < d_den) (hphiMin_pos : 0 < phiMin) (hphi'_pos : 0 < phi')
    (hdrop : (d_den : ℚ) * phi' < (d_num : ℚ) * phi)
    (hbnd : (d_num : ℚ) ^ (s_rem + 1) * phi < (d_den : ℚ) ^ (s_rem + 1) * phiMin) :
    (d_num : ℚ) ^ s_rem * phi' < (d_den : ℚ) ^ s_rem * phiMin := by
  have hdenQ : (0 : ℚ) < d_den := by exact_mod_cast hden
  by_cases hnum0 : d_num = 0
  · subst hnum0
    cases s_rem with
    | zero =>
      simp only [Nat.cast_zero, zero_mul] at hdrop
      nlinarith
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

private def stepsPhi (k i : Nat) (sw : Nat → Nat) : Nat :=
  (k - i) + (∑ j ∈ Finset.Ico 1 k, sw j) + (∑ j ∈ Finset.Ico 2 k, sw j)

private theorem sum_Ico_update_dec {a b i : Nat} (ha : a ≤ i) (hb : i < b) {f g : Nat → Nat}
    (hpos : 1 ≤ f i) :
    ∑ j ∈ Finset.Ico a b, (if j = i then f i - 1 else f j) * g j + g i =
      ∑ j ∈ Finset.Ico a b, f j * g j := by
  have hmem : i ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨ha, hb⟩
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase (Finset.Ico a b) (fun j => f j * g j) hmem]
  simp only [ite_true]
  have hrest : ∑ j ∈ (Finset.Ico a b).erase i, (if j = i then f i - 1 else f j) * g j =
      ∑ j ∈ (Finset.Ico a b).erase i, f j * g j :=
    Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hrest]
  have hmul : (f i - 1) * g i + g i = f i * g i := by
    calc (f i - 1) * g i + g i = (f i - 1 + 1) * g i := by rw [add_mul, one_mul]
      _ = f i * g i := by rw [Nat.sub_add_cancel hpos]
  omega

private theorem sum_Ico_update_dec1 {a b i : Nat} (ha : a ≤ i) (hb : i < b) {f : Nat → Nat}
    (hpos : 1 ≤ f i) :
    ∑ j ∈ Finset.Ico a b, (if j = i then f i - 1 else f j) + 1 =
      ∑ j ∈ Finset.Ico a b, f j := by
  have h := sum_Ico_update_dec ha hb (g := fun _ => 1) hpos
  simpa using h

private theorem sum_Ico_update_not_mem {a b i : Nat} (hnot : i < a) {f g : Nat → Nat} :
    ∑ j ∈ Finset.Ico a b, (if j = i then f i - 1 else f j) * g j =
      ∑ j ∈ Finset.Ico a b, f j * g j :=
  Finset.sum_congr rfl fun j hj => by
    have := (Finset.mem_Ico.mp hj).1; simp [show j ≠ i by omega]

private theorem sum_Ico_update_not_mem1 {a b i : Nat} (hnot : i < a) {f : Nat → Nat} :
    ∑ j ∈ Finset.Ico a b, (if j = i then f i - 1 else f j) =
      ∑ j ∈ Finset.Ico a b, f j := by
  have h := sum_Ico_update_not_mem (b := b) hnot (f := f) (g := fun _ => 1)
  simpa using h

private theorem cyPhi_pass {k i : Nat} {cached : Bool} {sw : Nat → Nat} (hi : i < k) :
    (if cached then cyCachedAt k i else cyFreshAt k i) + cyPassAt i + cyPhi k (i + 1) false sw =
      cyPhi k i cached sw := by
  have hPsplit : ∑ j ∈ Finset.Ico i k, cyPassAt j =
      cyPassAt i + ∑ j ∈ Finset.Ico (i + 1) k, cyPassAt j :=
    Finset.sum_eq_sum_Ico_succ_bot hi (cyPassAt)
  cases cached with
  | false =>
    have hFsplit : ∑ j ∈ Finset.Ico i k, cyFreshAt k j =
        cyFreshAt k i + ∑ j ∈ Finset.Ico (i + 1) k, cyFreshAt k j :=
      Finset.sum_eq_sum_Ico_succ_bot hi (cyFreshAt k)
    simp only [cyPhi, Bool.false_eq_true, ite_false, add_zero]
    rw [hFsplit, hPsplit]; omega
  | true =>
    simp only [cyPhi, ite_true, Bool.false_eq_true, ite_false, add_zero]
    rw [hPsplit]; omega

private theorem cyPhi_swap {k i : Nat} {cached : Bool} {sw : Nat → Nat}
    (hi1 : 1 ≤ i) (hi : i < k) (hpos : 1 ≤ sw i) :
    let sw' := fun j => if j = i then sw i - 1 else sw j
    let i' := if i = 1 then 1 else i - 1
    let cached' : Bool := decide (2 ≤ i)
    (if cached then cyCachedAt k i else cyFreshAt k i) + cySwapAt k i + cyPhi k i' cached' sw' =
      cyPhi k i cached sw := by
  intro sw' i' cached'
  have hF := sum_Ico_update_dec hi1 hi (f := sw)
    (g := fun j => cyFreshAt k j + cySwapCharge k j) hpos
  by_cases h1 : i = 1
  · subst h1
    have hC := sum_Ico_update_not_mem (a := 2) (b := k) (i := 1) (by omega)
      (f := sw) (g := fun j => cyCachedAt k (j - 1))
    have hi'_eq : i' = 1 := rfl
    have hc'_eq : cached' = false := by decide
    have hchg1 : cySwapCharge k 1 = cySwap1 k := by simp [cySwapCharge, cySwapAt]
    have hswat1 : cySwapAt k 1 = cySwap1 k := by simp [cySwapAt]
    cases cached with
    | false =>
      simp only [cyPhi, hi'_eq, hc'_eq, sw', Bool.false_eq_true, ite_false, add_zero]
      simp only [hchg1] at hF
      rw [← hF]
      simp only [hswat1]; omega
    | true =>
      have hsplit : ∑ j ∈ Finset.Ico 1 k, cyFreshAt k j =
          cyFreshAt k 1 + ∑ j ∈ Finset.Ico (1 + 1) k, cyFreshAt k j :=
        Finset.sum_eq_sum_Ico_succ_bot hi (cyFreshAt k)
      simp only [cyPhi, hi'_eq, hc'_eq, sw', ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [hsplit]
      simp only [hchg1] at hF
      rw [← hF]
      simp only [hswat1]; omega
  · have hi2 : 2 ≤ i := by omega
    have hC := sum_Ico_update_dec hi2 hi (f := sw) (g := fun j => cyCachedAt k (j - 1)) hpos
    have hi'_eq : i' = i - 1 := by simp [i', h1]
    have hc'_eq : cached' = true := by simp [cached', hi2]
    have hchg : cySwapCharge k i = cySwapCas k + cyPassAt (i - 1) := by
      simp [cySwapCharge, cySwapAt, show i ≠ 1 by omega, hi2]
    have hswat : cySwapAt k i = cySwapCas k := by
      simp [cySwapAt, show i ≠ 1 by omega]
    have hPsplit : ∑ j ∈ Finset.Ico (i - 1) k, cyPassAt j =
        cyPassAt (i - 1) + ∑ j ∈ Finset.Ico i k, cyPassAt j := by
      have h := Finset.sum_eq_sum_Ico_succ_bot (show i - 1 < k by omega) (cyPassAt)
      simpa [show i - 1 + 1 = i by omega] using h
    cases cached with
    | false =>
      simp only [cyPhi, hi'_eq, hc'_eq, sw', ite_true, Bool.false_eq_true, ite_false, add_zero]
      rw [show i - 1 + 1 = i by omega, hPsplit]
      simp only [hchg] at hF
      simp only [hswat]
      omega
    | true =>
      have hsplit : ∑ j ∈ Finset.Ico i k, cyFreshAt k j =
          cyFreshAt k i + ∑ j ∈ Finset.Ico (i + 1) k, cyFreshAt k j :=
        Finset.sum_eq_sum_Ico_succ_bot hi (cyFreshAt k)
      simp only [cyPhi, hi'_eq, hc'_eq, sw', ite_true]
      rw [show i - 1 + 1 = i by omega, hPsplit]
      simp only [hchg] at hF
      simp only [hswat]
      omega

private theorem stepsPhi_pass {k i : Nat} {sw : Nat → Nat} (hi : i < k) :
    stepsPhi k (i + 1) sw < stepsPhi k i sw := by
  unfold stepsPhi; omega

private theorem stepsPhi_swap {k i : Nat} {sw : Nat → Nat}
    (hi1 : 1 ≤ i) (hi : i < k) (hpos : 1 ≤ sw i) :
    let sw' := fun j => if j = i then sw i - 1 else sw j
    let i' := if i = 1 then 1 else i - 1
    stepsPhi k i' sw' < stepsPhi k i sw := by
  intro sw' i'
  have h1 := sum_Ico_update_dec1 hi1 hi (f := sw) hpos
  by_cases heq : i = 1
  · subst heq
    have h2 := sum_Ico_update_not_mem1 (a := 2) (b := k) (i := 1) (by omega) (f := sw)
    simp only [stepsPhi, i', sw', ite_true]; omega
  · have hi2 : 2 ≤ i := by omega
    have h2 := sum_Ico_update_dec1 hi2 hi (f := sw) hpos
    simp only [stepsPhi, i', sw', heq, ite_false]; omega

/-- Main LLL loop `fl_lp` (`983..1319`, plus Swap-Cascade cached re-entry at `1165`),
proved by strong induction on `stepsPhi k i sw` with exact per-index `bD(j)` weighted cycle potential `cyPhi`. -/
private theorem fl_lp_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (bDmin : Nat → ℚ)
    (hbDmin_pos : ∀ j, 1 ≤ j → j < k → 0 < bDmin j)
    (hbDmin : ∀ B' : Fin k → Fin k → Int, SameRowLat B' B0 → (Matrix.of B').det ≠ 0 →
      ∀ j, 1 ≤ j → j < k → bDmin j ≤ (bD (gramMat B') j : ℚ)) :
    ∀ (total i : Nat) (cached : Bool) (sw : Nat → Nat)
      (B : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      stepsPhi k i sw = total →
      1 ≤ i → i ≤ k →
      (cached = false → s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp)) →
      (cached = true → s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lovasz_chk) ∧
        ∃ hi_lt : i < k,
        (∀ l (hl : l < i), |gsMuQ B i l hi_lt (by omega)| ≤ 48469 / 96750) ∧
        (∀ t ≤ i, getS s (lay.rAddr t) FP_L_W = fpCholR B MU D i FP_P hi_lt t) ∧
        (∀ t < i, getS s (lay.muRowAddr t) FP_L_W = fpCholMU B MU D i FP_P hi_lt t)) →
      FPRegs lay s →
      rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase →
      rdW s (lay.sb + 64) = BitVec.ofNat 64 i →
      rdW s (lay.sb + 240) = BitVec.ofNat 64 p.delta_num →
      getS s (lay.slot 20) FP_L_W = 1 →
      SameRowLat B B0 →
      FPCholeskyInv B MU D i FP_P p.alpha →
      (∀ r (hr : r < k), gsSqQ B r hr ≤ p.M_sq_0) →
      (∀ r (hr : r < k), rowSqQ B r hr ≤ p.S1 ^ 2) →
      (∀ j, 1 ≤ j → j < k →
        (p.d_swap_num : ℚ) ^ sw j * (bD (gramMat B) j : ℚ) < (p.d_swap_den : ℚ) ^ sw j * bDmin j) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ a < i, getS s (lay.dAddr a) FP_L_W = D a) →
      (∀ a < i, getS s (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D a) →
      (∀ a b, a < i → b < a → 2 * getS s (lay.muAddr a b) FP_L_MU = MU a b) →
      ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (cyPhi k i cached sw + 2) (cyPhi k i cached sw + 2) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_done) ∧
        FPRegs lay sf ∧
        MemExcept s sf (FPLLPLoopMod lay) ∧
        SameRowLat Bf B0 ∧
        FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
        (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
        (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs64r := hhdr.toRead.word (show 8 < 32 by decide)
  have hs88w := hhdr.word (show 11 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := p.hN_lt; omega
  have hS1_nn : (0 : ℚ) ≤ p.S1 := by linarith [p.hS1_ge]
  have hS1_nnI : (0 : Int) ≤ (p.S1_nat : Int) := by exact_mod_cast (show 0 ≤ p.S1_nat by omega)
  intro total
  induction total using Nat.strong_induction_on with
  | ind total ih =>
    intro i cached sw B MU D s htot hi1 hik hpcF hpcT hregs h48 h64 h240 htone hlat inv hgs_le hrows hbD_bnd hB_mem hD_mem hinvD_mem hMU_mem
    by_cases hik_eq : i = k
    · -- Termination: i = k (must have cached = false) -> BGE taken -> lbl_fl_done (1319)
      have hcf : cached = false := by
        cases cached with
        | false => rfl
        | true => have := (hpcT rfl).2.1; omega
      have hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) := hpcF hcf
      subst hik_eq
      obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
        (idx := 558) (addr := lay.sb + 64) (by omega) hpc dec_558
        (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
        hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
      obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
        (idx := 559) (target := 841) (by omega) hpc1 dec_559
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8,
            bv64_bge_true_of_ge (i := i) (L := i) le_rfl hk_lt63, hpc1]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
          exact congrArg (s1.setPC) (pc_branch_fwd (idx := 559) (off := 1128) (target := 841) (by decide) (by omega)))
      have hm2_s : s2.mem = s.mem := hm2.trans hm1
      have hregs2 : FPRegs lay s2 :=
        FPRegs.of_sregs (fun r hr => by
          have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hr2 r).trans (hr1 r hne5)) hregs
      refine ⟨s2, B, MU, D, ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).mono (by omega) (by omega),
        hpc2, hregs2, MemExcept.of_mem_eq hm2_s _, hlat, inv, hgs_le, hrows,
        fun r c hr hc => by rw [getS_of_mem_eq hm2_s _ _]; exact hB_mem r c hr hc⟩
    · -- Loop body: i < k
      have hi : i < k := by omega
      have hsw_pos : 1 ≤ sw i := by
        by_contra h0
        have hsw0 : sw i = 0 := by omega
        have hlb := hbDmin B hlat inv.hdet i hi1 hi
        have hb := hbD_bnd i hi1 hi
        rw [hsw0, pow_zero, pow_zero, one_mul, one_mul] at hb
        linarith
      -- Factor both `cached = false` (FRESH) and `cached = true` (CACHED) into a single post-Lovasz junction!
      have hjunc : ∃ (s10 : State) (B1 : Fin k → Fin k → Int) (pre_cy : Nat),
          pre_cy = (if cached then cyCachedAt k i else cyFreshAt k i) ∧
          GuardedRunsLe regions s s10 pre_cy pre_cy ∧
          FPRegs lay s10 ∧
          MemExcept s s10 (FPLLPLoopMod lay) ∧
          rdW s10 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase ∧
          rdW s10 (lay.sb + 64) = BitVec.ofNat 64 i ∧
          rdW s10 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num ∧
          getS s10 (lay.slot 20) FP_L_W = 1 ∧
          SameRowLat B1 B0 ∧
          FPCholeskyInv B1 MU D i FP_P p.alpha ∧
          (∀ r (hr : r < k), gsSqQ B1 r hr ≤ p.M_sq_0) ∧
          (∀ r (hr : r < k), rowSqQ B1 r hr ≤ p.S1 ^ 2) ∧
          (∀ l (hl : l < i), |gsMuQ B1 i l hi (by omega)| ≤ 48469 / 96750) ∧
          (∀ m ≤ k, bD (gramMat B1) m = bD (gramMat B) m) ∧
          (∀ r c (hr : r < k) (hc : c < k), getS s10 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩) ∧
          (∀ a < i, getS s10 (lay.dAddr a) FP_L_W = D a) ∧
          (∀ a < i, getS s10 (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D a) ∧
          (∀ a b, a < i → b < a → 2 * getS s10 (lay.muAddr a b) FP_L_MU = MU a b) ∧
          (∀ t ≤ i, getS s10 (lay.rAddr t) FP_L_W = fpCholR B1 MU D i FP_P hi t) ∧
          (∀ t < i, getS s10 (lay.muRowAddr t) FP_L_W = fpCholMU B1 MU D i FP_P hi t) ∧
          ((s10.pc = BitVec.ofNat 64 (4096 + 4 * 779) ∧
              gsSqQ B1 i hi + (gsMuQ B1 i (i - 1) hi (by omega)) ^ 2 * gsSqQ B1 (i - 1) (by omega) <
                ((p.d_swap_num : ℚ) / (p.d_swap_den : ℚ)) * gsSqQ B1 (i - 1) (by omega)) ∨
           (s10.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_pass) ∧
              gsSqQ B1 (i - 1) (by omega) ≤ p.alpha * gsSqQ B1 i hi ∧
              |((fpCholR B1 MU D i FP_P hi i : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsSqQ B1 i hi| ≤
                95 * ((16579 / 5000 : ℚ) ^ i / (2 : ℚ) ^ FP_P) * gsSqQ B1 i hi ∧
              (∀ t (ht : t < i),
                |((fpCholMU B1 MU D i FP_P hi t : Int) : ℚ) / (2 : ℚ) ^ FP_P - gsMuQ B1 i t hi (by omega)| ≤
                  117 * ((16579 / 5000 : ℚ) ^ t / (2 : ℚ) ^ FP_P)))) := by
        cases cached with
        | true =>
          -- CACHED Swap-Cascade path: starts directly at 1165, runs ONLY `run_fl_lovasz_chk`!
          obtain ⟨hpc, _, hred, hR, hMUr⟩ := hpcT rfl
          have hred_w : ∀ l (hl : l < i), |gsMuQ B i l hi (by omega)| ≤ 251 / 500 :=
            fun l hl => le_trans (hred l hl) (by norm_num)
          obtain ⟨s10, r10, hregs10, hmem10, hR10, hMUr10, hbr⟩ :=
            run_fl_lovasz_chk lay p B MU D hi1 hi inv hrows hred_w hred hpc hregs h64 h240
              (hD_mem (i - 1) (by omega)) hR hMUr
          refine ⟨s10, B, cyLovChk, by unfold cyCachedAt; rfl,
            r10, hregs10, hmem10.mono fun _ h => fpLovMod_to_fpllpLoopMod lay (Or.inr (Or.inr h)),
            by rw [hmem10 (lay.sb + 48) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inl rfl)), h48],
            by rw [hmem10 (lay.sb + 64) (by omega) (not_fpLovPostCholMod_hdr lay (Or.inr rfl)), h64],
            by rw [hmem10 (lay.sb + 240) (by omega) (not_fpLovPostCholMod_240 lay), h240],
            by rw [hmem10.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovPostCholMod_tone lay ht), htone],
            hlat, inv, hgs_le, hrows, hred, fun _ _ => rfl,
            fun r c hr hc => by rw [hmem10.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovPostCholMod_bAddr lay hr hc ht), hB_mem r c hr hc],
            fun a ha => by rw [hmem10.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_dAddr lay), hD_mem a ha],
            fun a ha => by rw [hmem10.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovPostCholMod_invDAddr lay), hinvD_mem a ha],
            fun a b ha hb => by rw [hmem10.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpLovPostCholMod_muAddr lay), hMU_mem a b ha hb],
            hR10, hMUr10, hbr⟩
        | false =>
          -- FRESH path: 983..987 + Chol0 + ldtmp + FPSR + sttmp + Chol1 + LovaszChk
          have hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fl_lp) := hpcF rfl
          -- 983..987: BGE not taken; sb+88 := 0; JAL fp_chol_row(ret=988)
          obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
            (idx := 558) (addr := lay.sb + 64) (by omega) hpc dec_558
            (by rw [hregs.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
            hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
          obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s1)
            (idx := 559) (target := 560) (by omega) hpc1 dec_559
            rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by dsimp only [execInstrBr]; rw [hx5_1, h64, (hr1 .x8 (by decide)).trans hregs.hx8, bv64_bge_false_of_lt hi hk_lt63, hpc1, pc_add4]; rfl)
          obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_li_nat_ex (regions := regions) (idx := 560) (rd := .x5) (rd_nat := 0)
            (by omega) hpc2 dec_560 (by decide) (by decide) (by decide)
          obtain ⟨s4, r4, hpc4, hwr4, hfr4, hr4⟩ := step_sd_ex (regions := regions) (s := s3)
            (idx := 561) (addr := lay.sb + 88) (by omega) hpc3 dec_561
            (by rw [(hr3 .x21 (by decide)).trans ((hr2 .x21).trans ((hr1 .x21 (by decide)).trans hregs.hx21)),
              show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
            hs88w.1 hs88w.2.1 hs88w.2.2
          obtain ⟨s5, r5, hpc5, hm5, hx1_5, hr5⟩ := step_jal_ex (regions := regions) (s := s4)
            (idx := 562) (target := 447) (rd := .x1) (by omega) hpc4 dec_562
            (pc_jal_bwd (idx := 562) (off := 2096692) (target := 447) (by decide) (by decide) (by omega) (by omega)) (by decide)
          have hregs5 : FPRegs lay s5 :=
            FPRegs.of_sregs (fun r hr => by
              have hne : r ≠ .x5 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hr5 r hne.2).trans ((hr4 r).trans ((hr3 r hne.1).trans ((hr2 r).trans (hr1 r hne.1))))) hregs
          have hmem5_s : MemExcept s s5 (fun a => a = lay.sb + 88) :=
            ((MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _).trans (fun a halt hnot => hfr4 a halt hnot)).trans
              (MemExcept.of_mem_eq hm5 _)
          -- Unreduced Cholesky row (mode = 0)
          have hfit0 := p.chol_unred_fits hkN hi inv hrows
          obtain ⟨s6, r6, hpc6, hregs6, hmem6, _, hMUr6⟩ := run_fp_chol_row lay B MU D hi (mode := 0) (ret := 563)
            (Or.inl rfl) (by omega) hS1_nnI (p.entry_abs_le hrows) (p.gram_sum_fit_k hkN) (p.gram_shift_fit_k hkN)
            hfit0.2.1 hfit0.2.2.1 hfit0.2.2.2.2.1 hpc5 hx1_5 hregs5
            (by rw [hmem5_s (lay.sb + 48) (by omega) (by omega), h48])
            (by rw [hmem5_s (lay.sb + 64) (by omega) (by omega), h64])
            (by rw [rdW_of_mem_eq hm5 _, hwr4, hx5_3])
            (fun r c hr hc => by rw [hmem5_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => by have := lay.bAddr_lt_sb hr hc ht; omega)]; exact hB_mem r c hr hc)
            (fun a ha => by rw [hmem5_s.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => by simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hinvD_mem a ha)
            (fun a b ha hb => by rw [hmem5_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => by simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega)]; exact hMU_mem a b ha hb)
          have hmem6_s : MemExcept s s6 (FPLovMod lay) :=
            (hmem5_s.mono fun _ h => Or.inl h).trans (hmem6.mono fun _ h => Or.inr (Or.inl h))
          -- fl_ldtmp (988..1007 -> 1008)
          obtain ⟨s7, r7, hpc7, hregs7, hmem7, hbtmp7⟩ := run_fl_ldtmp lay p B hi hpc6 hregs6
            (by rw [hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h64])
            (fun r c hr hc => by rw [hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht)]; exact hB_mem r c hr hc)
          -- fl_sr (1008..1141 -> 1142)
          obtain ⟨s8, B1, r8, hpc8, hregs8, hmem8, hlat1, hdet1, hpref1, htail1, hbD1, hred1, hbtmp8⟩ :=
            run_fl_sr lay p B MU D (fpCholMU B MU D i FP_P hi) hi1 hi inv hrows
              (fun l hl => (hfit0.2.2.2.2.2 l hl).2) hpc7 hregs7
              (by rw [hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                      hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h64])
              (by rw [hmem7.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [InRange, FPLayout.slot, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                      hmem6_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone])
              (fun r c hr hc => by
                rw [hmem7.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht h => by
                  have hlt_sb := lay.bAddr_lt_sb hr hc ht
                  rcases h with h|h
                  · omega
                  · simp only [InRange, FPLayout.btmpBase, FPLayout.tb] at h; omega),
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
          have hred1_w : ∀ l (hl : l < i), |gsMuQ B1 i l hi (by omega)| ≤ 251 / 500 :=
            fun l hl => le_trans (hred1 l hl) (by norm_num)
          -- Properties of B1 after size-reduction of row i
          have hdet1_nz : (Matrix.of B1).det ≠ 0 := by rw [hdet1]; exact inv.hdet
          have hlat1_B0 : SameRowLat B1 B0 := sameRowLat_trans hlat1 hlat
          have hinv1 : FPCholeskyInv B1 MU D i FP_P p.alpha :=
            fpCholeskyInv_of_prefix_eq inv le_rfl hdet1_nz hpref1
          have hgs1_eq : ∀ r (hr : r < k), gsSqQ B1 r hr = gsSqQ B r hr := fun r hr => by
            rw [gsSqQ_eq_bD_div B1 hdet1_nz hr, gsSqQ_eq_bD_div B inv.hdet hr, hbD1 (r + 1) (by omega), hbD1 r (by omega)]
          have hgs1_le : ∀ r (hr : r < k), gsSqQ B1 r hr ≤ p.M_sq_0 := fun r hr => by
            rw [hgs1_eq r hr]; exact hgs_le r hr
          have hphi1_eq : lllPhi (gramMat B1) = lllPhi (gramMat B) :=
            Finset.prod_congr rfl fun m hm => hbD1 m (by have := (Finset.mem_Ico.mp hm).2; omega)
          have hrows1 : ∀ r (hr : r < k), rowSqQ B1 r hr ≤ p.S1 ^ 2 := by
            intro r hr
            by_cases hri : r = i
            · subst hri
              have h1 := rowSqQ_reduced_le B1 hdet1_nz hr p.hM_pos.le hgs1_le hred1_w
              have h2 : (1 + (r : ℚ) * (251 / 500 : ℚ) ^ 2) * p.M_sq_0 ≤
                  (1 + ((FP_N - 1 : Nat) : ℚ) * (251 / 500 : ℚ) ^ 2) * p.M_sq_0 := by
                have hr_le : (r : ℚ) ≤ ((FP_N - 1 : Nat) : ℚ) := Nat.cast_le.mpr (by omega)
                have hsq : (0 : ℚ) ≤ (251 / 500 : ℚ) ^ 2 := by norm_num
                have hmul : (r : ℚ) * (251 / 500 : ℚ) ^ 2 ≤ ((FP_N - 1 : Nat) : ℚ) * (251 / 500 : ℚ) ^ 2 :=
                  mul_le_mul_of_nonneg_right hr_le hsq
                have hcoef : (1 : ℚ) + (r : ℚ) * (251 / 500 : ℚ) ^ 2 ≤ (1 : ℚ) + ((FP_N - 1 : Nat) : ℚ) * (251 / 500 : ℚ) ^ 2 :=
                  add_le_add (le_refl (1 : ℚ)) hmul
                exact mul_le_mul_of_nonneg_right hcoef p.hM_pos.le
              exact (h1.trans h2).trans p.hM_S1
            · unfold rowSqQ gramMat; simp only [Matrix.of_apply]
              have hrow_eq : B1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
                by_cases hlt : r < i
                · exact hpref1 r hlt
                · exact htail1 r (by omega) hr
              have hsum_eq : ∑ c : Fin k, B1 ⟨r, hr⟩ c * B1 ⟨r, hr⟩ c = ∑ c : Fin k, B ⟨r, hr⟩ c * B ⟨r, hr⟩ c :=
                Finset.sum_congr rfl fun c _ => by rw [congrFun hrow_eq c]
              rw [hsum_eq]; exact hrows r hr
          have hB1_fit_B : ∀ c : Fin k, -(2 ^ (64 * FP_L_B - 1) : Int) ≤ B1 ⟨i, hi⟩ c ∧ B1 ⟨i, hi⟩ c < 2 ^ (64 * FP_L_B - 1) := by
            intro c
            have h1 := p.entry_abs_le hrows1 ⟨i, hi⟩ c
            have h2 : |B1 ⟨i, hi⟩ c| < 2 ^ (64 * FP_L_B - 1) := lt_of_le_of_lt h1 p.hS1_fit_B
            exact ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2⟩
          -- fl_sttmp (1142..1161 -> 1162)
          obtain ⟨s9, r9, hpc9, hregs9, hmem9, hBi9⟩ := run_fl_sttmp lay p (B1 ⟨i, hi⟩) hi hB1_fit_B hpc8 hregs8
            (by rw [hmem8 (lay.sb + 64) (by omega) (not_fpSRMod_hdr lay (Or.inr (Or.inl rfl))),
                    hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
                    hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h64])
            hbtmp8
          have hmem8_6 : MemExcept s6 s8 (FPLLPLoopMod lay) :=
            (hmem7.mono fun a h => by
              rcases h with rfl | h
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
              · right; right; right; right; right; right; right; right; right
                simp only [InRange, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega).trans
              (hmem8.mono fun _ h => fpllpLoopMod_of_srMod lay h)
          have hmem9_s : MemExcept s s9 (FPLLPLoopMod lay) :=
            ((hmem6_s.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h).trans hmem8_6).trans
              (hmem9.mono fun a h => by
                rcases h with rfl | h
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
                · right; right; right; right; right; right; right; right; left
                  have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
                  simp only [InRange] at h ⊢; omega)
          have hB1_mem9 : ∀ r c (hr : r < k) (hc : c < k), getS s9 (lay.bAddr r c) FP_L_B = B1 ⟨r, hr⟩ ⟨c, hc⟩ := by
            intro r c hr hc
            by_cases hri : r = i
            · subst hri; exact hBi9 c hc
            · have hne_row : ∀ t < FP_L_B, ¬(lay.bAddr r c + 8 * t = lay.sb + 232 ∨
                  InRange (lay.bAddr r c + 8 * t) (lay.bBase + i * lay.bStride) (lay.bBase + (i + 1) * lay.bStride)) := by
                intro t ht h
                have hlt_sb := lay.bAddr_lt_sb hr hc ht
                rcases h with h | h
                · omega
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
                    have hlt_sb := lay.bAddr_lt_sb hr hc ht
                    rcases h with h|h
                    · omega
                    · simp only [InRange, FPLayout.btmpBase, FPLayout.tb] at h; omega),
                  hmem6_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht),
                  hB_mem r c hr hc]
              have hrow_eq : B1 ⟨r, hr⟩ = B ⟨r, hr⟩ := by
                by_cases hlt : r < i; · exact hpref1 r hlt
                · exact htail1 r (by omega) hr
              exact (congrFun hrow_eq ⟨c, hc⟩).symm
          have h48_9 : rdW s9 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
            rw [hmem9_s (lay.sb + 48) (by omega) (not_fpllpLoopMod_hdr lay (Or.inr (Or.inl rfl))), h48]
          have h64_9 : rdW s9 (lay.sb + 64) = BitVec.ofNat 64 i := by
            rw [hmem9 (lay.sb + 64) (by omega) (by have := lay.bBase_end_le_sb; have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi; simp only [InRange]; omega),
                hmem8 (lay.sb + 64) (by omega) (not_fpSRMod_hdr lay (Or.inr (Or.inl rfl))),
                hmem7 (lay.sb + 64) (by omega) (by simp only [InRange, FPLayout.btmpBase, FPLayout.tb]; omega),
                hmem6_s (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h64]
          have htone_9 : getS s9 (lay.slot 20) FP_L_W = 1 := by
            rw [hmem9_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpllpLoopMod_tone lay ht), htone]
          have hD_mem9 : ∀ a < i, getS s9 (lay.dAddr a) FP_L_W = D a := fun a ha => by
            have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.dAddr a := by
              have hle_sb := lay.bBase_end_le_sb
              have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
              simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega
            rw [hmem9.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
                  rcases h with h|h
                  · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
                  · simp only [InRange] at h; omega),
                hmem8.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpSRMod_dAddr lay (by omega) ht),
                hmem7.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
                  rcases h with h|h
                  · simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
                  · have h1 : (a + 1) * (8 * FP_L_W) ≤ k * (8 * FP_L_W) :=
                      Nat.mul_le_mul_right (8 * FP_L_W) (by omega)
                    rw [Nat.add_mul, one_mul] at h1
                    simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h
                    omega),
                hmem6_s.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpLovMod_dAddr lay (by omega) ht),
                hD_mem a ha]
          have hinvD_mem9 : ∀ a < i, getS s9 (lay.invDAddr a) FP_L_W = (2 : Int) ^ (FP_P + 448) / D a := fun a ha => by
            have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.invDAddr a := by
              have hle_sb := lay.bBase_end_le_sb
              have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
              simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega
            rw [hmem9.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
                  rcases h with h|h
                  · simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
                  · simp only [InRange] at h; omega),
                hmem8.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpSRMod_invDAddr lay),
                hmem7.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ h => by
                  rcases h with h|h
                  · simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
                  · simp only [InRange, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega),
                hmem6_s.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovMod_invDAddr lay),
                hinvD_mem a ha]
          have hMU_mem9 : ∀ a b, a < i → b < a → 2 * getS s9 (lay.muAddr a b) FP_L_MU = MU a b := fun a b ha hb => by
            have hhi_b : lay.bBase + (i + 1) * lay.bStride ≤ lay.muAddr a b := by
              have hle_sb := lay.bBase_end_le_sb
              have h1 : (i + 1) * lay.bStride ≤ k * lay.bStride := Nat.mul_le_mul_right _ hi
              simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega
            rw [hmem9.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ h => by
                  rcases h with h|h
                  · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
                  · simp only [InRange] at h; omega),
                hmem8.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpSRMod_muAddr lay),
                hmem7.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ h => by
                  rcases h with h|h
                  · simp only [FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega
                  · simp only [InRange, FPLayout.muAddr, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase] at h; omega),
                hmem6_s.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpLovMod_muAddr lay),
                hMU_mem a b ha hb]
          have h240_9 : rdW s9 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
            rw [hmem9_s (lay.sb + 240) (by omega) (not_fpllpLoopMod_240 lay), h240]
          obtain ⟨s10, r10, hregs10, hmem10, hR10, hMUr10, hbr⟩ :=
            run_fl_lovasz lay p B1 MU D hi1 hi hinv1 hrows1 hred1_w hred1 hpc9 hregs9 h48_9 h64_9 h240_9
              hB1_mem9 hD_mem9 hinvD_mem9 hMU_mem9
          have hmem10_s : MemExcept s s10 (FPLLPLoopMod lay) :=
            hmem9_s.trans (hmem10.mono fun _ h => fpLovMod_to_fpllpLoopMod lay h)
          have hr_pre := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6
          have hr_mid := (((hr_pre.thenDo r7).thenDo r8).thenDo r9).thenDo r10
          let pre_cy : Nat := 5 + cyFPCholAt k 0 i + cyFPLdtmp k + cyFPSRAt k i + cyFPSttmp k + cyLovAt k i
          refine ⟨s10, B1, pre_cy, by dsimp only [pre_cy]; unfold cyFreshAt; rfl,
            hr_mid.mono (by dsimp only [pre_cy]; omega) (by dsimp only [pre_cy]; omega),
            hregs10, hmem10_s,
            by rw [hmem10 (lay.sb + 48) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inl rfl))), h48_9],
            by rw [hmem10 (lay.sb + 64) (by omega) (not_fpLovMod_hdr lay (Or.inr (Or.inr (Or.inl rfl)))), h64_9],
            by rw [hmem10 (lay.sb + 240) (by omega) (not_fpLovMod_240 lay), h240_9],
            by rw [hmem10.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun t ht => not_fpLovMod_tone lay ht), htone_9],
            hlat1_B0, hinv1, hgs1_le, hrows1, hred1, hbD1,
            fun r c hr hc => by rw [hmem10.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => not_fpLovMod_bAddr lay hr hc ht), hB1_mem9 r c hr hc],
            fun a ha => by rw [hmem10.getS_eq (lay.dAddr_ok (by omega)).lt_pow64 (fun t ht => not_fpLovMod_dAddr lay (by omega) ht), hD_mem9 a ha],
            fun a ha => by rw [hmem10.getS_eq (lay.invDAddr_ok (by omega)).lt_pow64 (fun _ _ => not_fpLovMod_invDAddr lay), hinvD_mem9 a ha],
            fun a b ha hb => by rw [hmem10.getS_eq (lay.muAddr_ok (by omega) hb).lt_pow64 (fun _ _ => not_fpLovMod_muAddr lay), hMU_mem9 a b ha hb],
            hR10, hMUr10, hbr⟩
      obtain ⟨s10, B1, pre_cy, hpre_eq, hr_mid, hregs10, hmem10_s,
        h48_10, h64_10, h240_10, htone_10, hlat1_B0, hinv1, hgs1_le, hrows1, hred1, hbD1_eq,
        hB1_mem10, hD_mem10, hinvD_mem10, hMU_mem10, hR10, hMUr10, hbr⟩ := hjunc
      have hred1_w_out : ∀ l (hl : l < i), |gsMuQ B1 i l hi (by omega)| ≤ 251 / 500 :=
        fun l hl => le_trans (hred1 l hl) (by norm_num)
      rcases hbr with ⟨hpc_sw, hsw_cond⟩ | ⟨hpc_pa, hlov_i, hR_err, hMUr_err⟩
      · -- SWAP branch -> run_fl_swap -> ih with (sw' = update sw i (sw i - 1), cached' = decide (2 ≤ i))
        obtain ⟨s11, D2, r11, hpc11F, hpc11T, hregs11, hmem11, hi2_1, hi2_lt, h64_11, htone_11, hlat2, hinv2,
          hrows2, hbD_drop, hB2_mem, hD2_mem, hinvD2_mem, hMU2_mem⟩ :=
          run_fl_swap lay p B1 MU D hi1 hi hinv1 hrows1 hred1 hsw_cond hpc_sw hregs10 h48_10 h64_10 htone_10
            hB1_mem10 hD_mem10 hinvD_mem10 hMU_mem10 hR10 hMUr10
        let B2 := rowSwap B1 ⟨i - 1, by omega⟩ ⟨i, hi⟩
        let i2 := if i = 1 then 1 else i - 1
        let c2 : Bool := decide (2 ≤ i)
        let sw2 : Nat → Nat := fun j => if j = i then sw i - 1 else sw j
        have hgs2_le : ∀ r (hr : r < k), gsSqQ B2 r hr ≤ p.M_sq_0 := fun r hr => by
          have h1 := (fp_swap_decreases_phi_and_preserves_max B1 hinv1.hdet hi1 hi p.hd_swap_den_pos p.hd_swap_lt.le hsw_cond).2 r hr
          exact h1.trans (max_le (hgs1_le (i - 1) (by omega)) (hgs1_le r hr))
        have hbD2_bnd : ∀ j, 1 ≤ j → j < k →
            (p.d_swap_num : ℚ) ^ sw2 j * (bD (gramMat B2) j : ℚ) < (p.d_swap_den : ℚ) ^ sw2 j * bDmin j := by
          intro j hj1 hjk
          dsimp only [sw2]
          by_cases hji : j = i
          · subst hji; simp only [ite_true]
            have hbD_drop_q : (p.d_swap_den : ℚ) * (bD (gramMat B2) j : ℚ) < (p.d_swap_num : ℚ) * (bD (gramMat B1) j : ℚ) := by
              exact_mod_cast hbD_drop
            have hbD1_bound : (p.d_swap_num : ℚ) ^ (sw j - 1 + 1) * (bD (gramMat B1) j : ℚ) <
                (p.d_swap_den : ℚ) ^ (sw j - 1 + 1) * bDmin j := by
              rw [Nat.sub_add_cancel hsw_pos, hbD1_eq j (by omega)]; exact hbD_bnd j hj1 hjk
            exact swap_potential_step p.hd_swap_den_pos (hbDmin_pos j hj1 hjk)
              (by exact_mod_cast bD_gram_pos B2 hinv2.hdet (by omega)) hbD_drop_q hbD1_bound
          · simp only [hji, ite_false]
            have hne_eq : bD (gramMat B2) j = bD (gramMat B1) j := bD_rowSwap_adj_ne B1 hi1 hi (by omega) hji
            rw [hne_eq, hbD1_eq j (by omega)]
            exact hbD_bnd j hj1 hjk
        have h48_11 : rdW s11 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
          rw [hmem11 (lay.sb + 48) (by omega) (not_fpllpLoopMod_hdr lay (Or.inr (Or.inl rfl))), h48_10]
        have h240_11 : rdW s11 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
          rw [hmem11 (lay.sb + 240) (by omega) (not_fpllpLoopMod_240 lay), h240_10]
        have htot2 : stepsPhi k i2 sw2 < total := htot ▸ stepsPhi_swap hi1 hi hsw_pos
        have hcy_sw : (if cached then cyCachedAt k i else cyFreshAt k i) + cySwapAt k i + cyPhi k i2 c2 sw2 = cyPhi k i cached sw :=
          cyPhi_swap hi1 hi hsw_pos
        obtain ⟨sf, Bf, MUf, Df, rf, hpcf, hregsf, hmemf, hlatf, hinvf, hgsf_le, hrowsf, hBf⟩ :=
          ih (stepsPhi k i2 sw2) htot2 i2 c2 sw2 B2 MU D2 s11 rfl hi2_1 (by omega)
            hpc11F (fun hc => let ⟨h1, h2, h3, h4⟩ := hpc11T hc; ⟨h1, hi2_lt, h2, h3, h4⟩)
            hregs11 h48_11 h64_11 h240_11 htone_11
            (sameRowLat_trans hlat2 hlat1_B0) hinv2 hgs2_le hrows2 hbD2_bnd hB2_mem hD2_mem hinvD2_mem hMU2_mem
        refine ⟨sf, Bf, MUf, Df, ((hr_mid.thenDo r11).thenDo rf).mono (by omega) (by omega),
          hpcf, hregsf, (hmem10_s.trans hmem11).trans hmemf, hlatf, hinvf, hgsf_le, hrowsf, hBf⟩
      · -- PASS branch -> run_fl_pass -> ih with (sw, i + 1, cached' = false)
        obtain ⟨s11, r11, hpc11, hregs11, hmem11, h64_11, htone_11, hinv2, hB2_mem, hD2_mem, hinvD2_mem, hMU2_mem⟩ :=
          run_fl_pass lay p B1 MU D (fpCholR B1 MU D i FP_P hi i) (fpCholMU B1 MU D i FP_P hi)
            hi1 hi hinv1 hrows1 hred1_w_out hlov_i hR_err hMUr_err hpc_pa hregs10 h48_10 h64_10 htone_10
            hB1_mem10 hD_mem10 hinvD_mem10 hMU_mem10 (hR10 i le_rfl) hMUr10
        have h48_11 : rdW s11 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
          rw [hmem11 (lay.sb + 48) (by omega) (not_fpllpLoopMod_hdr lay (Or.inr (Or.inl rfl))), h48_10]
        have h240_11 : rdW s11 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
          rw [hmem11 (lay.sb + 240) (by omega) (not_fpllpLoopMod_240 lay), h240_10]
        have hbD_pass : ∀ j, 1 ≤ j → j < k →
            (p.d_swap_num : ℚ) ^ sw j * (bD (gramMat B1) j : ℚ) < (p.d_swap_den : ℚ) ^ sw j * bDmin j := by
          intro j hj1 hjk; rw [hbD1_eq j (by omega)]; exact hbD_bnd j hj1 hjk
        have htot2 : stepsPhi k (i + 1) sw < total := htot ▸ stepsPhi_pass hi
        have hcy_pa : (if cached then cyCachedAt k i else cyFreshAt k i) + cyPassAt i + cyPhi k (i + 1) false sw = cyPhi k i cached sw :=
          cyPhi_pass hi
        by_cases hlast : i + 1 = k
        · -- Final row: MU row `i` overlaps the dead tail of the invD region, so skip the
          -- recursive call and run the loop-exit test directly (it does not read invD).
          have h64k : rdW s11 (lay.sb + 64) = BitVec.ofNat 64 k := by rw [h64_11, hlast]
          obtain ⟨t1, rt1, hpct1, hmt1, hx5_t1, hrt1⟩ := step_ld_ex (regions := regions) (s := s11)
            (idx := 558) (addr := lay.sb + 64) (by omega) hpc11 dec_558
            (by rw [hregs11.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
            hs64r.1 hs64r.2.1 hs64r.2.2 (by decide)
          obtain ⟨t2, rt2, hpct2, hmt2, hrt2⟩ := step_br_ex (regions := regions) (s := t1)
            (idx := 559) (target := 841) (by omega) hpct1 dec_559
            rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
            (by
              dsimp only [execInstrBr]
              rw [hx5_t1, h64k, (hrt1 .x8 (by decide)).trans hregs11.hx8,
                bv64_bge_true_of_ge (i := k) (L := k) le_rfl hk_lt63, hpct1]
              simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
              exact congrArg (t1.setPC) (pc_branch_fwd (idx := 559) (off := 1128) (target := 841) (by decide) (by omega)))
          have hmt2_s : t2.mem = s11.mem := hmt2.trans hmt1
          have hregst2 : FPRegs lay t2 :=
            FPRegs.of_sregs (fun r hr => by
              have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hrt2 r).trans (hrt1 r hne5)) hregs11
          let MU' : Nat → Nat → Int := fun a b =>
            if a = i ∧ b < i then 2 * (fpCholMU B1 MU D i FP_P hi b / 2) else MU a b
          let D' : Nat → Int := fun a => if a = i then fpCholR B1 MU D i FP_P hi i else D a
          have hinv2k : FPCholeskyInv B1 MU' D' k FP_P p.alpha := by
            have h := hinv2
            rw [hlast] at h
            simpa [MU', D'] using h
          have hcy_le : cyPassAt i + 2 ≤ cyPhi k i cached sw + 2 := by
            rw [← hcy_pa]; omega
          refine ⟨t2, B1, MU', D', ((hr_mid.thenDo r11).thenDo
              ((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2))).mono (by omega) (by omega),
            hpct2, hregst2, (hmem10_s.trans hmem11).trans (MemExcept.of_mem_eq hmt2_s _),
            hlat1_B0, hinv2k, hgs1_le, hrows1,
            fun r c hr hc => by rw [getS_of_mem_eq hmt2_s _ _]; exact hB2_mem r c hr hc⟩
        · have hltk : i + 1 < k := by omega
          have hinvD2_mem' := hinvD2_mem hltk
          obtain ⟨sf, Bf, MUf, Df, rf, hpcf, hregsf, hmemf, hlatf, hinvf, hgsf_le, hrowsf, hBf⟩ :=
            ih (stepsPhi k (i + 1) sw) htot2 (i + 1) false sw B1 _ _ s11 rfl (by omega) (by omega)
              (fun _ => hpc11) (fun hc => absurd hc (by decide))
              hregs11 h48_11 h64_11 h240_11 htone_11
              hlat1_B0 hinv2 hgs1_le hrows1 hbD_pass hB2_mem hD2_mem hinvD2_mem' hMU2_mem
          refine ⟨sf, Bf, MUf, Df, ((hr_mid.thenDo r11).thenDo rf).mono (by omega) (by omega),
            hpcf, hregsf, (hmem10_s.trans hmem11).trans hmemf, hlatf, hinvf, hgsf_le, hrowsf, hBf⟩

/-- Full verified `fplll_run` (`967..1320`): initializes `D[0]`, `invD[0]`, & `i = 1`, runs `fl_lp`, returns `p.alpha`-LLL reduced `Bf`. -/
theorem run_fplll_run {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (bDmin : Nat → ℚ)
    (hbDmin_pos : ∀ j, 1 ≤ j → j < k → 0 < bDmin j)
    (hbDmin : ∀ B' : Fin k → Fin k → Int, SameRowLat B' B0 → (Matrix.of B').det ≠ 0 →
      ∀ j, 1 ≤ j → j < k → bDmin j ≤ (bD (gramMat B') j : ℚ))
    {s : State} {sw : Nat → Nat} {ret : Nat} (hk2 : 2 ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hgs0_le : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ p.M_sq_0)
    (hrows0_S1 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p.S1 ^ 2)
    (hbD0 : ∀ j, 1 ≤ j → j < k →
      (p.d_swap_num : ℚ) ^ sw j * (bD (gramMat B0) j : ℚ) < (p.d_swap_den : ℚ) ^ sw j * bDmin j)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fplll_run))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : FPRegs lay s)
    (h48 : rdW s (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase)
    (h240 : rdW s (lay.sb + 240) = BitVec.ofNat 64 p.delta_num)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB_mem : ∀ r c (hr : r < k) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r, hr⟩ ⟨c, hc⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (cyFPLLLAt k sw) (cyFPLLLAt k sw) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      FPRegs lay sf ∧
      MemExcept s sf (FPLLLRunMod lay) ∧
      SameRowLat Bf B0 ∧
      FPCholeskyInv Bf MUf Df k FP_P p.alpha ∧
      (∀ r (hr : r < k), gsSqQ Bf r hr ≤ p.M_sq_0) ∧
      (∀ r (hr : r < k), rowSqQ Bf r hr ≤ p.S1 ^ 2) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = Bf ⟨r, hr⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs0w := hhdr.word (show 0 < 32 by decide)
  have hs0r := hhdr.toRead.word (show 0 < 32 by decide)
  have hs64w := hhdr.word (show 8 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p.hP_lt_W; omega
  have hPW_lt_W : FP_P_WORDS < FP_L_W := p.hP_lt_W
  -- 967..970: SD x1, 0(x21); fp_gram_dot(0, 0)
  obtain ⟨s1, r1, hpc1, hwr1, hfr1, hr1⟩ := step_sd_ex (regions := regions) (s := s)
    (idx := 543) (addr := lay.sb + 0) (by omega) hpc dec_543
    (by rw [hregs.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0w.1 hs0w.2.1 hs0w.2.2
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_li_nat_ex (idx := 544) (rd := .x10) (rd_nat := 0)
    (by omega) hpc1 dec_544 (by decide) (by decide) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_li_nat_ex (idx := 545) (rd := .x11) (rd_nat := 0)
    (by omega) hpc2 dec_545 (by decide) (by decide) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ := step_jal_ex (regions := regions) (s := s3)
    (idx := 546) (target := 416) (rd := .x1) (by omega) hpc3 dec_546
    (pc_jal_bwd (idx := 546) (off := 2096632) (target := 416) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hregs4 : FPRegs lay s4 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r hne.2.2).trans ((hr3 r hne.2.1).trans ((hr2 r hne.1).trans (hr1 r)))) hregs
  have hmem4_s : MemExcept s s4 (fun a => a = lay.sb + 0) := by
    have h1 : MemExcept s s1 (fun a => a = lay.sb + 0) := fun a halt hnot => hfr1 a halt hnot
    exact h1.trans (MemExcept.of_mem_eq (hm4.trans (hm3.trans hm2)) _)
  have h0_4 : rdW s4 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [rdW_of_mem_eq (hm4.trans (hm3.trans hm2)) _, hwr1, hra]
  obtain ⟨s5, r5, hpc5, hregs5, hmem5, hgram5⟩ := run_fp_gram_dot lay B0 (ra := 0) (rb := 0) (ret := 547)
    (by omega) (by omega) (by omega) (by exact_mod_cast (show 0 ≤ p.S1_nat by omega))
    (p.entry_abs_le hrows0_S1) (p.gram_sum_fit_k hkN) hpc4 hx1_4
    ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))
    ((hr4 .x11 (by decide)).trans hx11_3) hregs4
    (fun r c hr hc => by rw [hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun t ht => by have := lay.bAddr_lt_sb hr hc ht; omega)]; exact hB_mem r c hr hc)
  -- 971..973: bi_zero(dAddr 0, FP_P_WORDS)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_addi_nat_ex (idx := 547) (rd := .x10) (off := 0)
    (by omega) hpc5 dec_547 hregs5.hx23 (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_li_nat_ex (idx := 548) (rd := .x11) (rd_nat := FP_P_WORDS)
    (by omega) hpc6 dec_548 (by decide) (by decide) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
    (idx := 549) (target := 5) (rd := .x1) (by omega) hpc7 dec_549
    (pc_jal_bwd (idx := 549) (off := 2094976) (target := 5) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hd0_ok := lay.dAddr_ok (by omega : 0 < k)
  have hd0_lo_ok : BufOk regions (lay.dAddr 0) FP_P_WORDS true := by
    simpa using hd0_ok.sub (off := 0) (n := FP_P_WORDS) (by omega)
  have hregs8 : FPRegs lay s8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 r hne.2.2).trans ((hr7 r hne.2.1).trans (hr6 r hne.1))) hregs5
  obtain ⟨s9, r9, hpc9, hreg9, hmem9, hzero9⟩ := run_bi_zero (regions := regions) (s := s8)
    (dst := lay.dAddr 0) (L := FP_P_WORDS) (ret := 550) hd0_lo_ok (by have := p.hW_lt; omega) (by omega) hpc8 hx1_8
    (((hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans hx10_6)).trans (by simp [FPLayout.dAddr]))
    ((hr8 .x11 (by decide)).trans hx11_7)
  have hregs9 : FPRegs lay s9 := FPRegs.of_leaf hreg9 hregs8
  have hm8_5 : s8.mem = s5.mem := hm8.trans (hm7.trans hm6)
  -- 974..980: bi_copy(dAddr 0 + 8*FP_P_WORDS, slot 15, FP_L_W - FP_P_WORDS)
  obtain ⟨a1, ra1, hpca1, hma1, hx5_a1, hra1⟩ := step_li_nat_ex (idx := 550) (rd := .x5) (rd_nat := 8 * FP_P_WORDS)
    (by omega) hpc9 dec_550 (by decide) (by decide) (by decide)
  obtain ⟨a2, ra2, hpca2, hma2, hx10_a2, hra2⟩ := step_add_nat_ex (idx := 551) (rd := .x10)
    (by omega) hpca1 dec_551 ((hra1 .x23 (by decide)).trans hregs9.hx23) hx5_a1 (by decide)
  obtain ⟨a3, ra3, hpca3, hma3, hx11_a3, hra3⟩ := step_li_nat_ex (idx := 552) (rd := .x11) (rd_nat := 15)
    (by omega) hpca2 dec_552 (by decide) (by decide) (by decide)
  obtain ⟨a4, ra4, hpca4, hma4, hx11_a4, hra4⟩ := step_mul_nat_ex (idx := 553) (rd := .x11)
    (by omega) hpca3 dec_553 hx11_a3
    ((hra3 .x18 (by decide)).trans ((hra2 .x18 (by decide)).trans ((hra1 .x18 (by decide)).trans hregs9.hx18))) (by decide)
  obtain ⟨a5, ra5, hpca5, hma5, hx11_a5, hra5⟩ := step_add_nat_ex (idx := 554) (rd := .x11)
    (by omega) hpca4 dec_554
    ((hra4 .x22 (by decide)).trans ((hra3 .x22 (by decide)).trans ((hra2 .x22 (by decide)).trans ((hra1 .x22 (by decide)).trans hregs9.hx22)))) hx11_a4 (by decide)
  obtain ⟨a6, ra6, hpca6, hma6, hx12_a6, hra6⟩ := step_li_nat_ex (idx := 555) (rd := .x12) (rd_nat := FP_L_W - FP_P_WORDS)
    (by omega) hpca5 dec_555 (by decide) (by decide) (by decide)
  obtain ⟨a7, ra7, hpca7, hma7, hx1_a7, hra7⟩ := step_jal_ex (regions := regions) (s := a6)
    (idx := 556) (target := 13) (rd := .x1) (by omega) hpca6 dec_556
    (pc_jal_bwd (idx := 556) (off := 2094980) (target := 13) (by decide) (by decide) (by omega) (by omega)) (by decide)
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
    (dst := lay.dAddr 0 + 8 * FP_P_WORDS) (src := lay.slot 15) (L := FP_L_W - FP_P_WORDS) (ret := 557)
    hd0_hi_ok hsf_sub_ok (Or.inr (Or.inr (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)))
    (by have := p.hW_lt; omega) (by omega) hpca7 hx1_a7
    (((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans hx10_a2))))).trans (by simp [FPLayout.dAddr]))
    ((hra7 .x11 (by decide)).trans ((hra6 .x11 (by decide)).trans hx11_a5))
    ((hra7 .x12 (by decide)).trans hx12_a6)
  have hregs_a8 : FPRegs lay a8 := FPRegs.of_leaf hreg_a8 hregs_a7
  have hmem_s4_a8 : MemExcept s4 a8 (fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)) := by
    let P1 : Nat → Prop := fun a => FPGramMod lay a ∨ InRange a (lay.dAddr 0) (lay.dAddr 0 + 8 * FP_L_W)
    have h1 : MemExcept s4 s5 P1 := hmem5.mono fun _ h => Or.inl h
    have h2 : MemExcept s8 s9 P1 := (MemExcept.of_memOnlyIn_range hmem9).mono fun a ha => by
      right; simp only [InRange] at ha ⊢; omega
    have h3 : MemExcept a7 a8 P1 := (MemExcept.of_memOnlyIn_range hmem_a8).mono fun a ha => by
      right; simp only [InRange] at ha ⊢; omega
    exact (h1.trans ((MemExcept.of_mem_eq hm8_5 _).trans h2)).trans ((MemExcept.of_mem_eq hma7_9 _).trans h3)
  have hd0_a8 : getS a8 (lay.dAddr 0) FP_L_W = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P := by
    have hlo : getU a8 (lay.dAddr 0) FP_P_WORDS = 0 := by
      rw [hmem_a8.getU_eq (by have := hd0_ok.lt_pow64; omega) (by omega),
          getU_eq_of_rdW_eq fun _ _ => rdW_of_mem_eq hma7_9 _, hzero9]
    have hsf_a7 : getS a7 (lay.slot 15) FP_L_W = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [getS_of_mem_eq hma7_9 _ _,
          hmem9.getS_eq hsf_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase]; omega)),
          getS_of_mem_eq hm8_5 _ _, hgram5]
    have hg_fit : -(2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) : Int) ≤ gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ ∧
        gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ < 2 ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
      have h1 := p.gramMat_abs_le hrows0_S1 ⟨0, by omega⟩ ⟨0, by omega⟩
      have h2 : |(gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ)| < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
        have h3 : (k : ℚ) * p.S1 ^ 2 < (2 : ℚ) ^ (64 * (FP_L_W - FP_P_WORDS) - 1) := by
          unfold FPParams.S1; exact_mod_cast p.gram_shift_fit_k hkN
        exact lt_of_le_of_lt h1 h3
      have hI := int_abs_lt_pow2_of_rat' h2
      exact ⟨(abs_lt.mp hI).1.le, (abs_lt.mp hI).2⟩
    have hhi : getS a8 (lay.dAddr 0 + 8 * FP_P_WORDS) (FP_L_W - FP_P_WORDS) = gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ := by
      rw [hcp_a8.2, ← hsf_a7]
      exact getS_trunc_eq (by omega) (by omega) (fun _ _ => rfl) (by rw [hsf_a7]; exact hg_fit.1) (by rw [hsf_a7]; exact hg_fit.2)
    rw [getS_mul_pow2_eq hPW_lt_W hlo, hhi, ← p.hP_eq]
  let D0 : Nat → Int := fun _ => gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ * (2 : Int) ^ FP_P
  let MU0 : Nat → Nat → Int := fun _ _ => 0
  have hinv0 : FPCholeskyInv B0 MU0 D0 1 FP_P p.alpha := {
    hi := by omega
    hdet := hdet0
    halpha_ge := p.halpha_ge
    halpha_le := p.halpha_le
    hP_big := p.hP_big_k hkN
    hmu := fun _ _ ha hb => by omega
    hlov := fun _ ha => by omega
    hD_err := fun a ha => by
      have ha0 : a = 0 := by omega
      subst ha0
      have hgs0 : gsSqQ B0 0 (by omega) = (gramMat B0 ⟨0, by omega⟩ ⟨0, by omega⟩ : ℚ) := by
        rw [← gsR_self B0 hdet0 (by omega), gsR_eq_cholesky B0 (by omega) (by omega)]; simp
      dsimp only [D0]; push_cast
      have hP_pos : (0 : ℚ) < (2 : ℚ) ^ FP_P := by positivity
      rw [mul_div_cancel_right₀ _ hP_pos.ne', hgs0, sub_self, abs_zero, ← hgs0]
      have h0 := (bStar_props B0 hdet0 0 (by omega)).2.1.le
      exact mul_nonneg (by positivity) h0
    hMU_err := fun _ _ ha hb => by omega }
  have hinvd_bnd0 := p.invD_bounds hkN (by omega : 0 < 1) hinv0 hrows0_S1
  -- 981 -> lbl_init_invd0 (1444..1448): comp_invd(0), sb+64 := 1, J 983
  obtain ⟨u0, ru0, hu0pc, hu0m, hu0r⟩ := step_j_ex (regions := regions) (s := a8)
    (idx := 557) (target := 952) (by omega) hpca8 dec_557
    (pc_jal_fwd (idx := 557) (off := 1580) (target := 952) (by decide) (by decide))
  obtain ⟨u1, ru1, hu1pc, hu1m, hx10_u1, hu1r⟩ := step_li_nat_ex (regions := regions) (idx := 952) (rd := .x10) (rd_nat := 0)
    (by omega) hu0pc dec_952 (by decide) (by decide) (by decide)
  obtain ⟨u2, ru2, hu2pc, hu2m, hx1_u2, hu2r⟩ := step_jal_ex (regions := regions) (s := u1)
    (idx := 953) (target := lbl_comp_invd) (rd := .x1) (by omega) hu1pc dec_953
    (pc_jal_bwd (idx := 953) (off := 2097044) (target := lbl_comp_invd) (by decide) (by decide) (by omega) (by simp [lbl_comp_invd])) (by decide)
  have hu2_a8 : u2.mem = a8.mem := hu2m.trans (hu1m.trans hu0m)
  have hregs_u2 : FPRegs lay u2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hu2r r hne.2).trans ((hu1r r hne.1).trans (hu0r r))) hregs_a8
  have h48_a8 : rdW a8 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
    rw [hmem_s4_a8 (lay.sb + 48) (by omega) (fun h => by
          rcases h with h|h
          · simp only [FPGramMod, InRange, FPLayout.slot, FPLayout.tb] at h; omega
          · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at h; omega),
        hmem4_s (lay.sb + 48) (by omega) (by omega), h48]
  obtain ⟨u3, ru3, hu3pc, hregs_u3, hmem_u3, hinvd_u3⟩ := run_comp_invd lay (idx := 0) (ret := 954) (dVal := D0 0)
    (by omega) (by omega) hinvd_bnd0.1 hinvd_bnd0.2.1 hinvd_bnd0.2.2 hu2pc hx1_u2
    ((hu2r .x10 (by decide)).trans hx10_u1) hregs_u2
    (by rw [rdW_of_mem_eq hu2_a8]; exact h48_a8)
    (by rw [getS_of_mem_eq hu2_a8 _ _]; exact hd0_a8)
  obtain ⟨a9, ra9, hpca9, hma9, hx5_a9, hra9⟩ := step_li_nat_ex (regions := regions) (idx := 954) (rd := .x5) (rd_nat := 1)
    (by omega) hu3pc dec_954 (by decide) (by decide) (by decide)
  obtain ⟨a10, ra10, hpca10, hwr_a10, hfr_a10, hra10⟩ := step_sd_ex (regions := regions) (s := a9)
    (idx := 955) (addr := lay.sb + 64) (by omega) hpca9 dec_955
    (by rw [(hra9 .x21 (by decide)).trans hregs_u3.hx21, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    hs64w.1 hs64w.2.1 hs64w.2.2
  obtain ⟨a11, ra11, hpca11, hma11, hra11⟩ := step_j_ex (regions := regions) (s := a10)
    (idx := 956) (target := 558) (by omega) hpca10 dec_956
    (pc_jal_bwd (idx := 956) (off := 2095560) (target := 558) (by decide) (by decide) (by omega) (by omega))
  have hregs_a11 : FPRegs lay a11 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hra11 r).trans ((hra10 r).trans (hra9 r hne5))) hregs_u3
  have hmem_a8_a11 : MemExcept a8 a11 (fun a => a = lay.sb + 64 ∨ CompInvDMod lay 0 a) :=
    (((MemExcept.of_mem_eq hu2_a8 _).trans (hmem_u3.mono fun _ h => Or.inr h)).trans
      ((MemExcept.of_mem_eq hma9 _).trans (fun a halt hnot => hfr_a10 a halt (fun heq => hnot (by subst heq; left; rfl))))).trans
      (MemExcept.of_mem_eq hma11 _)
  have hmem_s4_a11 : MemExcept s4 a11 (FPLLPLoopMod lay) :=
    (hmem_s4_a8.mono fun a h => by
      rcases h with h | h
      · exact fpGramMod_to_fpllpLoopMod lay h
      · right; right; right; right; right; right; right; right; right
        have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        simp only [InRange, FPLayout.dAddr, FPLayout.sbEnd, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase] at h ⊢; omega).trans
      (hmem_a8_a11.mono fun a h => by
        rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
        · exact compInvDMod_to_fpllpLoopMod lay (by omega) h)
  have hmem_s_a11 : MemExcept s a11 (FPLLLRunMod lay) :=
    (hmem4_s.mono fun _ h => Or.inl h).trans (hmem_s4_a11.mono fun _ h => Or.inr h)
  -- Run fl_lp_loop with fresh_bud = maxSwaps + k, cached_bud = maxSwaps!
  have h48_a11 : rdW a11 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
    rw [hmem_s4_a11 (lay.sb + 48) (by omega) (not_fpllpLoopMod_hdr lay (Or.inr (Or.inl rfl))),
        hmem4_s (lay.sb + 48) (by omega) (by omega), h48]
  have h240_a11 : rdW a11 (lay.sb + 240) = BitVec.ofNat 64 p.delta_num := by
    rw [hmem_s4_a11 (lay.sb + 240) (by omega) (not_fpllpLoopMod_240 lay),
        hmem4_s (lay.sb + 240) (by omega) (by omega), h240]
  have htone_a11 : getS a11 (lay.slot 20) FP_L_W = 1 := by
    rw [hmem_s4_a11.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun w hw => not_fpllpLoopMod_tone lay hw),
        hmem4_s.getS_eq (by have := (lay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64; omega) (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega), htone]
  obtain ⟨b1, Bf, MUf, Df, rb1, hpcb1, hregs_b1, hmem_b1, hlatf, hinvf, hgsf_le, hrowsf, hBf⟩ :=
    fl_lp_loop lay p B0 bDmin hbDmin_pos hbDmin (stepsPhi k 1 sw) 1 false sw B0 MU0 D0 a11
      rfl le_rfl (by omega)
      (fun _ => hpca11) (fun hc => absurd hc (by decide))
      hregs_a11 h48_a11 (by rw [rdW_of_mem_eq hma11 _, hwr_a10, hx5_a9]) h240_a11 htone_a11
      (sameRowLat_refl B0) hinv0 hgs0_le hrows0_S1 hbD0
      (fun r c hr hc => by
        rw [hmem_a8_a11.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => by
              have hlt_sb := lay.bAddr_lt_sb hr hc hw
              simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb]; omega),
            hmem_s4_a8.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw h => by
              have hlt_sb := lay.bAddr_lt_sb hr hc hw
              rcases h with h|h
              · simp only [FPGramMod, InRange, FPLayout.slot, FPLayout.tb] at h; omega
              · simp only [InRange, FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.tb] at h; omega),
            hmem4_s.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => by have := lay.bAddr_lt_sb hr hc hw; omega),
            hB_mem r c hr hc])
      (fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0
        rw [hmem_a8_a11.getS_eq hd0_ok.lt_pow64 (fun w hw => by
              have hhi : lay.dAddr 0 + 8 * w < lay.rBase := by
                have h1 : 1 * (8 * FP_L_W) ≤ k * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
                simp only [FPLayout.dAddr, FPLayout.rBase]; omega
              have hlo : lay.dBase ≤ lay.dAddr 0 + 8 * w := by simp only [FPLayout.dAddr]; omega
              simp only [CompInvDMod, InRange, FPLayout.slot, FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb] at hhi hlo ⊢; omega)]
        exact hd0_a8)
      (fun a ha => by
        have ha0 : a = 0 := by omega
        subst ha0
        have heq : getS a11 (lay.invDAddr 0) FP_L_W = getS u3 (lay.invDAddr 0) FP_L_W := by
          apply getS_congr; intro w hw
          rw [rdW_of_mem_eq hma11 _, hfr_a10 (lay.invDAddr 0 + 8 * w) (by have := (lay.invDAddr_ok (by omega : 0 < k)).lt_pow64; omega)
            (by simp only [FPLayout.invDAddr, FPLayout.invDBase, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega),
            rdW_of_mem_eq hma9 _]
        rw [heq]; exact hinvd_u3)
      (fun a b ha hb => by omega)
  -- 1319..1320: LD x1, 0(x21); RET
  obtain ⟨b2, rb2, hpcb2, hmb2, hx1_b2, hrb2⟩ := step_ld_ex (regions := regions) (s := b1)
    (idx := 841) (addr := lay.sb + 0) (by omega) hpcb1 dec_841
    (by rw [hregs_b1.hx21, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)])
    hs0r.1 hs0r.2.1 hs0r.2.2 (by decide)
  have h0_b1 : rdW b1 (lay.sb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hmem_b1 (lay.sb + 0) (by omega) (not_fpllpLoopMod_hdr lay (Or.inl rfl)),
        hmem_s4_a11 (lay.sb + 0) (by omega) (not_fpllpLoopMod_hdr lay (Or.inl rfl)), h0_4]
  obtain ⟨sf, rf, hpcf, hmf, hrf⟩ := step_ret_ex (regions := regions) (s := b2)
    (idx := 842) (target := ret) (by omega) hpcb2 dec_842 (hx1_b2.trans h0_b1) hret
  have hregs_f : FPRegs lay sf :=
    FPRegs.of_sregs (fun r hr => by
      have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrf r).trans (hrb2 r hne1)) hregs_b1
  have hr_init1 := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo r5)
  have hr_init2 := (((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9
  have hr_init3 := (((((((GuardedRunsLe.of_exact ra1).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)).thenDo (GuardedRunsLe.of_exact ra4)).thenDo (GuardedRunsLe.of_exact ra5)).thenDo (GuardedRunsLe.of_exact ra6)).thenDo (GuardedRunsLe.of_exact ra7)).thenDo ra8
  have hr_invd := ((((GuardedRunsLe.of_exact ru0).thenDo (GuardedRunsLe.of_exact ru1)).thenDo (GuardedRunsLe.of_exact ru2)).thenDo ru3).thenDo (((GuardedRunsLe.of_exact ra9).thenDo (GuardedRunsLe.of_exact ra10)).thenDo (GuardedRunsLe.of_exact ra11))
  have hr_all := ((((hr_init1.thenDo hr_init2).thenDo hr_init3).thenDo hr_invd).thenDo rb1).thenDo ((GuardedRunsLe.of_exact rb2).thenDo (GuardedRunsLe.of_exact rf))
  refine ⟨sf, Bf, MUf, Df, hr_all.mono (by unfold cyFPLLLAt; omega) (by unfold cyFPLLLAt; omega),
    hpcf, hregs_f,
    (hmem_s_a11.trans (hmem_b1.mono fun _ h => Or.inr h)).trans (MemExcept.of_mem_eq (hmf.trans hmb2) _),
    hlatf, hinvf, hgsf_le, hrowsf,
    fun r c hr hc => by rw [getS_of_mem_eq (hmf.trans hmb2) _ _]; exact hBf r c hr hc⟩


-- =====================================================================
-- 7. Full Entrypoint & ABI Loops (`0`, `1321..1486` -> `ECALL`)
-- =====================================================================

/-- Exact state of `B` during in-place upper-triangular transpose `1350..1369`:
    entries `(r, u)` with `min r u < i ∨ (min r u = i ∧ max r u < c)` have been swapped to `B0[r][u]`,
    while remaining entries still hold the column-major input `B0[u][r]`. -/
private def inSwapState {k : Nat} (B0 : Fin k → Fin k → Int) (i c r u : Nat)
    (hr : r < k) (hu : u < k) : Int :=
  if min r u < i ∨ (min r u = i ∧ max r u < c) then B0 ⟨r, hr⟩ ⟨u, hu⟩ else B0 ⟨u, hu⟩ ⟨r, hr⟩

private theorem bAddr_eq_iff {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) {r1 c1 r2 c2 : Nat}
    (hc1 : c1 < k) (hc2 : c2 < k) :
    lay.bAddr r1 c1 = lay.bAddr r2 c2 ↔ r1 = r2 ∧ c1 = c2 := by
  have heq : ∀ r c, lay.bAddr r c = lay.bBase + 8 * (r * k + c) := fun r c => by
    simp only [FPLayout.bAddr, FPLayout.bStride, FP_L_B]; ring
  constructor
  · intro h
    rw [heq, heq] at h
    have h1 : r1 * k + c1 = r2 * k + c2 := by omega
    have hq : r1 = r2 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right k hlt; rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right k hgt; rw [Nat.succ_mul] at this; omega
    subst hq; exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Inner in-place transpose loop `1353..1367` -> `1368`: swaps `B[i][c] ↔ B[c][i]` for `c ∈ [c0, k)`. -/
private theorem in_swap_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {i : Nat} (hi : i < k) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      (hic : i < c) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 875) →
      FPRegs lay s →
      s.getReg .x5 = BitVec.ofNat 64 i →
      s.getReg .x6 = BitVec.ofNat 64 c →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (lay.bAddr r u) FP_L_B = inSwapState B0 i c r u hr hu) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * 17 + 1) (rem * 17 + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 890) ∧
        FPRegs lay sf ∧
        sf.getReg .x5 = BitVec.ofNat 64 i ∧
        MemOnlyIn s sf lay.bBase (lay.bBase + k * lay.bStride) ∧
        (∀ r u (hr : r < k) (hu : u < k),
          getS sf (lay.bAddr r u) FP_L_B = inSwapState B0 (i + 1) 0 r u hr hu) := by
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hkk_lt61 : k * k < 2 ^ 61 := by
    have h1 : k < 2 ^ 20 := lt_of_le_of_lt lay.hkN p.hN_lt
    have : k * k ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
    omega
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hic hpc hregs hx5 hx6 hmem_inv
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 875) (target := 890) (by omega) hpc dec_875
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx6, hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 875) (off := 60) (target := 890) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, (hr1 .x5).trans hx5,
      MemOnlyIn.of_mem_eq hm1 _ _,
      fun r u hr hu => by
        rw [getS_of_mem_eq hm1 _ _, hmem_inv r u hr hu]
        unfold inSwapState
        have hiff : (min r u < i ∨ min r u = i ∧ max r u < c) ↔ (min r u < i + 1 ∨ min r u = i + 1 ∧ max r u < 0) := by omega
        simp only [hiff]⟩
  | succ rem ih =>
    intro c s hcr hic hpc hregs hx5 hx6 hmem_inv
    have hck : c < k := by omega
    have hic_lt61 : i * k + c < 2 ^ 61 := by
      have : i * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hi
      omega
    have hci_lt61 : c * k + i < 2 ^ 61 := by
      have : c * k + k ≤ k * k := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right k hck
      omega
    have hic_ok := lay.bAddr_ok hi hck
    have hci_ok := lay.bAddr_ok hck hi
    have hic_r := hic_ok.toRead.word (show 0 < FP_L_B by decide)
    have hci_r := hci_ok.toRead.word (show 0 < FP_L_B by decide)
    have hic_w := hic_ok.word (show 0 < FP_L_B by decide)
    have hci_w := hci_ok.word (show 0 < FP_L_B by decide)
    have haddr_ic : lay.bBase + 8 * (i * k + c) = lay.bAddr i c := by
      simp only [FPLayout.bAddr, FPLayout.bStride, FP_L_B]; ring
    have haddr_ci : lay.bBase + 8 * (c * k + i) = lay.bAddr c i := by
      simp only [FPLayout.bAddr, FPLayout.bStride, FP_L_B]; ring
    have hne_ic_ci : lay.bAddr i c ≠ lay.bAddr c i := by
      intro h; have := (bAddr_eq_iff lay hck hi).mp h; omega
    -- 1353..1361: branch not taken; x7 := bAddr i c; x10 := bAddr c i
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 875) (target := 876) (by omega) hpc dec_875
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx6, hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx7_2, hr2⟩ := step_mul_nat_ex (idx := 876) (rd := .x7)
      (by omega) hpc1 dec_876 ((hr1 .x5).trans hx5) ((hr1 .x8).trans hregs.hx8) (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_add_nat_ex (idx := 877) (rd := .x7)
      (by omega) hpc2 dec_877 hx7_2 ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)) (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_slli3_nat_ex (idx := 878) (rd := .x7)
      (by omega) hpc3 dec_878 hx7_3 hic_lt61 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_add_nat_ex (idx := 879) (rd := .x7)
      (by omega) hpc4 dec_879
      ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19).trans hregs.hx19))))
      hx7_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_mul_nat_ex (idx := 880) (rd := .x10)
      (by omega) hpc5 dec_880
      ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6)))))
      ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8).trans hregs.hx8))))) (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (idx := 881) (rd := .x10)
      (by omega) hpc6 dec_881 hx10_6
      ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)))))) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_slli3_nat_ex (idx := 882) (rd := .x10)
      (by omega) hpc7 dec_882 hx10_7 hci_lt61 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_add_nat_ex (idx := 883) (rd := .x10)
      (by omega) hpc8 dec_883
      ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans ((hr3 .x19 (by decide)).trans ((hr2 .x19 (by decide)).trans ((hr1 .x19).trans hregs.hx19))))))))
      hx10_8 (by decide)
    have hm9_s : s9.mem = s.mem :=
      hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
    have hx7_9 : s9.getReg .x7 = BitVec.ofNat 64 (lay.bAddr i c) :=
      ((hr9 .x7 (by decide)).trans ((hr8 .x7 (by decide)).trans ((hr7 .x7 (by decide)).trans ((hr6 .x7 (by decide)).trans hx7_5)))).trans (by rw [haddr_ic])
    have hx10_9' : s9.getReg .x10 = BitVec.ofNat 64 (lay.bAddr c i) := hx10_9.trans (by rw [haddr_ci])
    -- 1362..1365: LD x11, 0(x7); LD x12, 0(x10); SD x7, x12, 0; SD x10, x11, 0
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
      (idx := 884) (addr := lay.bAddr i c) (by omega) hpc9 dec_884
      (by rw [hx7_9, show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; simp)
      (by simpa using hic_r.1) (by simpa using hic_r.2.1) (by simpa using hic_r.2.2) (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
      (idx := 885) (addr := lay.bAddr c i) (by omega) hpc10 dec_885
      (by rw [(hr10 .x10 (by decide)).trans hx10_9', show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; simp)
      (by simpa using hci_r.1) (by simpa using hci_r.2.1) (by simpa using hci_r.2.2) (by decide)
    obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
      (idx := 886) (addr := lay.bAddr i c) (by omega) hpc11 dec_886
      (by rw [(hr11 .x7 (by decide)).trans ((hr10 .x7 (by decide)).trans hx7_9), show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; simp)
      (by simpa using hic_w.1) (by simpa using hic_w.2.1) (by simpa using hic_w.2.2)
    obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
      (idx := 887) (addr := lay.bAddr c i) (by omega) hpc12 dec_887
      (by rw [(hr12 .x10).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans hx10_9')), show (0 : BitVec 12) = BitVec.ofNat 12 0 from rfl, bv64_add_sext12_nat (by decide)]; simp)
      (by simpa using hci_w.1) (by simpa using hci_w.2.1) (by simpa using hci_w.2.2)
    -- 1366..1367: ADDI x6, x6, 1; J 1353
    have hx6_13 : s13.getReg .x6 = BitVec.ofNat 64 c :=
      (hr13 .x6).trans ((hr12 .x6).trans ((hr11 .x6 (by decide)).trans ((hr10 .x6 (by decide)).trans
        ((hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans
          ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans ((hr1 .x6).trans hx6))))))))))))
    obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ := step_addi_nat_ex (idx := 888) (rd := .x6) (off := 1)
      (by omega) hpc13 dec_888 hx6_13 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14)
      (idx := 889) (target := 875) (by omega) hpc14 dec_889
      (pc_jal_bwd (idx := 889) (off := 2097096) (target := 875) (by decide) (by decide) (by omega) (by omega))
    have hregs15 : FPRegs lay s15 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr15 r).trans ((hr14 r hne.1).trans ((hr13 r).trans ((hr12 r).trans ((hr11 r hne.2.2.2.2).trans
          ((hr10 r hne.2.2.2.1).trans ((hr9 r hne.2.2.1).trans ((hr8 r hne.2.2.1).trans ((hr7 r hne.2.2.1).trans
            ((hr6 r hne.2.2.1).trans ((hr5 r hne.2.1).trans ((hr4 r hne.2.1).trans ((hr3 r hne.2.1).trans
              ((hr2 r hne.2.1).trans (hr1 r))))))))))))))) hregs
    have hx5_15 : s15.getReg .x5 = BitVec.ofNat 64 i :=
      (hr15 .x5).trans ((hr14 .x5 (by decide)).trans ((hr13 .x5).trans ((hr12 .x5).trans
        ((hr11 .x5 (by decide)).trans ((hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans
          ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans
            ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans
              ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5))))))))))))))
    have hm11_s : s11.mem = s.mem := hm11.trans (hm10.trans hm9_s)
    have hmem_step : MemOnlyIn s s15 lay.bBase (lay.bBase + k * lay.bStride) := by
      have hic_lt := lay.bAddr_lt_end hi hck (show 0 < FP_L_B by decide)
      have hci_lt := lay.bAddr_lt_end hck hi (show 0 < FP_L_B by decide)
      have hic_ge : lay.bBase ≤ lay.bAddr i c := by simp only [FPLayout.bAddr]; omega
      have hci_ge : lay.bBase ≤ lay.bAddr c i := by simp only [FPLayout.bAddr]; omega
      have h12 : MemOnlyIn s11 s12 lay.bBase (lay.bBase + k * lay.bStride) :=
        fun a ha hdisj => hfr12 a ha (by omega)
      have h13 : MemOnlyIn s12 s13 lay.bBase (lay.bBase + k * lay.bStride) :=
        fun a ha hdisj => hfr13 a ha (by omega)
      exact ((MemOnlyIn.of_mem_eq hm11_s _ _).trans (h12.trans h13)).trans (MemOnlyIn.of_mem_eq (hm15.trans hm14) _ _)
    have hmem_inv15 : ∀ r u (hr : r < k) (hu : u < k),
        getS s15 (lay.bAddr r u) FP_L_B = inSwapState B0 i (c + 1) r u hr hu := by
      intro r u hr hu
      have hm15_13 : s15.mem = s13.mem := hm15.trans hm14
      by_cases h1 : r = i ∧ u = c
      · rcases h1 with ⟨rfl, rfl⟩
        have hrd : rdW s15 (lay.bAddr r u) = rdW s (lay.bAddr u r) := by
          rw [rdW_of_mem_eq hm15_13 _, hfr13 (lay.bAddr r u) (by have := hic_ok.lt_pow64; simp only [FP_L_B] at this; omega) hne_ic_ci,
              hwr12, hx12_11, rdW_of_mem_eq (hm10.trans hm9_s) _]
        have hgs : getS s15 (lay.bAddr r u) FP_L_B = getS s (lay.bAddr u r) FP_L_B :=
          getS_of_rdW_eq' fun t ht => by
            have ht0 : t = 0 := by change t < 1 at ht; omega
            subst ht0; simpa using hrd
        rw [hgs, hmem_inv u r hu hr]
        unfold inSwapState
        have hfl : ¬(min u r < r ∨ min u r = r ∧ max u r < u) := by omega
        have htr : min r u < r ∨ min r u = r ∧ max r u < u + 1 := by omega
        simp only [hfl, htr, ite_false, ite_true]
      · by_cases h2 : r = c ∧ u = i
        · rcases h2 with ⟨rfl, rfl⟩
          have hrd : rdW s15 (lay.bAddr r u) = rdW s (lay.bAddr u r) := by
            rw [rdW_of_mem_eq hm15_13 _, hwr13, (hr12 .x11).trans ((hr11 .x11 (by decide)).trans hx11_10),
                rdW_of_mem_eq hm9_s _]
          have hgs : getS s15 (lay.bAddr r u) FP_L_B = getS s (lay.bAddr u r) FP_L_B :=
            getS_of_rdW_eq' fun t ht => by
              have ht0 : t = 0 := by change t < 1 at ht; omega
              subst ht0; simpa using hrd
          rw [hgs, hmem_inv u r hu hr]
          unfold inSwapState
          have hfl : ¬(min u r < u ∨ min u r = u ∧ max u r < r) := by omega
          have htr : min r u < u ∨ min r u = u ∧ max r u < r + 1 := by omega
          simp only [hfl, htr, ite_false, ite_true]
        · have hne1 : lay.bAddr r u ≠ lay.bAddr i c := fun heq => h1 ((bAddr_eq_iff lay hu hck).mp heq)
          have hne2 : lay.bAddr r u ≠ lay.bAddr c i := fun heq => h2 ((bAddr_eq_iff lay hu hi).mp heq)
          have hru_ok := lay.bAddr_ok hr hu
          have hrd : rdW s15 (lay.bAddr r u) = rdW s (lay.bAddr r u) := by
            have hru_lt := hru_ok.lt_pow64; simp only [FP_L_B] at hru_lt
            rw [rdW_of_mem_eq hm15_13 _, hfr13 (lay.bAddr r u) (by omega) hne2,
                hfr12 (lay.bAddr r u) (by omega) hne1, rdW_of_mem_eq hm11_s _]
          have hgs : getS s15 (lay.bAddr r u) FP_L_B = getS s (lay.bAddr r u) FP_L_B :=
            getS_of_rdW_eq' fun t ht => by
              have ht0 : t = 0 := by change t < 1 at ht; omega
              subst ht0; simpa using hrd
          rw [hgs, hmem_inv r u hr hu]
          unfold inSwapState
          have hiff : (min r u < i ∨ min r u = i ∧ max r u < c) ↔ (min r u < i ∨ min r u = i ∧ max r u < c + 1) := by omega
          simp only [hiff]
    obtain ⟨sf, rf, hpcf, hregsf, hx5f, hmemf, hdonef⟩ := ih (c + 1) s15 (by omega) (by omega) hpc15
      hregs15 hx5_15 ((hr15 .x6).trans hx6_14) hmem_inv15
    have hr1_8 := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)
    have hr9_15 := ((((((GuardedRunsLe.of_exact r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)
    refine ⟨sf, ((hr1_8.thenDo hr9_15).thenDo rf).mono (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega),
      hpcf, hregsf, hx5f, hmem_step.trans hmemf, hdonef⟩

/-- Outer in-place transpose loop `1351..1369` -> `1382`: transposes column-major `B0` in place inside `regions.input`. -/
private theorem in_swap_i_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int) :
    ∀ (rem i : Nat) (s : State),
      (hir : i + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 873) →
      FPRegs lay s →
      s.getReg .x5 = BitVec.ofNat 64 i →
      (∀ r u (hr : r < k) (hu : u < k),
        getS s (lay.bAddr r u) FP_L_B = inSwapState B0 i 0 r u hr hu) →
      ∃ sf : State, GuardedRunsLe regions s sf (rem * (5 + 17 * k) + 1) (rem * (5 + 17 * k) + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_in_done) ∧
        FPRegs lay sf ∧
        MemOnlyIn s sf lay.bBase (lay.bBase + k * lay.bStride) ∧
        (∀ r u (hr : r < k) (hu : u < k), getS sf (lay.bAddr r u) FP_L_B = B0 ⟨r, hr⟩ ⟨u, hu⟩) := by
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  intro rem
  induction rem with
  | zero =>
    intro i s hir hpc hregs hx5 hmem_inv
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 873) (target := 892) (by omega) hpc dec_873
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx5, hregs.hx8, bv64_bge_true_of_ge (i := i) (L := k) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg (s.setPC) (pc_branch_fwd (idx := 873) (off := 76) (target := 892) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by omega) (by omega), hpc1,
      FPRegs.of_sregs (fun r _ => hr1 r) hregs, MemOnlyIn.of_mem_eq hm1 _ _,
      fun r u hr hu => by
        rw [getS_of_mem_eq hm1 _ _, hmem_inv r u hr hu]
        unfold inSwapState
        have htr : min r u < i ∨ min r u = i ∧ max r u < 0 := by omega
        simp only [htr, ite_true]⟩
  | succ rem ih =>
    intro i s hir hpc hregs hx5 hmem_inv
    have hi : i < k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 873) (target := 874) (by omega) hpc dec_873
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx5, hregs.hx8, bv64_bge_false_of_lt hi hk_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_addi_nat_ex (idx := 874) (rd := .x6) (off := 1)
      (by omega) hpc1 dec_874 ((hr1 .x5).trans hx5) (by decide) (by decide) (by decide)
    have hregs2 : FPRegs lay s2 :=
      FPRegs.of_sregs (fun r hr => by
        have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr2 r hne6).trans (hr1 r)) hregs
    obtain ⟨s3, r3, hpc3, hregs3, hx5_3, hmem3, hinv3⟩ := in_swap_c_loop lay p B0 hi rem (i + 1) s2 (by omega) (by omega)
      hpc2 hregs2 ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)) hx6_2
      (fun r u hr hu => by
        rw [getS_of_mem_eq (hm2.trans hm1) _ _, hmem_inv r u hr hu]
        unfold inSwapState
        by_cases hdiag : r = i ∧ u = i
        · rcases hdiag with ⟨rfl, rfl⟩; simp
        · have hiff : (min r u < i ∨ min r u = i ∧ max r u < 0) ↔ (min r u < i ∨ min r u = i ∧ max r u < i + 1) := by omega
          simp only [hiff])
    obtain ⟨s4, r4, hpc4, hm4, hx5_4, hr4⟩ := step_addi_nat_ex (idx := 890) (rd := .x5) (off := 1)
      (by omega) hpc3 dec_890 hx5_3 (by decide) (by decide) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_j_ex (regions := regions) (s := s4)
      (idx := 891) (target := 873) (by omega) hpc4 dec_891
      (pc_jal_bwd (idx := 891) (off := 2097080) (target := 873) (by decide) (by decide) (by omega) (by omega))
    have hregs5 : FPRegs lay s5 :=
      FPRegs.of_sregs (fun r hr => by
        have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr5 r).trans (hr4 r hne5)) hregs3
    have hmem_step : MemOnlyIn s s5 lay.bBase (lay.bBase + k * lay.bStride) :=
      ((MemOnlyIn.of_mem_eq (hm2.trans hm1) _ _).trans hmem3).trans (MemOnlyIn.of_mem_eq (hm5.trans hm4) _ _)
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hdonef⟩ := ih (i + 1) s5 (by omega) hpc5 hregs5
      ((hr5 .x5).trans hx5_4)
      (fun r u hr hu => by rw [getS_of_mem_eq (hm5.trans hm4) _ _]; exact hinv3 r u hr hu)
    have hr_body := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo
      ((GuardedRunsLe.of_exact r4).thenDo (GuardedRunsLe.of_exact r5))
    refine ⟨sf, (hr_body.thenDo rf).mono (by rw [add_mul, one_mul]; omega) (by rw [add_mul, one_mul]; omega),
      hpcf, hregsf, hmem_step.trans hmemf, hdonef⟩

/-- Register-held output loop helper `1388..1400` -> `1403`:
`x14 = c`, `x15 = outL`, `x16 = outBase`; output writes may overlap `sb`. -/
private theorem out_c_loop_step {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (v : Fin k → Int)
    (hv_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ v c ∧ v c < 2 ^ (64 * outL - 1))
    (hk_lt63 : k < 2 ^ 63) (houtL_lt60 : outL < 2 ^ 60)
    (hLB_lt60 : FP_L_B < 2 ^ 60) :
    ∀ (rem c : Nat) (s : State),
      (hcr : c + rem = k) →
      s.pc = BitVec.ofNat 64 (4096 + 4 * 898) →
      FPRegs lay s →
      s.getReg .x14 = BitVec.ofNat 64 c →
      s.getReg .x15 = BitVec.ofNat 64 outL →
      s.getReg .x16 = BitVec.ofNat 64 lay.outBase →
      (∀ t (ht : t < k), getS s (lay.bAddr 0 t) FP_L_B = v ⟨t, ht⟩) →
      (∀ t (ht : t < c), getS s (lay.outBase + 8 * (t * outL)) outL = v ⟨t, by omega⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (rem * (22 + 9 * max FP_L_B outL) + 1)
          (rem * (22 + 9 * max FP_L_B outL) + 1) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 911) ∧
        FPRegs lay sf ∧
        (∀ t (ht : t < k), getS sf (lay.outBase + 8 * (t * outL)) outL = v ⟨t, ht⟩) := by
  intro rem
  induction rem with
  | zero =>
    intro c s hcr hpc hregs hx14 _ _ hB0 hdone
    have hck : c = k := by omega
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 898) (target := 911) (by omega) hpc dec_898
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by
        dsimp only [execInstrBr]
        rw [hx14, hregs.hx8, bv64_bge_true_of_ge (i := c) (L := k) (by omega) (by omega), hpc]
        simp only [Bool.false_eq_true, not_false_eq_true, ite_true]
        exact congrArg s.setPC (pc_branch_fwd (idx := 898) (off := 52) (target := 911) (by decide) (by omega)))
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono ?_ ?_, hpc1, FPRegs.of_sregs (fun r _ => hr1 r) hregs, ?_⟩
    · simp
    · simp
    · intro t ht
      rw [getS_of_mem_eq hm1 _ _]; exact hdone t (by omega)
  | succ rem ih =>
    intro c s hcr hpc hregs hx14 hx15 hx16 hB0 hdone
    have hck : c < k := by omega
    obtain ⟨s2, r2, hpc2, hm2, hr2⟩ := step_br_ex (regions := regions) (s := s)
      (idx := 898) (target := 899) (by omega) hpc dec_898
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]; rw [hx14, hregs.hx8, bv64_bge_false_of_lt hck hk_lt63, hpc, pc_add4]; rfl)
    obtain ⟨s3, r3, hpc3, hm3, hx13_3, hr3⟩ := step_addi_nat_ex (regions := regions) (s := s2)
      (idx := 899) (a := outL) (off := 0) (rd := .x13) (rs1 := .x15)
      (by omega) hpc2 dec_899 ((hr2 .x15).trans hx15) (by decide) (by decide) (by decide)
    have hx13_3' : s3.getReg .x13 = BitVec.ofNat 64 outL := by simpa using hx13_3
    obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_slli3_nat_ex (regions := regions) (s := s3)
      (idx := 900) (a := outL) (rd := .x6) (rs1 := .x13)
      (by omega) hpc3 dec_900 hx13_3' (by omega) (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ := step_mul_nat_ex (regions := regions) (s := s4)
      (idx := 901) (a := c) (b := 8 * outL) (rd := .x6) (rs1 := .x14) (rs2 := .x6)
      (by omega) hpc4 dec_901
      ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans ((hr2 .x14).trans hx14)))
      hx6_4 (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_addi_nat_ex (regions := regions) (s := s5)
      (idx := 902) (a := lay.outBase) (off := 0) (rd := .x7) (rs1 := .x16)
      (by omega) hpc5 dec_902
      ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans ((hr2 .x16).trans hx16))))
      (by decide) (by decide) (by decide)
    have hx7_6' : s6.getReg .x7 = BitVec.ofNat 64 lay.outBase := by simpa using hx7_6
    obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ := step_add_nat_ex (regions := regions) (s := s6)
      (idx := 903) (a := lay.outBase) (b := c * (8 * outL)) (rd := .x10) (rs1 := .x7) (rs2 := .x6)
      (by omega) hpc6 dec_903 hx7_6' ((hr6 .x6 (by decide)).trans hx6_5) (by decide)
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ := step_li_nat_ex (regions := regions) (s := s7)
      (idx := 904) (rd := .x6) (rd_nat := 8)
      (by omega) hpc7 dec_904 (by decide) (by decide) (by decide)
    have hx14_s8 : s8.getReg .x14 = BitVec.ofNat 64 c :=
      (hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans
        ((hr5 .x14 (by decide)).trans ((hr4 .x14 (by decide)).trans ((hr3 .x14 (by decide)).trans
          ((hr2 .x14).trans hx14))))))
    obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_mul_nat_ex (regions := regions) (s := s8)
      (idx := 905) (a := c) (b := 8) (rd := .x6) (rs1 := .x14) (rs2 := .x6)
      (by omega) hpc8 dec_905 hx14_s8 hx6_8 (by decide)
    have hx19_s9 : s9.getReg .x19 = BitVec.ofNat 64 lay.bBase :=
      (hr9 .x19 (by decide)).trans ((hr8 .x19 (by decide)).trans ((hr7 .x19 (by decide)).trans
        ((hr6 .x19 (by decide)).trans ((hr5 .x19 (by decide)).trans ((hr4 .x19 (by decide)).trans
          ((hr3 .x19 (by decide)).trans ((hr2 .x19).trans hregs.hx19)))))))
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_add_nat_ex (regions := regions) (s := s9)
      (idx := 906) (a := lay.bBase) (b := c * 8) (rd := .x11) (rs1 := .x19) (rs2 := .x6)
      (by omega) hpc9 dec_906 hx19_s9 hx6_9 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_li_nat_ex (regions := regions) (s := s10)
      (idx := 907) (rd := .x12) (rd_nat := 1)
      (by omega) hpc10 dec_907 (by decide) (by decide) (by decide)
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (regions := regions) (s := s11)
      (idx := 908) (target := 397) (rd := .x1) (by omega) hpc11 dec_908
      (pc_jal_bwd (idx := 908) (off := 2095108) (target := 397) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm12_s : s12.mem = s.mem :=
      hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans
        (hm4.trans (hm3.trans hm2)))))))))
    have hregs12 : FPRegs lay s12 :=
      FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x1 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr12 r hne.2.2.2.2.2.2.2).trans <|
          (hr11 r hne.2.2.2.2.2.1).trans <|
          (hr10 r hne.2.2.2.2.1).trans <|
          (hr9 r hne.2.1).trans <|
          (hr8 r hne.2.1).trans <|
          (hr7 r hne.2.2.2.1).trans <|
          (hr6 r hne.2.2.1).trans <|
          (hr5 r hne.2.1).trans <|
          (hr4 r hne.2.1).trans <|
          (hr3 r hne.2.2.2.2.2.2.1).trans <| hr2 r) hregs
    have hkeep_s12 : ∀ r, r ≠ .x13 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x1 →
        s12.getReg r = s.getReg r := fun r h13 h6 h7 h10 h11 h12 h1 =>
      (hr12 r h1).trans <| (hr11 r h12).trans <| (hr10 r h11).trans <| (hr9 r h6).trans <|
        (hr8 r h6).trans <| (hr7 r h10).trans <| (hr6 r h7).trans <| (hr5 r h6).trans <|
        (hr4 r h6).trans <| (hr3 r h13).trans <| hr2 r
    have hout_c_ok : BufOk regions (lay.outBase + 8 * (c * outL)) outL true :=
      lay.hout_ok.sub (off := c * outL) (n := outL) (by
        have h1 := Nat.mul_le_mul_right outL hck; rw [Nat.succ_mul] at h1; exact h1)
    have hsrc_ok := (lay.bAddr_ok (r := 0) (by have := lay.hk1; omega) hck).toRead
    obtain ⟨s13, r13, hpc13, hreg13, hmem13, _, hsext13_le, hsext13_lt⟩ :=
      run_bi_sext (regions := regions) (s := s12)
        (dst := lay.outBase + 8 * (c * outL)) (src := lay.bAddr 0 c) (Ls := FP_L_B) (Ld := outL) (ret := 909)
        hout_c_ok hsrc_ok
        (Or.inr (Or.inr (by
          have h1 : (c + 1) * (8 * FP_L_B) ≤ k * (8 * FP_L_B) := Nat.mul_le_mul_right _ hck
          have h2 : 1 * (8 * FP_L_B * k) ≤ k * (8 * FP_L_B * k) := Nat.mul_le_mul_right _ lay.hk1
          have heq : k * (8 * FP_L_B) = 1 * (8 * FP_L_B * k) := by ring
          have h3 := lay.bBase_end_le_out
          simp only [FPLayout.bAddr, FPLayout.bStride, Nat.add_mul, one_mul, zero_mul, add_zero] at h1 h2 h3 heq ⊢; omega)))
        p.hLB_pos lay.houtL1 hLB_lt60 houtL_lt60 (by omega) hpc12 hx1_12
        (((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans
          ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7))))).trans (by congr 1; ring))
        (((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10)).trans (by simp [FPLayout.bAddr, FP_L_B]))
        ((hr12 .x12 (by decide)).trans hx12_11)
        ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans ((hr10 .x13 (by decide)).trans
          ((hr9 .x13 (by decide)).trans ((hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans
            ((hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans hx13_3')))))))))
    have hregs13 : FPRegs lay s13 := FPRegs.of_leaf hreg13 hregs12
    have hsrc : getS s12 (lay.bAddr 0 c) FP_L_B = v ⟨c, hck⟩ := by
      rw [getS_of_mem_eq hm12_s _ _]; exact hB0 c hck
    have hle : FP_L_B ≤ outL := by have := lay.houtL1; unfold FP_L_B; omega
    have hout_val13 : getS s13 (lay.outBase + 8 * (c * outL)) outL = v ⟨c, hck⟩ := by
      rw [hsext13_le hle, hsrc]
    have hx14_s12 := hkeep_s12 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx15_s12 := hkeep_s12 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx16_s12 := hkeep_s12 .x16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    have hx14_s13 : s13.getReg .x14 = BitVec.ofNat 64 c := (hreg13 .x14 (by decide)).trans (hx14_s12.trans hx14)
    have hx15_s13 : s13.getReg .x15 = BitVec.ofNat 64 outL := (hreg13 .x15 (by decide)).trans (hx15_s12.trans hx15)
    have hx16_s13 : s13.getReg .x16 = BitVec.ofNat 64 lay.outBase := (hreg13 .x16 (by decide)).trans (hx16_s12.trans hx16)
    obtain ⟨s14, r14, hpc14, hm14, hx14_14, hr14⟩ := step_addi_nat_ex (regions := regions) (s := s13)
      (idx := 909) (a := c) (off := 1) (rd := .x14) (rs1 := .x14)
      (by omega) hpc13 dec_909 hx14_s13 (by decide) (by decide) (by decide)
    obtain ⟨s15, r15, hpc15, hm15, hr15⟩ := step_j_ex (regions := regions) (s := s14)
      (idx := 910) (target := 898) (by omega) hpc14 dec_910
      (pc_jal_bwd (idx := 910) (off := 2097104) (target := 898) (by decide) (by decide) (by omega) (by omega))
    have hregs15 : FPRegs lay s15 :=
      FPRegs.of_sregs (fun r hr => by
        have hne14 : r ≠ .x14 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr15 r).trans (hr14 r hne14)) hregs13
    have hx14_s15 : s15.getReg .x14 = BitVec.ofNat 64 (c + 1) := (hr15 .x14).trans hx14_14
    have hx15_s15 : s15.getReg .x15 = BitVec.ofNat 64 outL :=
      (hr15 .x15).trans ((hr14 .x15 (by decide)).trans hx15_s13)
    have hx16_s15 : s15.getReg .x16 = BitVec.ofNat 64 lay.outBase :=
      (hr15 .x16).trans ((hr14 .x16 (by decide)).trans hx16_s13)
    have hm15_13 : s15.mem = s13.mem := hm15.trans hm14
    have hmem_step : MemExcept s s15
        (fun a => InRange a (lay.outBase + 8 * (c * outL)) (lay.outBase + 8 * (c * outL) + 8 * outL)) :=
      (MemExcept.of_mem_eq hm12_s _).trans
        ((MemExcept.of_memOnlyIn_range hmem13).trans (MemExcept.of_mem_eq hm15_13 _))
    have hout_val15 : getS s15 (lay.outBase + 8 * (c * outL)) outL = v ⟨c, hck⟩ := by
      rw [getS_of_mem_eq hm15_13 _ _]; exact hout_val13
    obtain ⟨sf, rf, hpcf, hregsf, hdonef⟩ := ih (c + 1) s15 (by omega) hpc15 hregs15
      hx14_s15 hx15_s15 hx16_s15
      (fun t ht => by
        rw [hmem_step.getS_eq (lay.bAddr_ok (r := 0) (by have := lay.hk1; omega) ht).lt_pow64
          (fun w hw h => by
            have hlt_out := lay.bAddr_lt_out (r := 0) (by have := lay.hk1; omega) ht hw
            simp only [InRange] at h; omega)]
        exact hB0 t ht)
      (fun t ht => by
        by_cases htc : t = c
        · subst htc; exact hout_val15
        · have hdone_t := hdone t (by omega)
          have hok_t := lay.hout_ok.sub (off := t * outL) (n := outL) (by
            have h1 := Nat.mul_le_mul_right outL (by omega : t < k); rw [Nat.succ_mul] at h1; exact h1)
          rw [hmem_step.getS_eq hok_t.lt_pow64 (fun w hw h => by
            simp only [InRange] at h
            have h1 : (t + 1) * outL ≤ c * outL := Nat.mul_le_mul_right outL (by omega)
            rw [Nat.add_mul, one_mul] at h1; omega)]
          exact hdone_t)
    have hr_a := (((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)
    have hr_b := (((GuardedRunsLe.of_exact r6).thenDo (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
    have hr_c := (((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13
    have hr_d := ((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15))
    have hr_body0 := ((hr_a.thenDo hr_b).thenDo hr_c).thenDo hr_d
    have hr_body : GuardedRunsLe regions s s15
        (22 + 9 * max FP_L_B outL) (22 + 9 * max FP_L_B outL) :=
      hr_body0.mono (by omega) (by omega)
    refine ⟨sf, (hr_body.thenDo rf).mono ?_ ?_, hpcf, hregsf, hdonef⟩
    · rw [Nat.add_mul, one_mul]; omega
    · rw [Nat.add_mul, one_mul]; omega

/-- Output loop `out_c` (`1385..1400` -> `1403`): loads `outL`/`outBase` into
`x15`/`x16`, initializes `x14 = 0`, then runs the register-held copy loop. -/
private theorem out_c_loop {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p : FPParams) (v : Fin k → Int)
    (hv_fit : ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ v c ∧ v c < 2 ^ (64 * outL - 1)) :
    ∀ (s : State),
      s.pc = BitVec.ofNat 64 (4096 + 4 * 895) →
      FPRegs lay s →
      rdW s (lay.sb + 104) = BitVec.ofNat 64 outL →
      rdW s (lay.sb + 120) = BitVec.ofNat 64 lay.outBase →
      (∀ t (ht : t < k), getS s (lay.bAddr 0 t) FP_L_B = v ⟨t, ht⟩) →
      ∃ sf : State, GuardedRunsLe regions s sf
          (k * (22 + 9 * max FP_L_B outL) + 4)
          (k * (22 + 9 * max FP_L_B outL) + 4) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * 911) ∧
        FPRegs lay sf ∧
        (∀ t (ht : t < k), getS sf (lay.outBase + 8 * (t * outL)) outL = v ⟨t, ht⟩) := by
  have hhdr := lay.hdr_ok
  have hs104r := hhdr.toRead.word (show 13 < 32 by decide)
  have hs120r := hhdr.toRead.word (show 15 < 32 by decide)
  have hk_lt63 : k < 2 ^ 63 := by have := lay.hkN; have := p.hN_lt; omega
  have hLB_lt60 : FP_L_B < 2 ^ 60 := by have := p.hLB_lt_Btmp; have := p.hLBtmp_le_W; have := p.hW_lt; omega
  have houtL_lt60 : outL < 2 ^ 60 := by have := lay.houtL_lt; omega
  intro s hpc hregs h104 h120 hB0
  obtain ⟨s1, r1, hpc1, hm1, hx15_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 895) (addr := lay.sb + 104) (by omega) hpc dec_895
    (by rw [hregs.hx21, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hs104r.1 hs104r.2.1 hs104r.2.2 (by decide)
  have hx15_1' : s1.getReg .x15 = BitVec.ofNat 64 outL := hx15_1.trans h104
  obtain ⟨s2, r2, hpc2, hm2, hx16_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 896) (addr := lay.sb + 120) (by omega) hpc1 dec_896
    (by rw [(hr1 .x21 (by decide)).trans hregs.hx21, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120r.1 hs120r.2.1 hs120r.2.2 (by decide)
  have hx16_2' : s2.getReg .x16 = BitVec.ofNat 64 lay.outBase := by
    rw [hx16_2, rdW_of_mem_eq hm1]; exact h120
  obtain ⟨s3, r3, hpc3, hm3, hx14_3, hr3⟩ := step_li_nat_ex (regions := regions) (s := s2)
    (idx := 897) (rd := .x14) (rd_nat := 0)
    (by omega) hpc2 dec_897 (by decide) (by decide) (by decide)
  have hregs_s3 : FPRegs lay s3 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x14 ∧ r ≠ .x16 ∧ r ≠ .x15 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr3 r hne.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.2.2))) hregs
  have hx15_s3 : s3.getReg .x15 = BitVec.ofNat 64 outL :=
    (hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans hx15_1')
  have hx16_s3 : s3.getReg .x16 = BitVec.ofNat 64 lay.outBase :=
    (hr3 .x16 (by decide)).trans hx16_2'
  obtain ⟨sf, rf, hpcf, hregsf, hdonef⟩ := out_c_loop_step lay p v hv_fit hk_lt63 houtL_lt60 hLB_lt60
    k 0 s3 (by omega) hpc3 hregs_s3 hx14_3 hx15_s3 hx16_s3
    (fun t ht => by rw [getS_of_mem_eq (hm3.trans (hm2.trans hm1)) _ _]; exact hB0 t ht)
    (fun t ht => by omega)
  have hsetup := ((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo
    (GuardedRunsLe.of_exact r3)
  refine ⟨sf, (hsetup.thenDo rf).mono (by omega) (by omega), hpcf, hregsf, hdonef⟩

set_option maxHeartbeats 2400000 in
/-- Complete end-to-end verified RV64IM execution of 2-stage Progressive `fplll_main` (`0`, `1321..1786` -> `ECALL`)!
Handles BOTH `k = 1` and `2 ≤ k ≤ FP_N` (in-place `reuse-io` transpose + Stage 1 `976` + Stage 2 `997` with per-index `bD(j)` budgets). -/
theorem run_fplll_main {regions : MemoryRegions} {k inL outL : Nat}
    (lay : FPLayout regions k inL outL) (p1 p2 : FPParams) (B0 : Fin k → Fin k → Int)
    {s0 : State} {sw1 sw2 : Nat → Nat}
    (hp1_del : p1.delta_num = 233) (hp2_del : p2.delta_num = 233)
    (hp12_M : p1.M_sq_0 = p2.M_sq_0) (hp12_S1 : p1.S1_nat = p2.S1_nat)
    (hp12_alpha : p1.alpha = p2.alpha)
    (hdet0 : (Matrix.of B0).det ≠ 0)
    (hrows0 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p1.M_sq_0)
    (hbD1 : 2 ≤ k → ∀ j, 1 ≤ j → j < k →
      (p1.d_swap_num : ℚ) ^ sw1 j * (bD (gramMat B0) j : ℚ) < (p1.d_swap_den : ℚ) ^ sw1 j)
    (hbD2 : 2 ≤ k → ∀ B1 : Fin k → Fin k → Int,
      SameRowLat B1 B0 → (Matrix.of B1).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ p1.alpha * gsSqQ B1 (a + 1) (by omega)) →
      ∃ bDmin : Nat → ℚ, (∀ j, 1 ≤ j → j < k → 0 < bDmin j) ∧
        (∀ B' : Fin k → Fin k → Int, SameRowLat B' B1 → (Matrix.of B').det ≠ 0 →
          ∀ j, 1 ≤ j → j < k → bDmin j ≤ (bD (gramMat B') j : ℚ)) ∧
        (∀ j, 1 ≤ j → j < k →
          (p2.d_swap_num : ℚ) ^ sw2 j * (bD (gramMat B1) j : ℚ) <
            (p2.d_swap_den : ℚ) ^ sw2 j * bDmin j))
    (hout_fit : ∀ Bf : Fin k → Fin k → Int, SameRowLat Bf B0 → (Matrix.of Bf).det ≠ 0 →
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ p2.alpha * gsSqQ Bf (a + 1) (by omega)) →
      ∀ c : Fin k, -(2 ^ (64 * outL - 1) : Int) ≤ Bf ⟨0, by have := lay.hk1; omega⟩ c ∧
        Bf ⟨0, by have := lay.hk1; omega⟩ c < 2 ^ (64 * outL - 1))
    (hpc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 0))
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 lay.inBase)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 lay.outBase)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s0.getReg .x13 = BitVec.ofNat 64 inL)
    (hx14 : s0.getReg .x14 = BitVec.ofNat 64 outL)
    (hx15 : s0.getReg .x15 = BitVec.ofNat 64 (lay.sb + 8 * k * outL))
    (houtL2 : outL ≤ 2)
    (hin_mem : ∀ r u (hr : r < k) (hu : u < k),
      getS s0 (lay.inBase + 8 + 8 * ((k * u + r) * inL)) inL = B0 ⟨r, hr⟩ ⟨u, hu⟩) :
    ∃ (sf : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions s0 sf
        (cyMain2 k outL sw1 sw2)
        (cyMain2 k outL sw1 sw2) ∧
      fetch image sf = some (.base .ECALL) ∧
      sf.getReg .x5 = 1#64 ∧
      sf.getReg .x10 = 0#64 ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ p2.alpha * gsSqQ Bf (a + 1) (by omega)) ∧
      (∀ c (hc : c < k), getS sf (lay.outBase + 8 * (c * outL)) outL = Bf ⟨0, by have := lay.hk1; omega⟩ ⟨c, hc⟩) := by
  have hsb_lt := lay.sb_lt_pow64
  have hk1 := lay.hk1
  have hkN := lay.hkN
  have hhdr := lay.hdr_ok
  have hs48w := hhdr.word (show 6 < 32 by decide)
  have hs96w := hhdr.word (show 12 < 32 by decide)
  have hs104w := hhdr.word (show 13 < 32 by decide)
  have hs112w := hhdr.word (show 14 < 32 by decide)
  have hs120w := hhdr.word (show 15 < 32 by decide)
  have hs232w := hhdr.word (show 29 < 32 by decide)
  have hs240w := hhdr.word (show 30 < 32 by decide)
  have hW_pos : 0 < FP_L_W := by have := p1.hP_lt_W; omega
  have hW_lt : FP_L_W < 2 ^ 10 := p1.hW_lt
  have hk_lt63 : k < 2 ^ 63 := by have := p1.hN_lt; omega
  have hk_lt61 : k < 2 ^ 61 := by have := p1.hN_lt; omega
  -- 0..4: trampoline J+4; SLLI x5,x12,3; MUL x5,x5,x14; SUB x15,x15,x5; J 1321
  obtain ⟨j0, rj0, hpj0, hmj0, hrj0⟩ := step_j_ex (regions := regions) (s := s0)
    (idx := 0) (target := 1) (by omega) hpc dec_0
    (pc_jal_fwd (idx := 0) (off := 4) (target := 1) (by decide) (by decide))
  obtain ⟨j1, rj1, hpj1, hmj1, hx5_j1, hrj1⟩ := step_slli3_nat_ex (regions := regions) (s := j0)
    (idx := 1) (a := k) (rd := .x5) (rs1 := .x12) (by omega) hpj0 dec_1
    ((hrj0 .x12).trans hx12) hk_lt61 (by decide)
  obtain ⟨j2, rj2, hpj2, hmj2, hx5_j2, hrj2⟩ := step_mul_nat_ex (regions := regions) (s := j1)
    (idx := 2) (a := 8 * k) (b := outL) (rd := .x5) (rs1 := .x5) (rs2 := .x14)
    (by omega) hpj1 dec_2 hx5_j1
    ((hrj1 .x14 (by decide)).trans ((hrj0 .x14).trans hx14)) (by decide)
  have hx15_j2 : j2.getReg .x15 = BitVec.ofNat 64 (lay.sb + 8 * k * outL) :=
    (hrj2 .x15 (by decide)).trans ((hrj1 .x15 (by decide)).trans ((hrj0 .x15).trans hx15))
  have h8ko_lt : lay.sb + 8 * k * outL < 2 ^ 64 := by
    have hkout : k * outL ≤ k * 2 := Nat.mul_le_mul_left k houtL2
    have hscr : k * outL ≤ 32 + 21 * FP_L_W +
        3 * k * FP_L_W + ((k - 1) * (k - 2) / 2) * FP_L_MU + k * FP_L_W := by
      unfold FP_L_W FP_L_MU
      omega
    have h8k := Nat.mul_le_mul_left 8 hscr
    have hsb := lay.hsb_lt
    rw [Nat.mul_assoc]
    omega
  have hsubeq : lay.sb + 8 * k * outL - 8 * k * outL = lay.sb := by omega
  obtain ⟨j3, rj3, hpj3, hmj3, hx15_j3, hrj3⟩ := step_sub_nat_ex (regions := regions) (s := j2)
    (idx := 3) (a := lay.sb + 8 * k * outL) (b := 8 * k * outL) (rd := .x15) (rs1 := .x15) (rs2 := .x5)
    (by omega) hpj2 dec_3 hx15_j2 hx5_j2 (by omega) (by omega) (by decide)
  have hx15_j3' : j3.getReg .x15 = BitVec.ofNat 64 lay.sb := by
    rw [hx15_j3, hsubeq]
  obtain ⟨m0, rm0, hpcm0, hmm0_raw, hrm0_raw⟩ := step_j_ex (regions := regions) (s := j3)
    (idx := 4) (target := 843) (by omega) hpj3 dec_4
    (pc_jal_fwd (idx := 4) (off := 3356) (target := 843) (by decide) (by decide))
  have hrm0 : ∀ r, r ≠ .x5 → r ≠ .x15 → m0.getReg r = s0.getReg r := fun r h5 h15 =>
    (hrm0_raw r).trans ((hrj3 r h15).trans ((hrj2 r h5).trans ((hrj1 r h5).trans (hrj0 r))))
  have hx15_m0 : m0.getReg .x15 = BitVec.ofNat 64 lay.sb := (hrm0_raw .x15).trans hx15_j3'
  have hmm0 : m0.mem = s0.mem := hmm0_raw.trans (hmj3.trans (hmj2.trans (hmj1.trans hmj0)))
  -- 1321..1324: save inBase, outBase, inL, outL into sb + 112, 120, 96, 104
  obtain ⟨m1, rm1, hpcm1, hwr_m1, hfr_m1, hrm1⟩ := step_sd_ex (regions := regions) (s := m0)
    (idx := 843) (addr := lay.sb + 112) (by omega) hpcm0 dec_843
    (by rw [hx15_m0, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    hs112w.1 hs112w.2.1 hs112w.2.2
  obtain ⟨m2, rm2, hpcm2, hwr_m2, hfr_m2, hrm2⟩ := step_sd_ex (regions := regions) (s := m1)
    (idx := 844) (addr := lay.sb + 120) (by omega) hpcm1 dec_844
    (by rw [(hrm1 .x15).trans hx15_m0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    hs120w.1 hs120w.2.1 hs120w.2.2
  obtain ⟨m3, rm3, hpcm3, hwr_m3, hfr_m3, hrm3⟩ := step_sd_ex (regions := regions) (s := m2)
    (idx := 845) (addr := lay.sb + 96) (by omega) hpcm2 dec_845
    (by rw [(hrm2 .x15).trans ((hrm1 .x15).trans hx15_m0), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    hs96w.1 hs96w.2.1 hs96w.2.2
  obtain ⟨m4, rm4, hpcm4, hwr_m4, hfr_m4, hrm4⟩ := step_sd_ex (regions := regions) (s := m3)
    (idx := 846) (addr := lay.sb + 104) (by omega) hpcm3 dec_846
    (by rw [(hrm3 .x15).trans ((hrm2 .x15).trans ((hrm1 .x15).trans hx15_m0)), show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    hs104w.1 hs104w.2.1 hs104w.2.2
  have hrm4_s0 : ∀ r, r ≠ .x5 → r ≠ .x15 → m4.getReg r = s0.getReg r := fun r h5 h15 =>
    (hrm4 r).trans ((hrm3 r).trans ((hrm2 r).trans ((hrm1 r).trans (hrm0 r h5 h15))))
  have hx15_m4 : m4.getReg .x15 = BitVec.ofNat 64 lay.sb :=
    (hrm4 .x15).trans ((hrm3 .x15).trans ((hrm2 .x15).trans ((hrm1 .x15).trans hx15_m0)))
  have hmem_m4_s0 : MemExcept s0 m4 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) := by
    have h1 : MemExcept m0 m1 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m1 a ha (fun heq => hn (by subst heq; right; right; left; rfl))
    have h2 : MemExcept m1 m2 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m2 a ha (fun heq => hn (by subst heq; right; right; right; rfl))
    have h3 : MemExcept m2 m3 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m3 a ha (fun heq => hn (by subst heq; left; rfl))
    have h4 : MemExcept m3 m4 (fun a => a = lay.sb + 96 ∨ a = lay.sb + 104 ∨ a = lay.sb + 112 ∨ a = lay.sb + 120) :=
      fun a ha hn => hfr_m4 a ha (fun heq => hn (by subst heq; right; left; rfl))
    exact (((MemExcept.of_mem_eq hmm0 _).trans h1).trans h2).trans (h3.trans h4)
  have h104_m4 : rdW m4 (lay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hwr_m4, (hrm3 .x14).trans ((hrm2 .x14).trans ((hrm1 .x14).trans ((hrm0 .x14 (by decide) (by decide)).trans hx14)))]
  have h120_m4 : rdW m4 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase := by
    rw [hfr_m4 (lay.sb + 120) (by omega) (by omega), hfr_m3 (lay.sb + 120) (by omega) (by omega),
        hwr_m2, (hrm1 .x11).trans ((hrm0 .x11 (by decide) (by decide)).trans hx11)]
  -- 1325..1343: initialize all 12 FPRegs (`reuse-io`: x19 = inBase + 8, x20 = tb + 21*40, x27 = 8*k)
  obtain ⟨r1, rr1, hpcr1, hmr1, hx8_r1, hrr1⟩ := step_addi_nat_ex (regions := regions) (idx := 847) (rd := .x8) (off := 0)
    (by omega) hpcm4 dec_847 ((hrm4_s0 .x12 (by decide) (by decide)).trans hx12) (by decide) (by decide) (by decide)
  obtain ⟨r2, rr2, hpcr2, hmr2, hx9_r2, hrr2⟩ := step_li_nat_ex (regions := regions) (idx := 848) (rd := .x9) (rd_nat := FP_L_W)
    (by omega) hpcr1 dec_848 (by decide) (by decide) (by decide)
  obtain ⟨r3, rr3, hpcr3, hmr3, hx18_r3, hrr3⟩ := step_slli3_nat_ex (regions := regions) (idx := 849) (rd := .x18)
    (by omega) hpcr2 dec_849 hx9_r2 (by omega) (by decide)
  obtain ⟨r4, rr4, hpcr4, hmr4, hx21_r4, hrr4⟩ := step_addi_nat_ex (regions := regions) (idx := 850) (rd := .x21) (off := 0)
    (by omega) hpcr3 dec_850 ((hrr3 .x15 (by decide)).trans ((hrr2 .x15 (by decide)).trans ((hrr1 .x15 (by decide)).trans hx15_m4)))
    (by decide) (by decide) (by decide)
  obtain ⟨r5, rr5, hpcr5, hmr5, hx22_r5, hrr5⟩ := step_addi_nat_ex (regions := regions) (idx := 851) (rd := .x22) (off := 256)
    (by omega) hpcr4 dec_851 (by simpa using hx21_r4) (by decide) (by decide) (by decide)
  obtain ⟨r6, rr6, hpcr6, hmr6, hx5_r6, hrr6⟩ := step_li_nat_ex (regions := regions) (idx := 852) (rd := .x5) (rd_nat := 21)
    (by omega) hpcr5 dec_852 (by decide) (by decide) (by decide)
  have hx18_r6 : r6.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr6 .x18 (by decide)).trans ((hrr5 .x18 (by decide)).trans ((hrr4 .x18 (by decide)).trans hx18_r3))
  obtain ⟨r7, rr7, hpcr7, hmr7, hx5_r7, hrr7⟩ := step_mul_nat_ex (regions := regions) (idx := 853) (rd := .x5)
    (by omega) hpcr6 dec_853 hx5_r6 hx18_r6 (by decide)
  have hDom : lay.sb + 256 + 21 * (8 * FP_L_W) = lay.dBase := by
    simp only [FPLayout.dBase, FPLayout.tb]; try ring
  obtain ⟨r8, rr8, hpcr8, hmr8, hx23_r8, hrr8⟩ := step_add_nat_ex (regions := regions) (idx := 854) (rd := .x23)
    (by omega) hpcr7 dec_854 ((hrr7 .x22 (by decide)).trans ((hrr6 .x22 (by decide)).trans hx22_r5)) hx5_r7 (by decide)
  have hx10_r8 : r8.getReg .x10 = BitVec.ofNat 64 lay.inBase :=
    (hrr8 .x10 (by decide)).trans ((hrr7 .x10 (by decide)).trans ((hrr6 .x10 (by decide)).trans ((hrr5 .x10 (by decide)).trans
      ((hrr4 .x10 (by decide)).trans ((hrr3 .x10 (by decide)).trans ((hrr2 .x10 (by decide)).trans ((hrr1 .x10 (by decide)).trans ((hrm4_s0 .x10 (by decide) (by decide)).trans hx10))))))))
  obtain ⟨r9, rr9, hpcr9, hmr9, hx19_r9, hrr9⟩ := step_addi_nat_ex (regions := regions) (idx := 855) (rd := .x19) (off := 8)
    (by omega) hpcr8 dec_855 hx10_r8 (by decide) (by decide) (by decide)
  have hx8_r9 : r9.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr9 .x8 (by decide)).trans ((hrr8 .x8 (by decide)).trans ((hrr7 .x8 (by decide)).trans ((hrr6 .x8 (by decide)).trans
      ((hrr5 .x8 (by decide)).trans ((hrr4 .x8 (by decide)).trans ((hrr3 .x8 (by decide)).trans ((hrr2 .x8 (by decide)).trans (by simpa using hx8_r1))))))))
  obtain ⟨r10, rr10, hpcr10, hmr10, hx27_r10, hrr10⟩ := step_slli3_nat_ex (regions := regions) (idx := 856) (rd := .x27)
    (by omega) hpcr9 dec_856 hx8_r9 hk_lt61 (by decide)
  obtain ⟨r11, rr11, hpcr11, hmr11, _, hrr11⟩ := step_li_nat_ex (regions := regions) (idx := 857) (rd := .x5) (rd_nat := 0)
    (by omega) hpcr10 dec_857 (by decide) (by decide) (by decide)
  obtain ⟨r12, rr12, hpcr12, hmr12, _, hrr12⟩ := step_li_nat_ex (regions := regions) (idx := 858) (rd := .x5) (rd_nat := 0)
    (by omega) hpcr11 dec_858 (by decide) (by decide) (by decide)
  have hx18_r12 : r12.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr12 .x18 (by decide)).trans ((hrr11 .x18 (by decide)).trans ((hrr10 .x18 (by decide)).trans ((hrr9 .x18 (by decide)).trans
      ((hrr8 .x18 (by decide)).trans ((hrr7 .x18 (by decide)).trans hx18_r6)))))
  obtain ⟨r13, rr13, hpcr13, hmr13, hx5_r13_0, hrr13⟩ := step_add_nat_ex (regions := regions) (idx := 859) (rd := .x5)
    (by omega) hpcr12 dec_859 (by rw [getReg_x0]) hx18_r12 (by decide)
  have hx5_r13 : r13.getReg .x5 = BitVec.ofNat 64 (8 * FP_L_W) := by simpa using hx5_r13_0
  have hx8_r13 : r13.getReg .x8 = BitVec.ofNat 64 k :=
    (hrr13 .x8 (by decide)).trans ((hrr12 .x8 (by decide)).trans ((hrr11 .x8 (by decide)).trans ((hrr10 .x8 (by decide)).trans hx8_r9)))
  obtain ⟨r14, rr14, hpcr14, hmr14, hx5_r14, hrr14⟩ := step_mul_nat_ex (regions := regions) (idx := 860) (rd := .x5)
    (by omega) hpcr13 dec_860 hx8_r13 hx5_r13 (by decide)
  have hx23_r14 : r14.getReg .x23 = BitVec.ofNat 64 (lay.sb + 256 + 21 * (8 * FP_L_W)) :=
    (hrr14 .x23 (by decide)).trans ((hrr13 .x23 (by decide)).trans ((hrr12 .x23 (by decide)).trans ((hrr11 .x23 (by decide)).trans
      ((hrr10 .x23 (by decide)).trans ((hrr9 .x23 (by decide)).trans hx23_r8)))))
  obtain ⟨r15, rr15, hpcr15, hmr15, hx24_r15, hrr15⟩ := step_add_nat_ex (regions := regions) (idx := 861) (rd := .x24)
    (by omega) hpcr14 dec_861 hx23_r14 hx5_r14 (by decide)
  obtain ⟨r16, rr16, hpcr16, hmr16, hx20_r16_0, hrr16⟩ := step_add_nat_ex (regions := regions) (idx := 862) (rd := .x20)
    (by omega) hpcr15 dec_862 hx24_r15 (by rw [getReg_x0]) (by decide)
  have hx20_r16 : r16.getReg .x20 = BitVec.ofNat 64 (lay.sb + 256 + 21 * (8 * FP_L_W) + k * (8 * FP_L_W)) := by simpa using hx20_r16_0
  have hx18_r16 : r16.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hrr16 .x18 (by decide)).trans ((hrr15 .x18 (by decide)).trans ((hrr14 .x18 (by decide)).trans ((hrr13 .x18 (by decide)).trans hx18_r12)))
  have hx5_r16 : r16.getReg .x5 = BitVec.ofNat 64 (k * (8 * FP_L_W)) :=
    (hrr16 .x5 (by decide)).trans ((hrr15 .x5 (by decide)).trans hx5_r14)
  have hx24_r16 : r16.getReg .x24 = BitVec.ofNat 64 (lay.sb + 256 + 21 * (8 * FP_L_W) + k * (8 * FP_L_W)) :=
    (hrr16 .x24 (by decide)).trans hx24_r15
  obtain ⟨r17, rr17, hpcr17, hmr17, hx25_r17, hrr17⟩ := step_add_nat_ex (regions := regions) (idx := 863) (rd := .x25)
    (by omega) hpcr16 dec_863 hx24_r16 hx5_r16 (by decide)
  obtain ⟨r18, rr18, hpcr18, hmr18, hx26_r18, hrr18⟩ := step_add_nat_ex (regions := regions) (idx := 864) (rd := .x26)
    (by omega) hpcr17 dec_864 hx25_r17 ((hrr17 .x5 (by decide)).trans hx5_r16) (by decide)
  obtain ⟨r19, rr19, hpcr19, hmr19, hx5_r19, hrr19⟩ := step_li_nat_ex (regions := regions) (idx := 865) (rd := .x5) (rd_nat := 0)
    (by omega) hpcr18 dec_865 (by decide) (by decide) (by decide)
  have hmr19_m4 : r19.mem = m4.mem :=
    hmr19.trans (hmr18.trans (hmr17.trans (hmr16.trans (hmr15.trans (hmr14.trans (hmr13.trans (hmr12.trans (hmr11.trans
      (hmr10.trans (hmr9.trans (hmr8.trans (hmr7.trans (hmr6.trans (hmr5.trans (hmr4.trans (hmr3.trans (hmr2.trans hmr1)))))))))))))))))
  have hregs_r19 : FPRegs lay r19 := {
    hx8  := (hrr19 .x8 (by decide)).trans ((hrr18 .x8 (by decide)).trans ((hrr17 .x8 (by decide)).trans ((hrr16 .x8 (by decide)).trans ((hrr15 .x8 (by decide)).trans ((hrr14 .x8 (by decide)).trans hx8_r13)))))
    hx9  := (hrr19 .x9 (by decide)).trans ((hrr18 .x9 (by decide)).trans ((hrr17 .x9 (by decide)).trans ((hrr16 .x9 (by decide)).trans ((hrr15 .x9 (by decide)).trans ((hrr14 .x9 (by decide)).trans ((hrr13 .x9 (by decide)).trans ((hrr12 .x9 (by decide)).trans ((hrr11 .x9 (by decide)).trans ((hrr10 .x9 (by decide)).trans ((hrr9 .x9 (by decide)).trans ((hrr8 .x9 (by decide)).trans ((hrr7 .x9 (by decide)).trans ((hrr6 .x9 (by decide)).trans ((hrr5 .x9 (by decide)).trans ((hrr4 .x9 (by decide)).trans ((hrr3 .x9 (by decide)).trans hx9_r2))))))))))))))))
    hx18 := (((hrr19 .x18 (by decide)).trans (hrr18 .x18 (by decide))).trans (hrr17 .x18 (by decide))).trans hx18_r16
    hx19 := ((hrr19 .x19 (by decide)).trans ((hrr18 .x19 (by decide)).trans ((hrr17 .x19 (by decide)).trans ((hrr16 .x19 (by decide)).trans ((hrr15 .x19 (by decide)).trans ((hrr14 .x19 (by decide)).trans ((hrr13 .x19 (by decide)).trans ((hrr12 .x19 (by decide)).trans ((hrr11 .x19 (by decide)).trans ((hrr10 .x19 (by decide)).trans hx19_r9)))))))))).trans (by simp [FPLayout.bBase])
    hx20 := (((hrr19 .x20 (by decide)).trans (hrr18 .x20 (by decide))).trans (hrr17 .x20 (by decide))).trans (hx20_r16.trans (by rw [show lay.sb + 256 + 21 * (8 * FP_L_W) + k * (8 * FP_L_W) = lay.btmpBase by simp only [FPLayout.btmpBase, FPLayout.tb]; try ring]))
    hx21 := ((hrr19 .x21 (by decide)).trans ((hrr18 .x21 (by decide)).trans ((hrr17 .x21 (by decide)).trans ((hrr16 .x21 (by decide)).trans ((hrr15 .x21 (by decide)).trans ((hrr14 .x21 (by decide)).trans ((hrr13 .x21 (by decide)).trans ((hrr12 .x21 (by decide)).trans ((hrr11 .x21 (by decide)).trans ((hrr10 .x21 (by decide)).trans ((hrr9 .x21 (by decide)).trans ((hrr8 .x21 (by decide)).trans ((hrr7 .x21 (by decide)).trans ((hrr6 .x21 (by decide)).trans ((hrr5 .x21 (by decide)).trans hx21_r4))))))))))))))).trans (by simp)
    hx22 := ((hrr19 .x22 (by decide)).trans ((hrr18 .x22 (by decide)).trans ((hrr17 .x22 (by decide)).trans ((hrr16 .x22 (by decide)).trans ((hrr15 .x22 (by decide)).trans ((hrr14 .x22 (by decide)).trans ((hrr13 .x22 (by decide)).trans ((hrr12 .x22 (by decide)).trans ((hrr11 .x22 (by decide)).trans ((hrr10 .x22 (by decide)).trans ((hrr9 .x22 (by decide)).trans ((hrr8 .x22 (by decide)).trans ((hrr7 .x22 (by decide)).trans ((hrr6 .x22 (by decide)).trans hx22_r5)))))))))))))).trans (by simp [FPLayout.tb])
    hx23 := ((((((((((((hrr19 .x23 (by decide)).trans (hrr18 .x23 (by decide))).trans (hrr17 .x23 (by decide))).trans (hrr16 .x23 (by decide))).trans (hrr15 .x23 (by decide))).trans (hrr14 .x23 (by decide))).trans (hrr13 .x23 (by decide))).trans (hrr12 .x23 (by decide))).trans (hrr11 .x23 (by decide))).trans (hrr10 .x23 (by decide))).trans (hrr9 .x23 (by decide))).trans hx23_r8).trans (by rw [hDom])
    hx24 := ((((hrr19 .x24 (by decide)).trans (hrr18 .x24 (by decide))).trans (hrr17 .x24 (by decide))).trans (hrr16 .x24 (by decide))).trans (hx24_r15.trans (by rw [show lay.sb + 256 + 21 * (8 * FP_L_W) + k * (8 * FP_L_W) = lay.rBase by simp only [FPLayout.rBase, FPLayout.dBase, FPLayout.tb]; try ring]))
    hx25 := ((hrr19 .x25 (by decide)).trans (hrr18 .x25 (by decide))).trans (hx25_r17.trans (by rw [show lay.sb + 256 + 21 * (8 * FP_L_W) + k * (8 * FP_L_W) + k * (8 * FP_L_W) = lay.muRowBase by simp only [FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.tb]; try ring]))
    hx26 := ((hrr19 .x26 (by decide)).trans hx26_r18).trans (by rw [show lay.sb + 256 + 21 * (8 * FP_L_W) + k * (8 * FP_L_W) + k * (8 * FP_L_W) + k * (8 * FP_L_W) = lay.muBase by simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase, FPLayout.tb]; try ring])
    hx27 := ((hrr19 .x27 (by decide)).trans ((hrr18 .x27 (by decide)).trans ((hrr17 .x27 (by decide)).trans ((hrr16 .x27 (by decide)).trans ((hrr15 .x27 (by decide)).trans ((hrr14 .x27 (by decide)).trans ((hrr13 .x27 (by decide)).trans ((hrr12 .x27 (by decide)).trans ((hrr11 .x27 (by decide)).trans hx27_r10))))))))).trans (by congr 1) }
  -- 1344..1349: bi_set_i64(slot 20, 1, FP_L_W) -> T_ONE := 1
  obtain ⟨t1, rt1, hpct1, hmt1, hx10_t1, hrt1⟩ := step_li_nat_ex (regions := regions) (idx := 866) (rd := .x10) (rd_nat := 20)
    (by omega) hpcr19 dec_866 (by decide) (by decide) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx10_t2, hrt2⟩ := step_mul_nat_ex (regions := regions) (idx := 867) (rd := .x10)
    (by omega) hpct1 dec_867 hx10_t1 ((hrt1 .x18 (by decide)).trans hregs_r19.hx18) (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx10_t3, hrt3⟩ := step_add_nat_ex (regions := regions) (idx := 868) (rd := .x10)
    (by omega) hpct2 dec_868 ((hrt2 .x22 (by decide)).trans ((hrt1 .x22 (by decide)).trans hregs_r19.hx22)) hx10_t2 (by decide)
  obtain ⟨t4, rt4, hpct4, hmt4, hx11_t4, hrt4⟩ := step_li_nat_ex (regions := regions) (idx := 869) (rd := .x11) (rd_nat := 1)
    (by omega) hpct3 dec_869 (by decide) (by decide) (by decide)
  obtain ⟨t5, rt5, hpct5, hmt5, hx12_t5, hrt5⟩ := step_addi_nat_ex (regions := regions) (idx := 870) (rd := .x12) (off := 0)
    (by omega) hpct4 dec_870
    ((hrt4 .x9 (by decide)).trans ((hrt3 .x9 (by decide)).trans ((hrt2 .x9 (by decide)).trans ((hrt1 .x9 (by decide)).trans hregs_r19.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨t6, rt6, hpct6, hmt6, hx1_t6, hrt6⟩ := step_jal_ex (regions := regions) (s := t5)
    (idx := 871) (target := 23) (rd := .x1) (by omega) hpct5 dec_871
    (pc_jal_bwd (idx := 871) (off := 2093760) (target := 23) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hmt6_m4 : t6.mem = m4.mem := (hmt6.trans (hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))))).trans hmr19_m4
  have hregs_t6 : FPRegs lay t6 :=
    FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x1 := by
        rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hrt6 r hne.2.2.2).trans ((hrt5 r hne.2.2.1).trans ((hrt4 r hne.2.1).trans
        ((hrt3 r hne.1).trans ((hrt2 r hne.1).trans (hrt1 r hne.1)))))) hregs_r19
  have hslot20_ok : BufOk regions (lay.slot 20) FP_L_W true := by simpa using lay.slot_ok (idx := 20) (w := 1) (by decide)
  obtain ⟨t7, rt7, hpct7, hreg_t7, hmem_t7, hset_t7⟩ := run_bi_set_i64 (regions := regions) (s := t6)
    (dst := lay.slot 20) (L := FP_L_W) (ret := 872) (val := BitVec.ofNat 64 1)
    hslot20_ok hW_pos (by omega) (by omega) hpct6 hx1_t6
    (((hrt6 .x10 (by decide)).trans ((hrt5 .x10 (by decide)).trans ((hrt4 .x10 (by decide)).trans hx10_t3))).trans (by simp [FPLayout.slot]))
    ((hrt6 .x11 (by decide)).trans ((hrt5 .x11 (by decide)).trans hx11_t4))
    ((hrt6 .x12 (by decide)).trans (by simpa using hx12_t5))
  have hregs_t7 : FPRegs lay t7 := FPRegs.of_leaf hreg_t7 hregs_t6
  have htone_t7 : getS t7 (lay.slot 20) FP_L_W = 1 := by rw [hset_t7]; decide
  -- 1350..1369: in-place transpose inside `regions.input` (`ADDI x5, x0, 0`; `in_swap_i_loop`)
  obtain ⟨t8, rt8, hpct8, hmt8, hx5_t8, hrt8⟩ := step_li_nat_ex (regions := regions) (idx := 872) (rd := .x5) (rd_nat := 0)
    (by omega) hpct7 dec_872 (by decide) (by decide) (by decide)
  have hregs_t8 : FPRegs lay t8 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hrt8 r hne5) hregs_t7
  have hmem_t8_m4 : MemExcept m4 t8 (fun a => InRange a (lay.slot 20) (lay.slot 20 + 8 * FP_L_W)) :=
    ((MemExcept.of_mem_eq hmt6_m4 _).trans (MemExcept.of_memOnlyIn_range hmem_t7)).trans
      (MemExcept.of_mem_eq hmt8 _)
  obtain ⟨u1, ru1, hpcu1, hregs_u1, hmem_u1, hB0_u1⟩ := in_swap_i_loop lay p1 B0 k 0 t8 (by omega) hpct8 hregs_t8 hx5_t8
    (fun r u hr hu => by
      rw [hmem_t8_m4.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun w hw => by
            have hlt_sb := lay.bAddr_lt_sb hr hu hw
            simp only [InRange, FPLayout.slot, FPLayout.tb]; omega),
          hmem_m4_s0.getS_eq (lay.bAddr_ok hr hu).lt_pow64 (fun w hw => by
            have hlt_sb := lay.bAddr_lt_sb hr hu hw; omega)]
      have h1 := hin_mem u r hu hr
      have heq_addr : lay.inBase + 8 + 8 * ((k * r + u) * inL) = lay.bAddr r u := by
        have hL : inL = 1 := lay.hinLB_eq
        simp only [FPLayout.bAddr, FPLayout.bBase, FPLayout.bStride, hL, FP_L_B]; ring
      have h2 : getS s0 (lay.bAddr r u) FP_L_B = B0 ⟨u, hu⟩ ⟨r, hr⟩ :=
        (congrArg (getS s0 (lay.bAddr r u)) lay.hinLB_eq).symm.trans (by rw [← heq_addr]; exact h1)
      rw [h2]; unfold inSwapState; simp)
  have h104_u1 : rdW u1 (lay.sb + 104) = BitVec.ofNat 64 outL := by
    rw [hmem_u1.rdW_eq (by omega) (Or.inr (by have := lay.bBase_end_le_sb; omega)),
        hmem_t8_m4 (lay.sb + 104) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h104_m4]
  have h120_u1 : rdW u1 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase := by
    rw [hmem_u1.rdW_eq (by omega) (Or.inr (by have := lay.bBase_end_le_sb; omega)),
        hmem_t8_m4 (lay.sb + 120) (by omega) (by simp only [InRange, FPLayout.slot, FPLayout.tb]; omega), h120_m4]
  have htone_u1 : getS u1 (lay.slot 20) FP_L_W = 1 := by
    rw [hmem_u1.getS_eq hslot20_ok.lt_pow64 (Or.inr (by have := lay.bBase_end_le_sb; simp only [FPLayout.slot, FPLayout.tb]; omega)),
        getS_of_mem_eq hmt8 _ _, htone_t7]
  -- 1382..1384: if k < 2 skip fplll_run, else J lbl_prog_lll (1474)
  obtain ⟨u2, ru2, hpcu2, hmu2, hx5_u2, hru2⟩ := step_li_nat_ex (regions := regions) (idx := 892) (rd := .x5) (rd_nat := 2)
    (by omega) hpcu1 dec_892 (by decide) (by decide) (by decide)
  have hx8_u2 : u2.getReg .x8 = BitVec.ofNat 64 k := (hru2 .x8 (by decide)).trans hregs_u1.hx8
  have hregs_u2 : FPRegs lay u2 :=
    FPRegs.of_sregs (fun r hr => by
      have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact hru2 r hne5) hregs_u1
  -- Merge k = 1 and k ≥ 2 into post-LLL state v1 at pc = 1385 (lbl_out_start)
  have hpost_lll : ∃ (v1 : State) (Bf : Fin k → Fin k → Int),
      GuardedRunsLe regions u2 v1
        (23 + cyFPLLLAt k sw1)
        (23 + cyFPLLLAt k sw1) ∧
      v1.pc = BitVec.ofNat 64 (4096 + 4 * lbl_out_start) ∧
      FPRegs lay v1 ∧
      rdW v1 (lay.sb + 104) = BitVec.ofNat 64 outL ∧
      rdW v1 (lay.sb + 120) = BitVec.ofNat 64 lay.outBase ∧
      SameRowLat Bf B0 ∧
      (Matrix.of Bf).det ≠ 0 ∧
      (∀ a (ha : a + 1 < k), gsSqQ Bf a (by omega) ≤ p2.alpha * gsSqQ Bf (a + 1) (by omega)) ∧
      (∀ c (hc : c < k), getS v1 (lay.bAddr 0 c) FP_L_B = Bf ⟨0, by omega⟩ ⟨c, hc⟩) := by
    by_cases hk2 : 2 ≤ k
    · -- Branch k ≥ 2: BLT not taken -> 1384 J lbl_prog_lll (1773) -> init invDBase -> Stage 1 (976) -> Stage 2 (997) -> 1385
      have hrows0_S1 : ∀ r (hr : r < k), rowSqQ B0 r hr ≤ p1.S1 ^ 2 := fun r hr => by
        have h1 : p1.M_sq_0 ≤ (1 + ((FP_N - 1 : Nat) : ℚ) * (251 / 500 : ℚ) ^ 2) * p1.M_sq_0 :=
          le_mul_of_one_le_left p1.hM_pos.le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))
        exact ((hrows0 r hr).trans h1).trans p1.hM_S1
      have hgs0_le : ∀ r (hr : r < k), gsSqQ B0 r hr ≤ p1.M_sq_0 := fun r hr => by
        have h1 := rowSqQ_eq_gsSqQ_add_sum B0 hdet0 hr
        have hsum_nn : 0 ≤ ∑ l : Fin r, (gsMuQ B0 r l.val hr (by omega)) ^ 2 * gsSqQ B0 l.val (by omega) :=
          Finset.sum_nonneg fun l _ => mul_nonneg (sq_nonneg _) (bStar_props B0 hdet0 l.val (by omega)).2.1.le
        linarith [hrows0 r hr]
      -- 1383: BLT not taken -> 1384; 1384: J 1773 (lbl_prog_lll)
      obtain ⟨u3, ru3, hpcu3, hmu3, hru3⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 893) (target := 894) (by omega) hpcu2 dec_893
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx8_u2, hx5_u2, bv64_bge_true_of_ge (i := k) (L := 2) hk2 hk_lt63, hpcu2, pc_add4]; rfl)
      obtain ⟨u4, ru4, hpcu4, hmu4, hru4⟩ := step_j_ex (regions := regions) (s := u3)
        (idx := 894) (target := 383) (by omega) hpcu3 dec_894
        (pc_jal_bwd (idx := 894) (off := 2095108) (target := 383) (by decide) (by decide) (by omega) (by omega))
      have hregs_u4 : FPRegs lay u4 := FPRegs.of_sregs (fun r _ => (hru4 r).trans (hru3 r)) hregs_u2
      -- 1773..1786: compute invDBase = muBase + 40 * ((k-1)*(k-2)/2), set delta, call fplll_run
      have hkk_lt64 : (k - 1) * (k - 2) < 2 ^ 64 := by
        have h1 : k < 2 ^ 20 := lt_of_le_of_lt hkN p1.hN_lt
        have : (k - 1) * (k - 2) ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
        omega
      obtain ⟨t1, rt1, ht1pc, ht1m, hx5_t1, ht1r⟩ := step_addi_neg1_ex (regions := regions) (idx := 383) (rd := .x5)
        (by omega) hpcu4 dec_383 hregs_u4.hx8 hk1 (by omega) (by decide)
      have hk1_pos : 1 ≤ k - 1 := by omega
      obtain ⟨t2, rt2, ht2pc, ht2m, hx6_t2, ht2r⟩ := step_addi_neg1_ex (regions := regions) (s := t1)
        (idx := 384) (rd := .x6) (by omega) ht1pc dec_384 hx5_t1 hk1_pos (by omega) (by decide)
      have hx5_t2 : t2.getReg .x5 = BitVec.ofNat 64 (k - 1) := (ht2r .x5 (by decide)).trans hx5_t1
      obtain ⟨t3, rt3, ht3pc, ht3m, hx5_t3, ht3r⟩ := step_mul_nat_ex (regions := regions) (s := t2)
        (idx := 385) (rd := .x5) (by omega) ht2pc dec_385 hx5_t2 hx6_t2 (by decide)
      obtain ⟨t4, rt4, ht4pc, ht4m, hx5_t4, ht4r⟩ := step_srli1_nat_ex (regions := regions) (s := t3)
        (idx := 386) (rd := .x5) (by omega) ht3pc dec_386 hx5_t3 hkk_lt64 (by decide)
      obtain ⟨t5, rt5, ht5pc, ht5m, hx6_t5, ht5r⟩ := step_li_nat_ex (regions := regions) (s := t4)
        (idx := 387) (rd := .x6) (rd_nat := 40) (by omega) ht4pc dec_387 (by decide) (by decide) (by decide)
      have hx5_t5 : t5.getReg .x5 = BitVec.ofNat 64 ((k - 1) * (k - 2) / 2) := (ht5r .x5 (by decide)).trans hx5_t4
      obtain ⟨t6, rt6, ht6pc, ht6m, hx5_t6, ht6r⟩ := step_mul_nat_ex (regions := regions) (s := t5)
        (idx := 388) (rd := .x5) (by omega) ht5pc dec_388 hx5_t5 hx6_t5 (by decide)
      obtain ⟨t7, rt7, ht7pc, ht7m, hx5_t7, ht7r⟩ := step_add_nat_ex (regions := regions) (s := t6)
        (idx := 389) (rd := .x5) (by omega) ht6pc dec_389
        ((ht6r .x26 (by decide)).trans ((ht5r .x26 (by decide)).trans ((ht4r .x26 (by decide)).trans ((ht3r .x26 (by decide)).trans ((ht2r .x26 (by decide)).trans ((ht1r .x26 (by decide)).trans hregs_u4.hx26))))))
        hx5_t6 (by decide)
      have hx21_t7 : t7.getReg .x21 = BitVec.ofNat 64 lay.sb :=
        (ht7r .x21 (by decide)).trans ((ht6r .x21 (by decide)).trans ((ht5r .x21 (by decide)).trans
          ((ht4r .x21 (by decide)).trans ((ht3r .x21 (by decide)).trans ((ht2r .x21 (by decide)).trans
            ((ht1r .x21 (by decide)).trans hregs_u4.hx21))))))
      obtain ⟨t8, rt8, ht8pc, hwr_t8, hfr_t8, ht8r⟩ := step_sd_ex (regions := regions) (s := t7)
        (idx := 390) (addr := lay.sb + 48) (by omega) ht7pc dec_390
        (by rw [hx21_t7, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
        hs48w.1 hs48w.2.1 hs48w.2.2
      have h48_t8 : rdW t8 (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
        rw [hwr_t8, hx5_t7]
        apply congrArg (BitVec.ofNat 64)
        simp [FPLayout.invDBase, FP_L_MU]
      obtain ⟨t9, rt9, ht9pc, ht9m, ht9r⟩ := step_j_ex (regions := regions) (s := t8)
        (idx := 391) (target := 394) (by omega) ht8pc dec_391
        (pc_jal_fwd (idx := 391) (off := 12) (target := 394) (by decide) (by decide))
      obtain ⟨a1, ra1, ha1pc, ha1m, hx5_a1, ha1r⟩ := step_li_nat_ex (regions := regions) (s := t9)
        (idx := 394) (rd := .x5) (rd_nat := 233) (by omega) ht9pc dec_394 (by decide) (by decide) (by decide)
      obtain ⟨a2, ra2, ha2pc, hwr_a2, hfr_a2, ha2r⟩ := step_sd_ex (regions := regions) (s := a1)
        (idx := 395) (addr := lay.sb + 240) (by omega) ha1pc dec_395
        (by rw [(ha1r .x21 (by decide)).trans ((ht9r .x21).trans ((ht8r .x21).trans hx21_t7)),
          show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
        hs240w.1 hs240w.2.1 hs240w.2.2
      obtain ⟨a3, ra3, ha3pc, ha3m, ha3r⟩ := step_j_ex (regions := regions) (s := a2)
        (idx := 396) (target := 392) (by omega) ha2pc dec_396
        (pc_jal_bwd (idx := 396) (off := 2097136) (target := 392) (by decide) (by decide) (by omega) (by omega))
      -- 1782: JAL x1, 967 (ret = 1783)
      obtain ⟨p1a, rp1a, hpcp1a, hmp1a, hx1_p1a, hrp1a⟩ := step_jal_ex (regions := regions) (s := a3)
        (idx := 392) (target := 543) (rd := .x1) (by omega) ha3pc dec_392
        (pc_jal_fwd (idx := 392) (off := 604) (target := 543) (by decide) (by decide)) (by decide)
      have hregs_p1a : FPRegs lay p1a :=
        FPRegs.of_sregs (fun r hr => by
          have hne5 : r ≠ .x5 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have hne6 : r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have hne1 : r ≠ .x1 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have h1 := hrp1a r hne1
          have h2 := ha3r r
          have h3 := ha2r r
          have h4 := ha1r r hne5
          have h5 := ht9r r
          have h6 := ht8r r
          have h7 := ht7r r hne5
          have h8 := ht6r r hne5
          have h9 := ht5r r hne6
          have h10 := ht4r r hne5
          have h11 := ht3r r hne5
          have h12 := ht2r r hne6
          have h13 := ht1r r hne5
          exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans (h10.trans (h11.trans (h12.trans h13)))))))))))
        ) hregs_u4
      have hm_t7_u1 : t7.mem = u1.mem :=
        ht7m.trans (ht6m.trans (ht5m.trans (ht4m.trans (ht3m.trans (ht2m.trans (ht1m.trans
          (hmu4.trans (hmu3.trans hmu2))))))))
      have hmem1 : MemExcept u1 t8 (fun a => a = lay.sb + 48 ∨ a = lay.sb + 240) :=
        (MemExcept.of_mem_eq hm_t7_u1 _).trans
          (fun a ha hn => hfr_t8 a ha (fun heq => hn (by subst heq; left; rfl)))
      have hmem2 : MemExcept t8 a2 (fun a => a = lay.sb + 48 ∨ a = lay.sb + 240) :=
        ((MemExcept.of_mem_eq ht9m _).trans (MemExcept.of_mem_eq ha1m _)).trans
          (fun a ha hn => hfr_a2 a ha (fun heq => hn (by subst heq; right; rfl)))
      have hmem_p1a_u1 : MemExcept u1 p1a (fun a => a = lay.sb + 48 ∨ a = lay.sb + 240) :=
        (hmem1.trans hmem2).trans
          ((MemExcept.of_mem_eq ha3m _).trans (MemExcept.of_mem_eq hmp1a _))
      have h48_p1a : rdW p1a (lay.sb + 48) = BitVec.ofNat 64 lay.invDBase := by
        rw [rdW_of_mem_eq hmp1a _, rdW_of_mem_eq ha3m _,
          hfr_a2 (lay.sb + 48) (by have := lay.sb_lt_pow64; omega) (by omega),
          rdW_of_mem_eq ha1m _, rdW_of_mem_eq ht9m _, hwr_t8, hx5_t7]
        apply congrArg (BitVec.ofNat 64)
        simp [FPLayout.invDBase, FP_L_MU]
      have h240_p1a : rdW p1a (lay.sb + 240) = BitVec.ofNat 64 p1.delta_num := by
        rw [rdW_of_mem_eq hmp1a _, rdW_of_mem_eq ha3m _, hwr_a2, hx5_a1, hp1_del]
      -- Stage 1: run_fplll_run with p1 (delta = 976/1000, bDmin = 1, ret = 1783)
      obtain ⟨w1, B1, MU1, D1, rw1, hpcw1, hregs_w1, hmem_w1, hlat1, hinv1, hgs1_le, hrows1_S1, hB1⟩ :=
        run_fplll_run lay p1 B0 (fun _ => 1) (fun _ _ _ => zero_lt_one)
          (fun B' _ hdet' j _ hjk => by exact_mod_cast bD_gram_pos B' hdet' (by omega))
          (sw := sw1) (ret := 393) hk2 (by omega) hdet0 hgs0_le hrows0_S1
          (fun j hj1 hjk => by simpa [mul_one] using hbD1 hk2 j hj1 hjk)
          hpcp1a hx1_p1a hregs_p1a h48_p1a
          h240_p1a
          (by rw [hmem_p1a_u1.getS_eq hslot20_ok.lt_pow64 (fun _ _ => by simp only [FPLayout.slot, FPLayout.tb]; omega)]; exact htone_u1)
          (fun r c hr hc => by rw [hmem_p1a_u1.getS_eq (lay.bAddr_ok hr hc).lt_pow64 (fun w hw => by have := lay.bAddr_lt_sb hr hc hw; omega)]; exact hB0_u1 r c hr hc)
      -- 1783: J 1385 (single-stage: skip stage-2 LLL)
      obtain ⟨v1, rv1_j, hpcv1, hmv1, hrv1⟩ := step_j_ex (regions := regions) (s := w1)
        (idx := 393) (target := 895) (by omega) hpcw1 dec_393
        (pc_jal_fwd (idx := 393) (off := 2008) (target := 895) (by decide) (by decide))
      have hregs_v1 : FPRegs lay v1 := FPRegs.of_sregs (fun r _ => hrv1 r) hregs_w1
      have hlov1_p2 : ∀ a (ha : a + 1 < k), gsSqQ B1 a (by omega) ≤ p2.alpha * gsSqQ B1 (a + 1) (by omega) := by
        intro a ha
        rw [← hp12_alpha]
        exact hinv1.hlov a ha
      have hr_invb := (((((((((((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).thenDo (GuardedRunsLe.of_exact rt6)).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact ra1)).thenDo (GuardedRunsLe.of_exact ra2)).thenDo (GuardedRunsLe.of_exact ra3)
      have hrun_s1 := (((GuardedRunsLe.of_exact ru3).thenDo (GuardedRunsLe.of_exact ru4)).thenDo hr_invb).thenDo (GuardedRunsLe.of_exact rp1a) |>.thenDo rw1
      have hrun_s2 := GuardedRunsLe.of_exact rv1_j
      refine ⟨v1, B1, (hrun_s1.thenDo hrun_s2).mono (by omega) (by omega),
        hpcv1, hregs_v1,
        by rw [rdW_of_mem_eq hmv1 _,
               hmem_w1 (lay.sb + 104) (by omega) (fun h => by rcases h with h|h; omega; exact not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) h),
               hmem_p1a_u1 (lay.sb + 104) (by omega) (by omega), h104_u1],
        by rw [rdW_of_mem_eq hmv1 _,
               hmem_w1 (lay.sb + 120) (by omega) (fun h => by rcases h with h|h; omega; exact not_fpllpLoopMod_hdr lay (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))) h),
               hmem_p1a_u1 (lay.sb + 120) (by omega) (by omega), h120_u1],
        hlat1, hinv1.hdet, hlov1_p2,
        fun c hc => by rw [getS_of_mem_eq hmv1 _ _]; exact hB1 0 c (by omega) hc⟩
    · -- Branch k = 1: BLT taken -> 1385 (lbl_out_start)
      have hk_eq1 : k = 1 := by omega
      obtain ⟨v1, rv1, hpcv1, hmv1, hrv1⟩ := step_br_ex (regions := regions) (s := u2)
        (idx := 893) (target := 895) (by omega) hpcu2 dec_893
        rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
        (by
          dsimp only [execInstrBr]
          rw [hx8_u2, hx5_u2, hk_eq1, show (BitVec.ofNat 64 1).slt (BitVec.ofNat 64 2) = true by decide, hpcu2]
          simp only [ite_true]
          exact congrArg (u2.setPC) (pc_branch_fwd (idx := 893) (off := 8) (target := 895) (by decide) (by omega)))
      have hmv1_u1 : v1.mem = u1.mem := hmv1.trans hmu2
      refine ⟨v1, B0, (GuardedRunsLe.of_exact rv1).mono (by omega) (by omega),
        hpcv1, FPRegs.of_sregs (fun r _ => hrv1 r) hregs_u2,
        by rw [rdW_of_mem_eq hmv1_u1 _, h104_u1],
        by rw [rdW_of_mem_eq hmv1_u1 _, h120_u1],
        sameRowLat_refl B0, hdet0, fun a ha => by omega,
        fun c hc => by rw [getS_of_mem_eq hmv1_u1 _ _]; exact hB0_u1 0 c (by omega) hc⟩
  obtain ⟨v1, Bf, rv1, hpcv1, hregs_v1, h104_v1, h120_v1, hlatf, hdetf, hlovf, hBf0⟩ := hpost_lll
  -- 1385..1400: register-held output copy loop; 1403..1404: LI x5 1; LI x10 0; ECALL
  obtain ⟨v4, rv4, hpcv4, _, hout_v4⟩ := out_c_loop lay p1 (Bf ⟨0, by omega⟩) (hout_fit Bf hlatf hdetf hlovf)
    v1 hpcv1 hregs_v1 h104_v1 h120_v1 hBf0
  -- 1403..1404: LI x5, 1; LI x10, 0 -> pc = 1405 (ECALL)
  obtain ⟨v5, rv5, hpcv5, hmv5, hx5_v5, hrv5⟩ := step_li_nat_ex (regions := regions) (idx := 911) (rd := .x5) (rd_nat := 1)
    (by omega) hpcv4 dec_911 (by decide) (by decide) (by decide)
  obtain ⟨sf, rvf, hpcf, hmf, hx10_f, hrf⟩ := step_li_nat_ex (regions := regions) (idx := 912) (rd := .x10) (rd_nat := 0)
    (by omega) hpcv5 dec_912 (by decide) (by decide) (by decide)
  have hr_j := (((GuardedRunsLe.of_exact rj0).thenDo (GuardedRunsLe.of_exact rj1)).thenDo (GuardedRunsLe.of_exact rj2)).thenDo (GuardedRunsLe.of_exact rj3)
  have hr_m0 := hr_j.thenDo (GuardedRunsLe.of_exact rm0)
  have hr_m1 := hr_m0.thenDo (GuardedRunsLe.of_exact rm1)
  have hr_m2 := hr_m1.thenDo (GuardedRunsLe.of_exact rm2)
  have hr_m3 := hr_m2.thenDo (GuardedRunsLe.of_exact rm3)
  have hr_m := hr_m3.thenDo (GuardedRunsLe.of_exact rm4)
  have hr_r1 := (((((((((GuardedRunsLe.of_exact rr1).thenDo (GuardedRunsLe.of_exact rr2)).thenDo (GuardedRunsLe.of_exact rr3)).thenDo (GuardedRunsLe.of_exact rr4)).thenDo (GuardedRunsLe.of_exact rr5)).thenDo (GuardedRunsLe.of_exact rr6)).thenDo (GuardedRunsLe.of_exact rr7)).thenDo (GuardedRunsLe.of_exact rr8)).thenDo (GuardedRunsLe.of_exact rr9)).thenDo (GuardedRunsLe.of_exact rr10)
  have hr_r2 := ((((((((GuardedRunsLe.of_exact rr11).thenDo (GuardedRunsLe.of_exact rr12)).thenDo (GuardedRunsLe.of_exact rr13)).thenDo (GuardedRunsLe.of_exact rr14)).thenDo (GuardedRunsLe.of_exact rr15)).thenDo (GuardedRunsLe.of_exact rr16)).thenDo (GuardedRunsLe.of_exact rr17)).thenDo (GuardedRunsLe.of_exact rr18)).thenDo (GuardedRunsLe.of_exact rr19)
  have hr_t := (((((((GuardedRunsLe.of_exact rt1).thenDo (GuardedRunsLe.of_exact rt2)).thenDo (GuardedRunsLe.of_exact rt3)).thenDo (GuardedRunsLe.of_exact rt4)).thenDo (GuardedRunsLe.of_exact rt5)).thenDo (GuardedRunsLe.of_exact rt6)).thenDo rt7).thenDo (GuardedRunsLe.of_exact rt8)
  have hr_u := (((hr_m.thenDo (hr_r1.thenDo hr_r2)).thenDo hr_t).thenDo ru1).thenDo (GuardedRunsLe.of_exact ru2)
  have hr_v := ((rv1.thenDo rv4).thenDo ((GuardedRunsLe.of_exact rv5).thenDo (GuardedRunsLe.of_exact rvf)))
  refine ⟨sf, Bf, (hr_u.thenDo hr_v).mono (by unfold cyMain2; omega) (by unfold cyMain2; omega),
    fetch_of_code image sf 913 (.base .ECALL) (by omega) hpcf dec_913,
    (hrf .x5 (by decide)).trans hx5_v5, hx10_f, hlatf, hdetf, hlovf,
    fun c hc => by rw [getS_of_mem_eq (hmf.trans hmv5) _ _]; exact hout_v4 c hc⟩

end HermiteSVP.Gen
