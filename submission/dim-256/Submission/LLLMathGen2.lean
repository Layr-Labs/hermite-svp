import Submission.LLLMathGen
import Submission.GenFPLLLSteps

section _mod_Submission_GenFPEnumHelpers

/-!
# Verified DFS Helper Steps for Fixed-Point `<< 128` Fincke-Pohst (`GenFPEnumHelpers`)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`):
- `FPEnumArithOk`, `BestInv`, `EnumStatic`, `EnumDfsMod`
- `run_en_fresh_pair` (`1425..1646`): `en_fresh` -> `en_try` at any level `r`
- `run_en_try_finish` (`1647..1821`): `hi < cur` exit + `en_up` at any level `r`
- `run_en_leaf_iter` / `run_en_leaf_loop`: level-0 enumeration loop
- `run_en_int_iter` / `run_en_int_loop`: level-(j+1) enumeration loop given child oracle
-/

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

private structure RemDef (v expr : Int) : Prop where
  eq : v = expr

def cyEnTryLeaf (q : Nat) : Nat := cyEnTryPass + cyEnLeaf q + cyEnNext
def cyEnTryInt : Nat := cyEnTryPass + cyEnNext
def cyEnTryFailCost : Nat := cyEnTryFail + cyEnNext
def cyEnTailUp : Nat := 10 + cyEnUp

noncomputable def fpDfsBound (aBound : Nat → Nat) (q r : Nat) (u : ℝ) : Nat :=
  Nat.floor (fpEllipPoly aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp r u)

/-- Static arithmetic & ellipsoid-radius bounds certifying zero overflow inside `fp_enum_block`. -/
structure FPEnumArithOk (MU : Nat → Nat → Int) (D : Nat → Int) (a b : Nat) (aBound : Nat → Nat) : Prop where
  hq_pos : 0 < b - a
  hq_le : b - a ≤ FP_MAX_Q
  hmax_lt : FP_MAX_Q < 2 ^ 60
  hPW_pos : 0 < FP_P_WORDS
  hPW_gap : FP_P_WORDS + 2 ≤ FP_L_W
  hP_eq : FP_P = 64 * FP_P_WORDS
  hLMU_pos : 0 < FP_L_MU
  hLMU_le_W : FP_L_MU ≤ FP_L_W
  hLW4 : 4 ≤ FP_L_W
  hLW_lt : FP_L_W < 2 ^ 49
  hD_pos : ∀ r < b - a, 0 < D (a + r)
  hDa_mul1001_lt : 1001 * D a < 2 ^ (64 * FP_L_W - 1)
  hrem0_lt : fpRem0 (D a) < 2 ^ (64 * FP_L_W - 1)
  hrem0_sh128_lt : fpRem0 (D a) * (2 : Int) ^ 128 < 2 ^ (64 * FP_L_W - 1)
  hRtop_pos : 0 < fpRTop FP_P D a (b - a)
  haBound_ok : ∀ r < b - a,
    Real.sqrt (fpRTop FP_P D a (b - a) / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000
  hq128_lt : ∀ r < b - a, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
    (fpQ128 rem (D (a + r)) : Nat) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < 2 ^ 125
  htail_ok : ∀ r < b - a, ∀ x : Nat → Int, ∀ rem : Int,
    0 < rem → rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x →
    (∀ t, r < t → t < b - a → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < b - a → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ b - a →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r (b - a) x)| < 2 ^ 125 ∧
    (-(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) ∧
      fpHi FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) + 1 < 2 ^ 62) ∧
    (∀ xr : Int, fpLo FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) ≤ xr →
      xr ≤ fpHi FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) →
      TryArithBounds (fpSj MU a r (b - a) x) xr (D (a + r)) rem)

/-- Compact exactness invariant for the current incumbent `(bestRem, bestX)`. -/
def BestInv (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat)
    (bestRem : Int) (bestX : Nat → Int) : Prop :=
  0 ≤ bestRem ∧ bestRem ≤ fpRem0 (D a) ∧
  (bestRem < fpRem0 (D a) →
    (∃ t < q, bestX t ≠ 0) ∧ fpRho FP_P MU D a q bestX = bestRem)

/-- Read-only state preserved by every DFS level `r`. -/
structure EnumStatic {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    (a b ret : Nat) (s : State) : Prop where
  hptrs : EnumPtrs elay a b s
  hra : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)
  htone : getS s (elay.slot 20) FP_L_W = 1
  hrem0 : getS s elay.rem0Addr FP_L_W = fpRem0 (D a)
  hD : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j)
  hMU : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)

/-- Tier 2b: DFS level frame including `[eb+24, eb+32)` written by `run_en_up`. -/
def EnumDfsMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (r : Nat) (a : Nat) : Prop :=
  EnumLevelMod elay r a ∨ InRange a (elay.eb + 24) (elay.eb + 32)

theorem enumDfsMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r1 r2 a : Nat} (hle : r1 ≤ r2)
    (h : EnumDfsMod elay r1 a) : EnumDfsMod elay r2 a := by
  rcases h with h | h
  · exact Or.inl (by
      unfold EnumLevelMod InRange at h ⊢
      rcases h with h|h|h|h|h|h|h|h|h|h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩)))))))
      · have := Nat.mul_le_mul_right (8 * FP_L_W) (show r1 + 1 ≤ r2 + 1 by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, by omega⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
      · have := Nat.mul_le_mul_right (8 * FP_L_W) (show r1 + 1 ≤ r2 + 1 by omega)
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h.1, by omega⟩))))))))))
  · exact Or.inr h

theorem enumDfsMod_to_all {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (hr : r < FP_MAX_Q)
    (h : EnumDfsMod elay r a) : EnumAllMod elay a := by
  rcases h with h | h
  · exact enumLevelMod_to_all elay hr h
  · unfold InRange at h
    unfold EnumAllMod InRange
    exact Or.inr (Or.inr ⟨by omega, by
      simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩)

theorem enumPtrs_of_dfsMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {a b r : Nat} {s s' : State}
    (hr : r < FP_MAX_Q) (hp : EnumPtrs elay a b s) (hmem : MemExcept s s' (EnumDfsMod elay r)) :
    EnumPtrs elay a b s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * (r + 1) ≤ elay.nzBase ∧
      elay.nzBase + 8 * r ≤ elay.remBase ∧
      elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨rfl, by simp [EnumLayout.bestXBase]; omega, rfl,
      by simp [EnumLayout.nzBase]; omega, by simp [EnumLayout.remBase]; omega,
      by simp only [EnumLayout.bestRemAddr]
         have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega,
      rfl, rfl⟩
  have hdisj_hdr : ∀ off, off < 128 → ¬(24 ≤ off ∧ off < 48) → ¬EnumDfsMod elay r (elay.eb + off) := fun off hoff hne h => by
    rcases h with h | h
    · unfold EnumLevelMod EnumScratchMod InRange at h
      simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
    · unfold InRange at h; omega
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  exact {
    heb := (hmem (elay.sb + 240) (by omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [FPLayout.tb, FPLayout.slot] at hge_eb; omega)).trans hp.heb
    ha := (hmem _ (by omega) (hdisj_hdr 8 (by decide) (by decide))).trans hp.ha
    hb := (hmem _ (by omega) (hdisj_hdr 16 (by decide) (by decide))).trans hp.hb
    hq := (hmem _ (by omega) (hdisj_hdr 48 (by decide) (by decide))).trans hp.hq
    hpx := (hmem _ (by omega) (hdisj_hdr 64 (by decide) (by decide))).trans hp.hpx
    hpbx := (hmem _ (by omega) (hdisj_hdr 72 (by decide) (by decide))).trans hp.hpbx
    hphi := (hmem _ (by omega) (hdisj_hdr 80 (by decide) (by decide))).trans hp.hphi
    hpnz := (hmem _ (by omega) (hdisj_hdr 88 (by decide) (by decide))).trans hp.hpnz
    hprem := (hmem _ (by omega) (hdisj_hdr 96 (by decide) (by decide))).trans hp.hprem
    hpbr := (hmem _ (by omega) (hdisj_hdr 104 (by decide) (by decide))).trans hp.hpbr
    hpr0 := (hmem _ (by omega) (hdisj_hdr 112 (by decide) (by decide))).trans hp.hpr0
    hpsj := (hmem _ (by omega) (hdisj_hdr 120 (by decide) (by decide))).trans hp.hpsj
  }

theorem enumStatic_of_dfsMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {s s' : State}
    (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hr : r < FP_MAX_Q)
    (hst : EnumStatic elay MU D a b ret s)
    (hmem : MemExcept s s' (EnumDfsMod elay r)) :
    EnumStatic elay MU D a b ret s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * (r + 1) ≤ elay.nzBase ∧
      elay.nzBase + 8 * r ≤ elay.remBase ∧
      elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨rfl, by simp [EnumLayout.bestXBase]; omega, rfl,
      by simp [EnumLayout.nzBase]; omega, by simp [EnumLayout.remBase]; omega,
      by simp only [EnumLayout.bestRemAddr]
         have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega,
      rfl, rfl⟩
  refine {
    hptrs := enumPtrs_of_dfsMod hr hst.hptrs hmem
    hra := (hmem (elay.eb + 0) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; omega)).trans hst.hra
    htone := by
      have hok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; omega), hst.htone]
    hrem0 := by
      rw [hmem.getS_eq elay.rem0_ok.lt_pow64 (fun w hw h => by
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.tb, FPLayout.slot] at h hge_eb
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; omega), hst.hrem0]
    hD := fun j hj => by
      have hok := elay.dAddr_ok (j := a + j) (by omega)
      have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dBase := by
        simp only [FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : elay.dAddr (a + j) + 8 * FP_L_W ≤ elay.eb := by
        have h1 : (a + j) * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
          FPLayout.dAddr]; omega
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.dAddr, FPLayout.tb, FPLayout.slot] at h hge_d hlt_eb
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; omega), hst.hD j hj]
    hMU := fun i j hi hij => by
      have hok := elay.muAddr_ok (a := a + i) (b := a + j) (by omega) (by omega)
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := elay.muAddr_add_lt_sb (a := a + i) (b := a + j) (by omega) (by omega) hw
        have hsb := elay.sb_le_sbEnd
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot, EnumLayout.eb, EnumLayout.xBase,
            EnumLayout.bestXBase, EnumLayout.hiBase, EnumLayout.nzBase, EnumLayout.remBase,
            EnumLayout.bestRemAddr, EnumLayout.rem0Addr, EnumLayout.sjBase, EnumLayout.enumEnd,
            FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
            FPLayout.btmpBase, FPLayout.bBase] at h hlt hsb ⊢
          omega
        · unfold InRange at h
          simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
            FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase] at h hlt hsb ⊢
          omega), hst.hMU i j hi hij]
  }

theorem dfsMod_preserves_parent {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {r : Nat} {s s' : State}
    (hr_pos : 0 < r) (hr : r < FP_MAX_Q)
    (hmem : MemExcept s s' (EnumDfsMod elay (r - 1))) :
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.xAddr u) = rdW s (elay.xAddr u)) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.hiAddr u) = rdW s (elay.hiAddr u)) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.nzAddr u) = rdW s (elay.nzAddr u)) ∧
    (∀ u, r ≤ u → u ≤ FP_MAX_Q → getS s' (elay.remAddr u) FP_L_W = getS s (elay.remAddr u) FP_L_W) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.sjAddr u) FP_L_W = getS s (elay.sjAddr u) FP_L_W) := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hr1 : r - 1 + 1 = r := by omega
  have hmul_le : ∀ {u1 u2 : Nat}, u1 ≤ u2 → u1 * (8 * FP_L_W) ≤ u2 * (8 * FP_L_W) :=
    fun h => Nat.mul_le_mul_right _ h
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun u hu1 hu2 => hmem _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega),
    fun u hu1 hu2 => hmem _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.hiAddr] at h; omega),
    fun u hu1 hu2 => hmem _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega),
    fun u hu1 hu2 => hmem.getS_eq (elay.remAddr_ok hu2).lt_pow64 (fun w hw h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have h1 := hmul_le (show r - 1 + 1 ≤ u by omega)
        have h2 : u * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
          have := hmul_le hu2
          have h3 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega),
    fun u hu1 hu2 => hmem.getS_eq (elay.sjAddr_ok hu2).lt_pow64 (fun w hw h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have h1 := hmul_le (show r - 1 + 1 ≤ u by omega)
        have h2 := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega)⟩

theorem fpSj_congr_tail {MU : Nat → Nat → Int} {a r q : Nat} {x y : Nat → Int}
    (h : ∀ u, r < u → u < q → x u = y u) :
    fpSj MU a r q x = fpSj MU a r q y := by
  unfold fpSj
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Ico] at hu; rw [h u (by omega) hu.2]

theorem fpTailRho_succ {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat}
    {x : Nat → Int} (hr : r < q) :
    fpTailRho P MU D a r q x =
      fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) + fpTailRho P MU D a (r + 1) q x := by
  unfold fpTailRho; rw [Finset.sum_eq_sum_Ico_succ_bot hr]

theorem fpTailRho_congr {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat}
    {x y : Nat → Int} (h : ∀ u, s ≤ u → u < q → x u = y u) :
    fpTailRho P MU D a s q x = fpTailRho P MU D a s q y := by
  unfold fpTailRho
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [Finset.mem_Ico] at hu
  rw [h u hu.1 hu.2, fpSj_congr_tail fun t ht1 ht2 => h t (by omega) ht2]

theorem fpTailRho_le_fpRho {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat}
    {x : Nat → Int} (hD : ∀ j < q, 0 < D (a + j)) :
    fpTailRho P MU D a s q x ≤ fpRho P MU D a q x := by
  unfold fpRho fpTailRho
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj _ => fpTerm_nonneg (hD j (Finset.mem_Ico.mp hj).2))

/-- Combined `en_fresh` (`1425..1646` -> `en_try`) for any level `r < b - a`. -/
theorem run_en_fresh_pair {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {aBound : Nat → Nat} {x_suf bestX0 : Nat → Int} {rem bestRem0 : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hst : EnumStatic elay MU D a b ret s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hnz : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hx_mem : ∀ u, r < u → u < b - a → rdW s (elay.xAddr u) = BitVec.ofInt 64 (x_suf u))
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem0)
    (hbx_mem : ∀ t < b - a, rdW s (elay.bestXAddr t) = BitVec.ofInt 64 (bestX0 t)) :
    let sj := fpSj MU a r (b - a) x_suf
    ∃ s2 : State, GuardedRunsLe regions s s2 (cyEnFresh (b - a)) (cyEnFresh (b - a)) ∧
      s2.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout s2 ∧
      MemExcept s s2 (EnumDfsMod elay r) ∧
      EnumStatic elay MU D a b ret s2 ∧
      rdW s2 (elay.eb + 24) = BitVec.ofNat 64 r ∧
      rdW s2 (elay.xAddr r) = BitVec.ofInt 64 (fpLo FP_P (D (a + r)) rem sj) ∧
      rdW s2 (elay.hiAddr r) = BitVec.ofInt 64 (fpHi FP_P (D (a + r)) rem sj) ∧
      rdW s2 (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS s2 (elay.sjAddr r) FP_L_W = sj ∧
      getS s2 (elay.remAddr (r + 1)) FP_L_W = rem ∧
      (∀ u, r < u → u < b - a → rdW s2 (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS s2 elay.bestRemAddr FP_L_W = bestRem0 ∧
      (∀ t < b - a, rdW s2 (elay.bestXAddr t) = BitVec.ofInt 64 (bestX0 t)) := by
  intro sj
  have hq_le := harith.hq_le
  have hmax_lt := harith.hmax_lt
  have hDr_pos := harith.hD_pos r hrq
  have hrem_le_rem0 : rem ≤ fpRem0 (D a) := by
    have := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := r + 1) (q := b - a)
      (fun j _ hj => harith.hD_pos j hj) x_suf
    linarith
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hsj1⟩ := run_en_fresh_sj elay MU x_suf hrq hab hq_le hmax_lt
    harith.hLMU_pos harith.hLMU_le_W (by have := harith.hLW_lt; omega)
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).1
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).2.1
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).2.2.1
    hpc hregs hst.hptrs hcur hx_mem (fun u hu1 hu2 => hst.hMU u r hu2 hu1)
  have hmem1_dfs : MemExcept s s1 (EnumDfsMod elay r) := hmem1.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by
        unfold InRange at h ⊢; simp only [EnumLayout.sjAddr] at h
        rw [Nat.add_mul, Nat.one_mul]; omega)))))))))))
  have hst1 := enumStatic_of_dfsMod hab hq_le (by omega) hst hmem1_dfs
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · omega
      · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega), hcur]
  have hrem_1 : getS s1 (elay.remAddr (r + 1)) FP_L_W = rem := by
    rw [hmem1.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.sjAddr] at h
        have h1 : (r + 1) * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
          have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q by omega)
          have h2 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
          omega
        omega), hrem_mem]
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hhi2, hlo2⟩ := run_en_fresh_iv elay hrq hab hq_le hmax_lt
    harith.hPW_pos harith.hPW_gap harith.hP_eq harith.hLW4 harith.hLW_lt hrem_pos
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hrem_le_rem0 (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) harith.hrem0_sh128_lt) hDr_pos
    (harith.hq128_lt r hrq rem hrem_pos hrem_le_rem0).1
    (harith.hq128_lt r hrq rem hrem_pos hrem_le_rem0).2
    (harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq).2.2.2.1
    hpc1 hregs1 hst1.hptrs hcur1 hst1.htone hrem_1 (hst1.hD r hrq) hsj1
  have hmem2_dfs : MemExcept s1 s2 (EnumDfsMod elay r) := hmem2.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.hiAddr] at h; omega, by simp [EnumLayout.hiAddr] at h; omega⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.xAddr] at h; omega, by simp [EnumLayout.xAddr] at h; omega⟩)))))
  have hmem2_s : MemExcept s s2 (EnumDfsMod elay r) := hmem1_dfs.trans hmem2_dfs
  have hst2 := enumStatic_of_dfsMod hab hq_le (by omega) hst1 hmem2_dfs
  refine ⟨s2, r1.thenDo r2, hpc2, hregs2, hmem2_s, hst2, ?_, hlo2, hhi2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem2 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.hiAddr] at h; omega
      · simp only [EnumLayout.xAddr] at h; omega), hcur1]
  · rw [hmem2_s _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega), hnz]
  · rw [hmem2.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.sjAddr, EnumLayout.hiAddr] at h; omega
      · simp only [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega), hsj1]
  · rw [hmem2.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      rcases h with h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.remAddr, EnumLayout.hiAddr] at h; omega
      · simp only [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega), hrem_1]
  · intro u hu1 hu2
    rw [hmem2_s _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hx_mem u hu1 hu2]
  · rw [hmem2.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.hiAddr] at h; omega
          · simp only [EnumLayout.xAddr] at h; omega),
        hmem1.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega), hbr_mem]
  · intro t ht
    rw [hmem2 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.hiAddr] at h; omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.xAddr] at h; omega),
        hmem1 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.bestXAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.sjAddr] at h; omega), hbx_mem t ht]

/-- Loop exit at any level `r < b - a`: when `hi < cur`, runs `en_try_exit` + `en_up` in `cyEnTailUp` cycles. -/
theorem run_en_try_finish {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {cur hi bRem : Int} {bX : Nat → Int} {sc : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (hcur_lo : -(2 ^ 63 : Int) ≤ cur) (hcur_hi : cur < 2 ^ 63)
    (hhi_lo : -(2 ^ 63 : Int) ≤ hi) (hhi_hi : hi < 2 ^ 63) (hgt : hi < cur)
    (hpc : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs : FPRegs elay.toFPLayout sc)
    (hst : EnumStatic elay MU D a b ret sc)
    (hcur_mem : rdW sc (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : rdW sc (elay.xAddr r) = BitVec.ofInt 64 cur)
    (hhi_mem : rdW sc (elay.hiAddr r) = BitVec.ofInt 64 hi)
    (hbr_mem : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_mem : ∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) :
    ∃ su : State, GuardedRunsLe regions sc su cyEnTailUp cyEnTailUp ∧
      FPRegs elay.toFPLayout su ∧
      MemExcept sc su (EnumDfsMod elay r) ∧
      (r + 1 < b - a → su.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW su (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a → su.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
      getS su elay.bestRemAddr FP_L_W = bRem ∧
      (∀ t < b - a, rdW su (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) := by
  obtain ⟨se, re, hpce, hregse, hme⟩ := run_en_try_exit elay (by omega) hmax_lt
    hcur_lo hcur_hi hhi_lo hhi_hi hgt hpc hregs hst.hptrs hcur_mem hxr_mem hhi_mem
  obtain ⟨su, ru, hregsu, hu_lt, hu_eq⟩ := run_en_up elay hq_le hmax_lt hrq hret hpce hregse
    (enumPtrs_of_dfsMod (r := r) (by omega) hst.hptrs (MemExcept.of_mem_eq hme _))
    (by rw [rdW_of_mem_eq hme, hcur_mem]) (by rw [rdW_of_mem_eq hme, hst.hra])
  have hmem_u : MemExcept sc su (EnumDfsMod elay r) := by
    by_cases h1 : r + 1 < b - a
    · exact (MemExcept.of_mem_eq hme _).trans ((MemExcept.of_memOnlyIn_range (hu_lt h1).2.1).mono fun _ ha => Or.inr ha)
    · exact MemExcept.of_mem_eq ((hu_eq (by omega)).2.trans hme) _
  refine ⟨su, (re.thenDo ru).mono (by unfold cyEnTailUp; omega) (by unfold cyEnTailUp; omega),
    hregsu, hmem_u, fun h1 => ⟨(hu_lt h1).1, (hu_lt h1).2.2⟩, fun h1 => (hu_eq h1).1, ?_, ?_⟩
  · by_cases h1 : r + 1 < b - a
    · rw [(MemExcept.of_memOnlyIn_range (hu_lt h1).2.1).getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
        unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
          EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega), getS_of_mem_eq hme, hbr_mem]
    · rw [getS_of_mem_eq ((hu_eq (by omega)).2.trans hme), hbr_mem]
  · intro t ht
    by_cases h1 : r + 1 < b - a
    · rw [(hu_lt h1).2.1 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
        (Or.inr (by simp [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase]; omega)),
        rdW_of_mem_eq hme, hbx_mem t ht]
    · rw [rdW_of_mem_eq ((hu_eq (by omega)).2.trans hme), hbx_mem t ht]

private theorem int62_to_63 {lo cur hi : Int}
    (hlo : -(2 ^ 62 : Int) ≤ lo) (hhi : hi + 1 < 2 ^ 62)
    (h1 : lo ≤ cur) (h2 : cur ≤ hi + 1) :
    (-(2 ^ 63 : Int) ≤ cur ∧ cur < 2 ^ 63) ∧ (-(2 ^ 63 : Int) ≤ hi ∧ hi < 2 ^ 63) := by
  omega

private theorem int62_cur_hi {lo cur hi : Int}
    (hlo : -(2 ^ 62 : Int) ≤ lo) (hhi : hi + 1 < 2 ^ 62)
    (h1 : lo ≤ cur) (h2 : cur ≤ hi) :
    (-(2 ^ 63 : Int) ≤ cur ∧ cur < 2 ^ 63) ∧ (-(2 ^ 63 : Int) ≤ hi ∧ hi < 2 ^ 63) := by
  omega

private theorem toNat_zero_gt {cur hi : Int} (h1 : cur ≤ hi + 1) (h2 : (hi + 1 - cur).toNat = 0) :
    hi < cur := by
  omega

private theorem toNat_succ_step {cur hi : Int} {m : Nat}
    (h1 : cur ≤ hi + 1) (h2 : (hi + 1 - cur).toNat = m + 1) :
    cur ≤ hi ∧ cur + 1 ≤ hi + 1 ∧ (hi + 1 - (cur + 1)).toNat = m := by
  omega

private theorem cyEnTryFail_le_pass_leaf (q : Nat) :
    cyEnTryFail ≤ cyEnTryPass + cyEnLeaf q := by
  unfold cyEnTryPass; omega

private theorem cyEnTryPass_leaf_next (q : Nat) :
    cyEnTryPass + cyEnLeaf q + cyEnNext ≤ cyEnTryLeaf q := by
  unfold cyEnTryLeaf; exact le_rfl

/-- Single iteration of level-0 loop (`en_try` -> fail/leaf -> `en_next` -> `en_try`). -/
theorem run_en_leaf_iter {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {aBound : Nat → Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (hrq : 0 < b - a) (hab : b ≤ k) (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hcur_lo : fpLo FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi) (hhi_eq : hi = fpHi FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf))
    (hbInv : BestInv MU D a (b - a) bRem bX)
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : EnumStatic elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 0)
    (hx0_c : rdW sc (elay.xAddr 0) = BitVec.ofInt 64 cur)
    (hhi_c : rdW sc (elay.hiAddr 0) = BitVec.ofInt 64 hi)
    (hnz_c : rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr 1) FP_L_W = rem)
    (hxu_c : ∀ u, 0 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u))
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) :
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn' (cyEnTryLeaf (b - a)) (cyEnTryLeaf (b - a)) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (EnumDfsMod elay 0) ∧
      EnumStatic elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 0 ∧
      rdW sn' (elay.xAddr 0) = BitVec.ofInt 64 (cur + 1) ∧
      rdW sn' (elay.hiAddr 0) = BitVec.ofInt 64 hi ∧
      rdW sn' (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf ∧
      getS sn' (elay.remAddr 1) FP_L_W = rem ∧
      (∀ u, 0 < u → u < b - a → rdW sn' (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn' (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  have hq_le := harith.hq_le
  have hmax_lt := harith.hmax_lt
  have hLW_pos : 0 < FP_L_W := by have := harith.hLW4; omega
  have hDr_pos := harith.hD_pos 0 hrq
  have hrem0_pos : 0 < fpRem0 (D a) := lt_trans hDr_pos (fpRem0_gt hDr_pos)
  set sj := fpSj MU a 0 (b - a) x_suf
  have hlo_bnd : -(2 ^ 62 : Int) ≤ fpLo FP_P (D (a + 0)) rem sj :=
    (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by
    rw [hhi_eq]; exact (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbnd_cur : TryArithBounds sj cur (D (a + 0)) rem :=
    (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have h63 := int62_cur_hi hlo_bnd hhi_bnd hcur_lo hcur_le
  set nz0 : Bool := decide (∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  have hnz_c' : rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if nz0 then 1 else 0) := by
    simpa only [nz0, decide_eq_true_eq] using hnz_c
  obtain ⟨st, hregst, hremt, hfail, hleaf_br, _⟩ := run_en_try_body elay (nz := nz0) hrq hab hq_le hmax_lt
    harith.hPW_pos (Nat.lt_of_lt_of_le (by omega : FP_P_WORDS < FP_P_WORDS + 2) harith.hPW_gap)
    harith.hP_eq (lt_trans harith.hLW_lt (by decide))
    h63.1.1 h63.1.2 h63.2.1 h63.2.2 hcur_le hDr_pos hbnd_cur
    hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hx0_c hhi_c hnz_c' hsj_c hrem_c (hst_c.hD 0 hrq)
  obtain ⟨rem', hrem'_w⟩ : ∃ v : Int, RemDef v (rem - fpTerm FP_P (D (a + 0)) sj cur) := ⟨_, ⟨rfl⟩⟩
  rw [← hrem'_w.eq] at hremt hfail hleaf_br
  set nz' : Bool := nz0 || decide (cur ≠ 0)
  set x_cur : Nat → Int := fun t => if t = 0 then cur else x_suf t
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn (cyEnTryPass + cyEnLeaf (b - a)) (cyEnTryPass + cyEnLeaf (b - a)) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 8 * FP_MAX_Q)) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hrem_lt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hrem_lt1
      refine ⟨st, bRem, bX, rf.mono (cyEnTryFail_le_pass_leaf (b - a)) (cyEnTryFail_le_pass_leaf (b - a)),
        hpcf, hregst,
        hmemf.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h)),
        ?_, ?_, hbInv, le_rfl, ?_⟩
      · rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by omega); omega), hbr_c]
      · intro t ht
        rw [hmemf _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1; have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega), hbx_c t ht]
      · intro y hy_u hy0 _ hy_tree
        have hrho_y : fpRho FP_P MU D a (b - a) y = fpTerm FP_P (D (a + 0)) sj cur + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
          unfold fpRho; rw [fpTailRho_succ hrq, hy0, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr (fun u hu1 hu2 => hy_u u (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hrem_ge1 : 1 ≤ rem' := not_lt.mp hrem_lt1
      obtain ⟨rp, hpcp, hmemp, hx5p, hx28p⟩ := hleaf_br ⟨hrem_ge1, rfl⟩
      have hmemp_dfs : MemExcept sc st (EnumDfsMod elay 0) := hmemp.mono fun addr h => Or.inl (by
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            (by unfold InRange at h ⊢; simp only [EnumLayout.remAddr, zero_mul, add_zero] at h ⊢; exact h))))))))))
      have hst_t := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem := by
        rw [hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by omega); omega), hbr_c]
      have hx_t : ∀ t < b - a, rdW st (elay.xAddr t) = BitVec.ofInt 64 (x_cur t) := fun t ht => by
        rw [hmemp _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1; have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega)]
        by_cases ht0 : t = 0
        · subst ht0; simp [x_cur, hx0_c]
        · simp [x_cur, ht0, hxu_c t (Nat.pos_of_ne_zero ht0) ht]
      have hrem'_le : rem' ≤ fpRem0 (D a) := by
        have h1 := fpTerm_nonneg (P := FP_P) (sj := sj) (xr := cur) hDr_pos
        have h2 := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a)
          (fun j _ hj => harith.hD_pos j hj) x_suf
        linarith [hrem'_w.eq]
      obtain ⟨sl, rl, hpcl, hregsl, hmeml, hleaf_res⟩ := run_en_leaf elay hrq hq_le hmax_lt hLW_pos
        (lt_trans harith.hLW_lt (by decide)) hrem0_pos.le harith.hrem0_lt (lt_of_lt_of_le zero_lt_one hrem_ge1) hrem'_le
        hbInv.1 hbInv.2.1 hpcp hregst hst_t.hptrs hx5p hx28p hst_t.hrem0 hremt hbr_t hx_t
      have hrho_cur : fpRho FP_P MU D a (b - a) x_cur = fpRem0 (D a) - rem' := by
        unfold fpRho; rw [fpTailRho_succ hrq]
        have h0 : x_cur 0 = cur := by simp [x_cur]
        have hsj_eq : fpSj MU a 0 (b - a) x_cur = sj := fpSj_congr_tail fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
        have htail_eq : fpTailRho FP_P MU D a 1 (b - a) x_cur = fpTailRho FP_P MU D a 1 (b - a) x_suf :=
          fpTailRho_congr fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1)]
        rw [h0, hsj_eq, htail_eq]; linarith [hrem'_w.eq]
      have hmem_cl : MemExcept sc sl (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 8 * FP_MAX_Q)) :=
        (hmemp.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inr (Or.inl h))).trans
          (hmeml.mono fun _ h => by
            rcases h with h|h|h|h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      by_cases hupd : (nz' = true) ∧ fpRem0 (D a) - rem' < bRem
      · simp only [hupd, and_self, ite_true] at hleaf_res
        have hnz_cur : ∃ t < b - a, x_cur t ≠ 0 := by
          rcases Bool.or_eq_true_iff.mp hupd.1 with h1 | h2
          · rw [decide_eq_true_eq] at h1; obtain ⟨t, ht1, ht2, ht3⟩ := h1
            exact ⟨t, ht2, by simp [x_cur, Nat.ne_of_gt ht1, ht3]⟩
          · rw [decide_eq_true_eq] at h2; exact ⟨0, hrq, by simp [x_cur, h2]⟩
        refine ⟨sl, fpRem0 (D a) - rem', x_cur, rp.thenDo rl, hpcl, hregsl, hmem_cl,
          hleaf_res.1, hleaf_res.2,
          ⟨Int.sub_nonneg.mpr hrem'_le, Int.sub_le_self _ (le_trans zero_le_one hrem_ge1), fun _ => ⟨hnz_cur, hrho_cur⟩⟩,
          le_of_lt hupd.2, ?_⟩
        intro y hy_u hy0 _ _
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
          fpTailRho_congr fun u _ hu2 => by
            by_cases hu0 : u = 0
            · subst hu0; simp [x_cur, hy0]
            · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
        rw [hrho_eq, hrho_cur]
      · simp only [hupd, ite_false] at hleaf_res
        have hbx_sl : ∀ t < b - a, rdW sl (elay.bestXAddr t) = BitVec.ofInt 64 (bX t) := fun t ht => by
          rw [hleaf_res.2 t ht, hmemp _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1 hrem'_le hrho_cur hupd; have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
            clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hrem_lt1 hrem_ge1 hrem'_le hrho_cur hupd
            rcases h with h|h
            · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
            · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega), hbx_c t ht]
        refine ⟨sl, bRem, bX, rp.thenDo rl, hpcl, hregsl, hmem_cl, hleaf_res.1, hbx_sl, hbInv, le_rfl, ?_⟩
        intro y hy_u hy0 hy_nz _
        have hnz'_t : nz' = true := by
          obtain ⟨t, ht1, ht2⟩ := hy_nz
          by_cases ht0 : t = 0
          · subst ht0; simp only [nz', Bool.or_eq_true, decide_eq_true_eq]; right; exact hy0 ▸ ht2
          · simp only [nz', nz0, Bool.or_eq_true, decide_eq_true_eq]; left
            exact ⟨t, Nat.pos_of_ne_zero ht0, ht1, by rw [← hy_u t (Nat.pos_of_ne_zero ht0) ht1]; exact ht2⟩
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRem0 (D a) - rem' := by
          have h1 : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
            fpTailRho_congr fun u _ hu2 => by
              by_cases hu0 : u = 0
              · subst hu0; simp [x_cur, hy0]
              · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
          rw [h1, hrho_cur]
        rw [hrho_eq]; by_contra hlt; push Not at hlt; exact hupd ⟨hnz'_t, hlt⟩
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  have hmemn_dfs : MemExcept sc sn (EnumDfsMod elay 0) := hmemn.mono fun addr h => Or.inl (by
    rcases h with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by unfold InRange at h ⊢; simp only [EnumLayout.remAddr, zero_mul, add_zero] at h ⊢; exact h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hst_n := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemn_dfs
  have hcur_n : rdW sn (elay.eb + 24) = BitVec.ofNat 64 0 := by
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h|h|h
      · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; omega
      · unfold InRange at h; omega), hcur_c]
  have hx0_n : rdW sn (elay.xAddr 0) = BitVec.ofInt 64 cur := by
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
      rcases h with h|h|h|h|h
      · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
      · simp only [EnumLayout.xAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hx0_c]
  have h63_next := int62_to_63 hlo_bnd hhi_bnd hcur_lo (Int.le_add_one hcur_le)
  have h63_c1 := int62_to_63 hlo_bnd hhi_bnd (Int.le_add_one hcur_lo) (Int.add_le_add_right hcur_le 1)
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hx0_n'⟩ := run_en_next elay (Nat.lt_of_lt_of_le hrq hq_le) hmax_lt
    h63_next.1.1 h63_c1.1.2 hpcn hregsn hst_n.hptrs hcur_n hx0_n
  have hmem_n'_dfs : MemExcept sn sn' (EnumDfsMod elay 0) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr ha =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at ha ⊢; simp only [EnumLayout.xAddr] at ha; omega))))))
  have hst_n' := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (cyEnTryPass_leaf_next (b - a)) (cyEnTryPass_leaf_next (b - a)),
    hpcn', hregsn', hmemn_dfs.trans hmem_n'_dfs, hst_n', ?_, hx0_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (Or.inr (by simp [EnumLayout.hiAddr, EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.hiAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr] at h; omega), hhi_c]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr] at h; omega), hnz_c]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.sjAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.remAddr] at h
            have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by omega); omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr] at h; omega), hsj_c]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : 1 * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              have := Nat.mul_le_mul_right (8 * FP_L_W) (show 1 ≤ FP_MAX_Q by omega)
              have h2 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
              omega
            omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega), hrem_c]
  · intro u hu1 hu2
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (Or.inr (by simp [EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.xAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hxu_c u hu1 hu2]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hrem0_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (Or.inr (by simp [EnumLayout.bestXAddr, EnumLayout.xAddr]; omega)), hbxn t ht]

/-- Full level-0 inner loop over `cur ∈ [lo, hi + 1]`. -/
theorem run_en_leaf_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {aBound : Nat → Nat} {x_suf : Nat → Int} {rem hi : Int}
    (hrq : 0 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hhi_eq : hi = fpHi FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLo FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) →
      FPRegs elay.toFPLayout sc →
      EnumStatic elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 0 →
      rdW sc (elay.xAddr 0) = BitVec.ofInt 64 cur →
      rdW sc (elay.hiAddr 0) = BitVec.ofInt 64 hi →
      rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf →
      getS sc (elay.remAddr 1) FP_L_W = rem →
      (∀ u, 0 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf (cnt * cyEnTryLeaf (b - a) + cyEnTailUp) (cnt * cyEnTryLeaf (b - a) + cyEnTailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (EnumDfsMod elay 0) ∧
        (1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 1) ∧
        (1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bX' t)) ∧
        BestInv MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → cur ≤ y 0 → y 0 ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  have hlo_bnd := (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by rw [hhi_eq]; exact (harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt hhi_c hcnt
    have h63 := int62_to_63 hlo_bnd hhi_bnd hlo_c hhi_c
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ := run_en_try_finish elay hrq harith.hq_le harith.hmax_lt hret
      h63.1.1 h63.1.2 h63.2.1 h63.2.2 hgt hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hbr_c hbx_c
    exact ⟨su, bRem, bX, ru.mono (by simp) (by simp), hregsu, hmemu, hlt_u, heq_u, hbru, hbxu,
      hbInv, le_rfl, fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hx0_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en_leaf_iter elay hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv
        hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hx0_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hcy_eq : cyEnTryLeaf (b - a) + (m * cyEnTryLeaf (b - a) + cyEnTailUp) = (m + 1) * cyEnTryLeaf (b - a) + cyEnTailUp := by
      rw [Nat.succ_mul]; ring
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq hcy_eq) (le_of_eq hcy_eq),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hy0 : y 0 = cur
    · exact hble2.trans (hmin1 y hy_u hy0 hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hy0))) hc2 hy_nz hy_tree

/-- Per-candidate cycle cost at internal level `j + 1`. -/
noncomputable def intIterCost (D : Nat → Int) (a q j : Nat) (aBound : Nat → Nat)
    (sj rem t : Int) : Nat :=
  let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
  cyEnTryFailCost + if 1 ≤ rem' then
    cyEnTryInt + fpDfsBound aBound q j (fpPadRem FP_P D a (j + 1) rem' / fpRTop FP_P D a q)
  else 0

/-- Single iteration of internal level `j + 1` given child DFS oracle at level `j`. -/
theorem run_en_int_iter {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {aBound : Nat → Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (hrq : j + 1 < b - a) (hab : b ≤ k) (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hcur_lo : fpLo FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi) (hhi_eq : hi = fpHi FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hbInv : BestInv MU D a (b - a) bRem bX)
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) →
      FPRegs elay.toFPLayout s_c →
      EnumStatic elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → rdW s_c (elay.xAddr u) = BitVec.ofInt 64 (x_c u)) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, rdW s_c (elay.bestXAddr t) = BitVec.ofInt 64 (bestXc t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a)))
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a))) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (EnumDfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y))
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : EnumStatic elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1))
    (hxr_c : rdW sc (elay.xAddr (j + 1)) = BitVec.ofInt 64 cur)
    (hhi_c : rdW sc (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi)
    (hnz_c : rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr (j + 2)) FP_L_W = rem)
    (hxu_c : ∀ u, j + 1 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u))
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) :
    let sj := fpSj MU a (j + 1) (b - a) x_suf
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn' (intIterCost D a (b - a) j aBound sj rem cur)
        (intIterCost D a (b - a) j aBound sj rem cur) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (EnumDfsMod elay (j + 1)) ∧
      EnumStatic elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      rdW sn' (elay.xAddr (j + 1)) = BitVec.ofInt 64 (cur + 1) ∧
      rdW sn' (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi ∧
      rdW sn' (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr (j + 1)) FP_L_W = sj ∧
      getS sn' (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → rdW sn' (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn' (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  classical
  intro sj
  have hq_le := harith.hq_le
  have hmax_lt := harith.hmax_lt
  have hDr_pos := harith.hD_pos (j + 1) hrq
  have hlo_bnd := (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by
    rw [hhi_eq]; exact (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbnd_cur : TryArithBounds sj cur (D (a + (j + 1))) rem :=
    (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have h63 := int62_cur_hi hlo_bnd hhi_bnd hcur_lo hcur_le
  set nz0 : Bool := decide (∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  have hnz_c' : rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if nz0 then 1 else 0) := by
    simpa only [nz0, decide_eq_true_eq] using hnz_c
  obtain ⟨st, hregst, hremt, hfail, _, hdesc⟩ := run_en_try_body elay (nz := nz0) hrq hab hq_le hmax_lt
    harith.hPW_pos (Nat.lt_of_lt_of_le (by omega : FP_P_WORDS < FP_P_WORDS + 2) harith.hPW_gap)
    harith.hP_eq (lt_trans harith.hLW_lt (by decide))
    h63.1.1 h63.1.2 h63.2.1 h63.2.2 hcur_le hDr_pos hbnd_cur
    hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hxr_c hhi_c hnz_c' hsj_c hrem_c (hst_c.hD (j + 1) hrq)
  obtain ⟨rem', hrem'_w⟩ : ∃ v : Int, RemDef v (rem - fpTerm FP_P (D (a + (j + 1))) sj cur) := ⟨_, ⟨rfl⟩⟩
  rw [← hrem'_w.eq] at hremt hfail hdesc
  set x_cur : Nat → Int := fun u => if u = j + 1 then cur else x_suf u
  -- Merge fail and descend+child into state sn at lbl_en_next
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn (intIterCost D a (b - a) j aBound sj rem cur - cyEnNext)
        (intIterCost D a (b - a) j aBound sj rem cur - cyEnNext) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (EnumDfsMod elay (j + 1)) ∧
      EnumStatic elay MU D a b ret sn ∧
      rdW sn (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      rdW sn (elay.xAddr (j + 1)) = BitVec.ofInt 64 cur ∧
      rdW sn (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi ∧
      rdW sn (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn (elay.sjAddr (j + 1)) FP_L_W = sj ∧
      getS sn (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → rdW sn (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, rdW sn (elay.bestXAddr t) = BitVec.ofInt 64 (bX1 t)) ∧
      BestInv MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hlt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hlt1
      have hmemf_dfs : MemExcept sc st (EnumDfsMod elay (j + 1)) := hmemf.mono fun addr h => Or.inl (by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            unfold InRange at h ⊢; simp only [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemf_dfs
      have hdisj_f : ∀ addr, ¬EnumScratchMod elay addr → ¬InRange addr (elay.remAddr (j + 1)) (elay.remAddr (j + 1) + 8 * FP_L_W) →
          addr < 2 ^ 64 → rdW st addr = rdW sc addr := fun addr h1 h2 ha => hmemf addr ha (fun h => by rcases h with h|h; exact h1 h; exact h2 h)
      have hcost_f : cyEnTryFail ≤ intIterCost D a (b - a) j aBound sj rem cur - cyEnNext := by
        unfold intIterCost cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [not_le.mpr hlt1, ↓reduceIte]
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1; omega
      refine ⟨st, bRem, bX, rf.mono hcost_f hcost_f, hpcf, hregst, hmemf_dfs, hst_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv, le_rfl, ?_⟩
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega) (by have := elay.ehdr_ok.lt_pow64; omega), hcur_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega), hxr_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.hiAddr, EnumLayout.remAddr] at h; omega) (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega), hhi_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr] at h; omega) (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega), hnz_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hmemf.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hsj_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hmemf.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W); omega), hrem_c]
      · intro u hu1 hu2
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega) (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega), hxu_c u hu1 hu2]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hbr_c]
      · intro t ht
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1
        rw [hdisj_f _ (fun h => by unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega)
            (fun h => by unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega) (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega), hbx_c t ht]
      · intro y hy_u hyj _ hy_tree
        have htail_le := fpTailRho_le_fpRho (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) harith.hD_pos
        have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y = fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ hrq, hyj, fpSj_congr_tail (fun u hu1 hu2 => hy_u u hu1 hu2),
              fpTailRho_congr (fun u hu1 hu2 => hy_u u (Nat.lt_of_succ_le hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hge1 : 1 ≤ rem' := not_lt.mp hlt1
      obtain ⟨rp, hpcp, hmemp, hcurp, hnzp⟩ := hdesc ⟨hge1, Nat.succ_pos j⟩
      have hmemp_dfs : MemExcept sc st (EnumDfsMod elay (j + 1)) := hmemp.mono fun addr h => Or.inl (by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1
        rcases h with h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            simp only [EnumLayout.nzAddr, Nat.add_sub_cancel] at h; unfold InRange; omega))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
            unfold InRange at h ⊢; simp only [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hrem'_eq : rem' = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_cur := by
        have h1 : fpTailRho FP_P MU D a (j + 1) (b - a) x_cur =
            fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ hrq]
          have h0 : x_cur (j + 1) = cur := by simp [x_cur]
          have hsj_eq : fpSj MU a (j + 1) (b - a) x_cur = sj := fpSj_congr_tail fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
          have ht_eq : fpTailRho FP_P MU D a (j + 2) (b - a) x_cur = fpTailRho FP_P MU D a (j + 2) (b - a) x_suf :=
            fpTailRho_congr fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_succ_le hu1)]
          rw [h0, hsj_eq, ht_eq]
        linarith [hrem'_w.eq]
      have hnz_eq : (nz0 || decide (cur ≠ 0)) =
          decide (∃ t, j < t ∧ t < b - a ∧ x_cur t ≠ 0) := by
        apply Bool.eq_iff_iff.mpr
        simp only [nz0, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro (⟨t, ht1, ht2, ht3⟩ | hcur0)
          · exact ⟨t, Nat.lt_of_succ_lt ht1, ht2, by simp [x_cur, Nat.ne_of_gt ht1, ht3]⟩
          · exact ⟨j + 1, Nat.lt_succ_self j, hrq, by simp [x_cur, hcur0]⟩
        · rintro ⟨t, ht1, ht2, ht3⟩
          by_cases htj : t = j + 1
          · subst htj; right; simp [x_cur] at ht3; exact ht3
          · left; exact ⟨t, Nat.lt_of_le_of_ne (Nat.succ_le_of_lt ht1) (Ne.symm htj), ht2, by simp [x_cur, htj] at ht3; exact ht3⟩
      have hnzp' : rdW st (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_cur t ≠ 0 then 1 else 0) := by
        simpa only [Nat.add_sub_cancel, hnz_eq, decide_eq_true_eq] using hnzp
      have hx_t : ∀ u, j < u → u < b - a → rdW st (elay.xAddr u) = BitVec.ofInt 64 (x_cur u) := fun u hu1 hu2 => by
        rw [hmemp _ (by clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq; have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (fun h => by
          clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.xAddr] at h; omega
          · simp only [EnumLayout.xAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.xAddr, EnumLayout.remAddr] at h; omega)]
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hxr_c]
        · simp [x_cur, huj, hxu_c u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem := by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq
        rw [hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hbr_c]
      have hbx_t : ∀ t < b - a, rdW st (elay.bestXAddr t) = BitVec.ofInt 64 (bX t) := fun t ht => by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq
        rw [hmemp _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.bestXAddr] at h; omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega), hbx_c t ht]
      obtain ⟨sd, bRem1, bX1, rd, hregsd, hmemd, hlt_d, _, hbrd, hbxd, hbInv1, hble1, hmind⟩ :=
        hchild x_cur bX rem' bRem st (lt_of_lt_of_le zero_lt_one hge1) hrem'_eq hbInv hpcp hregst hst_t
          (by simpa [Nat.add_sub_cancel] using hcurp) hnzp' hremt hx_t hbr_t hbx_t
      have hmemd_up : MemExcept st sd (EnumDfsMod elay (j + 1)) := hmemd.mono fun _ h => enumDfsMod_mono elay (Nat.le_succ j) h
      have hst_d := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_t hmemd_up
      have hpar := dfsMod_preserves_parent (r := j + 1) (Nat.succ_pos j) (Nat.lt_of_lt_of_le hrq hq_le) (by simpa [Nat.add_sub_cancel] using hmemd)
      have hcost_d : cyEnTryPass + fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) rem' / fpRTop FP_P D a (b - a)) ≤
          intIterCost D a (b - a) j aBound sj rem cur - cyEnNext := by
        unfold intIterCost cyEnTryInt cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [hge1, ↓reduceIte]
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind; omega
      refine ⟨sd, bRem1, bX1, (rp.thenDo rd).mono hcost_d hcost_d, (hlt_d hrq).1, hregsd,
        hmemp_dfs.trans hmemd_up, hst_d, (hlt_d hrq).2, ?_, ?_, ?_, ?_, ?_, ?_, hbrd, hbxd, hbInv1, hble1, ?_⟩
      · rw [hpar.1 (j + 1) le_rfl (Nat.lt_of_lt_of_le hrq hq_le), hx_t (j + 1) (Nat.lt_succ_self j) hrq]; simp [x_cur]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.1 (j + 1) le_rfl (by omega), hmemp _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (fun h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.hiAddr] at h; omega
          · simp only [EnumLayout.hiAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.hiAddr, EnumLayout.remAddr] at h; omega), hhi_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.2.1 (j + 1) le_rfl (by omega), hmemp _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · simp only [EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.nzAddr, EnumLayout.remAddr] at h; omega), hnz_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.2.2.2 (j + 1) le_rfl (by omega), hmemp.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.sjAddr] at h; omega
          · simp only [EnumLayout.sjAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.remAddr] at h
            have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
              rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
            omega), hsj_c]
      · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 hrem'_w hrem_pos hDr_pos hbInv hlt1 hge1 hrem'_eq hbInv1 hble1 hmind
        rw [hpar.2.2.2.1 (j + 2) (by omega) (by omega), hmemp.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          rcases h with h|h|h|h
          · unfold EnumScratchMod InRange at h; simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega
          · simp only [EnumLayout.remAddr] at h; omega
          · simp only [EnumLayout.remAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.remAddr] at h
            have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W); omega), hrem_c]
      · intro u hu1 hu2
        rw [hpar.1 u (Nat.le_of_lt hu1) (Nat.lt_of_lt_of_le hu2 hq_le), hx_t u (Nat.lt_of_succ_lt hu1) hu2]; simp [x_cur, Nat.ne_of_gt hu1]
      · intro y hy_u hyj hy_nz hy_tree
        refine hmind y (fun u hu1 hu2 => ?_) hy_nz hy_tree
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hyj]
        · simp [x_cur, huj, hy_u u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hst_n, hcur_n, hxr_n, hhi_n, hnz_n, hsj_n, hrem_n, hxu_n, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  have h63_next := int62_to_63 hlo_bnd hhi_bnd hcur_lo (Int.le_add_one hcur_le)
  have h63_c1 := int62_to_63 hlo_bnd hhi_bnd (Int.le_add_one hcur_lo) (Int.add_le_add_right hcur_le 1)
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hxr_n'⟩ := run_en_next elay (Nat.lt_of_lt_of_le hrq hq_le) hmax_lt
    h63_next.1.1 h63_c1.1.2 hpcn hregsn hst_n.hptrs hcur_n hxr_n
  have hmem_n'_dfs : MemExcept sn sn' (EnumDfsMod elay (j + 1)) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr ha =>
      Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
        clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
        unfold InRange at ha ⊢; simp only [EnumLayout.xAddr] at ha; omega))))))
  have hst_n' := enumStatic_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  have hcy_ge : cyEnNext ≤ intIterCost D a (b - a) j aBound sj rem cur := by
    unfold intIterCost cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1; omega
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (Nat.sub_add_cancel hcy_ge |>.le) (Nat.sub_add_cancel hcy_ge |>.le),
    hpcn', hregsn', hmemn.trans hmem_n'_dfs, hst_n', ?_, hxr_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.hiArr_ok.lt_pow64; simp [EnumLayout.hiAddr]; omega) (Or.inr (by simp [EnumLayout.hiAddr, EnumLayout.xAddr]; omega)), hhi_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)), hnz_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega), hsj_n]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega), hrem_n]
  · intro u hu1 hu2
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.xArr_ok.lt_pow64; simp [EnumLayout.xAddr]; omega) (Or.inr (by simp [EnumLayout.xAddr]; omega)), hxu_n u hu1 hu2]
  · clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
      unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    clear hrem_eq hcur_lo hcur_le hhi_eq hlo_bnd hhi_bnd hbnd_cur h63 h63_next h63_c1 hrem'_w hrem_pos hDr_pos hbInv hbInv1 hble1 hmin1
    rw [hmemn' _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (Or.inr (by simp [EnumLayout.bestXAddr, EnumLayout.xAddr]; omega)), hbxn t ht]

/-- Full internal level `j + 1` loop over `cur ∈ [lo, hi + 1]`. -/
theorem run_en_int_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {aBound : Nat → Nat} {x_suf : Nat → Int} {rem hi : Int}
    (hrq : j + 1 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnumArithOk MU D a b aBound)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hhi_eq : hi = fpHi FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) →
      FPRegs elay.toFPLayout s_c →
      EnumStatic elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → rdW s_c (elay.xAddr u) = BitVec.ofInt 64 (x_c u)) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, rdW s_c (elay.bestXAddr t) = BitVec.ofInt 64 (bestXc t)) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a)))
          (fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a))) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (EnumDfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bestX1 t)) ∧
        BestInv MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLo FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_try) →
      FPRegs elay.toFPLayout sc →
      EnumStatic elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1) →
      rdW sc (elay.xAddr (j + 1)) = BitVec.ofInt 64 cur →
      rdW sc (elay.hiAddr (j + 1)) = BitVec.ofInt 64 hi →
      rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf →
      getS sc (elay.remAddr (j + 2)) FP_L_W = rem →
      (∀ u, j + 1 < u → u < b - a → rdW sc (elay.xAddr u) = BitVec.ofInt 64 (x_suf u)) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, rdW sc (elay.bestXAddr t) = BitVec.ofInt 64 (bX t)) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf
          ((∑ t ∈ Finset.Icc cur hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEnTailUp)
          ((∑ t ∈ Finset.Icc cur hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEnTailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (EnumDfsMod elay (j + 1)) ∧
        (j + 2 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 2)) ∧
        (j + 2 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (bX' t)) ∧
        BestInv MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → cur ≤ y (j + 1) → y (j + 1) ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  have hlo_bnd := (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.1
  have hhi_bnd : hi + 1 < 2 ^ 62 := by rw [hhi_eq]; exact (harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq).2.2.2.2.1.2
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt hhi_c hcnt
    have h63 := int62_to_63 hlo_bnd hhi_bnd hlo_c hhi_c
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ := run_en_try_finish elay hrq harith.hq_le harith.hmax_lt hret
      h63.1.1 h63.1.2 h63.2.1 h63.2.2 hgt hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hbr_c hbx_c
    have hemp : Finset.Icc cur hi = ∅ := Finset.Icc_eq_empty (not_le_of_gt hgt)
    exact ⟨su, bRem, bX, ru.mono (by rw [hemp, Finset.sum_empty, Nat.zero_add]) (by rw [hemp, Finset.sum_empty, Nat.zero_add]),
      hregsu, hmemu, hlt_u, heq_u, hbru, hbxu, hbInv, le_rfl, fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hxr_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en_int_iter elay hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hchild
        hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hxr_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
      clear hrem_eq hhi_eq hlo_bnd hhi_bnd hlo_c hhi_c hcnt
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : cur ∉ Finset.Icc (cur + 1) hi := by simp
    have hsum_eq : ∑ t ∈ Finset.Icc cur hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t =
        intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem cur +
          ∑ t ∈ Finset.Icc (cur + 1) hi, intIterCost D a (b - a) j aBound (fpSj MU a (j + 1) (b - a) x_suf) rem t := by
      rw [hins, Finset.sum_insert hnotmem]
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq (by rw [hsum_eq, Nat.add_assoc])) (le_of_eq (by rw [hsum_eq, Nat.add_assoc])),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hyj : y (j + 1) = cur
    · exact hble2.trans (hmin1 y hy_u hyj hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hyj))) hc2 hy_nz hy_tree

end HermiteSVP.Gen

end _mod_Submission_GenFPEnumHelpers

section _mod_Submission_GenFPEnumInit

/-!
# Verified `fp_enum_block` Initialization (`1321..1424` → `en_fresh` 1425)

100% parameter-invariant across all Layer 2 tracks (`dim-32..dim-1024`):
1. `run_en_init_hdr` (`1321..1356`): computes `eb = sbEnd`, writes `sb + 240 = eb`,
   saves `ra`, `a`, `b`, `q`, `0`, all 8 enum array pointers, `bestX[0] := 1`, `x29 := 1`.
2. `run_en_init_bx` (`1357..1365`): zeroes `bestX[1..q-1]`.
3. `run_en_init_rem0a` (`1366..1392`): `T_Q = floor(1001 * D[a] / 1000)`.
4. `run_en_init_rem0b` (`1393..1424`): `rem0 = bestRem = rem[q] = fpRem0 (D a)`,
   `cur_r = q - 1`, `nz[q - 1] = 0`, falls into `en_fresh (1425)`.
-/

namespace HermiteSVP.Gen

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

def cyEnInit (q : Nat) : Nat :=
  232 + 12 * q + (7 + 9 * (2 * FP_L_W)) + (4 + 15 * (2 * FP_L_W)) +
  (5 + 6 * FP_L_W) + (200 + 200 * FP_L_W + 64 * FP_L_W * (76 + 40 * FP_L_W)) +
  (4 + 15 * FP_L_W) + 2 * (4 + 9 * FP_L_W)

private theorem getU_of_mem_eq_init {s s' : State} (h : s'.mem = s.mem) (ptr L : Nat) :
    getU s' ptr L = getU s ptr L :=
  getU_eq_of_rdW_eq fun t _ => rdW_of_mem_eq h (ptr + 8 * t)

private theorem getU_trunc_eq_init {s : State} {ptr L M : Nat}
    (hML : M ≤ L) (hnn : 0 ≤ getS s ptr L) (hlt : getS s ptr L < 2 ^ (64 * M)) :
    getU s ptr M = (getS s ptr L).toNat := by
  have hU_eq : (getU s ptr L : Int) = getS s ptr L := by
    unfold getS at hnn ⊢; dsimp only at hnn ⊢
    split_ifs at hnn ⊢ with h
    · rfl
    · have := getU_lt s ptr L; omega
  have hU_lt : getU s ptr L < 2 ^ (64 * M) := by
    have h1 : (getU s ptr L : Int) < (2 ^ (64 * M) : Nat) := by simpa [hU_eq] using hlt
    exact Int.ofNat_lt.mp h1
  have hsp := getU_split s ptr M (L - M)
  rw [Nat.add_sub_of_le hML] at hsp
  have hhi0 : getU s (ptr + 8 * M) (L - M) = 0 := by
    by_contra hne
    have hge : 1 ≤ getU s (ptr + 8 * M) (L - M) := Nat.pos_of_ne_zero hne
    have : 2 ^ (64 * M) ≤ 2 ^ (64 * M) * getU s (ptr + 8 * M) (L - M) :=
      Nat.le_mul_of_pos_right _ hge
    omega
  rw [hhi0, mul_zero, add_zero] at hsp
  omega

private theorem getS_ediv_of_fdiv_init {a b q : Int} (hb : 0 < b)
    (h1 : b * q ≤ a) (h2 : a < b * (q + 1)) : q = a / b := by
  have hm := Int.mul_ediv_add_emod a b
  have hnn := Int.emod_nonneg a hb.ne'
  have hlt := Int.emod_lt_of_pos a hb
  nlinarith

private theorem cdivMod_to_enumScratch_init {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (hLW : 0 < FP_L_W) {a : Nat}
    (h : CdivMod (elay.slot 4) FP_L_W elay.sb elay.tb a) : EnumScratchMod elay a := by
  unfold CdivMod SdivHdr InRange at h
  unfold EnumScratchMod InRange
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|h|(h|h|h)|h|h|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

/-- Part 1a (`1321..1338`): computes `eb`, saves `sb+240=eb`, `eb+0=ra`, `a`, `b`, `q`, `0`, `xBase`, `bestXBase`. -/
private theorem run_en_init_hdr1 {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (_hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ sf : State, GuardedRunsLe regions s sf 34 34 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1339) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 80)) ∧
      sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x7 = BitVec.ofNat 64 elay.bestXBase ∧
      sf.getReg .x28 = BitVec.ofNat 64 (8 * FP_MAX_Q) ∧
      rdW sf (elay.sb + 240) = BitVec.ofNat 64 elay.eb ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (elay.eb + 8) = BitVec.ofNat 64 a ∧
      rdW sf (elay.eb + 16) = BitVec.ofNat 64 b ∧
      rdW sf (elay.eb + 48) = BitVec.ofNat 64 (b - a) ∧
      rdW sf (elay.eb + 64) = BitVec.ofNat 64 elay.xBase ∧
      rdW sf (elay.eb + 72) = BitVec.ofNat 64 elay.bestXBase := by
  have hk_lt : k ≤ FP_N := elay.hkN
  have hN_lt : FP_N < 2 ^ 20 := by decide
  have hs240 := elay.hdr_ok.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.word (show 0 < 16 by decide)
  have he1 := elay.ehdr_ok.word (show 1 < 16 by decide)
  have he2 := elay.ehdr_ok.word (show 2 < 16 by decide)
  have he5 := elay.ehdr_ok.word (show 5 < 16 by decide)
  have he6 := elay.ehdr_ok.word (show 6 < 16 by decide)
  have he8 := elay.ehdr_ok.word (show 8 < 16 by decide)
  have he9 := elay.ehdr_ok.word (show 9 < 16 by decide)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_addi_neg1_ex (regions := regions) (idx := 1321) (rd := .x5)
    (by omega) hpc dec_1321 hregs.hx8 (by omega) (by omega) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_mul_nat_ex (regions := regions) (idx := 1322) (rd := .x5)
    (by omega) hpc1 dec_1322 ((hr1 .x8 (by decide)).trans hregs.hx8) hx5_1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ := step_srli1_nat_ex (regions := regions) (idx := 1323) (rd := .x5)
    (by omega) hpc2 dec_1323 hx5_2 (by
      have h1 : k * (k - 1) ≤ FP_N * FP_N := Nat.mul_le_mul hk_lt (by omega)
      have h2 : FP_N * FP_N < 2 ^ 64 := by decide
      omega) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_li_nat_ex (regions := regions) (idx := 1324) (rd := .x6) (rd_nat := 8 * FP_L_MU)
    (by omega) hpc3 dec_1324 (by decide) (by decide) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ := step_mul_nat_ex (regions := regions) (idx := 1325) (rd := .x5)
    (by omega) hpc4 dec_1325 ((hr4 .x5 (by decide)).trans hx5_3) hx6_4 (by decide)
  have hs5 : ∀ r, r ≠ .x5 → r ≠ .x6 → s5.getReg r = s.getReg r := fun r h5 h6 =>
    (hr5 r h5).trans ((hr4 r h6).trans ((hr3 r h5).trans ((hr2 r h5).trans (hr1 r h5))))
  -- 1326: JAL x0 -> 17 (trampoline computing eb = sbEnd = x26 + tri*96 + 24k(k+22) + 3448)
  obtain ⟨s6a, r6a, hpc6a, hm6a, hr6a⟩ := step_j_ex (regions := regions) (s := s5)
    (idx := 1326) (target := 17) (by omega) hpc5 dec_1326
    (pc_jal_bwd (idx := 1326) (off := 2091916) (target := 17) (by decide) (by decide) (by omega) (by omega))
  -- 17: ADD x5, x26, x5
  obtain ⟨t17, rt17, hpct17, hmt17, hx5_17, hrt17⟩ := step_add_nat_ex (regions := regions) (s := s6a)
    (idx := 17) (rd := .x5) (by omega) hpc6a dec_17
    ((hr6a .x26).trans ((hs5 .x26 (by decide) (by decide)).trans hregs.hx26))
    ((hr6a .x5).trans hx5_5) (by decide)
  have hx8_t17 : t17.getReg .x8 = BitVec.ofNat 64 k :=
    (hrt17 .x8 (by decide)).trans ((hr6a .x8).trans ((hs5 .x8 (by decide) (by decide)).trans hregs.hx8))
  -- 18: ADDI x6, x8, 22
  obtain ⟨t18, rt18, hpct18, hmt18, hx6_18, hrt18⟩ := step_addi_nat_ex (regions := regions) (s := t17)
    (idx := 18) (rd := .x6) (rs1 := .x8) (off := 22) (by omega) hpct17 dec_18 hx8_t17
    (by decide) (by decide) (by decide)
  have hx8_t18 : t18.getReg .x8 = BitVec.ofNat 64 k := (hrt18 .x8 (by decide)).trans hx8_t17
  -- 19: MUL x6, x6, x8
  obtain ⟨t19, rt19, hpct19, hmt19, hx6_19, hrt19⟩ := step_mul_nat_ex (regions := regions) (s := t18)
    (idx := 19) (rd := .x6) (by omega) hpct18 dec_19 hx6_18 hx8_t18 (by decide)
  have hx8_t19 : t19.getReg .x8 = BitVec.ofNat 64 k := (hrt19 .x8 (by decide)).trans hx8_t18
  -- 20: SLLI x6, x6, 3
  obtain ⟨t20, rt20, hpct20, hmt20, hx6_20, hrt20⟩ := step_slli3_nat_ex (regions := regions) (s := t19)
    (idx := 20) (rd := .x6) (by omega) hpct19 dec_20 hx6_19
    (by
      have h1 : (k + 22) * k ≤ (FP_N + 22) * FP_N := Nat.mul_le_mul (by omega) (by omega)
      have h2 : (FP_N + 22) * FP_N < 2 ^ 61 := by decide
      omega) (by decide)
  -- 21: ADD x5, x5, x6
  obtain ⟨t21, rt21, hpct21, hmt21, hx5_21, hrt21⟩ := step_add_nat_ex (regions := regions) (s := t20)
    (idx := 21) (rd := .x5) (by omega) hpct20 dec_21
    ((hrt20 .x5 (by decide)).trans ((hrt19 .x5 (by decide)).trans ((hrt18 .x5 (by decide)).trans hx5_17)))
    hx6_20 (by decide)
  have hx6_t21 : t21.getReg .x6 = BitVec.ofNat 64 (8 * ((k + 22) * k)) := (hrt21 .x6 (by decide)).trans hx6_20
  -- 22: ADD x5, x5, x6
  obtain ⟨t22, rt22, hpct22, hmt22, hx5_22, hrt22⟩ := step_add_nat_ex (regions := regions) (s := t21)
    (idx := 22) (rd := .x5) (by omega) hpct21 dec_22 hx5_21 hx6_t21 (by decide)
  have hx6_t22 : t22.getReg .x6 = BitVec.ofNat 64 (8 * ((k + 22) * k)) := (hrt22 .x6 (by decide)).trans hx6_t21
  -- 23: ADD x5, x5, x6
  obtain ⟨t23, rt23, hpct23, hmt23, hx5_23, hrt23⟩ := step_add_nat_ex (regions := regions) (s := t22)
    (idx := 23) (rd := .x5) (by omega) hpct22 dec_23 hx5_22 hx6_t22 (by decide)
  -- 24: ADDI x6, x0, 1724
  obtain ⟨t24, rt24, hpct24, hmt24, hx6_24, hrt24⟩ := step_li_nat_ex (regions := regions) (s := t23)
    (idx := 24) (rd := .x6) (rd_nat := 1724) (by omega) hpct23 dec_24 (by decide) (by decide) (by decide)
  -- 25: ADDI x6, x6, 1724
  obtain ⟨t25, rt25, hpct25, hmt25, hx6_25, hrt25⟩ := step_addi_nat_ex (regions := regions) (s := t24)
    (idx := 25) (rd := .x6) (rs1 := .x6) (off := 1724) (by omega) hpct24 dec_25 hx6_24
    (by decide) (by decide) (by decide)
  have hx5_t25 : t25.getReg .x5 = BitVec.ofNat 64
      (elay.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU) + 8 * ((k + 22) * k) + 8 * ((k + 22) * k) + 8 * ((k + 22) * k)) :=
    (hrt25 .x5 (by decide)).trans ((hrt24 .x5 (by decide)).trans hx5_23)
  -- 26: ADD x5, x5, x6
  obtain ⟨t26, rt26, hpct26, hmt26, hx5_26, hrt26⟩ := step_add_nat_ex (regions := regions) (s := t25)
    (idx := 26) (rd := .x5) (by omega) hpct25 dec_26 hx5_t25 hx6_25 (by decide)
  -- 27: JAL x0 -> 1327
  obtain ⟨s6, r27, hpc6, hm6j, hr27⟩ := step_j_ex (regions := regions) (s := t26)
    (idx := 27) (target := 1327) (by omega) hpct26 dec_27
    (pc_jal_fwd (idx := 27) (off := 5200) (target := 1327) (by decide) (by omega))
  have hx5_6v : s6.getReg .x5 = BitVec.ofNat 64 elay.eb := by
    rw [hr27 .x5, hx5_26]
    congr 1
    have hsb1 : elay.toFPLayout.sbEnd =
        elay.sb + 8 * (32 + 21 * FP_L_W + k * k * FP_L_B + k * FP_L_BTMP + 3 * k * FP_L_W) :=
      elay.toFPLayout.sbEnd_eq
    have hsb2 : elay.sb = elay.muStore + (k * (k - 1) / 2) * (8 * FP_L_MU) :=
      elay.toFPLayout.hsb_formula
    rw [show elay.eb = elay.toFPLayout.sbEnd from rfl, hsb1, hsb2]
    set T : Nat := k * (k - 1) / 2
    unfold FP_L_W FP_L_B FP_L_BTMP FP_L_MU
    ring
  have htr26 : ∀ r, r ≠ .x5 → r ≠ .x6 → t26.getReg r = s5.getReg r := fun r h5 h6 =>
    (hrt26 r h5).trans ((hrt25 r h6).trans ((hrt24 r h6).trans ((hrt23 r h5).trans
      ((hrt22 r h5).trans ((hrt21 r h5).trans ((hrt20 r h6).trans ((hrt19 r h6).trans
        ((hrt18 r h6).trans ((hrt17 r h5).trans (hr6a r))))))))))
  have hregs6 : FPRegs elay.toFPLayout s6 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr27 reg).trans ((htr26 reg hne.1 hne.2).trans (hs5 reg hne.1 hne.2))) hregs
  have hm6_s : s6.mem = s.mem :=
    hm6j.trans (hmt26.trans (hmt25.trans (hmt24.trans (hmt23.trans (hmt22.trans (hmt21.trans
      (hmt20.trans (hmt19.trans (hmt18.trans (hmt17.trans (hm6a.trans (hm5.trans (hm4.trans
        (hm3.trans (hm2.trans hm1)))))))))))))))
  have hr6 : ∀ r, r ≠ .x5 → r ≠ .x6 → s6.getReg r = s5.getReg r := fun r h5 h6 =>
    (hr27 r).trans (htr26 r h5 h6)
  have r6b := (GuardedRunsLe.of_exact r6a).thenDo (GuardedRunsLe.of_exact rt17)
  have r6c := r6b.thenDo (GuardedRunsLe.of_exact rt18)
  have r6d := r6c.thenDo (GuardedRunsLe.of_exact rt19)
  have r6e := r6d.thenDo (GuardedRunsLe.of_exact rt20)
  have r6f := r6e.thenDo (GuardedRunsLe.of_exact rt21)
  have r6g := r6f.thenDo (GuardedRunsLe.of_exact rt22)
  have r6h := r6g.thenDo (GuardedRunsLe.of_exact rt23)
  have r6i := r6h.thenDo (GuardedRunsLe.of_exact rt24)
  have r6j := r6i.thenDo (GuardedRunsLe.of_exact rt25)
  have r6k := r6j.thenDo (GuardedRunsLe.of_exact rt26)
  have r6 : GuardedRunsLe regions s5 s6 12 13 := r6k.thenDo (GuardedRunsLe.of_exact r27)
  -- 1327..1333: store eb, ra, a, b, q, 0
  obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
    (idx := 1327) (addr := elay.sb + 240) (by omega) hpc6 dec_1327
    (by rw [hregs6.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2
  obtain ⟨s8, r8, hpc8, hwr8, hfr8, hr8⟩ := step_sd_ex (regions := regions) (s := s7)
    (idx := 1328) (addr := elay.eb + 0) (by omega) hpc7 dec_1328
    (by rw [(hr7 .x5).trans hx5_6v, sext12_zero, BitVec.add_zero]; rfl) he0.1 he0.2.1 he0.2.2
  obtain ⟨s9, r9, hpc9, hwr9, hfr9, hr9⟩ := step_sd_ex (regions := regions) (s := s8)
    (idx := 1329) (addr := elay.eb + 8) (by omega) hpc8 dec_1329
    (by rw [(hr8 .x5).trans ((hr7 .x5).trans hx5_6v), show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he1.1 he1.2.1 he1.2.2
  obtain ⟨s10, r10, hpc10, hwr10, hfr10, hr10⟩ := step_sd_ex (regions := regions) (s := s9)
    (idx := 1330) (addr := elay.eb + 16) (by omega) hpc9 dec_1330
    (by rw [(hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans hx5_6v)), show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
    he2.1 he2.2.1 he2.2.2
  have hx10_10 : s10.getReg .x10 = BitVec.ofNat 64 a :=
    (hr10 .x10).trans ((hr9 .x10).trans ((hr8 .x10).trans ((hr7 .x10).trans ((hr6 .x10 (by decide) (by decide)).trans
      ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
        ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))))))
  have hx11_10 : s10.getReg .x11 = BitVec.ofNat 64 b :=
    (hr10 .x11).trans ((hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans ((hr6 .x11 (by decide) (by decide)).trans
      ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans
        ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11)))))))))
  obtain ⟨s11, r11, hpc11, hm11, hx6_11, hr11⟩ := step_alu_ex (regions := regions) (s := s10)
    (idx := 1331) (rd := .x6) (val := BitVec.ofNat 64 (b - a)) (by omega) hpc10 dec_1331
    rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩
    (by dsimp only [execInstrBr]; rw [hx11_10, hx10_10]
        refine congrArg (fun v => (s10.setReg .x6 v).setPC (s10.pc + 4)) ?_
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show b < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
            Nat.mod_eq_of_lt (show b - a < 2 ^ 64 by omega)]
        rw [show 2 ^ 64 - a + b = (b - a) + 2 ^ 64 by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (show b - a < 2 ^ 64 by omega)]) (by decide)
  have hx5_11 : s11.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr11 .x5 (by decide)).trans ((hr10 .x5).trans ((hr9 .x5).trans ((hr8 .x5).trans ((hr7 .x5).trans hx5_6v))))
  obtain ⟨s12, r12, hpc12, hwr12, hfr12, hr12⟩ := step_sd_ex (regions := regions) (s := s11)
    (idx := 1332) (addr := elay.eb + 48) (by omega) hpc11 dec_1332
    (by rw [hx5_11, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he6.1 he6.2.1 he6.2.2
  obtain ⟨s13, r13, hpc13, hwr13, hfr13, hr13⟩ := step_sd_ex (regions := regions) (s := s12)
    (idx := 1333) (addr := elay.eb + 40) (by omega) hpc12 dec_1333
    (by rw [(hr12 .x5).trans hx5_11, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
    he5.1 he5.2.1 he5.2.2
  have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr13 .x5).trans ((hr12 .x5).trans hx5_11)
  have hregs13 : FPRegs elay.toFPLayout s13 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne6 : reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 reg).trans ((hr12 reg).trans ((hr11 reg hne6).trans ((hr10 reg).trans ((hr9 reg).trans ((hr8 reg).trans (hr7 reg))))))) hregs6
  -- 1334..1352: compute & store 8 array pointers
  obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_addi_nat_ex (idx := 1334) (rd := .x7) (off := 128)
    (by omega) hpc13 dec_1334 hx5_13 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hwr15, hfr15, hr15⟩ := step_sd_ex (regions := regions) (s := s14)
    (idx := 1335) (addr := elay.eb + 64) (by omega) hpc14 dec_1335
    (by rw [(hr14 .x5 (by decide)).trans hx5_13, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2
  obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := step_li_nat_ex (idx := 1336) (rd := .x28) (rd_nat := 8 * FP_MAX_Q)
    (by omega) hpc15 dec_1336 (by decide) (by decide) (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx7_17, hr17⟩ := step_add_nat_ex (idx := 1337) (rd := .x7)
    (by omega) hpc16 dec_1337 ((hr16 .x7 (by decide)).trans ((hr15 .x7).trans hx7_14)) hx28_16 (by decide)
  obtain ⟨s18, r18, hpc18, hwr18, hfr18, hr18⟩ := step_sd_ex (regions := regions) (s := s17)
    (idx := 1338) (addr := elay.eb + 72) (by omega) hpc17 dec_1338
    (by rw [(hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5).trans ((hr14 .x5 (by decide)).trans hx5_13))),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    he9.1 he9.2.1 he9.2.2
  have hx5_18 : s18.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr18 .x5).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5).trans ((hr14 .x5 (by decide)).trans hx5_13))))
  have hx28_18 : s18.getReg .x28 = BitVec.ofNat 64 (8 * FP_MAX_Q) :=
    (hr18 .x28).trans ((hr17 .x28 (by decide)).trans hx28_16)
  have hregs18 : FPRegs elay.toFPLayout s18 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x28 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr18 reg).trans ((hr17 reg hne.1).trans ((hr16 reg hne.2).trans ((hr15 reg).trans (hr14 reg hne.1))))) hregs13
  have hge_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hmem18 : MemExcept s s18 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb (elay.eb + 80)) := by
    intro addr ha hnot
    have hnot_eb : ¬(elay.eb ≤ addr ∧ addr < elay.eb + 80) := fun h => hnot (Or.inr h)
    have hne_s : addr ≠ elay.sb + 240 := fun h => hnot (Or.inl h)
    have hne_off : ∀ off : Nat, off < 80 → addr ≠ elay.eb + off := fun off hoff heq => hnot_eb ⟨by omega, by omega⟩
    rw [hfr18 addr ha (hne_off 72 (by decide)), rdW_of_mem_eq (hm17.trans hm16),
        hfr15 addr ha (hne_off 64 (by decide)), rdW_of_mem_eq hm14,
        hfr13 addr ha (hne_off 40 (by decide)), hfr12 addr ha (hne_off 48 (by decide)), rdW_of_mem_eq hm11,
        hfr10 addr ha (hne_off 16 (by decide)), hfr9 addr ha (hne_off 8 (by decide)),
        hfr8 addr ha (hne_off 0 (by decide)), hfr7 addr ha hne_s, rdW_of_mem_eq hm6_s]
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hlt_s := elay.hdr_ok.lt_pow64
  have hr_a := (((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r6
  have hr_b := ((((((GuardedRunsLe.of_exact r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)).thenDo
    (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)
  have hr_c := ((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)
  refine ⟨s18, ((hr_a.thenDo hr_b).thenDo hr_c).mono (by decide) (by simp only [instructionCycles]; decide),
    hpc18, hregs18, hmem18, hx5_18, (hr18 .x7).trans hx7_17, hx28_18, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11,
        hfr10 _ (by omega) (by omega), hfr9 _ (by omega) (by omega), hfr8 _ (by omega) (by omega), hwr7, hx5_6v]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11,
        hfr10 _ (by omega) (by omega), hfr9 _ (by omega) (by omega), hwr8,
        (hr7 .x1).trans ((hr6 .x1 (by decide) (by decide)).trans ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans
          ((hr3 .x1 (by decide)).trans ((hr2 .x1 (by decide)).trans ((hr1 .x1 (by decide)).trans hra))))))]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11, hfr10 _ (by omega) (by omega), hwr9,
        (hr8 .x10).trans ((hr7 .x10).trans ((hr6 .x10 (by decide) (by decide)).trans ((hr5 .x10 (by decide)).trans
          ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10)))))))]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hfr12 _ (by omega) (by omega), rdW_of_mem_eq hm11, hwr10,
        (hr9 .x11).trans ((hr8 .x11).trans ((hr7 .x11).trans ((hr6 .x11 (by decide) (by decide)).trans ((hr5 .x11 (by decide)).trans
          ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans ((hr1 .x11 (by decide)).trans hx11))))))))]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hfr15 _ (by omega) (by omega), rdW_of_mem_eq hm14,
        hfr13 _ (by omega) (by omega), hwr12, hx6_11]
  · rw [hfr18 _ (by omega) (by omega), rdW_of_mem_eq (hm17.trans hm16), hwr15, hx7_14]
    exact congrArg (BitVec.ofNat 64) rfl
  · rw [hwr18, hx7_17]
    exact congrArg (BitVec.ofNat 64) rfl

/-- Part 1 (`1321..1356`): sets up `eb`, `EnumPtrs`, `eb+0 = ra`, `bestX[0] = 1`, `x29 = 1`. -/
private theorem run_en_init_hdr {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b) :
    ∃ sf : State, GuardedRunsLe regions s sf 57 57 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_bx) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb elay.enumEnd) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      rdW sf (elay.bestXAddr 0) = BitVec.ofInt 64 1 ∧
      sf.getReg .x29 = BitVec.ofNat 64 1 := by
  have he9r := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he10 := elay.ehdr_ok.word (show 10 < 16 by decide)
  have he11 := elay.ehdr_ok.word (show 11 < 16 by decide)
  have he12 := elay.ehdr_ok.word (show 12 < 16 by decide)
  have he13 := elay.ehdr_ok.word (show 13 < 16 by decide)
  have he14 := elay.ehdr_ok.word (show 14 < 16 by decide)
  have he15 := elay.ehdr_ok.word (show 15 < 16 by decide)
  have hbx0 := elay.bestXArr_ok.word (show 0 < FP_MAX_Q by decide)
  obtain ⟨s18, r_p1, hpc18, hregs18, hmem18, hx5_18, hx7_18, hx28_18,
    heb_18, hra_18, ha_18, hb_18, hq_18, hpx_18, hpbx_18⟩ :=
    run_en_init_hdr1 elay hq_pos hab hret hpc hregs hra hx10 hx11
  obtain ⟨s19, r19, hpc19, hm19, hx7_19, hr19⟩ := step_add_nat_ex (idx := 1339) (rd := .x7)
    (by omega) hpc18 dec_1339 hx7_18 hx28_18 (by decide)
  obtain ⟨s20, r20, hpc20, hwr20, hfr20, hr20⟩ := step_sd_ex (regions := regions) (s := s19)
    (idx := 1340) (addr := elay.eb + 80) (by omega) hpc19 dec_1340
    (by rw [(hr19 .x5 (by decide)).trans hx5_18, show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he10.1 he10.2.1 he10.2.2
  obtain ⟨s21, r21, hpc21, hm21, hx7_21, hr21⟩ := step_add_nat_ex (idx := 1341) (rd := .x7)
    (by omega) hpc20 dec_1341 ((hr20 .x7).trans hx7_19) ((hr20 .x28).trans ((hr19 .x28 (by decide)).trans hx28_18)) (by decide)
  obtain ⟨s22, r22, hpc22, hwr22, hfr22, hr22⟩ := step_sd_ex (regions := regions) (s := s21)
    (idx := 1342) (addr := elay.eb + 88) (by omega) hpc21 dec_1342
    (by rw [(hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans hx5_18)),
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    he11.1 he11.2.1 he11.2.2
  obtain ⟨s23, r23, hpc23, hm23, hx7_23, hr23⟩ := step_add_nat_ex (idx := 1343) (rd := .x7)
    (by omega) hpc22 dec_1343 ((hr22 .x7).trans hx7_21)
    ((hr22 .x28).trans ((hr21 .x28 (by decide)).trans ((hr20 .x28).trans ((hr19 .x28 (by decide)).trans hx28_18)))) (by decide)
  obtain ⟨s24, r24, hpc24, hwr24, hfr24, hr24⟩ := step_sd_ex (regions := regions) (s := s23)
    (idx := 1344) (addr := elay.eb + 96) (by omega) hpc23 dec_1344
    (by rw [(hr23 .x5 (by decide)).trans ((hr22 .x5).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans hx5_18)))),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he12.1 he12.2.1 he12.2.2
  have hx5_24 : s24.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr24 .x5).trans ((hr23 .x5 (by decide)).trans ((hr22 .x5).trans ((hr21 .x5 (by decide)).trans ((hr20 .x5).trans ((hr19 .x5 (by decide)).trans hx5_18)))))
  have hregs24 : FPRegs elay.toFPLayout s24 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg).trans ((hr23 reg hne).trans ((hr22 reg).trans ((hr21 reg hne).trans ((hr20 reg).trans (hr19 reg hne)))))) hregs18
  obtain ⟨s25, r25, hpc25, hm25, hx29_25, hr25⟩ := step_li_nat_ex (idx := 1345) (rd := .x29) (rd_nat := FP_MAX_Q + 1)
    (by omega) hpc24 dec_1345 (by decide) (by decide) (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx29_26, hr26⟩ := step_mul_nat_ex (idx := 1346) (rd := .x29)
    (by omega) hpc25 dec_1346 hx29_25 ((hr25 .x18 (by decide)).trans hregs24.hx18) (by decide)
  obtain ⟨s27, r27, hpc27, hm27, hx7_27, hr27⟩ := step_add_nat_ex (idx := 1347) (rd := .x7)
    (by omega) hpc26 dec_1347 ((hr26 .x7 (by decide)).trans ((hr25 .x7 (by decide)).trans ((hr24 .x7).trans hx7_23))) hx29_26 (by decide)
  obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (regions := regions) (s := s27)
    (idx := 1348) (addr := elay.eb + 104) (by omega) hpc27 dec_1348
    (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24)),
            show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    he13.1 he13.2.1 he13.2.2
  have hx18_28 : s28.getReg .x18 = BitVec.ofNat 64 (8 * FP_L_W) :=
    (hr28 .x18).trans ((hr27 .x18 (by decide)).trans ((hr26 .x18 (by decide)).trans ((hr25 .x18 (by decide)).trans hregs24.hx18)))
  obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_add_nat_ex (idx := 1349) (rd := .x7)
    (by omega) hpc28 dec_1349 ((hr28 .x7).trans hx7_27) hx18_28 (by decide)
  obtain ⟨s30, r30, hpc30, hwr30, hfr30, hr30⟩ := step_sd_ex (regions := regions) (s := s29)
    (idx := 1350) (addr := elay.eb + 112) (by omega) hpc29 dec_1350
    (by rw [(hr29 .x5 (by decide)).trans ((hr28 .x5).trans ((hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24)))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he14.1 he14.2.1 he14.2.2
  obtain ⟨s31, r31, hpc31, hm31, hx7_31, hr31⟩ := step_add_nat_ex (idx := 1351) (rd := .x7)
    (by omega) hpc30 dec_1351 ((hr30 .x7).trans hx7_29) ((hr30 .x18).trans ((hr29 .x18 (by decide)).trans hx18_28)) (by decide)
  obtain ⟨s32, r32, hpc32, hwr32, hfr32, hr32⟩ := step_sd_ex (regions := regions) (s := s31)
    (idx := 1352) (addr := elay.eb + 120) (by omega) hpc31 dec_1352
    (by rw [(hr31 .x5 (by decide)).trans ((hr30 .x5).trans ((hr29 .x5 (by decide)).trans ((hr28 .x5).trans
            ((hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24)))))),
            show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)])
    he15.1 he15.2.1 he15.2.2
  -- 1353..1356: LD x7, 72(eb); bestX[0] := 1; x29 := 1
  obtain ⟨s33, r33, hpc33, hm33, hx7_33, hr33⟩ := step_ld_ex (regions := regions) (s := s32)
    (idx := 1353) (addr := elay.eb + 72) (by omega) hpc32 dec_1353
    (by rw [(hr32 .x5).trans ((hr31 .x5 (by decide)).trans ((hr30 .x5).trans ((hr29 .x5 (by decide)).trans ((hr28 .x5).trans
            ((hr27 .x5 (by decide)).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24))))))),
            show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
    he9r.1 he9r.2.1 he9r.2.2 (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx28_34, hr34⟩ := step_li_nat_ex (idx := 1354) (rd := .x28) (rd_nat := 1)
    (by omega) hpc33 dec_1354 (by decide) (by decide) (by decide)
  have hlt_h := elay.ehdr_ok.lt_pow64
  have hbx0_addr : s34.getReg .x7 = BitVec.ofNat 64 elay.bestXBase := by
    rw [(hr34 .x7 (by decide)).trans hx7_33,
        hfr32 _ (by omega) (by omega), rdW_of_mem_eq hm31, hfr30 _ (by omega) (by omega), rdW_of_mem_eq hm29,
        hfr28 _ (by omega) (by omega), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
        hfr24 _ (by omega) (by omega), rdW_of_mem_eq hm23, hfr22 _ (by omega) (by omega), rdW_of_mem_eq hm21,
        hfr20 _ (by omega) (by omega), rdW_of_mem_eq hm19, hpbx_18]
  obtain ⟨s35, r35, hpc35, hwr35, hfr35, hr35⟩ := step_sd_ex (regions := regions) (s := s34)
    (idx := 1355) (addr := elay.bestXAddr 0) (by omega) hpc34 dec_1355
    (by rw [hbx0_addr, sext12_zero, BitVec.add_zero]; rfl) hbx0.1 hbx0.2.1 hbx0.2.2
  obtain ⟨s36, r36, hpc36, hm36, hx29_36, hr36⟩ := step_li_nat_ex (idx := 1356) (rd := .x29) (rd_nat := 1)
    (by omega) hpc35 dec_1356 (by decide) (by decide) (by decide)
  have hregs36 : FPRegs elay.toFPLayout s36 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr36 reg hne.2.2).trans ((hr35 reg).trans ((hr34 reg hne.2.1).trans ((hr33 reg hne.1).trans
        ((hr32 reg).trans ((hr31 reg hne.1).trans ((hr30 reg).trans ((hr29 reg hne.1).trans ((hr28 reg).trans
          ((hr27 reg hne.1).trans ((hr26 reg hne.2.2).trans (hr25 reg hne.2.2)))))))))))) hregs24
  have hQ_pos : 0 < FP_MAX_Q := by decide
  have hW_pos : 0 < FP_L_W := by decide
  have hbx_in : elay.eb + 128 ≤ elay.bestXAddr 0 ∧ elay.bestXAddr 0 < elay.enumEnd := by
    simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.enumEnd,
      EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase]; omega
  have hmem36_18 : MemExcept s18 s36 (fun addr => InRange addr (elay.eb + 80) elay.enumEnd) := by
    intro addr ha hnot
    have hnot_hi : ¬(elay.eb + 80 ≤ addr ∧ addr < elay.enumEnd) := hnot
    have hne_off : ∀ off : Nat, 80 ≤ off → off < 128 → addr ≠ elay.eb + off := fun off h1 h2 heq =>
      hnot_hi ⟨by omega, by simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr,
        EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩
    rw [rdW_of_mem_eq hm36, hfr35 addr ha (by intro heq; exact hnot_hi ⟨by omega, by omega⟩),
        rdW_of_mem_eq (hm34.trans hm33), hfr32 addr ha (hne_off 120 (by decide) (by decide)), rdW_of_mem_eq hm31,
        hfr30 addr ha (hne_off 112 (by decide) (by decide)), rdW_of_mem_eq hm29,
        hfr28 addr ha (hne_off 104 (by decide) (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
        hfr24 addr ha (hne_off 96 (by decide) (by decide)), rdW_of_mem_eq hm23,
        hfr22 addr ha (hne_off 88 (by decide) (by decide)), rdW_of_mem_eq hm21,
        hfr20 addr ha (hne_off 80 (by decide) (by decide)), rdW_of_mem_eq hm19]
  have hmem36 : MemExcept s s36 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb elay.enumEnd) :=
    (hmem18.mono fun addr h => by
      rcases h with h | h
      · exact Or.inl h
      · unfold InRange at h ⊢; exact Or.inr ⟨h.1, by simp only [EnumLayout.enumEnd, EnumLayout.sjBase,
          EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
          EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩).trans
      (hmem36_18.mono fun addr h => Or.inr ⟨by unfold InRange at h; omega, h.2⟩)
  have hlt_s := elay.hdr_ok.lt_pow64
  have hge_eb : elay.sb + 240 < elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.tb]; omega
  have hlt_off : ∀ off : Nat, off < 128 → elay.eb + off < 2 ^ 64 := fun off hoff => by omega
  have hne_off : ∀ a b : Nat, a ≠ b → elay.eb + a ≠ elay.eb + b := fun _ _ h heq => h (Nat.add_left_cancel heq)
  have hfr_up : ∀ off : Nat, off < 128 → rdW s36 (elay.eb + off) = rdW s32 (elay.eb + off) := fun off hoff => by
    rw [rdW_of_mem_eq hm36, hfr35 _ (hlt_off off hoff) (by omega), rdW_of_mem_eq (hm34.trans hm33)]
  have hptrs36 : EnumPtrs elay a b s36 := {
    heb := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans heb_18
    ha := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans ha_18
    hb := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hb_18
    hq := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hq_18
    hpx := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hpx_18
    hpbx := (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hpbx_18
    hphi := by
      rw [hfr_up 80 (by decide),
          hfr32 _ (hlt_off 80 (by decide)) (hne_off 80 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 80 (by decide)) (hne_off 80 112 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_off 80 (by decide)) (hne_off 80 104 (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
          hfr24 _ (hlt_off 80 (by decide)) (hne_off 80 96 (by decide)), rdW_of_mem_eq hm23,
          hfr22 _ (hlt_off 80 (by decide)) (hne_off 80 88 (by decide)), rdW_of_mem_eq hm21,
          hwr20, hx7_19]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.hiBase])
    hpnz := by
      rw [hfr_up 88 (by decide),
          hfr32 _ (hlt_off 88 (by decide)) (hne_off 88 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 88 (by decide)) (hne_off 88 112 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_off 88 (by decide)) (hne_off 88 104 (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
          hfr24 _ (hlt_off 88 (by decide)) (hne_off 88 96 (by decide)), rdW_of_mem_eq hm23,
          hwr22, hx7_21]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.nzBase, EnumLayout.hiBase])
    hprem := by
      rw [hfr_up 96 (by decide),
          hfr32 _ (hlt_off 96 (by decide)) (hne_off 96 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 96 (by decide)) (hne_off 96 112 (by decide)), rdW_of_mem_eq hm29,
          hfr28 _ (hlt_off 96 (by decide)) (hne_off 96 104 (by decide)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25)),
          hwr24, hx7_23]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
    hpbr := by
      rw [hfr_up 104 (by decide),
          hfr32 _ (hlt_off 104 (by decide)) (hne_off 104 120 (by decide)), rdW_of_mem_eq hm31,
          hfr30 _ (hlt_off 104 (by decide)) (hne_off 104 112 (by decide)), rdW_of_mem_eq hm29,
          hwr28, hx7_27]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
    hpr0 := by
      rw [hfr_up 112 (by decide),
          hfr32 _ (hlt_off 112 (by decide)) (hne_off 112 120 (by decide)), rdW_of_mem_eq hm31,
          hwr30, hx7_29]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
    hpsj := by
      rw [hfr_up 120 (by decide), hwr32, hx7_31]
      exact congrArg (BitVec.ofNat 64) (by simp only [EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase])
  }
  have hra36 : rdW s36 (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) :=
    (hmem36_18 _ (by omega) (by unfold InRange; omega)).trans hra_18
  have hbx0_36 : rdW s36 (elay.bestXAddr 0) = BitVec.ofInt 64 1 := by
    rw [rdW_of_mem_eq hm36, hwr35, hx28_34]; decide
  have hr_c2 := (((((GuardedRunsLe.of_exact r19).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).thenDo
    (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo (GuardedRunsLe.of_exact r24)
  have hr_d := (((((((((((GuardedRunsLe.of_exact r25).thenDo (GuardedRunsLe.of_exact r26)).thenDo (GuardedRunsLe.of_exact r27)).thenDo
    (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo
    (GuardedRunsLe.of_exact r31)).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
    (GuardedRunsLe.of_exact r34)).thenDo ((GuardedRunsLe.of_exact r35).thenDo (GuardedRunsLe.of_exact r36)))
  exact ⟨s36, ((r_p1.thenDo hr_c2).thenDo hr_d).mono (by decide) (by decide),
    hpc36, hregs36, hmem36, hptrs36, hra36, hbx0_36, hx29_36⟩

/-- Part 2 (`1357..1365`): zeroes `bestX[i..q-1]`. -/
private theorem run_en_init_bx {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat}
    (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60) :
    ∀ (cnt i : Nat) (s : State),
      i + cnt = b - a →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_bx) →
      FPRegs elay.toFPLayout s →
      EnumPtrs elay a b s →
      s.getReg .x29 = BitVec.ofNat 64 i →
      ∃ sf : State, GuardedRunsLe regions s sf (3 + 9 * cnt) (3 + 9 * cnt) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_rem0) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s sf (fun addr => InRange addr (elay.bestXAddr i) (elay.bestXAddr (b - a))) ∧
        (∀ t, i ≤ t → t < b - a → rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 0) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he72 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  intro cnt
  induction cnt with
  | zero =>
    intro i s hsum hpc hregs hptrs hx29
    have hi : i = b - a := by omega
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1357) (addr := elay.sb + 240) (by omega) hpc dec_1357
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1358) (addr := elay.eb + 48) (by omega) hpc1 dec_1358
      (by rw [hx5_1, hptrs.heb, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      he48.1 he48.2.1 he48.2.2 (by decide)
    have hbge := bv64_bge_true_of_ge (i := i) (L := b - a) (by omega) (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1359) (target := lbl_en_init_rem0) (by omega) hpc2 dec_1359
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29),
              hx6_2, rdW_of_mem_eq hm1, hptrs.hq, hbge]
          simp only [Bool.false_eq_true, not_false_eq_true, ite_true, hpc2]
          exact congrArg s2.setPC (pc_branch_fwd (idx := 1359) (off := 28) (target := 1366) (by decide) (by omega)))
    exact ⟨s3, (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).mono
      (by omega) (by omega), hpc3,
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr3 reg).trans ((hr2 reg hne.2).trans (hr1 reg hne.1))) hregs,
      MemExcept.of_mem_eq (hm3.trans (hm2.trans hm1)) _, fun _ h1 h2 => by omega⟩
  | succ m ih =>
    intro i s hsum hpc hregs hptrs hx29
    have hi_lt : i < b - a := by omega
    have hbxi := elay.bestXArr_ok.word (show i < FP_MAX_Q by omega)
    obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
      (idx := 1357) (addr := elay.sb + 240) (by omega) hpc dec_1357
      (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
      hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
    obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
      (idx := 1358) (addr := elay.eb + 48) (by omega) hpc1 dec_1358
      (by rw [hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
      he48.1 he48.2.1 he48.2.2 (by decide)
    have hlt := bv64_bge_false_of_lt (i := i) (L := b - a) hi_lt (by omega)
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ := step_br_ex (regions := regions) (s := s2)
      (idx := 1359) (target := 1360) (by omega) hpc2 dec_1359
      rfl (by simp) (by simp) ⟨by simp, by simp, by simp⟩ rfl
      (by dsimp only [execInstrBr]
          rw [(hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29),
              hx6_2, rdW_of_mem_eq hm1, hptrs.hq, hlt]
          simp only [not_true_eq_false, ite_false, hpc2]
          exact congrArg s2.setPC (pc_add4 1359))
    obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_ld_ex (regions := regions) (s := s3)
      (idx := 1360) (addr := elay.eb + 72) (by omega) hpc3 dec_1360
      (by rw [(hr3 .x5).trans ((hr2 .x5 (by decide)).trans hx5_1v), show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)])
      he72.1 he72.2.1 he72.2.2 (by decide)
    have hx29_4 : s4.getReg .x29 = BitVec.ofNat 64 i :=
      (hr4 .x29 (by decide)).trans ((hr3 .x29).trans ((hr2 .x29 (by decide)).trans ((hr1 .x29 (by decide)).trans hx29)))
    obtain ⟨s5, r5, hpc5, hm5, hx28_5, hr5⟩ := step_slli3_nat_ex (idx := 1361) (rd := .x28)
      (by omega) hpc4 dec_1361 hx29_4 (by omega) (by decide)
    obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ := step_add_nat_ex (idx := 1362) (rd := .x7)
      (by omega) hpc5 dec_1362 ((hr5 .x7 (by decide)).trans (by rw [hx7_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpbx])) hx28_5 (by decide)
    obtain ⟨s7, r7, hpc7, hwr7, hfr7, hr7⟩ := step_sd_ex (regions := regions) (s := s6)
      (idx := 1363) (addr := elay.bestXAddr i) (by omega) hpc6 dec_1363
      (by rw [hx7_6, sext12_zero, BitVec.add_zero]; rfl) hbxi.1 hbxi.2.1 hbxi.2.2
    obtain ⟨s8, r8, hpc8, hm8, hx29_8, hr8⟩ := step_addi_nat_ex (idx := 1364) (rd := .x29) (off := 1)
      (by omega) hpc7 dec_1364
      ((hr7 .x29).trans ((hr6 .x29 (by decide)).trans ((hr5 .x29 (by decide)).trans hx29_4)))
      (by decide) (by decide) (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hr9⟩ := step_j_ex (regions := regions) (s := s8)
      (idx := 1365) (target := lbl_en_init_bx) (by omega) hpc8 dec_1365
      (pc_jal_bwd (off := 2097120) (by decide) (by decide) (by omega) (by simp [lbl_en_init_bx]))
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hmem9_s : MemExcept s s9 (fun addr => addr = elay.bestXAddr i) := fun addr ha hne => by
      rw [rdW_of_mem_eq (hm9.trans hm8), hfr7 addr ha hne, rdW_of_mem_eq hm6_s]
    have hregs9 : FPRegs elay.toFPLayout s9 :=
      FPRegs.of_sregs (fun reg hreg => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
          rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr9 reg).trans ((hr8 reg hne.2.2.2.2).trans ((hr7 reg).trans ((hr6 reg hne.2.2.1).trans
          ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1))))))))) hregs
    have hptrs9 : EnumPtrs elay a b s9 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs
      (hmem9_s.mono fun addr h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [EnumLayout.bestXAddr] at h; omega, by simp [EnumLayout.bestXAddr] at h; omega⟩))))))
    obtain ⟨sf, rf, hpcf, hregsf, hmemf, hbxf⟩ := ih (i + 1) s9 (by omega) hpc9 hregs9 hptrs9 ((hr9 .x29).trans hx29_8)
    have hr_step := (((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
      (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
      (GuardedRunsLe.of_exact r7)).thenDo ((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9))
    refine ⟨sf, (hr_step.thenDo rf).mono (by omega) (by omega), hpcf, hregsf,
      (hmem9_s.mono fun addr h => by subst h; unfold InRange; simp only [EnumLayout.bestXAddr]; omega).trans
        (hmemf.mono fun addr h => by unfold InRange at h ⊢; simp only [EnumLayout.bestXAddr] at h ⊢; omega),
      fun t ht1 ht2 => ?_⟩
    by_cases hti : t = i
    · subst hti
      rw [hmemf _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega)
            (by unfold InRange; simp only [EnumLayout.bestXAddr]; omega),
          rdW_of_mem_eq (hm9.trans hm8), hwr7, getReg_x0]; decide
    · exact hbxf t (by omega) ht2

/-- Part 3a (`1366..1392`): computes `T_Q (2*L_W) = (1001 * D[a]) / 1000`. -/
private theorem run_en_init_rem0a {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_init_rem0))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (55 + (7 + 9 * (2 * FP_L_W)) + (4 + 15 * (2 * FP_L_W)) + (5 + 6 * FP_L_W) +
          (200 + 200 * FP_L_W + 64 * FP_L_W * (76 + 40 * FP_L_W)))
        (55 + (7 + 9 * (2 * FP_L_W)) + (4 + 15 * (2 * FP_L_W)) + (5 + 6 * FP_L_W) +
          (200 + 200 * FP_L_W + 64 * FP_L_W * (76 + 40 * FP_L_W))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 1393) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 4) FP_L_W = (1001 * Da) / 1000 := by
  have hLW_pos : 0 < FP_L_W := by omega
  have hDa_mul_loose : 1001 * Da < 2 ^ (64 * (2 * FP_L_W) - 1) := by
    refine lt_trans hDa_mul ?_
    exact pow_lt_pow_right₀ (by norm_num) (by omega)
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have hta_ok := elay.slot_ok (idx := 0) (w := 2) (by decide)
  have htq_ok := elay.slot_ok (idx := 4) (w := 2) (by decide)
  have htr_ok : BufOk regions (elay.tb + 6 * (8 * FP_L_W)) (FP_L_W + 1) true :=
    (elay.slot_ok (idx := 6) (w := 3) (by decide)).sub (off := 0) (n := FP_L_W + 1) (by omega)
  have htsc_ok : BufOk regions (elay.tb + 11 * (8 * FP_L_W)) (2 * FP_L_W) true :=
    elay.slot_ok (idx := 11) (w := 2) (by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by
    simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hd_ok := elay.dAddr_ok (j := a) (by omega)
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr a := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1366..1373: bi_sext(T_A, D[a], L_W, 2*L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1366) (addr := elay.sb + 240) (by omega) hpc dec_1366
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1367) (addr := elay.eb + 8) (by omega) hpc1 dec_1367
    (by rw [hx5_1, hptrs.heb, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
    he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_mul_nat_ex (idx := 1368) (rd := .x6)
    (by omega) hpc2 dec_1368 (by rw [hx6_2, rdW_of_mem_eq hm1, hptrs.ha])
    ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx11_4, hr4⟩ := step_add_nat_ex (idx := 1369) (rd := .x11)
    (by omega) hpc3 dec_1369
    ((hr3 .x23 (by decide)).trans ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans hregs.hx23)))
    hx6_3 (by decide)
  have hregs4 : FPRegs elay.toFPLayout s4 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x11 := by rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 reg hne.2.2).trans ((hr3 reg hne.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_addi_nat_ex (idx := 1370) (rd := .x10) (off := 0)
    (by omega) hpc4 dec_1370 hregs4.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx12_6, hr6⟩ := step_addi_nat_ex (idx := 1371) (rd := .x12) (off := 0)
    (by omega) hpc5 dec_1371 ((hr5 .x9 (by decide)).trans hregs4.hx9) (by decide) (by decide) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx13_7, hr7⟩ := step_slli1_nat_ex (idx := 1372) (rd := .x13)
    (by omega) hpc6 dec_1372 ((hr6 .x9 (by decide)).trans ((hr5 .x9 (by decide)).trans hregs4.hx9)) (by omega) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx1_8, hr8⟩ := step_jal_ex (regions := regions) (s := s7)
    (idx := 1373) (target := lbl_bi_sext) (by omega) hpc7 dec_1373
    (pc_jal_bwd (off := 2094752) (by decide) (by decide) (by omega) (by simp [lbl_bi_sext])) (by decide)
  have hm8_s : s8.mem = s.mem := hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  obtain ⟨s9, r9, hpc9, hreg9, hmem9, hsext9⟩ := run_bi_sext hta_ok hd_ok.toRead
    (Or.inr (Or.inl (by simp only [FPLayout.slot] at hge_d ⊢; omega)))
    hLW_pos (by omega) (by omega) (by omega) (by omega) hpc8 hx1_8
    (by rw [(hr8 .x10 (by decide)).trans ((hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)), Nat.add_zero]; rfl)
    ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans hx11_4))))
    (by rw [(hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans hx12_6), Nat.add_zero])
    ((hr8 .x13 (by decide)).trans hx13_7)
  have hta_9 : getS s9 (elay.slot 0) (2 * FP_L_W) = Da := by
    rw [hsext9.2.1 (by omega), getS_of_mem_eq hm8_s, hDa_mem]
  have hregs9 : FPRegs elay.toFPLayout s9 :=
    FPRegs.of_leaf hreg9 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr8 reg hne.2.2.2).trans ((hr7 reg hne.2.2.1).trans ((hr6 reg hne.2.1).trans (hr5 reg hne.1)))) hregs4)
  have hmem9_ex : MemExcept s s9 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm8_s _).trans ((MemExcept.of_memOnlyIn_range hmem9).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩)))
  -- 1374..1378: bi_mul_small(T_A, T_A, 1001, 2*L_W)
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hr10⟩ := step_addi_nat_ex (idx := 1374) (rd := .x10) (off := 0)
    (by omega) hpc9 dec_1374 hregs9.hx22 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_addi_nat_ex (idx := 1375) (rd := .x11) (off := 0)
    (by omega) hpc10 dec_1375 ((hr10 .x22 (by decide)).trans hregs9.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_li_nat_ex (idx := 1376) (rd := .x12) (rd_nat := 1001)
    (by omega) hpc11 dec_1376 (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx13_13, hr13⟩ := step_slli1_nat_ex (idx := 1377) (rd := .x13)
    (by omega) hpc12 dec_1377
    ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans hregs9.hx9))) (by omega) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx1_14, hr14⟩ := step_jal_ex (regions := regions) (s := s13)
    (idx := 1378) (target := lbl_bi_mul_small) (by omega) hpc13 dec_1378
    (pc_jal_bwd (off := 2094668) (by decide) (by decide) (by omega) (by simp [lbl_bi_mul_small])) (by decide)
  have hm14_9 : s14.mem = s9.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans hm10)))
  obtain ⟨s15, r15, hpc15, hreg15, hmem15, hmul15⟩ := run_bi_mul_small hta_ok hta_ok.toRead (Or.inl rfl)
    (by omega) (by omega) hpc14 hx1_14
    (by rw [(hr14 .x10 (by decide)).trans ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans hx10_10))), Nat.add_zero]; rfl)
    (by rw [(hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11)), Nat.add_zero]; rfl)
    ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
    ((hr14 .x13 (by decide)).trans hx13_13)
  have hta_15 : getS s15 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    have h1001 : (BitVec.ofNat 64 1001).toNat = 1001 := by decide
    have h1 := getS_mul_small_eq (by omega) hmul15
      (by rw [getS_of_mem_eq hm14_9, hta_9, h1001]
          have hpow : (0 : Int) < (2 : Int) ^ (64 * (2 * FP_L_W) - 1) := by positivity
          have hprod : (0 : Int) < Da * (1001 : Nat) := by positivity
          linarith)
      (by rw [getS_of_mem_eq hm14_9, hta_9, h1001]
          have hcomm : Da * ((1001 : Nat) : Int) = 1001 * Da := by push_cast; ring
          linarith)
    rw [h1, getS_of_mem_eq hm14_9, hta_9, h1001]; ring
  have hregs15 : FPRegs elay.toFPLayout s15 :=
    FPRegs.of_leaf hreg15 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr14 reg hne.2.2.2.2).trans ((hr13 reg hne.2.2.2.1).trans ((hr12 reg hne.2.2.1).trans
        ((hr11 reg hne.2.1).trans (hr10 reg hne.1))))) hregs9)
  have hmem15_ex : MemExcept s s15 (EnumScratchMod elay) :=
    hmem9_ex.trans ((MemExcept.of_mem_eq hm14_9 _).trans ((MemExcept.of_memOnlyIn_range hmem15).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  -- 1379..1384: bi_set_i64(T_SE, 1000, L_W)
  obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1379) (slot := 14)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc15 hregs15.hx18 hregs15.hx22 dec_1379 dec_1380 dec_1381
  obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_li_nat_ex (idx := 1382) (rd := .x11) (rd_nat := 1000)
    (by omega) hpc16 dec_1382 (by decide) (by decide) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_addi_nat_ex (idx := 1383) (rd := .x12) (off := 0)
    (by omega) hpc17 dec_1383 ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans hregs15.hx9)) (by decide) (by decide) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (regions := regions) (s := s18)
    (idx := 1384) (target := lbl_bi_set_i64) (by omega) hpc18 dec_1384
    (pc_jal_bwd (off := 2092052) (by decide) (by decide) (by omega) (by simp [lbl_bi_set_i64])) (by decide)
  have hm19_15 : s19.mem = s15.mem := hm19.trans (hm18.trans (hm17.trans hm16))
  obtain ⟨s20, r20, hpc20, hreg20, hmem20, hset20⟩ := run_bi_set_i64 htse_ok hLW_pos (by omega) (by omega)
    hpc19 hx1_19
    ((hr19 .x10 (by decide)).trans ((hr18 .x10 (by decide)).trans ((hr17 .x10 (by decide)).trans hx10_16)))
    ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
    (by rw [(hr19 .x12 (by decide)).trans hx12_18, Nat.add_zero])
  have htse_20 : getS s20 (elay.slot 14) FP_L_W = 1000 := by
    rw [hset20]; decide
  have hta_20 : getS s20 (elay.slot 0) (2 * FP_L_W) = 1001 * Da := by
    rw [hmem20.getS_eq hta_ok.lt_pow64 (Or.inl (by simp only [FPLayout.slot]; omega)), getS_of_mem_eq hm19_15, hta_15]
  have hregs20 : FPRegs elay.toFPLayout s20 :=
    FPRegs.of_leaf hreg20 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr19 reg hne.2.2.2).trans ((hr18 reg hne.2.2.1).trans ((hr17 reg hne.2.1).trans (hr16 reg hne.1)))) hregs15)
  have hmem20_ex : MemExcept s s20 (EnumScratchMod elay) :=
    hmem15_ex.trans ((MemExcept.of_mem_eq hm19_15 _).trans ((MemExcept.of_memOnlyIn_range hmem20).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega, by unfold InRange at ha; simp only [FPLayout.slot] at ha ⊢; omega⟩))))
  -- 1385..1392: bi_fdiv_pos(T_Q, T_A, T_SE)
  obtain ⟨s21, r21, hpc21, hm21, hx10_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1385) (slot := 4)
    (rd := .x10) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc20 hregs20.hx18 hregs20.hx22 dec_1385 dec_1386 dec_1387
  obtain ⟨s22, r22, hpc22, hm22, hx11_22, hr22⟩ := step_addi_nat_ex (idx := 1388) (rd := .x11) (off := 0)
    (by omega) hpc21 dec_1388 ((hr21 .x22 (by decide)).trans hregs20.hx22) (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx12_23, hr23⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1389) (slot := 14)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc22 ((hr22 .x18 (by decide)).trans ((hr21 .x18 (by decide)).trans hregs20.hx18))
    ((hr22 .x22 (by decide)).trans ((hr21 .x22 (by decide)).trans hregs20.hx22)) dec_1389 dec_1390 dec_1391
  obtain ⟨s24, r24, hpc24, hm24, hx1_24, hr24⟩ := step_jal_ex (regions := regions) (s := s23)
    (idx := 1392) (target := 1) (by omega) hpc23 dec_1392
    (pc_jal_bwd (off := 2091588) (by decide) (by decide) (by omega) (by omega)) (by decide)
  have hm24_20 : s24.mem = s20.mem := hm24.trans (hm23.trans (hm22.trans hm21))
  have hregs24 : FPRegs elay.toFPLayout s24 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr24 reg hne.2.2.2).trans ((hr23 reg hne.2.2.1).trans ((hr22 reg hne.2.1).trans (hr21 reg hne.1)))) hregs20
  have hta_20_L : getS s24 (elay.slot 0) FP_L_W = 1001 * Da := by
    rw [getS_of_mem_eq hm24_20]
    exact getS_low_eq_of_getS_twoL hLW_pos (by exact (mul_pos (by norm_num) hDa_pos).le) hDa_mul hta_20
  obtain ⟨s25, r25, hpc25, hreg25, hmem25, hfdiv_le, hfdiv_lt⟩ := run_en_div_small
    htq_ok hta_ok.toRead htse_ok.toRead htr_ok htsc_ok elay.hdr_ok hLW_pos hLW_lt (by omega)
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inr (by omega)) (Or.inr (by simp only [FPLayout.slot]; omega))
    (Or.inl (by simp only [FPLayout.slot]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb]; omega)) (Or.inr (by simp only [FPLayout.tb]; omega))
    (by rw [getS_of_mem_eq hm24_20, htse_20]; norm_num)
    (by rw [hta_20_L]; exact (mul_pos (by norm_num) hDa_pos).le)
    (by rw [hta_20_L]; exact hDa_mul)
    hpc24 hx1_24
    ((hr24 .x10 (by decide)).trans ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans hx10_21)))
    (by rw [(hr24 .x11 (by decide)).trans ((hr23 .x11 (by decide)).trans hx11_22), Nat.add_zero]; rfl)
    ((hr24 .x12 (by decide)).trans hx12_23)
    hregs24.hx9 hregs24.hx18 hregs24.hx21 hregs24.hx22
  have htse_24 : getS s24 (elay.slot 14) FP_L_W = 1000 := by
    rw [getS_of_mem_eq hm24_20 (elay.slot 14) FP_L_W, htse_20]
  have htq_25 : getS s25 (elay.slot 4) FP_L_W = (1001 * Da) / 1000 := by
    rw [htse_24, hta_20_L] at hfdiv_le hfdiv_lt
    exact getS_ediv_of_fdiv_init (by norm_num) hfdiv_le hfdiv_lt
  have hrun_1 := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo r9
  have hrun_2 := (((((GuardedRunsLe.of_exact r10).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo
    (GuardedRunsLe.of_exact r13)).thenDo (GuardedRunsLe.of_exact r14)).thenDo r15
  have hrun_3 := ((((r16.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo r20).thenDo
    ((((r21.thenDo (GuardedRunsLe.of_exact r22)).thenDo r23).thenDo (GuardedRunsLe.of_exact r24)).thenDo r25)
  have hmax : max FP_L_W (2 * FP_L_W) = 2 * FP_L_W := Nat.max_eq_right (by omega)
  exact ⟨s25, ((hrun_1.thenDo hrun_2).thenDo hrun_3).mono
    (by rw [hmax]; clear hDa_mul; omega) (by rw [hmax]; clear hDa_mul; omega),
    hpc25, FPRegs.of_calleeSaved hreg25 hregs24,
    hmem20_ex.trans ((MemExcept.of_mem_eq hm24_20 _).trans (hmem25.mono fun _ h => divMod_to_enumScratch elay hLW_pos h)),
    htq_25⟩

/-- Part 3b (`1393..1424`): computes `rem0`, `bestRem`, `remArr[q]`, `cur_r = q - 1`, `nzArr[q - 1] = 0`. -/
private theorem run_en_init_rem0b {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49)
    (hDa_pos : 0 < Da) (hrem0_lt : fpRem0 Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * 1393))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (htq : getS s (elay.slot 4) FP_L_W = (1001 * Da) / 1000) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (55 + (4 + 15 * FP_L_W) + 2 * (4 + 9 * FP_L_W))
        (55 + (4 + 15 * FP_L_W) + 2 * (4 + 9 * FP_L_W)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr =>
        addr = elay.eb + 24 ∨ addr = elay.nzAddr (b - a - 1) ∨
        InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) ∧
      rdW sf (elay.nzAddr (b - a - 1)) = BitVec.ofNat 64 0 := by
  have hLW_pos : 0 < FP_L_W := by omega
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he88 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he104 := elay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have he112 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  have htq1_ok : BufOk regions (elay.slot 4) FP_L_W false := ((elay.slot_ok (idx := 4) (w := 2) (by decide)).sub (off := 0) (n := FP_L_W) (by omega)).toRead
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
  have hremq_ok := elay.remAddr_ok (r := b - a) (by omega)
  have hnz_w := elay.nzArr_ok.word (show b - a - 1 < FP_MAX_Q by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  -- 1393..1402: bi_add(rem0Addr, T_Q, T_ONE, L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx10_1, hr1⟩ := step_ld_ex (regions := regions) (s := s)
    (idx := 1393) (addr := elay.sb + 240) (by omega) hpc dec_1393
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_ld_ex (regions := regions) (s := s1)
    (idx := 1394) (addr := elay.eb + 112) (by omega) hpc1 dec_1394
    (by rw [hx10_1, hptrs.heb, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he112.1 he112.2.1 he112.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1395) (slot := 4)
    (rd := .x11) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc2 ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18))
    ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22)) dec_1395 dec_1396 dec_1397
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 1398) (slot := 20)
    (rd := .x12) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    hpc3 ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans ((hr1 .x18 (by decide)).trans hregs.hx18)))
    ((hr3 .x22 (by decide)).trans ((hr2 .x22 (by decide)).trans ((hr1 .x22 (by decide)).trans hregs.hx22))) dec_1398 dec_1399 dec_1400
  obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 1401) (rd := .x13) (off := 0)
    (by omega) hpc4 dec_1401
    ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9 (by decide)).trans hregs.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (regions := regions) (s := s5)
    (idx := 1402) (target := lbl_bi_add) (by omega) hpc5 dec_1402
    (pc_jal_bwd (off := 2092076) (by decide) (by decide) (by omega) (by simp [lbl_bi_add])) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, hadd7⟩ := run_bi_add elay.rem0_ok htq1_ok htone_ok.toRead
    (Or.inr (Or.inr (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (Or.inr (Or.inr (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
      EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at hge_eb ⊢; omega)))
    (by omega) (by omega) hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans
      (by rw [hx10_2, rdW_of_mem_eq hm1, hptrs.hpr0])))))
    ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)))
    ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))
    (by rw [(hr6 .x13 (by decide)).trans hx13_5, Nat.add_zero])
  have hrem0_7 : getS s7 elay.rem0Addr FP_L_W = fpRem0 Da := by
    have hq_nn : 0 ≤ (1001 * Da) / 1000 := Int.ediv_nonneg (by linarith) (by norm_num)
    have hpow_lt : (2 : Int) ^ (64 * FP_L_W - 1) < (2 : Int) ^ (64 * FP_L_W) :=
      pow_lt_pow_right₀ (by norm_num) (by omega)
    have hq_u : getU s6 (elay.slot 4) FP_L_W = ((1001 * Da) / 1000).toNat := by
      have h1 := getU_trunc_eq_init (s := s6) (ptr := elay.slot 4) (L := FP_L_W) (M := FP_L_W)
        (by omega) (by rw [getS_of_mem_eq hm6_s, htq]; exact hq_nn)
        (by rw [getS_of_mem_eq hm6_s, htq]; unfold fpRem0 at hrem0_lt; linarith)
      rw [h1, getS_of_mem_eq hm6_s, htq]
    have h1_u : getU s6 (elay.slot 20) FP_L_W = 1 := by
      have h1 := getU_trunc_eq_init (s := s6) (ptr := elay.slot 20) (L := FP_L_W) (M := FP_L_W)
        le_rfl (by rw [getS_of_mem_eq hm6_s, htone]; omega)
        (by rw [getS_of_mem_eq hm6_s, htone]; exact one_lt_pow₀ (by norm_num) (by omega))
      rw [h1, getS_of_mem_eq hm6_s, htone]; rfl
    have hrem0_nn : 0 ≤ fpRem0 Da := by unfold fpRem0; linarith
    have hrem0_nat_lt : (fpRem0 Da).toNat < 2 ^ (64 * FP_L_W - 1) := by
      have h1 : ((fpRem0 Da).toNat : Int) < ((2 ^ (64 * FP_L_W - 1) : Nat) : Int) := by
        rw [Int.toNat_of_nonneg hrem0_nn, Nat.cast_pow, Nat.cast_ofNat]; exact hrem0_lt
      exact Int.ofNat_lt.mp h1
    have hrem0_nat_lt2 : (fpRem0 Da).toNat < 2 ^ (64 * FP_L_W) :=
      lt_trans hrem0_nat_lt (Nat.pow_lt_pow_right (by decide) (by omega))
    have hsum_eq : ((1001 * Da) / 1000).toNat + 1 = (fpRem0 Da).toNat := by
      unfold fpRem0; omega
    have hU7 : getU s7 elay.rem0Addr FP_L_W = (fpRem0 Da).toNat := by
      rw [hadd7, hq_u, h1_u, hsum_eq, Nat.mod_eq_of_lt hrem0_nat_lt2]
    unfold getS; dsimp only; rw [hU7]; simp only [hrem0_nat_lt, ite_true]
    exact Int.toNat_of_nonneg hrem0_nn
  have hregs7 : FPRegs elay.toFPLayout s7 :=
    FPRegs.of_leaf hreg7 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.2.2.2.2).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.1).trans
        ((hr3 reg hne.2.1).trans ((hr2 reg hne.1).trans (hr1 reg hne.1)))))) hregs)
  have hmem7_ex : MemExcept s s7 (fun addr => InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) :=
    (MemExcept.of_mem_eq hm6_s _).trans (MemExcept.of_memOnlyIn_range hmem7)
  have hptrs7 : EnumPtrs elay a b s7 := {
    heb := hmem7 _ (by have := elay.hdr_ok.lt_pow64; omega) (Or.inl (by
      simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase,
        EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb ⊢; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.heb])
    ha := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.ha])
    hb := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hb])
    hq := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hq])
    hpx := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpx])
    hpbx := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpbx])
    hphi := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hphi])
    hpnz := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpnz])
    hprem := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hprem])
    hpbr := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpbr])
    hpr0 := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpr0])
    hpsj := hmem7 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm6_s, hptrs.hpsj])
  }
  -- 1403..1408: bi_copy(bestRemAddr, rem0Addr, L_W)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_ld_ex (regions := regions) (s := s7)
    (idx := 1403) (addr := elay.sb + 240) (by omega) hpc7 dec_1403
    (by rw [hregs7.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ := step_ld_ex (regions := regions) (s := s8)
    (idx := 1404) (addr := elay.eb + 104) (by omega) hpc8 dec_1404
    (by rw [hx10_8, hptrs7.heb, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)])
    he104.1 he104.2.1 he104.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (regions := regions) (s := s9)
    (idx := 1405) (addr := elay.sb + 240) (by omega) hpc9 dec_1405
    (by rw [(hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans hregs7.hx21),
            show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (regions := regions) (s := s10)
    (idx := 1406) (addr := elay.eb + 112) (by omega) hpc10 dec_1406
    (by rw [hx11_10, rdW_of_mem_eq (hm9.trans hm8), hptrs7.heb, show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he112.1 he112.2.1 he112.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx12_12, hr12⟩ := step_addi_nat_ex (idx := 1407) (rd := .x12) (off := 0)
    (by omega) hpc11 dec_1407
    ((hr11 .x9 (by decide)).trans ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))))
    (by decide) (by decide) (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (s := s12)
    (idx := 1408) (target := lbl_bi_copy) (by omega) hpc12 dec_1408
    (pc_jal_bwd (off := 2091916) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm13_7 : s13.mem = s7.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8))))
  obtain ⟨s14, r14, hpc14, hreg14, hmem14, hcp14⟩ := run_bi_copy elay.bestRem_ok elay.rem0_ok.toRead
    (Or.inr (Or.inl (by simp only [EnumLayout.rem0Addr]; omega))) (by omega) (by omega) hpc13 hx1_13
    ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans
      (by rw [hx10_9, rdW_of_mem_eq hm8, hptrs7.hpbr])))))
    ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans (by rw [hx11_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8)), hptrs7.hpr0])))
    (by rw [(hr13 .x12 (by decide)).trans hx12_12, Nat.add_zero])
  have hbr_14 : getS s14 elay.bestRemAddr FP_L_W = fpRem0 Da := by
    rw [hcp14.2, getS_of_mem_eq hm13_7, hrem0_7]
  have hrem0_14 : getS s14 elay.rem0Addr FP_L_W = fpRem0 Da := by
    rw [hmem14.getS_eq elay.rem0_ok.lt_pow64 (Or.inr (by simp only [EnumLayout.rem0Addr]; omega)), getS_of_mem_eq hm13_7, hrem0_7]
  have hregs14 : FPRegs elay.toFPLayout s14 :=
    FPRegs.of_leaf hreg14 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 reg hne.2.2.2).trans ((hr12 reg hne.2.2.1).trans ((hr11 reg hne.2.1).trans
        ((hr10 reg hne.2.1).trans ((hr9 reg hne.1).trans (hr8 reg hne.1)))))) hregs7)
  have hptrs14 : EnumPtrs elay a b s14 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs7
    ((MemExcept.of_mem_eq hm13_7 _).trans ((MemExcept.of_memOnlyIn_range hmem14).mono fun addr ha =>
      Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ha)))))))))))
  -- 1409..1416: bi_copy(remAddr q, rem0Addr, L_W)
  obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (regions := regions) (s := s14)
    (idx := 1409) (addr := elay.sb + 240) (by omega) hpc14 dec_1409
    (by rw [hregs14.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_15v : s15.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_15.trans hptrs14.heb
  obtain ⟨s16, r16, hpc16, hm16, hx6_16, hr16⟩ := step_ld_ex (regions := regions) (s := s15)
    (idx := 1410) (addr := elay.eb + 48) (by omega) hpc15 dec_1410
    (by rw [hx5_15v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he48.1 he48.2.1 he48.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx6_17, hr17⟩ := step_mul_nat_ex (idx := 1411) (rd := .x6)
    (by omega) hpc16 dec_1411 (by rw [hx6_16, rdW_of_mem_eq hm15, hptrs14.hq])
    ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans hregs14.hx18)) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_ld_ex (regions := regions) (s := s17)
    (idx := 1412) (addr := elay.eb + 96) (by omega) hpc17 dec_1412
    (by rw [(hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15v),
            show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_add_nat_ex (idx := 1413) (rd := .x10)
    (by omega) hpc18 dec_1413 (by rw [hx10_18, rdW_of_mem_eq (hm17.trans (hm16.trans hm15)), hptrs14.hprem])
    ((hr18 .x6 (by decide)).trans hx6_17) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_ld_ex (regions := regions) (s := s19)
    (idx := 1414) (addr := elay.eb + 112) (by omega) hpc19 dec_1414
    (by rw [(hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans ((hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans hx5_15v))),
            show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
    he112.1 he112.2.1 he112.2.2 (by decide)
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_addi_nat_ex (idx := 1415) (rd := .x12) (off := 0)
    (by omega) hpc20 dec_1415
    ((hr20 .x9 (by decide)).trans ((hr19 .x9 (by decide)).trans ((hr18 .x9 (by decide)).trans
      ((hr17 .x9 (by decide)).trans ((hr16 .x9 (by decide)).trans ((hr15 .x9 (by decide)).trans hregs14.hx9))))))
    (by decide) (by decide) (by decide)
  obtain ⟨s22, r22, hpc22, hm22, hx1_22, hr22⟩ := step_jal_ex (regions := regions) (s := s21)
    (idx := 1416) (target := lbl_bi_copy) (by omega) hpc21 dec_1416
    (pc_jal_bwd (off := 2091884) (by decide) (by decide) (by omega) (by simp [lbl_bi_copy])) (by decide)
  have hm22_14 : s22.mem = s14.mem := hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15))))))
  have hremq_le_br : elay.remAddr (b - a) + 8 * FP_L_W ≤ elay.bestRemAddr := by
    simp only [EnumLayout.remAddr, EnumLayout.bestRemAddr]
    have h1 : (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨s23, r23, hpc23, hreg23, hmem23, hcp23⟩ := run_bi_copy hremq_ok elay.rem0_ok.toRead
    (Or.inr (Or.inl (by simp only [EnumLayout.rem0Addr]; omega))) (by omega) (by omega) hpc22 hx1_22
    ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19)))
    ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans (by rw [hx11_20, rdW_of_mem_eq (hm19.trans (hm18.trans (hm17.trans (hm16.trans hm15)))), hptrs14.hpr0])))
    (by rw [(hr22 .x12 (by decide)).trans hx12_21, Nat.add_zero])
  have hremq_23 : getS s23 (elay.remAddr (b - a)) FP_L_W = fpRem0 Da := by
    rw [hcp23.2, getS_of_mem_eq hm22_14, hrem0_14]
  have hbr_23 : getS s23 elay.bestRemAddr FP_L_W = fpRem0 Da := by
    rw [hmem23.getS_eq elay.bestRem_ok.lt_pow64 (Or.inr hremq_le_br), getS_of_mem_eq hm22_14, hbr_14]
  have hrem0_23 : getS s23 elay.rem0Addr FP_L_W = fpRem0 Da := by
    rw [hmem23.getS_eq elay.rem0_ok.lt_pow64 (Or.inr (by simp only [EnumLayout.rem0Addr]; omega)), getS_of_mem_eq hm22_14, hrem0_14]
  have hregs23 : FPRegs elay.toFPLayout s23 :=
    FPRegs.of_leaf hreg23 (FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x1 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr22 reg hne.2.2.2.2.2).trans ((hr21 reg hne.2.2.2.2.1).trans ((hr20 reg hne.2.2.2.1).trans
        ((hr19 reg hne.2.2.1).trans ((hr18 reg hne.2.2.1).trans ((hr17 reg hne.2.1).trans ((hr16 reg hne.2.1).trans (hr15 reg hne.1)))))))) hregs14)
  have hptrs23 : EnumPtrs elay a b s23 := {
    heb := hmem23 _ (by have := elay.hdr_ok.lt_pow64; omega) (Or.inl (by
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase,
        EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot, FPLayout.tb] at hge_eb ⊢; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.heb])
    ha := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.ha])
    hb := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hb])
    hq := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hq])
    hpx := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpx])
    hpbx := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpbx])
    hphi := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hphi])
    hpnz := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpnz])
    hprem := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hprem])
    hpbr := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpbr])
    hpr0 := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpr0])
    hpsj := hmem23 _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega)) |>.trans (by rw [rdW_of_mem_eq hm22_14, hptrs14.hpsj])
  }
  -- 1417..1424: cur_r := q - 1; nzArr[q - 1] := 0
  obtain ⟨s24, r24, hpc24, hm24, hx5_24, hr24⟩ := step_ld_ex (regions := regions) (s := s23)
    (idx := 1417) (addr := elay.sb + 240) (by omega) hpc23 dec_1417
    (by rw [hregs23.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)])
    hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_24v : s24.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_24.trans hptrs23.heb
  obtain ⟨s25, r25, hpc25, hm25, hx6_25, hr25⟩ := step_ld_ex (regions := regions) (s := s24)
    (idx := 1418) (addr := elay.eb + 48) (by omega) hpc24 dec_1418
    (by rw [hx5_24v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
    he48.1 he48.2.1 he48.2.2 (by decide)
  obtain ⟨s26, r26, hpc26, hm26, hx6_26, hr26⟩ := step_addi_neg1_ex (idx := 1419) (rd := .x6)
    (by omega) hpc25 dec_1419 (by rw [hx6_25, rdW_of_mem_eq hm24, hptrs23.hq]) hq_pos (by omega) (by decide)
  obtain ⟨s27, r27, hpc27, hwr27, hfr27, hr27⟩ := step_sd_ex (regions := regions) (s := s26)
    (idx := 1420) (addr := elay.eb + 24) (by omega) hpc26 dec_1420
    (by rw [(hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24v),
            show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
    he24.1 he24.2.1 he24.2.2
  obtain ⟨s28, r28, hpc28, hm28, hx7_28, hr28⟩ := step_ld_ex (regions := regions) (s := s27)
    (idx := 1421) (addr := elay.eb + 88) (by omega) hpc27 dec_1421
    (by rw [(hr27 .x5).trans ((hr26 .x5 (by decide)).trans ((hr25 .x5 (by decide)).trans hx5_24v)),
            show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)])
    he88.1 he88.2.1 he88.2.2 (by decide)
  obtain ⟨s29, r29, hpc29, hm29, hx28_29, hr29⟩ := step_slli3_nat_ex (idx := 1422) (rd := .x28)
    (by omega) hpc28 dec_1422 ((hr28 .x6 (by decide)).trans ((hr27 .x6).trans hx6_26)) (by omega) (by decide)
  have hpnz27 : rdW s27 (elay.eb + 88) = BitVec.ofNat 64 elay.nzBase := by
    rw [hfr27 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm26.trans (hm25.trans hm24)), hptrs23.hpnz]
  obtain ⟨s30, r30, hpc30, hm30, hx7_30, hr30⟩ := step_add_nat_ex (idx := 1423) (rd := .x7)
    (by omega) hpc29 dec_1423 ((hr29 .x7 (by decide)).trans (by rw [hx7_28, hpnz27])) hx28_29 (by decide)
  obtain ⟨s31, r31, hpc31, hwr31, hfr31, hr31⟩ := step_sd_ex (regions := regions) (s := s30)
    (idx := 1424) (addr := elay.nzAddr (b - a - 1)) (by omega) hpc30 dec_1424
    (by rw [hx7_30, sext12_zero, BitVec.add_zero]; rfl) hnz_w.1 hnz_w.2.1 hnz_w.2.2
  have hm30_27 : s30.mem = s27.mem := hm30.trans (hm29.trans hm28)
  have hm26_23 : s26.mem = s23.mem := hm26.trans (hm25.trans hm24)
  have hmem31_23 : MemExcept s23 s31 (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (b - a - 1)) := fun addr ha hnot => by
    rw [hfr31 addr ha (fun heq => hnot (Or.inr heq)), rdW_of_mem_eq hm30_27,
        hfr27 addr ha (fun heq => hnot (Or.inl heq)), rdW_of_mem_eq hm26_23]
  have hmem31_s : MemExcept s s31 (fun addr =>
      addr = elay.eb + 24 ∨ addr = elay.nzAddr (b - a - 1) ∨
      InRange addr (elay.remAddr (b - a)) (elay.remAddr (b - a) + 8 * FP_L_W) ∨
      InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
      InRange addr elay.rem0Addr (elay.rem0Addr + 8 * FP_L_W)) :=
    (((hmem7_ex.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr h)))).trans
      ((MemExcept.of_mem_eq hm13_7 _).trans ((MemExcept.of_memOnlyIn_range hmem14).mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h)))))).trans
      ((MemExcept.of_mem_eq hm22_14 _).trans ((MemExcept.of_memOnlyIn_range hmem23).mono fun _ h => Or.inr (Or.inr (Or.inl h))))).trans
      (hmem31_23.mono fun _ h => by rcases h with h|h; exact Or.inl h; exact Or.inr (Or.inl h))
  have hregs31 : FPRegs elay.toFPLayout s31 :=
    FPRegs.of_sregs (fun reg hreg => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 := by
        rcases hreg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr31 reg).trans ((hr30 reg hne.2.2.1).trans ((hr29 reg hne.2.2.2).trans ((hr28 reg hne.2.2.1).trans
        ((hr27 reg).trans ((hr26 reg hne.2.1).trans ((hr25 reg hne.2.1).trans (hr24 reg hne.1)))))))) hregs23
  have hrun_1 := ((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo r4).thenDo
    (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7
  have hrun_2 := ((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
  have hrun_3 := ((((((((GuardedRunsLe.of_exact r15).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
    (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
    (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo r23
  have hrun_4 := (((((((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
    (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo (GuardedRunsLe.of_exact r29)).thenDo
    (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨s31, (((hrun_1.thenDo hrun_2).thenDo hrun_3).thenDo hrun_4).mono (by clear hrem0_lt; omega) (by clear hrem0_lt; omega),
    hpc31, hregs31, hmem31_s, ?_, ?_, ?_, ?_, ?_⟩
  · rw [getS_congr (s := s23) (s' := s31) (fun w hw => by
      rw [hfr31 _ (by have := elay.rem0_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr]; omega),
          rdW_of_mem_eq hm30_27, hfr27 _ (by have := elay.rem0_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq hm26_23]), hrem0_23]
  · rw [getS_congr (s := s23) (s' := s31) (fun w hw => by
      rw [hfr31 _ (by have := elay.bestRem_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr]; omega),
          rdW_of_mem_eq hm30_27, hfr27 _ (by have := elay.bestRem_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq hm26_23]), hbr_23]
  · rw [getS_congr (s := s23) (s' := s31) (fun w hw => by
      rw [hfr31 _ (by have := hremq_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr, EnumLayout.remAddr]; omega),
          rdW_of_mem_eq hm30_27, hfr27 _ (by have := hremq_ok.lt_pow64; omega) (by simp only [EnumLayout.remAddr]; omega), rdW_of_mem_eq hm26_23]), hremq_23]
  · rw [hfr31 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by simp only [EnumLayout.nzAddr]; omega),
        rdW_of_mem_eq hm30_27, hwr27, hx6_26]
  · rw [hwr31, getReg_x0]

/-- Complete `fp_enum_block` initialization (`1321..1424` → `en_fresh` 1425). -/
theorem run_en_init {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b ret : Nat} {Da : Int} {s : State}
    (hq_pos : 0 < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hmax_lt : FP_MAX_Q < 2 ^ 60)
    (hLW4 : 4 ≤ FP_L_W) (hLW_lt : FP_L_W < 2 ^ 49) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hDa_pos : 0 < Da) (hDa_mul : 1001 * Da < 2 ^ (64 * FP_L_W - 1))
    (hrem0_lt : fpRem0 Da < 2 ^ (64 * FP_L_W - 1))
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_enum_block))
    (hregs : FPRegs elay.toFPLayout s)
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hDa_mem : getS s (elay.dAddr a) FP_L_W = Da) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEnInit (b - a)) (cyEnInit (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en_fresh) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumAllMod elay) ∧
      EnumPtrs elay a b sf ∧
      rdW sf (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      getS sf elay.rem0Addr FP_L_W = fpRem0 Da ∧
      getS sf elay.bestRemAddr FP_L_W = fpRem0 Da ∧
      getS sf (elay.remAddr (b - a)) FP_L_W = fpRem0 Da ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 (b - a - 1) ∧
      rdW sf (elay.nzAddr (b - a - 1)) = BitVec.ofNat 64 0 ∧
      (∀ t < b - a, rdW sf (elay.bestXAddr t) = BitVec.ofInt 64 (if t = 0 then 1 else 0)) := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hptrs1, hra1, hbx0_1, hx29_1⟩ :=
    run_en_init_hdr elay hq_pos hab hret hpc hregs hra hx10 hx11
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hbx_2⟩ :=
    run_en_init_bx elay hq_le hmax_lt (b - a - 1) 1 s1 (by omega) hpc1 hregs1 hptrs1 hx29_1
  have hmem2_in : MemExcept s1 s2 (fun addr => InRange addr elay.eb elay.enumEnd) :=
    hmem2.mono fun addr ha => by
      unfold InRange at ha ⊢
      simp only [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, EnumLayout.enumEnd,
        EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase,
        EnumLayout.nzBase, EnumLayout.hiBase] at ha ⊢; omega
  have hptrs2 : EnumPtrs elay a b s2 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs1
    (hmem2.mono fun addr ha => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by
      unfold InRange at ha ⊢; simp only [EnumLayout.bestXAddr] at ha; omega)))))))
  have hmem12 : MemExcept s s2 (fun addr => addr = elay.sb + 240 ∨ InRange addr elay.eb elay.enumEnd) :=
    hmem1.trans (hmem2_in.mono fun _ h => Or.inr h)
  have hDa_2 : getS s2 (elay.dAddr a) FP_L_W = Da := by
    have hd_ok := elay.dAddr_ok (j := a) (by omega)
    have hlt_eb : elay.dAddr a + 8 * FP_L_W ≤ elay.eb := by
      have h1 : a * (8 * FP_L_W) + 8 * FP_L_W ≤ k * (8 * FP_L_W) := by
        rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
      simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
        FPLayout.dAddr]; omega
    have hgt_sb : elay.sb + 240 < elay.dAddr a := by
      simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot, FPLayout.tb]; omega
    rw [hmem12.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      rcases h with h|h
      · omega
      · unfold InRange at h; omega), hDa_mem]
  obtain ⟨s3, r3, hpc3, hregs3, hmem3, htq3⟩ := run_en_init_rem0a elay hq_pos hab hLW4 hLW_lt
    hDa_pos hDa_mul hpc2 hregs2 hptrs2 hDa_2
  have hptrs3 : EnumPtrs elay a b s3 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs2 (hmem3.mono fun _ h => Or.inl h)
  have htone_3 : getS s3 (elay.slot 20) FP_L_W = 1 := by
    have htone_ok : BufOk regions (elay.slot 20) FP_L_W true := by simpa using elay.slot_ok (idx := 20) (w := 1) (by decide)
    rw [hmem3.getS_eq htone_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h; rcases h with h|h|h|h <;> omega),
        hmem12.getS_eq htone_ok.lt_pow64 (fun w hw h => by
          rcases h with h|h
          · simp only [FPLayout.slot, FPLayout.tb] at h; omega
          · unfold InRange at h; omega), htone]
  obtain ⟨s4, r4, hpc4, hregs4, hmem4, hrem0_4, hbr_4, hremq_4, hcur_4, hnz_4⟩ :=
    run_en_init_rem0b elay hq_pos hq_le hmax_lt hLW4 hLW_lt hDa_pos hrem0_lt hpc3 hregs3 hptrs3 htone_3 htq3
  have hmem4_in : MemExcept s3 s4 (fun addr => InRange addr elay.eb elay.enumEnd) :=
    hmem4.mono fun addr h => by
      unfold InRange
      simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]
      rcases h with h|h|h|h|h
      · omega
      · simp only [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h
        have h1 : (b - a) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by
          rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
        omega
      · unfold InRange at h; simp only [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
      · unfold InRange at h; simp only [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega
  have hmem_all : MemExcept s s4 (EnumAllMod elay) :=
    ((hmem12.mono fun _ h => Or.inr h).trans (hmem3.mono fun _ h => Or.inl h)).trans
      (hmem4_in.mono fun _ h => Or.inr (Or.inr h))
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 8 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 8 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 8 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hpres4_hdr : ∀ off, off < 128 → off ≠ 24 → rdW s4 (elay.eb + off) = rdW s3 (elay.eb + off) := fun off hoff hne24 =>
    hmem4 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      rcases h with h|h|h|h|h
      · omega
      · simp only [EnumLayout.nzAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; omega
      · unfold InRange at h; omega)
  have hptrs4 : EnumPtrs elay a b s4 := {
    heb := (hmem4 _ (by have := elay.hdr_ok.lt_pow64; omega) (fun h => by
      have hge_s : elay.sb + 240 < elay.eb := by
        simp only [FPLayout.slot, FPLayout.tb] at hge_eb; omega
      rcases h with h|h|h|h|h
      · omega
      · simp only [EnumLayout.nzAddr] at h; omega
      · unfold InRange at h; simp only [EnumLayout.remAddr] at h; omega
      · unfold InRange at h; omega
      · unfold InRange at h; omega)).trans hptrs3.heb
    ha := (hpres4_hdr 8 (by decide) (by decide)).trans hptrs3.ha
    hb := (hpres4_hdr 16 (by decide) (by decide)).trans hptrs3.hb
    hq := (hpres4_hdr 48 (by decide) (by decide)).trans hptrs3.hq
    hpx := (hpres4_hdr 64 (by decide) (by decide)).trans hptrs3.hpx
    hpbx := (hpres4_hdr 72 (by decide) (by decide)).trans hptrs3.hpbx
    hphi := (hpres4_hdr 80 (by decide) (by decide)).trans hptrs3.hphi
    hpnz := (hpres4_hdr 88 (by decide) (by decide)).trans hptrs3.hpnz
    hprem := (hpres4_hdr 96 (by decide) (by decide)).trans hptrs3.hprem
    hpbr := (hpres4_hdr 104 (by decide) (by decide)).trans hptrs3.hpbr
    hpr0 := (hpres4_hdr 112 (by decide) (by decide)).trans hptrs3.hpr0
    hpsj := (hpres4_hdr 120 (by decide) (by decide)).trans hptrs3.hpsj
  }
  have hra4 : rdW s4 (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret) := by
    rw [hpres4_hdr 0 (by decide) (by decide),
        hmem3 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp only [FPLayout.slot, FPLayout.tb] at h hge_eb; rcases h with h|h|h|h <;> omega),
        hmem2 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
          unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega), hra1]
  have hbx4 : ∀ t < b - a, rdW s4 (elay.bestXAddr t) = BitVec.ofInt 64 (if t = 0 then 1 else 0) := fun t ht => by
    rw [hmem4 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          rcases h with h|h|h|h|h
          · simp only [EnumLayout.bestXAddr] at h; omega
          · simp only [EnumLayout.bestXAddr, EnumLayout.nzAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr, EnumLayout.remAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega
          · unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega),
        hmem3 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp only [EnumLayout.bestXAddr, FPLayout.slot, FPLayout.tb] at h hge_eb
          rcases h with h|h|h|h <;> omega)]
    by_cases ht0 : t = 0
    · subst ht0
      rw [hmem2 _ (by have := elay.bestXArr_ok.lt_pow64; simp [EnumLayout.bestXAddr]; omega) (fun h => by
            unfold InRange at h; simp only [EnumLayout.bestXAddr] at h; omega), hbx0_1]; rfl
    · simp only [ht0, ite_false]; exact hbx_2 t (by omega) ht
  exact ⟨s4, (((r1.thenDo r2).thenDo r3).thenDo r4).mono
    (by unfold cyEnInit; clear hDa_mul hrem0_lt; omega) (by unfold cyEnInit; clear hDa_mul hrem0_lt; omega),
    hpc4, hregs4, hmem_all, hptrs4, hra4, hrem0_4, hbr_4, hremq_4, hcur_4, hnz_4, hbx4⟩

end HermiteSVP.Gen

end _mod_Submission_GenFPEnumInit
