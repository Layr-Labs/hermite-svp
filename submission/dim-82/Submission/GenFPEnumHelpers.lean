import Submission.GenFPEnumTry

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
  hDa_mul1001_lt : 1001 * D a < 2 ^ (64 * (2 * FP_L_W) - 1)
  hrem0_lt : fpRem0 (D a) < 2 ^ (64 * FP_L_W - 1)
  hrem0_sh128_lt : fpRem0 (D a) * (2 : Int) ^ 128 < 2 ^ (64 * (2 * FP_L_W) - 1)
  hRtop_pos : 0 < fpRTop FP_P D a (b - a)
  haBound_ok : ∀ r < b - a,
    Real.sqrt (fpRTop FP_P D a (b - a) / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000
  hq128_lt : ∀ r < b - a, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
    (fpQ128 rem (D (a + r)) : Nat) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < 2 ^ 124
  htail_ok : ∀ r < b - a, ∀ x : Nat → Int, ∀ rem : Int,
    0 < rem → rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x →
    (∀ t, r < t → t < b - a → -(2 ^ 62 : Int) ≤ x t ∧ x t < 2 ^ 62) ∧
    (∀ t, r < t → t < b - a → |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ m, r + 1 ≤ m → m ≤ b - a →
      |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r (b - a) x)| < 2 ^ 127 - 2 ^ 125 ∧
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
      have hge_mu : elay.slot 20 + 8 * FP_L_W ≤ elay.muBase := by
        simp only [FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dBase,
          FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
      have hlt_eb : ∀ w < FP_L_MU, elay.muAddr (a + i) (a + j) + 8 * w < elay.eb := fun w hw => by
        have hm_lt := elay.muTriIdx_lt (a := a + i) (b := a + j) (by omega) (by omega)
        have h1 : elay.muTriIdx (a + i) (a + j) * FP_L_MU + w < (k * (k - 1) / 2) * FP_L_MU := by
          have := Nat.mul_le_mul_right FP_L_MU hm_lt; rw [Nat.succ_mul] at this; omega
        have h2 : elay.muTriIdx (a + i) (a + j) * (8 * FP_L_MU) + 8 * w < (k * (k - 1) / 2) * (8 * FP_L_MU) := by
          have := Nat.mul_le_mul_left 8 h1; linarith
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muAddr]; linarith
      rw [hmem.getS_eq hok.lt_pow64 (fun w hw h => by
        have hlt := hlt_eb w hw
        rcases h with h | h
        · unfold EnumLevelMod EnumScratchMod InRange at h
          simp only [FPLayout.muAddr, FPLayout.tb, FPLayout.slot] at h hge_mu hlt
          rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
        · unfold InRange at h; simp only [FPLayout.muAddr] at h hlt; omega), hst.hMU i j hi hij]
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

/-- Generic per-candidate cycle cost at internal level `j + 1` for any child cost `childCost`. -/
noncomputable def intIterCostGen (D : Nat → Int) (a j : Nat)
    (childCost : (Nat → Int) → Int → Nat) (x_suf : Nat → Int) (sj rem t : Int) : Nat :=
  let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
  let x_cur : Nat → Int := fun u => if u = j + 1 then t else x_suf u
  cyEnTryFailCost + if 1 ≤ rem' then cyEnTryInt + childCost x_cur rem' else 0

/-- Per-candidate cycle cost at internal level `j + 1` (ellipsoid polynomial bound). -/
noncomputable def intIterCost (D : Nat → Int) (a q j : Nat) (aBound : Nat → Nat)
    (sj rem t : Int) : Nat :=
  let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
  cyEnTryFailCost + if 1 ≤ rem' then
    cyEnTryInt + fpDfsBound aBound q j (fpPadRem FP_P D a (j + 1) rem' / fpRTop FP_P D a q)
  else 0

/-- Generic single iteration of internal level `j + 1` given child DFS oracle with cost `childCost`. -/
theorem run_en_int_iter_gen {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {aBound : Nat → Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (childCost : (Nat → Int) → Int → Nat)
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
        GuardedRunsLe regions s_c sf (childCost x_c remc) (childCost x_c remc) ∧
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
      GuardedRunsLe regions sc sn' (intIterCostGen D a j childCost x_suf sj rem cur)
        (intIterCostGen D a j childCost x_suf sj rem cur) ∧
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
      GuardedRunsLe regions sc sn (intIterCostGen D a j childCost x_suf sj rem cur - cyEnNext)
        (intIterCostGen D a j childCost x_suf sj rem cur - cyEnNext) ∧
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
      have hcost_f : cyEnTryFail ≤ intIterCostGen D a j childCost x_suf sj rem cur - cyEnNext := by
        unfold intIterCostGen cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [not_le.mpr hlt1, ↓reduceIte]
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
      have hcost_d : cyEnTryPass + childCost x_cur rem' ≤
          intIterCostGen D a j childCost x_suf sj rem cur - cyEnNext := by
        unfold intIterCostGen cyEnTryInt cyEnTryFailCost; dsimp only [x_cur]; rw [← hrem'_w.eq]; simp only [hge1, ↓reduceIte]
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
  have hcy_ge : cyEnNext ≤ intIterCostGen D a j childCost x_suf sj rem cur := by
    unfold intIterCostGen cyEnTryFailCost; dsimp only; rw [← hrem'_w.eq]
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

/-- Generic full internal level `j + 1` loop over `cur ∈ [lo, hi + 1]` for any `childCost`. -/
theorem run_en_int_loop_gen {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {aBound : Nat → Nat} {x_suf : Nat → Int} {rem hi : Int}
    (childCost : (Nat → Int) → Int → Nat)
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
        GuardedRunsLe regions s_c sf (childCost x_c remc) (childCost x_c remc) ∧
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
          ((∑ t ∈ Finset.Icc cur hi, intIterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEnTailUp)
          ((∑ t ∈ Finset.Icc cur hi, intIterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEnTailUp) ∧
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
      run_en_int_iter_gen elay childCost hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hchild
        hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hxr_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
      clear hrem_eq hhi_eq hlo_bnd hhi_bnd hlo_c hhi_c hcnt
      ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : cur ∉ Finset.Icc (cur + 1) hi := by simp
    have hsum_eq : ∑ t ∈ Finset.Icc cur hi, intIterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t =
        intIterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur +
          ∑ t ∈ Finset.Icc (cur + 1) hi, intIterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t := by
      rw [hins, Finset.sum_insert hnotmem]
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq (by rw [hsum_eq, Nat.add_assoc])) (le_of_eq (by rw [hsum_eq, Nat.add_assoc])),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hyj : y (j + 1) = cur
    · exact hble2.trans (hmin1 y hy_u hyj hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hyj))) hc2 hy_nz hy_tree

/-- Full internal level `j + 1` loop over `cur ∈ [lo, hi + 1]` (ellipsoid polynomial bound). -/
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
          bRem' ≤ fpRho FP_P MU D a (b - a) y) :=
  run_en_int_loop_gen elay (fun _ remc => fpDfsBound aBound (b - a) j (fpPadRem FP_P D a (j + 1) remc / fpRTop FP_P D a (b - a)))
    hrq hab hret harith hrem_pos hrem_eq hhi_eq hchild

end HermiteSVP.Gen
