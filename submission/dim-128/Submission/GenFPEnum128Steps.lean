import Submission.GenFPEnum128Fresh

/-!
# Verified `int128` Enumeration Steps & DFS Loop Helpers (`GenFPEnum128Steps`, PC `2352..2531`)

Certifies:
1. `run_en128_up` (`2523..2531`), `run_en128_next` (`2511..2522`), `run_en128_leaf` (`2480..2510`).
2. `run_en128_try_exit` (`2352..2365 → 2523`) and `run_en128_try_body` (`2352..2479`).
3. `FPEnum128ArithOk`, `BestInv128`, `Enum128Static`, `Enum128DfsMod`.
4. `run_en128_fresh_pair` (`2182..2351`), `run_en128_try_finish` (`2352..2531`),
   `run_en128_leaf_loop`, and `run_en128_int_loop_gen`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: Cycle Budgets & Arithmetic Bundle -/

def cyEn128Up : Nat := 10
def cyEn128Next : Nat := 50
def cyEn128Leaf (q : Nat) : Nat :=
  100 + (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (3 + 8 * FP_L_W) + (3 + 8 * (2 * q))

def cyEn128TryFail : Nat :=
  220 + (3 + 8 * FP_L_W) + (7 + 9 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)) +
  2 * ((120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (3 + 8 * FP_L_W)) +
  (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)

def cyEn128TryPass : Nat := cyEn128TryFail + 40
def cyEn128Fresh (q : Nat) : Nat := cyEn128FreshSj q + cyEn128FreshIv
def cyEn128TryLeaf (q : Nat) : Nat := cyEn128TryPass + cyEn128Leaf q + cyEn128Next
def cyEn128TryInt : Nat := cyEn128TryPass + cyEn128Next
def cyEn128TryFailCost : Nat := cyEn128TryFail + cyEn128Next
def cyEn128TailUp : Nat := 14 + cyEn128Up

private def fpU128 (sj xr : Int) : Int := sj + xr * (2 : Int) ^ FP_P
private def fpU2128 (sj xr : Int) : Int := (fpU128 sj xr * fpU128 sj xr) / (2 : Int) ^ FP_P

private structure RemDef128 (v expr : Int) : Prop where
  eq : v = expr

/-- Opaque bundle for `2 ^ (64 * FP_L_W - 1)` bounds in `en128_try`. -/
structure Try128ArithBounds (sj xr D_r rem : Int) : Prop where
  hu_bnd : |sj + xr * (2 : Int) ^ FP_P| < 2 ^ (64 * FP_L_W - 1)
  hu2_bnd : ((sj + xr * (2 : Int) ^ FP_P) * (sj + xr * (2 : Int) ^ FP_P)) / (2 : Int) ^ FP_P < 2 ^ (64 * FP_L_W - 1)
  hterm_bnd : fpTerm FP_P D_r sj xr < 2 ^ (64 * FP_L_W - 1)
  hrem_lo : -(2 ^ (64 * FP_L_W - 1) : Int) ≤ rem - fpTerm FP_P D_r sj xr
  hrem_hi : rem - fpTerm FP_P D_r sj xr < 2 ^ (64 * FP_L_W - 1)

/-- Static arithmetic bounds certifying zero overflow inside `fp_enum_block128` (`int128` + fast top-word `iv`). -/
structure FPEnum128ArithOk (MU : Nat → Nat → Int) (D : Nat → Int) (a b : Nat) : Prop where
  hq_pos : 0 < b - a
  hq_le : b - a ≤ FP_MAX_Q
  hD_ge : ∀ r < b - a, (2 : Int) ^ 64 ≤ D (a + r)
  hD_lt : ∀ r < b - a, D (a + r) < (2 : Int) ^ (64 * (FP_L_W - 1))
  hDa_mul1001_lt : 1001 * D a < 2 ^ (64 * FP_L_W - 1)
  hrem0_lt : fpRem0 (D a) < 2 ^ (64 * FP_L_W - 1)
  hrem0_ratio : ∀ r < b - a, fpRem0 (D a) < 2 ^ 14 * D (a + r)
  htail_ok : ∀ r < b - a, ∀ x : Nat → Int, ∀ rem : Int,
    0 < rem → rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x →
    (∀ t, r < t → t < b - a → -(2 ^ 125 : Int) ≤ x t ∧ x t < 2 ^ 125) ∧
    (∀ t, r < t → t < b - a →
      |∑ u ∈ Finset.Ico (r + 1) t, x u * MU (a + u) (a + r)| +
        |x t| * |MU (a + t) (a + r)| < 2 ^ (64 * FP_L_W - 1)) ∧
    |fpSj64 FP_P (fpSj MU a r (b - a) x)| < 2 ^ 189 ∧
    (-(2 ^ 125 : Int) ≤ fpLoFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) ∧
      fpHiFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) + 1 < 2 ^ 125) ∧
    (∀ xr : Int, fpLoFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) ≤ xr →
      xr ≤ fpHiFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x) →
      Try128ArithBounds (fpSj MU a r (b - a) x) xr (D (a + r)) rem)

theorem FPEnum128ArithOk.hD_pos {MU : Nat → Nat → Int} {D : Nat → Int} {a b : Nat}
    (h : FPEnum128ArithOk MU D a b) {r : Nat} (hr : r < b - a) : 0 < D (a + r) := by
  have := h.hD_ge r hr; omega

/-- Compact exactness invariant for the current incumbent `(bestRem, bestX)`. -/
def BestInv128 (MU : Nat → Nat → Int) (D : Nat → Int) (a q : Nat)
    (bestRem : Int) (bestX : Nat → Int) : Prop :=
  0 ≤ bestRem ∧ bestRem ≤ fpRem0 (D a) ∧
  (bestRem < fpRem0 (D a) →
    (∃ t < q, bestX t ≠ 0) ∧ fpRho FP_P MU D a q bestX = bestRem)

/-- Read-only state preserved by every DFS level `r`. -/
structure Enum128Static {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    (a b ret : Nat) (s : State) : Prop where
  hptrs : EnumPtrs elay a b s
  hra : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)
  htone : getS s (elay.slot 20) FP_L_W = 1
  hrem0 : getS s elay.rem0Addr FP_L_W = fpRem0 (D a)
  hD : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j)
  hMU : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)

/-- DFS level frame including `[eb+24, eb+32)` written by `run_en128_up`. -/
def Enum128DfsMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (r : Nat) (a : Nat) : Prop :=
  EnumLevelMod elay r a ∨ InRange a (elay.eb + 24) (elay.eb + 32)

private theorem fpRegs_of_leaf_st {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsNotLeafTemp])) hr

private theorem mulsMod128_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a : Nat}
    (h : InRange a (elay.slot 16) (elay.slot 16 + 16 * FP_L_W) ∨ MulsHdr elay.sb a ∨
         InRange a (elay.tb + 9 * (8 * FP_L_W)) (elay.tb + 11 * (8 * FP_L_W))) :
    EnumScratchMod elay a := by
  unfold EnumScratchMod InRange
  unfold MulsHdr InRange at h
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|(h|h|h|h)|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

theorem enum128DfsMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r1 r2 a : Nat} (hle : r1 ≤ r2)
    (h : Enum128DfsMod elay r1 a) : Enum128DfsMod elay r2 a := by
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

theorem enum128DfsMod_to_all {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (hr : r < FP_MAX_Q)
    (h : Enum128DfsMod elay r a) : EnumAllMod elay a := by
  rcases h with h | h
  · exact enumLevelMod_to_all elay hr h
  · unfold InRange at h; unfold EnumAllMod InRange
    exact Or.inr (Or.inr ⟨by omega, by
      simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩)

theorem enumPtrs_of_dfsMod128 {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {a b r : Nat} {s s' : State}
    (hr : r < FP_MAX_Q) (hp : EnumPtrs elay a b s) (hmem : MemExcept s s' (Enum128DfsMod elay r)) :
    EnumPtrs elay a b s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * (r + 1) ≤ elay.nzBase ∧
      elay.nzBase + 8 * r ≤ elay.remBase ∧
      elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨rfl, by simp [EnumLayout.bestXBase]; omega, rfl,
      by simp [EnumLayout.nzBase]; omega, by simp [EnumLayout.remBase]; omega,
      by simp only [EnumLayout.bestRemAddr]
         have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega,
      rfl, rfl⟩
  have hdisj_hdr : ∀ off, off < 128 → ¬(24 ≤ off ∧ off < 48) → ¬Enum128DfsMod elay r (elay.eb + off) := fun off hoff hne h => by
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
    hq := (hmem _ (by omega) (hdisj_hdr 48 (by decide) (by decide))).trans hp.hq
    hpx := (hmem _ (by omega) (hdisj_hdr 64 (by decide) (by decide))).trans hp.hpx
    hpbx := (hmem _ (by omega) (hdisj_hdr 72 (by decide) (by decide))).trans hp.hpbx
    hphi := (hmem _ (by omega) (hdisj_hdr 80 (by decide) (by decide))).trans hp.hphi
    hpnz := (hmem _ (by omega) (hdisj_hdr 88 (by decide) (by decide))).trans hp.hpnz
    hprem := (hmem _ (by omega) (hdisj_hdr 96 (by decide) (by decide))).trans hp.hprem
    hpbr := (hmem _ (by omega) (hdisj_hdr 104 (by decide) (by decide))).trans hp.hpbr
    hpr0 := (hmem _ (by omega) (hdisj_hdr 112 (by decide) (by decide))).trans hp.hpr0
    hpsj := (hmem _ (by omega) (hdisj_hdr 120 (by decide) (by decide))).trans hp.hpsj }

theorem enum128Static_of_dfsMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {s s' : State}
    (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hr : r < FP_MAX_Q)
    (hst : Enum128Static elay MU D a b ret s)
    (hmem : MemExcept s s' (Enum128DfsMod elay r)) :
    Enum128Static elay MU D a b ret s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * (r + 1) ≤ elay.nzBase ∧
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
    hptrs := enumPtrs_of_dfsMod128 hr hst.hptrs hmem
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
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]; omega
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
        · unfold InRange at h; simp only [FPLayout.muAddr] at h hlt; omega), hst.hMU i j hi hij] }

theorem dfsMod128_preserves_parent {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {r : Nat} {s s' : State}
    (hr_pos : 0 < r) (hr : r < FP_MAX_Q)
    (hmem : MemExcept s s' (Enum128DfsMod elay (r - 1))) :
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.xAddr u) 2 = getS s (elay.xAddr u) 2) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.hiAddr u) 2 = getS s (elay.hiAddr u) 2) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.nzAddr u) = rdW s (elay.nzAddr u)) ∧
    (∀ u, r ≤ u → u ≤ FP_MAX_Q → getS s' (elay.remAddr u) FP_L_W = getS s (elay.remAddr u) FP_L_W) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.sjAddr u) FP_L_W = getS s (elay.sjAddr u) FP_L_W) := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hr1 : r - 1 + 1 = r := by omega
  have hmul_le : ∀ {u1 u2 : Nat}, u1 ≤ u2 → u1 * (8 * FP_L_W) ≤ u2 * (8 * FP_L_W) := fun h => Nat.mul_le_mul_right _ h
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun u hu1 hu2 => hmem.getS_eq (elay.xAddr_ok hu2).lt_pow64 (fun w hw h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega),
    fun u hu1 hu2 => hmem.getS_eq (elay.hiAddr_ok hu2).lt_pow64 (fun w hw h => by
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
          have h3 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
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

/-! ## Section 2: `run_en128_up` (`2523..2531`), `run_en128_next` (`2511..2522`), `run_en128_leaf` (`2480..2510`) -/

theorem run_en128_up {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r ret : Nat} {s : State}
    (hq_le : b - a ≤ FP_MAX_Q) (hr : r < b - a) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_up))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hra_mem : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128Up cyEn128Up ∧
      FPRegs elay.toFPLayout sf ∧
      (r + 1 < b - a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
        MemOnlyIn s sf (elay.eb + 24) (elay.eb + 32) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        sf.mem = s.mem) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.toRead.word (show 0 < 16 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2523) (addr := elay.sb + 240) (by decide) hpc dec_2523
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2524) (addr := elay.eb + 24) (by decide) hpc1 dec_2524
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24r.1 he24r.2.1 he24r.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2525) (addr := elay.eb + 48) (by decide) hpc2 dec_2525
    (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he48.1 he48.2.1 he48.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (idx := 2526) (rd := .x6) (off := 1) (by decide) hpc3 dec_2526
    ((hr3 .x6 (by decide)).trans (by rw [hx6_2, rdW_of_mem_eq hm1, hcur])) (by decide) (by decide) (by decide)
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr4 reg hne.2.1).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))
  have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 (b - a) := (hr4 .x7 (by decide)).trans (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq])
  have hr_pre := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  by_cases hlt : r + 1 < b - a
  · have hslt : BitVec.slt (s4.getReg .x6) (s4.getReg .x7) = true := by
      rw [hx6_4, hx7_4, bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; exact hlt
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (idx := 2527) (target := 2528) (by decide) hpc4 dec_2527 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (idx := 2528) (addr := elay.eb + 24) (by decide) hpc5 dec_2528
      (by rw [(hr5 .x5).trans hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24w.1 he24w.2.1 he24w.2.2
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (idx := 2529) (target := lbl_en128_next) (by decide) hpc6 dec_2529
      (pc_jal_bwd (idx := 2529) (off := 2097080) (target := 2511) (by decide) (by decide) (by decide) (by decide))
    have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg _ => (hr7 reg).trans ((hr6 reg).trans (hr5 reg))) hregs4
    have hmem7 : MemOnlyIn s s7 (elay.eb + 24) (elay.eb + 32) := fun addr ha hnr => by
      rw [rdW_of_mem_eq hm7, hfr6 addr ha (by omega), rdW_of_mem_eq (hm5.trans hm4_s)]
    exact ⟨s7, (hr_pre.thenDo (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7))).mono
        (by unfold cyEn128Up; omega) (by unfold cyEn128Up; omega),
      hregs7, fun _ => ⟨hpc7, hmem7, by rw [rdW_of_mem_eq hm7, hwr6, hr5 .x6, hx6_4]⟩, fun heq => by omega⟩
  · have hbge : ¬ BitVec.slt (s4.getReg .x6) (s4.getReg .x7) := by
      rw [hx6_4, hx7_4, bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (idx := 2527) (target := lbl_en128_ret) (by decide) hpc4 dec_2527
      (Or.inl ⟨hbge, pc_branch_fwd (idx := 2527) (off := 12) (target := 2530) (by decide) (by decide)⟩)
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_ld_ex (idx := 2530) (addr := elay.eb + 0) (by decide) hpc5 dec_2530
      (by rw [(hr5 .x5).trans hx5_4, sext12_zero, BitVec.add_zero, Nat.add_zero]) he0.1 he0.2.1 he0.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_jalr_reg_ex (idx := 2531) (target := ret) (rs1 := .x1) (by decide) hpc6 dec_2531
      (by rw [hx1_6, rdW_of_mem_eq (hm5.trans hm4_s), hra_mem]) hret
    have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg).trans ((hr6 reg hne).trans (hr5 reg))) hregs4
    exact ⟨s7, (hr_pre.thenDo (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7))).mono
        (by unfold cyEn128Up; omega) (by unfold cyEn128Up; omega),
      hregs7, fun h => by omega, fun _ => ⟨hpc7, hm7.trans (hm6.trans (hm5.trans hm4_s))⟩⟩

theorem run_en128_next {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr : Int} {s : State}
    (hr : r < FP_MAX_Q) (hxr_lo : -(2 ^ 126 : Int) ≤ xr) (hxr_hi : xr + 1 < 2 ^ 126)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128Next cyEn128Next ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemOnlyIn s sf (elay.xAddr r) (elay.xAddr r + 16) ∧
      getS sf (elay.xAddr r) 2 = xr + 1 := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have hx_ok := elay.xAddr_ok hr
  have htone2_ok : BufOk regions (elay.slot 20) 2 false :=
    ((elay.slot_ok (idx := 20) (w := 1) (by decide)).sub (off := 0) (n := 2) (by decide)).toRead
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2511) (addr := elay.sb + 240) (by decide) hpc dec_2511
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2512) (addr := elay.eb + 24) (by decide) hpc1 dec_2512
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_slli4_nat_ex (idx := 2513) (by decide) hpc2 dec_2513
    (by rw [hx6_2, rdW_of_mem_eq hm1, hcur]) (by omega) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (idx := 2514) (addr := elay.eb + 64) (by decide) hpc3 dec_2514
    (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2515) (by decide) hpc4 dec_2515
    (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx]) ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (idx := 2516) (rd := .x11) (off := 0) (by decide) hpc5 dec_2516 hx10_5 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_6
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.2.2.2.2).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))) hregs
  obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2517) (slot := 20) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc6 hregs6.hx18 hregs6.hx22 dec_2517 dec_2518 dec_2519
  obtain ⟨s8, r8, hpc8, hm8, hx13_8, hr8⟩ := step_li_nat_ex (idx := 2520) (rd := .x13) (rd_nat := 2) (by decide) hpc7 dec_2520 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2521) (target := lbl_bi_add) (rd := .x1) (by decide) hpc8 dec_2521
    (pc_jal_bwd (idx := 2521) (off := 2087600) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hregs9 : FPRegs elay.toFPLayout s9 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 reg hne.1).trans ((hr8 reg hne.2.2).trans (hr7 reg hne.2.1))) hregs6
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hadd10⟩ := run_bi_add hx_ok hx_ok.toRead htone2_ok
    (Or.inl rfl) (Or.inr (Or.inr (by simp [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc9 hx1_9
    (by rw [hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide), hx10_5]; rfl)
    (by rw [hr9 .x11 (by decide), hr8 .x11 (by decide), hr7 .x11 (by decide), hx11_6]; rfl)
    ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans hx12_7))
    ((hr9 .x13 (by decide)).trans hx13_8)
  have htone2 : getS s (elay.slot 20) 2 = 1 :=
    (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (by rw [htone]; decide) (by rw [htone]; decide)).trans htone
  have hxr_10 : getS s10 (elay.xAddr r) 2 = xr + 1 := by
    have h1 := getS_add_of_bi_add (by decide) hadd10
      (by rw [getS_of_mem_eq hm9_s, hxr_mem, getS_of_mem_eq hm9_s, htone2]; norm_num at hxr_lo ⊢; linarith)
      (by rw [getS_of_mem_eq hm9_s, hxr_mem, getS_of_mem_eq hm9_s, htone2]; norm_num at hxr_hi ⊢; linarith)
    rw [h1, getS_of_mem_eq hm9_s, hxr_mem, getS_of_mem_eq hm9_s, htone2]
  have hregs10 := fpRegs_of_leaf_st hreg10 hregs9
  obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (idx := 2522) (target := lbl_en128_try) (by decide) hpc10 dec_2522
    (pc_jal_bwd (idx := 2522) (off := 2096472) (target := 2352) (by decide) (by decide) (by decide) (by decide))
  have hmem11 : MemOnlyIn s s11 (elay.xAddr r) (elay.xAddr r + 16) := fun addr ha hnr => by
    rw [rdW_of_mem_eq hm11, hmem10 addr ha (by simpa using hnr), rdW_of_mem_eq hm9_s]
  have hr_tot := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo ((GuardedRunsLe.of_exact r9).thenDo r10)).thenDo (GuardedRunsLe.of_exact r11)
  exact ⟨s11, hr_tot.mono (by unfold cyEn128Next; omega) (by unfold cyEn128Next; omega),
    hpc11, FPRegs.of_sregs (fun reg _ => hr11 reg) hregs10, hmem11, by rw [getS_of_mem_eq hm11, hxr_10]⟩

private theorem getS_eq_of_rdW_eq {s1 s2 : State} {a1 a2 L : Nat}
    (h : ∀ w < L, rdW s1 (a1 + 8 * w) = rdW s2 (a2 + 8 * w)) :
    getS s1 a1 L = getS s2 a2 L := by
  have hu : getU s1 a1 L = getU s2 a2 L := by
    unfold getU
    exact Finset.sum_congr rfl fun w hw => by rw [h w (Finset.mem_range.mp hw)]
  unfold getS; rw [hu]

theorem run_en128_leaf {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {nz : Bool}
    {rem0 rem_0 bestRem : Int} {x : Nat → Int} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hrem0_nn : 0 ≤ rem0) (hrem0_lt : rem0 < 2 ^ (64 * FP_L_W - 1))
    (hrem_pos : 0 < rem_0) (hrem_le : rem_0 ≤ rem0)
    (hbr_nn : 0 ≤ bestRem) (hbr_le : bestRem ≤ rem0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_leaf))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem0_mem : getS s elay.rem0Addr FP_L_W = rem0)
    (hrem_mem : getS s (elay.remAddr 0) FP_L_W = rem_0)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem)
    (hx_mem : ∀ t < b - a, getS s (elay.xAddr t) 2 = x t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128Leaf (b - a)) (cyEn128Leaf (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr =>
        EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) ∧
      (if nz ∧ rem0 - rem_0 < bestRem then
        getS sf elay.bestRemAddr FP_L_W = rem0 - rem_0 ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = x t)
      else
        getS sf elay.bestRemAddr FP_L_W = bestRem ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = getS s (elay.bestXAddr t) 2)) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he40w := elay.ehdr_ok.word (show 5 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he72 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he104 := elay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have he112 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hbr_ok := elay.bestRem_ok
  have hr0_ok := elay.rem0_ok
  have hrem0_ok := elay.remAddr_ok (r := 0) (Nat.zero_le _)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  by_cases hnz : nz = false
  · subst hnz
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 2480) (target := lbl_en128_next) (by decide) hpc dec_2480
      (Or.inl ⟨by rw [hx28, getReg_x0]; rfl, pc_branch_fwd (idx := 2480) (off := 124) (target := 2511) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by unfold cyEn128Leaf; omega) (by unfold cyEn128Leaf; omega),
      hpc1, FPRegs.of_sregs (fun reg _ => hr1 reg) hregs, MemExcept.of_mem_eq hm1 _, ?_⟩
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨by rw [getS_of_mem_eq hm1, hbr_mem], fun t _ => getS_of_mem_eq hm1 _ _⟩
  · have hnz_t : nz = true := by cases nz <;> simp_all
    subst hnz_t
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 2480) (target := 2481) (by decide) hpc dec_2480
      (Or.inr ⟨by rw [hx28, getReg_x0]; decide, rfl⟩)
    -- 2481..2487: bi_sub(slot 14, rem0Addr, remAddr 0, FP_L_W)
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2481) (slot := 14) (rd := .x10)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc1 ((hr1 .x18).trans hregs.hx18) ((hr1 .x22).trans hregs.hx22)
      dec_2481 dec_2482 dec_2483
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 2484) (addr := elay.eb + 112) (by decide) hpc2 dec_2484
      (by rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      he112.1 he112.2.1 he112.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_ld_ex (idx := 2485) (addr := elay.eb + 96) (by decide) hpc3 dec_2485
      (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      he96.1 he96.2.1 he96.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 2486) (rd := .x13) (off := 0) (by decide) hpc4 dec_2486
      ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9).trans hregs.hx9)))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx13_5
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 2487) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc5 dec_2487
      (pc_jal_bwd (idx := 2487) (off := 2087808) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.1).trans ((hr5 reg hne.2.2.2.2).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg)))))) hregs
    obtain ⟨s7, r7, hpc7, hreg7, hmem7, hsub7⟩ := run_bi_sub htse_ok hr0_ok.toRead hrem0_ok.toRead
      (Or.inr (Or.inl (by simp [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
      (Or.inr (Or.inl (by simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
      (by decide) (by omega) hpc6 hx1_6
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
      (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpr0])
      (by rw [hr6 .x12 (by decide), hr5 .x12 (by decide), hx12_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hprem]; simp [EnumLayout.remAddr])
      ((hr6 .x13 (by decide)).trans hx13_5)
    have htse_7 : getS s7 (elay.slot 14) FP_L_W = rem0 - rem_0 := by
      have h1 := getS_sub_of_mod (by decide) hsub7
        (by rw [getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]; omega)
        (by rw [getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]; omega)
      rw [h1, getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]
    have hregs7 := fpRegs_of_leaf_st hreg7 hregs6
    have hmem7_s : MemExcept s s7 (EnumScratchMod elay) :=
      (MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
          by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩)))
    have hptrs7 : EnumPtrs elay a b s7 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs (hmem7_s.mono fun _ h => Or.inl h)
    -- 2488..2494: bi_cmp_s(slot 14, bestRemAddr, FP_L_W)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2488) (slot := 14) (rd := .x10)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2488 dec_2489 dec_2490
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (idx := 2491) (addr := elay.sb + 240) (by decide) hpc8 dec_2491
      (by rw [(hr8 .x21 (by decide)).trans hregs7.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_9v : s9.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_9, rdW_of_mem_eq hm8, hptrs7.heb]
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (idx := 2492) (addr := elay.eb + 104) (by decide) hpc9 dec_2492
      (by rw [hx5_9v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he104.1 he104.2.1 he104.2.2 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_addi_nat_ex (idx := 2493) (rd := .x12) (off := 0) (by decide) hpc10 dec_2493
      ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx12_11
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2494) (target := lbl_bi_cmp_s) (rd := .x1) (by decide) hpc11 dec_2494
      (pc_jal_bwd (idx := 2494) (off := 2087900) (target := 181) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
    have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg hne.1).trans ((hr11 reg hne.2.2.2.2).trans ((hr10 reg hne.2.2.2.1).trans ((hr9 reg hne.2.1).trans (hr8 reg hne.2.2.1))))) hregs7
    obtain ⟨s13, r13, hpc13, hm13, hreg13, hcmp13⟩ := run_bi_cmp_s htse_ok.toRead hbr_ok.toRead (by decide) (by decide) (by omega) hpc12 hx1_12
      ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))
      (by rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hx11_10, rdW_of_mem_eq (hm9.trans hm8), hptrs7.hpbr])
      ((hr12 .x12 (by decide)).trans hx12_11)
    have hm13_7 : s13.mem = s7.mem := hm13.trans hm12_7
    have hregs13 : FPRegs elay.toFPLayout s13 := FPRegs.of_sregs (fun reg hmem => by
      have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
      exact hreg13 reg hleaf.1 hleaf.2) hregs12
    have hbr_7 : getS s7 elay.bestRemAddr FP_L_W = bestRem :=
      (hmem7_s.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h
        simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with h|h|h|h <;> omega)).trans hbr_mem
    have hcmp_v : s13.getReg .x10 = (if rem0 - rem_0 < bestRem then BitVec.ofInt 64 (-1) else if bestRem < rem0 - rem_0 then 1#64 else 0#64) := by
      rw [hcmp13, getS_of_mem_eq hm12_7, htse_7, getS_of_mem_eq hm12_7, hbr_7]
    have hr_p1 := ((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo ((GuardedRunsLe.of_exact r6).thenDo r7)).thenDo
      (((((r8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13)
    by_cases himp : rem0 - rem_0 < bestRem
    · have hslt : BitVec.slt (s13.getReg .x10) (s13.getReg .x0) = true := by rw [hcmp_v, if_pos himp, getReg_x0]; decide
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bge_ex (idx := 2495) (target := 2496) (by decide) hpc13 dec_2495 (Or.inr ⟨hslt, rfl⟩)
      -- 2496..2502: bi_copy(bestRemAddr, slot 14, FP_L_W)
      obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (idx := 2496) (addr := elay.sb + 240) (by decide) hpc14 dec_2496
        (by rw [(hr14 .x21).trans hregs13.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
      have hx5_15v : s15.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_15, rdW_of_mem_eq (hm14.trans hm13_7), hptrs7.heb]
      obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_ld_ex (idx := 2497) (addr := elay.eb + 104) (by decide) hpc15 dec_2497
        (by rw [hx5_15v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he104.1 he104.2.1 he104.2.2 (by decide)
      have hregs16 : FPRegs elay.toFPLayout s16 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 reg hne.2).trans ((hr15 reg hne.1).trans (hr14 reg))) hregs13
      obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2498) (slot := 14) (rd := .x11)
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2498 dec_2499 dec_2500
      obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_addi_nat_ex (idx := 2501) (rd := .x12) (off := 0) (by decide) hpc17 dec_2501
        ((hr17 .x9 (by decide)).trans hregs16.hx9) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx12_18
      obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (idx := 2502) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc18 dec_2502
        (pc_jal_bwd (idx := 2502) (off := 2087540) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hm19_7 : s19.mem = s7.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_7)))))
      have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 reg hne.1).trans ((hr18 reg hne.2.2).trans (hr17 reg hne.2.1))) hregs16
      obtain ⟨s20, r20, hpc20, hreg20, hmem20, _, hbr20⟩ := run_bi_copy hbr_ok htse_ok.toRead
        (Or.inr (Or.inr (by simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
        (by decide) (by omega) hpc19 hx1_19
        (by rw [hr19 .x10 (by decide), hr18 .x10 (by decide), hr17 .x10 (by decide), hx10_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_7)), hptrs7.hpbr])
        ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
        ((hr19 .x12 (by decide)).trans hx12_18)
      have hbr20' : getS s20 elay.bestRemAddr FP_L_W = rem0 - rem_0 := by rw [hbr20, getS_of_mem_eq hm19_7, htse_7]
      have hregs20 := fpRegs_of_leaf_st hreg20 hregs19
      have hmem20_7 : MemExcept s7 s20 (fun addr => InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W)) :=
        (MemExcept.of_mem_eq hm19_7 _).trans (MemExcept.of_memOnlyIn_range hmem20)
      have hptrs20 : EnumPtrs elay a b s20 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs7
        (hmem20_7.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      -- 2503..2510: eb[40] := 1; bi_copy(bestXBase, xBase, 2*q)
      obtain ⟨s21, r21, hpc21, hm21, hx5_21, hr21⟩ := step_ld_ex (idx := 2503) (addr := elay.sb + 240) (by decide) hpc20 dec_2503
        (by rw [hregs20.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
      have hx5_21v : s21.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_21.trans hptrs20.heb
      obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_li_nat_ex (idx := 2504) (rd := .x6) (rd_nat := 1) (by decide) hpc21 dec_2504 (by decide) (by decide) (by decide)
      obtain ⟨s23, r23, hpc23, _, hfr23, hr23⟩ := step_sd_ex (idx := 2505) (addr := elay.eb + 40) (by decide) hpc22 dec_2505
        (by rw [(hr22 .x5 (by decide)).trans hx5_21v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) he40w.1 he40w.2.1 he40w.2.2
      have hx5_23 : s23.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr23 .x5).trans ((hr22 .x5 (by decide)).trans hx5_21v)
      have hmem23_20 : MemExcept s20 s23 (fun addr => addr = elay.eb + 40) := fun addr ha hne => by
        rw [hfr23 addr ha hne, rdW_of_mem_eq (hm22.trans hm21)]
      have hptrs23 : EnumPtrs elay a b s23 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs20
        (hmem23_20.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_ld_ex (idx := 2506) (addr := elay.eb + 72) (by decide) hpc23 dec_2506
        (by rw [hx5_23, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he72.1 he72.2.1 he72.2.2 (by decide)
      obtain ⟨s25, r25, hpc25, hm25, hx11_25, hr25⟩ := step_ld_ex (idx := 2507) (addr := elay.eb + 64) (by decide) hpc24 dec_2507
        (by rw [(hr24 .x5 (by decide)).trans hx5_23, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he64.1 he64.2.1 he64.2.2 (by decide)
      obtain ⟨s26, r26, hpc26, hm26, hx12_26, hr26⟩ := step_ld_ex (idx := 2508) (addr := elay.eb + 48) (by decide) hpc25 dec_2508
        (by rw [(hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans hx5_23), show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
        he48.1 he48.2.1 he48.2.2 (by decide)
      obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_slli1_nat_ex (idx := 2509) (by decide) hpc26 dec_2509
        (by rw [hx12_26, rdW_of_mem_eq (hm25.trans hm24), hptrs23.hq]) (by omega) (by decide)
      obtain ⟨s28, r28, hpc28, hm28, hx1_28, hr28⟩ := step_jal_ex (idx := 2510) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc27 dec_2510
        (pc_jal_bwd (idx := 2510) (off := 2087508) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hm28_23 : s28.mem = s23.mem := hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))
      have hregs28 : FPRegs elay.toFPLayout s28 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
          rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr28 reg hne.1).trans ((hr27 reg hne.2.2.2.2.2).trans ((hr26 reg hne.2.2.2.2.2).trans ((hr25 reg hne.2.2.2.2.1).trans
          ((hr24 reg hne.2.2.2.1).trans ((hr23 reg).trans ((hr22 reg hne.2.2.1).trans (hr21 reg hne.2.1)))))))) hregs20
      have hbx_sub := elay.bestXArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)
      have hx_sub := (elay.xArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)).toRead
      obtain ⟨s29, r29, hpc29, hreg29, hmem29, hcp29, _⟩ := run_bi_copy hbx_sub hx_sub
        (Or.inr (Or.inr (by simp [EnumLayout.bestXBase]; omega))) (by omega) (by omega) hpc28 hx1_28
        (by rw [hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hr25 .x10 (by decide), hx10_24, hptrs23.hpbx]; rfl)
        (by rw [hr28 .x11 (by decide), hr27 .x11 (by decide), hr26 .x11 (by decide), hx11_25, rdW_of_mem_eq hm24, hptrs23.hpx]; rfl)
        ((hr28 .x12 (by decide)).trans hx12_27)
      have hregs29 := fpRegs_of_leaf_st hreg29 hregs28
      have hmem29_23 : MemExcept s23 s29 (fun addr => InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (MemExcept.of_mem_eq hm28_23 _).trans ((MemExcept.of_memOnlyIn_range hmem29).mono fun addr h => by unfold InRange at h ⊢; omega)
      have hmem29_s : MemExcept s s29 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (((hmem7_s.mono fun _ h => Or.inl h).trans (hmem20_7.mono fun _ h => Or.inr (Or.inr (Or.inl h)))).trans
          (hmem23_20.mono fun _ h => Or.inr (Or.inl h))).trans (hmem29_23.mono fun _ h => Or.inr (Or.inr (Or.inr h)))
      have hr_p2 := (((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo
        ((GuardedRunsLe.of_exact r18).thenDo ((GuardedRunsLe.of_exact r19).thenDo r20))).thenDo
        ((((((((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
          (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
          (GuardedRunsLe.of_exact r27)).thenDo ((GuardedRunsLe.of_exact r28).thenDo r29))
      refine ⟨s29, (hr_p1.thenDo hr_p2).mono (by unfold cyEn128Leaf; omega) (by unfold cyEn128Leaf; omega),
        hpc29, hregs29, hmem29_s, ?_⟩
      simp only [true_and, himp, ↓reduceIte]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hmem29_23.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
              unfold InRange at h; simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase] at h; omega),
            hmem23_20.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
              simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega),
            hbr20']
      · have hcp_w := rdW_eq_of_getU_eq hcp29
        have heq_t : getS s29 (elay.bestXAddr t) 2 = getS s28 (elay.xAddr t) 2 :=
          getS_eq_of_rdW_eq fun w hw => by
            have h1 := hcp_w (2 * t + w) (by omega)
            simp only [EnumLayout.bestXAddr, EnumLayout.xAddr, show 8 * (2 * t + w) = 16 * t + 8 * w by ring, Nat.mul_zero, Nat.zero_add, Nat.add_assoc] at h1 ⊢
            exact h1
        rw [heq_t, getS_of_mem_eq hm28_23,
            hmem23_20.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by simp [EnumLayout.xAddr, EnumLayout.xBase] at h; omega),
            hmem20_7.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
              unfold InRange at h; simp [EnumLayout.xAddr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase] at h; omega),
            hmem7_s.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
              unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
              rcases h with h|h|h|h <;> omega),
            hx_mem t ht]
    · have hbge : ¬ BitVec.slt (s13.getReg .x10) (s13.getReg .x0) := by
        rw [hcmp_v, if_neg himp, getReg_x0]; split_ifs <;> decide
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bge_ex (idx := 2495) (target := lbl_en128_next) (by decide) hpc13 dec_2495
        (Or.inl ⟨hbge, pc_branch_fwd (idx := 2495) (off := 64) (target := 2511) (by decide) (by decide)⟩)
      have hmem14_s : MemExcept s s14 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (hmem7_s.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq (hm14.trans hm13_7) _)
      refine ⟨s14, (hr_p1.thenDo (GuardedRunsLe.of_exact r14)).mono (by unfold cyEn128Leaf; omega) (by unfold cyEn128Leaf; omega),
        hpc14, FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13, hmem14_s, ?_⟩
      simp only [true_and, himp, ↓reduceIte]
      refine ⟨by rw [getS_of_mem_eq (hm14.trans hm13_7), hbr_7], fun t ht => ?_⟩
      rw [getS_of_mem_eq (hm14.trans hm13_7), hmem7_s.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with h|h|h|h <;> omega)]

/-! ## Section 3: `run_en128_try_exit` (`2352..2365 → 2523`) & `run_en128_try_body` (`2352..2479`) -/

/-- Check `hiArr[r] < xArr[r]` (`2352..2365`) on 2-limb signed `int128` entries! -/
private theorem run_en128_try_cmp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi : Int} {s : State}
    (hr : r < FP_MAX_Q)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi) :
    ∃ sf : State, GuardedRunsLe regions s sf 14 14 ∧
      sf.mem = s.mem ∧
      FPRegs elay.toFPLayout sf ∧
      sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x6 = BitVec.ofNat 64 r ∧
      (hi < xr → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_up)) ∧
      (xr ≤ hi → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try_go)) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have hx_ok := elay.xAddr_ok hr
  have hhi_ok := elay.hiAddr_ok hr
  have hx_w0 := hx_ok.toRead.word (show 0 < 2 by decide)
  have hx_w1 := hx_ok.toRead.word (show 1 < 2 by decide)
  have hhi_w0 := hhi_ok.toRead.word (show 0 < 2 by decide)
  have hhi_w1 := hhi_ok.toRead.word (show 1 < 2 by decide)
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2352) (addr := elay.sb + 240) (by decide) hpc dec_2352
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2353) (addr := elay.eb + 24) (by decide) hpc1 dec_2353
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_slli4_nat_ex (idx := 2354) (by decide) hpc2 dec_2354 hx6_2v (by omega) (by decide)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (idx := 2355) (addr := elay.eb + 64) (by decide) hpc3 dec_2355
    (by rw [hx5_3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2356) (by decide) hpc4 dec_2356
    (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx]) ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_ld_ex (idx := 2357) (addr := elay.eb + 80) (by decide) hpc5 dec_2357
    (by rw [(hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (idx := 2358) (by decide) hpc6 dec_2358
    (by rw [hx11_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hptrs.hphi])
    ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans hx7_3))) (by decide)
  have hx10_7 : s7.getReg .x10 = BitVec.ofNat 64 (elay.xAddr r) := (hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_ld_ex (idx := 2359) (addr := elay.xAddr r + 8) (by decide) hpc7 dec_2359
    (by rw [hx10_7, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hx_w1.1 hx_w1.2.1 hx_w1.2.2 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_ld_ex (idx := 2360) (addr := elay.hiAddr r + 8) (by decide) hpc8 dec_2360
    (by rw [(hr8 .x11 (by decide)).trans hx11_7, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hhi_w1.1 hhi_w1.2.1 hhi_w1.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hregs9 : FPRegs elay.toFPLayout s9 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 reg hne.2.2.2.2.2.2).trans ((hr8 reg hne.2.2.2.2.2.1).trans ((hr7 reg hne.2.2.2.2.1).trans ((hr6 reg hne.2.2.2.2.1).trans
      ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1))))))))) hregs
  have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3)))))
  have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 r :=
    (hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2v))))))
  have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 (elay.xAddr r) := (hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7)
  have hx11_9 : s9.getReg .x11 = BitVec.ofNat 64 (elay.hiAddr r) := (hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)
  have hx28_9 : s9.getReg .x28 = rdW s (elay.xAddr r + 8) := by rw [hr9 .x28 (by decide), hx28_8, rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))]
  have hx29_9 : s9.getReg .x29 = rdW s (elay.hiAddr r + 8) := by rw [hx29_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))]
  have hr_pre := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
  have hlt_iff : hi < xr ↔ BitVec.slt (rdW s (elay.hiAddr r + 8)) (rdW s (elay.xAddr r + 8)) = true ∨
      (rdW s (elay.hiAddr r + 8) = rdW s (elay.xAddr r + 8) ∧ BitVec.ult (rdW s (elay.hiAddr r)) (rdW s (elay.xAddr r)) = true) := by
    rw [← hhi_mem, ← hxr_mem]; exact getS2_lt_iff s (elay.hiAddr r) (elay.xAddr r)
  by_cases hhi_lt : BitVec.slt (rdW s (elay.hiAddr r + 8)) (rdW s (elay.xAddr r + 8)) = true
  · obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2361) (target := lbl_en128_up) (by decide) hpc9 dec_2361
      (Or.inl ⟨by rw [hx29_9, hx28_9]; exact hhi_lt, pc_branch_fwd (idx := 2361) (off := 648) (target := 2523) (by decide) (by decide)⟩)
    have hgt : hi < xr := hlt_iff.mpr (Or.inl hhi_lt)
    exact ⟨s10, (hr_pre.thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega), hm10.trans hm9_s,
      FPRegs.of_sregs (fun reg _ => hr10 reg) hregs9, (hr10 .x5).trans hx5_9, (hr10 .x6).trans hx6_9, fun _ => hpc10, fun h => by omega⟩
  · obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2361) (target := 2362) (by decide) hpc9 dec_2361
      (Or.inr ⟨by rw [hx29_9, hx28_9]; exact hhi_lt, rfl⟩)
    by_cases hxr_lt : BitVec.slt (rdW s (elay.xAddr r + 8)) (rdW s (elay.hiAddr r + 8)) = true
    · obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2362) (target := lbl_en128_try_go) (by decide) hpc10 dec_2362
        (Or.inl ⟨by rw [hr10 .x28, hr10 .x29, hx28_9, hx29_9]; exact hxr_lt, pc_branch_fwd (idx := 2362) (off := 16) (target := 2366) (by decide) (by decide)⟩)
      have hle : xr ≤ hi := by
        have h1 := BitVec.slt_iff_toInt_lt.mp hxr_lt
        have hne : rdW s (elay.hiAddr r + 8) ≠ rdW s (elay.xAddr r + 8) := fun heq => by rw [heq] at h1; omega
        by_contra hnot; rcases hlt_iff.mp (by omega) with h | ⟨h, _⟩
        · exact hhi_lt h
        · exact hne h
      exact ⟨s11, ((hr_pre.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega),
        hm11.trans (hm10.trans hm9_s), FPRegs.of_sregs (fun reg _ => (hr11 reg).trans (hr10 reg)) hregs9,
        (hr11 .x5).trans ((hr10 .x5).trans hx5_9), (hr11 .x6).trans ((hr10 .x6).trans hx6_9), fun h => by omega, fun _ => hpc11⟩
    · have hhi_eq : rdW s (elay.hiAddr r + 8) = rdW s (elay.xAddr r + 8) := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.slt_iff_toInt_lt] at hhi_lt hxr_lt; omega
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2362) (target := 2363) (by decide) hpc10 dec_2362
        (Or.inr ⟨by rw [hr10 .x28, hr10 .x29, hx28_9, hx29_9]; exact hxr_lt, rfl⟩)
      obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := step_ld_ex (idx := 2363) (addr := elay.xAddr r) (by decide) hpc11 dec_2363
        (by rw [(hr11 .x10).trans ((hr10 .x10).trans hx10_9), sext12_zero, BitVec.add_zero]) hx_w0.1 hx_w0.2.1 hx_w0.2.2 (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_ld_ex (idx := 2364) (addr := elay.hiAddr r) (by decide) hpc12 dec_2364
        (by rw [(hr12 .x11 (by decide)).trans ((hr11 .x11).trans ((hr10 .x11).trans hx11_9)), sext12_zero, BitVec.add_zero])
        hhi_w0.1 hhi_w0.2.1 hhi_w0.2.2 (by decide)
      have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9_s)))
      have hx28_13 : s13.getReg .x28 = rdW s (elay.xAddr r) := by rw [hr13 .x28 (by decide), hx28_12, rdW_of_mem_eq (hm11.trans (hm10.trans hm9_s))]
      have hx29_13v : s13.getReg .x29 = rdW s (elay.hiAddr r) := by rw [hx29_13, rdW_of_mem_eq (hm12.trans (hm11.trans (hm10.trans hm9_s)))]
      have hregs13 : FPRegs elay.toFPLayout s13 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr13 reg hne.2).trans ((hr12 reg hne.1).trans ((hr11 reg).trans (hr10 reg)))) hregs9
      have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5).trans ((hr10 .x5).trans hx5_9)))
      have hx6_13 : s13.getReg .x6 = BitVec.ofNat 64 r := (hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6).trans ((hr10 .x6).trans hx6_9)))
      have hr_mid := (((hr_pre.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)
      by_cases hlo_lt : BitVec.ult (rdW s (elay.hiAddr r)) (rdW s (elay.xAddr r)) = true
      · obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bltu_ex (idx := 2365) (target := lbl_en128_up) (by decide) hpc13 dec_2365
          (Or.inl ⟨by rw [hx29_13v, hx28_13]; exact hlo_lt, pc_branch_fwd (idx := 2365) (off := 632) (target := 2523) (by decide) (by decide)⟩)
        have hgt : hi < xr := hlt_iff.mpr (Or.inr ⟨hhi_eq, hlo_lt⟩)
        exact ⟨s14, (hr_mid.thenDo (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega), hm14.trans hm13_s,
          FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13, (hr14 .x5).trans hx5_13, (hr14 .x6).trans hx6_13, fun _ => hpc14, fun h => by omega⟩
      · obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bltu_ex (idx := 2365) (target := lbl_en128_try_go) (by decide) hpc13 dec_2365
          (Or.inr ⟨by rw [hx29_13v, hx28_13]; exact Bool.eq_false_iff.mpr hlo_lt, rfl⟩)
        have hle : xr ≤ hi := by
          by_contra hnot; rcases hlt_iff.mp (by omega) with h | ⟨_, h⟩
          · exact hhi_lt h
          · exact hlo_lt h
        exact ⟨s14, (hr_mid.thenDo (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega), hm14.trans hm13_s,
          FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13, (hr14 .x5).trans hx5_13, (hr14 .x6).trans hx6_13, fun h => by omega, fun _ => hpc14⟩

theorem run_en128_try_exit {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi : Int} {s : State}
    (hr : r < FP_MAX_Q) (hgt : hi < xr)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi) :
    ∃ sf : State, GuardedRunsLe regions s sf 14 14 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_up) ∧
      FPRegs elay.toFPLayout sf ∧
      sf.mem = s.mem := by
  obtain ⟨sf, rf, hmf, hregsf, _, _, hlt, _⟩ := run_en128_try_cmp elay hr hpc hregs hptrs hcur hxr_mem hhi_mem
  exact ⟨sf, rf, hlt hgt, hregsf, hmf⟩

/-- Part 1 of `en128_try` body (`2352..2394 → 2395`): computes `slot 14 = sj + xr * 2^P`. -/
private theorem run_en128_try_u {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hle : xr ≤ hi)
    (hbnd : Try128ArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (75 + (3 + 8 * FP_L_W) + (7 + 9 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)))
        (75 + (3 + 8 * FP_L_W) + (7 + 9 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2395) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 14) FP_L_W = fpU128 sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have htse_hi_ok : BufOk regions (elay.slot 14 + 512) 30 true := by
    have h := htse_ok.sub (off := 64) (n := 30) (by decide); simpa [show 8 * 64 = 512 by decide] using h
  have htsf_hi_ok : BufOk regions (elay.slot 15) 30 true := htsf_ok.sub (off := 0) (n := 30) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hx_ok := elay.xAddr_ok (r := r) (by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  obtain ⟨s0, r0, hm0, hregs0, hx5_0, hx6_0, _, hgo⟩ := run_en128_try_cmp elay (by omega) hpc hregs hptrs hcur hxr_mem hhi_mem
  have hpc0 := hgo hle
  -- 2366..2373: bi_copy(slot 14, sjAddr r, FP_L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_mul_nat_ex (idx := 2366) (by decide) hpc0 dec_2366 hx6_0 hregs0.hx18 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 2367) (addr := elay.eb + 120) (by decide) hpc1 dec_2367
    (by rw [(hr1 .x5 (by decide)).trans hx5_0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)]) he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_add_nat_ex (idx := 2368) (by decide) hpc2 dec_2368
    (by rw [hx11_2, rdW_of_mem_eq (hm1.trans hm0), hptrs.hpsj]) ((hr2 .x7 (by decide)).trans hx7_1) (by decide)
  have hregs3 : FPRegs elay.toFPLayout s3 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x7 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 reg hne.2).trans ((hr2 reg hne.2).trans (hr1 reg hne.1))) hregs0
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2369) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc3 hregs3.hx18 hregs3.hx22 dec_2369 dec_2370 dec_2371
  obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (idx := 2372) (rd := .x12) (off := 0) (by decide) hpc4 dec_2372
    ((hr4 .x9 (by decide)).trans hregs3.hx9) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_5
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 2373) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc5 dec_2373
    (pc_jal_bwd (idx := 2373) (off := 2088056) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.1).trans ((hr5 reg hne.2.2).trans (hr4 reg hne.2.1))) hregs3
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, _, hsj7⟩ := run_bi_copy htse_ok hsj_ok.toRead
    (Or.inr (Or.inl (by simp [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4))
    (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_3]; rfl)
    ((hr6 .x12 (by decide)).trans hx12_5)
  have htse_7 : getS s7 (elay.slot 14) FP_L_W = sj := by rw [hsj7, getS_of_mem_eq hm6_s, hsj_mem]
  have hregs7 := fpRegs_of_leaf_st hreg7 hregs6
  have hmem7_s : MemExcept s s7 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun addr h =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
        by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩)))
  have hptrs7 : EnumPtrs elay a b s7 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem7_s.mono fun _ h => Or.inl h)
  have hcur7 : rdW s7 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem7_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  -- 2374..2384: bi_sext(slot 15, xAddr r, 2, 30)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_ld_ex (idx := 2374) (addr := elay.sb + 240) (by decide) hpc7 dec_2374
    (by rw [hregs7.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_8v : s8.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_8.trans hptrs7.heb
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_ld_ex (idx := 2375) (addr := elay.eb + 24) (by decide) hpc8 dec_2375
    (by rw [hx5_8v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_slli4_nat_ex (idx := 2376) (by decide) hpc9 dec_2376
    (by rw [hx6_9, rdW_of_mem_eq hm8, hcur7]) (by omega) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (idx := 2377) (addr := elay.eb + 64) (by decide) hpc10 dec_2377
    (by rw [(hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans hx5_8v), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 2378) (by decide) hpc11 dec_2378
    (by rw [hx11_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8)), hptrs7.hpx]) ((hr11 .x7 (by decide)).trans hx7_10) (by decide)
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg hne.2.2.2).trans ((hr11 reg hne.2.2.2).trans ((hr10 reg hne.2.2.1).trans ((hr9 reg hne.2.1).trans (hr8 reg hne.1))))) hregs7
  obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2379) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc12 hregs12.hx18 hregs12.hx22 dec_2379 dec_2380 dec_2381
  obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 2382) (rd := .x12) (rd_nat := 2) (by decide) hpc13 dec_2382 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_li_nat_ex (idx := 2383) (rd := .x13) (rd_nat := 30) (by decide) hpc14 dec_2383 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (idx := 2384) (target := lbl_bi_sext) (rd := .x1) (by decide) hpc15 dec_2384
    (pc_jal_bwd (idx := 2384) (off := 2090708) (target := 773) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm16_7 : s16.mem = s7.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))))))
  have hregs16 : FPRegs elay.toFPLayout s16 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr16 reg hne.1).trans ((hr15 reg hne.2.2.2).trans ((hr14 reg hne.2.2.1).trans (hr13 reg hne.2.1)))) hregs12
  obtain ⟨s17, r17, hpc17, hreg17, hmem17, _, hsext17, _⟩ := run_bi_sext htsf_hi_ok hx_ok.toRead
    (Or.inr (Or.inl (by simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.slot, FP_L_W] at hge_eb ⊢; omega)))
    (by decide) (by decide) (by decide) (by decide) (by omega) hpc16 hx1_16
    ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13)))
    (by rw [hr16 .x11 (by decide), hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12]; rfl)
    ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans hx12_14))
    ((hr16 .x13 (by decide)).trans hx13_15)
  have hxr_7 : getS s7 (elay.xAddr r) 2 = xr :=
    (hmem7_s.getS_eq hx_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega)).trans hxr_mem
  have htsf_17 : getS s17 (elay.slot 15) 30 = xr := by rw [hsext17 (by decide), getS_of_mem_eq hm16_7, hxr_7]
  have hregs17 := fpRegs_of_leaf_st hreg17 hregs16
  have hmem17_7 : MemExcept s7 s17 (fun addr => InRange addr (elay.slot 15) (elay.slot 15 + 8 * 30)) :=
    (MemExcept.of_mem_eq hm16_7 _).trans (MemExcept.of_memOnlyIn_range hmem17)
  -- 2385..2394: bi_add(slot 14 + 512, slot 14 + 512, slot 15, 30)
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2385) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc17 hregs17.hx18 hregs17.hx22 dec_2385 dec_2386 dec_2387
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_addi_nat_ex (idx := 2388) (rd := .x10) (off := 512) (by decide) hpc18 dec_2388 hx10_18 (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 2389) (rd := .x11) (off := 0) (by decide) hpc19 dec_2389 hx10_19 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_20
  have hregs20 : FPRegs elay.toFPLayout s20 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr20 reg hne.2).trans ((hr19 reg hne.1).trans (hr18 reg hne.1))) hregs17
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2390) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20 hregs20.hx18 hregs20.hx22 dec_2390 dec_2391 dec_2392
  obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_li_nat_ex (idx := 2393) (rd := .x13) (rd_nat := 30) (by decide) hpc21 dec_2393 (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (idx := 2394) (target := lbl_bi_add) (rd := .x1) (by decide) hpc22 dec_2394
    (pc_jal_bwd (idx := 2394) (off := 2088108) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm23_17 : s23.mem = s17.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18))))
  have hregs23 : FPRegs elay.toFPLayout s23 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr23 reg hne.1).trans ((hr22 reg hne.2.2).trans (hr21 reg hne.2.1))) hregs20
  obtain ⟨s24, r24, hpc24, hreg24, hmem24, hadd24⟩ := run_bi_add htse_hi_ok htse_hi_ok.toRead htsf_hi_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inl (by simp only [FPLayout.slot, FP_L_W]; omega))) (by decide) (by omega) hpc23 hx1_23
    ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
    ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20)))
    ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
    ((hr23 .x13 (by decide)).trans hx13_22)
  have htse_23 : getS s23 (elay.slot 14) FP_L_W = sj := by
    rw [getS_of_mem_eq hm23_17, hmem17_7.getS_eq htse_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot] at h; omega), htse_7]
  have htse_24 : getS s24 (elay.slot 14) FP_L_W = fpU128 sj xr := by
    have h1 := getS_add_high_limbs (s := s23) (s' := s24) (ptr := elay.slot 14) (pb := elay.slot 15)
      (P_words := FP_P_WORDS) (L := FP_L_W) (by decide)
      (fun j hj => hmem24 _ (by have hlt := htse_ok.lt_pow64; unfold FP_P_WORDS at hj; unfold FP_L_W at hlt; omega) (Or.inl (by unfold FP_P_WORDS at hj; omega)))
      (by simpa [show 8 * FP_P_WORDS = 512 by decide, show FP_L_W - FP_P_WORDS = 30 by decide] using hadd24)
      (by rw [htse_23, getS_of_mem_eq hm23_17, show FP_L_W - FP_P_WORDS = 30 by decide, htsf_17]; exact (abs_lt.mp hbnd.hu_bnd).1.le)
      (by rw [htse_23, getS_of_mem_eq hm23_17, show FP_L_W - FP_P_WORDS = 30 by decide, htsf_17]; exact (abs_lt.mp hbnd.hu_bnd).2)
    rw [h1, htse_23, getS_of_mem_eq hm23_17, show FP_L_W - FP_P_WORDS = 30 by decide, htsf_17]; rfl
  have hregs24 := fpRegs_of_leaf_st hreg24 hregs23
  have hmem24_s : MemExcept s s24 (EnumScratchMod elay) :=
    (hmem7_s.trans (hmem17_7.mono fun addr h => Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
      by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))).trans
      ((MemExcept.of_mem_eq hm23_17 _).trans ((MemExcept.of_memOnlyIn_range hmem24).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
          by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩))))
  have hr_p1 := ((((r0.thenDo (GuardedRunsLe.of_exact r1)).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (((r4.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7))
  have hr_p2 := (((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13).thenDo
    (((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo ((GuardedRunsLe.of_exact r16).thenDo r17)))
  have hr_p3 := (((((r18.thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo
    (GuardedRunsLe.of_exact r22)).thenDo ((GuardedRunsLe.of_exact r23).thenDo r24))
  exact ⟨s24, ((hr_p1.thenDo hr_p2).thenDo hr_p3).mono (by unfold FP_L_W FP_P_WORDS; omega) (by unfold FP_L_W FP_P_WORDS; omega), hpc24, hregs24, hmem24_s, htse_24⟩

/-- Part 2 of `en128_try` body (`2352..2446 → 2447`): computes `remArr[r] = rem - fpTerm FP_P D_r sj xr`. -/
private theorem run_en128_try_rem {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hle : xr ≤ hi)
    (hDr_pos : 0 < D_r) (hbnd : Try128ArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128TryFail - (14 + 10 * FP_L_W + 15)) (cyEn128TryFail - (14 + 10 * FP_L_W + 15)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2447) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have ht16_2ok : BufOk regions (elay.slot 16) (2 * FP_L_W) true := elay.slot_ok (idx := 16) (w := 2) (by decide)
  have ht16_sh : BufOk regions (elay.slot 16 + 512) FP_L_W false := by
    have h := (ht16_2ok.sub (off := 64) (n := FP_L_W) (by decide)).toRead; simpa [show 8 * 64 = 512 by decide] using h
  have hsa9_ok : BufOk regions (elay.tb + 9 * (8 * FP_L_W)) FP_L_W true := by
    simpa [FPLayout.slot] using elay.slot_ok (idx := 9) (w := 1) (by decide)
  have hsb10_ok : BufOk regions (elay.tb + 10 * (8 * FP_L_W)) FP_L_W true := by
    simpa [FPLayout.slot] using elay.slot_ok (idx := 10) (w := 1) (by decide)
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have hremr1_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr (a + r) := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, htse1⟩ := run_en128_try_u elay hrq hq_le hle hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem
  -- 2395..2403: bi_mul_s(slot 16, slot 14, slot 14, FP_L_W)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2395) (slot := 16) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc1 hregs1.hx18 hregs1.hx22 dec_2395 dec_2396 dec_2397
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2398) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc2
    ((hr2 .x18 (by decide)).trans hregs1.hx18) ((hr2 .x22 (by decide)).trans hregs1.hx22) dec_2398 dec_2399 dec_2400
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_addi_nat_ex (idx := 2401) (rd := .x12) (off := 0) (by decide) hpc3 dec_2401 hx11_3 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_4
  obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 2402) (rd := .x13) (off := 0) (by decide) hpc4 dec_2402
    ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hregs1.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_5
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 2403) (target := lbl_bi_mul_s) (rd := .x1) (by decide) hpc5 dec_2403
    (pc_jal_bwd (idx := 2403) (off := 2088616) (target := 269) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm6_1 : s6.mem = s1.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.1).trans ((hr5 reg hne.2.2.2.2).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans (hr2 reg hne.2.1))))) hregs1
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, hmul7⟩ := run_bi_mul_s ht16_2ok htse_ok.toRead htse_ok.toRead hsa9_ok hsb10_ok elay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
    ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)))
    ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))
    ((hr6 .x13 (by decide)).trans hx13_5) hregs6.hx18 hregs6.hx21 hregs6.hx22
  have hregs7 := FPRegs.of_sregs (fun reg hmem => hreg7 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])) hregs6
  have ht16_7 : getS s7 (elay.slot 16) (2 * FP_L_W) = fpU128 sj xr * fpU128 sj xr := by
    rw [hmul7, getS_of_mem_eq hm6_1, htse1]
  -- 2404..2412: bi_copy(slot 15, slot 16 + 512, FP_L_W) -> slot 15 = u2
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2404) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2404 dec_2405 dec_2406
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2407) (slot := 16) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc8
    ((hr8 .x18 (by decide)).trans hregs7.hx18) ((hr8 .x22 (by decide)).trans hregs7.hx22) dec_2407 dec_2408 dec_2409
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (idx := 2410) (rd := .x11) (off := 512) (by decide) hpc9 dec_2410 hx11_9 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_addi_nat_ex (idx := 2411) (rd := .x12) (off := 0) (by decide) hpc10 dec_2411
    ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_11
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2412) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc11 dec_2412
    (pc_jal_bwd (idx := 2412) (off := 2087900) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg hne.1).trans ((hr11 reg hne.2.2.2).trans ((hr10 reg hne.2.2.1).trans ((hr9 reg hne.2.2.1).trans (hr8 reg hne.2.1))))) hregs7
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hcp13, _⟩ := run_bi_copy htsf_ok ht16_sh
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc12 hx1_12
    ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))
    ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))
    ((hr12 .x12 (by decide)).trans hx12_11)
  have hu2_nn : 0 ≤ fpU2128 sj xr := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have htsf_13 : getS s13 (elay.slot 15) FP_L_W = fpU2128 sj xr := by
    have h1 := getS_slice_ediv (s := s12) (s' := s13) (dst := elay.slot 15) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) (by decide) (by decide)
      (by intro j hj; simpa [show 8 * FP_P_WORDS = 512 by decide] using rdW_eq_of_getU_eq hcp13 j hj)
      (by rw [getS_of_mem_eq hm12_7, ht16_7]; exact le_trans (neg_nonpos.mpr (by positivity)) hu2_nn)
      (by rw [getS_of_mem_eq hm12_7, ht16_7]; exact hbnd.hu2_bnd)
    rw [h1, getS_of_mem_eq hm12_7, ht16_7]; rfl
  have hregs13 := fpRegs_of_leaf_st hreg13 hregs12
  have hmem13_s : MemExcept s s13 (EnumScratchMod elay) :=
    (hmem1.trans ((MemExcept.of_mem_eq hm6_1 _).trans (hmem7.mono fun _ h => mulsMod128_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm12_7 _).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
          by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩))))
  have hptrs13 : EnumPtrs elay a b s13 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem13_s.mono fun _ h => Or.inl h)
  have hcur13 : rdW s13 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem13_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hDr_13 : getS s13 (elay.dAddr (a + r)) FP_L_W = D_r :=
    (hmem13_s.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_d; rcases h with h|h|h|h <;> omega)).trans hDr_mem
  -- 2413..2426: bi_mul_s(slot 16, slot 15, dAddr (a+r), FP_L_W)
  obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (idx := 2413) (addr := elay.sb + 240) (by decide) hpc13 dec_2413
    (by rw [hregs13.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_14v : s14.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_14.trans hptrs13.heb
  obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_ld_ex (idx := 2414) (addr := elay.eb + 24) (by decide) hpc14 dec_2414
    (by rw [hx5_14v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 2415) (addr := elay.eb + 8) (by decide) hpc15 dec_2415
    (by rw [(hr15 .x5 (by decide)).trans hx5_14v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_add_nat_ex (idx := 2416) (by decide) hpc16 dec_2416
    (by rw [hx7_16, rdW_of_mem_eq (hm15.trans hm14), hptrs13.ha]) ((hr16 .x6 (by decide)).trans (by rw [hx6_15, rdW_of_mem_eq hm14, hcur13])) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_mul_nat_ex (idx := 2417) (by decide) hpc17 dec_2417 hx12_17
    ((hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans hregs13.hx18)))) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_add_nat_ex (idx := 2418) (by decide) hpc18 dec_2418
    ((hr18 .x23 (by decide)).trans ((hr17 .x23 (by decide)).trans ((hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)))))
    hx12_18 (by decide)
  have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr19 reg hne.2.2.2).trans ((hr18 reg hne.2.2.2).trans ((hr17 reg hne.2.2.2).trans ((hr16 reg hne.2.2.1).trans ((hr15 reg hne.2.1).trans (hr14 reg hne.1)))))) hregs13
  obtain ⟨s20, r20, hpc20, hm20, hx10_20, hr20⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2419) (slot := 16) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc19 hregs19.hx18 hregs19.hx22 dec_2419 dec_2420 dec_2421
  obtain ⟨s21, r21, hpc21, hm21, hx11_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2422) (slot := 15) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20
    ((hr20 .x18 (by decide)).trans hregs19.hx18) ((hr20 .x22 (by decide)).trans hregs19.hx22) dec_2422 dec_2423 dec_2424
  obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_addi_nat_ex (idx := 2425) (rd := .x13) (off := 0) (by decide) hpc21 dec_2425
    ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans hregs19.hx9)) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_22
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (idx := 2426) (target := lbl_bi_mul_s) (rd := .x1) (by decide) hpc22 dec_2426
    (pc_jal_bwd (idx := 2426) (off := 2088524) (target := 269) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm23_13 : s23.mem = s13.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14))))))))
  have hregs23 : FPRegs elay.toFPLayout s23 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr23 reg hne.1).trans ((hr22 reg hne.2.2.2).trans ((hr21 reg hne.2.2.1).trans (hr20 reg hne.2.1)))) hregs19
  obtain ⟨s24, r24, hpc24, hreg24, hmem24, hmul24⟩ := run_bi_mul_s ht16_2ok htsf_ok.toRead hd_ok.toRead hsa9_ok hsb10_ok elay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at hge_d ⊢; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at hge_d ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at hge_d ⊢; omega))
    hpc23 hx1_23
    ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans hx10_20)))
    ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans hx11_21))
    (by rw [hr23 .x12 (by decide), hr22 .x12 (by decide), hr21 .x12 (by decide), hr20 .x12 (by decide), hx12_19]; rfl)
    ((hr23 .x13 (by decide)).trans hx13_22) hregs23.hx18 hregs23.hx21 hregs23.hx22
  have hregs24 := FPRegs.of_sregs (fun reg hmem => hreg24 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])) hregs23
  have ht16_24 : getS s24 (elay.slot 16) (2 * FP_L_W) = fpU2128 sj xr * D_r := by
    rw [hmul24, getS_of_mem_eq hm23_13, htsf_13, getS_of_mem_eq hm23_13, hDr_13]
  -- 2427..2435: bi_copy(slot 15, slot 16 + 512, FP_L_W) -> slot 15 = fpTerm
  obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2427) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc24 hregs24.hx18 hregs24.hx22 dec_2427 dec_2428 dec_2429
  obtain ⟨s26, r26, hpc26, hm26, hx11_26, hr26⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2430) (slot := 16) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc25
    ((hr25 .x18 (by decide)).trans hregs24.hx18) ((hr25 .x22 (by decide)).trans hregs24.hx22) dec_2430 dec_2431 dec_2432
  obtain ⟨s27, r27, hpc27, hm27, hx11_27, hr27⟩ := step_addi_nat_ex (idx := 2433) (rd := .x11) (off := 512) (by decide) hpc26 dec_2433 hx11_26 (by decide) (by decide) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx12_28, hr28⟩ := step_addi_nat_ex (idx := 2434) (rd := .x12) (off := 0) (by decide) hpc27 dec_2434
    ((hr27 .x9 (by decide)).trans ((hr26 .x9 (by decide)).trans ((hr25 .x9 (by decide)).trans hregs24.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_28
  obtain ⟨s29, r29, hpc29, hm29, hx1_29, hr29⟩ := step_jal_ex (idx := 2435) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc28 dec_2435
    (pc_jal_bwd (idx := 2435) (off := 2087808) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm29_24 : s29.mem = s24.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))
  have hregs29 : FPRegs elay.toFPLayout s29 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr29 reg hne.1).trans ((hr28 reg hne.2.2.2).trans ((hr27 reg hne.2.2.1).trans ((hr26 reg hne.2.2.1).trans (hr25 reg hne.2.1))))) hregs24
  obtain ⟨s30, r30, hpc30, hreg30, hmem30, hcp30, _⟩ := run_bi_copy htsf_ok ht16_sh
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc29 hx1_29
    ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans ((hr26 .x10 (by decide)).trans hx10_25))))
    ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans hx11_27))
    ((hr29 .x12 (by decide)).trans hx12_28)
  have hterm_nn : 0 ≤ fpTerm FP_P D_r sj xr := fpTerm_nonneg hDr_pos
  have htsf_30 : getS s30 (elay.slot 15) FP_L_W = fpTerm FP_P D_r sj xr := by
    have h1 := getS_slice_ediv (s := s29) (s' := s30) (dst := elay.slot 15) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) (by decide) (by decide)
      (by intro j hj; simpa [show 8 * FP_P_WORDS = 512 by decide] using rdW_eq_of_getU_eq hcp30 j hj)
      (by rw [getS_of_mem_eq hm29_24, ht16_24]; exact le_trans (neg_nonpos.mpr (by positivity)) hterm_nn)
      (by rw [getS_of_mem_eq hm29_24, ht16_24]; exact hbnd.hterm_bnd)
    rw [h1, getS_of_mem_eq hm29_24, ht16_24]; rfl
  have hregs30 := fpRegs_of_leaf_st hreg30 hregs29
  have hmem30_s : MemExcept s s30 (EnumScratchMod elay) :=
    (hmem13_s.trans ((MemExcept.of_mem_eq hm23_13 _).trans (hmem24.mono fun _ h => mulsMod128_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm29_24 _).trans ((MemExcept.of_memOnlyIn_range hmem30).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
          by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩))))
  have hptrs30 : EnumPtrs elay a b s30 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem30_s.mono fun _ h => Or.inl h)
  have hcur30 : rdW s30 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem30_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hrem_30 : getS s30 (elay.remAddr (r + 1)) FP_L_W = rem :=
    (hmem30_s.getS_eq hremr1_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega)).trans hrem_mem
  -- 2436..2446: bi_sub(remAddr r, remAddr (r+1), slot 15, FP_L_W)
  obtain ⟨s31, r31, hpc31, hm31, hx5_31, hr31⟩ := step_ld_ex (idx := 2436) (addr := elay.sb + 240) (by decide) hpc30 dec_2436
    (by rw [hregs30.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_31v : s31.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_31.trans hptrs30.heb
  obtain ⟨s32, r32, hpc32, hm32, hx6_32, hr32⟩ := step_ld_ex (idx := 2437) (addr := elay.eb + 24) (by decide) hpc31 dec_2437
    (by rw [hx5_31v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s33, r33, hpc33, hm33, hx7_33, hr33⟩ := step_mul_nat_ex (idx := 2438) (by decide) hpc32 dec_2438
    (by rw [hx6_32, rdW_of_mem_eq hm31, hcur30]) ((hr32 .x18 (by decide)).trans ((hr31 .x18 (by decide)).trans hregs30.hx18)) (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_ld_ex (idx := 2439) (addr := elay.eb + 96) (by decide) hpc33 dec_2439
    (by rw [(hr33 .x5 (by decide)).trans ((hr32 .x5 (by decide)).trans hx5_31v), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s35, r35, hpc35, hm35, hx10_35, hr35⟩ := step_add_nat_ex (idx := 2440) (by decide) hpc34 dec_2440
    (by rw [hx10_34, rdW_of_mem_eq (hm33.trans (hm32.trans hm31)), hptrs30.hprem]) ((hr34 .x7 (by decide)).trans hx7_33) (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx11_36, hr36⟩ := step_add_nat_ex (idx := 2441) (by decide) hpc35 dec_2441 hx10_35
    ((hr35 .x18 (by decide)).trans ((hr34 .x18 (by decide)).trans ((hr33 .x18 (by decide)).trans ((hr32 .x18 (by decide)).trans ((hr31 .x18 (by decide)).trans hregs30.hx18))))) (by decide)
  have hregs36 : FPRegs elay.toFPLayout s36 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr36 reg hne.2.2.2.2).trans ((hr35 reg hne.2.2.2.1).trans ((hr34 reg hne.2.2.2.1).trans ((hr33 reg hne.2.2.1).trans ((hr32 reg hne.2.1).trans (hr31 reg hne.1)))))) hregs30
  obtain ⟨s37, r37, hpc37, hm37, hx12_37, hr37⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2442) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc36 hregs36.hx18 hregs36.hx22 dec_2442 dec_2443 dec_2444
  obtain ⟨s38, r38, hpc38, hm38, hx13_38, hr38⟩ := step_addi_nat_ex (idx := 2445) (rd := .x13) (off := 0) (by decide) hpc37 dec_2445
    ((hr37 .x9 (by decide)).trans hregs36.hx9) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_38
  obtain ⟨s39, r39, hpc39, hm39, hx1_39, hr39⟩ := step_jal_ex (idx := 2446) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc38 dec_2446
    (pc_jal_bwd (idx := 2446) (off := 2087972) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm39_30 : s39.mem = s30.mem := hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans (hm32.trans hm31)))))))
  have hregs39 : FPRegs elay.toFPLayout s39 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr39 reg hne.1).trans ((hr38 reg hne.2.2).trans (hr37 reg hne.2.1))) hregs36
  have hremr1_eq : elay.remAddr r + 8 * FP_L_W = elay.remAddr (r + 1) := by
    simp only [EnumLayout.remAddr]; rw [Nat.add_mul, Nat.one_mul]; ring
  obtain ⟨s40, r40, hpc40, hreg40, hmem40, hsub40⟩ := run_bi_sub hremr_ok hremr1_ok.toRead htsf_ok.toRead
    (Or.inr (Or.inl (by rw [hremr1_eq])))
    (Or.inr (Or.inr (by simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc39 hx1_39
    (by rw [hr39 .x10 (by decide), hr38 .x10 (by decide), hr37 .x10 (by decide), hr36 .x10 (by decide), hx10_35]; rfl)
    (by rw [hr39 .x11 (by decide), hr38 .x11 (by decide), hr37 .x11 (by decide), hx11_36, ← hremr1_eq]; rfl)
    ((hr39 .x12 (by decide)).trans ((hr38 .x12 (by decide)).trans hx12_37))
    ((hr39 .x13 (by decide)).trans hx13_38)
  have hremr_40 : getS s40 (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
    have h1 := getS_sub_of_mod (by decide) hsub40
      (by rw [getS_of_mem_eq hm39_30, hrem_30, getS_of_mem_eq hm39_30, htsf_30]; exact hbnd.hrem_lo)
      (by rw [getS_of_mem_eq hm39_30, hrem_30, getS_of_mem_eq hm39_30, htsf_30]; exact hbnd.hrem_hi)
    rw [h1, getS_of_mem_eq hm39_30, hrem_30, getS_of_mem_eq hm39_30, htsf_30]
  have hregs40 := fpRegs_of_leaf_st hreg40 hregs39
  have hmem40_s : MemExcept s s40 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) :=
    (hmem30_s.mono fun _ h => Or.inl h).trans ((MemExcept.of_mem_eq hm39_30 _).trans ((MemExcept.of_memOnlyIn_range hmem40).mono fun _ h => Or.inr h))
  have hr_a := ((((r2.thenDo r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo ((GuardedRunsLe.of_exact r6).thenDo r7)).thenDo
    ((((r8.thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo ((GuardedRunsLe.of_exact r12).thenDo r13))
  have hr_b := (((((((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo r20).thenDo r21).thenDo
    ((GuardedRunsLe.of_exact r22).thenDo ((GuardedRunsLe.of_exact r23).thenDo r24))).thenDo
    ((((r25.thenDo r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo ((GuardedRunsLe.of_exact r29).thenDo r30))
  have hr_c := (((((((GuardedRunsLe.of_exact r31).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
    (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo (GuardedRunsLe.of_exact r36)).thenDo r37).thenDo
    ((GuardedRunsLe.of_exact r38).thenDo ((GuardedRunsLe.of_exact r39).thenDo r40))
  exact ⟨s40, (((r1.thenDo hr_a).thenDo hr_b).thenDo hr_c).mono (by unfold cyEn128TryFail; omega) (by unfold cyEn128TryFail; omega),
    hpc40, hregs40, hmem40_s, hremr_40⟩

/-- Part 3 of `en128_try` body (`2447..2479`): compares `remArr[r]` against `1` and dispatches. -/
private theorem run_en128_try_dispatch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool} {xr rem' : Int} {s1 : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hpc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2447))
    (hregs1 : FPRegs elay.toFPLayout s1)
    (hptrs1 : EnumPtrs elay a b s1)
    (hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone1 : getS s1 (elay.slot 20) FP_L_W = 1)
    (hxr1 : getS s1 (elay.xAddr r) 2 = xr)
    (hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem1 : getS s1 (elay.remAddr r) FP_L_W = rem') :
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 15) (14 + 10 * FP_L_W + 15) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
        sf.mem = s1.mem) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_leaf) ∧
        sf.mem = s1.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
        MemExcept s1 sf (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro nz'
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he88 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hx_ok := elay.xAddr_ok (r := r) (by omega)
  have hx_w0 := hx_ok.toRead.word (show 0 < 2 by decide)
  have hx_w1 := hx_ok.toRead.word (show 1 < 2 by decide)
  have hnzr_ok := elay.nzArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W false := (elay.slot_ok (idx := 20) (w := 1) (by decide)).toRead
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  -- 2447..2456: bi_cmp_s(remAddr r, slot 20, FP_L_W)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (idx := 2447) (addr := elay.sb + 240) (by decide) hpc1 dec_2447
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 2448) (addr := elay.eb + 24) (by decide) hpc2 dec_2448
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24r.1 he24r.2.1 he24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 2449) (by decide) hpc3 dec_2449
    (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1]) ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (idx := 2450) (addr := elay.eb + 96) (by decide) hpc4 dec_2450
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (idx := 2451) (by decide) hpc5 dec_2451
    (by rw [hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hprem]) ((hr5 .x7 (by decide)).trans hx7_4) (by decide)
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.2.2.2).trans ((hr5 reg hne.2.2.2).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg hne.2.1).trans (hr2 reg hne.1))))) hregs1
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2452) (slot := 20) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc6 hregs6.hx18 hregs6.hx22 dec_2452 dec_2453 dec_2454
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (idx := 2455) (rd := .x12) (off := 0) (by decide) hpc7 dec_2455
    ((hr7 .x9 (by decide)).trans hregs6.hx9) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_8
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2456) (target := lbl_bi_cmp_s) (rd := .x1) (by decide) hpc8 dec_2456
    (pc_jal_bwd (idx := 2456) (off := 2088052) (target := 181) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm9_1 : s9.mem = s1.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))))
  obtain ⟨s10, r10, hpc10, hm10, hreg10, hcmp10⟩ := run_bi_cmp_s hremr_ok.toRead htone_ok (by decide) (by decide) (by omega) hpc9 hx1_9
    (by rw [hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6]; rfl)
    ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7))
    ((hr9 .x12 (by decide)).trans hx12_8)
  have hm10_1 : s10.mem = s1.mem := hm10.trans hm9_1
  have hregs10 : FPRegs elay.toFPLayout s10 := FPRegs.of_sregs (fun reg hmem => by
    have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
    have hne : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hreg10 reg hleaf.1 hleaf.2).trans ((hr9 reg hne.1).trans ((hr8 reg hne.2.2).trans (hr7 reg hne.2.1)))) hregs6
  have hcmp_v : s10.getReg .x10 = (if rem' < 1 then BitVec.ofInt 64 (-1) else if 1 < rem' then 1#64 else 0#64) := by
    rw [hcmp10, getS_of_mem_eq hm9_1, hrem1, getS_of_mem_eq hm9_1, htone1]
  have hr_to10 : GuardedRunsLe regions s1 s10 (14 + 10 * FP_L_W + 14) (14 + 10 * FP_L_W + 14) :=
    ((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      ((GuardedRunsLe.of_exact r9).thenDo r10)).mono (by omega) (by omega)
  by_cases hlt1 : rem' < 1
  · have hslt : BitVec.slt (s10.getReg .x10) (s10.getReg .x0) = true := by rw [hcmp_v, if_pos hlt1, getReg_x0]; decide
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2457) (target := lbl_en128_next) (by decide) hpc10 dec_2457
      (Or.inl ⟨hslt, pc_branch_fwd (idx := 2457) (off := 216) (target := 2511) (by decide) (by decide)⟩)
    exact ⟨s11, FPRegs.of_sregs (fun reg _ => hr11 reg) hregs10, by rw [getS_of_mem_eq (hm11.trans hm10_1), hrem1],
      fun _ => ⟨(hr_to10.thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega), hpc11, hm11.trans hm10_1⟩,
      fun h => (not_le_of_gt hlt1 h.1).elim, fun h => (not_le_of_gt hlt1 h.1).elim⟩
  · have hnslt : ¬ BitVec.slt (s10.getReg .x10) (s10.getReg .x0) := by
      rw [hcmp_v, if_neg hlt1, getReg_x0]; split_ifs <;> decide
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2457) (target := 2458) (by decide) hpc10 dec_2457 (Or.inr ⟨hnslt, rfl⟩)
    have hm11_1 : s11.mem = s1.mem := hm11.trans hm10_1
    -- 2458..2471: compute new_nz in x28
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_ld_ex (idx := 2458) (addr := elay.sb + 240) (by decide) hpc11 dec_2458
      (by rw [(hr11 .x21).trans hregs10.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_12v : s12.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_12, rdW_of_mem_eq hm11_1, hptrs1.heb]
    obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_ld_ex (idx := 2459) (addr := elay.eb + 24) (by decide) hpc12 dec_2459
      (by rw [hx5_12v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24r.1 he24r.2.1 he24r.2.2 (by decide)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_13, rdW_of_mem_eq (hm12.trans hm11_1), hcur1]
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_slli3_nat_ex (idx := 2460) (by decide) hpc13 dec_2460 hx6_13v (by omega) (by decide)
    have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12v)
    obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 2461) (addr := elay.eb + 88) (by decide) hpc14 dec_2461
      (by rw [hx5_14, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he88.1 he88.2.1 he88.2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := step_add_nat_ex (idx := 2462) (by decide) hpc15 dec_2462
      (by rw [hx28_15, rdW_of_mem_eq (hm14.trans (hm13.trans (hm12.trans hm11_1))), hptrs1.hpnz]) ((hr15 .x7 (by decide)).trans hx7_14) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_ld_ex (idx := 2463) (addr := elay.nzAddr r) (by decide) hpc16 dec_2463
      (by rw [hx28_16, sext12_zero, BitVec.add_zero]; rfl) hnzr_ok.1 hnzr_ok.2.1 hnzr_ok.2.2 (by decide)
    have hm17_1 : s17.mem = s1.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1)))))
    have hx28_17v : s17.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0) := by
      rw [hx28_17, rdW_of_mem_eq (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1))))), hnz1]
    have hx5_17 : s17.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans hx5_14))
    have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 r :=
      (hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans hx6_13v)))
    obtain ⟨s18, r18, hpc18, hm18, hx7_18, hr18⟩ := step_slli4_nat_ex (idx := 2464) (by decide) hpc17 dec_2464 hx6_17 (by omega) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx29_19, hr19⟩ := step_ld_ex (idx := 2465) (addr := elay.eb + 64) (by decide) hpc18 dec_2465
      (by rw [(hr18 .x5 (by decide)).trans hx5_17, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx29_20, hr20⟩ := step_add_nat_ex (idx := 2466) (by decide) hpc19 dec_2466
      (by rw [hx29_19, rdW_of_mem_eq (hm18.trans hm17_1), hptrs1.hpx]) ((hr19 .x7 (by decide)).trans hx7_18) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx30_21, hr21⟩ := step_ld_ex (idx := 2467) (addr := elay.xAddr r) (by decide) hpc20 dec_2467
      (by rw [hx29_20, sext12_zero, BitVec.add_zero]; rfl) hx_w0.1 hx_w0.2.1 hx_w0.2.2 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx31_22, hr22⟩ := step_ld_ex (idx := 2468) (addr := elay.xAddr r + 8) (by decide) hpc21 dec_2468
      (by rw [(hr21 .x29 (by decide)).trans hx29_20, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hx_w1.1 hx_w1.2.1 hx_w1.2.2 (by decide)
    have hm22_1 : s22.mem = s1.mem := hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17_1))))
    obtain ⟨s23, r23, hpc23, hm23, hx30_23, hr23⟩ := step_or_bv_ex (idx := 2469) (by decide) hpc22 dec_2469
      (by rw [hr22 .x30 (by decide), hx30_21, rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17_1)))])
      (by rw [hx31_22, rdW_of_mem_eq (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17_1))))]) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx30_24, hr24⟩ := step_sltu_nz_ex (idx := 2470) (by decide) hpc23 dec_2470 hx30_23 (by decide)
    have hx28_24 : s24.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0) :=
      (hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans ((hr21 .x28 (by decide)).trans
        ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans hx28_17v))))))
    obtain ⟨s25, r25, hpc25, hm25, hx28_25, hr25⟩ := step_or_bv_ex (idx := 2471) (by decide) hpc24 dec_2471 hx28_24 hx30_24 (by decide)
    have hm25_1 : s25.mem = s1.mem := hm25.trans (hm24.trans (hm23.trans hm22_1))
    have hx28_25v : s25.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0) := by
      rw [hx28_25]
      have h0_iff : (rdW s1 (elay.xAddr r) ||| rdW s1 (elay.xAddr r + 8)) = 0#64 ↔ xr = 0 := by
        rw [← hxr1]; exact (getS2_eq_zero_iff s1 (elay.xAddr r)).symm
      dsimp only [nz']; cases nz <;> by_cases hxr0 : xr = 0 <;> simp [h0_iff, hxr0] <;> decide
    have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans
        ((hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans hx5_17)))))))
    have hx6_25 : s25.getReg .x6 = BitVec.ofNat 64 r :=
      (hr25 .x6 (by decide)).trans ((hr24 .x6 (by decide)).trans ((hr23 .x6 (by decide)).trans ((hr22 .x6 (by decide)).trans
        ((hr21 .x6 (by decide)).trans ((hr20 .x6 (by decide)).trans ((hr19 .x6 (by decide)).trans ((hr18 .x6 (by decide)).trans hx6_17)))))))
    have hregs25 : FPRegs elay.toFPLayout s25 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 reg hne.2.2.2.1).trans ((hr24 reg hne.2.2.2.2.2.1).trans ((hr23 reg hne.2.2.2.2.2.1).trans ((hr22 reg hne.2.2.2.2.2.2).trans
        ((hr21 reg hne.2.2.2.2.2.1).trans ((hr20 reg hne.2.2.2.2.1).trans ((hr19 reg hne.2.2.2.2.1).trans ((hr18 reg hne.2.2.1).trans
          ((hr17 reg hne.2.2.2.1).trans ((hr16 reg hne.2.2.2.1).trans ((hr15 reg hne.2.2.2.1).trans ((hr14 reg hne.2.2.1).trans
            ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans (hr11 reg))))))))))))))) hregs10
    have hr_to25 := ((((((((hr_to10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
      (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      (((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
        (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
        ((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25))))
    by_cases hr0 : r = 0
    · obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_beq_ex (idx := 2472) (target := lbl_en128_leaf) (by decide) hpc25 dec_2472
        (Or.inl ⟨by rw [hx6_25, hr0, getReg_x0], pc_branch_fwd (idx := 2472) (off := 32) (target := 2480) (by decide) (by decide)⟩)
      exact ⟨s26, FPRegs.of_sregs (fun reg _ => hr26 reg) hregs25, by rw [getS_of_mem_eq (hm26.trans hm25_1), hrem1],
        fun h => (hlt1 h).elim,
        fun _ => ⟨(hr_to25.thenDo (GuardedRunsLe.of_exact r26)).mono (by omega) (by omega), hpc26, hm26.trans hm25_1,
          (hr26 .x5).trans hx5_25, (hr26 .x28).trans hx28_25v⟩,
        fun h => by omega⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hne0 : BitVec.ofNat 64 r ≠ 0#64 := by
        intro hc; have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
      obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_beq_ex (idx := 2472) (target := 2473) (by decide) hpc25 dec_2472
        (Or.inr ⟨by rw [hx6_25, getReg_x0]; exact hne0, rfl⟩)
      obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_addi_neg1_ex (idx := 2473) (by decide) hpc26 dec_2473
        ((hr26 .x6).trans hx6_25) hr_pos (by omega) (by decide)
      obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (idx := 2474) (addr := elay.eb + 24) (by decide) hpc27 dec_2474
        (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5).trans hx5_25), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        he24w.1 he24w.2.1 he24w.2.2
      obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_slli3_nat_ex (idx := 2475) (by decide) hpc28 dec_2475 ((hr28 .x6).trans hx6_27) (by omega) (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx29_30, hr30⟩ := step_ld_ex (idx := 2476) (addr := elay.eb + 88) (by decide) hpc29 dec_2476
        (by rw [(hr29 .x5 (by decide)).trans ((hr28 .x5).trans ((hr27 .x5 (by decide)).trans ((hr26 .x5).trans hx5_25))),
                show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he88.1 he88.2.1 he88.2.2 (by decide)
      obtain ⟨s31, r31, hpc31, hm31, hx29_31, hr31⟩ := step_add_nat_ex (idx := 2477) (by decide) hpc30 dec_2477
        (by rw [hx29_30, rdW_of_mem_eq hm29, hfr28 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm27.trans (hm26.trans hm25_1)), hptrs1.hpnz])
        ((hr30 .x7 (by decide)).trans hx7_29) (by decide)
      have hnz_m1 := elay.nzArr_ok.word (show r - 1 < FP_MAX_Q by omega)
      obtain ⟨s32, r32, hpc32, hwr32, hfr32, hr32⟩ := step_sd_ex (idx := 2478) (addr := elay.nzAddr (r - 1)) (by decide) hpc31 dec_2478
        (by rw [hx29_31, sext12_zero, BitVec.add_zero]; rfl) hnz_m1.1 hnz_m1.2.1 hnz_m1.2.2
      obtain ⟨s33, r33, hpc33, hm33, hr33⟩ := step_j_ex (idx := 2479) (target := lbl_en128_fresh) (by decide) hpc32 dec_2479
        (pc_jal_bwd (idx := 2479) (off := 2095964) (target := 2182) (by decide) (by decide) (by decide) (by decide))
      have hregs33 : FPRegs elay.toFPLayout s33 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr33 reg).trans ((hr32 reg).trans ((hr31 reg hne.2.2).trans ((hr30 reg hne.2.2).trans ((hr29 reg hne.2.1).trans ((hr28 reg).trans ((hr27 reg hne.1).trans (hr26 reg)))))))) hregs25
      have hmem33_1 : MemExcept s1 s33 (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) := fun addr ha hnot => by
        rw [rdW_of_mem_eq hm33, hfr32 addr ha (fun heq => hnot (Or.inr heq)), rdW_of_mem_eq (hm31.trans (hm30.trans hm29)),
            hfr28 addr ha (fun heq => hnot (Or.inl heq)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25_1))]
      have hrem_33 : getS s33 (elay.remAddr r) FP_L_W = rem' :=
        (hmem33_1.getS_eq hremr_ok.lt_pow64 (fun w hw h => by
          simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h
          rcases h with h | h <;> omega)).trans hrem1
      have hcur_33 : rdW s33 (elay.eb + 24) = BitVec.ofNat 64 (r - 1) := by
        rw [rdW_of_mem_eq hm33, hfr32 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by
              simp [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
            rdW_of_mem_eq (hm31.trans (hm30.trans hm29)), hwr28, hx6_27]
      have hnz_33 : rdW s33 (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0) := by
        rw [rdW_of_mem_eq hm33, hwr32, hr31 .x28 (by decide), hr30 .x28 (by decide), hr29 .x28 (by decide),
            hr28 .x28, hr27 .x28 (by decide), hr26 .x28, hx28_25v]
      have hr_tail := (((((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
        (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)
      exact ⟨s33, hregs33, hrem_33, fun h => (hlt1 h).elim, fun h => by omega,
        fun _ => ⟨(hr_to25.thenDo hr_tail).mono (by omega) (by omega), hpc33, hmem33_1, hcur_33, hnz_33⟩⟩

/-- Combined `en128_try` body (`2352..2479`): when `xr ≤ hi`, computes `rem' = rem - fpTerm` and dispatches. -/
theorem run_en128_try_body {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool} {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hle : xr ≤ hi)
    (hDr_pos : 0 < D_r) (hbnd : Try128ArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hnz_mem : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem) :
    let rem' : Int := rem - fpTerm FP_P D_r sj xr
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s sf cyEn128TryFail cyEn128TryFail ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W))) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s sf cyEn128TryPass cyEn128TryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_leaf) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s sf cyEn128TryPass cyEn128TryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1) ∨
          InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro rem' nz'
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hrem1⟩ :=
    run_en128_try_rem elay hrq hab hq_le hle hDr_pos hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem hDr_mem hrem_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem1.mono fun addr h => by
    rcases h with h | h
    · exact Or.inl h
    · unfold InRange at h; simp [EnumLayout.remAddr] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩)))))))))
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega), hcur]
  have htone1 : getS s1 (elay.slot 20) FP_L_W = 1 :=
    (hmem1.getS_eq (elay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64 (fun w hw h => by
      have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega)).trans htone
  have hxr1 : getS s1 (elay.xAddr r) 2 = xr :=
    (hmem1.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega)).trans hxr_mem
  have hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0) := by
    rw [hmem1 _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega), hnz_mem]
  obtain ⟨sf, hregsf, hremf, hf1, hf2, hf3⟩ := run_en128_try_dispatch elay hrq hq_le hpc1 hregs1 hptrs1 hcur1 htone1 hxr1 hnz1 hrem1
  refine ⟨sf, hregsf, hremf, ?_, ?_, ?_⟩
  · intro h; obtain ⟨r2, hpc2, hm2⟩ := hf1 h
    exact ⟨(r1.thenDo r2).mono (by unfold cyEn128TryFail; omega) (by unfold cyEn128TryFail; omega), hpc2, hmem1.trans (MemExcept.of_mem_eq hm2 _)⟩
  · intro h; obtain ⟨r2, hpc2, hm2, hx5, hx28⟩ := hf2 h
    exact ⟨(r1.thenDo r2).mono (by unfold cyEn128TryPass cyEn128TryFail; omega) (by unfold cyEn128TryPass cyEn128TryFail; omega),
      hpc2, hmem1.trans (MemExcept.of_mem_eq hm2 _), hx5, hx28⟩
  · intro h; obtain ⟨r2, hpc2, hm2, hcur2, hnz2⟩ := hf3 h
    exact ⟨(r1.thenDo r2).mono (by unfold cyEn128TryPass cyEn128TryFail; omega) (by unfold cyEn128TryPass cyEn128TryFail; omega),
      hpc2, (hmem1.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))).trans
        (hm2.mono fun _ h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))), hcur2, hnz2⟩

/-! ## Section 4: High-Level DFS Combinators (`run_en128_fresh_pair`, `run_en128_try_finish`, `run_en128_leaf_loop`, `run_en128_int_loop_gen`) -/

theorem fpSj_congr_tail128 {MU : Nat → Nat → Int} {a r q : Nat} {x y : Nat → Int}
    (h : ∀ u, r < u → u < q → x u = y u) : fpSj MU a r q x = fpSj MU a r q y := by
  unfold fpSj; refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mem_Ico] at hu; rw [h u (by omega) hu.2]

theorem fpTailRho_succ128 {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat} {x : Nat → Int} (hr : r < q) :
    fpTailRho P MU D a r q x = fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) + fpTailRho P MU D a (r + 1) q x := by
  unfold fpTailRho; rw [Finset.sum_eq_sum_Ico_succ_bot hr]

theorem fpTailRho_congr128 {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat} {x y : Nat → Int}
    (h : ∀ u, s ≤ u → u < q → x u = y u) : fpTailRho P MU D a s q x = fpTailRho P MU D a s q y := by
  unfold fpTailRho; refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mem_Ico] at hu
  rw [h u hu.1 hu.2, fpSj_congr_tail128 fun t ht1 ht2 => h t (by omega) ht2]

theorem fpTailRho_le_fpRho128 {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat} {x : Nat → Int}
    (hD : ∀ j < q, 0 < D (a + j)) : fpTailRho P MU D a s q x ≤ fpRho P MU D a q x := by
  unfold fpRho fpTailRho
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj _ => fpTerm_nonneg (hD j (Finset.mem_Ico.mp hj).2))

theorem run_en128_fresh_pair {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {x_suf bestX0 : Nat → Int} {rem bestRem0 : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hst : Enum128Static elay MU D a b ret s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hnz : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hx_mem : ∀ u, r < u → u < b - a → getS s (elay.xAddr u) 2 = x_suf u)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem0)
    (hbx_mem : ∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX0 t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128Fresh (b - a)) (cyEn128Fresh (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (Enum128DfsMod elay r) ∧
      Enum128Static elay MU D a b ret sf ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 r ∧
      getS sf (elay.xAddr r) 2 = fpLoFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x_suf) ∧
      getS sf (elay.hiAddr r) 2 = fpHiFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x_suf) ∧
      rdW sf (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sf (elay.sjAddr r) FP_L_W = fpSj MU a r (b - a) x_suf ∧
      getS sf (elay.remAddr (r + 1)) FP_L_W = rem ∧
      (∀ u, r < u → u < b - a → getS sf (elay.xAddr u) 2 = x_suf u) ∧
      getS sf elay.bestRemAddr FP_L_W = bestRem0 ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX0 t) := by
  have htail := harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq
  have hq_le := harith.hq_le
  have hr_max : r < FP_MAX_Q := Nat.lt_of_lt_of_le hrq hq_le
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrem_le_r0 : rem ≤ fpRem0 (D a) := by
    have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := r + 1) (q := b - a)
      (fun j _ hj => harith.hD_pos hj) x_suf
    linarith
  have hrem_lt_D : rem < 2 ^ 14 * D (a + r) := lt_of_le_of_lt hrem_le_r0 (harith.hrem0_ratio r hrq)
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hsj1⟩ := run_en128_fresh_sj elay MU x_suf hrq hab hq_le
    (fun u hu1 hu2 => by have := htail.1 u (by omega) hu2; omega)
    (fun t ht1 ht2 => htail.2.1 t (by omega) ht2)
    hpc hregs hst.hptrs hcur (fun u hu1 hu2 => hx_mem u (by omega) hu2)
    (fun u hu1 hu2 => hst.hMU u r hu2 (by omega))
  have hmem1_dfs : MemExcept s s1 (Enum128DfsMod elay r) := hmem1.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · unfold InRange at h; simp [EnumLayout.sjAddr] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
  have hst1 := enum128Static_of_dfsMod hab hq_le hr_max hst hmem1_dfs
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
      rcases h with (h|h|h|h)|h|h <;> omega), hcur]
  have hrem1 : getS s1 (elay.remAddr (r + 1)) FP_L_W = rem :=
    (hmem1.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      have : (r + 1) * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
        have h1 : (r + 1) * (8 * FP_L_W) ≤ FP_MAX_Q * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rcases h with (h|h|h|h)|h|h <;> omega)).trans hrem_mem
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hhi2, hlo2⟩ :=
    run_en128_iv_fast elay hrq hab hq_le (harith.hD_ge r hrq) (harith.hD_lt r hrq) hrem_pos hrem_lt_D htail.2.2.1
      hpc1 hregs1 hst1.hptrs hcur1 hst1.htone hrem1 (hst1.hD r hrq) hsj1
  have hmem2_dfs : MemExcept s1 s2 (Enum128DfsMod elay r) := hmem2.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · unfold InRange at h; simp [EnumLayout.hiAddr] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    · unfold InRange at h; simp [EnumLayout.xAddr] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  have hmem_tot := hmem1_dfs.trans hmem2_dfs
  have hst2 := enum128Static_of_dfsMod hab hq_le hr_max hst1 hmem2_dfs
  have hdisj2_eb24 : ¬(EnumScratchMod elay (elay.eb + 24) ∨ InRange (elay.eb + 24) (elay.hiAddr r) (elay.hiAddr r + 16) ∨
      InRange (elay.eb + 24) (elay.xAddr r) (elay.xAddr r + 16)) := fun h => by
    unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
    rcases h with (h|h|h|h)|h|h <;> omega
  refine ⟨s2, (r1.thenDo r2).mono (by unfold cyEn128Fresh; omega) (by unfold cyEn128Fresh; omega),
    hpc2, hregs2, hmem_tot, hst2,
    by rw [hmem2 _ (by have := elay.ehdr_ok.lt_pow64; omega) hdisj2_eb24, hcur1],
    hlo2, hhi2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem2 _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1 _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hnz]
  · rw [hmem2.getS_eq (elay.sjAddr_ok hr_max).lt_pow64 (fun w hw h => by
          have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
          unfold EnumScratchMod InRange at h
          simp only [EnumLayout.sjAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hsj1]; rfl
  · rw [hmem2.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hrem1]
  · intro u hu1 hu2
    rw [hmem2.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hx_mem u hu1 hu2]
  · rw [hmem2.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hbr_mem]
  · intro t ht
    rw [hmem2.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hbx_mem t ht]

theorem run_en128_try_finish {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {xr hi bestRem : Int} {bestX : Nat → Int} {s : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hgt : hi < xr)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hst : Enum128Static elay MU D a b ret s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem)
    (hbx_mem : ∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX t) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128TailUp cyEn128TailUp ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (Enum128DfsMod elay r) ∧
      (r + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
      getS sf elay.bestRemAddr FP_L_W = bestRem ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX t) := by
  obtain ⟨s1, r1, hpc1, hregs1, hm1⟩ := run_en128_try_exit elay (by omega) hgt hpc hregs hst.hptrs hcur hxr_mem hhi_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_dfsMod128 (r := r) (by omega) hst.hptrs (MemExcept.of_mem_eq hm1 _)
  obtain ⟨s2, r2, hregs2, hlt2, heq2⟩ := run_en128_up elay hq_le hrq hret hpc1 hregs1 hptrs1
    (by rw [rdW_of_mem_eq hm1, hcur]) (by rw [rdW_of_mem_eq hm1, hst.hra])
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧ elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hlt : r + 1 < b - a
  · obtain ⟨hpc2, hmem2, hcur2⟩ := hlt2 hlt
    have hmem_tot : MemExcept s s2 (Enum128DfsMod elay r) :=
      (MemExcept.of_mem_eq hm1 _).trans ((MemExcept.of_memOnlyIn_range hmem2).mono fun _ h => Or.inr h)
    refine ⟨s2, (r1.thenDo r2).mono (by unfold cyEn128TailUp; omega) (by unfold cyEn128TailUp; omega),
      hregs2, hmem_tot, fun _ => ⟨hpc2, hcur2⟩, fun h => by omega, ?_, ?_⟩
    · rw [(MemExcept.of_memOnlyIn_range hmem2).getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange at h; omega), getS_of_mem_eq hm1, hbr_mem]
    · intro t ht
      rw [(MemExcept.of_memOnlyIn_range hmem2).getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.bestXAddr] at h; omega),
          getS_of_mem_eq hm1, hbx_mem t ht]
  · have heq : r + 1 = b - a := by omega
    obtain ⟨hpc2, hm2⟩ := heq2 heq
    have hm_tot : s2.mem = s.mem := hm2.trans hm1
    exact ⟨s2, (r1.thenDo r2).mono (by unfold cyEn128TailUp; omega) (by unfold cyEn128TailUp; omega),
      hregs2, MemExcept.of_mem_eq hm_tot _, fun h => by omega, fun _ => hpc2,
      by rw [getS_of_mem_eq hm_tot, hbr_mem], fun t ht => by rw [getS_of_mem_eq hm_tot, hbx_mem t ht]⟩

private theorem toNat_zero_gt128 {cur hi : Int} (hle : cur ≤ hi + 1) (h0 : (hi + 1 - cur).toNat = 0) : hi < cur := by omega
private theorem toNat_succ_step128 {cur hi : Int} {m : Nat} (hle : cur ≤ hi + 1) (hs : (hi + 1 - cur).toNat = m + 1) :
    cur ≤ hi ∧ cur + 1 ≤ hi + 1 ∧ (hi + 1 - (cur + 1)).toNat = m := by omega

private theorem run_en128_leaf_iter {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (hrq : 0 < b - a) (hab : b ≤ k) (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hcur_lo : fpLoFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi)
    (hhi_eq : hi = fpHiFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf))
    (hbInv : BestInv128 MU D a (b - a) bRem bX)
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : Enum128Static elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 0)
    (hx0_c : getS sc (elay.xAddr 0) 2 = cur)
    (hhi_c : getS sc (elay.hiAddr 0) 2 = hi)
    (hnz_c : rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr 1) FP_L_W = rem)
    (hxu_c : ∀ u, 0 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u)
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) :
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn' (cyEn128TryLeaf (b - a)) (cyEn128TryLeaf (b - a)) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (Enum128DfsMod elay 0) ∧
      Enum128Static elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 0 ∧
      getS sn' (elay.xAddr 0) 2 = cur + 1 ∧
      getS sn' (elay.hiAddr 0) 2 = hi ∧
      rdW sn' (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf ∧
      getS sn' (elay.remAddr 1) FP_L_W = rem ∧
      (∀ u, 0 < u → u < b - a → getS sn' (elay.xAddr u) 2 = x_suf u) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn' (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  have htail := harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq
  have hlo_bnd := htail.2.2.2.1.1
  have hhi_bnd := htail.2.2.2.1.2
  have hbnd_cur := htail.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have hq_le := harith.hq_le
  have hDr_pos := harith.hD_pos hrq
  have hrem0_pos : 0 < fpRem0 (D a) := by
    have := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
    linarith
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧ elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let sj := fpSj MU a 0 (b - a) x_suf
  let nz0 : Bool := decide (∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  let nz' : Bool := nz0 || decide (cur ≠ 0)
  let x_cur : Nat → Int := fun t => if t = 0 then cur else x_suf t
  obtain ⟨st, hregst, hremt, hfail, hleaf_br, _⟩ :=
    run_en128_try_body elay (nz := nz0) hrq hab hq_le hcur_le hDr_pos hbnd_cur
      hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hx0_c hhi_c
      (by simpa [nz0] using hnz_c) hsj_c (hst_c.hD 0 hrq) hrem_c
  generalize hrem'_eq : rem - fpTerm FP_P (D (a + 0)) sj cur = rem' at hremt hfail hleaf_br
  have hrem'_w : RemDef128 rem' (rem - fpTerm FP_P (D (a + 0)) sj cur) := ⟨hrem'_eq.symm⟩
  clear hrem'_eq
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn (cyEn128TryPass + cyEn128Leaf (b - a)) (cyEn128TryPass + cyEn128Leaf (b - a)) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hlt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hlt1
      refine ⟨st, bRem, bX, rf.mono (by unfold cyEn128TryPass; omega) (by unfold cyEn128TryPass; omega),
        hpcf, hregst, hmemf.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h))),
        ?_, ?_, hbInv, le_rfl, ?_⟩
      · rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by decide)
          rcases h with (h|h|h|h)|h <;> omega), hbr_c]
      · intro t ht
        rw [hmemf.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h <;> omega), hbx_c t ht]
      · intro y hy_u hy0 _ hy_tree
        have hrho_y : fpRho FP_P MU D a (b - a) y = fpTerm FP_P (D (a + 0)) sj cur + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
          unfold fpRho; rw [fpTailRho_succ128 hrq, hy0, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hrem_ge1 : 1 ≤ rem' := not_lt.mp hlt1
      obtain ⟨rp, hpcp, hmemp, hx5p, hx28p⟩ := hleaf_br ⟨hrem_ge1, rfl⟩
      have hmemp_dfs : MemExcept sc st (Enum128DfsMod elay 0) := hmemp.mono fun addr h => Or.inl (by
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h ⊢; exact h))))))))))
      have hst_t := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem :=
        (hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by decide)
          rcases h with (h|h|h|h)|h <;> omega)).trans hbr_c
      have hx_t : ∀ t < b - a, getS st (elay.xAddr t) 2 = x_cur t := fun t ht => by
        rw [hmemp.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h <;> omega)]
        by_cases ht0 : t = 0
        · subst ht0; simp [x_cur, hx0_c]
        · simp [x_cur, ht0, hxu_c t (Nat.pos_of_ne_zero ht0) ht]
      have hrem'_le : rem' ≤ fpRem0 (D a) := by
        have h1 := fpTerm_nonneg (P := FP_P) (sj := sj) (xr := cur) hDr_pos
        have h2 := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
        linarith [hrem'_w.eq]
      obtain ⟨sl, rl, hpcl, hregsl, hmeml, hleaf_res⟩ := run_en128_leaf elay hrq hq_le hrem0_pos.le harith.hrem0_lt
        (lt_of_lt_of_le zero_lt_one hrem_ge1) hrem'_le hbInv.1 hbInv.2.1 hpcp hregst hst_t.hptrs hx5p hx28p hst_t.hrem0 hremt hbr_t hx_t
      have hrho_cur : fpRho FP_P MU D a (b - a) x_cur = fpRem0 (D a) - rem' := by
        unfold fpRho; rw [fpTailRho_succ128 hrq]
        have h0 : x_cur 0 = cur := by simp [x_cur]
        have hsj_eq : fpSj MU a 0 (b - a) x_cur = sj := fpSj_congr_tail128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
        have htail_eq : fpTailRho FP_P MU D a 1 (b - a) x_cur = fpTailRho FP_P MU D a 1 (b - a) x_suf :=
          fpTailRho_congr128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1)]
        rw [h0, hsj_eq, htail_eq]; linarith [hrem'_w.eq]
      have hmem_cl : MemExcept sc sl (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (hmemp.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))).trans
          (hmeml.mono fun _ h => by
            rcases h with h|h|h|h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      by_cases hupd : (nz' = true) ∧ fpRem0 (D a) - rem' < bRem
      · rw [if_pos hupd] at hleaf_res
        have hnz_cur : ∃ t < b - a, x_cur t ≠ 0 := by
          rcases Bool.or_eq_true_iff.mp hupd.1 with h1 | h2
          · rw [decide_eq_true_eq] at h1; obtain ⟨t, ht1, ht2, ht3⟩ := h1; exact ⟨t, ht2, by simp [x_cur, Nat.ne_of_gt ht1, ht3]⟩
          · rw [decide_eq_true_eq] at h2; exact ⟨0, hrq, by simp [x_cur, h2]⟩
        refine ⟨sl, fpRem0 (D a) - rem', x_cur, rp.thenDo rl, hpcl, hregsl, hmem_cl, hleaf_res.1, hleaf_res.2,
          ⟨Int.sub_nonneg.mpr hrem'_le, Int.sub_le_self _ (le_trans zero_le_one hrem_ge1), fun _ => ⟨hnz_cur, hrho_cur⟩⟩,
          le_of_lt hupd.2, ?_⟩
        intro y hy_u hy0 _ _
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
          fpTailRho_congr128 fun u _ hu2 => by
            by_cases hu0 : u = 0
            · subst hu0; simp [x_cur, hy0]
            · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
        rw [hrho_eq, hrho_cur]
      · rw [if_neg hupd] at hleaf_res
        have hbx_sl : ∀ t < b - a, getS sl (elay.bestXAddr t) 2 = bX t := fun t ht => by
          rw [hleaf_res.2 t ht, hmemp.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
            have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
            unfold EnumScratchMod InRange at h
            simp only [EnumLayout.bestXAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
            rcases h with (h|h|h|h)|h <;> omega), hbx_c t ht]
        refine ⟨sl, bRem, bX, rp.thenDo rl, hpcl, hregsl, hmem_cl, hleaf_res.1, hbx_sl, hbInv, le_rfl, ?_⟩
        intro y hy_u hy0 hy_nz _
        have hnz'_t : nz' = true := by
          obtain ⟨t, ht1, ht2⟩ := hy_nz
          by_cases ht0 : t = 0
          · subst ht0; simp only [nz', Bool.or_eq_true, decide_eq_true_eq]; right; exact hy0 ▸ ht2
          · simp only [nz', nz0, Bool.or_eq_true, decide_eq_true_eq]; left; exact ⟨t, Nat.pos_of_ne_zero ht0, ht1, by rw [← hy_u t (Nat.pos_of_ne_zero ht0) ht1]; exact ht2⟩
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRem0 (D a) - rem' := by
          have h1 : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
            fpTailRho_congr128 fun u _ hu2 => by
              by_cases hu0 : u = 0
              · subst hu0; simp [x_cur, hy0]
              · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
          rw [h1, hrho_cur]
        rw [hrho_eq]; by_contra hlt; push Not at hlt; exact hupd ⟨hnz'_t, hlt⟩
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  have hmemn_dfs : MemExcept sc sn (Enum128DfsMod elay 0) := hmemn.mono fun addr h => Or.inl (by
    rcases h with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h ⊢; exact h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hst_n := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemn_dfs
  have hcur_n : rdW sn (elay.eb + 24) = BitVec.ofNat 64 0 := by
    rw [hmemn _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
      rcases h with (h|h|h|h)|h|h|h|h <;> omega), hcur_c]
  have hx0_n : getS sn (elay.xAddr 0) 2 = cur :=
    (hmemn.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      rcases h with (h|h|h|h)|h|h|h|h <;> omega)).trans hx0_c
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hx0_n'⟩ := run_en128_next elay (by omega) (by linarith) (by linarith) hpcn hregsn hst_n.hptrs hcur_n hst_n.htone hx0_n
  have hmem_n'_dfs : MemExcept sn sn' (Enum128DfsMod elay 0) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.xAddr] at h; omega))))))
  have hst_n' := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (by unfold cyEn128TryLeaf; omega) (by unfold cyEn128TryLeaf; omega),
    hpcn', hregsn', hmemn_dfs.trans hmem_n'_dfs, hst_n', ?_, hx0_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h|h|h|h <;> omega), hhi_c]
  · rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h|h|h|h <;> omega), hnz_c]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by decide)
          rcases h with (h|h|h|h)|h|h|h|h <;> omega), hsj_c]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
          unfold EnumScratchMod InRange at h
          simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h|h <;> omega), hrem_c]
  · intro u hu1 hu2
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h|h|h|h <;> omega), hxu_c u hu1 hu2]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.xAddr] at h; omega), hbxn t ht]

theorem run_en128_leaf_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {x_suf : Nat → Int} {rem hi : Int}
    (hrq : 0 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hhi_eq : hi = fpHiFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLoFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv128 MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) →
      FPRegs elay.toFPLayout sc →
      Enum128Static elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 0 →
      getS sc (elay.xAddr 0) 2 = cur →
      getS sc (elay.hiAddr 0) 2 = hi →
      rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf →
      getS sc (elay.remAddr 1) FP_L_W = rem →
      (∀ u, 0 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf (cnt * cyEn128TryLeaf (b - a) + cyEn128TailUp) (cnt * cyEn128TryLeaf (b - a) + cyEn128TailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (Enum128DfsMod elay 0) ∧
        (1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 1) ∧
        (1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bX' t) ∧
        BestInv128 MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → cur ≤ y 0 → y 0 ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX _ hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt128 hhi_c hcnt
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ :=
      run_en128_try_finish elay hrq harith.hq_le hret hgt hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hbr_c hbx_c
    exact ⟨su, bRem, bX, ru.mono (by omega) (by omega), hregsu, hmemu, hlt_u, heq_u, hbru, hbxu, hbInv, le_rfl,
      fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step128 hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hx0_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en128_leaf_iter elay hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hx0_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hy0 : y 0 = cur
    · exact hble2.trans (hmin1 y hy_u hy0 hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hy0))) hc2 hy_nz hy_tree

/-- Generic internal-iteration cycle cost for any child cost function `childCost : (Nat → Int) → Int → Nat`. -/
noncomputable def int128IterCostGen (D : Nat → Int) (a j : Nat)
    (childCost : (Nat → Int) → Int → Nat) (x_suf : Nat → Int) (sj rem t : Int) : Nat :=
  let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
  if 1 ≤ rem' then cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) rem'
  else cyEn128TryFailCost

private theorem run_en128_int_iter_gen {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (childCost : (Nat → Int) → Int → Nat)
    (hrq : j + 1 < b - a) (hab : b ≤ k) (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hcur_lo : fpLoFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi)
    (hhi_eq : hi = fpHiFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hbInv : BestInv128 MU D a (b - a) bRem bX)
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv128 MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
      FPRegs elay.toFPLayout s_c →
      Enum128Static elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → getS s_c (elay.xAddr u) 2 = x_c u) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, getS s_c (elay.bestXAddr t) 2 = bestXc t) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf (childCost x_c remc) (childCost x_c remc) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (Enum128DfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
        BestInv128 MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y))
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : Enum128Static elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1))
    (hxr_c : getS sc (elay.xAddr (j + 1)) 2 = cur)
    (hhi_c : getS sc (elay.hiAddr (j + 1)) 2 = hi)
    (hnz_c : rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr (j + 2)) FP_L_W = rem)
    (hxu_c : ∀ u, j + 1 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u)
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) :
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn'
        (int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur)
        (int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (Enum128DfsMod elay (j + 1)) ∧
      Enum128Static elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      getS sn' (elay.xAddr (j + 1)) 2 = cur + 1 ∧
      getS sn' (elay.hiAddr (j + 1)) 2 = hi ∧
      rdW sn' (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf ∧
      getS sn' (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → getS sn' (elay.xAddr u) 2 = x_suf u) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn' (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  have htail := harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq
  have hlo_bnd := htail.2.2.2.1.1
  have hhi_bnd := htail.2.2.2.1.2
  have hbnd_cur := htail.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have hq_le := harith.hq_le
  have hDr_pos := harith.hD_pos hrq
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧ elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let sj := fpSj MU a (j + 1) (b - a) x_suf
  let nz0 : Bool := decide (∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  let x_cur : Nat → Int := fun u => if u = j + 1 then cur else x_suf u
  obtain ⟨st, hregst, hremt, hfail, _, hdesc⟩ :=
    run_en128_try_body elay (nz := nz0) hrq hab hq_le hcur_le hDr_pos hbnd_cur
      hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hxr_c hhi_c
      (by simpa [nz0] using hnz_c) hsj_c (hst_c.hD (j + 1) hrq) hrem_c
  generalize hrem'_eq : rem - fpTerm FP_P (D (a + (j + 1))) sj cur = rem' at hremt hfail hdesc
  have hrem'_w : RemDef128 rem' (rem - fpTerm FP_P (D (a + (j + 1))) sj cur) := ⟨hrem'_eq.symm⟩
  clear hrem'_eq
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn
        (int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next)
        (int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (Enum128DfsMod elay (j + 1)) ∧
      Enum128Static elay MU D a b ret sn ∧
      rdW sn (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      getS sn (elay.xAddr (j + 1)) 2 = cur ∧
      getS sn (elay.hiAddr (j + 1)) 2 = hi ∧
      rdW sn (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn (elay.sjAddr (j + 1)) FP_L_W = sj ∧
      getS sn (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → getS sn (elay.xAddr u) 2 = x_suf u) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hlt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hlt1
      have hmemf_dfs : MemExcept sc st (Enum128DfsMod elay (j + 1)) := hmemf.mono fun addr h => Or.inl (by
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemf_dfs
      have hcost_f : cyEn128TryFail ≤ int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next := by
        unfold int128IterCostGen cyEn128TryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [not_le.mpr hlt1, ↓reduceIte]; omega
      refine ⟨st, bRem, bX, rf.mono hcost_f hcost_f, hpcf, hregst, hmemf_dfs, hst_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv, le_rfl, ?_⟩
      · rw [hmemf _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hcur_c]
      · rw [hmemf.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hxr_c]
      · rw [hmemf.getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hhi_c]
      · rw [hmemf _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hnz_c]
      · rw [hmemf.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h <;> omega), hsj_c]
      · rw [hmemf.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W)
          rcases h with (h|h|h|h)|h <;> omega), hrem_c]
      · intro u hu1 hu2
        rw [hmemf.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hxu_c u hu1 hu2]
      · rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h <;> omega), hbr_c]
      · intro t ht
        rw [hmemf.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hbx_c t ht]
      · intro y hy_u hyj _ hy_tree
        have htail_le := fpTailRho_le_fpRho128 (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) (fun r hr => harith.hD_pos hr)
        have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y = fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ128 hrq, hyj, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
              fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (Nat.lt_of_succ_le hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hge1 : 1 ≤ rem' := not_lt.mp hlt1
      obtain ⟨rp, hpcp, hmemp, hcurp, hnzp⟩ := hdesc ⟨hge1, Nat.succ_pos j⟩
      have hmemp_dfs : MemExcept sc st (Enum128DfsMod elay (j + 1)) := hmemp.mono fun addr h => Or.inl (by
        rcases h with h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [EnumLayout.nzAddr] at h; unfold InRange; omega))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hrem'_eq : rem' = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_cur := by
        have h1 : fpTailRho FP_P MU D a (j + 1) (b - a) x_cur = fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ128 hrq]
          have h0 : x_cur (j + 1) = cur := by simp [x_cur]
          have hsj_eq : fpSj MU a (j + 1) (b - a) x_cur = sj := fpSj_congr_tail128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
          have ht_eq : fpTailRho FP_P MU D a (j + 2) (b - a) x_cur = fpTailRho FP_P MU D a (j + 2) (b - a) x_suf :=
            fpTailRho_congr128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_succ_le hu1)]
          rw [h0, hsj_eq, ht_eq]
        linarith [hrem'_w.eq]
      have hnz_eq : (nz0 || decide (cur ≠ 0)) = decide (∃ t, j < t ∧ t < b - a ∧ x_cur t ≠ 0) := by
        apply Bool.eq_iff_iff.mpr; simp only [nz0, Bool.or_eq_true, decide_eq_true_eq]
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
      have hx_t : ∀ u, j < u → u < b - a → getS st (elay.xAddr u) 2 = x_cur u := fun u hu1 hu2 => by
        rw [hmemp.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega)]
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hxr_c]
        · simp [x_cur, huj, hxu_c u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem :=
        (hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h|h|h <;> omega)).trans hbr_c
      have hbx_t : ∀ t < b - a, getS st (elay.bestXAddr t) 2 = bX t := fun t ht =>
        (hmemp.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega)).trans (hbx_c t ht)
      obtain ⟨sd, bRem1, bX1, rd, hregsd, hmemd, hlt_d, _, hbrd, hbxd, hbInv1, hble1, hmind⟩ :=
        hchild x_cur bX rem' bRem st (lt_of_lt_of_le zero_lt_one hge1) hrem'_eq hbInv hpcp hregst hst_t
          (by simpa [Nat.add_sub_cancel] using hcurp) hnzp' hremt hx_t hbr_t hbx_t
      have hmemd_up : MemExcept st sd (Enum128DfsMod elay (j + 1)) := hmemd.mono fun _ h => enum128DfsMod_mono elay (Nat.le_succ j) h
      have hst_d := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_t hmemd_up
      have hpar := dfsMod128_preserves_parent (r := j + 1) (Nat.succ_pos j) (Nat.lt_of_lt_of_le hrq hq_le) (by simpa [Nat.add_sub_cancel] using hmemd)
      have hcost_d : cyEn128TryPass + childCost x_cur rem' ≤ int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next := by
        unfold int128IterCostGen cyEn128TryInt cyEn128TryFailCost; dsimp only [x_cur]; rw [← hrem'_w.eq]; simp only [hge1, ↓reduceIte]; omega
      refine ⟨sd, bRem1, bX1, (rp.thenDo rd).mono hcost_d hcost_d, (hlt_d hrq).1, hregsd,
        hmemp_dfs.trans hmemd_up, hst_d, (hlt_d hrq).2, ?_, ?_, ?_, ?_, ?_, ?_, hbrd, hbxd, hbInv1, hble1, ?_⟩
      · rw [hpar.1 (j + 1) le_rfl (Nat.lt_of_lt_of_le hrq hq_le), hx_t (j + 1) (Nat.lt_succ_self j) hrq]; simp [x_cur]
      · rw [hpar.2.1 (j + 1) le_rfl (by omega), hmemp.getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega), hhi_c]
      · rw [hpar.2.2.1 (j + 1) le_rfl (by omega), hmemp _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h
          simp only [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega), hnz_c]
      · rw [hpar.2.2.2.2 (j + 1) le_rfl (by omega), hmemp.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h|h|h <;> omega), hsj_c]
      · rw [hpar.2.2.2.1 (j + 2) (by omega) (by omega), hmemp.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W)
          rcases h with (h|h|h|h)|h|h|h <;> omega), hrem_c]
      · intro u hu1 hu2
        rw [hpar.1 u (Nat.le_of_lt hu1) (Nat.lt_of_lt_of_le hu2 hq_le), hx_t u (Nat.lt_of_succ_lt hu1) hu2]; simp [x_cur, Nat.ne_of_gt hu1]
      · intro y hy_u hyj hy_nz hy_tree
        refine hmind y (fun u hu1 hu2 => ?_) hy_nz hy_tree
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hyj]
        · simp [x_cur, huj, hy_u u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hst_n, hcur_n, hxr_n, hhi_n, hnz_n, hsj_n, hrem_n, hxu_n, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hxr_n'⟩ := run_en128_next elay (by omega) (by linarith) (by linarith) hpcn hregsn hst_n.hptrs hcur_n hst_n.htone hxr_n
  have hmem_n'_dfs : MemExcept sn sn' (Enum128DfsMod elay (j + 1)) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.xAddr] at h; omega))))))
  have hst_n' := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  have hcy_ge : cyEn128Next ≤ int128IterCostGen D a j childCost x_suf sj rem cur := by
    unfold int128IterCostGen cyEn128TryInt cyEn128TryFailCost; dsimp only; split_ifs <;> omega
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (Nat.sub_add_cancel hcy_ge |>.le) (Nat.sub_add_cancel hcy_ge |>.le),
    hpcn', hregsn', hmemn.trans hmem_n'_dfs, hst_n', ?_, hxr_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr] at h; omega), hhi_n]
  · rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)), hnz_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega), hsj_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega), hrem_n]
  · intro u hu1 hu2
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega), hxu_n u hu1 hu2]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.xAddr] at h; omega), hbxn t ht]

private lemma finset_Icc_insert_int (cur hi : Int) (hle : cur ≤ hi) :
    Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
  ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem run_en128_int_loop_gen {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {x_suf : Nat → Int} {rem hi : Int}
    (childCost : (Nat → Int) → Int → Nat)
    (hrq : j + 1 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hhi_eq : hi = fpHiFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv128 MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
      FPRegs elay.toFPLayout s_c →
      Enum128Static elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → getS s_c (elay.xAddr u) 2 = x_c u) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, getS s_c (elay.bestXAddr t) 2 = bestXc t) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf (childCost x_c remc) (childCost x_c remc) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (Enum128DfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
        BestInv128 MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLoFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv128 MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) →
      FPRegs elay.toFPLayout sc →
      Enum128Static elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1) →
      getS sc (elay.xAddr (j + 1)) 2 = cur →
      getS sc (elay.hiAddr (j + 1)) 2 = hi →
      rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf →
      getS sc (elay.remAddr (j + 2)) FP_L_W = rem →
      (∀ u, j + 1 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf
          ((∑ t ∈ Finset.Icc cur hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEn128TailUp)
          ((∑ t ∈ Finset.Icc cur hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEn128TailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (Enum128DfsMod elay (j + 1)) ∧
        (j + 2 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 2)) ∧
        (j + 2 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bX' t) ∧
        BestInv128 MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → cur ≤ y (j + 1) → y (j + 1) ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX _ hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt128 hhi_c hcnt
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ :=
      run_en128_try_finish elay hrq harith.hq_le hret hgt hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hbr_c hbx_c
    have hemp : Finset.Icc cur hi = ∅ := Finset.Icc_eq_empty (not_le_of_gt hgt)
    exact ⟨su, bRem, bX, ru.mono (by rw [hemp, Finset.sum_empty, Nat.zero_add]) (by rw [hemp, Finset.sum_empty, Nat.zero_add]),
      hregsu, hmemu, hlt_u, heq_u, hbru, hbxu, hbInv, le_rfl, fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step128 hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hxr_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en128_int_iter_gen elay childCost hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hchild
        hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hxr_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) :=
      finset_Icc_insert_int cur hi hstep.1
    have hnotmem : cur ∉ Finset.Icc (cur + 1) hi := by simp
    have hsum_eq : ∑ t ∈ Finset.Icc cur hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t =
        int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur +
          ∑ t ∈ Finset.Icc (cur + 1) hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t := by
      rw [hins, Finset.sum_insert hnotmem]
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq (by rw [hsum_eq, Nat.add_assoc])) (le_of_eq (by rw [hsum_eq, Nat.add_assoc])),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hyj : y (j + 1) = cur
    · exact hble2.trans (hmin1 y hy_u hyj hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hyj))) hc2 hy_nz hy_tree

end HermiteSVP.Gen

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1600000

namespace HermiteSVP.Gen.Compact

open HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-! ## Section 1: Cycle Budgets & Arithmetic Bundle -/

def cyEn128Up : Nat := 10
def cyEn128Next : Nat := 50
def cyEn128Leaf (q : Nat) : Nat :=
  100 + (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W) + (3 + 8 * FP_L_W) + (3 + 8 * (2 * q))

def cyEn128TryFail : Nat :=
  220 + (3 + 8 * FP_L_W) + (7 + 9 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)) +
  2 * ((120 + 64 * FP_L_W + FP_L_W * (13 + 21 * FP_L_W)) + (3 + 8 * FP_L_W)) +
  (4 + 15 * FP_L_W) + (14 + 10 * FP_L_W)

def cyEn128TryPass : Nat := cyEn128TryFail + 40
def cyEn128Fresh (q : Nat) : Nat := cyEn128FreshSj q + cyEn128FreshIv
def cyEn128TryLeaf (q : Nat) : Nat := cyEn128TryPass + cyEn128Leaf q + cyEn128Next
def cyEn128TryInt : Nat := cyEn128TryPass + cyEn128Next
def cyEn128TryFailCost : Nat := cyEn128TryFail + cyEn128Next
def cyEn128TailUp : Nat := 14 + cyEn128Up

private def fpU128 (sj xr : Int) : Int := sj + xr * (2 : Int) ^ FP_P
private def fpU2128 (sj xr : Int) : Int := (fpU128 sj xr * fpU128 sj xr) / (2 : Int) ^ FP_P

private structure RemDef128 (v expr : Int) : Prop where
  eq : v = expr

/-- Read-only state preserved by every DFS level `r`. -/
structure Enum128Static {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (MU : Nat → Nat → Int) (D : Nat → Int)
    (a b ret : Nat) (s : State) : Prop where
  hptrs : EnumPtrs elay a b s
  hra : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)
  htone : getS s (elay.slot 20) FP_L_W = 1
  hrem0 : getS s elay.rem0Addr FP_L_W = fpRem0 (D a)
  hD : ∀ j < b - a, getS s (elay.dAddr (a + j)) FP_L_W = D (a + j)
  hMU : ∀ i j, i < b - a → j < i → getS s (elay.muAddr (a + i) (a + j)) FP_L_MU = MU (a + i) (a + j)

/-- DFS level frame including `[eb+24, eb+32)` written by `run_en128_up`. -/
def Enum128DfsMod {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) (r : Nat) (a : Nat) : Prop :=
  EnumLevelMod elay r a ∨ InRange a (elay.eb + 24) (elay.eb + 32)

private theorem fpRegs_of_leaf_st {regions : MemoryRegions} {k inL outL : Nat}
    {lay : FPLayout regions k inL outL} {s s' : State}
    (h : ∀ r, IsNotLeafTemp r → s'.getReg r = s.getReg r) (hr : FPRegs lay s) :
    FPRegs lay s' :=
  FPRegs.of_sregs (fun r hmem => h r (by
    rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsNotLeafTemp])) hr

private theorem mulsMod128_to_enumScratch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a : Nat}
    (h : InRange a (elay.slot 16) (elay.slot 16 + 16 * FP_L_W) ∨ MulsHdr elay.sb a ∨
         InRange a (elay.tb + 9 * (8 * FP_L_W)) (elay.tb + 11 * (8 * FP_L_W))) :
    EnumScratchMod elay a := by
  unfold EnumScratchMod InRange
  unfold MulsHdr InRange at h
  simp only [FPLayout.slot, FPLayout.tb] at h ⊢
  rcases h with h|(h|h|h|h)|h
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩))

theorem enum128DfsMod_mono {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r1 r2 a : Nat} (hle : r1 ≤ r2)
    (h : Enum128DfsMod elay r1 a) : Enum128DfsMod elay r2 a := by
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

theorem enum128DfsMod_to_all {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {r a : Nat} (hr : r < FP_MAX_Q)
    (h : Enum128DfsMod elay r a) : EnumAllMod elay a := by
  rcases h with h | h
  · exact enumLevelMod_to_all elay hr h
  · unfold InRange at h; unfold EnumAllMod InRange
    exact Or.inr (Or.inr ⟨by omega, by
      simp only [EnumLayout.enumEnd, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr,
        EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega⟩)

theorem enumPtrs_of_dfsMod128 {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {a b r : Nat} {s s' : State}
    (hr : r < FP_MAX_Q) (hp : EnumPtrs elay a b s) (hmem : MemExcept s s' (Enum128DfsMod elay r)) :
    EnumPtrs elay a b s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * (r + 1) ≤ elay.nzBase ∧
      elay.nzBase + 8 * r ≤ elay.remBase ∧
      elay.remBase + (r + 1) * (8 * FP_L_W) ≤ elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := by
    refine ⟨rfl, by simp [EnumLayout.bestXBase]; omega, rfl,
      by simp [EnumLayout.nzBase]; omega, by simp [EnumLayout.remBase]; omega,
      by simp only [EnumLayout.bestRemAddr]
         have := Nat.mul_le_mul_right (8 * FP_L_W) (show r + 1 ≤ FP_MAX_Q + 1 by omega); omega,
      rfl, rfl⟩
  have hdisj_hdr : ∀ off, off < 128 → ¬(24 ≤ off ∧ off < 48) → ¬Enum128DfsMod elay r (elay.eb + off) := fun off hoff hne h => by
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
    hq := (hmem _ (by omega) (hdisj_hdr 48 (by decide) (by decide))).trans hp.hq
    hpx := (hmem _ (by omega) (hdisj_hdr 64 (by decide) (by decide))).trans hp.hpx
    hpbx := (hmem _ (by omega) (hdisj_hdr 72 (by decide) (by decide))).trans hp.hpbx
    hphi := (hmem _ (by omega) (hdisj_hdr 80 (by decide) (by decide))).trans hp.hphi
    hpnz := (hmem _ (by omega) (hdisj_hdr 88 (by decide) (by decide))).trans hp.hpnz
    hprem := (hmem _ (by omega) (hdisj_hdr 96 (by decide) (by decide))).trans hp.hprem
    hpbr := (hmem _ (by omega) (hdisj_hdr 104 (by decide) (by decide))).trans hp.hpbr
    hpr0 := (hmem _ (by omega) (hdisj_hdr 112 (by decide) (by decide))).trans hp.hpr0
    hpsj := (hmem _ (by omega) (hdisj_hdr 120 (by decide) (by decide))).trans hp.hpsj }

theorem enum128Static_of_dfsMod {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {s s' : State}
    (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hr : r < FP_MAX_Q)
    (hst : Enum128Static elay MU D a b ret s)
    (hmem : MemExcept s s' (Enum128DfsMod elay r)) :
    Enum128Static elay MU D a b ret s' := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * (r + 1) ≤ elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * (r + 1) ≤ elay.nzBase ∧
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
    hptrs := enumPtrs_of_dfsMod128 hr hst.hptrs hmem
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
        simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase, FPLayout.dAddr]; omega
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
        · unfold InRange at h; simp only [FPLayout.muAddr] at h hlt; omega), hst.hMU i j hi hij] }

theorem dfsMod128_preserves_parent {regions : MemoryRegions} {k inL outL : Nat}
    {elay : EnumLayout regions k inL outL} {r : Nat} {s s' : State}
    (hr_pos : 0 < r) (hr : r < FP_MAX_Q)
    (hmem : MemExcept s s' (Enum128DfsMod elay (r - 1))) :
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.xAddr u) 2 = getS s (elay.xAddr u) 2) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.hiAddr u) 2 = getS s (elay.hiAddr u) 2) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → rdW s' (elay.nzAddr u) = rdW s (elay.nzAddr u)) ∧
    (∀ u, r ≤ u → u ≤ FP_MAX_Q → getS s' (elay.remAddr u) FP_L_W = getS s (elay.remAddr u) FP_L_W) ∧
    (∀ u, r ≤ u → u < FP_MAX_Q → getS s' (elay.sjAddr u) FP_L_W = getS s (elay.sjAddr u) FP_L_W) := by
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hr1 : r - 1 + 1 = r := by omega
  have hmul_le : ∀ {u1 u2 : Nat}, u1 ≤ u2 → u1 * (8 * FP_L_W) ≤ u2 * (8 * FP_L_W) := fun h => Nat.mul_le_mul_right _ h
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun u hu1 hu2 => hmem.getS_eq (elay.xAddr_ok hu2).lt_pow64 (fun w hw h => by
      rcases h with h | h
      · unfold EnumLevelMod EnumScratchMod InRange at h
        simp only [EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb
        have := hmul_le (show r - 1 + 1 ≤ FP_MAX_Q + 1 by omega)
        rcases h with (h|h|h|h)|h|h|h|h|h|h|h|h|h|h <;> omega
      · unfold InRange at h; simp only [EnumLayout.xAddr] at h; omega),
    fun u hu1 hu2 => hmem.getS_eq (elay.hiAddr_ok hu2).lt_pow64 (fun w hw h => by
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
          have h3 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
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

/-! ## Section 2: `run_en128_up` (`2523..2531`), `run_en128_next` (`2511..2522`), `run_en128_leaf` (`2480..2510`) -/

theorem run_en128_up {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r ret : Nat} {s : State}
    (hq_le : b - a ≤ FP_MAX_Q) (hr : r < b - a) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_up))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hra_mem : rdW s (elay.eb + 0) = BitVec.ofNat 64 (4096 + 4 * ret)) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128Up cyEn128Up ∧
      FPRegs elay.toFPLayout sf ∧
      (r + 1 < b - a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
        MemOnlyIn s sf (elay.eb + 24) (elay.eb + 32) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a →
        sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
        sf.mem = s.mem) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he0 := elay.ehdr_ok.toRead.word (show 0 < 16 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2523) (addr := elay.sb + 240) (by decide) hpc dec_2523
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2524) (addr := elay.eb + 24) (by decide) hpc1 dec_2524
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24r.1 he24r.2.1 he24r.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_ld_ex (idx := 2525) (addr := elay.eb + 48) (by decide) hpc2 dec_2525
    (by rw [(hr2 .x5 (by decide)).trans hx5_1v, show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)]) he48.1 he48.2.1 he48.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ := step_addi_nat_ex (idx := 2526) (rd := .x6) (off := 1) (by decide) hpc3 dec_2526
    ((hr3 .x6 (by decide)).trans (by rw [hx6_2, rdW_of_mem_eq hm1, hcur])) (by decide) (by decide) (by decide)
  have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hregs4 : FPRegs elay.toFPLayout s4 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr4 reg hne.2.1).trans ((hr3 reg hne.2.2).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))) hregs
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v))
  have hx7_4 : s4.getReg .x7 = BitVec.ofNat 64 (b - a) := (hr4 .x7 (by decide)).trans (by rw [hx7_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hq])
  have hr_pre := (((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)
  by_cases hlt : r + 1 < b - a
  · have hslt : BitVec.slt (s4.getReg .x6) (s4.getReg .x7) = true := by
      rw [hx6_4, hx7_4, bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; exact hlt
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (idx := 2527) (target := 2528) (by decide) hpc4 dec_2527 (Or.inr ⟨hslt, rfl⟩)
    obtain ⟨s6, r6, hpc6, hwr6, hfr6, hr6⟩ := step_sd_ex (idx := 2528) (addr := elay.eb + 24) (by decide) hpc5 dec_2528
      (by rw [(hr5 .x5).trans hx5_4, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24w.1 he24w.2.1 he24w.2.2
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_j_ex (idx := 2529) (target := lbl_en128_next) (by decide) hpc6 dec_2529
      (pc_jal_bwd (idx := 2529) (off := 2097080) (target := 2511) (by decide) (by decide) (by decide) (by decide))
    have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg _ => (hr7 reg).trans ((hr6 reg).trans (hr5 reg))) hregs4
    have hmem7 : MemOnlyIn s s7 (elay.eb + 24) (elay.eb + 32) := fun addr ha hnr => by
      rw [rdW_of_mem_eq hm7, hfr6 addr ha (by omega), rdW_of_mem_eq (hm5.trans hm4_s)]
    exact ⟨s7, (hr_pre.thenDo (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7))).mono
        (by unfold cyEn128Up; omega) (by unfold cyEn128Up; omega),
      hregs7, fun _ => ⟨hpc7, hmem7, by rw [rdW_of_mem_eq hm7, hwr6, hr5 .x6, hx6_4]⟩, fun heq => by omega⟩
  · have hbge : ¬ BitVec.slt (s4.getReg .x6) (s4.getReg .x7) := by
      rw [hx6_4, hx7_4, bv64_slt_of_nat_lt63_sd (by omega) (by omega)]; omega
    obtain ⟨s5, r5, hpc5, hm5, hr5⟩ := step_bge_ex (idx := 2527) (target := lbl_en128_ret) (by decide) hpc4 dec_2527
      (Or.inl ⟨hbge, pc_branch_fwd (idx := 2527) (off := 12) (target := 2530) (by decide) (by decide)⟩)
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_ld_ex (idx := 2530) (addr := elay.eb + 0) (by decide) hpc5 dec_2530
      (by rw [(hr5 .x5).trans hx5_4, sext12_zero, BitVec.add_zero, Nat.add_zero]) he0.1 he0.2.1 he0.2.2 (by decide)
    obtain ⟨s7, r7, hpc7, hm7, hr7⟩ := step_jalr_reg_ex (idx := 2531) (target := ret) (rs1 := .x1) (by decide) hpc6 dec_2531
      (by rw [hx1_6, rdW_of_mem_eq (hm5.trans hm4_s), hra_mem]) hret
    have hregs7 : FPRegs elay.toFPLayout s7 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr7 reg).trans ((hr6 reg hne).trans (hr5 reg))) hregs4
    exact ⟨s7, (hr_pre.thenDo (((GuardedRunsLe.of_exact r5).thenDo (GuardedRunsLe.of_exact r6)).thenDo (GuardedRunsLe.of_exact r7))).mono
        (by unfold cyEn128Up; omega) (by unfold cyEn128Up; omega),
      hregs7, fun h => by omega, fun _ => ⟨hpc7, hm7.trans (hm6.trans (hm5.trans hm4_s))⟩⟩

theorem run_en128_next {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr : Int} {s : State}
    (hr : r < FP_MAX_Q) (hxr_lo : -(2 ^ 126 : Int) ≤ xr) (hxr_hi : xr + 1 < 2 ^ 126)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128Next cyEn128Next ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemOnlyIn s sf (elay.xAddr r) (elay.xAddr r + 16) ∧
      getS sf (elay.xAddr r) 2 = xr + 1 := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have hx_ok := elay.xAddr_ok hr
  have htone2_ok : BufOk regions (elay.slot 20) 2 false :=
    ((elay.slot_ok (idx := 20) (w := 1) (by decide)).sub (off := 0) (n := 2) (by decide)).toRead
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2511) (addr := elay.sb + 240) (by decide) hpc dec_2511
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2512) (addr := elay.eb + 24) (by decide) hpc1 dec_2512
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_slli4_nat_ex (idx := 2513) (by decide) hpc2 dec_2513
    (by rw [hx6_2, rdW_of_mem_eq hm1, hcur]) (by omega) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (idx := 2514) (addr := elay.eb + 64) (by decide) hpc3 dec_2514
    (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2515) (by decide) hpc4 dec_2515
    (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx]) ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_addi_nat_ex (idx := 2516) (rd := .x11) (off := 0) (by decide) hpc5 dec_2516 hx10_5 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_6
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.2.2.2.2).trans ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1)))))) hregs
  obtain ⟨s7, r7, hpc7, hm7, hx12_7, hr7⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2517) (slot := 20) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc6 hregs6.hx18 hregs6.hx22 dec_2517 dec_2518 dec_2519
  obtain ⟨s8, r8, hpc8, hm8, hx13_8, hr8⟩ := step_li_nat_ex (idx := 2520) (rd := .x13) (rd_nat := 2) (by decide) hpc7 dec_2520 (by decide) (by decide) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2521) (target := lbl_bi_add) (rd := .x1) (by decide) hpc8 dec_2521
    (pc_jal_bwd (idx := 2521) (off := 2087600) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hregs9 : FPRegs elay.toFPLayout s9 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 reg hne.1).trans ((hr8 reg hne.2.2).trans (hr7 reg hne.2.1))) hregs6
  obtain ⟨s10, r10, hpc10, hreg10, hmem10, hadd10⟩ := run_bi_add hx_ok hx_ok.toRead htone2_ok
    (Or.inl rfl) (Or.inr (Or.inr (by simp [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc9 hx1_9
    (by rw [hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide), hx10_5]; rfl)
    (by rw [hr9 .x11 (by decide), hr8 .x11 (by decide), hr7 .x11 (by decide), hx11_6]; rfl)
    ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans hx12_7))
    ((hr9 .x13 (by decide)).trans hx13_8)
  have htone2 : getS s (elay.slot 20) 2 = 1 :=
    (getS_trunc_eq (by decide) (by decide) (fun _ _ => rfl) (by rw [htone]; decide) (by rw [htone]; decide)).trans htone
  have hxr_10 : getS s10 (elay.xAddr r) 2 = xr + 1 := by
    have h1 := getS_add_of_bi_add (by decide) hadd10
      (by rw [getS_of_mem_eq hm9_s, hxr_mem, getS_of_mem_eq hm9_s, htone2]; norm_num at hxr_lo ⊢; linarith)
      (by rw [getS_of_mem_eq hm9_s, hxr_mem, getS_of_mem_eq hm9_s, htone2]; norm_num at hxr_hi ⊢; linarith)
    rw [h1, getS_of_mem_eq hm9_s, hxr_mem, getS_of_mem_eq hm9_s, htone2]
  have hregs10 := fpRegs_of_leaf_st hreg10 hregs9
  obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_j_ex (idx := 2522) (target := lbl_en128_try) (by decide) hpc10 dec_2522
    (pc_jal_bwd (idx := 2522) (off := 2096472) (target := 2352) (by decide) (by decide) (by decide) (by decide))
  have hmem11 : MemOnlyIn s s11 (elay.xAddr r) (elay.xAddr r + 16) := fun addr ha hnr => by
    rw [rdW_of_mem_eq hm11, hmem10 addr ha (by simpa using hnr), rdW_of_mem_eq hm9_s]
  have hr_tot := (((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo
    (GuardedRunsLe.of_exact r8)).thenDo ((GuardedRunsLe.of_exact r9).thenDo r10)).thenDo (GuardedRunsLe.of_exact r11)
  exact ⟨s11, hr_tot.mono (by unfold cyEn128Next; omega) (by unfold cyEn128Next; omega),
    hpc11, FPRegs.of_sregs (fun reg _ => hr11 reg) hregs10, hmem11, by rw [getS_of_mem_eq hm11, hxr_10]⟩

private theorem getS_eq_of_rdW_eq {s1 s2 : State} {a1 a2 L : Nat}
    (h : ∀ w < L, rdW s1 (a1 + 8 * w) = rdW s2 (a2 + 8 * w)) :
    getS s1 a1 L = getS s2 a2 L := by
  have hu : getU s1 a1 L = getU s2 a2 L := by
    unfold getU
    exact Finset.sum_congr rfl fun w hw => by rw [h w (Finset.mem_range.mp hw)]
  unfold getS; rw [hu]

theorem run_en128_leaf {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b : Nat} {nz : Bool}
    {rem0 rem_0 bestRem : Int} {x : Nat → Int} {s : State}
    (hq_pos : 0 < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hrem0_nn : 0 ≤ rem0) (hrem0_lt : rem0 < 2 ^ (64 * FP_L_W - 1))
    (hrem_pos : 0 < rem_0) (hrem_le : rem_0 ≤ rem0)
    (hbr_nn : 0 ≤ bestRem) (hbr_le : bestRem ≤ rem0)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_leaf))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hx5 : s.getReg .x5 = BitVec.ofNat 64 elay.eb)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem0_mem : getS s elay.rem0Addr FP_L_W = rem0)
    (hrem_mem : getS s (elay.remAddr 0) FP_L_W = rem_0)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem)
    (hx_mem : ∀ t < b - a, getS s (elay.xAddr t) 2 = x t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128Leaf (b - a)) (cyEn128Leaf (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr =>
        EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) ∧
      (if nz ∧ rem0 - rem_0 < bestRem then
        getS sf elay.bestRemAddr FP_L_W = rem0 - rem_0 ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = x t)
      else
        getS sf elay.bestRemAddr FP_L_W = bestRem ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = getS s (elay.bestXAddr t) 2)) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he40w := elay.ehdr_ok.word (show 5 < 16 by decide)
  have he48 := elay.ehdr_ok.toRead.word (show 6 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he72 := elay.ehdr_ok.toRead.word (show 9 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have he104 := elay.ehdr_ok.toRead.word (show 13 < 16 by decide)
  have he112 := elay.ehdr_ok.toRead.word (show 14 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have hbr_ok := elay.bestRem_ok
  have hr0_ok := elay.rem0_ok
  have hrem0_ok := elay.remAddr_ok (r := 0) (Nat.zero_le _)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  by_cases hnz : nz = false
  · subst hnz
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 2480) (target := lbl_en128_next) (by decide) hpc dec_2480
      (Or.inl ⟨by rw [hx28, getReg_x0]; rfl, pc_branch_fwd (idx := 2480) (off := 124) (target := 2511) (by decide) (by decide)⟩)
    refine ⟨s1, (GuardedRunsLe.of_exact r1).mono (by unfold cyEn128Leaf; omega) (by unfold cyEn128Leaf; omega),
      hpc1, FPRegs.of_sregs (fun reg _ => hr1 reg) hregs, MemExcept.of_mem_eq hm1 _, ?_⟩
    simp only [Bool.false_eq_true, false_and, ↓reduceIte]
    exact ⟨by rw [getS_of_mem_eq hm1, hbr_mem], fun t _ => getS_of_mem_eq hm1 _ _⟩
  · have hnz_t : nz = true := by cases nz <;> simp_all
    subst hnz_t
    obtain ⟨s1, r1, hpc1, hm1, hr1⟩ := step_beq_ex (idx := 2480) (target := 2481) (by decide) hpc dec_2480
      (Or.inr ⟨by rw [hx28, getReg_x0]; decide, rfl⟩)
    -- 2481..2487: bi_sub(slot 14, rem0Addr, remAddr 0, FP_L_W)
    obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2481) (slot := 14) (rd := .x10)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc1 ((hr1 .x18).trans hregs.hx18) ((hr1 .x22).trans hregs.hx22)
      dec_2481 dec_2482 dec_2483
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_ld_ex (idx := 2484) (addr := elay.eb + 112) (by decide) hpc2 dec_2484
      (by rw [(hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5), show (112 : BitVec 12) = BitVec.ofNat 12 112 from rfl, bv64_add_sext12_nat (by decide)])
      he112.1 he112.2.1 he112.2.2 (by decide)
    obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_ld_ex (idx := 2485) (addr := elay.eb + 96) (by decide) hpc3 dec_2485
      (by rw [(hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans ((hr1 .x5).trans hx5)), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
      he96.1 he96.2.1 he96.2.2 (by decide)
    obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 2486) (rd := .x13) (off := 0) (by decide) hpc4 dec_2486
      ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans ((hr1 .x9).trans hregs.hx9)))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx13_5
    obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 2487) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc5 dec_2487
      (pc_jal_bwd (idx := 2487) (off := 2087808) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr6 reg hne.1).trans ((hr5 reg hne.2.2.2.2).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg)))))) hregs
    obtain ⟨s7, r7, hpc7, hreg7, hmem7, hsub7⟩ := run_bi_sub htse_ok hr0_ok.toRead hrem0_ok.toRead
      (Or.inr (Or.inl (by simp [EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
      (Or.inr (Or.inl (by simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
      (by decide) (by omega) hpc6 hx1_6
      ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
      (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_3, rdW_of_mem_eq (hm2.trans hm1), hptrs.hpr0])
      (by rw [hr6 .x12 (by decide), hr5 .x12 (by decide), hx12_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hprem]; simp [EnumLayout.remAddr])
      ((hr6 .x13 (by decide)).trans hx13_5)
    have htse_7 : getS s7 (elay.slot 14) FP_L_W = rem0 - rem_0 := by
      have h1 := getS_sub_of_mod (by decide) hsub7
        (by rw [getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]; omega)
        (by rw [getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]; omega)
      rw [h1, getS_of_mem_eq hm6_s, hrem0_mem, getS_of_mem_eq hm6_s, hrem_mem]
    have hregs7 := fpRegs_of_leaf_st hreg7 hregs6
    have hmem7_s : MemExcept s s7 (EnumScratchMod elay) :=
      (MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
          by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩)))
    have hptrs7 : EnumPtrs elay a b s7 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs (hmem7_s.mono fun _ h => Or.inl h)
    -- 2488..2494: bi_cmp_s(slot 14, bestRemAddr, FP_L_W)
    obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2488) (slot := 14) (rd := .x10)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2488 dec_2489 dec_2490
    obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ := step_ld_ex (idx := 2491) (addr := elay.sb + 240) (by decide) hpc8 dec_2491
      (by rw [(hr8 .x21 (by decide)).trans hregs7.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_9v : s9.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_9, rdW_of_mem_eq hm8, hptrs7.heb]
    obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_ld_ex (idx := 2492) (addr := elay.eb + 104) (by decide) hpc9 dec_2492
      (by rw [hx5_9v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he104.1 he104.2.1 he104.2.2 (by decide)
    obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_addi_nat_ex (idx := 2493) (rd := .x12) (off := 0) (by decide) hpc10 dec_2493
      ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))) (by decide) (by decide) (by decide)
    rw [Nat.add_zero] at hx12_11
    obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2494) (target := lbl_bi_cmp_s) (rd := .x1) (by decide) hpc11 dec_2494
      (pc_jal_bwd (idx := 2494) (off := 2087900) (target := 181) (by decide) (by decide) (by decide) (by decide)) (by decide)
    have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
    have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr12 reg hne.1).trans ((hr11 reg hne.2.2.2.2).trans ((hr10 reg hne.2.2.2.1).trans ((hr9 reg hne.2.1).trans (hr8 reg hne.2.2.1))))) hregs7
    obtain ⟨s13, r13, hpc13, hm13, hreg13, hcmp13⟩ := run_bi_cmp_s htse_ok.toRead hbr_ok.toRead (by decide) (by decide) (by omega) hpc12 hx1_12
      ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))
      (by rw [hr12 .x11 (by decide), hr11 .x11 (by decide), hx11_10, rdW_of_mem_eq (hm9.trans hm8), hptrs7.hpbr])
      ((hr12 .x12 (by decide)).trans hx12_11)
    have hm13_7 : s13.mem = s7.mem := hm13.trans hm12_7
    have hregs13 : FPRegs elay.toFPLayout s13 := FPRegs.of_sregs (fun reg hmem => by
      have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
      exact hreg13 reg hleaf.1 hleaf.2) hregs12
    have hbr_7 : getS s7 elay.bestRemAddr FP_L_W = bestRem :=
      (hmem7_s.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h
        simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with h|h|h|h <;> omega)).trans hbr_mem
    have hcmp_v : s13.getReg .x10 = (if rem0 - rem_0 < bestRem then BitVec.ofInt 64 (-1) else if bestRem < rem0 - rem_0 then 1#64 else 0#64) := by
      rw [hcmp13, getS_of_mem_eq hm12_7, htse_7, getS_of_mem_eq hm12_7, hbr_7]
    have hr_p1 := ((((((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo ((GuardedRunsLe.of_exact r6).thenDo r7)).thenDo
      (((((r8.thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13)
    by_cases himp : rem0 - rem_0 < bestRem
    · have hslt : BitVec.slt (s13.getReg .x10) (s13.getReg .x0) = true := by rw [hcmp_v, if_pos himp, getReg_x0]; decide
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bge_ex (idx := 2495) (target := 2496) (by decide) hpc13 dec_2495 (Or.inr ⟨hslt, rfl⟩)
      -- 2496..2502: bi_copy(bestRemAddr, slot 14, FP_L_W)
      obtain ⟨s15, r15, hpc15, hm15, hx5_15, hr15⟩ := step_ld_ex (idx := 2496) (addr := elay.sb + 240) (by decide) hpc14 dec_2496
        (by rw [(hr14 .x21).trans hregs13.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
      have hx5_15v : s15.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_15, rdW_of_mem_eq (hm14.trans hm13_7), hptrs7.heb]
      obtain ⟨s16, r16, hpc16, hm16, hx10_16, hr16⟩ := step_ld_ex (idx := 2497) (addr := elay.eb + 104) (by decide) hpc15 dec_2497
        (by rw [hx5_15v, show (104 : BitVec 12) = BitVec.ofNat 12 104 from rfl, bv64_add_sext12_nat (by decide)]) he104.1 he104.2.1 he104.2.2 (by decide)
      have hregs16 : FPRegs elay.toFPLayout s16 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x5 ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr16 reg hne.2).trans ((hr15 reg hne.1).trans (hr14 reg))) hregs13
      obtain ⟨s17, r17, hpc17, hm17, hx11_17, hr17⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2498) (slot := 14) (rd := .x11)
        (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc16 hregs16.hx18 hregs16.hx22 dec_2498 dec_2499 dec_2500
      obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_addi_nat_ex (idx := 2501) (rd := .x12) (off := 0) (by decide) hpc17 dec_2501
        ((hr17 .x9 (by decide)).trans hregs16.hx9) (by decide) (by decide) (by decide)
      rw [Nat.add_zero] at hx12_18
      obtain ⟨s19, r19, hpc19, hm19, hx1_19, hr19⟩ := step_jal_ex (idx := 2502) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc18 dec_2502
        (pc_jal_bwd (idx := 2502) (off := 2087540) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hm19_7 : s19.mem = s7.mem := hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans (hm14.trans hm13_7)))))
      have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr19 reg hne.1).trans ((hr18 reg hne.2.2).trans (hr17 reg hne.2.1))) hregs16
      obtain ⟨s20, r20, hpc20, hreg20, hmem20, _, hbr20⟩ := run_bi_copy hbr_ok htse_ok.toRead
        (Or.inr (Or.inr (by simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
        (by decide) (by omega) hpc19 hx1_19
        (by rw [hr19 .x10 (by decide), hr18 .x10 (by decide), hr17 .x10 (by decide), hx10_16, rdW_of_mem_eq (hm15.trans (hm14.trans hm13_7)), hptrs7.hpbr])
        ((hr19 .x11 (by decide)).trans ((hr18 .x11 (by decide)).trans hx11_17))
        ((hr19 .x12 (by decide)).trans hx12_18)
      have hbr20' : getS s20 elay.bestRemAddr FP_L_W = rem0 - rem_0 := by rw [hbr20, getS_of_mem_eq hm19_7, htse_7]
      have hregs20 := fpRegs_of_leaf_st hreg20 hregs19
      have hmem20_7 : MemExcept s7 s20 (fun addr => InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W)) :=
        (MemExcept.of_mem_eq hm19_7 _).trans (MemExcept.of_memOnlyIn_range hmem20)
      have hptrs20 : EnumPtrs elay a b s20 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs7
        (hmem20_7.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))))))
      -- 2503..2510: eb[40] := 1; bi_copy(bestXBase, xBase, 2*q)
      obtain ⟨s21, r21, hpc21, hm21, hx5_21, hr21⟩ := step_ld_ex (idx := 2503) (addr := elay.sb + 240) (by decide) hpc20 dec_2503
        (by rw [hregs20.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
      have hx5_21v : s21.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_21.trans hptrs20.heb
      obtain ⟨s22, r22, hpc22, hm22, hx6_22, hr22⟩ := step_li_nat_ex (idx := 2504) (rd := .x6) (rd_nat := 1) (by decide) hpc21 dec_2504 (by decide) (by decide) (by decide)
      obtain ⟨s23, r23, hpc23, _, hfr23, hr23⟩ := step_sd_ex (idx := 2505) (addr := elay.eb + 40) (by decide) hpc22 dec_2505
        (by rw [(hr22 .x5 (by decide)).trans hx5_21v, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)]) he40w.1 he40w.2.1 he40w.2.2
      have hx5_23 : s23.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr23 .x5).trans ((hr22 .x5 (by decide)).trans hx5_21v)
      have hmem23_20 : MemExcept s20 s23 (fun addr => addr = elay.eb + 40) := fun addr ha hne => by
        rw [hfr23 addr ha hne, rdW_of_mem_eq (hm22.trans hm21)]
      have hptrs23 : EnumPtrs elay a b s23 := enumPtrs_of_levelMod (r := 0) (by decide) hptrs20
        (hmem23_20.mono fun _ h => Or.inr (Or.inr (Or.inr (Or.inl h))))
      obtain ⟨s24, r24, hpc24, hm24, hx10_24, hr24⟩ := step_ld_ex (idx := 2506) (addr := elay.eb + 72) (by decide) hpc23 dec_2506
        (by rw [hx5_23, show (72 : BitVec 12) = BitVec.ofNat 12 72 from rfl, bv64_add_sext12_nat (by decide)]) he72.1 he72.2.1 he72.2.2 (by decide)
      obtain ⟨s25, r25, hpc25, hm25, hx11_25, hr25⟩ := step_ld_ex (idx := 2507) (addr := elay.eb + 64) (by decide) hpc24 dec_2507
        (by rw [(hr24 .x5 (by decide)).trans hx5_23, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he64.1 he64.2.1 he64.2.2 (by decide)
      obtain ⟨s26, r26, hpc26, hm26, hx12_26, hr26⟩ := step_ld_ex (idx := 2508) (addr := elay.eb + 48) (by decide) hpc25 dec_2508
        (by rw [(hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans hx5_23), show (48 : BitVec 12) = BitVec.ofNat 12 48 from rfl, bv64_add_sext12_nat (by decide)])
        he48.1 he48.2.1 he48.2.2 (by decide)
      obtain ⟨s27, r27, hpc27, hm27, hx12_27, hr27⟩ := step_slli1_nat_ex (idx := 2509) (by decide) hpc26 dec_2509
        (by rw [hx12_26, rdW_of_mem_eq (hm25.trans hm24), hptrs23.hq]) (by omega) (by decide)
      obtain ⟨s28, r28, hpc28, hm28, hx1_28, hr28⟩ := step_jal_ex (idx := 2510) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc27 dec_2510
        (pc_jal_bwd (idx := 2510) (off := 2087508) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
      have hm28_23 : s28.mem = s23.mem := hm28.trans (hm27.trans (hm26.trans (hm25.trans hm24)))
      have hregs28 : FPRegs elay.toFPLayout s28 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
          rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr28 reg hne.1).trans ((hr27 reg hne.2.2.2.2.2).trans ((hr26 reg hne.2.2.2.2.2).trans ((hr25 reg hne.2.2.2.2.1).trans
          ((hr24 reg hne.2.2.2.1).trans ((hr23 reg).trans ((hr22 reg hne.2.2.1).trans (hr21 reg hne.2.1)))))))) hregs20
      have hbx_sub := elay.bestXArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)
      have hx_sub := (elay.xArr_ok.sub (off := 0) (n := 2 * (b - a)) (by omega)).toRead
      obtain ⟨s29, r29, hpc29, hreg29, hmem29, hcp29, _⟩ := run_bi_copy hbx_sub hx_sub
        (Or.inr (Or.inr (by simp [EnumLayout.bestXBase]; omega))) (by omega) (by omega) hpc28 hx1_28
        (by rw [hr28 .x10 (by decide), hr27 .x10 (by decide), hr26 .x10 (by decide), hr25 .x10 (by decide), hx10_24, hptrs23.hpbx]; rfl)
        (by rw [hr28 .x11 (by decide), hr27 .x11 (by decide), hr26 .x11 (by decide), hx11_25, rdW_of_mem_eq hm24, hptrs23.hpx]; rfl)
        ((hr28 .x12 (by decide)).trans hx12_27)
      have hregs29 := fpRegs_of_leaf_st hreg29 hregs28
      have hmem29_23 : MemExcept s23 s29 (fun addr => InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (MemExcept.of_mem_eq hm28_23 _).trans ((MemExcept.of_memOnlyIn_range hmem29).mono fun addr h => by unfold InRange at h ⊢; omega)
      have hmem29_s : MemExcept s s29 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (((hmem7_s.mono fun _ h => Or.inl h).trans (hmem20_7.mono fun _ h => Or.inr (Or.inr (Or.inl h)))).trans
          (hmem23_20.mono fun _ h => Or.inr (Or.inl h))).trans (hmem29_23.mono fun _ h => Or.inr (Or.inr (Or.inr h)))
      have hr_p2 := (((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo r17).thenDo
        ((GuardedRunsLe.of_exact r18).thenDo ((GuardedRunsLe.of_exact r19).thenDo r20))).thenDo
        ((((((((GuardedRunsLe.of_exact r21).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
          (GuardedRunsLe.of_exact r24)).thenDo (GuardedRunsLe.of_exact r25)).thenDo (GuardedRunsLe.of_exact r26)).thenDo
          (GuardedRunsLe.of_exact r27)).thenDo ((GuardedRunsLe.of_exact r28).thenDo r29))
      refine ⟨s29, (hr_p1.thenDo hr_p2).mono (by unfold cyEn128Leaf; omega) (by unfold cyEn128Leaf; omega),
        hpc29, hregs29, hmem29_s, ?_⟩
      simp only [true_and, himp, ↓reduceIte]
      refine ⟨?_, fun t ht => ?_⟩
      · rw [hmem29_23.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
              unfold InRange at h; simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase] at h; omega),
            hmem23_20.getS_eq hbr_ok.lt_pow64 (fun w hw h => by
              simp [EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h; omega),
            hbr20']
      · have hcp_w := rdW_eq_of_getU_eq hcp29
        have heq_t : getS s29 (elay.bestXAddr t) 2 = getS s28 (elay.xAddr t) 2 :=
          getS_eq_of_rdW_eq fun w hw => by
            have h1 := hcp_w (2 * t + w) (by omega)
            simp only [EnumLayout.bestXAddr, EnumLayout.xAddr, show 8 * (2 * t + w) = 16 * t + 8 * w by ring, Nat.mul_zero, Nat.zero_add, Nat.add_assoc] at h1 ⊢
            exact h1
        rw [heq_t, getS_of_mem_eq hm28_23,
            hmem23_20.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by simp [EnumLayout.xAddr, EnumLayout.xBase] at h; omega),
            hmem20_7.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
              unfold InRange at h; simp [EnumLayout.xAddr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase] at h; omega),
            hmem7_s.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
              unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
              rcases h with h|h|h|h <;> omega),
            hx_mem t ht]
    · have hbge : ¬ BitVec.slt (s13.getReg .x10) (s13.getReg .x0) := by
        rw [hcmp_v, if_neg himp, getReg_x0]; split_ifs <;> decide
      obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bge_ex (idx := 2495) (target := lbl_en128_next) (by decide) hpc13 dec_2495
        (Or.inl ⟨hbge, pc_branch_fwd (idx := 2495) (off := 64) (target := 2511) (by decide) (by decide)⟩)
      have hmem14_s : MemExcept s s14 (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (hmem7_s.mono fun _ h => Or.inl h).trans (MemExcept.of_mem_eq (hm14.trans hm13_7) _)
      refine ⟨s14, (hr_p1.thenDo (GuardedRunsLe.of_exact r14)).mono (by unfold cyEn128Leaf; omega) (by unfold cyEn128Leaf; omega),
        hpc14, FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13, hmem14_s, ?_⟩
      simp only [true_and, himp, ↓reduceIte]
      refine ⟨by rw [getS_of_mem_eq (hm14.trans hm13_7), hbr_7], fun t ht => ?_⟩
      rw [getS_of_mem_eq (hm14.trans hm13_7), hmem7_s.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
        unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
        rcases h with h|h|h|h <;> omega)]

/-! ## Section 3: `run_en128_try_exit` (`2352..2365 → 2523`) & `run_en128_try_body` (`2352..2479`) -/

/-- Check `hiArr[r] < xArr[r]` (`2352..2365`) on 2-limb signed `int128` entries! -/
private theorem run_en128_try_cmp {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi : Int} {s : State}
    (hr : r < FP_MAX_Q)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi) :
    ∃ sf : State, GuardedRunsLe regions s sf 14 14 ∧
      sf.mem = s.mem ∧
      FPRegs elay.toFPLayout sf ∧
      sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
      sf.getReg .x6 = BitVec.ofNat 64 r ∧
      (hi < xr → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_up)) ∧
      (xr ≤ hi → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try_go)) := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he80 := elay.ehdr_ok.toRead.word (show 10 < 16 by decide)
  have hx_ok := elay.xAddr_ok hr
  have hhi_ok := elay.hiAddr_ok hr
  have hx_w0 := hx_ok.toRead.word (show 0 < 2 by decide)
  have hx_w1 := hx_ok.toRead.word (show 1 < 2 by decide)
  have hhi_w0 := hhi_ok.toRead.word (show 0 < 2 by decide)
  have hhi_w1 := hhi_ok.toRead.word (show 1 < 2 by decide)
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ := step_ld_ex (idx := 2352) (addr := elay.sb + 240) (by decide) hpc dec_2352
    (by rw [hregs.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_1v : s1.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_1.trans hptrs.heb
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ := step_ld_ex (idx := 2353) (addr := elay.eb + 24) (by decide) hpc1 dec_2353
    (by rw [hx5_1v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  have hx6_2v : s2.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_2, rdW_of_mem_eq hm1, hcur]
  obtain ⟨s3, r3, hpc3, hm3, hx7_3, hr3⟩ := step_slli4_nat_ex (idx := 2354) (by decide) hpc2 dec_2354 hx6_2v (by omega) (by decide)
  have hx5_3 : s3.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1v)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_ld_ex (idx := 2355) (addr := elay.eb + 64) (by decide) hpc3 dec_2355
    (by rw [hx5_3, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]) he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_add_nat_ex (idx := 2356) (by decide) hpc4 dec_2356
    (by rw [hx10_4, rdW_of_mem_eq (hm3.trans (hm2.trans hm1)), hptrs.hpx]) ((hr4 .x7 (by decide)).trans hx7_3) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx11_6, hr6⟩ := step_ld_ex (idx := 2357) (addr := elay.eb + 80) (by decide) hpc5 dec_2357
    (by rw [(hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3), show (80 : BitVec 12) = BitVec.ofNat 12 80 from rfl, bv64_add_sext12_nat (by decide)])
    he80.1 he80.2.1 he80.2.2 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_add_nat_ex (idx := 2358) (by decide) hpc6 dec_2358
    (by rw [hx11_6, rdW_of_mem_eq (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))), hptrs.hphi])
    ((hr6 .x7 (by decide)).trans ((hr5 .x7 (by decide)).trans ((hr4 .x7 (by decide)).trans hx7_3))) (by decide)
  have hx10_7 : s7.getReg .x10 = BitVec.ofNat 64 (elay.xAddr r) := (hr7 .x10 (by decide)).trans ((hr6 .x10 (by decide)).trans hx10_5)
  obtain ⟨s8, r8, hpc8, hm8, hx28_8, hr8⟩ := step_ld_ex (idx := 2359) (addr := elay.xAddr r + 8) (by decide) hpc7 dec_2359
    (by rw [hx10_7, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) hx_w1.1 hx_w1.2.1 hx_w1.2.2 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx29_9, hr9⟩ := step_ld_ex (idx := 2360) (addr := elay.hiAddr r + 8) (by decide) hpc8 dec_2360
    (by rw [(hr8 .x11 (by decide)).trans hx11_7, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
    hhi_w1.1 hhi_w1.2.1 hhi_w1.2.2 (by decide)
  have hm9_s : s9.mem = s.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hregs9 : FPRegs elay.toFPLayout s9 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x28 ∧ reg ≠ .x29 := by
      rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr9 reg hne.2.2.2.2.2.2).trans ((hr8 reg hne.2.2.2.2.2.1).trans ((hr7 reg hne.2.2.2.2.1).trans ((hr6 reg hne.2.2.2.2.1).trans
      ((hr5 reg hne.2.2.2.1).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans ((hr2 reg hne.2.1).trans (hr1 reg hne.1))))))))) hregs
  have hx5_9 : s9.getReg .x5 = BitVec.ofNat 64 elay.eb :=
    (hr9 .x5 (by decide)).trans ((hr8 .x5 (by decide)).trans ((hr7 .x5 (by decide)).trans ((hr6 .x5 (by decide)).trans ((hr5 .x5 (by decide)).trans ((hr4 .x5 (by decide)).trans hx5_3)))))
  have hx6_9 : s9.getReg .x6 = BitVec.ofNat 64 r :=
    (hr9 .x6 (by decide)).trans ((hr8 .x6 (by decide)).trans ((hr7 .x6 (by decide)).trans ((hr6 .x6 (by decide)).trans ((hr5 .x6 (by decide)).trans ((hr4 .x6 (by decide)).trans ((hr3 .x6 (by decide)).trans hx6_2v))))))
  have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 (elay.xAddr r) := (hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans hx10_7)
  have hx11_9 : s9.getReg .x11 = BitVec.ofNat 64 (elay.hiAddr r) := (hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7)
  have hx28_9 : s9.getReg .x28 = rdW s (elay.xAddr r + 8) := by rw [hr9 .x28 (by decide), hx28_8, rdW_of_mem_eq (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))]
  have hx29_9 : s9.getReg .x29 = rdW s (elay.hiAddr r + 8) := by rw [hx29_9, rdW_of_mem_eq (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))]
  have hr_pre := ((((((((GuardedRunsLe.of_exact r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo
    (GuardedRunsLe.of_exact r7)).thenDo (GuardedRunsLe.of_exact r8)).thenDo (GuardedRunsLe.of_exact r9)
  have hlt_iff : hi < xr ↔ BitVec.slt (rdW s (elay.hiAddr r + 8)) (rdW s (elay.xAddr r + 8)) = true ∨
      (rdW s (elay.hiAddr r + 8) = rdW s (elay.xAddr r + 8) ∧ BitVec.ult (rdW s (elay.hiAddr r)) (rdW s (elay.xAddr r)) = true) := by
    rw [← hhi_mem, ← hxr_mem]; exact getS2_lt_iff s (elay.hiAddr r) (elay.xAddr r)
  by_cases hhi_lt : BitVec.slt (rdW s (elay.hiAddr r + 8)) (rdW s (elay.xAddr r + 8)) = true
  · obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2361) (target := lbl_en128_up) (by decide) hpc9 dec_2361
      (Or.inl ⟨by rw [hx29_9, hx28_9]; exact hhi_lt, pc_branch_fwd (idx := 2361) (off := 648) (target := 2523) (by decide) (by decide)⟩)
    have hgt : hi < xr := hlt_iff.mpr (Or.inl hhi_lt)
    exact ⟨s10, (hr_pre.thenDo (GuardedRunsLe.of_exact r10)).mono (by omega) (by omega), hm10.trans hm9_s,
      FPRegs.of_sregs (fun reg _ => hr10 reg) hregs9, (hr10 .x5).trans hx5_9, (hr10 .x6).trans hx6_9, fun _ => hpc10, fun h => by omega⟩
  · obtain ⟨s10, r10, hpc10, hm10, hr10⟩ := step_blt_ex (idx := 2361) (target := 2362) (by decide) hpc9 dec_2361
      (Or.inr ⟨by rw [hx29_9, hx28_9]; exact hhi_lt, rfl⟩)
    by_cases hxr_lt : BitVec.slt (rdW s (elay.xAddr r + 8)) (rdW s (elay.hiAddr r + 8)) = true
    · obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2362) (target := lbl_en128_try_go) (by decide) hpc10 dec_2362
        (Or.inl ⟨by rw [hr10 .x28, hr10 .x29, hx28_9, hx29_9]; exact hxr_lt, pc_branch_fwd (idx := 2362) (off := 16) (target := 2366) (by decide) (by decide)⟩)
      have hle : xr ≤ hi := by
        have h1 := BitVec.slt_iff_toInt_lt.mp hxr_lt
        have hne : rdW s (elay.hiAddr r + 8) ≠ rdW s (elay.xAddr r + 8) := fun heq => by rw [heq] at h1; omega
        by_contra hnot; rcases hlt_iff.mp (by omega) with h | ⟨h, _⟩
        · exact hhi_lt h
        · exact hne h
      exact ⟨s11, ((hr_pre.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega),
        hm11.trans (hm10.trans hm9_s), FPRegs.of_sregs (fun reg _ => (hr11 reg).trans (hr10 reg)) hregs9,
        (hr11 .x5).trans ((hr10 .x5).trans hx5_9), (hr11 .x6).trans ((hr10 .x6).trans hx6_9), fun h => by omega, fun _ => hpc11⟩
    · have hhi_eq : rdW s (elay.hiAddr r + 8) = rdW s (elay.xAddr r + 8) := by
        apply BitVec.eq_of_toInt_eq
        rw [BitVec.slt_iff_toInt_lt] at hhi_lt hxr_lt; omega
      obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2362) (target := 2363) (by decide) hpc10 dec_2362
        (Or.inr ⟨by rw [hr10 .x28, hr10 .x29, hx28_9, hx29_9]; exact hxr_lt, rfl⟩)
      obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ := step_ld_ex (idx := 2363) (addr := elay.xAddr r) (by decide) hpc11 dec_2363
        (by rw [(hr11 .x10).trans ((hr10 .x10).trans hx10_9), sext12_zero, BitVec.add_zero]) hx_w0.1 hx_w0.2.1 hx_w0.2.2 (by decide)
      obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ := step_ld_ex (idx := 2364) (addr := elay.hiAddr r) (by decide) hpc12 dec_2364
        (by rw [(hr12 .x11 (by decide)).trans ((hr11 .x11).trans ((hr10 .x11).trans hx11_9)), sext12_zero, BitVec.add_zero])
        hhi_w0.1 hhi_w0.2.1 hhi_w0.2.2 (by decide)
      have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9_s)))
      have hx28_13 : s13.getReg .x28 = rdW s (elay.xAddr r) := by rw [hr13 .x28 (by decide), hx28_12, rdW_of_mem_eq (hm11.trans (hm10.trans hm9_s))]
      have hx29_13v : s13.getReg .x29 = rdW s (elay.hiAddr r) := by rw [hx29_13, rdW_of_mem_eq (hm12.trans (hm11.trans (hm10.trans hm9_s)))]
      have hregs13 : FPRegs elay.toFPLayout s13 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x28 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr13 reg hne.2).trans ((hr12 reg hne.1).trans ((hr11 reg).trans (hr10 reg)))) hregs9
      have hx5_13 : s13.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr13 .x5 (by decide)).trans ((hr12 .x5 (by decide)).trans ((hr11 .x5).trans ((hr10 .x5).trans hx5_9)))
      have hx6_13 : s13.getReg .x6 = BitVec.ofNat 64 r := (hr13 .x6 (by decide)).trans ((hr12 .x6 (by decide)).trans ((hr11 .x6).trans ((hr10 .x6).trans hx6_9)))
      have hr_mid := (((hr_pre.thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)
      by_cases hlo_lt : BitVec.ult (rdW s (elay.hiAddr r)) (rdW s (elay.xAddr r)) = true
      · obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bltu_ex (idx := 2365) (target := lbl_en128_up) (by decide) hpc13 dec_2365
          (Or.inl ⟨by rw [hx29_13v, hx28_13]; exact hlo_lt, pc_branch_fwd (idx := 2365) (off := 632) (target := 2523) (by decide) (by decide)⟩)
        have hgt : hi < xr := hlt_iff.mpr (Or.inr ⟨hhi_eq, hlo_lt⟩)
        exact ⟨s14, (hr_mid.thenDo (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega), hm14.trans hm13_s,
          FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13, (hr14 .x5).trans hx5_13, (hr14 .x6).trans hx6_13, fun _ => hpc14, fun h => by omega⟩
      · obtain ⟨s14, r14, hpc14, hm14, hr14⟩ := step_bltu_ex (idx := 2365) (target := lbl_en128_try_go) (by decide) hpc13 dec_2365
          (Or.inr ⟨by rw [hx29_13v, hx28_13]; exact Bool.eq_false_iff.mpr hlo_lt, rfl⟩)
        have hle : xr ≤ hi := by
          by_contra hnot; rcases hlt_iff.mp (by omega) with h | ⟨_, h⟩
          · exact hhi_lt h
          · exact hlo_lt h
        exact ⟨s14, (hr_mid.thenDo (GuardedRunsLe.of_exact r14)).mono (by omega) (by omega), hm14.trans hm13_s,
          FPRegs.of_sregs (fun reg _ => hr14 reg) hregs13, (hr14 .x5).trans hx5_13, (hr14 .x6).trans hx6_13, fun h => by omega, fun _ => hpc14⟩

theorem run_en128_try_exit {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi : Int} {s : State}
    (hr : r < FP_MAX_Q) (hgt : hi < xr)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi) :
    ∃ sf : State, GuardedRunsLe regions s sf 14 14 ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_up) ∧
      FPRegs elay.toFPLayout sf ∧
      sf.mem = s.mem := by
  obtain ⟨sf, rf, hmf, hregsf, _, _, hlt, _⟩ := run_en128_try_cmp elay hr hpc hregs hptrs hcur hxr_mem hhi_mem
  exact ⟨sf, rf, hlt hgt, hregsf, hmf⟩

/-- Part 1 of `en128_try` body (`2352..2394 → 2395`): computes `slot 14 = sj + xr * 2^P`. -/
private theorem run_en128_try_u {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hle : xr ≤ hi)
    (hbnd : Try128ArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj) :
    ∃ sf : State, GuardedRunsLe regions s sf
        (75 + (3 + 8 * FP_L_W) + (7 + 9 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS)))
        (75 + (3 + 8 * FP_L_W) + (7 + 9 * (FP_L_W - FP_P_WORDS)) + (4 + 15 * (FP_L_W - FP_P_WORDS))) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2395) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (EnumScratchMod elay) ∧
      getS sf (elay.slot 14) FP_L_W = fpU128 sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he120 := elay.ehdr_ok.toRead.word (show 15 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have htse_hi_ok : BufOk regions (elay.slot 14 + 512) 30 true := by
    have h := htse_ok.sub (off := 64) (n := 30) (by decide); simpa [show 8 * 64 = 512 by decide] using h
  have htsf_hi_ok : BufOk regions (elay.slot 15) 30 true := htsf_ok.sub (off := 0) (n := 30) (by decide)
  have hsj_ok := elay.sjAddr_ok (r := r) (by omega)
  have hx_ok := elay.xAddr_ok (r := r) (by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  obtain ⟨s0, r0, hm0, hregs0, hx5_0, hx6_0, _, hgo⟩ := run_en128_try_cmp elay (by omega) hpc hregs hptrs hcur hxr_mem hhi_mem
  have hpc0 := hgo hle
  -- 2366..2373: bi_copy(slot 14, sjAddr r, FP_L_W)
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ := step_mul_nat_ex (idx := 2366) (by decide) hpc0 dec_2366 hx6_0 hregs0.hx18 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx11_2, hr2⟩ := step_ld_ex (idx := 2367) (addr := elay.eb + 120) (by decide) hpc1 dec_2367
    (by rw [(hr1 .x5 (by decide)).trans hx5_0, show (120 : BitVec 12) = BitVec.ofNat 12 120 from rfl, bv64_add_sext12_nat (by decide)]) he120.1 he120.2.1 he120.2.2 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_add_nat_ex (idx := 2368) (by decide) hpc2 dec_2368
    (by rw [hx11_2, rdW_of_mem_eq (hm1.trans hm0), hptrs.hpsj]) ((hr2 .x7 (by decide)).trans hx7_1) (by decide)
  have hregs3 : FPRegs elay.toFPLayout s3 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x7 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr3 reg hne.2).trans ((hr2 reg hne.2).trans (hr1 reg hne.1))) hregs0
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2369) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc3 hregs3.hx18 hregs3.hx22 dec_2369 dec_2370 dec_2371
  obtain ⟨s5, r5, hpc5, hm5, hx12_5, hr5⟩ := step_addi_nat_ex (idx := 2372) (rd := .x12) (off := 0) (by decide) hpc4 dec_2372
    ((hr4 .x9 (by decide)).trans hregs3.hx9) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_5
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 2373) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc5 dec_2373
    (pc_jal_bwd (idx := 2373) (off := 2088056) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm6_s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans (hm1.trans hm0)))))
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.1).trans ((hr5 reg hne.2.2).trans (hr4 reg hne.2.1))) hregs3
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, _, hsj7⟩ := run_bi_copy htse_ok hsj_ok.toRead
    (Or.inr (Or.inl (by simp [EnumLayout.sjAddr, EnumLayout.sjBase, EnumLayout.rem0Addr, EnumLayout.bestRemAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans hx10_4))
    (by rw [hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_3]; rfl)
    ((hr6 .x12 (by decide)).trans hx12_5)
  have htse_7 : getS s7 (elay.slot 14) FP_L_W = sj := by rw [hsj7, getS_of_mem_eq hm6_s, hsj_mem]
  have hregs7 := fpRegs_of_leaf_st hreg7 hregs6
  have hmem7_s : MemExcept s s7 (EnumScratchMod elay) :=
    (MemExcept.of_mem_eq hm6_s _).trans ((MemExcept.of_memOnlyIn_range hmem7).mono fun addr h =>
      Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
        by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩)))
  have hptrs7 : EnumPtrs elay a b s7 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem7_s.mono fun _ h => Or.inl h)
  have hcur7 : rdW s7 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem7_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  -- 2374..2384: bi_sext(slot 15, xAddr r, 2, 30)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ := step_ld_ex (idx := 2374) (addr := elay.sb + 240) (by decide) hpc7 dec_2374
    (by rw [hregs7.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_8v : s8.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_8.trans hptrs7.heb
  obtain ⟨s9, r9, hpc9, hm9, hx6_9, hr9⟩ := step_ld_ex (idx := 2375) (addr := elay.eb + 24) (by decide) hpc8 dec_2375
    (by rw [hx5_8v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx7_10, hr10⟩ := step_slli4_nat_ex (idx := 2376) (by decide) hpc9 dec_2376
    (by rw [hx6_9, rdW_of_mem_eq hm8, hcur7]) (by omega) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ := step_ld_ex (idx := 2377) (addr := elay.eb + 64) (by decide) hpc10 dec_2377
    (by rw [(hr10 .x5 (by decide)).trans ((hr9 .x5 (by decide)).trans hx5_8v), show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
    he64.1 he64.2.1 he64.2.2 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx11_12, hr12⟩ := step_add_nat_ex (idx := 2378) (by decide) hpc11 dec_2378
    (by rw [hx11_11, rdW_of_mem_eq (hm10.trans (hm9.trans hm8)), hptrs7.hpx]) ((hr11 .x7 (by decide)).trans hx7_10) (by decide)
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg hne.2.2.2).trans ((hr11 reg hne.2.2.2).trans ((hr10 reg hne.2.2.1).trans ((hr9 reg hne.2.1).trans (hr8 reg hne.1))))) hregs7
  obtain ⟨s13, r13, hpc13, hm13, hx10_13, hr13⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2379) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc12 hregs12.hx18 hregs12.hx22 dec_2379 dec_2380 dec_2381
  obtain ⟨s14, r14, hpc14, hm14, hx12_14, hr14⟩ := step_li_nat_ex (idx := 2382) (rd := .x12) (rd_nat := 2) (by decide) hpc13 dec_2382 (by decide) (by decide) (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx13_15, hr15⟩ := step_li_nat_ex (idx := 2383) (rd := .x13) (rd_nat := 30) (by decide) hpc14 dec_2383 (by decide) (by decide) (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx1_16, hr16⟩ := step_jal_ex (idx := 2384) (target := lbl_bi_sext) (rd := .x1) (by decide) hpc15 dec_2384
    (pc_jal_bwd (idx := 2384) (off := 2090708) (target := 773) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm16_7 : s16.mem = s7.mem := hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))))))
  have hregs16 : FPRegs elay.toFPLayout s16 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr16 reg hne.1).trans ((hr15 reg hne.2.2.2).trans ((hr14 reg hne.2.2.1).trans (hr13 reg hne.2.1)))) hregs12
  obtain ⟨s17, r17, hpc17, hreg17, hmem17, _, hsext17, _⟩ := run_bi_sext htsf_hi_ok hx_ok.toRead
    (Or.inr (Or.inl (by simp only [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.slot, FP_L_W] at hge_eb ⊢; omega)))
    (by decide) (by decide) (by decide) (by decide) (by omega) hpc16 hx1_16
    ((hr16 .x10 (by decide)).trans ((hr15 .x10 (by decide)).trans ((hr14 .x10 (by decide)).trans hx10_13)))
    (by rw [hr16 .x11 (by decide), hr15 .x11 (by decide), hr14 .x11 (by decide), hr13 .x11 (by decide), hx11_12]; rfl)
    ((hr16 .x12 (by decide)).trans ((hr15 .x12 (by decide)).trans hx12_14))
    ((hr16 .x13 (by decide)).trans hx13_15)
  have hxr_7 : getS s7 (elay.xAddr r) 2 = xr :=
    (hmem7_s.getS_eq hx_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega)).trans hxr_mem
  have htsf_17 : getS s17 (elay.slot 15) 30 = xr := by rw [hsext17 (by decide), getS_of_mem_eq hm16_7, hxr_7]
  have hregs17 := fpRegs_of_leaf_st hreg17 hregs16
  have hmem17_7 : MemExcept s7 s17 (fun addr => InRange addr (elay.slot 15) (elay.slot 15 + 8 * 30)) :=
    (MemExcept.of_mem_eq hm16_7 _).trans (MemExcept.of_memOnlyIn_range hmem17)
  -- 2385..2394: bi_add(slot 14 + 512, slot 14 + 512, slot 15, 30)
  obtain ⟨s18, r18, hpc18, hm18, hx10_18, hr18⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2385) (slot := 14) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc17 hregs17.hx18 hregs17.hx22 dec_2385 dec_2386 dec_2387
  obtain ⟨s19, r19, hpc19, hm19, hx10_19, hr19⟩ := step_addi_nat_ex (idx := 2388) (rd := .x10) (off := 512) (by decide) hpc18 dec_2388 hx10_18 (by decide) (by decide) (by decide)
  obtain ⟨s20, r20, hpc20, hm20, hx11_20, hr20⟩ := step_addi_nat_ex (idx := 2389) (rd := .x11) (off := 0) (by decide) hpc19 dec_2389 hx10_19 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx11_20
  have hregs20 : FPRegs elay.toFPLayout s20 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr20 reg hne.2).trans ((hr19 reg hne.1).trans (hr18 reg hne.1))) hregs17
  obtain ⟨s21, r21, hpc21, hm21, hx12_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2390) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20 hregs20.hx18 hregs20.hx22 dec_2390 dec_2391 dec_2392
  obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_li_nat_ex (idx := 2393) (rd := .x13) (rd_nat := 30) (by decide) hpc21 dec_2393 (by decide) (by decide) (by decide)
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (idx := 2394) (target := lbl_bi_add) (rd := .x1) (by decide) hpc22 dec_2394
    (pc_jal_bwd (idx := 2394) (off := 2088108) (target := 133) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm23_17 : s23.mem = s17.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans hm18))))
  have hregs23 : FPRegs elay.toFPLayout s23 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr23 reg hne.1).trans ((hr22 reg hne.2.2).trans (hr21 reg hne.2.1))) hregs20
  obtain ⟨s24, r24, hpc24, hreg24, hmem24, hadd24⟩ := run_bi_add htse_hi_ok htse_hi_ok.toRead htsf_hi_ok.toRead
    (Or.inl rfl) (Or.inr (Or.inl (by simp only [FPLayout.slot, FP_L_W]; omega))) (by decide) (by omega) hpc23 hx1_23
    ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans ((hr20 .x10 (by decide)).trans hx10_19))))
    ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans ((hr21 .x11 (by decide)).trans hx11_20)))
    ((hr23 .x12 (by decide)).trans ((hr22 .x12 (by decide)).trans hx12_21))
    ((hr23 .x13 (by decide)).trans hx13_22)
  have htse_23 : getS s23 (elay.slot 14) FP_L_W = sj := by
    rw [getS_of_mem_eq hm23_17, hmem17_7.getS_eq htse_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [FPLayout.slot] at h; omega), htse_7]
  have htse_24 : getS s24 (elay.slot 14) FP_L_W = fpU128 sj xr := by
    have h1 := getS_add_high_limbs (s := s23) (s' := s24) (ptr := elay.slot 14) (pb := elay.slot 15)
      (P_words := FP_P_WORDS) (L := FP_L_W) (by decide)
      (fun j hj => hmem24 _ (by have hlt := htse_ok.lt_pow64; unfold FP_P_WORDS at hj; unfold FP_L_W at hlt; omega) (Or.inl (by unfold FP_P_WORDS at hj; omega)))
      (by simpa [show 8 * FP_P_WORDS = 512 by decide, show FP_L_W - FP_P_WORDS = 30 by decide] using hadd24)
      (by rw [htse_23, getS_of_mem_eq hm23_17, show FP_L_W - FP_P_WORDS = 30 by decide, htsf_17]; exact (abs_lt.mp hbnd.hu_bnd).1.le)
      (by rw [htse_23, getS_of_mem_eq hm23_17, show FP_L_W - FP_P_WORDS = 30 by decide, htsf_17]; exact (abs_lt.mp hbnd.hu_bnd).2)
    rw [h1, htse_23, getS_of_mem_eq hm23_17, show FP_L_W - FP_P_WORDS = 30 by decide, htsf_17]; rfl
  have hregs24 := fpRegs_of_leaf_st hreg24 hregs23
  have hmem24_s : MemExcept s s24 (EnumScratchMod elay) :=
    (hmem7_s.trans (hmem17_7.mono fun addr h => Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
      by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩)))).trans
      ((MemExcept.of_mem_eq hm23_17 _).trans ((MemExcept.of_memOnlyIn_range hmem24).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega,
          by unfold InRange at h; simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at h ⊢; omega⟩))))
  have hr_p1 := ((((r0.thenDo (GuardedRunsLe.of_exact r1)).thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
    (((r4.thenDo (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7))
  have hr_p2 := (((((((GuardedRunsLe.of_exact r8).thenDo (GuardedRunsLe.of_exact r9)).thenDo (GuardedRunsLe.of_exact r10)).thenDo
    (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo r13).thenDo
    (((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo ((GuardedRunsLe.of_exact r16).thenDo r17)))
  have hr_p3 := (((((r18.thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo r21).thenDo
    (GuardedRunsLe.of_exact r22)).thenDo ((GuardedRunsLe.of_exact r23).thenDo r24))
  exact ⟨s24, ((hr_p1.thenDo hr_p2).thenDo hr_p3).mono (by unfold FP_L_W FP_P_WORDS; omega) (by unfold FP_L_W FP_P_WORDS; omega), hpc24, hregs24, hmem24_s, htse_24⟩

/-- Part 2 of `en128_try` body (`2352..2446 → 2447`): computes `remArr[r] = rem - fpTerm FP_P D_r sj xr`. -/
private theorem run_en128_try_rem {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hle : xr ≤ hi)
    (hDr_pos : 0 < D_r) (hbnd : Try128ArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128TryFail - (14 + 10 * FP_L_W + 15)) (cyEn128TryFail - (14 + 10 * FP_L_W + 15)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * 2447) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
      getS sf (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he8 := elay.ehdr_ok.toRead.word (show 1 < 16 by decide)
  have he24 := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have htse_ok : BufOk regions (elay.slot 14) FP_L_W true := by simpa using elay.slot_ok (idx := 14) (w := 1) (by decide)
  have htsf_ok : BufOk regions (elay.slot 15) FP_L_W true := by simpa using elay.slot_ok (idx := 15) (w := 1) (by decide)
  have ht16_2ok : BufOk regions (elay.slot 16) (2 * FP_L_W) true := elay.slot_ok (idx := 16) (w := 2) (by decide)
  have ht16_sh : BufOk regions (elay.slot 16 + 512) FP_L_W false := by
    have h := (ht16_2ok.sub (off := 64) (n := FP_L_W) (by decide)).toRead; simpa [show 8 * 64 = 512 by decide] using h
  have hsa9_ok : BufOk regions (elay.tb + 9 * (8 * FP_L_W)) FP_L_W true := by
    simpa [FPLayout.slot] using elay.slot_ok (idx := 9) (w := 1) (by decide)
  have hsb10_ok : BufOk regions (elay.tb + 10 * (8 * FP_L_W)) FP_L_W true := by
    simpa [FPLayout.slot] using elay.slot_ok (idx := 10) (w := 1) (by decide)
  have hd_ok := elay.dAddr_ok (j := a + r) (by omega)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have hremr1_ok := elay.remAddr_ok (r := r + 1) (by omega)
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hge_d : elay.slot 20 + 8 * FP_L_W ≤ elay.dAddr (a + r) := by
    simp only [FPLayout.dAddr, FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, htse1⟩ := run_en128_try_u elay hrq hq_le hle hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem
  -- 2395..2403: bi_mul_s(slot 16, slot 14, slot 14, FP_L_W)
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2395) (slot := 16) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc1 hregs1.hx18 hregs1.hx22 dec_2395 dec_2396 dec_2397
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2398) (slot := 14) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc2
    ((hr2 .x18 (by decide)).trans hregs1.hx18) ((hr2 .x22 (by decide)).trans hregs1.hx22) dec_2398 dec_2399 dec_2400
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ := step_addi_nat_ex (idx := 2401) (rd := .x12) (off := 0) (by decide) hpc3 dec_2401 hx11_3 (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_4
  obtain ⟨s5, r5, hpc5, hm5, hx13_5, hr5⟩ := step_addi_nat_ex (idx := 2402) (rd := .x13) (off := 0) (by decide) hpc4 dec_2402
    ((hr4 .x9 (by decide)).trans ((hr3 .x9 (by decide)).trans ((hr2 .x9 (by decide)).trans hregs1.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_5
  obtain ⟨s6, r6, hpc6, hm6, hx1_6, hr6⟩ := step_jal_ex (idx := 2403) (target := lbl_bi_mul_s) (rd := .x1) (by decide) hpc5 dec_2403
    (pc_jal_bwd (idx := 2403) (off := 2088616) (target := 269) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm6_1 : s6.mem = s1.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2)))
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.1).trans ((hr5 reg hne.2.2.2.2).trans ((hr4 reg hne.2.2.2.1).trans ((hr3 reg hne.2.2.1).trans (hr2 reg hne.2.1))))) hregs1
  obtain ⟨s7, r7, hpc7, hreg7, hmem7, hmul7⟩ := run_bi_mul_s ht16_2ok htse_ok.toRead htse_ok.toRead hsa9_ok hsb10_ok elay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    hpc6 hx1_6
    ((hr6 .x10 (by decide)).trans ((hr5 .x10 (by decide)).trans ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans hx10_2))))
    ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans hx11_3)))
    ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_4))
    ((hr6 .x13 (by decide)).trans hx13_5) hregs6.hx18 hregs6.hx21 hregs6.hx22
  have hregs7 := FPRegs.of_sregs (fun reg hmem => hreg7 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])) hregs6
  have ht16_7 : getS s7 (elay.slot 16) (2 * FP_L_W) = fpU128 sj xr * fpU128 sj xr := by
    rw [hmul7, getS_of_mem_eq hm6_1, htse1]
  -- 2404..2412: bi_copy(slot 15, slot 16 + 512, FP_L_W) -> slot 15 = u2
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2404) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc7 hregs7.hx18 hregs7.hx22 dec_2404 dec_2405 dec_2406
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2407) (slot := 16) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc8
    ((hr8 .x18 (by decide)).trans hregs7.hx18) ((hr8 .x22 (by decide)).trans hregs7.hx22) dec_2407 dec_2408 dec_2409
  obtain ⟨s10, r10, hpc10, hm10, hx11_10, hr10⟩ := step_addi_nat_ex (idx := 2410) (rd := .x11) (off := 512) (by decide) hpc9 dec_2410 hx11_9 (by decide) (by decide) (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx12_11, hr11⟩ := step_addi_nat_ex (idx := 2411) (rd := .x12) (off := 0) (by decide) hpc10 dec_2411
    ((hr10 .x9 (by decide)).trans ((hr9 .x9 (by decide)).trans ((hr8 .x9 (by decide)).trans hregs7.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_11
  obtain ⟨s12, r12, hpc12, hm12, hx1_12, hr12⟩ := step_jal_ex (idx := 2412) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc11 dec_2412
    (pc_jal_bwd (idx := 2412) (off := 2087900) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm12_7 : s12.mem = s7.mem := hm12.trans (hm11.trans (hm10.trans (hm9.trans hm8)))
  have hregs12 : FPRegs elay.toFPLayout s12 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr12 reg hne.1).trans ((hr11 reg hne.2.2.2).trans ((hr10 reg hne.2.2.1).trans ((hr9 reg hne.2.2.1).trans (hr8 reg hne.2.1))))) hregs7
  obtain ⟨s13, r13, hpc13, hreg13, hmem13, hcp13, _⟩ := run_bi_copy htsf_ok ht16_sh
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc12 hx1_12
    ((hr12 .x10 (by decide)).trans ((hr11 .x10 (by decide)).trans ((hr10 .x10 (by decide)).trans ((hr9 .x10 (by decide)).trans hx10_8))))
    ((hr12 .x11 (by decide)).trans ((hr11 .x11 (by decide)).trans hx11_10))
    ((hr12 .x12 (by decide)).trans hx12_11)
  have hu2_nn : 0 ≤ fpU2128 sj xr := Int.ediv_nonneg (mul_self_nonneg _) (by positivity)
  have htsf_13 : getS s13 (elay.slot 15) FP_L_W = fpU2128 sj xr := by
    have h1 := getS_slice_ediv (s := s12) (s' := s13) (dst := elay.slot 15) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) (by decide) (by decide)
      (by intro j hj; simpa [show 8 * FP_P_WORDS = 512 by decide] using rdW_eq_of_getU_eq hcp13 j hj)
      (by rw [getS_of_mem_eq hm12_7, ht16_7]; exact le_trans (neg_nonpos.mpr (by positivity)) hu2_nn)
      (by rw [getS_of_mem_eq hm12_7, ht16_7]; exact hbnd.hu2_bnd)
    rw [h1, getS_of_mem_eq hm12_7, ht16_7]; rfl
  have hregs13 := fpRegs_of_leaf_st hreg13 hregs12
  have hmem13_s : MemExcept s s13 (EnumScratchMod elay) :=
    (hmem1.trans ((MemExcept.of_mem_eq hm6_1 _).trans (hmem7.mono fun _ h => mulsMod128_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm12_7 _).trans ((MemExcept.of_memOnlyIn_range hmem13).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
          by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩))))
  have hptrs13 : EnumPtrs elay a b s13 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem13_s.mono fun _ h => Or.inl h)
  have hcur13 : rdW s13 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem13_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hDr_13 : getS s13 (elay.dAddr (a + r)) FP_L_W = D_r :=
    (hmem13_s.getS_eq hd_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_d; rcases h with h|h|h|h <;> omega)).trans hDr_mem
  -- 2413..2426: bi_mul_s(slot 16, slot 15, dAddr (a+r), FP_L_W)
  obtain ⟨s14, r14, hpc14, hm14, hx5_14, hr14⟩ := step_ld_ex (idx := 2413) (addr := elay.sb + 240) (by decide) hpc13 dec_2413
    (by rw [hregs13.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_14v : s14.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_14.trans hptrs13.heb
  obtain ⟨s15, r15, hpc15, hm15, hx6_15, hr15⟩ := step_ld_ex (idx := 2414) (addr := elay.eb + 24) (by decide) hpc14 dec_2414
    (by rw [hx5_14v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 2415) (addr := elay.eb + 8) (by decide) hpc15 dec_2415
    (by rw [(hr15 .x5 (by decide)).trans hx5_14v, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]) he8.1 he8.2.1 he8.2.2 (by decide)
  obtain ⟨s17, r17, hpc17, hm17, hx12_17, hr17⟩ := step_add_nat_ex (idx := 2416) (by decide) hpc16 dec_2416
    (by rw [hx7_16, rdW_of_mem_eq (hm15.trans hm14), hptrs13.ha]) ((hr16 .x6 (by decide)).trans (by rw [hx6_15, rdW_of_mem_eq hm14, hcur13])) (by decide)
  obtain ⟨s18, r18, hpc18, hm18, hx12_18, hr18⟩ := step_mul_nat_ex (idx := 2417) (by decide) hpc17 dec_2417 hx12_17
    ((hr17 .x18 (by decide)).trans ((hr16 .x18 (by decide)).trans ((hr15 .x18 (by decide)).trans ((hr14 .x18 (by decide)).trans hregs13.hx18)))) (by decide)
  obtain ⟨s19, r19, hpc19, hm19, hx12_19, hr19⟩ := step_add_nat_ex (idx := 2418) (by decide) hpc18 dec_2418
    ((hr18 .x23 (by decide)).trans ((hr17 .x23 (by decide)).trans ((hr16 .x23 (by decide)).trans ((hr15 .x23 (by decide)).trans ((hr14 .x23 (by decide)).trans hregs13.hx23)))))
    hx12_18 (by decide)
  have hregs19 : FPRegs elay.toFPLayout s19 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr19 reg hne.2.2.2).trans ((hr18 reg hne.2.2.2).trans ((hr17 reg hne.2.2.2).trans ((hr16 reg hne.2.2.1).trans ((hr15 reg hne.2.1).trans (hr14 reg hne.1)))))) hregs13
  obtain ⟨s20, r20, hpc20, hm20, hx10_20, hr20⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2419) (slot := 16) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc19 hregs19.hx18 hregs19.hx22 dec_2419 dec_2420 dec_2421
  obtain ⟨s21, r21, hpc21, hm21, hx11_21, hr21⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2422) (slot := 15) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc20
    ((hr20 .x18 (by decide)).trans hregs19.hx18) ((hr20 .x22 (by decide)).trans hregs19.hx22) dec_2422 dec_2423 dec_2424
  obtain ⟨s22, r22, hpc22, hm22, hx13_22, hr22⟩ := step_addi_nat_ex (idx := 2425) (rd := .x13) (off := 0) (by decide) hpc21 dec_2425
    ((hr21 .x9 (by decide)).trans ((hr20 .x9 (by decide)).trans hregs19.hx9)) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_22
  obtain ⟨s23, r23, hpc23, hm23, hx1_23, hr23⟩ := step_jal_ex (idx := 2426) (target := lbl_bi_mul_s) (rd := .x1) (by decide) hpc22 dec_2426
    (pc_jal_bwd (idx := 2426) (off := 2088524) (target := 269) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm23_13 : s23.mem = s13.mem := hm23.trans (hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans (hm17.trans (hm16.trans (hm15.trans hm14))))))))
  have hregs23 : FPRegs elay.toFPLayout s23 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr23 reg hne.1).trans ((hr22 reg hne.2.2.2).trans ((hr21 reg hne.2.2.1).trans (hr20 reg hne.2.1)))) hregs19
  obtain ⟨s24, r24, hpc24, hreg24, hmem24, hmul24⟩ := run_bi_mul_s ht16_2ok htsf_ok.toRead hd_ok.toRead hsa9_ok hsb10_ok elay.hdr_ok
    (by decide) (by decide) (by omega)
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at hge_d ⊢; omega))
    (Or.inl (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at hge_d ⊢; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W]; omega))
    (Or.inr (by simp only [FPLayout.slot, FPLayout.tb, FP_L_W] at hge_d ⊢; omega))
    hpc23 hx1_23
    ((hr23 .x10 (by decide)).trans ((hr22 .x10 (by decide)).trans ((hr21 .x10 (by decide)).trans hx10_20)))
    ((hr23 .x11 (by decide)).trans ((hr22 .x11 (by decide)).trans hx11_21))
    (by rw [hr23 .x12 (by decide), hr22 .x12 (by decide), hr21 .x12 (by decide), hr20 .x12 (by decide), hx12_19]; rfl)
    ((hr23 .x13 (by decide)).trans hx13_22) hregs23.hx18 hregs23.hx21 hregs23.hx22
  have hregs24 := FPRegs.of_sregs (fun reg hmem => hreg24 reg (by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [IsCalleeSaved])) hregs23
  have ht16_24 : getS s24 (elay.slot 16) (2 * FP_L_W) = fpU2128 sj xr * D_r := by
    rw [hmul24, getS_of_mem_eq hm23_13, htsf_13, getS_of_mem_eq hm23_13, hDr_13]
  -- 2427..2435: bi_copy(slot 15, slot 16 + 512, FP_L_W) -> slot 15 = fpTerm
  obtain ⟨s25, r25, hpc25, hm25, hx10_25, hr25⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2427) (slot := 15) (rd := .x10)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc24 hregs24.hx18 hregs24.hx22 dec_2427 dec_2428 dec_2429
  obtain ⟨s26, r26, hpc26, hm26, hx11_26, hr26⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2430) (slot := 16) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc25
    ((hr25 .x18 (by decide)).trans hregs24.hx18) ((hr25 .x22 (by decide)).trans hregs24.hx22) dec_2430 dec_2431 dec_2432
  obtain ⟨s27, r27, hpc27, hm27, hx11_27, hr27⟩ := step_addi_nat_ex (idx := 2433) (rd := .x11) (off := 512) (by decide) hpc26 dec_2433 hx11_26 (by decide) (by decide) (by decide)
  obtain ⟨s28, r28, hpc28, hm28, hx12_28, hr28⟩ := step_addi_nat_ex (idx := 2434) (rd := .x12) (off := 0) (by decide) hpc27 dec_2434
    ((hr27 .x9 (by decide)).trans ((hr26 .x9 (by decide)).trans ((hr25 .x9 (by decide)).trans hregs24.hx9))) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_28
  obtain ⟨s29, r29, hpc29, hm29, hx1_29, hr29⟩ := step_jal_ex (idx := 2435) (target := lbl_bi_copy) (rd := .x1) (by decide) hpc28 dec_2435
    (pc_jal_bwd (idx := 2435) (off := 2087808) (target := 99) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm29_24 : s29.mem = s24.mem := hm29.trans (hm28.trans (hm27.trans (hm26.trans hm25)))
  have hregs29 : FPRegs elay.toFPLayout s29 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr29 reg hne.1).trans ((hr28 reg hne.2.2.2).trans ((hr27 reg hne.2.2.1).trans ((hr26 reg hne.2.2.1).trans (hr25 reg hne.2.1))))) hregs24
  obtain ⟨s30, r30, hpc30, hreg30, hmem30, hcp30, _⟩ := run_bi_copy htsf_ok ht16_sh
    (Or.inr (Or.inl (by simp [FPLayout.slot]; omega))) (by decide) (by omega) hpc29 hx1_29
    ((hr29 .x10 (by decide)).trans ((hr28 .x10 (by decide)).trans ((hr27 .x10 (by decide)).trans ((hr26 .x10 (by decide)).trans hx10_25))))
    ((hr29 .x11 (by decide)).trans ((hr28 .x11 (by decide)).trans hx11_27))
    ((hr29 .x12 (by decide)).trans hx12_28)
  have hterm_nn : 0 ≤ fpTerm FP_P D_r sj xr := fpTerm_nonneg hDr_pos
  have htsf_30 : getS s30 (elay.slot 15) FP_L_W = fpTerm FP_P D_r sj xr := by
    have h1 := getS_slice_ediv (s := s29) (s' := s30) (dst := elay.slot 15) (src := elay.slot 16)
      (shift := FP_P_WORDS) (L := 2 * FP_L_W) (Ld := FP_L_W) (by decide) (by decide)
      (by intro j hj; simpa [show 8 * FP_P_WORDS = 512 by decide] using rdW_eq_of_getU_eq hcp30 j hj)
      (by rw [getS_of_mem_eq hm29_24, ht16_24]; exact le_trans (neg_nonpos.mpr (by positivity)) hterm_nn)
      (by rw [getS_of_mem_eq hm29_24, ht16_24]; exact hbnd.hterm_bnd)
    rw [h1, getS_of_mem_eq hm29_24, ht16_24]; rfl
  have hregs30 := fpRegs_of_leaf_st hreg30 hregs29
  have hmem30_s : MemExcept s s30 (EnumScratchMod elay) :=
    (hmem13_s.trans ((MemExcept.of_mem_eq hm23_13 _).trans (hmem24.mono fun _ h => mulsMod128_to_enumScratch elay h))).trans
      ((MemExcept.of_mem_eq hm29_24 _).trans ((MemExcept.of_memOnlyIn_range hmem30).mono fun addr h =>
        Or.inr (Or.inr (Or.inr ⟨by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega,
          by unfold InRange at h; simp [FPLayout.slot, FPLayout.tb] at h ⊢; omega⟩))))
  have hptrs30 : EnumPtrs elay a b s30 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem30_s.mono fun _ h => Or.inl h)
  have hcur30 : rdW s30 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem30_s (elay.eb + 24) (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [FPLayout.tb, FPLayout.slot] at h hge_eb; rcases h with h|h|h|h <;> omega), hcur]
  have hrem_30 : getS s30 (elay.remAddr (r + 1)) FP_L_W = rem :=
    (hmem30_s.getS_eq hremr1_ok.lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with h|h|h|h <;> omega)).trans hrem_mem
  -- 2436..2446: bi_sub(remAddr r, remAddr (r+1), slot 15, FP_L_W)
  obtain ⟨s31, r31, hpc31, hm31, hx5_31, hr31⟩ := step_ld_ex (idx := 2436) (addr := elay.sb + 240) (by decide) hpc30 dec_2436
    (by rw [hregs30.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_31v : s31.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_31.trans hptrs30.heb
  obtain ⟨s32, r32, hpc32, hm32, hx6_32, hr32⟩ := step_ld_ex (idx := 2437) (addr := elay.eb + 24) (by decide) hpc31 dec_2437
    (by rw [hx5_31v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24.1 he24.2.1 he24.2.2 (by decide)
  obtain ⟨s33, r33, hpc33, hm33, hx7_33, hr33⟩ := step_mul_nat_ex (idx := 2438) (by decide) hpc32 dec_2438
    (by rw [hx6_32, rdW_of_mem_eq hm31, hcur30]) ((hr32 .x18 (by decide)).trans ((hr31 .x18 (by decide)).trans hregs30.hx18)) (by decide)
  obtain ⟨s34, r34, hpc34, hm34, hx10_34, hr34⟩ := step_ld_ex (idx := 2439) (addr := elay.eb + 96) (by decide) hpc33 dec_2439
    (by rw [(hr33 .x5 (by decide)).trans ((hr32 .x5 (by decide)).trans hx5_31v), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s35, r35, hpc35, hm35, hx10_35, hr35⟩ := step_add_nat_ex (idx := 2440) (by decide) hpc34 dec_2440
    (by rw [hx10_34, rdW_of_mem_eq (hm33.trans (hm32.trans hm31)), hptrs30.hprem]) ((hr34 .x7 (by decide)).trans hx7_33) (by decide)
  obtain ⟨s36, r36, hpc36, hm36, hx11_36, hr36⟩ := step_add_nat_ex (idx := 2441) (by decide) hpc35 dec_2441 hx10_35
    ((hr35 .x18 (by decide)).trans ((hr34 .x18 (by decide)).trans ((hr33 .x18 (by decide)).trans ((hr32 .x18 (by decide)).trans ((hr31 .x18 (by decide)).trans hregs30.hx18))))) (by decide)
  have hregs36 : FPRegs elay.toFPLayout s36 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 ∧ reg ≠ .x11 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr36 reg hne.2.2.2.2).trans ((hr35 reg hne.2.2.2.1).trans ((hr34 reg hne.2.2.2.1).trans ((hr33 reg hne.2.2.1).trans ((hr32 reg hne.2.1).trans (hr31 reg hne.1)))))) hregs30
  obtain ⟨s37, r37, hpc37, hm37, hx12_37, hr37⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2442) (slot := 15) (rd := .x12)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc36 hregs36.hx18 hregs36.hx22 dec_2442 dec_2443 dec_2444
  obtain ⟨s38, r38, hpc38, hm38, hx13_38, hr38⟩ := step_addi_nat_ex (idx := 2445) (rd := .x13) (off := 0) (by decide) hpc37 dec_2445
    ((hr37 .x9 (by decide)).trans hregs36.hx9) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx13_38
  obtain ⟨s39, r39, hpc39, hm39, hx1_39, hr39⟩ := step_jal_ex (idx := 2446) (target := lbl_bi_sub) (rd := .x1) (by decide) hpc38 dec_2446
    (pc_jal_bwd (idx := 2446) (off := 2087972) (target := 151) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm39_30 : s39.mem = s30.mem := hm39.trans (hm38.trans (hm37.trans (hm36.trans (hm35.trans (hm34.trans (hm33.trans (hm32.trans hm31)))))))
  have hregs39 : FPRegs elay.toFPLayout s39 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x1 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr39 reg hne.1).trans ((hr38 reg hne.2.2).trans (hr37 reg hne.2.1))) hregs36
  have hremr1_eq : elay.remAddr r + 8 * FP_L_W = elay.remAddr (r + 1) := by
    simp only [EnumLayout.remAddr]; rw [Nat.add_mul, Nat.one_mul]; ring
  obtain ⟨s40, r40, hpc40, hreg40, hmem40, hsub40⟩ := run_bi_sub hremr_ok hremr1_ok.toRead htsf_ok.toRead
    (Or.inr (Or.inl (by rw [hremr1_eq])))
    (Or.inr (Or.inr (by simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.slot] at hge_eb ⊢; omega)))
    (by decide) (by omega) hpc39 hx1_39
    (by rw [hr39 .x10 (by decide), hr38 .x10 (by decide), hr37 .x10 (by decide), hr36 .x10 (by decide), hx10_35]; rfl)
    (by rw [hr39 .x11 (by decide), hr38 .x11 (by decide), hr37 .x11 (by decide), hx11_36, ← hremr1_eq]; rfl)
    ((hr39 .x12 (by decide)).trans ((hr38 .x12 (by decide)).trans hx12_37))
    ((hr39 .x13 (by decide)).trans hx13_38)
  have hremr_40 : getS s40 (elay.remAddr r) FP_L_W = rem - fpTerm FP_P D_r sj xr := by
    have h1 := getS_sub_of_mod (by decide) hsub40
      (by rw [getS_of_mem_eq hm39_30, hrem_30, getS_of_mem_eq hm39_30, htsf_30]; exact hbnd.hrem_lo)
      (by rw [getS_of_mem_eq hm39_30, hrem_30, getS_of_mem_eq hm39_30, htsf_30]; exact hbnd.hrem_hi)
    rw [h1, getS_of_mem_eq hm39_30, hrem_30, getS_of_mem_eq hm39_30, htsf_30]
  have hregs40 := fpRegs_of_leaf_st hreg40 hregs39
  have hmem40_s : MemExcept s s40 (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) :=
    (hmem30_s.mono fun _ h => Or.inl h).trans ((MemExcept.of_mem_eq hm39_30 _).trans ((MemExcept.of_memOnlyIn_range hmem40).mono fun _ h => Or.inr h))
  have hr_a := ((((r2.thenDo r3).thenDo (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo ((GuardedRunsLe.of_exact r6).thenDo r7)).thenDo
    ((((r8.thenDo r9).thenDo (GuardedRunsLe.of_exact r10)).thenDo (GuardedRunsLe.of_exact r11)).thenDo ((GuardedRunsLe.of_exact r12).thenDo r13))
  have hr_b := (((((((((GuardedRunsLe.of_exact r14).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo
    (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo (GuardedRunsLe.of_exact r19)).thenDo r20).thenDo r21).thenDo
    ((GuardedRunsLe.of_exact r22).thenDo ((GuardedRunsLe.of_exact r23).thenDo r24))).thenDo
    ((((r25.thenDo r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo ((GuardedRunsLe.of_exact r29).thenDo r30))
  have hr_c := (((((((GuardedRunsLe.of_exact r31).thenDo (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)).thenDo
    (GuardedRunsLe.of_exact r34)).thenDo (GuardedRunsLe.of_exact r35)).thenDo (GuardedRunsLe.of_exact r36)).thenDo r37).thenDo
    ((GuardedRunsLe.of_exact r38).thenDo ((GuardedRunsLe.of_exact r39).thenDo r40))
  exact ⟨s40, (((r1.thenDo hr_a).thenDo hr_b).thenDo hr_c).mono (by unfold cyEn128TryFail; omega) (by unfold cyEn128TryFail; omega),
    hpc40, hregs40, hmem40_s, hremr_40⟩

/-- Part 3 of `en128_try` body (`2447..2479`): compares `remArr[r]` against `1` and dispatches. -/
private theorem run_en128_try_dispatch {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool} {xr rem' : Int} {s1 : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q)
    (hpc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 2447))
    (hregs1 : FPRegs elay.toFPLayout s1)
    (hptrs1 : EnumPtrs elay a b s1)
    (hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone1 : getS s1 (elay.slot 20) FP_L_W = 1)
    (hxr1 : getS s1 (elay.xAddr r) 2 = xr)
    (hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hrem1 : getS s1 (elay.remAddr r) FP_L_W = rem') :
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 15) (14 + 10 * FP_L_W + 15) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
        sf.mem = s1.mem) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_leaf) ∧
        sf.mem = s1.mem ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s1 sf (14 + 10 * FP_L_W + 55) (14 + 10 * FP_L_W + 55) ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
        MemExcept s1 sf (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro nz'
  have hs240 := elay.hdr_ok.toRead.word (show 30 < 32 by decide)
  have he24r := elay.ehdr_ok.toRead.word (show 3 < 16 by decide)
  have he24w := elay.ehdr_ok.word (show 3 < 16 by decide)
  have he64 := elay.ehdr_ok.toRead.word (show 8 < 16 by decide)
  have he88 := elay.ehdr_ok.toRead.word (show 11 < 16 by decide)
  have he96 := elay.ehdr_ok.toRead.word (show 12 < 16 by decide)
  have hx_ok := elay.xAddr_ok (r := r) (by omega)
  have hx_w0 := hx_ok.toRead.word (show 0 < 2 by decide)
  have hx_w1 := hx_ok.toRead.word (show 1 < 2 by decide)
  have hnzr_ok := elay.nzArr_ok.toRead.word (show r < FP_MAX_Q by omega)
  have hremr_ok := elay.remAddr_ok (r := r) (by omega)
  have htone_ok : BufOk regions (elay.slot 20) FP_L_W false := (elay.slot_ok (idx := 20) (w := 1) (by decide)).toRead
  have hQ_lt : FP_MAX_Q < 2 ^ 20 := by decide
  -- 2447..2456: bi_cmp_s(remAddr r, slot 20, FP_L_W)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ := step_ld_ex (idx := 2447) (addr := elay.sb + 240) (by decide) hpc1 dec_2447
    (by rw [hregs1.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
  have hx5_2v : s2.getReg .x5 = BitVec.ofNat 64 elay.eb := hx5_2.trans hptrs1.heb
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ := step_ld_ex (idx := 2448) (addr := elay.eb + 24) (by decide) hpc2 dec_2448
    (by rw [hx5_2v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24r.1 he24r.2.1 he24r.2.2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx7_4, hr4⟩ := step_mul_nat_ex (idx := 2449) (by decide) hpc3 dec_2449
    (by rw [hx6_3, rdW_of_mem_eq hm2, hcur1]) ((hr3 .x18 (by decide)).trans ((hr2 .x18 (by decide)).trans hregs1.hx18)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx10_5, hr5⟩ := step_ld_ex (idx := 2450) (addr := elay.eb + 96) (by decide) hpc4 dec_2450
    (by rw [(hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans hx5_2v), show (96 : BitVec 12) = BitVec.ofNat 12 96 from rfl, bv64_add_sext12_nat (by decide)])
    he96.1 he96.2.1 he96.2.2 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ := step_add_nat_ex (idx := 2451) (by decide) hpc5 dec_2451
    (by rw [hx10_5, rdW_of_mem_eq (hm4.trans (hm3.trans hm2)), hptrs1.hprem]) ((hr5 .x7 (by decide)).trans hx7_4) (by decide)
  have hregs6 : FPRegs elay.toFPLayout s6 := FPRegs.of_sregs (fun reg hmem => by
    have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hr6 reg hne.2.2.2).trans ((hr5 reg hne.2.2.2).trans ((hr4 reg hne.2.2.1).trans ((hr3 reg hne.2.1).trans (hr2 reg hne.1))))) hregs1
  obtain ⟨s7, r7, hpc7, hm7, hx11_7, hr7⟩ := step_taddr_ex (lay := elay.toFPLayout) (idx := 2452) (slot := 20) (rd := .x11)
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl hpc6 hregs6.hx18 hregs6.hx22 dec_2452 dec_2453 dec_2454
  obtain ⟨s8, r8, hpc8, hm8, hx12_8, hr8⟩ := step_addi_nat_ex (idx := 2455) (rd := .x12) (off := 0) (by decide) hpc7 dec_2455
    ((hr7 .x9 (by decide)).trans hregs6.hx9) (by decide) (by decide) (by decide)
  rw [Nat.add_zero] at hx12_8
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ := step_jal_ex (idx := 2456) (target := lbl_bi_cmp_s) (rd := .x1) (by decide) hpc8 dec_2456
    (pc_jal_bwd (idx := 2456) (off := 2088052) (target := 181) (by decide) (by decide) (by decide) (by decide)) (by decide)
  have hm9_1 : s9.mem = s1.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans hm2))))))
  obtain ⟨s10, r10, hpc10, hm10, hreg10, hcmp10⟩ := run_bi_cmp_s hremr_ok.toRead htone_ok (by decide) (by decide) (by omega) hpc9 hx1_9
    (by rw [hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide), hx10_6]; rfl)
    ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans hx11_7))
    ((hr9 .x12 (by decide)).trans hx12_8)
  have hm10_1 : s10.mem = s1.mem := hm10.trans hm9_1
  have hregs10 : FPRegs elay.toFPLayout s10 := FPRegs.of_sregs (fun reg hmem => by
    have hleaf : IsNotLeafTemp reg ∧ reg ≠ .x10 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact ⟨by decide, by decide⟩
    have hne : reg ≠ .x1 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact (hreg10 reg hleaf.1 hleaf.2).trans ((hr9 reg hne.1).trans ((hr8 reg hne.2.2).trans (hr7 reg hne.2.1)))) hregs6
  have hcmp_v : s10.getReg .x10 = (if rem' < 1 then BitVec.ofInt 64 (-1) else if 1 < rem' then 1#64 else 0#64) := by
    rw [hcmp10, getS_of_mem_eq hm9_1, hrem1, getS_of_mem_eq hm9_1, htone1]
  have hr_to10 : GuardedRunsLe regions s1 s10 (14 + 10 * FP_L_W + 14) (14 + 10 * FP_L_W + 14) :=
    ((((((((GuardedRunsLe.of_exact r2).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).thenDo
      (GuardedRunsLe.of_exact r5)).thenDo (GuardedRunsLe.of_exact r6)).thenDo r7).thenDo (GuardedRunsLe.of_exact r8)).thenDo
      ((GuardedRunsLe.of_exact r9).thenDo r10)).mono (by omega) (by omega)
  by_cases hlt1 : rem' < 1
  · have hslt : BitVec.slt (s10.getReg .x10) (s10.getReg .x0) = true := by rw [hcmp_v, if_pos hlt1, getReg_x0]; decide
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2457) (target := lbl_en128_next) (by decide) hpc10 dec_2457
      (Or.inl ⟨hslt, pc_branch_fwd (idx := 2457) (off := 216) (target := 2511) (by decide) (by decide)⟩)
    exact ⟨s11, FPRegs.of_sregs (fun reg _ => hr11 reg) hregs10, by rw [getS_of_mem_eq (hm11.trans hm10_1), hrem1],
      fun _ => ⟨(hr_to10.thenDo (GuardedRunsLe.of_exact r11)).mono (by omega) (by omega), hpc11, hm11.trans hm10_1⟩,
      fun h => (not_le_of_gt hlt1 h.1).elim, fun h => (not_le_of_gt hlt1 h.1).elim⟩
  · have hnslt : ¬ BitVec.slt (s10.getReg .x10) (s10.getReg .x0) := by
      rw [hcmp_v, if_neg hlt1, getReg_x0]; split_ifs <;> decide
    obtain ⟨s11, r11, hpc11, hm11, hr11⟩ := step_blt_ex (idx := 2457) (target := 2458) (by decide) hpc10 dec_2457 (Or.inr ⟨hnslt, rfl⟩)
    have hm11_1 : s11.mem = s1.mem := hm11.trans hm10_1
    -- 2458..2471: compute new_nz in x28
    obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ := step_ld_ex (idx := 2458) (addr := elay.sb + 240) (by decide) hpc11 dec_2458
      (by rw [(hr11 .x21).trans hregs10.hx21, show (240 : BitVec 12) = BitVec.ofNat 12 240 from rfl, bv64_add_sext12_nat (by decide)]) hs240.1 hs240.2.1 hs240.2.2 (by decide)
    have hx5_12v : s12.getReg .x5 = BitVec.ofNat 64 elay.eb := by rw [hx5_12, rdW_of_mem_eq hm11_1, hptrs1.heb]
    obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ := step_ld_ex (idx := 2459) (addr := elay.eb + 24) (by decide) hpc12 dec_2459
      (by rw [hx5_12v, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)]) he24r.1 he24r.2.1 he24r.2.2 (by decide)
    have hx6_13v : s13.getReg .x6 = BitVec.ofNat 64 r := by rw [hx6_13, rdW_of_mem_eq (hm12.trans hm11_1), hcur1]
    obtain ⟨s14, r14, hpc14, hm14, hx7_14, hr14⟩ := step_slli3_nat_ex (idx := 2460) (by decide) hpc13 dec_2460 hx6_13v (by omega) (by decide)
    have hx5_14 : s14.getReg .x5 = BitVec.ofNat 64 elay.eb := (hr14 .x5 (by decide)).trans ((hr13 .x5 (by decide)).trans hx5_12v)
    obtain ⟨s15, r15, hpc15, hm15, hx28_15, hr15⟩ := step_ld_ex (idx := 2461) (addr := elay.eb + 88) (by decide) hpc14 dec_2461
      (by rw [hx5_14, show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he88.1 he88.2.1 he88.2.2 (by decide)
    obtain ⟨s16, r16, hpc16, hm16, hx28_16, hr16⟩ := step_add_nat_ex (idx := 2462) (by decide) hpc15 dec_2462
      (by rw [hx28_15, rdW_of_mem_eq (hm14.trans (hm13.trans (hm12.trans hm11_1))), hptrs1.hpnz]) ((hr15 .x7 (by decide)).trans hx7_14) (by decide)
    obtain ⟨s17, r17, hpc17, hm17, hx28_17, hr17⟩ := step_ld_ex (idx := 2463) (addr := elay.nzAddr r) (by decide) hpc16 dec_2463
      (by rw [hx28_16, sext12_zero, BitVec.add_zero]; rfl) hnzr_ok.1 hnzr_ok.2.1 hnzr_ok.2.2 (by decide)
    have hm17_1 : s17.mem = s1.mem := hm17.trans (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1)))))
    have hx28_17v : s17.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0) := by
      rw [hx28_17, rdW_of_mem_eq (hm16.trans (hm15.trans (hm14.trans (hm13.trans (hm12.trans hm11_1))))), hnz1]
    have hx5_17 : s17.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr17 .x5 (by decide)).trans ((hr16 .x5 (by decide)).trans ((hr15 .x5 (by decide)).trans hx5_14))
    have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 r :=
      (hr17 .x6 (by decide)).trans ((hr16 .x6 (by decide)).trans ((hr15 .x6 (by decide)).trans ((hr14 .x6 (by decide)).trans hx6_13v)))
    obtain ⟨s18, r18, hpc18, hm18, hx7_18, hr18⟩ := step_slli4_nat_ex (idx := 2464) (by decide) hpc17 dec_2464 hx6_17 (by omega) (by decide)
    obtain ⟨s19, r19, hpc19, hm19, hx29_19, hr19⟩ := step_ld_ex (idx := 2465) (addr := elay.eb + 64) (by decide) hpc18 dec_2465
      (by rw [(hr18 .x5 (by decide)).trans hx5_17, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)])
      he64.1 he64.2.1 he64.2.2 (by decide)
    obtain ⟨s20, r20, hpc20, hm20, hx29_20, hr20⟩ := step_add_nat_ex (idx := 2466) (by decide) hpc19 dec_2466
      (by rw [hx29_19, rdW_of_mem_eq (hm18.trans hm17_1), hptrs1.hpx]) ((hr19 .x7 (by decide)).trans hx7_18) (by decide)
    obtain ⟨s21, r21, hpc21, hm21, hx30_21, hr21⟩ := step_ld_ex (idx := 2467) (addr := elay.xAddr r) (by decide) hpc20 dec_2467
      (by rw [hx29_20, sext12_zero, BitVec.add_zero]; rfl) hx_w0.1 hx_w0.2.1 hx_w0.2.2 (by decide)
    obtain ⟨s22, r22, hpc22, hm22, hx31_22, hr22⟩ := step_ld_ex (idx := 2468) (addr := elay.xAddr r + 8) (by decide) hpc21 dec_2468
      (by rw [(hr21 .x29 (by decide)).trans hx29_20, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hx_w1.1 hx_w1.2.1 hx_w1.2.2 (by decide)
    have hm22_1 : s22.mem = s1.mem := hm22.trans (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17_1))))
    obtain ⟨s23, r23, hpc23, hm23, hx30_23, hr23⟩ := step_or_bv_ex (idx := 2469) (by decide) hpc22 dec_2469
      (by rw [hr22 .x30 (by decide), hx30_21, rdW_of_mem_eq (hm20.trans (hm19.trans (hm18.trans hm17_1)))])
      (by rw [hx31_22, rdW_of_mem_eq (hm21.trans (hm20.trans (hm19.trans (hm18.trans hm17_1))))]) (by decide)
    obtain ⟨s24, r24, hpc24, hm24, hx30_24, hr24⟩ := step_sltu_nz_ex (idx := 2470) (by decide) hpc23 dec_2470 hx30_23 (by decide)
    have hx28_24 : s24.getReg .x28 = BitVec.ofNat 64 (if nz then 1 else 0) :=
      (hr24 .x28 (by decide)).trans ((hr23 .x28 (by decide)).trans ((hr22 .x28 (by decide)).trans ((hr21 .x28 (by decide)).trans
        ((hr20 .x28 (by decide)).trans ((hr19 .x28 (by decide)).trans ((hr18 .x28 (by decide)).trans hx28_17v))))))
    obtain ⟨s25, r25, hpc25, hm25, hx28_25, hr25⟩ := step_or_bv_ex (idx := 2471) (by decide) hpc24 dec_2471 hx28_24 hx30_24 (by decide)
    have hm25_1 : s25.mem = s1.mem := hm25.trans (hm24.trans (hm23.trans hm22_1))
    have hx28_25v : s25.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0) := by
      rw [hx28_25]
      have h0_iff : (rdW s1 (elay.xAddr r) ||| rdW s1 (elay.xAddr r + 8)) = 0#64 ↔ xr = 0 := by
        rw [← hxr1]; exact (getS2_eq_zero_iff s1 (elay.xAddr r)).symm
      dsimp only [nz']; cases nz <;> by_cases hxr0 : xr = 0 <;> simp [h0_iff, hxr0] <;> decide
    have hx5_25 : s25.getReg .x5 = BitVec.ofNat 64 elay.eb :=
      (hr25 .x5 (by decide)).trans ((hr24 .x5 (by decide)).trans ((hr23 .x5 (by decide)).trans ((hr22 .x5 (by decide)).trans
        ((hr21 .x5 (by decide)).trans ((hr20 .x5 (by decide)).trans ((hr19 .x5 (by decide)).trans ((hr18 .x5 (by decide)).trans hx5_17)))))))
    have hx6_25 : s25.getReg .x6 = BitVec.ofNat 64 r :=
      (hr25 .x6 (by decide)).trans ((hr24 .x6 (by decide)).trans ((hr23 .x6 (by decide)).trans ((hr22 .x6 (by decide)).trans
        ((hr21 .x6 (by decide)).trans ((hr20 .x6 (by decide)).trans ((hr19 .x6 (by decide)).trans ((hr18 .x6 (by decide)).trans hx6_17)))))))
    have hregs25 : FPRegs elay.toFPLayout s25 := FPRegs.of_sregs (fun reg hmem => by
      have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x28 ∧ reg ≠ .x29 ∧ reg ≠ .x30 ∧ reg ≠ .x31 := by
        rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr25 reg hne.2.2.2.1).trans ((hr24 reg hne.2.2.2.2.2.1).trans ((hr23 reg hne.2.2.2.2.2.1).trans ((hr22 reg hne.2.2.2.2.2.2).trans
        ((hr21 reg hne.2.2.2.2.2.1).trans ((hr20 reg hne.2.2.2.2.1).trans ((hr19 reg hne.2.2.2.2.1).trans ((hr18 reg hne.2.2.1).trans
          ((hr17 reg hne.2.2.2.1).trans ((hr16 reg hne.2.2.2.1).trans ((hr15 reg hne.2.2.2.1).trans ((hr14 reg hne.2.2.1).trans
            ((hr13 reg hne.2.1).trans ((hr12 reg hne.1).trans (hr11 reg))))))))))))))) hregs10
    have hr_to25 := ((((((((hr_to10.thenDo (GuardedRunsLe.of_exact r11)).thenDo (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo
      (GuardedRunsLe.of_exact r14)).thenDo (GuardedRunsLe.of_exact r15)).thenDo (GuardedRunsLe.of_exact r16)).thenDo (GuardedRunsLe.of_exact r17)).thenDo
      (((((((GuardedRunsLe.of_exact r18).thenDo (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo
        (GuardedRunsLe.of_exact r21)).thenDo (GuardedRunsLe.of_exact r22)).thenDo (GuardedRunsLe.of_exact r23)).thenDo
        ((GuardedRunsLe.of_exact r24).thenDo (GuardedRunsLe.of_exact r25))))
    by_cases hr0 : r = 0
    · obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_beq_ex (idx := 2472) (target := lbl_en128_leaf) (by decide) hpc25 dec_2472
        (Or.inl ⟨by rw [hx6_25, hr0, getReg_x0], pc_branch_fwd (idx := 2472) (off := 32) (target := 2480) (by decide) (by decide)⟩)
      exact ⟨s26, FPRegs.of_sregs (fun reg _ => hr26 reg) hregs25, by rw [getS_of_mem_eq (hm26.trans hm25_1), hrem1],
        fun h => (hlt1 h).elim,
        fun _ => ⟨(hr_to25.thenDo (GuardedRunsLe.of_exact r26)).mono (by omega) (by omega), hpc26, hm26.trans hm25_1,
          (hr26 .x5).trans hx5_25, (hr26 .x28).trans hx28_25v⟩,
        fun h => by omega⟩
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      have hne0 : BitVec.ofNat 64 r ≠ 0#64 := by
        intro hc; have := congrArg BitVec.toNat hc
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this; omega
      obtain ⟨s26, r26, hpc26, hm26, hr26⟩ := step_beq_ex (idx := 2472) (target := 2473) (by decide) hpc25 dec_2472
        (Or.inr ⟨by rw [hx6_25, getReg_x0]; exact hne0, rfl⟩)
      obtain ⟨s27, r27, hpc27, hm27, hx6_27, hr27⟩ := step_addi_neg1_ex (idx := 2473) (by decide) hpc26 dec_2473
        ((hr26 .x6).trans hx6_25) hr_pos (by omega) (by decide)
      obtain ⟨s28, r28, hpc28, hwr28, hfr28, hr28⟩ := step_sd_ex (idx := 2474) (addr := elay.eb + 24) (by decide) hpc27 dec_2474
        (by rw [(hr27 .x5 (by decide)).trans ((hr26 .x5).trans hx5_25), show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
        he24w.1 he24w.2.1 he24w.2.2
      obtain ⟨s29, r29, hpc29, hm29, hx7_29, hr29⟩ := step_slli3_nat_ex (idx := 2475) (by decide) hpc28 dec_2475 ((hr28 .x6).trans hx6_27) (by omega) (by decide)
      obtain ⟨s30, r30, hpc30, hm30, hx29_30, hr30⟩ := step_ld_ex (idx := 2476) (addr := elay.eb + 88) (by decide) hpc29 dec_2476
        (by rw [(hr29 .x5 (by decide)).trans ((hr28 .x5).trans ((hr27 .x5 (by decide)).trans ((hr26 .x5).trans hx5_25))),
                show (88 : BitVec 12) = BitVec.ofNat 12 88 from rfl, bv64_add_sext12_nat (by decide)]) he88.1 he88.2.1 he88.2.2 (by decide)
      obtain ⟨s31, r31, hpc31, hm31, hx29_31, hr31⟩ := step_add_nat_ex (idx := 2477) (by decide) hpc30 dec_2477
        (by rw [hx29_30, rdW_of_mem_eq hm29, hfr28 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by omega), rdW_of_mem_eq (hm27.trans (hm26.trans hm25_1)), hptrs1.hpnz])
        ((hr30 .x7 (by decide)).trans hx7_29) (by decide)
      have hnz_m1 := elay.nzArr_ok.word (show r - 1 < FP_MAX_Q by omega)
      obtain ⟨s32, r32, hpc32, hwr32, hfr32, hr32⟩ := step_sd_ex (idx := 2478) (addr := elay.nzAddr (r - 1)) (by decide) hpc31 dec_2478
        (by rw [hx29_31, sext12_zero, BitVec.add_zero]; rfl) hnz_m1.1 hnz_m1.2.1 hnz_m1.2.2
      obtain ⟨s33, r33, hpc33, hm33, hr33⟩ := step_j_ex (idx := 2479) (target := lbl_en128_fresh) (by decide) hpc32 dec_2479
        (pc_jal_bwd (idx := 2479) (off := 2095964) (target := 2182) (by decide) (by decide) (by decide) (by decide))
      have hregs33 : FPRegs elay.toFPLayout s33 := FPRegs.of_sregs (fun reg hmem => by
        have hne : reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x29 := by rcases hmem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr33 reg).trans ((hr32 reg).trans ((hr31 reg hne.2.2).trans ((hr30 reg hne.2.2).trans ((hr29 reg hne.2.1).trans ((hr28 reg).trans ((hr27 reg hne.1).trans (hr26 reg)))))))) hregs25
      have hmem33_1 : MemExcept s1 s33 (fun addr => addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1)) := fun addr ha hnot => by
        rw [rdW_of_mem_eq hm33, hfr32 addr ha (fun heq => hnot (Or.inr heq)), rdW_of_mem_eq (hm31.trans (hm30.trans hm29)),
            hfr28 addr ha (fun heq => hnot (Or.inl heq)), rdW_of_mem_eq (hm27.trans (hm26.trans hm25_1))]
      have hrem_33 : getS s33 (elay.remAddr r) FP_L_W = rem' :=
        (hmem33_1.getS_eq hremr_ok.lt_pow64 (fun w hw h => by
          simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase] at h
          rcases h with h | h <;> omega)).trans hrem1
      have hcur_33 : rdW s33 (elay.eb + 24) = BitVec.ofNat 64 (r - 1) := by
        rw [rdW_of_mem_eq hm33, hfr32 _ (by have := elay.ehdr_ok.lt_pow64; omega) (by
              simp [EnumLayout.nzAddr, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase]; omega),
            rdW_of_mem_eq (hm31.trans (hm30.trans hm29)), hwr28, hx6_27]
      have hnz_33 : rdW s33 (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0) := by
        rw [rdW_of_mem_eq hm33, hwr32, hr31 .x28 (by decide), hr30 .x28 (by decide), hr29 .x28 (by decide),
            hr28 .x28, hr27 .x28 (by decide), hr26 .x28, hx28_25v]
      have hr_tail := (((((((GuardedRunsLe.of_exact r26).thenDo (GuardedRunsLe.of_exact r27)).thenDo (GuardedRunsLe.of_exact r28)).thenDo
        (GuardedRunsLe.of_exact r29)).thenDo (GuardedRunsLe.of_exact r30)).thenDo (GuardedRunsLe.of_exact r31)).thenDo
        (GuardedRunsLe.of_exact r32)).thenDo (GuardedRunsLe.of_exact r33)
      exact ⟨s33, hregs33, hrem_33, fun h => (hlt1 h).elim, fun h => by omega,
        fun _ => ⟨(hr_to25.thenDo hr_tail).mono (by omega) (by omega), hpc33, hmem33_1, hcur_33, hnz_33⟩⟩

/-- Combined `en128_try` body (`2352..2479`): when `xr ≤ hi`, computes `rem' = rem - fpTerm` and dispatches. -/
theorem run_en128_try_body {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {a b r : Nat} {nz : Bool} {xr hi sj D_r rem : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (hq_le : b - a ≤ FP_MAX_Q) (hle : xr ≤ hi)
    (hDr_pos : 0 < D_r) (hbnd : Try128ArithBounds sj xr D_r rem)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hptrs : EnumPtrs elay a b s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (htone : getS s (elay.slot 20) FP_L_W = 1)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hnz_mem : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0))
    (hsj_mem : getS s (elay.sjAddr r) FP_L_W = sj)
    (hDr_mem : getS s (elay.dAddr (a + r)) FP_L_W = D_r)
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem) :
    let rem' : Int := rem - fpTerm FP_P D_r sj xr
    let nz' : Bool := nz || decide (xr ≠ 0)
    ∃ sf : State,
      FPRegs elay.toFPLayout sf ∧
      getS sf (elay.remAddr r) FP_L_W = rem' ∧
      (rem' < 1 →
        GuardedRunsLe regions s sf cyEn128TryFail cyEn128TryFail ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W))) ∧
      (1 ≤ rem' ∧ r = 0 →
        GuardedRunsLe regions s sf cyEn128TryPass cyEn128TryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_leaf) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        sf.getReg .x5 = BitVec.ofNat 64 elay.eb ∧
        sf.getReg .x28 = BitVec.ofNat 64 (if nz' then 1 else 0)) ∧
      (1 ≤ rem' ∧ 0 < r →
        GuardedRunsLe regions s sf cyEn128TryPass cyEn128TryPass ∧
        sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) ∧
        MemExcept s sf (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 24 ∨ addr = elay.nzAddr (r - 1) ∨
          InRange addr (elay.remAddr r) (elay.remAddr r + 8 * FP_L_W)) ∧
        rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r - 1) ∧
        rdW sf (elay.nzAddr (r - 1)) = BitVec.ofNat 64 (if nz' then 1 else 0)) := by
  intro rem' nz'
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hrem1⟩ :=
    run_en128_try_rem elay hrq hab hq_le hle hDr_pos hbnd hpc hregs hptrs hcur hxr_mem hhi_mem hsj_mem hDr_mem hrem_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_levelMod (r := r) (by omega) hptrs (hmem1.mono fun addr h => by
    rcases h with h | h
    · exact Or.inl h
    · unfold InRange at h; simp [EnumLayout.remAddr] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩)))))))))
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega), hcur]
  have htone1 : getS s1 (elay.slot 20) FP_L_W = 1 :=
    (hmem1.getS_eq (elay.slot_ok (idx := 20) (w := 1) (by decide)).lt_pow64 (fun w hw h => by
      have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega)).trans htone
  have hxr1 : getS s1 (elay.xAddr r) 2 = xr :=
    (hmem1.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega)).trans hxr_mem
  have hnz1 : rdW s1 (elay.nzAddr r) = BitVec.ofNat 64 (if nz then 1 else 0) := by
    rw [hmem1 _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, EnumLayout.remBase, EnumLayout.nzBase, EnumLayout.hiBase, EnumLayout.bestXBase, EnumLayout.xBase, FPLayout.tb, FPLayout.slot] at h hge_eb
      rcases h with (h|h|h|h)|h <;> omega), hnz_mem]
  obtain ⟨sf, hregsf, hremf, hf1, hf2, hf3⟩ := run_en128_try_dispatch elay hrq hq_le hpc1 hregs1 hptrs1 hcur1 htone1 hxr1 hnz1 hrem1
  refine ⟨sf, hregsf, hremf, ?_, ?_, ?_⟩
  · intro h; obtain ⟨r2, hpc2, hm2⟩ := hf1 h
    exact ⟨(r1.thenDo r2).mono (by unfold cyEn128TryFail; omega) (by unfold cyEn128TryFail; omega), hpc2, hmem1.trans (MemExcept.of_mem_eq hm2 _)⟩
  · intro h; obtain ⟨r2, hpc2, hm2, hx5, hx28⟩ := hf2 h
    exact ⟨(r1.thenDo r2).mono (by unfold cyEn128TryPass cyEn128TryFail; omega) (by unfold cyEn128TryPass cyEn128TryFail; omega),
      hpc2, hmem1.trans (MemExcept.of_mem_eq hm2 _), hx5, hx28⟩
  · intro h; obtain ⟨r2, hpc2, hm2, hcur2, hnz2⟩ := hf3 h
    exact ⟨(r1.thenDo r2).mono (by unfold cyEn128TryPass cyEn128TryFail; omega) (by unfold cyEn128TryPass cyEn128TryFail; omega),
      hpc2, (hmem1.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inr h)))).trans
        (hm2.mono fun _ h => h.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))), hcur2, hnz2⟩

/-! ## Section 4: High-Level DFS Combinators (`run_en128_fresh_pair`, `run_en128_try_finish`, `run_en128_leaf_loop`, `run_en128_int_loop_gen`) -/

theorem fpSj_congr_tail128 {MU : Nat → Nat → Int} {a r q : Nat} {x y : Nat → Int}
    (h : ∀ u, r < u → u < q → x u = y u) : fpSj MU a r q x = fpSj MU a r q y := by
  unfold fpSj; refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mem_Ico] at hu; rw [h u (by omega) hu.2]

theorem fpTailRho_succ128 {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a r q : Nat} {x : Nat → Int} (hr : r < q) :
    fpTailRho P MU D a r q x = fpTerm P (D (a + r)) (fpSj MU a r q x) (x r) + fpTailRho P MU D a (r + 1) q x := by
  unfold fpTailRho; rw [Finset.sum_eq_sum_Ico_succ_bot hr]

theorem fpTailRho_congr128 {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat} {x y : Nat → Int}
    (h : ∀ u, s ≤ u → u < q → x u = y u) : fpTailRho P MU D a s q x = fpTailRho P MU D a s q y := by
  unfold fpTailRho; refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mem_Ico] at hu
  rw [h u hu.1 hu.2, fpSj_congr_tail128 fun t ht1 ht2 => h t (by omega) ht2]

theorem fpTailRho_le_fpRho128 {P : Nat} {MU : Nat → Nat → Int} {D : Nat → Int} {a s q : Nat} {x : Nat → Int}
    (hD : ∀ j < q, 0 < D (a + j)) : fpTailRho P MU D a s q x ≤ fpRho P MU D a q x := by
  unfold fpRho fpTailRho
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_Ico.mpr ⟨Nat.zero_le j, (Finset.mem_Ico.mp hj).2⟩)
    (fun j hj _ => fpTerm_nonneg (hD j (Finset.mem_Ico.mp hj).2))

theorem run_en128_fresh_pair {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {x_suf bestX0 : Nat → Int} {rem bestRem0 : Int} {s : State}
    (hrq : r < b - a) (hab : b ≤ k) (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (r + 1) (b - a) x_suf)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh))
    (hregs : FPRegs elay.toFPLayout s)
    (hst : Enum128Static elay MU D a b ret s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hnz : rdW s (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hrem_mem : getS s (elay.remAddr (r + 1)) FP_L_W = rem)
    (hx_mem : ∀ u, r < u → u < b - a → getS s (elay.xAddr u) 2 = x_suf u)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem0)
    (hbx_mem : ∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX0 t) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyEn128Fresh (b - a)) (cyEn128Fresh (b - a)) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (Enum128DfsMod elay r) ∧
      Enum128Static elay MU D a b ret sf ∧
      rdW sf (elay.eb + 24) = BitVec.ofNat 64 r ∧
      getS sf (elay.xAddr r) 2 = fpLoFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x_suf) ∧
      getS sf (elay.hiAddr r) 2 = fpHiFast FP_P (D (a + r)) rem (fpSj MU a r (b - a) x_suf) ∧
      rdW sf (elay.nzAddr r) = BitVec.ofNat 64 (if ∃ t, r < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sf (elay.sjAddr r) FP_L_W = fpSj MU a r (b - a) x_suf ∧
      getS sf (elay.remAddr (r + 1)) FP_L_W = rem ∧
      (∀ u, r < u → u < b - a → getS sf (elay.xAddr u) 2 = x_suf u) ∧
      getS sf elay.bestRemAddr FP_L_W = bestRem0 ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX0 t) := by
  have htail := harith.htail_ok r hrq x_suf rem hrem_pos hrem_eq
  have hq_le := harith.hq_le
  have hr_max : r < FP_MAX_Q := Nat.lt_of_lt_of_le hrq hq_le
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧
      elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧
      elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hrem_le_r0 : rem ≤ fpRem0 (D a) := by
    have hnn := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := r + 1) (q := b - a)
      (fun j _ hj => harith.hD_pos hj) x_suf
    linarith
  have hrem_lt_D : rem < 2 ^ 14 * D (a + r) := lt_of_le_of_lt hrem_le_r0 (harith.hrem0_ratio r hrq)
  obtain ⟨s1, r1, hpc1, hregs1, hmem1, hsj1⟩ := run_en128_fresh_sj elay MU x_suf hrq hab hq_le
    (fun u hu1 hu2 => by have := htail.1 u (by omega) hu2; omega)
    (fun t ht1 ht2 => htail.2.1 t (by omega) ht2)
    hpc hregs hst.hptrs hcur (fun u hu1 hu2 => hx_mem u (by omega) hu2)
    (fun u hu1 hu2 => hst.hMU u r hu2 (by omega))
  have hmem1_dfs : MemExcept s s1 (Enum128DfsMod elay r) := hmem1.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · unfold InRange at h; simp [EnumLayout.sjAddr] at h
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by rw [Nat.add_mul, Nat.one_mul]; omega⟩))))))))))
  have hst1 := enum128Static_of_dfsMod hab hq_le hr_max hst hmem1_dfs
  have hcur1 : rdW s1 (elay.eb + 24) = BitVec.ofNat 64 r := by
    rw [hmem1 _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
      rcases h with (h|h|h|h)|h|h <;> omega), hcur]
  have hrem1 : getS s1 (elay.remAddr (r + 1)) FP_L_W = rem :=
    (hmem1.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      have : (r + 1) * (8 * FP_L_W) + 8 * w < (FP_MAX_Q + 1) * (8 * FP_L_W) := by
        have h1 : (r + 1) * (8 * FP_L_W) ≤ FP_MAX_Q * (8 * FP_L_W) := Nat.mul_le_mul_right _ (by omega)
        have h2 : (FP_MAX_Q + 1) * (8 * FP_L_W) = FP_MAX_Q * (8 * FP_L_W) + 8 * FP_L_W := by rw [Nat.add_mul, Nat.one_mul]
        omega
      rcases h with (h|h|h|h)|h|h <;> omega)).trans hrem_mem
  obtain ⟨s2, r2, hpc2, hregs2, hmem2, hhi2, hlo2⟩ :=
    run_en128_iv_fast elay hrq hab hq_le (harith.hD_ge r hrq) (harith.hD_lt r hrq) hrem_pos hrem_lt_D htail.2.2.1
      hpc1 hregs1 hst1.hptrs hcur1 hst1.htone hrem1 (hst1.hD r hrq) hsj1
  have hmem2_dfs : MemExcept s1 s2 (Enum128DfsMod elay r) := hmem2.mono fun addr h => Or.inl (by
    rcases h with h|h|h
    · exact Or.inl h
    · unfold InRange at h; simp [EnumLayout.hiAddr] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
    · unfold InRange at h; simp [EnumLayout.xAddr] at h; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
  have hmem_tot := hmem1_dfs.trans hmem2_dfs
  have hst2 := enum128Static_of_dfsMod hab hq_le hr_max hst1 hmem2_dfs
  have hdisj2_eb24 : ¬(EnumScratchMod elay (elay.eb + 24) ∨ InRange (elay.eb + 24) (elay.hiAddr r) (elay.hiAddr r + 16) ∨
      InRange (elay.eb + 24) (elay.xAddr r) (elay.xAddr r + 16)) := fun h => by
    unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
    rcases h with (h|h|h|h)|h|h <;> omega
  refine ⟨s2, (r1.thenDo r2).mono (by unfold cyEn128Fresh; omega) (by unfold cyEn128Fresh; omega),
    hpc2, hregs2, hmem_tot, hst2,
    by rw [hmem2 _ (by have := elay.ehdr_ok.lt_pow64; omega) hdisj2_eb24, hcur1],
    hlo2, hhi2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem2 _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1 _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hnz]
  · rw [hmem2.getS_eq (elay.sjAddr_ok hr_max).lt_pow64 (fun w hw h => by
          have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
          unfold EnumScratchMod InRange at h
          simp only [EnumLayout.sjAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hsj1]; rfl
  · rw [hmem2.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hrem1]
  · intro u hu1 hu2
    rw [hmem2.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.hiAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hx_mem u hu1 hu2]
  · rw [hmem2.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hbr_mem]
  · intro t ht
    rw [hmem2.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.hiAddr, EnumLayout.xAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega),
        hmem1.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.sjAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h <;> omega), hbx_mem t ht]

theorem run_en128_try_finish {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b r ret : Nat} {xr hi bestRem : Int} {bestX : Nat → Int} {s : State}
    (hrq : r < b - a) (hq_le : b - a ≤ FP_MAX_Q) (hret : 4096 + 4 * ret < 2 ^ 64)
    (hgt : hi < xr)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs : FPRegs elay.toFPLayout s)
    (hst : Enum128Static elay MU D a b ret s)
    (hcur : rdW s (elay.eb + 24) = BitVec.ofNat 64 r)
    (hxr_mem : getS s (elay.xAddr r) 2 = xr)
    (hhi_mem : getS s (elay.hiAddr r) 2 = hi)
    (hbr_mem : getS s elay.bestRemAddr FP_L_W = bestRem)
    (hbx_mem : ∀ t < b - a, getS s (elay.bestXAddr t) 2 = bestX t) :
    ∃ sf : State, GuardedRunsLe regions s sf cyEn128TailUp cyEn128TailUp ∧
      FPRegs elay.toFPLayout sf ∧
      MemExcept s sf (Enum128DfsMod elay r) ∧
      (r + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (r + 1)) ∧
      (r + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
      getS sf elay.bestRemAddr FP_L_W = bestRem ∧
      (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX t) := by
  obtain ⟨s1, r1, hpc1, hregs1, hm1⟩ := run_en128_try_exit elay (by omega) hgt hpc hregs hst.hptrs hcur hxr_mem hhi_mem
  have hptrs1 : EnumPtrs elay a b s1 := enumPtrs_of_dfsMod128 (r := r) (by omega) hst.hptrs (MemExcept.of_mem_eq hm1 _)
  obtain ⟨s2, r2, hregs2, hlt2, heq2⟩ := run_en128_up elay hq_le hrq hret hpc1 hregs1 hptrs1
    (by rw [rdW_of_mem_eq hm1, hcur]) (by rw [rdW_of_mem_eq hm1, hst.hra])
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧ elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  by_cases hlt : r + 1 < b - a
  · obtain ⟨hpc2, hmem2, hcur2⟩ := hlt2 hlt
    have hmem_tot : MemExcept s s2 (Enum128DfsMod elay r) :=
      (MemExcept.of_mem_eq hm1 _).trans ((MemExcept.of_memOnlyIn_range hmem2).mono fun _ h => Or.inr h)
    refine ⟨s2, (r1.thenDo r2).mono (by unfold cyEn128TailUp; omega) (by unfold cyEn128TailUp; omega),
      hregs2, hmem_tot, fun _ => ⟨hpc2, hcur2⟩, fun h => by omega, ?_, ?_⟩
    · rw [(MemExcept.of_memOnlyIn_range hmem2).getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange at h; omega), getS_of_mem_eq hm1, hbr_mem]
    · intro t ht
      rw [(MemExcept.of_memOnlyIn_range hmem2).getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.bestXAddr] at h; omega),
          getS_of_mem_eq hm1, hbx_mem t ht]
  · have heq : r + 1 = b - a := by omega
    obtain ⟨hpc2, hm2⟩ := heq2 heq
    have hm_tot : s2.mem = s.mem := hm2.trans hm1
    exact ⟨s2, (r1.thenDo r2).mono (by unfold cyEn128TailUp; omega) (by unfold cyEn128TailUp; omega),
      hregs2, MemExcept.of_mem_eq hm_tot _, fun h => by omega, fun _ => hpc2,
      by rw [getS_of_mem_eq hm_tot, hbr_mem], fun t ht => by rw [getS_of_mem_eq hm_tot, hbx_mem t ht]⟩

private theorem toNat_zero_gt128 {cur hi : Int} (hle : cur ≤ hi + 1) (h0 : (hi + 1 - cur).toNat = 0) : hi < cur := by omega
private theorem toNat_succ_step128 {cur hi : Int} {m : Nat} (hle : cur ≤ hi + 1) (hs : (hi + 1 - cur).toNat = m + 1) :
    cur ≤ hi ∧ cur + 1 ≤ hi + 1 ∧ (hi + 1 - (cur + 1)).toNat = m := by omega

private theorem run_en128_leaf_iter {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (hrq : 0 < b - a) (hab : b ≤ k) (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hcur_lo : fpLoFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi)
    (hhi_eq : hi = fpHiFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf))
    (hbInv : BestInv128 MU D a (b - a) bRem bX)
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : Enum128Static elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 0)
    (hx0_c : getS sc (elay.xAddr 0) 2 = cur)
    (hhi_c : getS sc (elay.hiAddr 0) 2 = hi)
    (hnz_c : rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr 1) FP_L_W = rem)
    (hxu_c : ∀ u, 0 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u)
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) :
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn' (cyEn128TryLeaf (b - a)) (cyEn128TryLeaf (b - a)) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (Enum128DfsMod elay 0) ∧
      Enum128Static elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 0 ∧
      getS sn' (elay.xAddr 0) 2 = cur + 1 ∧
      getS sn' (elay.hiAddr 0) 2 = hi ∧
      rdW sn' (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf ∧
      getS sn' (elay.remAddr 1) FP_L_W = rem ∧
      (∀ u, 0 < u → u < b - a → getS sn' (elay.xAddr u) 2 = x_suf u) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn' (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  have htail := harith.htail_ok 0 hrq x_suf rem hrem_pos hrem_eq
  have hlo_bnd := htail.2.2.2.1.1
  have hhi_bnd := htail.2.2.2.1.2
  have hbnd_cur := htail.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have hq_le := harith.hq_le
  have hDr_pos := harith.hD_pos hrq
  have hrem0_pos : 0 < fpRem0 (D a) := by
    have := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
    linarith
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧ elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let sj := fpSj MU a 0 (b - a) x_suf
  let nz0 : Bool := decide (∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  let nz' : Bool := nz0 || decide (cur ≠ 0)
  let x_cur : Nat → Int := fun t => if t = 0 then cur else x_suf t
  obtain ⟨st, hregst, hremt, hfail, hleaf_br, _⟩ :=
    run_en128_try_body elay (nz := nz0) hrq hab hq_le hcur_le hDr_pos hbnd_cur
      hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hx0_c hhi_c
      (by simpa [nz0] using hnz_c) hsj_c (hst_c.hD 0 hrq) hrem_c
  generalize hrem'_eq : rem - fpTerm FP_P (D (a + 0)) sj cur = rem' at hremt hfail hleaf_br
  have hrem'_w : RemDef128 rem' (rem - fpTerm FP_P (D (a + 0)) sj cur) := ⟨hrem'_eq.symm⟩
  clear hrem'_eq
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn (cyEn128TryPass + cyEn128Leaf (b - a)) (cyEn128TryPass + cyEn128Leaf (b - a)) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
        InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
        InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
        InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → y 0 = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hlt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hlt1
      refine ⟨st, bRem, bX, rf.mono (by unfold cyEn128TryPass; omega) (by unfold cyEn128TryPass; omega),
        hpcf, hregst, hmemf.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h))),
        ?_, ?_, hbInv, le_rfl, ?_⟩
      · rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by decide)
          rcases h with (h|h|h|h)|h <;> omega), hbr_c]
      · intro t ht
        rw [hmemf.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h <;> omega), hbx_c t ht]
      · intro y hy_u hy0 _ hy_tree
        have hrho_y : fpRho FP_P MU D a (b - a) y = fpTerm FP_P (D (a + 0)) sj cur + fpTailRho FP_P MU D a 1 (b - a) x_suf := by
          unfold fpRho; rw [fpTailRho_succ128 hrq, hy0, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
            fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hrem_ge1 : 1 ≤ rem' := not_lt.mp hlt1
      obtain ⟨rp, hpcp, hmemp, hx5p, hx28p⟩ := hleaf_br ⟨hrem_ge1, rfl⟩
      have hmemp_dfs : MemExcept sc st (Enum128DfsMod elay 0) := hmemp.mono fun addr h => Or.inl (by
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h ⊢; exact h))))))))))
      have hst_t := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem :=
        (hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by decide)
          rcases h with (h|h|h|h)|h <;> omega)).trans hbr_c
      have hx_t : ∀ t < b - a, getS st (elay.xAddr t) 2 = x_cur t := fun t ht => by
        rw [hmemp.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h <;> omega)]
        by_cases ht0 : t = 0
        · subst ht0; simp [x_cur, hx0_c]
        · simp [x_cur, ht0, hxu_c t (Nat.pos_of_ne_zero ht0) ht]
      have hrem'_le : rem' ≤ fpRem0 (D a) := by
        have h1 := fpTerm_nonneg (P := FP_P) (sj := sj) (xr := cur) hDr_pos
        have h2 := fpTailRho_nonneg (P := FP_P) (MU := MU) (D := D) (a := a) (r := 1) (q := b - a) (fun j _ hj => harith.hD_pos hj) x_suf
        linarith [hrem'_w.eq]
      obtain ⟨sl, rl, hpcl, hregsl, hmeml, hleaf_res⟩ := run_en128_leaf elay hrq hq_le hrem0_pos.le harith.hrem0_lt
        (lt_of_lt_of_le zero_lt_one hrem_ge1) hrem'_le hbInv.1 hbInv.2.1 hpcp hregst hst_t.hptrs hx5p hx28p hst_t.hrem0 hremt hbr_t hx_t
      have hrho_cur : fpRho FP_P MU D a (b - a) x_cur = fpRem0 (D a) - rem' := by
        unfold fpRho; rw [fpTailRho_succ128 hrq]
        have h0 : x_cur 0 = cur := by simp [x_cur]
        have hsj_eq : fpSj MU a 0 (b - a) x_cur = sj := fpSj_congr_tail128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
        have htail_eq : fpTailRho FP_P MU D a 1 (b - a) x_cur = fpTailRho FP_P MU D a 1 (b - a) x_suf :=
          fpTailRho_congr128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hu1)]
        rw [h0, hsj_eq, htail_eq]; linarith [hrem'_w.eq]
      have hmem_cl : MemExcept sc sl (fun addr => EnumScratchMod elay addr ∨ addr = elay.eb + 40 ∨
          InRange addr (elay.remAddr 0) (elay.remAddr 0 + 8 * FP_L_W) ∨
          InRange addr elay.bestRemAddr (elay.bestRemAddr + 8 * FP_L_W) ∨
          InRange addr elay.bestXBase (elay.bestXBase + 16 * FP_MAX_Q)) :=
        (hmemp.mono fun _ h => h.elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))).trans
          (hmeml.mono fun _ h => by
            rcases h with h|h|h|h
            · exact Or.inl h
            · exact Or.inr (Or.inl h)
            · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h))))
      by_cases hupd : (nz' = true) ∧ fpRem0 (D a) - rem' < bRem
      · rw [if_pos hupd] at hleaf_res
        have hnz_cur : ∃ t < b - a, x_cur t ≠ 0 := by
          rcases Bool.or_eq_true_iff.mp hupd.1 with h1 | h2
          · rw [decide_eq_true_eq] at h1; obtain ⟨t, ht1, ht2, ht3⟩ := h1; exact ⟨t, ht2, by simp [x_cur, Nat.ne_of_gt ht1, ht3]⟩
          · rw [decide_eq_true_eq] at h2; exact ⟨0, hrq, by simp [x_cur, h2]⟩
        refine ⟨sl, fpRem0 (D a) - rem', x_cur, rp.thenDo rl, hpcl, hregsl, hmem_cl, hleaf_res.1, hleaf_res.2,
          ⟨Int.sub_nonneg.mpr hrem'_le, Int.sub_le_self _ (le_trans zero_le_one hrem_ge1), fun _ => ⟨hnz_cur, hrho_cur⟩⟩,
          le_of_lt hupd.2, ?_⟩
        intro y hy_u hy0 _ _
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
          fpTailRho_congr128 fun u _ hu2 => by
            by_cases hu0 : u = 0
            · subst hu0; simp [x_cur, hy0]
            · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
        rw [hrho_eq, hrho_cur]
      · rw [if_neg hupd] at hleaf_res
        have hbx_sl : ∀ t < b - a, getS sl (elay.bestXAddr t) 2 = bX t := fun t ht => by
          rw [hleaf_res.2 t ht, hmemp.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
            have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
            unfold EnumScratchMod InRange at h
            simp only [EnumLayout.bestXAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
            rcases h with (h|h|h|h)|h <;> omega), hbx_c t ht]
        refine ⟨sl, bRem, bX, rp.thenDo rl, hpcl, hregsl, hmem_cl, hleaf_res.1, hbx_sl, hbInv, le_rfl, ?_⟩
        intro y hy_u hy0 hy_nz _
        have hnz'_t : nz' = true := by
          obtain ⟨t, ht1, ht2⟩ := hy_nz
          by_cases ht0 : t = 0
          · subst ht0; simp only [nz', Bool.or_eq_true, decide_eq_true_eq]; right; exact hy0 ▸ ht2
          · simp only [nz', nz0, Bool.or_eq_true, decide_eq_true_eq]; left; exact ⟨t, Nat.pos_of_ne_zero ht0, ht1, by rw [← hy_u t (Nat.pos_of_ne_zero ht0) ht1]; exact ht2⟩
        have hrho_eq : fpRho FP_P MU D a (b - a) y = fpRem0 (D a) - rem' := by
          have h1 : fpRho FP_P MU D a (b - a) y = fpRho FP_P MU D a (b - a) x_cur :=
            fpTailRho_congr128 fun u _ hu2 => by
              by_cases hu0 : u = 0
              · subst hu0; simp [x_cur, hy0]
              · simp [x_cur, hu0, hy_u u (Nat.pos_of_ne_zero hu0) hu2]
          rw [h1, hrho_cur]
        rw [hrho_eq]; by_contra hlt; push Not at hlt; exact hupd ⟨hnz'_t, hlt⟩
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  have hmemn_dfs : MemExcept sc sn (Enum128DfsMod elay 0) := hmemn.mono fun addr h => Or.inl (by
    rcases h with h|h|h|h|h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h ⊢; exact h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  have hst_n := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemn_dfs
  have hcur_n : rdW sn (elay.eb + 24) = BitVec.ofNat 64 0 := by
    rw [hmemn _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by
      unfold EnumScratchMod InRange at h
      simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
      rcases h with (h|h|h|h)|h|h|h|h <;> omega), hcur_c]
  have hx0_n : getS sn (elay.xAddr 0) 2 = cur :=
    (hmemn.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
      unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
      rcases h with (h|h|h|h)|h|h|h|h <;> omega)).trans hx0_c
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hx0_n'⟩ := run_en128_next elay (by omega) (by linarith) (by linarith) hpcn hregsn hst_n.hptrs hcur_n hst_n.htone hx0_n
  have hmem_n'_dfs : MemExcept sn sn' (Enum128DfsMod elay 0) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.xAddr] at h; omega))))))
  have hst_n' := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (by unfold cyEn128TryLeaf; omega) (by unfold cyEn128TryLeaf; omega),
    hpcn', hregsn', hmemn_dfs.trans hmem_n'_dfs, hst_n', ?_, hx0_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h|h|h|h <;> omega), hhi_c]
  · rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)),
        hmemn _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h|h|h|h <;> omega), hnz_c]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := Nat.le_mul_of_pos_left _ (by decide)
          rcases h with (h|h|h|h)|h|h|h|h <;> omega), hsj_c]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          have hLW : FP_L_W = 94 := rfl; have hQ : FP_MAX_Q = 104 := rfl
          unfold EnumScratchMod InRange at h
          simp only [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h|h <;> omega), hrem_c]
  · intro u hu1 hu2
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega),
        hmemn.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h|h|h|h <;> omega), hxu_c u hu1 hu2]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.xAddr] at h; omega), hbxn t ht]

theorem run_en128_leaf_loop {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b ret : Nat} {x_suf : Nat → Int} {rem hi : Int}
    (hrq : 0 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a 1 (b - a) x_suf)
    (hhi_eq : hi = fpHiFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLoFast FP_P (D (a + 0)) rem (fpSj MU a 0 (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv128 MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) →
      FPRegs elay.toFPLayout sc →
      Enum128Static elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 0 →
      getS sc (elay.xAddr 0) 2 = cur →
      getS sc (elay.hiAddr 0) 2 = hi →
      rdW sc (elay.nzAddr 0) = BitVec.ofNat 64 (if ∃ t, 0 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr 0) FP_L_W = fpSj MU a 0 (b - a) x_suf →
      getS sc (elay.remAddr 1) FP_L_W = rem →
      (∀ u, 0 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf (cnt * cyEn128TryLeaf (b - a) + cyEn128TailUp) (cnt * cyEn128TryLeaf (b - a) + cyEn128TailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (Enum128DfsMod elay 0) ∧
        (1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 1) ∧
        (1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bX' t) ∧
        BestInv128 MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, 0 < u → u < b - a → y u = x_suf u) → cur ≤ y 0 → y 0 ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX _ hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt128 hhi_c hcnt
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ :=
      run_en128_try_finish elay hrq harith.hq_le hret hgt hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hbr_c hbx_c
    exact ⟨su, bRem, bX, ru.mono (by omega) (by omega), hregsu, hmemu, hlt_u, heq_u, hbru, hbxu, hbInv, le_rfl,
      fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step128 hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hx0_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en128_leaf_iter elay hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hpc_c hregs_c hst_c hcur_c hx0_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hx0_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (by rw [Nat.succ_mul]; omega) (by rw [Nat.succ_mul]; omega),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hy0 : y 0 = cur
    · exact hble2.trans (hmin1 y hy_u hy0 hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hy0))) hc2 hy_nz hy_tree

/-- Generic internal-iteration cycle cost for any child cost function `childCost : (Nat → Int) → Int → Nat`. -/
noncomputable def int128IterCostGen (D : Nat → Int) (a j : Nat)
    (childCost : (Nat → Int) → Int → Nat) (x_suf : Nat → Int) (sj rem t : Int) : Nat :=
  let rem' := rem - fpTerm FP_P (D (a + (j + 1))) sj t
  if 1 ≤ rem' then cyEn128TryInt + childCost (fun u => if u = j + 1 then t else x_suf u) rem'
  else cyEn128TryFailCost

private theorem run_en128_int_iter_gen {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {x_suf bX : Nat → Int} {rem cur hi bRem : Int} {sc : State}
    (childCost : (Nat → Int) → Int → Nat)
    (hrq : j + 1 < b - a) (hab : b ≤ k) (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hcur_lo : fpLoFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur)
    (hcur_le : cur ≤ hi)
    (hhi_eq : hi = fpHiFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hbInv : BestInv128 MU D a (b - a) bRem bX)
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv128 MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
      FPRegs elay.toFPLayout s_c →
      Enum128Static elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → getS s_c (elay.xAddr u) 2 = x_c u) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, getS s_c (elay.bestXAddr t) 2 = bestXc t) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf (childCost x_c remc) (childCost x_c remc) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (Enum128DfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
        BestInv128 MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y))
    (hpc_c : sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try))
    (hregs_c : FPRegs elay.toFPLayout sc)
    (hst_c : Enum128Static elay MU D a b ret sc)
    (hcur_c : rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1))
    (hxr_c : getS sc (elay.xAddr (j + 1)) 2 = cur)
    (hhi_c : getS sc (elay.hiAddr (j + 1)) 2 = hi)
    (hnz_c : rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0))
    (hsj_c : getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf)
    (hrem_c : getS sc (elay.remAddr (j + 2)) FP_L_W = rem)
    (hxu_c : ∀ u, j + 1 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u)
    (hbr_c : getS sc elay.bestRemAddr FP_L_W = bRem)
    (hbx_c : ∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) :
    ∃ (sn' : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn'
        (int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur)
        (int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur) ∧
      sn'.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) ∧
      FPRegs elay.toFPLayout sn' ∧
      MemExcept sc sn' (Enum128DfsMod elay (j + 1)) ∧
      Enum128Static elay MU D a b ret sn' ∧
      rdW sn' (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      getS sn' (elay.xAddr (j + 1)) 2 = cur + 1 ∧
      getS sn' (elay.hiAddr (j + 1)) 2 = hi ∧
      rdW sn' (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn' (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf ∧
      getS sn' (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → getS sn' (elay.xAddr u) 2 = x_suf u) ∧
      getS sn' elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn' (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
  have htail := harith.htail_ok (j + 1) hrq x_suf rem hrem_pos hrem_eq
  have hlo_bnd := htail.2.2.2.1.1
  have hhi_bnd := htail.2.2.2.1.2
  have hbnd_cur := htail.2.2.2.2 cur hcur_lo (by rw [← hhi_eq]; exact hcur_le)
  have hq_le := harith.hq_le
  have hDr_pos := harith.hD_pos hrq
  have hge_eb : elay.slot 20 + 8 * FP_L_W ≤ elay.eb := by
    simp only [EnumLayout.eb, FPLayout.sbEnd, FPLayout.muBase, FPLayout.muRowBase, FPLayout.rBase,
      FPLayout.dBase, FPLayout.btmpBase, FPLayout.bBase, FPLayout.slot]; omega
  have hord : elay.eb + 128 = elay.xBase ∧ elay.xBase + 16 * FP_MAX_Q = elay.bestXBase ∧
      elay.bestXBase + 16 * FP_MAX_Q = elay.hiBase ∧ elay.hiBase + 16 * FP_MAX_Q = elay.nzBase ∧
      elay.nzBase + 8 * FP_MAX_Q = elay.remBase ∧ elay.remBase + (FP_MAX_Q + 1) * (8 * FP_L_W) = elay.bestRemAddr ∧
      elay.bestRemAddr + 8 * FP_L_W = elay.rem0Addr ∧ elay.rem0Addr + 8 * FP_L_W = elay.sjBase := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  let sj := fpSj MU a (j + 1) (b - a) x_suf
  let nz0 : Bool := decide (∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0)
  let x_cur : Nat → Int := fun u => if u = j + 1 then cur else x_suf u
  obtain ⟨st, hregst, hremt, hfail, _, hdesc⟩ :=
    run_en128_try_body elay (nz := nz0) hrq hab hq_le hcur_le hDr_pos hbnd_cur
      hpc_c hregs_c hst_c.hptrs hcur_c hst_c.htone hxr_c hhi_c
      (by simpa [nz0] using hnz_c) hsj_c (hst_c.hD (j + 1) hrq) hrem_c
  generalize hrem'_eq : rem - fpTerm FP_P (D (a + (j + 1))) sj cur = rem' at hremt hfail hdesc
  have hrem'_w : RemDef128 rem' (rem - fpTerm FP_P (D (a + (j + 1))) sj cur) := ⟨hrem'_eq.symm⟩
  clear hrem'_eq
  have hto_next : ∃ (sn : State) (bRem1 : Int) (bX1 : Nat → Int),
      GuardedRunsLe regions sc sn
        (int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next)
        (int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next) ∧
      sn.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧
      FPRegs elay.toFPLayout sn ∧
      MemExcept sc sn (Enum128DfsMod elay (j + 1)) ∧
      Enum128Static elay MU D a b ret sn ∧
      rdW sn (elay.eb + 24) = BitVec.ofNat 64 (j + 1) ∧
      getS sn (elay.xAddr (j + 1)) 2 = cur ∧
      getS sn (elay.hiAddr (j + 1)) 2 = hi ∧
      rdW sn (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) ∧
      getS sn (elay.sjAddr (j + 1)) FP_L_W = sj ∧
      getS sn (elay.remAddr (j + 2)) FP_L_W = rem ∧
      (∀ u, j + 1 < u → u < b - a → getS sn (elay.xAddr u) 2 = x_suf u) ∧
      getS sn elay.bestRemAddr FP_L_W = bRem1 ∧
      (∀ t < b - a, getS sn (elay.bestXAddr t) 2 = bX1 t) ∧
      BestInv128 MU D a (b - a) bRem1 bX1 ∧
      bRem1 ≤ bRem ∧
      (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → y (j + 1) = cur →
        (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
        bRem1 ≤ fpRho FP_P MU D a (b - a) y) := by
    by_cases hlt1 : rem' < 1
    · obtain ⟨rf, hpcf, hmemf⟩ := hfail hlt1
      have hmemf_dfs : MemExcept sc st (Enum128DfsMod elay (j + 1)) := hmemf.mono fun addr h => Or.inl (by
        rcases h with h|h
        · exact Or.inl h
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemf_dfs
      have hcost_f : cyEn128TryFail ≤ int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next := by
        unfold int128IterCostGen cyEn128TryFailCost; dsimp only; rw [← hrem'_w.eq]; simp only [not_le.mpr hlt1, ↓reduceIte]; omega
      refine ⟨st, bRem, bX, rf.mono hcost_f hcost_f, hpcf, hregst, hmemf_dfs, hst_t, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv, le_rfl, ?_⟩
      · rw [hmemf _ (by have := elay.ehdr_ok.lt_pow64; omega) (fun h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hcur_c]
      · rw [hmemf.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hxr_c]
      · rw [hmemf.getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hhi_c]
      · rw [hmemf _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hnz_c]
      · rw [hmemf.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h <;> omega), hsj_c]
      · rw [hmemf.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W)
          rcases h with (h|h|h|h)|h <;> omega), hrem_c]
      · intro u hu1 hu2
        rw [hmemf.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hxu_c u hu1 hu2]
      · rw [hmemf.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h <;> omega), hbr_c]
      · intro t ht
        rw [hmemf.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord; rcases h with (h|h|h|h)|h <;> omega), hbx_c t ht]
      · intro y hy_u hyj _ hy_tree
        have htail_le := fpTailRho_le_fpRho128 (P := FP_P) (MU := MU) (D := D) (a := a) (s := j + 1) (q := b - a) (x := y) (fun r hr => harith.hD_pos hr)
        have htail_y : fpTailRho FP_P MU D a (j + 1) (b - a) y = fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ128 hrq, hyj, fpSj_congr_tail128 (fun u hu1 hu2 => hy_u u hu1 hu2),
              fpTailRho_congr128 (fun u hu1 hu2 => hy_u u (Nat.lt_of_succ_le hu1) hu2)]
        linarith [hrem'_w.eq]
    · have hge1 : 1 ≤ rem' := not_lt.mp hlt1
      obtain ⟨rp, hpcp, hmemp, hcurp, hnzp⟩ := hdesc ⟨hge1, Nat.succ_pos j⟩
      have hmemp_dfs : MemExcept sc st (Enum128DfsMod elay (j + 1)) := hmemp.mono fun addr h => Or.inl (by
        rcases h with h|h|h|h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp [EnumLayout.nzAddr] at h; unfold InRange; omega))))))))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.remAddr] at h; rw [Nat.add_mul, Nat.one_mul]; omega))))))))))
      have hst_t := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_c hmemp_dfs
      have hrem'_eq : rem' = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_cur := by
        have h1 : fpTailRho FP_P MU D a (j + 1) (b - a) x_cur = fpTerm FP_P (D (a + (j + 1))) sj cur + fpTailRho FP_P MU D a (j + 2) (b - a) x_suf := by
          rw [fpTailRho_succ128 hrq]
          have h0 : x_cur (j + 1) = cur := by simp [x_cur]
          have hsj_eq : fpSj MU a (j + 1) (b - a) x_cur = sj := fpSj_congr_tail128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt hu1]
          have ht_eq : fpTailRho FP_P MU D a (j + 2) (b - a) x_cur = fpTailRho FP_P MU D a (j + 2) (b - a) x_suf :=
            fpTailRho_congr128 fun u hu1 _ => by simp [x_cur, Nat.ne_of_gt (Nat.lt_of_succ_le hu1)]
          rw [h0, hsj_eq, ht_eq]
        linarith [hrem'_w.eq]
      have hnz_eq : (nz0 || decide (cur ≠ 0)) = decide (∃ t, j < t ∧ t < b - a ∧ x_cur t ≠ 0) := by
        apply Bool.eq_iff_iff.mpr; simp only [nz0, Bool.or_eq_true, decide_eq_true_eq]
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
      have hx_t : ∀ u, j < u → u < b - a → getS st (elay.xAddr u) 2 = x_cur u := fun u hu1 hu2 => by
        rw [hmemp.getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.xAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega)]
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hxr_c]
        · simp [x_cur, huj, hxu_c u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
      have hbr_t : getS st elay.bestRemAddr FP_L_W = bRem :=
        (hmemp.getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h|h|h <;> omega)).trans hbr_c
      have hbx_t : ∀ t < b - a, getS st (elay.bestXAddr t) 2 = bX t := fun t ht =>
        (hmemp.getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega)).trans (hbx_c t ht)
      obtain ⟨sd, bRem1, bX1, rd, hregsd, hmemd, hlt_d, _, hbrd, hbxd, hbInv1, hble1, hmind⟩ :=
        hchild x_cur bX rem' bRem st (lt_of_lt_of_le zero_lt_one hge1) hrem'_eq hbInv hpcp hregst hst_t
          (by simpa [Nat.add_sub_cancel] using hcurp) hnzp' hremt hx_t hbr_t hbx_t
      have hmemd_up : MemExcept st sd (Enum128DfsMod elay (j + 1)) := hmemd.mono fun _ h => enum128DfsMod_mono elay (Nat.le_succ j) h
      have hst_d := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_t hmemd_up
      have hpar := dfsMod128_preserves_parent (r := j + 1) (Nat.succ_pos j) (Nat.lt_of_lt_of_le hrq hq_le) (by simpa [Nat.add_sub_cancel] using hmemd)
      have hcost_d : cyEn128TryPass + childCost x_cur rem' ≤ int128IterCostGen D a j childCost x_suf sj rem cur - cyEn128Next := by
        unfold int128IterCostGen cyEn128TryInt cyEn128TryFailCost; dsimp only [x_cur]; rw [← hrem'_w.eq]; simp only [hge1, ↓reduceIte]; omega
      refine ⟨sd, bRem1, bX1, (rp.thenDo rd).mono hcost_d hcost_d, (hlt_d hrq).1, hregsd,
        hmemp_dfs.trans hmemd_up, hst_d, (hlt_d hrq).2, ?_, ?_, ?_, ?_, ?_, ?_, hbrd, hbxd, hbInv1, hble1, ?_⟩
      · rw [hpar.1 (j + 1) le_rfl (Nat.lt_of_lt_of_le hrq hq_le), hx_t (j + 1) (Nat.lt_succ_self j) hrq]; simp [x_cur]
      · rw [hpar.2.1 (j + 1) le_rfl (by omega), hmemp.getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.hiAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega), hhi_c]
      · rw [hpar.2.2.1 (j + 1) le_rfl (by omega), hmemp _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (fun h => by
          unfold EnumScratchMod InRange at h
          simp only [EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot, FP_L_W, FP_MAX_Q] at h hge_eb hord
          rcases h with (h|h|h|h)|h|h|h <;> omega), hnz_c]
      · rw [hpar.2.2.2.2 (j + 1) le_rfl (by omega), hmemp.getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.sjAddr, EnumLayout.nzAddr, EnumLayout.remAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have : (j + 1) * (8 * FP_L_W) + 8 * FP_L_W ≤ (FP_MAX_Q + 1) * (8 * FP_L_W) := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rcases h with (h|h|h|h)|h|h|h <;> omega), hsj_c]
      · rw [hpar.2.2.2.1 (j + 2) (by omega) (by omega), hmemp.getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by
          unfold EnumScratchMod InRange at h; simp [EnumLayout.remAddr, EnumLayout.nzAddr, FPLayout.tb, FPLayout.slot] at h hge_eb hord
          have h1 := Nat.add_mul j 1 (8 * FP_L_W); have h2 := Nat.add_mul j 2 (8 * FP_L_W)
          rcases h with (h|h|h|h)|h|h|h <;> omega), hrem_c]
      · intro u hu1 hu2
        rw [hpar.1 u (Nat.le_of_lt hu1) (Nat.lt_of_lt_of_le hu2 hq_le), hx_t u (Nat.lt_of_succ_lt hu1) hu2]; simp [x_cur, Nat.ne_of_gt hu1]
      · intro y hy_u hyj hy_nz hy_tree
        refine hmind y (fun u hu1 hu2 => ?_) hy_nz hy_tree
        by_cases huj : u = j + 1
        · subst huj; simp [x_cur, hyj]
        · simp [x_cur, huj, hy_u u (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hu1) (Ne.symm huj)) hu2]
  obtain ⟨sn, bRem1, bX1, rn, hpcn, hregsn, hmemn, hst_n, hcur_n, hxr_n, hhi_n, hnz_n, hsj_n, hrem_n, hxu_n, hbrn, hbxn, hbInv1, hble1, hmin1⟩ := hto_next
  obtain ⟨sn', rn', hpcn', hregsn', hmemn', hxr_n'⟩ := run_en128_next elay (by omega) (by linarith) (by linarith) hpcn hregsn hst_n.hptrs hcur_n hst_n.htone hxr_n
  have hmem_n'_dfs : MemExcept sn sn' (Enum128DfsMod elay (j + 1)) :=
    (MemExcept.of_memOnlyIn_range hmemn').mono fun addr h => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by unfold InRange at h ⊢; simp [EnumLayout.xAddr] at h; omega))))))
  have hst_n' := enum128Static_of_dfsMod hab hq_le (Nat.lt_of_lt_of_le hrq hq_le) hst_n hmem_n'_dfs
  have hcy_ge : cyEn128Next ≤ int128IterCostGen D a j childCost x_suf sj rem cur := by
    unfold int128IterCostGen cyEn128TryInt cyEn128TryFailCost; dsimp only; split_ifs <;> omega
  refine ⟨sn', bRem1, bX1, (rn.thenDo rn').mono (Nat.sub_add_cancel hcy_ge |>.le) (Nat.sub_add_cancel hcy_ge |>.le),
    hpcn', hregsn', hmemn.trans hmem_n'_dfs, hst_n', ?_, hxr_n', ?_, ?_, ?_, ?_, ?_, ?_, ?_, hbInv1, hble1, hmin1⟩
  · rw [hmemn' _ (by have := elay.ehdr_ok.lt_pow64; omega) (Or.inl (by simp [EnumLayout.xAddr]; omega)), hcur_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.hiAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.hiAddr, EnumLayout.xAddr] at h; omega), hhi_n]
  · rw [hmemn' _ (by have := elay.nzArr_ok.lt_pow64; simp [EnumLayout.nzAddr]; omega) (Or.inr (by simp [EnumLayout.nzAddr, EnumLayout.xAddr]; omega)), hnz_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.sjAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.sjAddr, EnumLayout.xAddr] at h; omega), hsj_n]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.remAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.remAddr, EnumLayout.xAddr] at h; omega), hrem_n]
  · intro u hu1 hu2
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.xAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega), hxu_n u hu1 hu2]
  · rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq elay.bestRem_ok.lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.xAddr] at h; omega), hbrn]
  · intro t ht
    rw [(MemExcept.of_memOnlyIn_range hmemn').getS_eq (elay.bestXAddr_ok (by omega)).lt_pow64 (fun w hw h => by unfold InRange at h; simp [EnumLayout.bestXAddr, EnumLayout.xAddr] at h; omega), hbxn t ht]

private lemma finset_Icc_insert_int (cur hi : Int) (hle : cur ≤ hi) :
    Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) := by
  ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

theorem run_en128_int_loop_gen {regions : MemoryRegions} {k inL outL : Nat}
    (elay : EnumLayout regions k inL outL) {MU : Nat → Nat → Int} {D : Nat → Int}
    {a b j ret : Nat} {x_suf : Nat → Int} {rem hi : Int}
    (childCost : (Nat → Int) → Int → Nat)
    (hrq : j + 1 < b - a) (hab : b ≤ k) (hret : 4096 + 4 * ret < 2 ^ 64)
    (harith : FPEnum128ArithOk MU D a b)
    (hrem_pos : 0 < rem) (hrem_eq : rem = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 2) (b - a) x_suf)
    (hhi_eq : hi = fpHiFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf))
    (hchild : ∀ (x_c bestXc : Nat → Int) (remc bestRemc : Int) (s_c : State),
      0 < remc → remc = fpRem0 (D a) - fpTailRho FP_P MU D a (j + 1) (b - a) x_c →
      BestInv128 MU D a (b - a) bestRemc bestXc →
      s_c.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_fresh) →
      FPRegs elay.toFPLayout s_c →
      Enum128Static elay MU D a b ret s_c →
      rdW s_c (elay.eb + 24) = BitVec.ofNat 64 j →
      rdW s_c (elay.nzAddr j) = BitVec.ofNat 64 (if ∃ t, j < t ∧ t < b - a ∧ x_c t ≠ 0 then 1 else 0) →
      getS s_c (elay.remAddr (j + 1)) FP_L_W = remc →
      (∀ u, j < u → u < b - a → getS s_c (elay.xAddr u) 2 = x_c u) →
      getS s_c elay.bestRemAddr FP_L_W = bestRemc →
      (∀ t < b - a, getS s_c (elay.bestXAddr t) 2 = bestXc t) →
      ∃ (sf : State) (bestRem1 : Int) (bestX1 : Nat → Int),
        GuardedRunsLe regions s_c sf (childCost x_c remc) (childCost x_c remc) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept s_c sf (Enum128DfsMod elay j) ∧
        (j + 1 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 1)) ∧
        (j + 1 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bestRem1 ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bestX1 t) ∧
        BestInv128 MU D a (b - a) bestRem1 bestX1 ∧
        bestRem1 ≤ bestRemc ∧
        (∀ y : Nat → Int, (∀ u, j < u → u < b - a → y u = x_c u) →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bestRem1 ≤ fpRho FP_P MU D a (b - a) y)) :
    ∀ (cnt : Nat) (cur : Int) (sc : State) (bRem : Int) (bX : Nat → Int),
      fpLoFast FP_P (D (a + (j + 1))) rem (fpSj MU a (j + 1) (b - a) x_suf) ≤ cur → cur ≤ hi + 1 → (hi + 1 - cur).toNat = cnt →
      BestInv128 MU D a (b - a) bRem bX →
      sc.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_try) →
      FPRegs elay.toFPLayout sc →
      Enum128Static elay MU D a b ret sc →
      rdW sc (elay.eb + 24) = BitVec.ofNat 64 (j + 1) →
      getS sc (elay.xAddr (j + 1)) 2 = cur →
      getS sc (elay.hiAddr (j + 1)) 2 = hi →
      rdW sc (elay.nzAddr (j + 1)) = BitVec.ofNat 64 (if ∃ t, j + 1 < t ∧ t < b - a ∧ x_suf t ≠ 0 then 1 else 0) →
      getS sc (elay.sjAddr (j + 1)) FP_L_W = fpSj MU a (j + 1) (b - a) x_suf →
      getS sc (elay.remAddr (j + 2)) FP_L_W = rem →
      (∀ u, j + 1 < u → u < b - a → getS sc (elay.xAddr u) 2 = x_suf u) →
      getS sc elay.bestRemAddr FP_L_W = bRem →
      (∀ t < b - a, getS sc (elay.bestXAddr t) 2 = bX t) →
      ∃ (sf : State) (bRem' : Int) (bX' : Nat → Int),
        GuardedRunsLe regions sc sf
          ((∑ t ∈ Finset.Icc cur hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEn128TailUp)
          ((∑ t ∈ Finset.Icc cur hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t) + cyEn128TailUp) ∧
        FPRegs elay.toFPLayout sf ∧
        MemExcept sc sf (Enum128DfsMod elay (j + 1)) ∧
        (j + 2 < b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_en128_next) ∧ rdW sf (elay.eb + 24) = BitVec.ofNat 64 (j + 2)) ∧
        (j + 2 = b - a → sf.pc = BitVec.ofNat 64 (4096 + 4 * ret)) ∧
        getS sf elay.bestRemAddr FP_L_W = bRem' ∧
        (∀ t < b - a, getS sf (elay.bestXAddr t) 2 = bX' t) ∧
        BestInv128 MU D a (b - a) bRem' bX' ∧
        bRem' ≤ bRem ∧
        (∀ y : Nat → Int, (∀ u, j + 1 < u → u < b - a → y u = x_suf u) → cur ≤ y (j + 1) → y (j + 1) ≤ hi →
          (∃ t < b - a, y t ≠ 0) → fpRho FP_P MU D a (b - a) y < fpRem0 (D a) →
          bRem' ≤ fpRho FP_P MU D a (b - a) y) := by
  intro cnt
  induction cnt with
  | zero =>
    intro cur sc bRem bX _ hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem _ _ _ _ hbr_c hbx_c
    have hgt := toNat_zero_gt128 hhi_c hcnt
    obtain ⟨su, ru, hregsu, hmemu, hlt_u, heq_u, hbru, hbxu⟩ :=
      run_en128_try_finish elay hrq harith.hq_le hret hgt hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hbr_c hbx_c
    have hemp : Finset.Icc cur hi = ∅ := Finset.Icc_eq_empty (not_le_of_gt hgt)
    exact ⟨su, bRem, bX, ru.mono (by rw [hemp, Finset.sum_empty, Nat.zero_add]) (by rw [hemp, Finset.sum_empty, Nat.zero_add]),
      hregsu, hmemu, hlt_u, heq_u, hbru, hbxu, hbInv, le_rfl, fun _ _ h1 h2 _ _ => (not_lt_of_ge (le_trans h1 h2) hgt).elim⟩
  | succ m ih =>
    intro cur sc bRem bX hlo_c hhi_c hcnt hbInv hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    have hstep := toNat_succ_step128 hhi_c hcnt
    obtain ⟨sn', bRem1, bX1, r_it, hpcn', hregsn', hmemn', hstn', hcur_n', hxr_n', hhi_n', hnz_n', hsj_n', hrem_n', hxu_n', hbr_n', hbx_n', hbInv1, hble1, hmin1⟩ :=
      run_en128_int_iter_gen elay childCost hrq hab harith hrem_pos hrem_eq hlo_c hstep.1 hhi_eq hbInv hchild
        hpc_c hregs_c hst_c hcur_c hxr_c hhi_c_mem hnz_c hsj_c hrem_c hxu_c hbr_c hbx_c
    obtain ⟨sf, bRem2, bX2, rf, hregsf, hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2, hmin2⟩ :=
      ih (cur + 1) sn' bRem1 bX1 (Int.le_add_one hlo_c) hstep.2.1 hstep.2.2 hbInv1 hpcn' hregsn' hstn' hcur_n' hxr_n' hhi_n' hnz_n' hsj_n' hrem_n' hxu_n' hbr_n' hbx_n'
    have hins : Finset.Icc cur hi = insert cur (Finset.Icc (cur + 1) hi) :=
      finset_Icc_insert_int cur hi hstep.1
    have hnotmem : cur ∉ Finset.Icc (cur + 1) hi := by simp
    have hsum_eq : ∑ t ∈ Finset.Icc cur hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t =
        int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem cur +
          ∑ t ∈ Finset.Icc (cur + 1) hi, int128IterCostGen D a j childCost x_suf (fpSj MU a (j + 1) (b - a) x_suf) rem t := by
      rw [hins, Finset.sum_insert hnotmem]
    refine ⟨sf, bRem2, bX2, (r_it.thenDo rf).mono (le_of_eq (by rw [hsum_eq, Nat.add_assoc])) (le_of_eq (by rw [hsum_eq, Nat.add_assoc])),
      hregsf, hmemn'.trans hmemf, hlt_f, heq_f, hbrf, hbxf, hbInv2, hble2.trans hble1, ?_⟩
    intro y hy_u hc1 hc2 hy_nz hy_tree
    by_cases hyj : y (j + 1) = cur
    · exact hble2.trans (hmin1 y hy_u hyj hy_nz hy_tree)
    · exact hmin2 y hy_u (Int.add_one_le_iff.mpr (lt_of_le_of_ne hc1 (Ne.symm hyj))) hc2 hy_nz hy_tree

end HermiteSVP.Gen.Compact
