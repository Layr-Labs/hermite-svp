import Submission.GenFPSlideRunMath

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen

open scoped BigOperators Classical
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter HermiteSVP.FP
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.DualBKZ
open HermiteSVP.AnthropicLattice.FPBridge HermiteSVP.AnthropicLattice.FPDBKZ
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.Bkz.SlideDualCutTree
open HermiteSVP.Gen.FPSlideDualBarrier
open HermiteSVP.Gen.FPSlideDualCut106 HermiteSVP.Gen.FPSlideDualCut128 HermiteSVP.Gen.FPSlideDualCut137

-- =====================================================================
-- 4. Parameterized Generic Frame Engine (`ChildRunner` & `run_sd_frame`)
-- =====================================================================

/-- Abstract specification for a child call to `lbl_fp_slide_run` (`rep = 1`) at stack depth `sp + 1`
on any sub-block of size `2 ≤ cstop - ca ≤ b1`. -/
def ChildRunner {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    (mCap mode b1 sp q1 q2 cySmall cyMid cyLarge dropIn childCleanNum : Nat) : Prop :=
  ∀ (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {cmode ca cstop cret : Nat} {frs : Fin 3 → SDBoundaries} {s : State},
    (cmode = 0 ∨ cmode = 1) → (cmode = mode → cstop - ca = b1) →
    2 ≤ cstop - ca → cstop - ca ≤ b1 → cstop ≤ k → cstop ≤ mCap →
    4096 + 4 * cret < 2 ^ 64 →
    StackDisjoint cmode ca cstop (sp + 1) frs →
    SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
    s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_slide_run) →
    s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * cret) →
    s.getReg .x10 = BitVec.ofNat 64 cmode →
    s.getReg .x11 = BitVec.ofNat 64 ca →
    s.getReg .x12 = BitVec.ofNat 64 cstop →
    s.getReg .x13 = BitVec.ofNat 64 1 →
    FPRegs dlay.toFPLayout s →
    SDStatic dlay s →
    HasSDStack dlay (sp + 1) frs s →
    (sp = 0 → rdW s (dlay.db + 288) = BitVec.ofNat 64 b1) →
    (sp = 1 → rdW s (dlay.db + 368) = BitVec.ofNat 64 b1) →
    (sp = 2 → rdW s (dlay.db + 448) = BitVec.ofNat 64 b1) →
    (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
    (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
    (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
    ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
      GuardedRunsLe regions s sf (if cstop - ca ≤ q1 then cySmall else if cstop - ca ≤ q2 then cyMid else cyLarge)
        (if cstop - ca ≤ q1 then cySmall else if cstop - ca ≤ q2 then cyMid else cyLarge) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * cret) ∧
      FPRegs dlay.toFPLayout sf ∧
      SDStatic dlay sf ∧
      HasSDStack dlay (sp + 1) frs sf ∧
      MemExcept s sf (SlideRunMod dlay (sp + 1)) ∧
      SameRowLat Rf B0 ∧
      FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
      DirtyTrack dlay dropIn 1000 (sp + 1) frs R Rf s sf ∧
      (∀ m (hm : m ≤ k), (m ≤ ca ∨ cstop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
      (∀ m ≤ k, (m ≤ ca ∨ cstop ≤ m ∨ m = if cmode = 0 then ca + 1 else cstop - 1) →
        bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
      (cmode = 0 → PrimalCleanFP childCleanNum 10000 Rf ca cstop) ∧
      (cmode = 1 → DualCleanFP childCleanNum 10000 Rf ca cstop) ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
      (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
      (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j)

/-- Helper: weaken `DirtyTrack` drop numerator (`n1 ≤ n2`). -/
theorem dirtyTrack_mono_num {regions : MemoryRegions} {k inL outL n1 n2 d sp : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 3 → SDBoundaries}
    {R R' : Fin k → Fin k → Int} {s s' : State}
    (hdet : (Matrix.of R).det ≠ 0) (hle : n1 ≤ n2)
    (h : DirtyTrack dlay n1 d sp frs R R' s s') : DirtyTrack dlay n2 d sp frs R R' s s' := fun slot hsl => by
  obtain ⟨h1, h0⟩ := h slot hsl
  refine ⟨h1, fun hz => ?_⟩
  rcases h0 hz with hclean | ⟨h1', r, hr, hbd, hdrop⟩
  · exact Or.inl hclean
  · refine Or.inr ⟨h1', r, hr, hbd, ?_⟩
    have hpos := bD_gram_pos R hdet hr
    have hleI : (n1 : Int) ≤ (n2 : Int) := by exact_mod_cast hle
    nlinarith

/-- Helper: compose `DirtyTrack` over a child step that preserves `bD` on ancestor frame boundaries. -/
theorem dirtyTrack_compose_frame {regions : MemoryRegions} {k inL outL sp mode base stop dropNum : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs : Fin 3 → SDBoundaries}
    {R0 R1 R2 : Fin k → Fin k → Int} {s0 s1 s2 : State}
    (hdisj : StackDisjoint mode base stop sp frs)
    (hdt1 : DirtyTrack dlay dropNum 1000 sp frs R0 R1 s0 s1)
    (hdt2 : DirtyTrack dlay dropNum 1000 sp frs R1 R2 s1 s2)
    (hbD2 : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = if mode = 0 then base + 1 else stop - 1) →
      bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    DirtyTrack dlay dropNum 1000 sp frs R0 R2 s0 s2 := fun slot hsl => by
  obtain ⟨h1a, h0a⟩ := hdt1 slot hsl
  obtain ⟨h1b, h0b⟩ := hdt2 slot hsl
  refine ⟨fun h => h1b (h1a h), fun h0 => ?_⟩
  rcases h0a h0 with ⟨hz1, hsp1⟩ | ⟨h1_1, r, hr, hbd, hdrop1⟩
  · rcases h0b hz1 with ⟨hz2, hsp2⟩ | ⟨h1_2, r, hr, hbd, hdrop2⟩
    · exact Or.inl ⟨hz2, fun r hr hbd => ⟨(hsp2 r hr hbd).1.trans (hsp1 r hr hbd).1, (hsp1 r hr hbd).2.trans (hsp2 r hr hbd).2⟩⟩
    · exact Or.inr ⟨h1_2, r, hr, hbd, by rwa [(hsp1 r hr hbd).1] at hdrop2⟩
  · refine Or.inr ⟨h1b h1_1, r, hr, hbd, ?_⟩
    have hd_fr := hdisj slot hsl
    have hcase : r ≤ base ∨ stop ≤ r ∨ r = if mode = 0 then base + 1 else stop - 1 := by
      rcases hbd with rfl | rfl | rfl; exact hd_fr.1; exact hd_fr.2.1; exact hd_fr.2.2
    have := hbD2 r hr hcase; omega

/-- Helper: compose `SpanOrDropB 9501 10000` when second step never increases `bD` on outer indices. -/
theorem spanOrDropB_compose_le {k m : Nat} {R0 R1 R2 : Fin k → Fin k → Int} (hm : m ≤ k)
    (hs1 : SpanOrDropB 9501 10000 R0 R1 m hm)
    (hs2 : SpanOrDropB 9501 10000 R1 R2 m hm)
    (hle2 : bD (gramMat R2) m ≤ bD (gramMat R1) m) :
    SpanOrDropB 9501 10000 R0 R2 m hm := by
  rcases hs1 with ⟨heq1, hsp1⟩ | hdrop1
  · rcases hs2 with ⟨heq2, hsp2⟩ | hdrop2
    · exact Or.inl ⟨heq2.trans heq1, hsp1.trans hsp2⟩
    · exact Or.inr (by rwa [heq1] at hdrop2)
  · exact Or.inr (by omega)

/-- Helper: lift `StackDisjoint` from parent `(mode, base, stop)` at `sp` to child `(cmode, ca, cstop)` at `sp + 1`! -/
theorem stackDisjoint_child {sp mode base stop cut cmode ca cstop : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hca_ge : base ≤ ca) (hcstop_le : cstop ≤ stop)
    (htgt_ok : (if mode = 0 then base + 1 else stop - 1) ≤ ca ∨
               cstop ≤ (if mode = 0 then base + 1 else stop - 1) ∨
               (if mode = 0 then base + 1 else stop - 1) = (if cmode = 0 then ca + 1 else cstop - 1))
    (hcut_ok : cut ≤ ca ∨ cstop ≤ cut ∨ cut = (if cmode = 0 then ca + 1 else cstop - 1)) :
    StackDisjoint cmode ca cstop (sp + 1) frs' := by
  intro sl hsl
  by_cases heq : sl.val = sp
  · have hsl_eq : sl = ⟨sp, hsp⟩ := Fin.ext heq
    rw [hsl_eq, hfrs_sp]
    exact ⟨Or.inl hca_ge, hcut_ok, Or.inr (Or.inl hcstop_le)⟩
  · have hsl_lt : sl.val < sp := by omega
    rw [hfrs_lt sl hsl_lt]
    have hp := hdisj_p sl hsl_lt
    have h1 : ∀ x, (x ≤ base ∨ stop ≤ x ∨ x = if mode = 0 then base + 1 else stop - 1) →
        x ≤ ca ∨ cstop ≤ x ∨ x = if cmode = 0 then ca + 1 else cstop - 1 := fun x hx => by
      rcases hx with h | h | rfl
      · exact Or.inl (le_trans h hca_ge)
      · exact Or.inr (Or.inl (le_trans hcstop_le h))
      · exact htgt_ok
    exact ⟨h1 _ hp.1, h1 _ hp.2.1, h1 _ hp.2.2⟩

/-- Helper: extract strict `bD[base]*bD[cut]*bD[stop]` drop OR full cleanliness preservation from `dirty` flag! -/
theorem dirty_branch_of_track {regions : MemoryRegions} {k inL outL sp base cut stop dropNum : Nat}
    {dlay : FPSlideDualLayout regions k inL outL} {frs' : Fin 3 → SDBoundaries}
    {R0 R1 : Fin k → Fin k → Int} {s0 s1 : State}
    (hdropPos : 0 < dropNum)
    (hdet0 : (Matrix.of R0).det ≠ 0) (hdet1 : (Matrix.of R1).det ≠ 0)
    (hsp : sp < 3) (hb_le : base ≤ k) (hc_le : cut ≤ k) (hs_le : stop ≤ k)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdir0 : rdW s0 (dlay.frameDirty sp) = BitVec.ofNat 64 0)
    (hdt : DirtyTrack dlay dropNum 1000 (sp + 1) frs' R0 R1 s0 s1)
    (hleB : bD (gramMat R1) base ≤ bD (gramMat R0) base)
    (hleC : bD (gramMat R1) cut ≤ bD (gramMat R0) cut)
    (hleS : bD (gramMat R1) stop ≤ bD (gramMat R0) stop) :
    (rdW s1 (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (bD (gramMat R1) base = bD (gramMat R0) base ∧ PrefixSpanEqB R0 R1 base hb_le) ∧
      (bD (gramMat R1) cut = bD (gramMat R0) cut ∧ PrefixSpanEqB R0 R1 cut hc_le) ∧
      (bD (gramMat R1) stop = bD (gramMat R0) stop ∧ PrefixSpanEqB R0 R1 stop hs_le)) ∧
    (rdW s1 (dlay.frameDirty sp) ≠ BitVec.ofNat 64 0 →
      (1000 : Int) * (bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop) <
        (dropNum : Int) * (bD (gramMat R0) base * bD (gramMat R0) cut * bD (gramMat R0) stop)) := by
  have htr := (hdt ⟨sp, hsp⟩ (by simp)).2 hdir0
  rw [hfrs_sp] at htr
  constructor
  · intro hz
    rcases htr with ⟨_, hpres⟩ | ⟨h1, _⟩
    · exact ⟨hpres base hb_le (Or.inl rfl), hpres cut hc_le (Or.inr (Or.inl rfl)), hpres stop hs_le (Or.inr (Or.inr rfl))⟩
    · rw [hz] at h1; exact absurd h1 (by decide)
  · intro hne
    rcases htr with ⟨hz, _⟩ | ⟨_, r, hr, hbd, hdrop⟩
    · exact absurd hz hne
    · refine bD_triple_drop hdropPos hdet0 hdet1 hb_le hc_le hs_le hleB hleC hleS ?_
      rcases hbd with rfl | rfl | rfl
      · exact Or.inl hdrop
      · exact Or.inr (Or.inl hdrop)
      · exact Or.inr (Or.inr hdrop)

/-- Generalized 1-step & cascade domino helpers for any `9529 ≤ cNum` (covers both `9529` and `9919`). -/
theorem fp_primal_domino_step_ge {k a stop cNum : Nat} {R R' : Fin k → Fin k → ℤ}
    (hc : 9529 ≤ cNum) (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega)) (hspS : PrefixSpanEqB R R' stop hstop)
    (hclean : PrimalCleanFP cNum 10000 R a stop)
    (hsod : SpanOrDropB 9501 10000 R R' (a + 1) (by omega)) :
    (bD (gramMat R') (a + 1) = bD (gramMat R) (a + 1) ∧ PrefixSpanEqB R R' (a + 1) (by omega)) ∧
    PrimalCleanFP cNum 10000 R' a stop := by
  have h1 := fp_primal_domino_step hdet hdet' ha hstop hspA hspS (primalCleanFP_mono_num hdet hc hclean) hsod
  exact ⟨h1.1, primalCleanFP_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS h1.1.1.le hclean⟩

theorem fp_dual_domino_step_ge {k a stop cNum : Nat} {R R' : Fin k → Fin k → ℤ}
    (hc : 9529 ≤ cNum) (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (ha : a < stop) (hstop : stop ≤ k)
    (hspA : PrefixSpanEqB R R' a (by omega)) (hspS : PrefixSpanEqB R R' stop hstop)
    (hclean : DualCleanFP cNum 10000 R a stop)
    (hsod : SpanOrDropB 9501 10000 R R' (stop - 1) (by omega)) :
    (bD (gramMat R') (stop - 1) = bD (gramMat R) (stop - 1) ∧ PrefixSpanEqB R R' (stop - 1) (by omega)) ∧
    DualCleanFP cNum 10000 R' a stop := by
  have h1 := fp_dual_domino_step hdet hdet' ha hstop hspA hspS (dualCleanFP_mono_num hc hclean) hsod
  exact ⟨h1.1, dualCleanFP_of_prefixSpanEqB hdet hdet' ha hstop hspA hspS h1.1.1.le hclean⟩

theorem fp_dual_domino_down_ge {k lo rLo rHi cNum : Nat} {R R' : Fin k → Fin k → ℤ}
    (hc : 9529 ≤ cNum) (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hlo : lo < rLo) (hle : rLo ≤ rHi) (hhi : rHi ≤ k)
    (hspLo : PrefixSpanEqB R R' lo (by omega)) (hspHi : PrefixSpanEqB R R' rHi hhi)
    (hclean : ∀ r, rLo ≤ r → r < rHi → DualCleanFP cNum 10000 R lo (r + 1))
    (hsod : ∀ r, rLo ≤ r → (hr : r < rHi) → SpanOrDropB 9501 10000 R R' r (by omega)) :
    (∀ r, rLo ≤ r → (hr : r ≤ rHi) → PrefixSpanEqB R R' r (by omega)) ∧
    (∀ r, rLo ≤ r → r < rHi → DualCleanFP cNum 10000 R' lo (r + 1)) := by
  have h1 := fp_dual_domino_down hdet hdet' hlo hle hhi hspLo hspHi
    (fun r hr1 hr2 => dualCleanFP_mono_num hc (hclean r hr1 hr2)) hsod
  refine ⟨h1.1, fun r hr1 hr2 => ?_⟩
  have hspR := h1.1 r hr1 (by omega)
  have hspR1 := h1.1 (r + 1) (by omega) (by omega)
  exact dualCleanFP_of_prefixSpanEqB hdet hdet' (by omega) (by omega) hspLo hspR1
    (by rw [show r + 1 - 1 = r by omega]; exact (bD_eq_of_prefixSpanEqB_fp hdet (by omega) hspR).le)
    (hclean r hr1 hr2)

theorem fp_primal_domino_up_ge {k rLo rHi hi cNum : Nat} {R R' : Fin k → Fin k → ℤ}
    (hc : 9529 ≤ cNum) (hdet : (Matrix.of R).det ≠ 0) (hdet' : (Matrix.of R').det ≠ 0)
    (hle : rLo ≤ rHi) (hhi : rHi < hi) (hhik : hi ≤ k)
    (hspLo : PrefixSpanEqB R R' rLo (by omega)) (hspHi : PrefixSpanEqB R R' hi hhik)
    (hclean : ∀ r, rLo ≤ r → r < rHi → PrimalCleanFP cNum 10000 R r hi)
    (hsod : ∀ r, rLo ≤ r → (hr : r < rHi) → SpanOrDropB 9501 10000 R R' (r + 1) (by omega)) :
    (∀ r, rLo ≤ r → (hr : r ≤ rHi) → PrefixSpanEqB R R' r (by omega)) ∧
    (∀ r, rLo ≤ r → r < rHi → PrimalCleanFP cNum 10000 R' r hi) := by
  have h1 := fp_primal_domino_up hdet hdet' hle hhi hhik hspLo hspHi
    (fun r hr1 hr2 => primalCleanFP_mono_num hdet hc (hclean r hr1 hr2)) hsod
  refine ⟨h1.1, fun r hr1 hr2 => ?_⟩
  have hspR := h1.1 r hr1 (by omega)
  have hspR1 := h1.1 (r + 1) (by omega) (by omega)
  exact primalCleanFP_of_prefixSpanEqB hdet hdet' (by omega) hhik hspR hspHi
    (bD_eq_of_prefixSpanEqB_fp hdet (by omega) hspR1).le (hclean r hr1 hr2)

/-- Verified Phase 1 loop (`lbl_sd_p1_lp = 2495..2520`): runs child calls for `i = cur` down to `b1 + 1`. -/
theorem run_sd_p1_lp {regions : MemoryRegions} {k inL outL : Nat}
    (dlay : FPSlideDualLayout regions k inL outL) (p : FPParams) (B0 : Fin k → Fin k → Int)
    {mCap sp ret mode base stop b1 cut rep q1 q2 cySmall cyMid cyLarge dropIn childCleanNum : Nat}
    {frs frs' : Fin 3 → SDBoundaries}
    (hsp : sp < 3) (hmode : mode = 0 ∨ mode = 1) (hb1_2 : 2 ≤ b1) (hq1_lo : 2 ≤ q1) (hq12 : q1 ≤ q2) (hq2_lt : q2 < b1)
    (hs_lo : b1 < stop - base) (hs_hi : stop - base ≤ 2 * b1) (hstop : stop ≤ k) (hstop_mCap : stop ≤ mCap)
    (hcut : cut = if mode = 0 then base + b1 else stop - b1)
    (hdropIn_pos : 0 < dropIn) (hclean_ge : 9529 ≤ childCleanNum)
    {hb_lt : base < 2 ^ 63 ∧ cut < 2 ^ 63 ∧ stop < 2 ^ 63}
    (hfrs_lt : ∀ sl : Fin 3, sl.val < sp → frs' sl = frs sl)
    (hfrs_sp : frs' ⟨sp, hsp⟩ = ⟨base, cut, stop, hb_lt⟩)
    (hdisj_p : StackDisjoint mode base stop sp frs)
    (hchild : ChildRunner dlay p B0 mCap mode b1 sp q1 q2 cySmall cyMid cyLarge dropIn childCleanNum) :
    ∀ (rem : Nat) (R : Fin k → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int) (s : State),
      b1 + rem < stop - base →
      SameRowLat R B0 → FPCholeskyInv R MU D k FP_P p.alpha →
      s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_lp) →
      FPRegs dlay.toFPLayout s →
      SDStatic dlay s →
      HasSDStack dlay (sp + 1) frs' s →
      FrameHdr dlay sp ret mode base stop b1 cut rep s →
      rdW s (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem) →
      rdW s (dlay.frameDirty sp) = BitVec.ofNat 64 0 →
      (mode = 0 → PrimalCleanFP childCleanNum 10000 R base cut ∧
        ∀ r, b1 + rem < r → r < stop - base → DualCleanFP childCleanNum 10000 R cut (base + r + 1)) →
      (mode = 1 → DualCleanFP childCleanNum 10000 R cut stop ∧
        ∀ r, b1 + rem < r → r < stop - base → PrimalCleanFP childCleanNum 10000 R (stop - 1 - r) cut) →
      (∀ r c (hr : r < k) (hc : c < k), getS s (dlay.bAddr r c) FP_L_B = R ⟨r, hr⟩ ⟨c, hc⟩) →
      (∀ j < k, getS s (dlay.dAddr j) FP_L_W = D j) →
      (∀ i j, i < k → j < i → getS s (dlay.muAddr i j) FP_L_MU = MU i j) →
      ∃ (sf : State) (Rf : Fin k → Fin k → Int) (MUf : Nat → Nat → Int) (Df : Nat → Int),
        GuardedRunsLe regions s sf (32 + cyLoopSplit3 rem q1 q2 cySmall cyMid cyLarge) (32 + cyLoopSplit3 rem q1 q2 cySmall cyMid cyLarge) ∧
        FPRegs dlay.toFPLayout sf ∧
        SDStatic dlay sf ∧
        HasSDStack dlay (sp + 1) frs' sf ∧
        FrameHdr dlay sp ret mode base stop b1 cut rep sf ∧
        MemExcept s sf (SlideRunMod dlay sp) ∧
        SameRowLat Rf B0 ∧
        FPCholeskyInv Rf MUf Df k FP_P p.alpha ∧
        DirtyTrack dlay dropIn 1000 sp frs R Rf s sf ∧
        (∀ m (hm : m ≤ k), (m ≤ base ∨ stop ≤ m) → SpanOrDropB 9501 10000 R Rf m hm) ∧
        (∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
          bD (gramMat Rf) m ≤ bD (gramMat R) m) ∧
        ((sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_frame_start) ∧
            (1000 : Int) * (bD (gramMat Rf) base * bD (gramMat Rf) cut * bD (gramMat Rf) stop) <
              (dropIn : Int) * (bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop)) ∨
         (sf.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p2_init) ∧
            sf.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) ∧
            rdW sf (dlay.frameDirty sp) = BitVec.ofNat 64 0 ∧
            (mode = 0 → PrimalCleanFP childCleanNum 10000 Rf base cut ∧
              ∀ r, b1 < r → r < stop - base → DualCleanFP childCleanNum 10000 Rf cut (base + r + 1)) ∧
            (mode = 1 → DualCleanFP childCleanNum 10000 Rf cut stop ∧
              ∀ r, b1 < r → r < stop - base → PrimalCleanFP childCleanNum 10000 Rf (stop - 1 - r) cut))) ∧
        (∀ r c (hr : r < k) (hc : c < k), getS sf (dlay.bAddr r c) FP_L_B = Rf ⟨r, hr⟩ ⟨c, hc⟩) ∧
        (∀ j < k, getS sf (dlay.dAddr j) FP_L_W = Df j) ∧
        (∀ i j, i < k → j < i → getS sf (dlay.muAddr i j) FP_L_MU = MUf i j) := by
  have hdb_lt := dlay.db_lt_pow64
  have hf_8r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 1 < 62 by omega)
  have hf_16r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 2 < 62 by omega)
  have hf_24r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 3 < 62 by omega)
  have hf_32r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 4 < 62 by omega)
  have hf_40r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 5 < 62 by omega)
  have hf_56w := dlay.dbHdr_ok.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_56r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 7 < 62 by omega)
  have hf_64r := dlay.dbHdr_ok.toRead.word (show 32 + 10 * sp + 8 < 62 by omega)
  have ha8 : dlay.db + 8 * (32 + 10 * sp + 1) = dlay.frameAddr sp + 8 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha16 : dlay.db + 8 * (32 + 10 * sp + 2) = dlay.frameAddr sp + 16 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha24 : dlay.db + 8 * (32 + 10 * sp + 3) = dlay.frameAddr sp + 24 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha32 : dlay.db + 8 * (32 + 10 * sp + 4) = dlay.frameAddr sp + 32 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha40 : dlay.db + 8 * (32 + 10 * sp + 5) = dlay.frameAddr sp + 40 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha56 : dlay.db + 8 * (32 + 10 * sp + 7) = dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameAddr; omega
  have ha64 : dlay.db + 8 * (32 + 10 * sp + 8) = dlay.frameDirty sp := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
  rw [ha8] at hf_8r; rw [ha16] at hf_16r; rw [ha24] at hf_24r; rw [ha32] at hf_32r; rw [ha40] at hf_40r; rw [ha56] at hf_56w hf_56r; rw [ha64] at hf_64r
  intro rem
  induction rem with
  | zero =>
    intro R MU D s hlt hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3143) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3143
      (pc_jal_bwd (idx := 3143) (off := 2092260) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3144) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3144
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3145) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_3145
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hge_ok : ¬ BitVec.slt (s3.getReg .x29) (s3.getReg .x28) := by
      rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1, hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56, Nat.add_zero]
      intro hlt; have := (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mp hlt; omega
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3146) (target := lbl_sd_p2_init) (by omega) hpc3 dec_3146
      (Or.inl ⟨hge_ok, pc_branch_fwd (idx := 3146) (off := 92) (target := 3169) (by decide) (by omega)⟩)
    have hm4_s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
    have hregs4 : FPRegs dlay.toFPLayout s4 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr4 r).trans ((hr3 r hne.2).trans (hr2 r hne.1))) hregs1
    exact ⟨s4, R, MU, D,
      (((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo (GuardedRunsLe.of_exact r4)).mono (by simp [cyLoopSplit3]) (by simp [cyLoopSplit3]),
      hregs4, sdStatic_of_mem_eq hst hm4_s, hasSDStack_of_mem_eq hstk hm4_s, hhdr.of_mem_eq hm4_s,
      MemExcept.of_mem_eq hm4_s _, hlat, hinv,
      fun _ _ => ⟨fun h => (rdW_of_mem_eq hm4_s _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm4_s _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R r hr⟩⟩⟩,
      fun m hm _ => Or.inl ⟨rfl, PrefixSpanEqB.refl R m hm⟩, fun _ _ _ => le_rfl,
      Or.inr ⟨hpc4, (hr4 .x6).trans ((hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)),
        (rdW_of_mem_eq hm4_s _).trans hdir0, by simpa only [Nat.add_zero] using hcl0, by simpa only [Nat.add_zero] using hcl1⟩,
      fun r c hr hc => by rw [getS_of_mem_eq hm4_s]; exact hB r c hr hc,
      fun j hj => by rw [getS_of_mem_eq hm4_s]; exact hD j hj,
      fun i j hi hij => by rw [getS_of_mem_eq hm4_s]; exact hMU i j hi hij⟩
  | succ rem' ih =>
    intro R MU D s hlt hlat hinv hpc hregs hst hstk hhdr h56 hdir0 hcl0 hcl1 hB hD hMU
    let i := b1 + (rem' + 1)
    have hi_gt : b1 < i := by dsimp [i]; omega
    have hi_lt : i < stop - base := hlt
    obtain ⟨s1, r1, hpc1, hm1, hregs1, _, hx6_1, _⟩ := call_load_fp dlay (idx := 3143) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc dec_3143
      (pc_jal_bwd (idx := 3143) (off := 2092260) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs hstk.hsp_w
    have hx6_1v : s1.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_1
    obtain ⟨s2, r2, hpc2, hm2, hx28_2, hr2⟩ := step_ld_ex (idx := 3144) (addr := dlay.frameAddr sp + 56) (by omega) hpc1 dec_3144
      (by rw [hx6_1v, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
      hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
    obtain ⟨s3, r3, hpc3, hm3, hx29_3, hr3⟩ := step_ld_ex (idx := 3145) (addr := dlay.frameAddr sp + 32) (by omega) hpc2 dec_3145
      (by rw [hr2 .x6 (by decide), hx6_1v, show (32 : BitVec 12) = BitVec.ofNat 12 32 from rfl, bv64_add_sext12_nat (by decide)])
      hf_32r.1 hf_32r.2.1 hf_32r.2.2 (by decide)
    have hx28_3 : s3.getReg .x28 = BitVec.ofNat 64 i := by rw [hr3 .x28 (by decide), hx28_2, rdW_of_mem_eq hm1, h56]
    have hx29_3v : s3.getReg .x29 = BitVec.ofNat 64 b1 := by rw [hx29_3, rdW_of_mem_eq (hm2.trans hm1), hhdr.hb1]
    have hx6_3 : s3.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr3 .x6 (by decide)).trans ((hr2 .x6 (by decide)).trans hx6_1v)
    obtain ⟨s4, r4, hpc4, hm4, hr4⟩ := step_bge_ex (regions := regions) (idx := 3146) (target := 3147) (by omega) hpc3 dec_3146
      (Or.inr ⟨by rw [hx29_3v, hx28_3]; exact (bv64_slt_of_nat_lt63_sd (by have := dlay.hkN; unfold FP_N at this; omega) (by have := dlay.hkN; unfold FP_N at this; omega)).mpr hi_gt, rfl⟩)
    obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ := step_ld_ex (idx := 3147) (addr := dlay.frameAddr sp + 8) (by omega) hpc4 dec_3147
      (by rw [(hr4 .x6).trans hx6_3, show (8 : BitVec 12) = BitVec.ofNat 12 8 from rfl, bv64_add_sext12_nat (by decide)])
      hf_8r.1 hf_8r.2.1 hf_8r.2.2 (by decide)
    have hm5_s : s5.mem = s.mem := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hx7_5v : s5.getReg .x7 = BitVec.ofNat 64 mode := by rw [hx7_5, rdW_of_mem_eq (hm4.trans (hm3.trans (hm2.trans hm1))), hhdr.hmode]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr5 .x6 (by decide)).trans ((hr4 .x6).trans hx6_3)
    have hx28_5 : s5.getReg .x28 = BitVec.ofNat 64 i := (hr5 .x28 (by decide)).trans ((hr4 .x28).trans hx28_3)
    have hregs5 : FPRegs dlay.toFPLayout s5 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x7 ∧ r ≠ .x28 ∧ r ≠ .x29 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr5 r hne.1).trans ((hr4 r).trans ((hr3 r hne.2.2).trans (hr2 r hne.2.1)))) hregs1
    -- Branch to setup child args `(cmode, ca, cstop)` reaching `lbl_sd_p1_call (2512)`
    let cmode : Nat := if mode = 0 then 1 else 0
    let ca : Nat := if mode = 0 then cut else stop - 1 - i
    let cstop : Nat := if mode = 0 then base + i + 1 else cut
    have hsetup : ∃ s11 : State, GuardedRunsLe regions s5 s11 8 8 ∧
        s11.pc = BitVec.ofNat 64 (4096 + 4 * lbl_sd_p1_call) ∧ s11.mem = s5.mem ∧
        FPRegs dlay.toFPLayout s11 ∧
        s11.getReg .x10 = BitVec.ofNat 64 cmode ∧
        s11.getReg .x11 = BitVec.ofNat 64 ca ∧
        s11.getReg .x12 = BitVec.ofNat 64 cstop := by
      rcases hmode with rfl | rfl
      · -- mode = 0: 2500 not taken -> 2501..2506 -> 2512
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3148) (target := 3149) (by omega) hpc5 dec_3148
          (Or.inr ⟨by rw [hx7_5v, getReg_x0], rfl⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3149) (rd := .x10) (rd_nat := 1) (by omega) hpct6 dec_3149 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3150) (addr := dlay.frameAddr sp + 40) (by omega) hpct7 dec_3150
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx12_9, hrt9⟩ := step_ld_ex (idx := 3151) (addr := dlay.frameAddr sp + 16) (by omega) hpct8 dec_3151
          (by rw [hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (16 : BitVec 12) = BitVec.ofNat 12 16 from rfl, bv64_add_sext12_nat (by decide)])
          hf_16r.1 hf_16r.2.1 hf_16r.2.2 (by decide)
        obtain ⟨t10, rt10, hpct10, hmt10, hx12_10, hrt10⟩ := step_add_nat_ex (regions := regions) (idx := 3152) (by omega) hpct9 dec_3152
          (by rw [hx12_9, rdW_of_mem_eq (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))), hhdr.hbase])
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_addi_nat_ex (regions := regions) (idx := 3153) (rd := .x12) (off := 1) (by omega) hpct10 dec_3153 hx12_10 (by decide) (by decide) (by decide)
        obtain ⟨t12, rt12, hpct12, hmt12, hrt12⟩ := step_j_ex (regions := regions) (idx := 3154) (target := lbl_sd_p1_call) (by omega) hpct11 dec_3154
          (pc_jal_fwd (idx := 3154) (off := 24) (target := 3160) (by decide) (by omega))
        have hregs12 : FPRegs dlay.toFPLayout t12 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt12 r).trans ((hrt11 r hne.2.2).trans ((hrt10 r hne.2.2).trans ((hrt9 r hne.2.2).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r))))))) hregs5
        exact ⟨t12, (((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).thenDo
          (GuardedRunsLe.of_exact rt12)).mono (by omega) (by omega),
          hpct12, hmt12.trans (hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6))))), hregs12,
          (hrt12 .x10).trans ((hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7)))),
          (hrt12 .x11).trans ((hrt11 .x11 (by decide)).trans ((hrt10 .x11 (by decide)).trans ((hrt9 .x11 (by decide)).trans (by dsimp [ca]; rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hcut])))),
          (hrt12 .x12).trans hx12_11⟩
      · -- mode = 1: 2500 taken -> 2507..2511 -> 2512
        obtain ⟨t6, rt6, hpct6, hmt6, hrt6⟩ := step_bne_ex (regions := regions) (idx := 3148) (target := lbl_sd_p1_dual) (by omega) hpc5 dec_3148
          (Or.inl ⟨by rw [hx7_5v, getReg_x0]; decide, pc_branch_fwd (idx := 3148) (off := 28) (target := 3155) (by decide) (by omega)⟩)
        obtain ⟨t7, rt7, hpct7, hmt7, hx10_7, hrt7⟩ := step_li_nat_ex (regions := regions) (idx := 3155) (rd := .x10) (rd_nat := 0) (by omega) hpct6 dec_3155 (by decide) (by decide) (by decide)
        obtain ⟨t8, rt8, hpct8, hmt8, hx11_8, hrt8⟩ := step_ld_ex (idx := 3156) (addr := dlay.frameAddr sp + 24) (by omega) hpct7 dec_3156
          (by rw [hrt7 .x6 (by decide), hrt6 .x6, hx6_5, show (24 : BitVec 12) = BitVec.ofNat 12 24 from rfl, bv64_add_sext12_nat (by decide)])
          hf_24r.1 hf_24r.2.1 hf_24r.2.2 (by decide)
        obtain ⟨t9, rt9, hpct9, hmt9, hx11_9, hrt9⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3157) (a := stop) (off := 1) (by omega) hpct8 dec_3157
          (by rw [hx11_8, rdW_of_mem_eq (hmt7.trans (hmt6.trans hm5_s)), hhdr.hstop]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
        obtain ⟨t10, rt10, hpct10, hmt10, hx11_10, hrt10⟩ := step_sub_nat_ex (regions := regions) (idx := 3158) (by omega) hpct9 dec_3158 hx11_9
          ((hrt9 .x28 (by decide)).trans ((hrt8 .x28 (by decide)).trans ((hrt7 .x28 (by decide)).trans ((hrt6 .x28).trans hx28_5)))) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega) (by decide)
        obtain ⟨t11, rt11, hpct11, hmt11, hx12_11, hrt11⟩ := step_ld_ex (idx := 3159) (addr := dlay.frameAddr sp + 40) (by omega) hpct10 dec_3159
          (by rw [hrt10 .x6 (by decide), hrt9 .x6 (by decide), hrt8 .x6 (by decide), hrt7 .x6 (by decide), hrt6 .x6, hx6_5,
                  show (40 : BitVec 12) = BitVec.ofNat 12 40 from rfl, bv64_add_sext12_nat (by decide)])
          hf_40r.1 hf_40r.2.1 hf_40r.2.2 (by decide)
        have hregs11 : FPRegs dlay.toFPLayout t11 := FPRegs.of_sregs (fun r hr => by
          have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrt11 r hne.2.2).trans ((hrt10 r hne.2.1).trans ((hrt9 r hne.2.1).trans ((hrt8 r hne.2.1).trans ((hrt7 r hne.1).trans (hrt6 r)))))) hregs5
        exact ⟨t11, ((((((GuardedRunsLe.of_exact rt6).thenDo (GuardedRunsLe.of_exact rt7)).thenDo (GuardedRunsLe.of_exact rt8)).thenDo
          (GuardedRunsLe.of_exact rt9)).thenDo (GuardedRunsLe.of_exact rt10)).thenDo (GuardedRunsLe.of_exact rt11)).mono (by omega) (by omega),
          hpct11, hmt11.trans (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans hmt6)))), hregs11,
          (hrt11 .x10 (by decide)).trans ((hrt10 .x10 (by decide)).trans ((hrt9 .x10 (by decide)).trans ((hrt8 .x10 (by decide)).trans hx10_7))),
          (hrt11 .x11 (by decide)).trans hx11_10,
          by dsimp [cstop]; rw [hx12_11, rdW_of_mem_eq (hmt10.trans (hmt9.trans (hmt8.trans (hmt7.trans (hmt6.trans hm5_s))))), hhdr.hcut]⟩
    obtain ⟨s11, r_setup, hpc11, hm11_5, hregs11, hx10_11, hx11_11, hx12_11⟩ := hsetup
    have hm11_s : s11.mem = s.mem := hm11_5.trans hm5_s
    -- 2512: ADDI x13, x0, 1; 2513: JAL x1, lbl_fp_slide_run (ret = 2514)
    obtain ⟨s12, r12, hpc12, hm12, hx13_12, hr12⟩ := step_li_nat_ex (regions := regions) (idx := 3160) (rd := .x13) (rd_nat := 1) (by omega) hpc11 dec_3160 (by decide) (by decide) (by decide)
    obtain ⟨s13, r13, hpc13, hm13, hx1_13, hr13⟩ := step_jal_ex (regions := regions) (idx := 3161) (target := lbl_fp_slide_run) (by omega) hpc12 dec_3161
      (pc_jal_bwd (idx := 3161) (off := 2096908) (target := 3100) (by decide) (by decide) (by omega) (by omega)) (by decide)
    have hm13_s : s13.mem = s.mem := hm13.trans (hm12.trans hm11_s)
    have hregs13 : FPRegs dlay.toFPLayout s13 := FPRegs.of_sregs (fun r hr => by
      have hne : r ≠ .x1 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      exact (hr13 r hne.1).trans (hr12 r hne.2)) hregs11
    have hdisj_c : StackDisjoint cmode ca cstop (sp + 1) frs' :=
      stackDisjoint_child hsp hfrs_lt hfrs_sp hdisj_p
        (by dsimp [ca]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
        (by dsimp [cmode, ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
            · left; omega
            · right; left; omega)
    obtain ⟨s14, R1, MU1, D1, r14, hpc14, hregs14, hst14, hstk14, hmem14, hlat1, hinv1, hdt1, hsod1, hbD1, hcl0_1, hcl1_1, hB14, hD14, hMU14⟩ :=
      hchild R MU D (cmode := cmode) (ca := ca) (cstop := cstop) (cret := 3162) (frs := frs')
        (by dsimp [cmode]; split_ifs <;> simp)
        (fun hcm => by dsimp [cmode] at hcm; rcases hmode with rfl | rfl <;> simp at hcm)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [ca, cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by dsimp [cstop]; rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)
        (by omega) hdisj_c hlat hinv hpc13 hx1_13
        ((hr13 .x10 (by decide)).trans ((hr12 .x10 (by decide)).trans hx10_11))
        ((hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans hx11_11))
        ((hr13 .x12 (by decide)).trans ((hr12 .x12 (by decide)).trans hx12_11))
        ((hr13 .x13 (by decide)).trans hx13_12) hregs13
        (sdStatic_of_mem_eq hst hm13_s) (hasSDStack_of_mem_eq hstk hm13_s)
        (fun hsp0 => by subst hsp0; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun hsp1 => by subst hsp1; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun hsp2 => by subst hsp2; exact (rdW_of_mem_eq hm13_s _).trans (by simpa [FPSlideDualLayout.frameAddr] using hhdr.hb1))
        (fun r c hr hc => by rw [getS_of_mem_eq hm13_s]; exact hB r c hr hc)
        (fun j hj => by rw [getS_of_mem_eq hm13_s]; exact hD j hj)
        (fun i j hi hij => by rw [getS_of_mem_eq hm13_s]; exact hMU i j hi hij)
    have hmem_s_14 : MemExcept s s14 (SlideRunMod dlay (sp + 1)) := (MemExcept.of_mem_eq hm13_s _).trans hmem14
    have hhdr14 : FrameHdr dlay sp ret mode base stop b1 cut rep s14 :=
      FrameHdr.of_memExcept_slide (by omega) hsp hhdr hmem_s_14
    have h56_14 : rdW s14 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 i :=
      (hmem_s_14 _ (by unfold FPSlideDualLayout.frameAddr; omega) (not_slideRunMod_frame_nonDirty dlay (by omega) (by omega) (by decide))).trans h56
    -- 2514: call_load_fp; 2515: LD x7, 64(x6); 2516: BNE x7, x0, lbl_sd_frame_start
    obtain ⟨s15, r15, hpc15, hm15, hregs15, _, hx6_15, _⟩ := call_load_fp dlay (idx := 3162) (sp := sp + 1)
      (by omega) (by omega) (by omega) hpc14 dec_3162
      (pc_jal_bwd (idx := 3162) (off := 2092184) (target := 1920) (by decide) (by decide) (by omega) (by omega)) hregs14 hstk14.hsp_w
    have hx6_15v : s15.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := by simpa using hx6_15
    obtain ⟨s16, r16, hpc16, hm16, hx7_16, hr16⟩ := step_ld_ex (idx := 3163) (addr := dlay.frameDirty sp) (by omega) hpc15 dec_3163
      (by rw [hx6_15v, show (64 : BitVec 12) = BitVec.ofNat 12 64 from rfl, bv64_add_sext12_nat (by decide)]; rfl)
      hf_64r.1 hf_64r.2.1 hf_64r.2.2 (by decide)
    have hm16_14 : s16.mem = s14.mem := hm16.trans hm15
    have hregs16 : FPRegs dlay.toFPLayout s16 := FPRegs.of_sregs (fun r hr =>
      hr16 r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)) hregs15
    have hdt_s_14 : DirtyTrack dlay dropIn 1000 (sp + 1) frs' R R1 s s14 :=
      dirtyTrack_of_mem_left (fun _ _ => rdW_of_mem_eq hm13_s _) hdt1
    have hdt_s_14_p : DirtyTrack dlay dropIn 1000 sp frs R R1 s s14 := fun sl hsl => by
      have h := hdt_s_14 sl (by omega); rwa [hfrs_lt sl hsl] at h
    have hcut_le : cut ≤ k := by
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hbD1_all : ∀ m ≤ k, (m ≤ base ∨ stop ≤ m ∨ m = cut ∨ m = if mode = 0 then base + 1 else stop - 1) →
        bD (gramMat R1) m ≤ bD (gramMat R) m := fun m hm hcase =>
      hbD1 m hm (by
        dsimp [cmode, ca, cstop]
        rcases hmode with rfl | rfl <;> rcases hcase with h | h | h | h <;>
          simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at *
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inl (by omega)))
    have hdir_br := dirty_branch_of_track hdropIn_pos hinv.hdet hinv1.hdet hsp (by omega) hcut_le hstop hfrs_sp hdir0 hdt_s_14
      (hbD1_all base (by omega) (Or.inl le_rfl)) (hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl))))
      (hbD1_all stop hstop (Or.inr (Or.inl le_rfl)))
    have hcsize : cstop - ca = rem' + 2 := by
      dsimp [ca, cstop, i]
      rcases hmode with rfl | rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega
    have hrun_step : GuardedRunsLe regions s s16 (69 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge)
        (69 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) := by
      rw [hcsize] at r14
      have h1 := (((((((r1.thenDo (GuardedRunsLe.of_exact r2)).thenDo (GuardedRunsLe.of_exact r3)).thenDo
        (GuardedRunsLe.of_exact r4)).thenDo (GuardedRunsLe.of_exact r5)).thenDo r_setup).thenDo
        (GuardedRunsLe.of_exact r12)).thenDo (GuardedRunsLe.of_exact r13)).thenDo r14
      exact ((h1.thenDo r15).thenDo (GuardedRunsLe.of_exact r16)).mono (by omega) (by omega)
    by_cases hdz : rdW s14 (dlay.frameDirty sp) = BitVec.ofNat 64 0
    · -- Clean (`dirty = 0`): 2516 not taken -> decrement `fp[56]` -> jump to `2495` -> apply `ih`!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3164) (target := 3165) (by omega) hpc16 dec_3164
        (Or.inr ⟨by rw [hx7_16, rdW_of_mem_eq hm15, hdz, getReg_x0], rfl⟩)
      have hx6_17 : s17.getReg .x6 = BitVec.ofNat 64 (dlay.frameAddr sp) := (hr17 .x6).trans ((hr16 .x6 (by decide)).trans hx6_15v)
      obtain ⟨s18, r18, hpc18, hm18, hx28_18, hr18⟩ := step_ld_ex (idx := 3165) (addr := dlay.frameAddr sp + 56) (by omega) hpc17 dec_3165
        (by rw [hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56r.1 hf_56r.2.1 hf_56r.2.2 (by decide)
      obtain ⟨s19, r19, hpc19, hm19, hx28_19, hr19⟩ := step_addi_neg_nat_ex (regions := regions) (idx := 3166) (a := i) (off := 1) (by omega) hpc18 dec_3166
        (by rw [hx28_18, rdW_of_mem_eq (hm17.trans hm16_14), h56_14]) (by decide) rfl (by decide) (by decide) (by omega) (by have := dlay.hkN; unfold FP_N at this; omega)
      obtain ⟨s20, r20, hpc20, hsd20_eq, hsd20_ne, hr20⟩ := step_sd_ex (idx := 3167) (addr := dlay.frameAddr sp + 56) (by omega) hpc19 dec_3167
        (by rw [hr19 .x6 (by decide), hr18 .x6 (by decide), hx6_17, show (56 : BitVec 12) = BitVec.ofNat 12 56 from rfl, bv64_add_sext12_nat (by decide)])
        hf_56w.1 hf_56w.2.1 hf_56w.2.2
      obtain ⟨s21, r21, hpc21, hm21, hr21⟩ := step_j_ex (regions := regions) (idx := 3168) (target := lbl_sd_p1_lp) (by omega) hpc20 dec_3168
        (pc_jal_bwd (idx := 3168) (off := 2097052) (target := 3143) (by decide) (by decide) (by omega) (by omega))
      have hm19_14 : s19.mem = s14.mem := hm19.trans (hm18.trans (hm17.trans hm16_14))
      have hmem_14_21 : MemExcept s14 s21 (fun a => a = dlay.frameAddr sp + 56) := fun a ha hne => by
        rw [rdW_of_mem_eq hm21, hsd20_ne a ha hne, rdW_of_mem_eq hm19_14]
      have hmem_s_21 : MemExcept s s21 (SlideRunMod dlay sp) :=
        (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans
          (hmem_14_21.mono fun _ h => Or.inr (Or.inr ⟨sp, le_rfl, hsp, by rw [h]; unfold InRange; omega⟩))
      have hregs21 : FPRegs dlay.toFPLayout s21 := FPRegs.of_sregs (fun r hr => by
        have hne : r ≠ .x28 := by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hr21 r).trans ((hr20 r).trans ((hr19 r hne).trans ((hr18 r hne).trans (hr17 r))))) hregs16
      have hst21 : SDStatic dlay s21 := sdStatic_of_loopMod hst14 (hmem_14_21.mono fun _ h => by
        rw [h]; exact slideRunMod_to_sdLoopMod dlay (Or.inr (Or.inr ⟨sp, le_rfl, hsp, by unfold InRange; omega⟩)))
      have hstk21 : HasSDStack dlay (sp + 1) frs' s21 := by
        have hkeep : ∀ a, a ≠ dlay.frameAddr sp + 56 → a < 2 ^ 64 → rdW s21 a = rdW s14 a := fun a hne ha => hmem_14_21 a ha hne
        exact ⟨hstk14.hsp_le,
          (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)).trans hstk14.hsp_w,
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hbase sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hstop sl hsl),
          fun sl hsl => (hkeep _ (by unfold FPSlideDualLayout.frameAddr; omega) (by unfold FPSlideDualLayout.frameAddr; have := sl.isLt; omega)).trans (hstk14.hcut sl hsl)⟩
      have hhdr21 : FrameHdr dlay sp ret mode base stop b1 cut rep s21 := by
        have hkeep : ∀ off < 56, rdW s21 (dlay.frameAddr sp + off) = rdW s14 (dlay.frameAddr sp + off) := fun off hoff =>
          hmem_14_21 _ (by unfold FPSlideDualLayout.frameAddr; omega) (by omega)
        exact ⟨(hkeep 0 (by decide)).trans hhdr14.hret, (hkeep 8 (by decide)).trans hhdr14.hmode,
               (hkeep 16 (by decide)).trans hhdr14.hbase, (hkeep 24 (by decide)).trans hhdr14.hstop,
               (hkeep 32 (by decide)).trans hhdr14.hb1, (hkeep 40 (by decide)).trans hhdr14.hcut,
               (hkeep 48 (by decide)).trans hhdr14.hrep⟩
      have hdir21 : rdW s21 (dlay.frameDirty sp) = BitVec.ofNat 64 0 :=
        (hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega)
          (by unfold FPSlideDualLayout.frameDirty; omega)).trans hdz
      -- Apply Domino preservation for P0 and all earlier P1!
      obtain ⟨⟨_, hspB⟩, ⟨_, hspC⟩, ⟨_, hspS⟩⟩ := hdir_br.1 hdz
      have hcl0_next : mode = 0 → PrimalCleanFP childCleanNum 10000 R1 base cut ∧
          ∀ r, b1 + rem' < r → r < stop - base → DualCleanFP childCleanNum 10000 R1 cut (base + r + 1) := fun hm0 => by
        subst hm0; obtain ⟨hp0, hdu⟩ := hcl0 rfl
        have hcut0 : cut = base + b1 := by simp [hcut]
        have hp0' := primalCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) (by omega) hspB hspC
          (hbD1_all (base + 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hp0
        refine ⟨hp0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, ↓reduceIte] using hcl1_1 rfl
        · have hdom := fp_dual_domino_down_ge hclean_ge hinv.hdet hinv1.hdet (lo := cut) (rLo := base + i + 1) (rHi := stop)
            (by dsimp [i]; omega) (by dsimp [i]; omega) hstop hspC hspS
            (fun m hm1 hm2 => by
              have := hdu (m - base) (by dsimp [i] at hm1 ⊢; omega) (by omega)
              simpa only [show base + (m - base) + 1 = m + 1 by omega] using this)
            (fun m hm1 hm2 => hsod1 m (by omega) (Or.inr (by simp only [cstop, ↓reduceIte]; omega)))
          exact hdom.2 (base + r) (by dsimp [i] at hr1 hri ⊢; omega) (by omega)
      have hcl1_next : mode = 1 → DualCleanFP childCleanNum 10000 R1 cut stop ∧
          ∀ r, b1 + rem' < r → r < stop - base → PrimalCleanFP childCleanNum 10000 R1 (stop - 1 - r) cut := fun hm1 => by
        subst hm1; obtain ⟨hd0, hpr⟩ := hcl1 rfl
        have hcut1 : cut = stop - b1 := by simp [hcut]
        have hd0' := dualCleanFP_of_prefixSpanEqB hinv.hdet hinv1.hdet (by omega) hstop hspC hspS
          (hbD1_all (stop - 1) (by omega) (Or.inr (Or.inr (Or.inr rfl)))) hd0
        refine ⟨hd0', fun r hr1 hr2 => ?_⟩
        by_cases hri : r = i
        · subst hri; simpa only [cmode, ca, cstop, show (1 : Nat) ≠ 0 by decide, ↓reduceIte] using hcl0_1 rfl
        · have hdom := fp_primal_domino_up_ge hclean_ge hinv.hdet hinv1.hdet (rLo := base) (rHi := stop - 1 - i) (hi := cut)
            (by dsimp [i]; omega) (by dsimp [i]; omega) (by omega) hspB hspC
            (fun m hm1 hm2 => by
              have := hpr (stop - 1 - m) (by dsimp [i] at hm2 ⊢; omega) (by omega)
              simpa only [show stop - 1 - (stop - 1 - m) = m by omega] using this)
            (fun m hm1 hm2 => hsod1 (m + 1) (by omega) (Or.inl (by simp only [ca, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)))
          exact hdom.2 (stop - 1 - r) (by omega) (by dsimp [i] at hr1 hri ⊢; omega)
      have h56_21 : rdW s21 (dlay.frameAddr sp + 56) = BitVec.ofNat 64 (b1 + rem') := by
        have hsub : i - 1 = b1 + rem' := rfl
        rw [rdW_of_mem_eq hm21, hsd20_eq, hx28_19, hsub]
      obtain ⟨sf, Rf, MUf, Df, rf, hregsf, hstf, hstkf, hhdrf, hmemf, hlatf, hinvf, hdtf, hsodf, hbDf, houtf, hBf, hDf, hMUf⟩ :=
        ih R1 MU1 D1 s21 (by omega) hlat1 hinv1 hpc21 hregs21 hst21 hstk21 hhdr21 h56_21 hdir21 hcl0_next hcl1_next
          (fun r c hr hc => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.bAddr_ok hr hc).lt_pow64; omega) (by
            have h := not_trimMod_bAddr dlay (sp := sp) hr hc hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hB14 r c hr hc))
          (fun j hj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.dAddr_ok hj).lt_pow64; omega) (by
            have h := not_trimMod_dAddr dlay (sp := sp) hj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hD14 j hj))
          (fun r j hr hrj => (getS_congr fun l hl => hmem_14_21 _ (by have := (dlay.muAddr_ok hr hrj).lt_pow64; omega) (by
            have h := not_trimMod_muAddr dlay (sp := sp) hr hrj hl; exact fun heq => h (Or.inr (Or.inr heq)))).trans (hMU14 r j hr hrj))
      have hdt_s_21 : DirtyTrack dlay dropIn 1000 sp frs R R1 s s21 :=
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun sl hsl => by
          have hne : dlay.frameDirty sl.val ≠ dlay.frameAddr sp + 56 := by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; omega
          have heq := hmem_14_21 _ (by unfold FPSlideDualLayout.frameDirty FPSlideDualLayout.frameAddr; have := sl.isLt; omega) hne
          exact ⟨fun h => heq.trans h, fun h => Or.inl ⟨heq.trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩)
      have hiter := (((((hrun_step.thenDo (GuardedRunsLe.of_exact r17)).thenDo (GuardedRunsLe.of_exact r18)).thenDo
        (GuardedRunsLe.of_exact r19)).thenDo (GuardedRunsLe.of_exact r20)).thenDo (GuardedRunsLe.of_exact r21)).mono
        (by omega : _ ≤ 75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge)
        (by omega : _ ≤ 75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge)
      have hcy_all : (75 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) + (32 + cyLoopSplit3 rem' q1 q2 cySmall cyMid cyLarge) ≤
          32 + cyLoopSplit3 (rem' + 1) q1 q2 cySmall cyMid cyLarge := by
        have hs := cyLoopSplit3_succ rem' q1 q2 cySmall cyMid cyLarge hq1_lo hq12; omega
      refine ⟨sf, Rf, MUf, Df, (hiter.thenDo rf).mono hcy_all hcy_all, hregsf, hstf, hstkf, hhdrf, hmem_s_21.trans hmemf,
        hlatf, hinvf, dirtyTrack_compose_frame hdisj_p hdt_s_21 hdtf (fun m hm hc => hbDf m hm (by rcases hc with h|h|h; exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr (Or.inr h)))),
        fun m hm ho => spanOrDropB_compose_le hm (hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega)) (hsodf m hm ho) (hbDf m hm (by rcases ho with h|h; exact Or.inl h; exact Or.inr (Or.inl h))),
        fun m hm hc => (hbDf m hm hc).trans (hbD1_all m hm hc), ?_, hBf, hDf, hMUf⟩
      rcases houtf with ⟨hpc_r, hdrop_f⟩ | hdone
      · left; refine ⟨hpc_r, ?_⟩
        have hb1 := hbD1_all base (by omega) (Or.inl le_rfl)
        have hc1 := hbD1_all cut hcut_le (Or.inr (Or.inr (Or.inl rfl)))
        have hs1 := hbD1_all stop hstop (Or.inr (Or.inl le_rfl))
        have hprod1 : bD (gramMat R1) base * bD (gramMat R1) cut * bD (gramMat R1) stop ≤
            bD (gramMat R) base * bD (gramMat R) cut * bD (gramMat R) stop :=
          mul_le_mul (mul_le_mul hb1 hc1 (bD_gram_pos R1 hinv1.hdet hcut_le).le (bD_gram_pos R hinv.hdet (by omega)).le)
            hs1 (bD_gram_pos R1 hinv1.hdet hstop).le (mul_pos (bD_gram_pos R hinv.hdet (by omega)) (bD_gram_pos R hinv.hdet hcut_le)).le
        have hmul := mul_le_mul_of_nonneg_left hprod1 (by omega : (0 : Int) ≤ (dropIn : Int))
        linarith
      · exact Or.inr hdone
    · -- Dirty (`dirty ≠ 0`): 2516 taken -> jump to `lbl_sd_frame_start (2477)` with strict drop!
      obtain ⟨s17, r17, hpc17, hm17, hr17⟩ := step_bne_ex (regions := regions) (idx := 3164) (target := lbl_sd_frame_start) (by omega) hpc16 dec_3164
        (Or.inl ⟨by rw [hx7_16, rdW_of_mem_eq hm15, getReg_x0]; exact hdz,
          pc_branch_bwd (idx := 3164) (off := 8036) (target := 3125) (by decide) (by decide) (by omega) (by omega)⟩)
      have hm17_14 : s17.mem = s14.mem := hm17.trans hm16_14
      have hregs17 : FPRegs dlay.toFPLayout s17 := FPRegs.of_sregs (fun r _ => hr17 r) hregs16
      have hcy_d : (69 + if rem' + 2 ≤ q1 then cySmall else if rem' + 2 ≤ q2 then cyMid else cyLarge) + 1 ≤ 32 + cyLoopSplit3 (rem' + 1) q1 q2 cySmall cyMid cyLarge := by
        have h1 := cyLoopSplit3_single_le rem' q1 q2 cySmall cyMid cyLarge hq1_lo hq12; omega
      exact ⟨s17, R1, MU1, D1, (hrun_step.thenDo (GuardedRunsLe.of_exact r17)).mono hcy_d hcy_d,
        hregs17, sdStatic_of_mem_eq hst14 hm17_14, hasSDStack_of_mem_eq hstk14 hm17_14,
        hhdr14.of_mem_eq hm17_14, (hmem_s_14.mono fun _ => slideRunMod_mono_sp dlay (by omega)).trans (MemExcept.of_mem_eq hm17_14 _),
        hlat1, hinv1,
        DirtyTrack.trans (by decide) (fun _ _ => le_rfl) hdt_s_14_p (fun _ _ => ⟨fun h => (rdW_of_mem_eq hm17_14 _).trans h, fun h => Or.inl ⟨(rdW_of_mem_eq hm17_14 _).trans h, fun r hr _ => ⟨rfl, PrefixSpanEqB.refl R1 r hr⟩⟩⟩),
        fun m hm ho => hsod1 m hm (by rcases ho with h|h; left; dsimp [ca]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega; right; dsimp [cstop]; rcases hmode with rfl|rfl <;> simp only [hcut, ↓reduceIte, show (1 : Nat) ≠ 0 by decide] at * <;> omega),
        hbD1_all, Or.inl ⟨hpc17, hdir_br.2 hdz⟩,
        fun r c hr hc => by rw [getS_of_mem_eq hm17_14]; exact hB14 r c hr hc,
        fun j hj => by rw [getS_of_mem_eq hm17_14]; exact hD14 j hj,
        fun r j hr hrj => by rw [getS_of_mem_eq hm17_14]; exact hMU14 r j hr hrj⟩


end HermiteSVP.Gen
