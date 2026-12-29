import Submission.BKZRectBeforeLoop
import Submission.BKZRectEntry
import Submission.BKZRectFirstPivot
namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

theorem not_rectLoopMod_ra {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) : ¬ RectLoopMod lay (lay.sb+0) := by
  rintro ⟨i,hi,h⟩
  simp only [RectIterationMod, RectPreZeroMod, RectLovMod, RectLLPLoopMod,
    RectCholMod, RectCholLoopMod, RectGramMod, RectGramLoopMod, RectSRMod, RectSRBodyMod,
    MulsHdr,SdivHdr,InRange,RectLayout.slot,RectLayout.rBase,RectLayout.dBase,
    RectLayout.btmpBase,RectLayout.bBase,RectLayout.tb,RectLayout.muBase,RectLayout.muRowBase,
    RectLayout.sbEnd] at h
  omega

def cyRectRoutine (k : Nat) : Nat := cyFPGram k+100+cyRectBefore k (2*depFuelBound+k)+2

/-- Complete actual enlarged, dependent-prefix LLL subroutine, from entry
to the restored caller address, including exactly one zero-row removal. -/
theorem run_rect_lll_routine {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (hk : k ≤ 32) (B0 : Fin (k+1) → Fin k → Int)
    {s : State} {ret n : Nat} (hret : 4096+4*ret < 2^64) (hn : n ≤ k+1)
    (hlim : lay.btmpBase < 2^63)
    (hnreg : lay.ctrl3 = BitVec.ofNat 64 n) (hmreg : lay.ctrl4 = BitVec.ofNat 64 (k+1))
    (hrow : ∃ c : Fin k, B0 ⟨0,by omega⟩ c ≠ 0)
    (hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B0) r hr ≤ fpParamsBKZ.S1^2)
    (hgs : ∀ r (hr : r < k+1), gsSqQ (padRows B0) r hr ≤ fpParamsBKZ.M_sq_0)
    (hrank : k ≤ Module.finrank ℚ (depPrefixSpan (padRows B0) (k+1)))
    (hzero : bD (gramMat (padRows B0)) n = 0)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*1981))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096+4*ret)) (hregs : RectRegs lay s)
    (htone : getS s (lay.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B0 ⟨r,hr⟩ ⟨c,hc⟩) :
    ∃ (sf : State) (C : Fin (k+1) → Fin (k+1) → Int) (MU : Nat → Nat → Int) (D : Nat → Int),
      GuardedRunsLe regions s sf (cyRectRoutine k) (cyRectRoutine k) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*ret) ∧ RectLoopInv (RectAfterLayout lay n) sf C MU D (n-1) ∧
      MemExcept s sf (fun a => RectEntryMod lay a ∨ RectLoopMod lay a) ∧
      SameRowLat C (padRows B0) ∧ SameRowLat (cutRows C k) (padRows B0) ∧
      (∀ t (ht : t < k), n-1 ≤ t → gsSqQ C t (by omega) = gsSqQ (padRows B0) (t+1) (by omega)) ∧
      (∀ t (ht : t < k), n-1 ≤ t → C ⟨t,by omega⟩ = (padRows B0) ⟨t+1,by omega⟩) ∧
      (∀ t, compressedPrefix C t ≤ compressedPrefix (padRows B0) t) ∧
      (∀ t, t ≤ k → bD (gramMat (padRows B0)) (t+1) = 0 →
        ∃ A : Fin (k+1) → Fin (k+1) → Int, SameRowLat (cutRows A t) (cutRows (padRows B0) (t+1)) ∧ bD (gramMat C) t ≤ bD (gramMat A) t) := by
  obtain ⟨s1,r1,hpc1,hreg1,hmem1,hra1,hidx,hd,htone1,hB1⟩ :=
    run_rect_lll_entry lay fpParamsBKZ B0 hret hrows hpc hra hregs htone hB
  have inv1 : RectLoopInv lay s1 (padRows B0) (fun _ _ => 0)
      (fun _ => rectGramMat B0 ⟨0,by omega⟩ ⟨0,by omega⟩ * (2 : Int)^FP_P) 1 := by
    refine ⟨?_,dep_first_pivot fpParamsBKZ B0 lay.hkRows hrow,hrows,hgs,hreg1,hidx,htone1,?_,?_,?_⟩
    · congr 1; funext r c; simp [padRows,c.isLt]
    · intro r c hr hc; simpa [padRows,hc] using hB1 r c hr hc
    · intro a ha; have : a=0 := by omega
      subst a; exact hd
    · intro a b ha hb; omega
  have hn1 : 1 ≤ n := by
    by_contra he
    have hn0 : n = 0 := by omega
    subst n
    have hp := dep_bD_pos (padRows B0) (m:=0) (by omega) (by intro l hl; omega)
    omega
  have hfuel := rectFuel_le (padRows B0) hk hgs
  obtain ⟨s2,C,MU,D,r2,hpc2,inv2,hmem2,hlat,hcut,hsuffix,hTail,hpref,hext⟩ :=
    run_rect_before_loop lay hk n hn hlim hnreg hmreg (2*depFuelBound+k) s1 (padRows B0) _ _ 1
      le_rfl hn1 inv1 hpc1 hrank hzero (by omega)
  have hra2 : rdW s2 (lay.sb+0) = BitVec.ofNat 64 (4096+4*ret) :=
    (hmem2 _ (by have := lay.sb_lt_pow64; omega) (not_rectLoopMod_ra lay)).trans hra1
  obtain ⟨sf,rf,hpcf,hregf,hmemf⟩ := run_rect_lll_return (RectAfterLayout lay n) hret hpc2 inv2.regs hra2
  have invf : RectLoopInv (RectAfterLayout lay n) sf C MU D (n-1) :=
    ⟨inv2.pad,inv2.chol,inv2.rows,inv2.gs,hregf,by rw [rdW_of_mem_eq hmemf]; exact inv2.idx,
     by rw [getS_of_mem_eq hmemf]; exact inv2.tone,
     fun r c hr hc => by rw [getS_of_mem_eq hmemf]; exact inv2.bmem r c hr hc,
     fun a ha => by rw [getS_of_mem_eq hmemf]; exact inv2.dmem a ha,
     fun a b ha hb => by rw [getS_of_mem_eq hmemf]; exact inv2.mumem a b ha hb⟩
  exact ⟨sf,C,MU,D, (r1.thenDo r2).thenDo rf,hpcf,invf,
    ((hmem1.mono fun _ h => Or.inl h).trans (hmem2.mono fun _ h => Or.inr h)).trans (MemExcept.of_mem_eq hmemf _),
    hlat,hcut,hsuffix,hTail,hpref,hext⟩

#print axioms run_rect_lll_routine
end HermiteSVP.Gen
