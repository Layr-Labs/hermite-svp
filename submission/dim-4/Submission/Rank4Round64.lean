import Submission.Rank4RoundBlocks

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- All instructions of the 64-bit nearest-integer quotient subroutine,
    including signs and ties, on the actual rank-four binary. -/
theorem round64_spec {regions : MemoryRegions} {s : State} {g d : Int} {retIdx : Nat}
    (hret : retIdx < 755) (hpc : s.pc = Rank4Research.pcAt 149)
    (hra : s.getReg .x1 = Rank4Research.pcAt retIdx)
    (hg : s.getReg .x28 = W64 g) (hd : s.getReg .x27 = W64 d)
    (hgFit : -(2 : Int)^60 ≤ g ∧ g < 2^60)
    (hdFit : 0 < d ∧ d < 2^60) :
    ∃ t : State, ∃ steps cycles : Nat,
      Rank4Research.GuardedRuns regions s t steps cycles ∧ steps ≤ 7 ∧ cycles ≤ 10 ∧
      t.pc = Rank4Research.pcAt retIdx ∧ t.getReg .x31 = W64 (roundTZ g d) ∧
      (∀ r : Reg, r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have cmp : (s.getReg .x28).slt 0#64 = decide (g < 0) := by
    rw [hg, ← W64_zero]
    exact W64_slt_iff ⟨by omega,by omega⟩ ⟨by decide,by decide⟩
  have bias : (s.getReg .x27 + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat = W64 ((d-1)/2) := by
    rw [hd,W64_signExtend12_neg1,W64_add]
    rw [show d + -1 = d-1 by ring]
    exact W64_srli_1 (by omega) (by omega)
  by_cases hn : g < 0
  · have hc : (s.getReg .x28).slt 0#64 = true := by simp [cmp,hn]
    obtain ⟨t,run,pc,_,out,frame,mem⟩ := round64_neg (regions := regions) hret hra hpc hc
    refine ⟨t,7,10,run,by decide,by decide,pc,?_,?_,mem⟩
    · change t.getReg .x31 = _
      rw [out,hg,hd]
      have hb : (W64 d + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat = W64 ((d-1)/2) := by simpa [hd] using bias
      rw [hb]
      simp only [BitVec.zero_sub,W64_neg,W64_add]
      unfold roundTZ
      rw [if_neg (by omega : ¬0 ≤ g)]
      rw [show g + -((d-1)/2) = g-(d-1)/2 by ring]
      exact W64_rv64_div ⟨by omega,by omega⟩ ⟨hdFit.1,by omega⟩
    · intro r hr30 hr31
      exact frame r (by simp [hr30,hr31])
  · have hc : (s.getReg .x28).slt 0#64 = false := by simp [cmp,hn]
    obtain ⟨t,run,pc,_,out,frame,mem⟩ := round64_nonneg (regions := regions) hret hra hpc hc
    refine ⟨t,6,9,run,by decide,by decide,pc,?_,?_,mem⟩
    · have hb : (W64 d + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat = W64 ((d-1)/2) := by simpa [hd] using bias
      rw [out,hg,hd,hb,W64_add]
      unfold roundTZ
      rw [if_pos (by omega : 0 ≤ g)]
      exact W64_rv64_div ⟨by omega,by omega⟩ ⟨hdFit.1,by omega⟩
    · intro r hr30 hr31
      exact frame r (by simp [hr30,hr31])

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.round64_spec
