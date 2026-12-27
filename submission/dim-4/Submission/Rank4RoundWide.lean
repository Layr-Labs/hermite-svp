import Submission.Rank4RoundBlocks

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

theorem tdiv_bounds_wide {num den : Int}
    (hnum : -(2 : Int) ^ 63 ≤ num ∧ num < 2 ^ 63)
    (hden : 0 < den ∧ den < 2 ^ 63) :
    -(2 : Int) ^ 63 ≤ num.tdiv den ∧ num.tdiv den < 2 ^ 63 := by
  by_cases h0 : 0 ≤ num
  · rw [Int.tdiv_eq_ediv_of_nonneg h0]
    have h1 : 0 ≤ num / den := Int.ediv_nonneg h0 hden.1.le
    have h2 : num / den ≤ num := Int.ediv_le_self den h0
    omega
  · have hlt : num < 0 := not_le.mp h0
    have hneg : num.tdiv den = -((-num) / den) := by
      have h1 : (-num).tdiv den = (-num) / den := Int.tdiv_eq_ediv_of_nonneg (by omega)
      have h2 : (-num).tdiv den = -(num.tdiv den) := Int.neg_tdiv num den
      omega
    rw [hneg]
    have h1 : 0 ≤ (-num) / den := Int.ediv_nonneg (by omega) hden.1.le
    have h2 : (-num) / den ≤ -num := Int.ediv_le_self den (by omega)
    omega

theorem W64_rv64_div_wide {num den : Int}
    (hnum : -(2 : Int) ^ 63 ≤ num ∧ num < 2 ^ 63)
    (hden : 0 < den ∧ den < 2 ^ 63) :
    rv64_div (W64 num) (W64 den) = W64 (num.tdiv den) := by
  unfold rv64_div
  have hne : (W64 den == 0#64) = false := by
    rw [← W64_zero, W64_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩]
    simp [show den ≠ 0 by omega]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_toInt_eq
  have hnumF : Fits64 num := ⟨by omega, by omega⟩
  have hdenF : Fits64 den := ⟨by omega, by omega⟩
  have hqb := tdiv_bounds_wide hnum hden
  have hqF : Fits64 (num.tdiv den) := ⟨by omega, by omega⟩
  rw [BitVec.toInt_sdiv, toInt_W64 hnumF, toInt_W64 hdenF, toInt_W64 hqF]
  rw [Int.bmod_eq_of_le (by omega) (by omega)]


/-- All instructions of the 64-bit nearest-integer quotient subroutine,
    including signs and ties, on the actual rank-four binary. -/
theorem round64_wide_spec {regions : MemoryRegions} {s : State} {g d : Int} {retIdx : Nat}
    (hret : retIdx < 755) (hpc : s.pc = Rank4Research.pcAt 149)
    (hra : s.getReg .x1 = Rank4Research.pcAt retIdx)
    (hg : s.getReg .x28 = W64 g) (hd : s.getReg .x27 = W64 d)
    (hgFit : -(2 : Int)^63 ≤ g ∧ g < 2^63)
    (hdFit : 0 < d ∧ d < 2^63)
    (hbFit : |g| + (d-1)/2 < (2 : Int)^63) :
    ∃ t : State, ∃ steps cycles : Nat,
      Rank4Research.GuardedRuns regions s t steps cycles ∧ steps ≤ 7 ∧ cycles ≤ 10 ∧
      t.pc = Rank4Research.pcAt retIdx ∧ t.getReg .x31 = W64 (roundTZ g d) ∧
      (∀ r : Reg, r ≠ .x30 → r ≠ .x31 → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  have hu := le_abs_self g
  have hl := neg_abs_le g
  have hbnon : 0 ≤ (d-1)/2 := by omega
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
      exact W64_rv64_div_wide ⟨by omega,by omega⟩ ⟨hdFit.1,by omega⟩
    · intro r hr30 hr31
      exact frame r (by simp [hr30,hr31])
  · have hc : (s.getReg .x28).slt 0#64 = false := by simp [cmp,hn]
    obtain ⟨t,run,pc,_,out,frame,mem⟩ := round64_nonneg (regions := regions) hret hra hpc hc
    refine ⟨t,6,9,run,by decide,by decide,pc,?_,?_,mem⟩
    · have hb : (W64 d + signExtend12 (-1 : BitVec 12)) >>> (1 : BitVec 6).toNat = W64 ((d-1)/2) := by simpa [hd] using bias
      rw [out,hg,hd,hb,W64_add]
      unfold roundTZ
      rw [if_pos (by omega : 0 ≤ g)]
      exact W64_rv64_div_wide ⟨by omega,by omega⟩ ⟨hdFit.1,by omega⟩
    · intro r hr30 hr31
      exact frame r (by simp [hr30,hr31])

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.round64_wide_spec
