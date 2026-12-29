import Submission.BKZRectChol
import Submission.BKZDependentFits
import Submission.BKZDependentRank
import Submission.BKZWideParams

namespace HermiteSVP.Gen
open scoped BigOperators
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option maxHeartbeats 0

theorem rectGram_eq_pad {k : Nat} (B : Fin (k+1) → Fin k → Int) :
    rectGramMat B = gramMat (padRows B) := by
  ext i j
  exact (padRows_gram B i j).symm

theorem rectCholR_eq_pad {k : Nat} (B : Fin (k+1) → Fin k → Int)
    (MU : Nat → Nat → Int) (D : Nat → Int) (i P : Nat) (hi : i < k+1)
    (j : Nat) (hj : j ≤ i) :
    rectCholR B MU D i P hi j = fpCholR (padRows B) MU D i P hi j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rw [rectCholR_eq B MU D i P hi hj, fpCholR_eq (padRows B) MU D i P hi hj,
      rectGram_eq_pad B]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    have hlt : l < j := Finset.mem_range.mp hl
    have hh := ih l hlt (by omega)
    simp only [rectCholMU, fpCholMU, hh]

theorem rectCholMU_eq_pad {k : Nat} (B : Fin (k+1) → Fin k → Int)
    (MU : Nat → Nat → Int) (D : Nat → Int) (i P : Nat) (hi : i < k+1)
    (j : Nat) (hj : j ≤ i) :
    rectCholMU B MU D i P hi j = fpCholMU (padRows B) MU D i P hi j := by
  simp only [rectCholMU,fpCholMU,rectCholR_eq_pad B MU D i P hi j hj]

/-- Full actual rectangular Cholesky execution with the overflow
preconditions discharged from the dependent prefix invariant. The
mode-1 call requires the current row to have been size reduced. -/
theorem run_rect_chol_cert {regions : MemoryRegions} {k inL outL : Nat}
    (lay : RectLayout regions k inL outL) (p : FPParams)
    (B : Fin (k+1) → Fin k → Int) (MU : Nat → Nat → Int) (D : Nat → Int)
    {s : State} {i mode ret : Nat} (hi : i < k+1) (hmode : mode = 0 ∨ mode = 1)
    (hret : 4096 + 4 * ret < 2 ^ 64)
    (inv : DepCholeskyInv (padRows B) MU D i FP_P p.alpha)
    (hrows : ∀ r (hr : r < k+1), rowSqQ (padRows B) r hr ≤ p.S1^2)
    (hred : mode = 1 → ∀ l (hl : l < i), |gsMuQ (padRows B) i l hi (by omega)| ≤ 501/1000)
    (hpc : s.pc = BitVec.ofNat 64 (4096 + 4 * lbl_fp_chol_row))
    (hra : s.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * ret))
    (hregs : RectRegs lay s)
    (h64 : rdW s (lay.sb + 64) = BitVec.ofNat 64 i)
    (h88 : rdW s (lay.sb + 88) = BitVec.ofNat 64 mode)
    (hB_mem : ∀ r c (hr : r < k+1) (hc : c < k), getS s (lay.bAddr r c) FP_L_B = B ⟨r, hr⟩ ⟨c, hc⟩)
    (hD_mem : ∀ a < i, getS s (lay.dAddr a) FP_L_W = D a)
    (hMU_mem : ∀ a b, a < i → b < a → getS s (lay.muAddr a b) FP_L_MU = MU a b) :
    ∃ sf : State, GuardedRunsLe regions s sf (cyRectChol k) (cyRectChol k) ∧
      sf.pc = BitVec.ofNat 64 (4096 + 4 * ret) ∧
      RectRegs lay sf ∧
      MemExcept s sf (RectCholMod lay) ∧
      (∀ t < i + mode, getS sf (lay.rAddr t) FP_L_W = fpCholR (padRows B) MU D i FP_P hi t) ∧
      (∀ t < i, getS sf (lay.muRowAddr t) FP_L_W = fpCholMU (padRows B) MU D i FP_P hi t) := by
  have hb : ∀ (r : Fin (k+1)) (c : Fin k), |B r c| ≤ (p.S1_nat : Int) := by
    intro r c
    have hh := p.entry_abs_le hrows r c.castSucc
    simpa [padRows, c.isLt] using hh
  have hpos : (0 : Int) ≤ p.S1_nat := by positivity
  have hsum := p.gram_sum_fit_k lay.hkN
  have hgram := p.gram_shift_fit_k lay.hkN
  have hrf : ∀ j ≤ i, rectCholR B MU D i FP_P hi j = fpCholR (padRows B) MU D i FP_P hi j :=
    rectCholR_eq_pad B MU D i FP_P hi
  have hmf : ∀ j ≤ i, rectCholMU B MU D i FP_P hi j = fpCholMU (padRows B) MU D i FP_P hi j :=
    rectCholMU_eq_pad B MU D i FP_P hi
  have hfit : (∀ j < i, 0 < D j) ∧
    (∀ j (hj : j < i + mode) (l : Nat), l ≤ j →
      let v := gramMat (padRows B) ⟨i, hi⟩ ⟨j, by rcases hmode with rfl|rfl <;> omega⟩ * (2 : Int) ^ FP_P -
        ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU (padRows B) MU D i FP_P hi t) *
            fpCholR (padRows B) MU D i FP_P hi t) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ v ∧ v < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i + mode, ∀ l < j,
      let q := ((if j < i then MU j l else fpCholMU (padRows B) MU D i FP_P hi l) *
        fpCholR (padRows B) MU D i FP_P hi l) / ((2 : Int) ^ FP_P);
      -(2 ^ (64 * FP_L_W - 1) : Int) ≤ q ∧ q < 2 ^ (64 * FP_L_W - 1)) ∧
    (∀ j < i, -(2 ^ (64 * (2 * FP_L_W) - 1) : Int) + 1 < fpCholR (padRows B) MU D i FP_P hi j * (2 : Int) ^ FP_P) ∧
    (∀ j < i, -(2 ^ (64 * FP_L_W - 1) : Int) ≤ fpCholMU (padRows B) MU D i FP_P hi j ∧
        fpCholMU (padRows B) MU D i FP_P hi j < 2 ^ (64 * FP_L_W - 1)) := by
    rcases hmode with rfl | rfl
    · have h := p.dep_chol_unred_fits lay.hkRows hi inv hrows
      simpa only [Nat.add_zero] using ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
    · have h := p.dep_chol_red_fits lay.hkRows hi inv hrows (hred rfl)
      exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩
  have hm1 : mode ≤ 1 := by rcases hmode with rfl|rfl <;> omega
  obtain ⟨sf,hr,hpcf,hregf,hmemf,hR,hMU⟩ := run_rect_chol_row lay B MU D hi hmode hret
    hpos hb hsum hgram hfit.1
    (fun j hj l hl => by
      have hh := hfit.2.1 j hj l hl
      dsimp only at hh ⊢
      rw [rectGram_eq_pad B]
      have heq : ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else rectCholMU B MU D i FP_P hi t)*rectCholR B MU D i FP_P hi t)/(2:Int)^FP_P =
          ∑ t ∈ Finset.range l,
          ((if j < i then MU j t else fpCholMU (padRows B) MU D i FP_P hi t)*fpCholR (padRows B) MU D i FP_P hi t)/(2:Int)^FP_P := by
        apply Finset.sum_congr rfl
        intro t ht
        have hti : t ≤ i := by have := Finset.mem_range.mp ht; omega
        rw [hrf t hti,hmf t hti]
      rw [heq]; exact hh)
    (fun j hj l hl => by
      dsimp only
      rw [hrf l (by omega),hmf l (by omega)]
      exact hfit.2.2.1 j hj l hl)
    (fun j hj => by rw [hrf j (by omega)]; exact hfit.2.2.2.1 j hj)
    (fun j hj => by rw [hmf j (by omega)]; exact hfit.2.2.2.2 j hj)
    hpc hra hregs h64 h88 hB_mem hD_mem hMU_mem
  refine ⟨sf,hr,hpcf,hregf,hmemf,?_,?_⟩
  · intro j hj
    rw [hR j hj,hrf j (by omega)]
  · intro j hj
    rw [hMU j hj,hmf j (by omega)]

#print axioms rectCholR_eq_pad
#print axioms run_rect_chol_cert
end HermiteSVP.Gen
