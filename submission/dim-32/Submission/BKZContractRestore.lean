import Submission.BKZInsertCompress
import Submission.BKZLayoutTransition
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 0

theorem getS_relocated {s sf : State} {src dst L : Nat}
    (h : ∀ i < L, rdW sf (dst+8*i) = rdW s (src+8*i)) :
    getS sf dst L = getS s src L := by
  have he : getU sf dst L = getU s src L := by
    unfold getU
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_range.mp hi)]
  unfold getS; rw [he]

/-- At return from dependent LLL, compress both arrays, restore the standard
layout, and reestablish the exact signed values that the next enumerator
uses. No machine instruction is abstracted away in this trace. -/
theorem run_bkz_contract_restore {regions : MemoryRegions} {k inL outL l : Nat}
    (lay : FPLayout regions k inL outL) (rect : RectLayout regions k inL outL)
    (hs : rect.sb = lay.sb) (hl : 1 ≤ l) (hlk : l ≤ k) (hk : k ≤ 32)
    {s : State} {B : Fin k → Fin k → Int} {MU : Nat → Nat → Int} {D : Nat → Int}
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2475))
    (hregs : RectRegs rect s) (hctrl : rect.ctrl2 = lay.ctrl2)
    (h3 : rect.ctrl3 = BitVec.ofNat 64 l) (h4 : rect.ctrl4 = BitVec.ofNat 64 k)
    (hlim : rect.sbEnd < 2^63)
    (hdst : BufOk regions lay.dBase (7*l) true)
    (hdsrc : BufOk regions rect.dBase (7*l) false)
    (hmst : BufOk regions lay.muBase (5*((l-1)*l/2)) true)
    (hmsrc : BufOk regions rect.muBase (5*((l-1)*l/2)) false)
    (htone : getS s (rect.slot 20) FP_L_W = 1)
    (hB : ∀ r c (hr : r < k) (hc : c < k), getS s (rect.bAddr r c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩)
    (hD : ∀ j < l, getS s (rect.dAddr j) FP_L_W = D j)
    (hMU : ∀ i j, i < l → j < i → getS s (rect.muAddr i j) FP_L_MU = MU i j) :
    ∃ sf : State, GuardedRunsLe regions s sf (29+42*l+30*((l-1)*l/2))
      (29+42*l+30*((l-1)*l/2)) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*2511) ∧ FPRegs lay sf ∧
      sf.getReg .x2 = rect.ctrl2 ∧
      getS sf (lay.slot 20) FP_L_W = 1 ∧
      (∀ r c (hr : r < k) (hc : c < k), getS sf (lay.bAddr r c) FP_L_B = B ⟨r,hr⟩ ⟨c,hc⟩) ∧
      (∀ j < l, getS sf (lay.dAddr j) FP_L_W = D j) ∧
      (∀ i j, i < l → j < i → getS sf (lay.muAddr i j) FP_L_MU = MU i j) ∧
      (∀ u < 2^64, (u < lay.dBase ∨ lay.dBase+56*l ≤ u) →
        (u < lay.muBase ∨ lay.muBase+40*((l-1)*l/2) ≤ u) → rdW sf u = rdW s u) := by
  obtain ⟨hb,hstr,ht,hd,hr,hrow,hm⟩ := rect_layout_offsets lay rect hs
  have hdf : rect.dBase+56*l < 2^63 := by
    simp only [RectLayout.sbEnd,RectLayout.muBase,RectLayout.muRowBase,RectLayout.rBase,FP_L_W] at hlim
    omega
  have hmf : rect.muBase+40*((l-1)*l/2) < 2^63 := by
    have hh := Nat.mul_le_mul (show l-1 ≤ k+1 by omega) hlk
    have hdiv := Nat.div_le_div_right (c := 2) (show (l-1)*l ≤ (k+1)*k by exact hh)
    simp only [RectLayout.sbEnd,FP_L_MU] at hlim
    omega
  have hsep : lay.dBase+56*l ≤ lay.muBase := by
    simp [FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase,FP_L_W]; omega
  obtain ⟨s1,r1,p1,wD,wMU,frame,g1⟩ := run_bkz_compress_arrays hl (by omega)
    (by omega : lay.dBase+lay.bStride+16+56*l < 2^63)
    (by omega : lay.muBase+lay.bStride+184+40*((l-1)*l/2) < 2^63) hsep
    hdst (by simpa [hd] using hdsrc) hmst (by simpa [hm] using hmsrc) hpc
    (by rw [hregs.hx4,h4,hregs.hx8])
    (by rw [hregs.hx23,hd]) (by rw [hregs.hx26,hm])
    (by rw [hregs.hx27,hstr]) (hregs.hx3.trans h3) (by simpa [FP_L_W] using hregs.hx18)
  have g1' : ∀ r, IsSReg r → s1.getReg r = s.getReg r := by
    intro r hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact g1 _ (by decide) (by decide) (by decide) (by decide)
  have hreg1 := RectRegs.of_sregs g1' hregs
  obtain ⟨sf,rf,pf,hregf,mf,gf⟩ := run_bkz_layout_contract lay rect hs p1 hreg1 hctrl
  refine ⟨sf,(r1.thenDo rf).mono (by omega) (by omega),pf,hregf,?_,?_,?_,?_,?_,?_⟩
  · rw [gf .x2 (Or.inl rfl),g1 .x2 (by decide) (by decide) (by decide) (by decide),hregs.hx2]
  · rw [getS_of_mem_eq mf]
    have hslot : rect.slot 20 = lay.slot 20 := by simp [RectLayout.slot,RectLayout.tb,FPLayout.slot,FPLayout.tb,hs]
    rw [← hslot,← htone]
    apply getS_congr
    intro j hj
    have hh : rect.slot 20+8*j < lay.dBase := by
      simp only [FP_L_W,RectLayout.slot,RectLayout.tb,FPLayout.dBase,FPLayout.btmpBase,FPLayout.bBase,FPLayout.tb,hs] at hj ⊢
      omega
    exact frame _ (by omega) (Or.inl hh) (Or.inl (by omega))
  · intro r c hr hc
    rw [getS_of_mem_eq mf,← hB r c hr hc]
    have he : rect.bAddr r c = lay.bAddr r c := by simp [RectLayout.bAddr,FPLayout.bAddr,hb,hstr]
    rw [he]
    apply getS_congr
    intro j hj
    have hh : lay.bAddr r c+8*j < lay.dBase := by
      have hh := Nat.mul_le_mul_right lay.bStride (show r+1 ≤ k by omega)
      rw [Nat.add_mul,one_mul] at hh
      simp only [FPLayout.bAddr,FPLayout.bStride,FPLayout.dBase,FPLayout.btmpBase,FP_L_B,FP_L_BTMP] at hj hh ⊢
      omega
    exact frame _ (by omega) (Or.inl hh) (Or.inl (by omega))
  · intro j hj
    rw [getS_of_mem_eq mf,← hD j hj]
    apply getS_relocated
    intro i hi
    have hw := wD (7*j+i) (by simp only [FP_L_W] at hi; omega)
    simp only [FPLayout.dAddr,RectLayout.dAddr,FP_L_W,hd] at *
    convert hw using 2 <;> ring
  · intro i j hi hj
    rw [getS_of_mem_eq mf,← hMU i j hi hj]
    apply getS_relocated
    intro t ht
    have hidx : lay.muTriIdx i j < (l-1)*l/2 := by
      unfold FPLayout.muTriIdx
      have h1 : i*(i-1)/2+i=(i+1)*i/2 := by
        have hprod : (i+1)*i=i*(i-1)+2*i := by cases i <;> simp <;> ring
        rw [hprod,Nat.add_mul_div_left _ _ (by decide)]
      have h2 := Nat.div_le_div_right (Nat.mul_le_mul (show i+1 ≤ l by omega) (show i ≤ l-1 by omega)) (c := 2)
      rw [Nat.mul_comm l (l-1)] at h2
      omega
    have hw := wMU (5*lay.muTriIdx i j+t) (by simp only [FP_L_MU] at ht; omega)
    simp only [FPLayout.muAddr,RectLayout.muAddr,FP_L_MU,hm,RectLayout.muTriIdx,FPLayout.muTriIdx] at *
    convert hw using 2 <;> ring
  · intro u hu h1 h2
    rw [rdW_of_mem_eq mf,frame u hu h1 h2]

#print axioms run_bkz_contract_restore
end HermiteSVP.Gen
