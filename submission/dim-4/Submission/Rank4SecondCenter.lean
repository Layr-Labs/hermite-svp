import Submission.Rank4CandidateMath
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192
set_option exponentiation.threshold 512

/-- The actual second projected coordinate call, including updating the
    residual inner products for the chosen q3, exact cofactor arithmetic,
    loading the saved two-dimensional Gram determinant, and rounding. -/
theorem cvp3_second_center {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 546) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base)
    (hx : Fits64 (adjX s base)) (hy : Fits64 (adjY s base))
    (hd : 0 < secondDen s base) (hdFit : secondDen s base < (2^128 : Nat))
    (hden : workWide s base 240 = BitVec.ofInt 128 (secondDen s base))
    (hnFit : -(2:Int)^127 ≤ secondNum s base ∧ secondNum s base < (2:Int)^127)
    (ratio : |secondNum s base| ≤ 8388608*secondDen s base) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 177 ∧ cycles ≤ 188 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 579 ∧
      100*|secondNum s base-(t.getReg .x31).toInt*secondDen s base| ≤ 51*secondDen s base ∧
      (∀ j : Int, 4*(secondNum s base-secondDen s base*j)^2 ≤ 5*(secondDen s base)^2 →
        |j-(t.getReg .x31).toInt|≤1) ∧
      workWord t base 352 = W64 (adjX s base) ∧ workWord t base 360 = W64 (adjY s base) ∧
      workWord t base 368 = W64 (adjNorm s base) ∧
      RFrame s t [.x1,.x6,.x14,.x17,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27,.x28,.x29,.x30,.x31] ∧
      MFrame s t base [352,360,368] := by
  obtain ⟨u,r0,p0,ra,rg,rx,ry,mx,my,mn,rf0,mf0⟩ := q3_adjust_int hpc hb safe
  have bu := (rf0 .x15 (by decide)).trans hb
  obtain ⟨v,r1,p1,acc,rf1,mf1⟩ := subprod_mod_568 (regions := regions) p0
  have bv := (rf1 .x15 (by decide)).trans bu
  have hn : accWord v = BitVec.ofInt 128 (secondNum s base) := by
    rw [acc]
    unfold reg128 secondNum
    rw [ra,rg,rx,ry]
    simp only [BitVec.signExtend,toInt_W64 hx,toInt_W64 hy,← BitVec.ofInt_mul,← ofInt_sub128]
  obtain ⟨w,r2,p2,dl,dh,rf2,mf2⟩ := load_pair (regions := regions) (base := base) (idx := 576) (off := 240)
    (by decide) p1 bv safe (by decide) (by decide) rfl rfl
  have hN : accWord w = BitVec.ofInt 128 (secondNum s base) := by
    unfold accWord at *
    rw [rf2 .x28 (by decide) (by decide),rf2 .x27 (by decide) (by decide)]
    exact hn
  have hD : denWord w = BitVec.ofInt 128 (secondDen s base) := by
    unfold denWord
    rw [dl,dh]
    change workWide v base 240 = _
    unfold workWide workWord
    rw [mf1,mf1]
    change workWide u base 240 = _
    unfold workWide
    rw [mf0.read_small (off := 248) (by decide) (by decide) (by decide),
      mf0.read_small (off := 240) (by decide) (by decide) (by decide)]
    exact hden
  let z := (w.setReg .x1 (pcAt 579)).setPC (pcAt 728)
  have r3 : GuardedRuns regions w z 1 1 :=
    step_jal (s := w) (idx := 578) (rd := .x1) (off := 600) (target := pcAt 728) (by decide) p2 rfl (by decide)
  have sp := reg_write_spec (s := w) (rd := .x1) (v := pcAt 579) (p := pcAt 728) (by decide)
  have sn : signedNumerator z = secondNum s base := by
    rw [signed_accWord]
    unfold accWord
    rw [sp.2.2.1 .x28 (by decide),sp.2.2.1 .x27 (by decide)]
    change (accWord w).toInt = _
    rw [hN]
    exact BitVec.toInt_ofInt_eq_self (by decide) hnFit.1 hnFit.2
  have sd : (den128 z : Int) = secondDen s base := by
    rw [← denWord_toNat]
    unfold denWord
    rw [sp.2.2.1 .x30 (by decide),sp.2.2.1 .x29 (by decide)]
    change ((denWord w).toNat : Int) = _
    rw [hD,BitVec.toNat_ofInt,Int.emod_eq_of_lt hd.le hdFit]
    exact Int.toNat_of_nonneg hd.le
  have hpos : 0 < den128 z := by omega
  have hr : magnitude128 z ≤ 8388608*den128 z := by
    have he : (magnitude128 z : Int) ≤ 8388608*(den128 z : Int) := by rw [← abs_magnitude,sn,sd]; exact ratio
    exact_mod_cast he
  obtain ⟨t,steps,cycles,hs,hc,r4,p4,err,rf4,mf4⟩ := round128_error_spec (regions := regions) z (retIdx := 579)
    (by decide) rfl sp.2.1 hpos hr
  rw [sn,sd] at err
  have mf : ∀ a, t.getMem a = u.getMem a := fun a => (mf4 a).trans ((sp.2.2.2 a).trans ((mf2 a).trans (mf1 a)))
  refine ⟨t,33+steps,41+cycles,by omega,by omega,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,p4,err,?_,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact HermiteSVP.Rank4Cycles.projected_center_three hd (by simpa [mul_comm] using err) hj
  · unfold workWord at *; rw [mf,mx]
  · unfold workWord at *; rw [mf,my]
  · unfold workWord at *; rw [mf,mn]
  · intro r hr
    have h0 : r ∉ ([.x14,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x27] : List Reg) := by simp at hr ⊢; tauto
    have h1 : r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) := by simp at hr ⊢; tauto
    have h4 : r ∉ ([.x6,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) := by simp at hr ⊢; tauto
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h1' : r ≠ .x1 := by intro h; apply hr; simp [h]
    exact (rf4 r h4).trans ((sp.2.2.1 r h1').trans ((rf2 r h29 h30).trans ((rf1 r h1).trans (rf0 r h0))))
  · intro a ha; rw [mf,mf0 a ha]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_second_center
