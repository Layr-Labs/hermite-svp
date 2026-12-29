import Submission.BKZDriverInvariant
namespace HermiteSVP.Gen
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
open HermiteSVP.FP
set_option autoImplicit false
set_option maxHeartbeats 0

def bkzOracleMod {regions : MemoryRegions} {k inL outL : Nat}
    (lay : EnumLayout regions k inL outL) (u : Nat) : Prop :=
  EnumAllMod lay u ∨ InRange u (lay.tb+784) (lay.tb+896)

theorem BKZLayout.not_oracleMod_ctrl {regions : MemoryRegions} {k inL outL : Nat}
    (L : BKZLayout regions k inL outL) (u : Nat) (hu : L.ctrl≤u) :
    ¬ bkzOracleMod L.elay u := by
  have he := L.enumEnd_lt_ctrl
  have ht := L.slot_end_lt_ctrl
  unfold bkzOracleMod EnumAllMod EnumScratchMod InRange
  simp only [FPLayout.slot,FPLayout.tb,FP_L_W] at ht ⊢
  omega

theorem BKZLayout.not_oracleMod_core {regions : MemoryRegions} {k inL outL : Nat}
    (L : BKZLayout regions k inL outL) (u : Nat)
    (hu : u=L.elay.sb+104 ∨ u=L.elay.sb+120 ∨ L.elay.slot 20≤u ∧ u<L.elay.toFPLayout.sbEnd) :
    ¬bkzOracleMod L.elay u := by
  have he := L.elay.toFPLayout.sbEnd_eq
  simp only [bkzOracleMod,EnumAllMod,EnumScratchMod,InRange,EnumLayout.eb,FPLayout.slot,FPLayout.tb,FP_L_W] at *
  omega

/-- Connect the exact enumeration return to the machine's multiplication
and signed comparison threshold. In particular the threshold fits in the
seven limbs of the two work slots (not merely the wider division area). -/
theorem run_bkz_oracle_threshold {regions : MemoryRegions} {k inL outL l a b : Nat}
    (L : BKZLayout regions k inL outL) {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {s : State}
    (hab : a+2≤b) (hbl : b≤l)
    (hdata : BKZData L.elay s B MU D l)
    (hpc : s.pc = BitVec.ofNat 64 (4096+4*2400))
    (h10 : s.getReg .x10 = BitVec.ofNat 64 a)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 b)
    (ha : rdW s (L.ctrl+24) = BitVec.ofNat 64 a) :
    ∃ sf : State, ∃ x : Nat → Int,
      GuardedRunsLe regions s sf (323+cyEnBlock aBound32 (b-a)) (323+cyEnBlock aBound32 (b-a)) ∧
      sf.pc = BitVec.ofNat 64 (4096+4*(if 1000*fpRho FP_P MU D a (b-a) x < 999*D a then 2420 else 2511)) ∧
      BKZData L.elay sf B MU D l ∧
      MemExcept s sf (bkzOracleMod L.elay) ∧
      rdW sf (L.elay.sb+240) = BitVec.ofNat 64 L.elay.eb ∧
      rdW sf (L.elay.eb+72) = BitVec.ofNat 64 L.elay.bestXBase ∧
      (∀ j<b-a, rdW sf (L.elay.bestXAddr j) = BitVec.ofInt 64 (x j)) ∧
      (∃ j<b-a, x j ≠ 0) ∧
      fpRho FP_P MU D a (b-a) x < fpRem0 (D a) ∧
      (∀ y : Nat → Int, (∃ j<b-a, y j ≠ 0) → fpRho FP_P MU D a (b-a) x ≤ fpRho FP_P MU D a (b-a) y) := by
  have hl := hdata.chol.hi
  obtain ⟨s1,x,r1,p1,reg1,mem1,ptr1,hx,hnz,hbest,hbestle,hmin⟩ :=
    run_bkz_block_oracle L.elay L.hk hab hbl hdata.chol hdata.gs hpc hdata.regs h10 h11 hdata.tone
      (fun j hj => hdata.dmem _ (by omega)) (fun i j hi hj => hdata.mumem _ _ (by omega) (by omega))
  have data1 := hdata.of_enum_frame reg1 mem1
  have hq : 1≤b-a := by omega
  obtain ⟨hpos,hup,_,_,_,_⟩ := inv_D_bounds_block (a := a) (q := b-a) hq (by have := L.hk; omega)
    (by omega) hdata.chol hdata.gs
  have hDpos : 0<D a := by simpa using hpos 0 (by omega)
  have hDlt : D a < (2:Int)^310 := by exact_mod_cast (show (D a:ℚ)<(2:ℚ)^310 from by simpa using hup 0 (by omega))
  let R := fpRho FP_P MU D a (b-a) x
  have hRnn : 0≤R := fpTailRho_nonneg (fun j _ hj => hpos j hj) x
  have hRle : R≤D a := by dsimp [R]; rwa [hbest] at hbestle
  have hfitR : 1000*R.toNat < 2^447 := by
    have hRlt : R < (2:Int)^310 := hRle.trans_lt hDlt
    omega
  have hfitD : 999*(D a).toNat < 2^447 := by omega
  have hctrl := L.ctrl_lt
  have hslot := L.slot_end_lt_ctrl
  have hleft : L.elay.tb+896 ≤ L.elay.slot 20 := by norm_num [FPLayout.slot,FP_L_W]
  have hbase : L.elay.slot 20 ≤ L.elay.dBase := by
    simp [FPLayout.slot,FPLayout.dBase,FPLayout.btmpBase,FPLayout.bBase]
    omega
  have heb : L.elay.dBase ≤ L.elay.eb := by simp [EnumLayout.eb,FPLayout.sbEnd,FPLayout.muBase,FPLayout.muRowBase,FPLayout.rBase]; omega
  have hbs : L.elay.bestRemAddr = L.elay.eb+3000 := by
    norm_num [EnumLayout.bestRemAddr,EnumLayout.remBase,EnumLayout.nzBase,EnumLayout.hiBase,EnumLayout.bestXBase,EnumLayout.xBase,FP_MAX_Q,FP_L_W]
  have hdaddr : L.elay.dAddr a = L.elay.dBase+a*56 := by simp [FPLayout.dAddr,FP_L_W]
  have hctrl3 : BufOk regions (L.ctrl+24) 1 false := (L.ctrl_ok (i:=3) (by decide)).toRead
  have hhead : BufOk regions (L.elay.sb+240) 1 false := (L.elay.toFPLayout.hdr_ok.sub (off:=30) (n:=1) (by decide)).toRead
  have ha1 : rdW s1 (L.ctrl+24) = BitVec.ofNat 64 a := by
    rw [mem1 _ (by omega) (fun h => L.not_oracleMod_ctrl _ (by omega) (Or.inl h)),ha]
  obtain ⟨sf,rf,pf,mf,gf⟩ := run_bkz_threshold (regions:=regions) (s:=s1)
    (R:=R.toNat) (D:=(D a).toNat) (ctrl:=L.ctrl) (tb:=L.elay.tb) (sb:=L.elay.sb)
    (eb:=L.elay.eb) (db:=L.elay.dBase) (a:=a)
    p1 (reg1.hx2.trans L.hctrl) reg1.hx9 reg1.hx18 reg1.hx21 reg1.hx22 reg1.hx23
    (by simpa [FPLayout.slot,FP_L_W] using L.elay.toFPLayout.slot_ok (idx:=14) (w:=1) (by decide))
    (by simpa [FPLayout.slot,FP_L_W] using L.elay.toFPLayout.slot_ok (idx:=15) (w:=1) (by decide))
    (by rw [← hbs]; exact L.elay.bestRem_ok.toRead)
    (by rw [← hdaddr]; exact (L.elay.toFPLayout.dAddr_ok (by omega : a<k)).toRead)
    hhead hctrl3 ptr1.heb ha1
    (by rw [← hbs]; exact bkz_getU_eq_of_nonneg hbest hRnn)
    (by rw [← hdaddr]; exact bkz_getU_eq_of_nonneg (data1.dmem a (by omega)) hDpos.le)
    hfitR hfitD (by omega) (by omega) (by omega)
  have hregf := FPRegs.of_sregs (fun r hr => gf r (Or.inl hr)) reg1
  have hdataf := data1.of_threshold_frame hregf mf
  have heq : 1000*R.toNat < 999*(D a).toNat ↔ 1000*R < 999*D a := by omega
  have hm : MemExcept s sf (bkzOracleMod L.elay) := by
    intro u hu hnot
    rw [mf _ hu (by have hh : ¬ InRange u (L.elay.tb+784) (L.elay.tb+896) := fun h => hnot (Or.inr h); unfold InRange at hh; omega),
        mem1 _ hu (fun h => hnot (Or.inl h))]
  have hheader : rdW sf (L.elay.sb+240) = BitVec.ofNat 64 L.elay.eb := by
    rw [mf _ (by have := L.elay.toFPLayout.sb_lt_pow64; omega) (Or.inl (by simp [FPLayout.tb])),ptr1.heb]
  have heblt := L.elay.enumEnd_lt_pow64
  have hcp : rdW sf (L.elay.eb+72) = BitVec.ofNat 64 L.elay.bestXBase := by
    rw [mf _ (by simp [EnumLayout.enumEnd,EnumLayout.sjBase,EnumLayout.rem0Addr,EnumLayout.bestRemAddr,
      EnumLayout.remBase,EnumLayout.nzBase,EnumLayout.hiBase,EnumLayout.bestXBase,EnumLayout.xBase] at heblt; omega)
      (Or.inr (by omega)),ptr1.hpbx]
  refine ⟨sf,x,(r1.thenDo rf).mono (by omega) (by omega),by simpa only [heq] using pf,hdataf,hm,hheader,hcp,?_,hnz,
    hRle.trans_lt (fpRem0_gt hDpos),hmin⟩
  intro j hj
  have hqmax := (mkArithOk32_projected hab hbl (by have := L.hk; omega) hdata.chol hdata.gs).hq_le
  have haddrlt : L.elay.bestXAddr j < 2^64 := by
    have hh := L.elay.bestXArr_ok.lt_pow64
    simp [EnumLayout.bestXAddr]
    omega
  have haddrsep : L.elay.tb+896 ≤ L.elay.bestXAddr j := by
    simp [EnumLayout.bestXAddr,EnumLayout.bestXBase,EnumLayout.xBase]
    omega
  rw [mf _ haddrlt (Or.inr haddrsep),hx j hj]

#print axioms run_bkz_oracle_threshold
end HermiteSVP.Gen
