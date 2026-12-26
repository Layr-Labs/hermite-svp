import Submission.Rank4LowApply
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
open HermiteSVP.Dim3
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def Round64Bounds (g d : Int) : Prop :=
  Fits64 g ∧ (0 < d ∧ d < 2^63) ∧ |g| + (d-1)/2 < (2 : Int)^63

theorem call_round_low {regions : MemoryRegions} {s : State} {base : Word}
    {idx : Nat} {off : BitVec 21} {g d : Int}
    (hi : idx+1<755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.JAL .x1 off)))
    (htarget : pcAt idx + signExtend21 off = pcAt 149)
    (hg : s.getReg .x28 = W64 g) (hd : s.getReg .x27 = W64 d)
    (bounds : Round64Bounds g d) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 8 ∧ cycles ≤ 11 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt (idx+1) ∧
      t.getReg .x31 = W64 (roundTZ g d) ∧
      RFrame s t [.x1,.x30,.x31] ∧ MFrame s t base [] := by
  let u := (s.setReg .x1 (pcAt (idx+1))).setPC (pcAt 149)
  have run : GuardedRuns regions s u 1 1 := step_jal (by omega) hpc hexp htarget
  have ⟨pu,ru,fu,mu⟩ := reg_write_spec (s := s) (rd := .x1) (v := pcAt (idx+1)) (p := pcAt 149) (by decide)
  obtain ⟨t,n,c,rt,hn,hc,pt,qt,ft,mt⟩ := round64_wide_spec hi pu ru
    ((fu .x28 (by decide)).trans hg) ((fu .x27 (by decide)).trans hd)
    bounds.1 bounds.2.1 bounds.2.2
  refine ⟨t,1+n,1+c,by omega,by omega,run.thenDo rt,pt,qt,?_,?_⟩
  · intro r hr
    have ne1 : r ≠ .x1 := by intro h; apply hr; simp [h]
    have ne30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have ne31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    exact (ft r ne30 ne31).trans (fu r ne1)
  · intro a _
    exact (mt a).trans (mu a)

def lowDot (s : State) (base : Word) (o j : Nat) : Word :=
  ((workWord s base j * workWord s base o + workWord s base (j+8) * workWord s base (o+8)) +
    workWord s base (j+16) * workWord s base (o+16)) +
    workWord s base (j+24) * workWord s base (o+24)

def low1Coord (s : State) (base : Word) (j : Nat) (q : Word) : Word :=
  workWord s base (40+j) - workWord s base j * q

def low1Norm (s : State) (base : Word) (q : Word) : Word :=
  workWord s base 72 - (((lowDot s base 40 0 <<< 1) - q*s.getReg .x18)*q)

/-- Complete rank-one closest-vector routine and its cycle bound. -/
theorem cvp1_routine {regions : MemoryRegions} {s : State} {base : Word} {g d : Int}
    (hpc : s.pc = pcAt 156) (hb : s.getReg .x15 = base)
    (ht : s.getReg .x8 = workAddr base 40) (safe : ScratchSafe regions base)
    (hg : lowDot s base 40 0 = W64 g) (hd : s.getReg .x18 = W64 d)
    (bounds : Round64Bounds g d) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 54 ∧ cycles ≤ 67 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 95 ∧
      workWord t base 72 = low1Norm s base (W64 (roundTZ g d)) ∧
      workWord t base 40 = low1Coord s base 0 (W64 (roundTZ g d)) ∧
      workWord t base 48 = low1Coord s base 8 (W64 (roundTZ g d)) ∧
      workWord t base 56 = low1Coord s base 16 (W64 (roundTZ g d)) ∧
      workWord t base 64 = low1Coord s base 24 (W64 (roundTZ g d)) ∧
      RFrame s t [.x1,.x14,.x27,.x28,.x30,.x31] ∧ MFrame s t base [72,40,48,56,64] := by
  obtain ⟨u,r0,p0,g0,d0,f0,m0⟩ := cvp1_dot_raw hpc hb safe ht
  change u.getReg .x28 = lowDot s base 40 0 at g0
  simp only [show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero] at d0
  obtain ⟨v,n,c,hn,hc,r1,p1,q,f1,m1⟩ :=
    call_round_low (base := base) (idx := 172) (off := (-92 : BitVec 21))
      (by decide) p0 rfl (by decide) (g0.trans hg) (d0.trans hd) bounds
  have fr := f0.comp f1
  have mm := m0.comp m1
  have vv (j : Nat) : workWord v base j = workWord s base j := mm _ (by simp)
  have vb := (fr .x15 (by decide)).trans hb
  have vt := (fr .x8 (by decide)).trans ht
  have v18 := fr .x18 (by decide)
  have v28 := (f1 .x28 (by decide)).trans g0
  by_cases hz : W64 (roundTZ g d) = 0#64
  · let t := v.setPC (pcAt 95)
    have cmp : (v.getReg .x31 == v.getReg .x0) = true := by rw [q,hz]; simp
    have r2 : GuardedRuns regions v t 1 1 := step_beq_true (idx := 173) (off := (-312 : BitVec 13)) (by decide) p1 rfl cmp (by decide)
    refine ⟨t,16+n+1,20+c+1,by omega,by omega,r0.thenDo r1 |>.thenDo r2,rfl,?_,?_,?_,?_,?_,?_,?_⟩
    · change workWord v base 72 = _
      rw [vv,hz]; simp [low1Norm]
    · change workWord v base 40 = _
      rw [vv,hz]; simp [low1Coord]
    · change workWord v base 48 = _
      rw [vv,hz]; simp [low1Coord]
    · change workWord v base 56 = _
      rw [vv,hz]; simp [low1Coord]
    · change workWord v base 64 = _
      rw [vv,hz]; simp [low1Coord]
    · exact fr.weaken (by decide)
    · exact mm.weaken (by decide)
  · let w := v.setPC (pcAt 174)
    have cmp : (v.getReg .x31 == v.getReg .x0) = false := by rw [q]; simp [hz]
    have r2 : GuardedRuns regions v w 1 1 := step_beq_false (idx := 173) (off := (-312 : BitVec 13)) (by decide) p1 rfl cmp
    obtain ⟨t,r3,p3,en,e0,e8,e16,e24,f3,m3⟩ := cvp1_apply_low (s := w) (by rfl) vb vt safe
    simp only [w,MachineState.getReg_setPC,workWord,MachineState.getMem_setPC] at en e0 e8 e16 e24
    have mmv (j : Nat) : v.getMem (workAddr base j) = s.getMem (workAddr base j) := mm _ (by simp)
    simp only [mmv,q,v18,v28] at en e0 e8 e16 e24
    refine ⟨t,16+n+1+29,20+c+1+35,by omega,by omega,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,p3,?_,?_,?_,?_,?_,?_,?_⟩
    · exact en
    · exact e0
    · exact e8
    · exact e16
    · exact e24
    · exact (fr.comp (show RFrame v t _ from f3)).weaken (by decide)
    · exact (mm.comp (show MFrame v t base _ from m3)).weaken (by decide)

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp1_routine
