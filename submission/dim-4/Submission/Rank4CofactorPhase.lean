import Submission.Rank4Scratch

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- All instructions in one cofactor multiply-accumulate, including loads. -/
theorem load_mac {regions : MemoryRegions} {s : State} {base : Word} {idx off scalar : Nat}
    (hidx : idx+10<755) (hpc : s.pc = pcAt idx) (hb : s.getReg .x15 = base)
    (hs : ScratchSafe regions base) (hal : off % 8=0) (hhi : off+8<464)
    (hal' : scalar %8=0) (hhi' : scalar<464)
    (h0 : expectedInstr idx = some (.base (.LD .x29 .x15 (BitVec.ofNat 12 off))))
    (h1 : expectedInstr (idx+1) = some (.base (.LD .x30 .x15 (BitVec.ofNat 12 (off+8)))))
    (h2 : expectedInstr (idx+2) = some (.base (.LD .x31 .x15 (BitVec.ofNat 12 scalar))))
    (hmac : ∀ {w : State}, w.pc = pcAt (idx+3) →
      ∃ t, GuardedRuns regions w t 8 11 ∧ t.pc = pcAt (idx+11) ∧
        accWord t = accWord w + wideWord (w.getReg .x30) (w.getReg .x29) * reg128 w .x31 ∧
        (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) → t.getReg r = w.getReg r) ∧
        (∀ a : Word, t.getMem a = w.getMem a)) :
    ∃ t, GuardedRuns regions s t 11 14 ∧ t.pc = pcAt (idx+11) ∧
      accWord t = accWord s + workWide s base off * (workWord s base scalar).signExtend 128 ∧
      (∀ r : Reg, r ∉ ([.x6,.x7,.x10,.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  obtain ⟨v,run,pc,rlo,rhi,frame,mem⟩ := load_pair (regions := regions) (s := s)
    (by omega) hpc hb hs hal hhi h0 h1
  let w := (v.setReg .x31 (workWord v base scalar)).setPC (pcAt (idx+3))
  have run' : GuardedRuns regions v w 1 1 :=
    step_work_ld (by omega) pc ((frame .x15 (by decide) (by decide)).trans hb) hs hal' hhi' h2
  have sp := reg_write_spec (s := v) (rd := .x31) (v := workWord v base scalar)
    (p := pcAt (idx+3)) (by decide)
  obtain ⟨t,run'',pc'',acc,frame'',mem''⟩ := hmac (w := w) rfl
  refine ⟨t,(run.thenDo run').thenDo run'',pc'',?_,?_,?_⟩
  · have hlo : w.getReg .x29 = workWord s base off := (sp.2.2.1 .x29 (by decide)).trans rlo
    have hhi : w.getReg .x30 = workWord s base (off+8) := (sp.2.2.1 .x30 (by decide)).trans rhi
    have hsc : w.getReg .x31 = workWord s base scalar := sp.2.1.trans (mem _)
    have hacc : accWord w = accWord s := by
      unfold accWord
      rw [sp.2.2.1 .x28 (by decide), sp.2.2.1 .x27 (by decide),
        frame .x28 (by decide) (by decide), frame .x27 (by decide) (by decide)]
    rw [acc,hacc,hlo,hhi]
    unfold reg128
    rw [hsc]
    rfl
  · intro r hr
    have hr' : r ∉ ([.x6,.x7,.x10,.x27,.x28] : List Reg) := by
      simp at hr ⊢; tauto
    have h29 : r ≠ .x29 := by intro h; apply hr; simp [h]
    have h30 : r ≠ .x30 := by intro h; apply hr; simp [h]
    have h31 : r ≠ .x31 := by intro h; apply hr; simp [h]
    rw [frame'' r hr',sp.2.2.1 r h31,frame r h29 h30]
  · intro a; rw [mem'' a,sp.2.2.2 a,mem a]

/-- A stored cofactor depends only on the two words in its own record. -/
theorem workWide_frame {s t : State} {base : Word} {off changed : Nat}
    (hm : ∀ a, a ≠ workAddr base changed → a ≠ workAddr base (changed+8) →
      t.getMem a = s.getMem a)
    (h0 : signExtend12 (BitVec.ofNat 12 off) ≠ signExtend12 (BitVec.ofNat 12 changed))
    (h1 : signExtend12 (BitVec.ofNat 12 off) ≠ signExtend12 (BitVec.ofNat 12 (changed+8)))
    (h2 : signExtend12 (BitVec.ofNat 12 (off+8)) ≠ signExtend12 (BitVec.ofNat 12 changed))
    (h3 : signExtend12 (BitVec.ofNat 12 (off+8)) ≠ signExtend12 (BitVec.ofNat 12 (changed+8))) :
    workWide t base off = workWide s base off := by
  unfold workWide workWord
  rw [hm _ (workAddr_ne base h0) (workAddr_ne base h1),
      hm _ (workAddr_ne base h2) (workAddr_ne base h3)]

def C0 (s : State) : BitVec 128 := reg128 s .x18*reg128 s .x19-reg128 s .x21*reg128 s .x21
def C1 (s : State) : BitVec 128 := reg128 s .x21*reg128 s .x23-reg128 s .x19*reg128 s .x22
def C2 (s : State) : BitVec 128 := reg128 s .x21*reg128 s .x22-reg128 s .x18*reg128 s .x23

/-- The three exact cofactor computations, with their actual memory writes. -/
theorem cofactors_prepare {regions : MemoryRegions} {s : State} {base : Word}
    (hpc : s.pc = pcAt 437) (hb : s.getReg .x15 = base) (safe : ScratchSafe regions base) :
    ∃ t, GuardedRuns regions s t 30 42 ∧ t.pc = pcAt 467 ∧
      workWide t base 240 = C0 s ∧ workWide t base 256 = C1 s ∧ workWide t base 272 = C2 s ∧
      (∀ r : Reg, r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a, a ∉ ([workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280] : List Word) → t.getMem a = s.getMem a) := by
  obtain ⟨v0,r0,p0,c0,f0,m0⟩ := subprod_mod_437 (regions := regions) hpc
  obtain ⟨w0,r1,p1,c0',f1,m1⟩ := save_pair (regions := regions) (off := 240) (idx := 445)
    (by decide) p0 ((f0 .x15 (by decide)).trans hb) safe (by decide) (by decide) rfl rfl
  have f01 (r : Reg) (hr : r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg)) :
      w0.getReg r = s.getReg r := (f1 r).trans (f0 r hr)
  obtain ⟨v1,r2,p2,c1,f2,m2⟩ := subprod_mod_447 (regions := regions) p1
  obtain ⟨w1,r3,p3,c1',f3,m3⟩ := save_pair (regions := regions) (off := 256) (idx := 455)
    (by decide) p2 ((f2 .x15 (by decide)).trans ((f01 .x15 (by decide)).trans hb))
    safe (by decide) (by decide) rfl rfl
  have f03 (r : Reg) (hr : r ∉ ([.x27,.x28,.x29,.x30,.x31] : List Reg)) :
      w1.getReg r = s.getReg r := (f3 r).trans ((f2 r hr).trans (f01 r hr))
  obtain ⟨v2,r4,p4,c2,f4,m4⟩ := subprod_mod_457 (regions := regions) p3
  obtain ⟨t,r5,p5,c2',f5,m5⟩ := save_pair (regions := regions) (off := 272) (idx := 465)
    (by decide) p4 ((f4 .x15 (by decide)).trans ((f03 .x15 (by decide)).trans hb))
    safe (by decide) (by decide) rfl rfl
  refine ⟨t, r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5,
    p5,?_,?_,?_,?_,?_⟩
  · rw [workWide_frame m5 (off := 240) (by decide) (by decide) (by decide) (by decide)]
    have he : workWide v2 base 240 = workWide w1 base 240 := by unfold workWide workWord; rw [m4,m4]
    rw [he,workWide_frame m3 (off := 240) (by decide) (by decide) (by decide) (by decide)]
    have he' : workWide v1 base 240 = workWide w0 base 240 := by unfold workWide workWord; rw [m2,m2]
    rw [he',c0',c0]; rfl
  · rw [workWide_frame m5 (off := 256) (by decide) (by decide) (by decide) (by decide)]
    have he : workWide v2 base 256 = workWide w1 base 256 := by unfold workWide workWord; rw [m4,m4]
    rw [he,c1',c1]
    unfold C1 reg128
    rw [f01 .x21 (by decide),f01 .x23 (by decide),f01 .x19 (by decide),f01 .x22 (by decide)]
  · rw [c2',c2]
    unfold C2 reg128
    rw [f03 .x21 (by decide),f03 .x22 (by decide),f03 .x18 (by decide),f03 .x23 (by decide)]
  · intro r hr; rw [f5,f4 r hr,f03 r hr]
  · intro a ha
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at ha
    rcases ha with ⟨h0,h1,h2,h3,h4,h5⟩
    rw [m5 a h4 h5,m4,m3 a h2 h3,m2,m1 a h0 h1,m0]

end HermiteSVP.Rank4Research
