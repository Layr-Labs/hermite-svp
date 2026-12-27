import Submission.Rank4TailBlocks
import Submission.Rank4CandidateBlocks
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def tailClobber : List Reg := [.x6,.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26,.x30,.x31]
/-- Rejoin the main insertion loop or final enumeration, restoring all
    Gram registers on the ordinary path. The enumeration path is two cycles. -/
theorem cvp3_tail {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 671) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (record : TargetRecord base target) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 57 ∧ cycles ≤ 69 ∧ GuardedRuns regions s t steps cycles ∧
      t.pc = (if workWord s base 448 = 0#64 then pcAt 95 else pcAt 351) ∧
      (workWord s base 448 = 0#64 →
        t.getReg .x18 = workWord s base 160 ∧ t.getReg .x19 = workWord s base 168 ∧ t.getReg .x20 = workWord s base 176 ∧
        t.getReg .x21 = workWord s base 184 <<< 1 ∧ t.getReg .x22 = workWord s base 192 <<< 1 ∧ t.getReg .x23 = workWord s base 200 <<< 1 ∧
        t.getReg .x24 = dotWord s base target 0 ∧ t.getReg .x25 = dotWord s base target 40 ∧ t.getReg .x26 = dotWord s base target 80) ∧
      RFrame s t tailClobber ∧ MFrame s t base [] := by
  let u := (s.setReg .x6 (workWord s base 448)).setPC (pcAt 672)
  have r0 : GuardedRuns regions s u 1 1 := step_work_ld (idx := 671) (off := 448) (rd := .x6) (by decide) hpc hb safe (by decide) (by decide) rfl
  have su := reg_write_spec (s := s) (rd := .x6) (v := workWord s base 448) (p := pcAt 672) (by decide)
  by_cases h : workWord s base 448 = 0#64
  · have cmp : (u.getReg .x6 != u.getReg .x0) = false := by rw [su.2.1,h]; simp
    let v := u.setPC (pcAt 673)
    have r1 : GuardedRuns regions u v 1 1 := step_bne_false (idx := 672) (rs1 := .x6) (rs2 := .x0) (off := -1284) (by decide) rfl rfl cmp
    have bv : v.getReg .x15 = base := (su.2.2.1 .x15 (by decide)).trans hb
    have tv : v.getReg .x8 = target := (su.2.2.1 .x8 (by decide)).trans ht
    obtain ⟨w,r2,p2,a,c,b,g,f,k,rf2,mf2⟩ := restore_gram_raw (s := v) (regions := regions) (base := base) rfl bv safe
    have bw := (rf2 .x15 (by decide)).trans bv
    have tw := (rf2 .x8 (by decide)).trans tv
    have ts := target_record_safe safe record
    obtain ⟨x,r3,p3,dx,rf3,mf3⟩ := tail_dot4_682 p2 bw tw safe ts
    have bx := (rf3 .x15 (by decide)).trans bw
    have tx := (rf3 .x8 (by decide)).trans tw
    obtain ⟨y,r4,p4,dy,rf4,mf4⟩ := tail_dot4_697 p3 bx tx safe ts
    have by' := (rf4 .x15 (by decide)).trans bx
    have ty := (rf4 .x8 (by decide)).trans tx
    obtain ⟨z,r5,p5,dz,rf5,mf5⟩ := tail_dot4_712 p4 by' ty safe ts
    let t := z.setPC (pcAt 95)
    have r6 : GuardedRuns regions z t 1 1 := step_j (idx := 727) (off := -2528) (target := pcAt 95) (by decide) p5 rfl (by decide)
    have mvs : ∀ a, v.getMem a = s.getMem a := su.2.2.2
    have mws : ∀ a, w.getMem a = s.getMem a := fun a => (mf2 a (by simp)).trans (mvs a)
    have mxs : ∀ a, x.getMem a = s.getMem a := fun a => (mf3 a).trans (mws a)
    have mys : ∀ a, y.getMem a = s.getMem a := fun a => (mf4 a).trans (mxs a)
    have mzs : ∀ a, z.getMem a = s.getMem a := fun a => (mf5 a).trans (mys a)
    have zw (r : Reg) (hr : r ∉ ([.x24,.x25,.x26,.x30,.x31] : List Reg)) : z.getReg r = w.getReg r := by
      rw [rf5 r (by simp at hr ⊢; tauto),rf4 r (by simp at hr ⊢; tauto),rf3 r (by simp at hr ⊢; tauto)]
    refine ⟨t,57,69,by decide,by decide,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6,
      by simp [t,h],?_,?_,?_⟩
    · intro _
      have ha (off : Nat) : workWord v base off = workWord s base off := mvs _
      have dw (off : Nat) : dotWord w base target off = dotWord s base target off := by unfold dotWord workWord; simp only [mws]
      have dxx (off : Nat) : dotWord x base target off = dotWord s base target off := by unfold dotWord workWord; simp only [mxs]
      have dyy (off : Nat) : dotWord y base target off = dotWord s base target off := by unfold dotWord workWord; simp only [mys]
      change z.getReg .x18 = _ ∧ z.getReg .x19 = _ ∧ z.getReg .x20 = _ ∧ z.getReg .x21 = _ ∧ z.getReg .x22 = _ ∧ z.getReg .x23 = _ ∧ z.getReg .x24 = _ ∧ z.getReg .x25 = _ ∧ z.getReg .x26 = _
      rw [zw .x18 (by decide),zw .x19 (by decide),zw .x20 (by decide),zw .x21 (by decide),zw .x22 (by decide),zw .x23 (by decide),a,c,b,g,f,k,ha,ha,ha,ha,ha,ha,
          rf5 .x24 (by decide),rf4 .x24 (by decide),dx,dw,rf5 .x25 (by decide),dy,dxx,dz,dyy]
      simp
    · intro r hr
      change z.getReg r = _
      have h6 : r≠.x6 := by intro he; apply hr; simp [tailClobber,he]
      have h2 : r ∉ ([.x18,.x19,.x20,.x21,.x22,.x23] : List Reg) := by simp [tailClobber] at hr ⊢; tauto
      have hz : r ∉ ([.x24,.x25,.x26,.x30,.x31] : List Reg) := by simp [tailClobber] at hr ⊢; tauto
      rw [zw r hz,rf2 r h2]
      exact su.2.2.1 r h6
    · intro a _; exact mzs a
  · have cmp : (u.getReg .x6 != u.getReg .x0) = true := by rw [su.2.1]; simp [h]
    let t := u.setPC (pcAt 351)
    have r1 : GuardedRuns regions u t 1 1 := step_bne_true (idx := 672) (rs1 := .x6) (rs2 := .x0) (off := -1284)
      (target := pcAt 351) (by decide) rfl rfl cmp (by decide)
    refine ⟨t,2,2,by decide,by decide,r0.thenDo r1,by simp [t,h],?_,?_,?_⟩
    · intro hh; exact (h hh).elim
    · intro r hr; exact su.2.2.1 r (by intro he; apply hr; simp [tailClobber,he])
    · intro a _; exact su.2.2.2 a

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_tail
