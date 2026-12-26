import Submission.Rank4GramSetup
import Submission.Rank4Local
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

/-- Read-only computation of the three target inner products, followed by
    saving all Gram entries and initializing the candidate minimum. -/
theorem gram_entry {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (record : TargetRecord base target) :
    ∃ t, GuardedRuns regions s t 63 75 ∧ t.pc = pcAt 437 ∧ GramCache t base ∧
      t.getReg .x18 = s.getReg .x18 ∧ t.getReg .x19 = s.getReg .x19 ∧
      t.getReg .x20 = s.getReg .x20 ∧
      t.getReg .x21 = (s.getReg .x21).sshiftRight 1 ∧
      t.getReg .x22 = (s.getReg .x22).sshiftRight 1 ∧
      t.getReg .x23 = (s.getReg .x23).sshiftRight 1 ∧
      t.getReg .x24 = dotWord s base target 0 ∧
      t.getReg .x25 = dotWord s base target 40 ∧
      t.getReg .x26 = dotWord s base target 80 ∧
      workWord t base 232 = workWord s target 32 ∧
      workWord t base 376 = workWord s target 32 ∧
      workWord t base 384 = 0#64 ∧ workWord t base 392 = 0#64 ∧ workWord t base 400 = 0#64 ∧
      (∀ r : Reg, r ∉ ([.x21,.x22,.x23,.x24,.x25,.x26,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, a ∉ ([workAddr base 160,workAddr base 168,workAddr base 176,workAddr base 184,
        workAddr base 192,workAddr base 200,workAddr base 208,workAddr base 216,workAddr base 224,
        workAddr base 232,workAddr base 376,workAddr base 384,workAddr base 392,workAddr base 400] : List Word) →
        t.getMem a = s.getMem a) := by
  have ts := target_record_safe safe record
  obtain ⟨u,r0,p0,x,f0,m0⟩ := dot4_374 hpc hb ht safe ts
  have bu := (f0 .x15 (by decide)).trans hb
  have tu := (f0 .x8 (by decide)).trans ht
  obtain ⟨v,r1,p1,y,f1,m1⟩ := dot4_389 p0 bu tu safe ts
  have bv := (f1 .x15 (by decide)).trans bu
  have tv := (f1 .x8 (by decide)).trans tu
  obtain ⟨w,r2,p2,z,f2,m2⟩ := dot4_404 p1 bv tv safe ts
  have bw := (f2 .x15 (by decide)).trans bv
  have tw := (f2 .x8 (by decide)).trans tv
  obtain ⟨t,r3,p3,cache,h21,h22,h23,_,_,_,_,_,_,_,_,_,h232,h376,h384,h392,h400,f3,m3⟩ :=
    gram_cache_setup p2 bw tw safe ts record
  have mf : ∀ a, w.getMem a = s.getMem a := fun a => (m2 a).trans ((m1 a).trans (m0 a))
  have du (off : Nat) : dotWord u base target off = dotWord s base target off := by
    unfold dotWord workWord; simp only [m0]
  have dv (off : Nat) : dotWord v base target off = dotWord s base target off := by
    unfold dotWord workWord; simp only [m1,m0]
  have rf (r : Reg) (hr : r ∉ ([.x24,.x25,.x26,.x30,.x31] : List Reg)) : w.getReg r = s.getReg r := by
    have hr0 : r ∉ ([.x30,.x31,.x24] : List Reg) := by simp at hr ⊢; tauto
    have hr1 : r ∉ ([.x30,.x31,.x25] : List Reg) := by simp at hr ⊢; tauto
    have hr2 : r ∉ ([.x30,.x31,.x26] : List Reg) := by simp at hr ⊢; tauto
    rw [f2 r hr2,f1 r hr1,f0 r hr0]
  refine ⟨t,r0.thenDo r1 |>.thenDo r2 |>.thenDo r3,p3,cache,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h384,h392,h400,?_,?_⟩
  · exact (f3 .x18 (by decide)).trans (rf .x18 (by decide))
  · exact (f3 .x19 (by decide)).trans (rf .x19 (by decide))
  · exact (f3 .x20 (by decide)).trans (rf .x20 (by decide))
  · rw [h21,rf .x21 (by decide)]
  · rw [h22,rf .x22 (by decide)]
  · rw [h23,rf .x23 (by decide)]
  · rw [f3 .x24 (by decide),f2 .x24 (by decide),f1 .x24 (by decide),x]
  · rw [f3 .x25 (by decide),f2 .x25 (by decide),y,du]
  · rw [f3 .x26 (by decide),z,dv]
  · unfold workWord at *; rw [h232,mf]
  · unfold workWord at *; rw [h376,mf]
  · intro r hr
    have hr' : r ∉ ([.x21,.x22,.x23,.x30] : List Reg) := by simp at hr ⊢; tauto
    have hrr : r ∉ ([.x24,.x25,.x26,.x30,.x31] : List Reg) := by simp at hr ⊢; tauto
    exact (f3 r hr').trans (rf r hrr)
  · intro a ha; rw [m3 a ha,mf]

/-- The measured dot products are exact integer dot products whenever the
    final dot is within the signed-word range. Intermediate overflow is
    harmless because modular arithmetic preserves this final result. -/
def workVec (s : State) (base : Word) (off : Nat) : HermiteSVP.Rank4Local.Vec4 :=
  ((workWord s base off).toInt,(workWord s base (off+8)).toInt,
   (workWord s base (off+16)).toInt,(workWord s base (off+24)).toInt)

theorem dotWord_ofInt (s : State) (base target : Word) (off : Nat) :
    dotWord s base target off = BitVec.ofInt 64 (HermiteSVP.Rank4Local.dot4 (workVec s base off) (workVec s target 0)) := by
  simp [dotWord,workVec,HermiteSVP.Rank4Local.dot4,BitVec.ofInt_add,BitVec.ofInt_mul]

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.gram_entry
#print axioms HermiteSVP.Rank4Research.dotWord_ofInt
