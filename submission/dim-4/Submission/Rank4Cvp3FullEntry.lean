import Submission.Rank4CacheFull
import Submission.Rank4Q3Loop
namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def entryThirdContext (s : State) (base target : Word) : ThirdContext :=
  let e := entryWord s base target
  ⟨e .x18,e .x19,e .x20,e .x21,e .x22,e .x23,e .x24,e .x25,e .x26,workWord s target 32,
    (e .x18).signExtend 128*(e .x19).signExtend 128-(e .x21).signExtend 128*(e .x21).signExtend 128⟩

def entryBest (s : State) (target : Word) : BestRecord := ⟨workWord s target 32,0#64,0#64,0#64⟩
/-- The first CVP3 projected center is computed from the actual prefix
    and target memory. This discharges the previous GramCache premise from
    the machine trace. The geometric invariant must establish the bounds,
    positive determinant, and ratio at entry. -/
theorem cvp3_entry_full {regions : MemoryRegions} {s : State} {base target : Word}
    (hpc : s.pc = pcAt 374) (hb : s.getReg .x15 = base) (ht : s.getReg .x8 = target)
    (safe : ScratchSafe regions base) (record : TargetRecord base target)
    (bounds : ∀ r : Reg, r ∈ ([.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26] : List Reg) →
       |entryInt s base target r| ≤ (2:Int)^40)
    (hd : 0 < entryDen s base target) (hr : |entryNum s base target| ≤ 8388608*entryDen s base target) :
    ∃ t, ∃ steps cycles : Nat, steps ≤ 312 ∧ cycles ≤ 357 ∧
      GuardedRuns regions s t steps cycles ∧ t.pc = pcAt 542 ∧
      100*|entryNum s base target - (t.getReg .x31).toInt*entryDen s base target| ≤ 51*entryDen s base target ∧
      (∀ z : Int, 4*(entryNum s base target-entryDen s base target*z)^2 ≤ 5*(entryDen s base target)^2 →
        |z-(t.getReg .x31).toInt|≤1) ∧
      thirdContext t base = entryThirdContext s base target ∧
      bestRecord t base = entryBest s target ∧
      (∀ r : Reg, r ∉ ([.x1,.x6,.x7,.x10,.x17,.x21,.x22,.x23,.x24,.x25,.x26,.x27,.x28,.x29,.x30,.x31] : List Reg) →
        t.getReg r = s.getReg r) ∧
      (∀ a, a ∉ ([workAddr base 160,workAddr base 168,workAddr base 176,workAddr base 184,
        workAddr base 192,workAddr base 200,workAddr base 208,workAddr base 216,workAddr base 224,
        workAddr base 232,workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280,workAddr base 304,workAddr base 312,
        workAddr base 376,workAddr base 384,workAddr base 392,workAddr base 400] : List Word) → t.getMem a = s.getMem a) := by
  obtain ⟨v,run,pc,cache,e18,e19,e20,e21,e22,e23,e24,e25,e26,m160,m168,m184,m232,m376,m384,m392,m400,frame,mem⟩ :=
    gram_entry_full hpc hb ht safe record
  have bv := (frame .x15 (by decide)).trans hb
  have eqReg (r : Reg) (h : r ∈ ([.x18,.x19,.x20,.x21,.x22,.x23,.x24,.x25,.x26] : List Reg)) :
      v.getReg r = entryWord s base target r := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
    rcases h with h|h|h|h|h|h|h|h|h <;> subst r
    · exact e18
    · exact e19
    · exact e20
    · exact e21
    · exact e22
    · exact e23
    · exact e24
    · exact e25
    · exact e26
  have bounds' : GramBounds v := by
    intro r h
    unfold regInt
    rw [eqReg r h]
    exact bounds r h
  have eq18 : regInt v .x18 = entryInt s base target .x18 := congrArg BitVec.toInt (eqReg .x18 (by decide))
  have eq19 : regInt v .x19 = entryInt s base target .x19 := congrArg BitVec.toInt (eqReg .x19 (by decide))
  have eq20 : regInt v .x20 = entryInt s base target .x20 := congrArg BitVec.toInt (eqReg .x20 (by decide))
  have eq21 : regInt v .x21 = entryInt s base target .x21 := congrArg BitVec.toInt (eqReg .x21 (by decide))
  have eq22 : regInt v .x22 = entryInt s base target .x22 := congrArg BitVec.toInt (eqReg .x22 (by decide))
  have eq23 : regInt v .x23 = entryInt s base target .x23 := congrArg BitVec.toInt (eqReg .x23 (by decide))
  have eq24 : regInt v .x24 = entryInt s base target .x24 := congrArg BitVec.toInt (eqReg .x24 (by decide))
  have eq25 : regInt v .x25 = entryInt s base target .x25 := congrArg BitVec.toInt (eqReg .x25 (by decide))
  have eq26 : regInt v .x26 = entryInt s base target .x26 := congrArg BitVec.toInt (eqReg .x26 (by decide))
  have dEq : gramDenI v = entryDen s base target := by
    unfold gramDenI C0I C1I C2I entryDen tripleDen
    rw [eq18,eq19,eq20,eq21,eq22,eq23]
  have nEq : gramNumI v = entryNum s base target := by
    unfold gramNumI C0I C1I C2I entryNum tripleNum
    rw [eq18,eq19,eq21,eq22,eq23,eq24,eq25,eq26]
  obtain ⟨t,steps,cycles,hst,hcy,run',pc',err,c0,frame',mem'⟩ :=
    cofactor_round_call_full pc bv safe cache bounds' (by rw [dEq]; exact hd) (by rw [nEq,dEq]; exact hr)
  rw [nEq,dEq] at err
  have hm (off : Nat) (hoff : off<464) (hne : off ∉ ([240,248,256,264,272,280,304,312] : List Nat)) :
      workWord t base off = workWord v base off := by
    unfold workWord
    apply mem'
    simp only [List.mem_cons,List.mem_nil_iff,or_false,not_or] at hne ⊢
    exact ⟨workAddr_distinct base hoff (by decide) hne.1,
      workAddr_distinct base hoff (by decide) hne.2.1,
      workAddr_distinct base hoff (by decide) hne.2.2.1,
      workAddr_distinct base hoff (by decide) hne.2.2.2.1,
      workAddr_distinct base hoff (by decide) hne.2.2.2.2.1,
      workAddr_distinct base hoff (by decide) hne.2.2.2.2.2.1,
      workAddr_distinct base hoff (by decide) hne.2.2.2.2.2.2.1,
      workAddr_distinct base hoff (by decide) hne.2.2.2.2.2.2.2⟩
  refine ⟨t,63+steps,75+cycles,by omega,by omega,run.thenDo run',pc',err,?_,?_,?_,?_,?_⟩
  · intro z hz
    exact HermiteSVP.Rank4Cycles.projected_center_three hd (by simpa [mul_comm] using err) hz
  · unfold thirdContext entryThirdContext
    rw [hm 160 (by decide) (by decide),hm 168 (by decide) (by decide),hm 176 (by decide) (by decide),
      hm 184 (by decide) (by decide),hm 192 (by decide) (by decide),hm 200 (by decide) (by decide),
      hm 208 (by decide) (by decide),hm 216 (by decide) (by decide),hm 224 (by decide) (by decide),hm 232 (by decide) (by decide),
      m160,m168,m184,m232,cache.1,cache.2.1,cache.2.2.1,cache.2.2.2.1,cache.2.2.2.2.1,cache.2.2.2.2.2,
      eqReg .x20 (by decide),eqReg .x22 (by decide),eqReg .x23 (by decide),eqReg .x24 (by decide),eqReg .x25 (by decide),eqReg .x26 (by decide),c0]
    unfold C0 reg128
    rw [eqReg .x18 (by decide),eqReg .x19 (by decide),eqReg .x21 (by decide)]
    rfl
  · unfold bestRecord entryBest
    rw [hm 376 (by decide) (by decide),hm 384 (by decide) (by decide),hm 392 (by decide) (by decide),hm 400 (by decide) (by decide),m376,m384,m392,m400]
  · intro r h
    have h1 : r ∉ ([.x21,.x22,.x23,.x24,.x25,.x26,.x30,.x31] : List Reg) := by simp at h ⊢; tauto
    have h2 : r ∉ ([.x1,.x6,.x7,.x10,.x17,.x27,.x28,.x29,.x30,.x31] : List Reg) := by simp at h ⊢; tauto
    exact (frame' r h2).trans (frame r h1)
  · intro a h
    have h1 : a ∉ ([workAddr base 160,workAddr base 168,workAddr base 176,workAddr base 184,
        workAddr base 192,workAddr base 200,workAddr base 208,workAddr base 216,workAddr base 224,
        workAddr base 232,workAddr base 376,workAddr base 384,workAddr base 392,workAddr base 400] : List Word) := by
      simp at h ⊢; tauto
    have h2 : a ∉ ([workAddr base 240,workAddr base 248,workAddr base 256,workAddr base 264,
        workAddr base 272,workAddr base 280,workAddr base 304,workAddr base 312] : List Word) := by
      simp at h ⊢; tauto
    exact (mem' a h2).trans (mem a h1)


end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.cvp3_entry_full
