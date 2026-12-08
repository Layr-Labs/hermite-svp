import Submission.Table
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64
private abbrev word := BitVec.ofNat 64

theorem pcPlus (i : Nat) : pcAt i + 4 = pcAt (i+1) := by
  change word _ + word 4 = word _
  rw [← BitVec.ofNat_add]; apply congrArg word; omega

def Kept (s t : State) : Prop := t.getReg .x10 = s.getReg .x10 ∧ t.getReg .x11 = s.getReg .x11 ∧
  t.getReg .x12 = s.getReg .x12 ∧ t.mem = s.mem

private theorem keepTrans {a b c : State} (h : Kept a b) (h' : Kept b c) : Kept a c :=
  ⟨h'.1.trans h.1, h'.2.1.trans h.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.trans h.2.2.2⟩

private theorem test_dimension {n m : Nat} (s : State) (lo : 2 ≤ n) (le : n ≤ m) (hi : m ≤ limit)
    (pc : s.pc = pcAt (entry m)) (count : s.getReg .x12 = word n) :
    ∃ t, Runs image s t 2 2 ∧ Kept s t ∧ t.pc = if n=m then pcAt (body m) else pcAt (entry m+2) := by
  have bound : limit ≤ 16 := by decide
  have ⟨first, second, target, imm⟩ := dispatch_words m (by omega) hi
  let s1 := execInstrBr s (li m)
  let s2 := execInstrBr s1 (branch m)
  have p1 : s1.pc = pcAt (entry m+1) := by change s.pc + 4 = _; rw [pc,pcPlus]
  have e : entry m ≤ 2*limit := by unfold entry; omega
  have step1 : Runs image s s1 1 1 := Runs.ordinary (fetch_of_code image s _ _ (by omega) pc first) rfl
  have step2 : Runs image s1 s2 1 1 := Runs.ordinary (fetch_of_code image s1 _ _ (by omega) p1 second) rfl
  have r : s1.getReg .x6 = word m := by change 0#64 + signExtend12 _ = _; rw [imm,BitVec.zero_add]
  have r' : s1.getReg .x12 = word n := count
  refine ⟨s2,step1.thenDo step2,?_,?_⟩
  · dsimp only [s2, branch, execInstrBr]; split <;> exact ⟨rfl,rfl,rfl,rfl⟩
  · dsimp only [s2, branch, execInstrBr]
    rw [r', r]; by_cases same : n=m
    · subst m; simp [MachineState.setPC,p1,target]
    · have ne : word n ≠ word m := by
        intro eq
        have h := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
        exact same h
      simp [ne,same, MachineState.setPC,p1]
      exact pcPlus _

theorem dispatch {n : Nat} (lo : 2 ≤ n) (gap : Nat) (hi : n+gap ≤ limit) (s : State)
    (pc : s.pc = pcAt (entry (n+gap))) (count : s.getReg .x12 = word n) :
    ∃ t, Runs image s t (2*(gap+1)) (2*(gap+1)) ∧ Kept s t ∧ t.pc = pcAt (body n) := by
  induction gap generalizing s with
  | zero => simpa using test_dimension s lo (le_refl n) hi pc count
  | succ gap ih =>
    obtain ⟨mid, head, saved, p'⟩ := test_dimension s lo (show n ≤ n+(gap+1) by omega) hi pc count
    rw [if_neg (by omega), show entry (n+(gap+1))+2 = entry (n+gap) by unfold entry; omega] at p'
    obtain ⟨t, tail, kept, p⟩ := ih (by omega) mid p' (saved.2.2.1.trans count)
    exact ⟨t,by rw [show 2*(gap+1+1) = 2+2*(gap+1) by omega]; exact head.thenDo tail,keepTrans saved kept,p⟩

end HermiteSVP.FirstColumnCopy
