import Submission.Rank4RoundBlocks
import Submission.Rank4WideArithmetic

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def num128 (s : State) : Nat := wideNat (s.getReg .x28) (s.getReg .x27)
def den128 (s : State) : Nat := wideNat (s.getReg .x30) (s.getReg .x29)
def scaleGuard (s : State) : Word :=
  (((s.getReg .x27) ||| (s.getReg .x29)) >>> 62) ||| ((s.getReg .x28) ||| (s.getReg .x30))

theorem guard_zero (s : State) : scaleGuard s = 0#64 ↔
    num128 s < 2^62 ∧ den128 s < 2^62 := scale_test_iff _ _ _ _

/-- All scaling iterations of the exact submitted binary terminate. The
    quotient arguments are shifted by the same factor; the last nonzero
    iteration, if any, also supplies a lower bound for their maximum. -/
theorem scale_loop {regions : MemoryRegions} (m : Nat) (s : State)
    (hpc : s.pc = pcAt 734)
    (hn : num128 s < 2^62 * 256^m) (hd : den128 s < 2^62 * 256^m) :
    ∃ t : State, ∃ k : Nat, k ≤ m ∧
      GuardedRuns regions s t (14*k+5) (14*k+5) ∧
      t.pc = pcAt 748 ∧
      num128 t = num128 s / 256^k ∧ den128 t = den128 s / 256^k ∧
      num128 t < 2^62 ∧ den128 t < 2^62 ∧
      (k > 0 → 2^54 ≤ num128 t ∨ 2^54 ≤ den128 t) ∧
      (∀ r : Reg, r ∉ ([.x6,.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  induction m generalizing s with
  | zero =>
    have hsmall : num128 s < 2^62 ∧ den128 s < 2^62 := by simpa using And.intro hn hd
    have hg := (guard_zero s).mpr hsmall
    have htest : (scaleGuard s == 0#64) = true := by simp [hg]
    obtain ⟨t,run,pc,_,_,frame,mem⟩ := scale128_done (regions := regions) hpc htest
    have n_eq : num128 t = num128 s := by unfold num128; rw [frame .x28 (by decide),frame .x27 (by decide)]
    have d_eq : den128 t = den128 s := by unfold den128; rw [frame .x30 (by decide),frame .x29 (by decide)]
    refine ⟨t,0,by omega,run,pc,by simp [n_eq],by simp [d_eq],by omega,by omega,by omega,?_,mem⟩
    intro r hr
    apply frame r
    simp at hr ⊢
    tauto
  | succ m ih =>
    by_cases hsmall : num128 s < 2^62 ∧ den128 s < 2^62
    · have hg := (guard_zero s).mpr hsmall
      have htest : (scaleGuard s == 0#64) = true := by simp [hg]
      obtain ⟨t,run,pc,_,_,frame,mem⟩ := scale128_done (regions := regions) hpc htest
      have n_eq : num128 t = num128 s := by unfold num128; rw [frame .x28 (by decide),frame .x27 (by decide)]
      have d_eq : den128 t = den128 s := by unfold den128; rw [frame .x30 (by decide),frame .x29 (by decide)]
      refine ⟨t,0,by omega,run,pc,by simp [n_eq],by simp [d_eq],by omega,by omega,by omega,?_,mem⟩
      intro r hr; apply frame r; simp at hr ⊢; tauto
    · have hg : scaleGuard s ≠ 0#64 := fun h => hsmall ((guard_zero s).mp h)
      have htest : (scaleGuard s == 0#64) = false := by simp [hg]
      obtain ⟨v,run,pc,_,lown,highn,lowd,highd,_,frame,mem⟩ := scale128_more (regions := regions) hpc htest
      have n_eq : num128 v = num128 s / 256 := by
        unfold num128
        rw [lown,highn]
        exact wide_shift8 _ _
      have d_eq : den128 v = den128 s / 256 := by
        unfold den128
        rw [lowd,highd]
        exact wide_shift8 _ _
      have hn' : num128 v < 2^62 * 256^m := by rw [n_eq]; rw [pow_succ] at hn; omega
      have hd' : den128 v < 2^62 * 256^m := by rw [d_eq]; rw [pow_succ] at hd; omega
      obtain ⟨t,k,hk,run',pc',hn'',hd'',hsn,hsd,hmax,frame',mem'⟩ := ih v pc hn' hd'
      have run'' : GuardedRuns regions s t (14*(k+1)+5) (14*(k+1)+5) := by
        convert run.thenDo run' using 1 <;> omega
      refine ⟨t,k+1,by omega,run'',pc',?_,?_,hsn,hsd,?_,?_,?_⟩
      · rw [hn'',n_eq,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 256]
      · rw [hd'',d_eq,Nat.div_div_eq_div_mul,pow_succ,Nat.mul_comm 256]
      · intro _
        by_cases hk0 : k = 0
        · subst hk0
          simp at hn'' hd''
          omega
        · exact hmax (by omega)
      · intro r hr; rw [frame' r hr,frame r hr]
      · intro a; rw [mem',mem]

/-- Every pair of 128-bit operands fits the loop's bound for nine iterations. -/
theorem scale_loop_max9 {regions : MemoryRegions} (s : State) (hpc : s.pc = pcAt 734) :
    ∃ t : State, ∃ k : Nat, k ≤ 9 ∧
      GuardedRuns regions s t (14*k+5) (14*k+5) ∧
      t.pc = pcAt 748 ∧
      num128 t = num128 s / 256^k ∧ den128 t = den128 s / 256^k ∧
      num128 t < 2^62 ∧ den128 t < 2^62 ∧
      (k > 0 → 2^54 ≤ num128 t ∨ 2^54 ≤ den128 t) ∧
      (∀ r : Reg, r ∉ ([.x6,.x27,.x28,.x29,.x30,.x31] : List Reg) → t.getReg r = s.getReg r) ∧
      (∀ a : Word, t.getMem a = s.getMem a) := by
  apply scale_loop 9 s hpc
  · have := wideNat_lt (s.getReg .x28) (s.getReg .x27)
    unfold num128; omega
  · have := wideNat_lt (s.getReg .x30) (s.getReg .x29)
    unfold den128; omega

end HermiteSVP.Rank4Research
#print axioms HermiteSVP.Rank4Research.scale_loop_max9
