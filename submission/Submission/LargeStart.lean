import Submission.PairFetch
import RiscvCandidate.Execution

namespace HermiteSVP.PairLayout
open Riscv RiscvCandidate RiscvZkvm.Rv64
set_option maxRecDepth 15000
private abbrev image := FirstColumnCopy.image

def largeCycles (n : Nat) : Nat := 13+5*(n/2)+2*(n%2)

theorem setupLarge {n : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (s0 : State)
    (pc : s0.pc = pcAt (body n)) (stride : s0.getReg .x6 = N (8*n)) :
    ∃ f, Runs image s0 f 5 5 ∧ f.pc = pcAt (body n+5) ∧
      f.getReg .x6=N (16*n) ∧ f.getReg .x10=N 67592 ∧ f.getReg .x9=N 16779264 ∧ f.mem=s0.mem := by
  have bound := body_bound hi
  let s1 := execInstrBr s0 (.SLLI .x6 .x6 1)
  have r1 : Runs image s0 s1 1 1 := Runs.ordinary
    (fetch_of_code image s0 (body n+0) (.base (.SLLI .x6 .x6 1)) (by omega) pc (by rw [setupWord lo hi (by decide : 0<5)];rfl)) rfl
  have p1 : s1.pc=pcAt (body n+1) := by change s0.pc+4#64=_;rw [pc,plusPC]
  let s2 := execInstrBr s1 (.LUI .x10 17)
  have r2 : Runs image s1 s2 1 1 := Runs.ordinary
    (fetch_of_code image s1 (body n+1) (.base (.LUI .x10 17)) (by omega) p1 (by rw [setupWord lo hi (by decide : 1<5)];rfl)) rfl
  have p2 : s2.pc=pcAt (body n+2) := by change s1.pc+4#64=_;rw [p1,plusPC]
  let s3 := execInstrBr s2 (.ADDI .x10 .x10 (-2040))
  have r3 : Runs image s2 s3 1 1 := Runs.ordinary
    (fetch_of_code image s2 (body n+2) (.base (.ADDI .x10 .x10 (-2040))) (by omega) p2 (by rw [setupWord lo hi (by decide : 2<5)];rfl)) rfl
  have p3 : s3.pc=pcAt (body n+3) := by change s2.pc+4#64=_;rw [p2,plusPC]
  let s4 := execInstrBr s3 (.LUI .x9 4097)
  have r4 : Runs image s3 s4 1 1 := Runs.ordinary
    (fetch_of_code image s3 (body n+3) (.base (.LUI .x9 4097)) (by omega) p3 (by rw [setupWord lo hi (by decide : 3<5)];rfl)) rfl
  have p4 : s4.pc=pcAt (body n+4) := by change s3.pc+4#64=_;rw [p3,plusPC]
  let s5 := execInstrBr s4 (.ADDI .x9 .x9 (-2048))
  have r5 : Runs image s4 s5 1 1 := Runs.ordinary
    (fetch_of_code image s4 (body n+4) (.base (.ADDI .x9 .x9 (-2048))) (by omega) p4 (by rw [setupWord lo hi (by decide : 4<5)];rfl)) rfl
  have p5 : s5.pc=pcAt (body n+5) := by change s4.pc+4#64=_;rw [p4,plusPC]
  have scaled : s5.getReg .x6=N (16*n) := by
    change s0.getReg .x6 <<< 1 = _;rw [stride,BitVec.shiftLeft_eq_mul_twoPow]
    change N (8*n) * N 2 = _;rw [←BitVec.ofNat_mul];congr 1;omega
  have source : s5.getReg .x10 = N 67592 := by
    change (69632#64 + signExtend12 (-2040)) = _;decide
  have center : s5.getReg .x9 = N 16779264 := by
    change (16781312#64 + signExtend12 (-2048)) = _;decide
  exact ⟨s5,r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5,p5,scaled,source,center,rfl⟩

/-- Successful HALT bookkeeping with the output memory preserved. -/
theorem stop {n fuel : Nat} (lo : 426 ≤ n) (hi : n ≤ 511) (start state : State)
    (trace : Runs image start state (10+5*(n/2)+2*(n%2)) (10+5*(n/2)+2*(n%2)))
    (pc : state.pc=pcAt (body n+5+5*(n/2)+2*(n%2))) (enough : largeCycles n ≤ fuel) :
    let result := execute image fuel start
    result.exit=.success ∧ result.state.mem=state.mem ∧ result.cycles=largeCycles n := by
  let s1:=execInstrBr state (.ADDI .x5 .x0 1)
  let s2:=execInstrBr s1 (.ADDI .x10 .x0 0)
  have bounded := body_bound hi
  have p1 : s1.pc=pcAt (body n+5+5*(n/2)+2*(n%2)+1) := by change state.pc+4#64=_;rw [pc,plusPC]
  have p2 : s2.pc=pcAt (body n+5+5*(n/2)+2*(n%2)+2) := by change s1.pc+4#64=_;rw [p1,plusPC]
  have r1 : Runs image state s1 1 1 := Runs.ordinary (fetch_of_code image state (body n+5+5*(n/2)+2*(n%2)+0) (.base (.ADDI .x5 .x0 1)) (by omega) pc (by rw [finishWord (j:=0) lo hi (by decide)];rfl)) rfl
  have r2 : Runs image s1 s2 1 1 := Runs.ordinary (fetch_of_code image s1 _ (.base (.ADDI .x10 .x0 0)) (by omega) p1 (by rw [finishWord (j:=1) lo hi (by decide)];rfl)) rfl
  have done := (trace.thenDo r1 |>.thenDo r2).halt_success (fetch_of_code image s2 _ (.base .ECALL) (by omega) p2 (by rw [finishWord (j:=2) lo hi (by decide)];rfl)) rfl rfl (fuel-largeCycles n)
  dsimp only
  dsimp [largeCycles] at enough done ⊢
  rw [show fuel=(10+5*(n/2)+2*(n%2)+1+1)+(fuel-(13+5*(n/2)+2*(n%2))+1) by omega,done]
  exact ⟨rfl,rfl,by dsimp;omega⟩

end HermiteSVP.PairLayout
