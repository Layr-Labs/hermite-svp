import Submission.Table
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy
open Riscv RiscvCandidate RiscvZkvm.Rv64

theorem plusPC (p : Nat) : pcAt p + 4#64 = pcAt (p+1) := by
  change N _ + N 4 = N _;rw [←BitVec.ofNat_add];apply congrArg N;omega

def tableBase : Nat := 68719475696
private def dataWord (n : Nat) := N (∑ j ∈ Finset.range 8,
  (image.data[8*n+j]?.getD 0).toNat * 2^(8*j))

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
private theorem tableChecked : ∀ n : Fin 129, dataWord n=pcAt (body n) := by decide

private theorem facts (n : Nat) (hi : n ≤ 128) :
    (N n <<< 3)=N (8*n) ∧ (N tableBase + N (8*n))=N (tableBase+8*n) ∧
    accessValid (N (tableBase+8*n)) 8=true ∧ pcAt (body n) &&& ~~~1#64 = pcAt (body n) := by
  have finite : ∀ k : Fin 129, (N k.val <<< 3)=N (8*k.val) ∧ (N tableBase + N (8*k.val))=N (tableBase+8*k.val) ∧
    accessValid (N (tableBase+8*k.val)) 8=true ∧ pcAt (body k) &&& ~~~1#64=pcAt (body k) := by decide
  exact finite ⟨n,by omega⟩

set_option maxRecDepth 12000 in
private theorem dataBaseEq : dataBase image=tableBase := by rfl

private theorem tableRead {n : Nat} (b : Basis n) (hi : n≤128) :
    (riscvDimensionInitial image b).getMem (N (tableBase+8*n)) = pcAt (body n) := by
  apply Eq.trans ?_ (tableChecked ⟨n,by omega⟩)
  have hn := Nat.mul_le_mul hi hi
  have addr : (N (tableBase+8*n)).toNat = tableBase+8*n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt];unfold tableBase;omega
  unfold riscvDimensionInitial;split <;>
    simp only [riscvInitial,MachineState.getMem_setReg] <;> change N _ = N _ <;>
    apply congrArg N <;> apply Finset.sum_congr rfl <;> intro j inside <;>
    rw [addr] <;>
    rw [if_neg (by unfold riscvInputBase tableBase;omega),if_pos (by rw [dataBaseEq];omega),dataBaseEq,
      show tableBase+8*n+j-tableBase=8*n+j by omega]

theorem init {n : Nat} (b : Basis n) (hi : n≤128) :
    let s:=riscvDimensionInitial image b
    ∃ t,Runs image s t 4 4 ∧ t.pc=pcAt (body n) ∧
      t.getReg .x10=s.getReg .x10 ∧ t.getReg .x11=s.getReg .x11 ∧ t.mem=s.mem := by
  dsimp only
  let s:=riscvDimensionInitial image b
  let s1:=execInstrBr s (.SLLI .x6 .x12 3)
  let s2:=execInstrBr s1 (.ADD .x6 .x2 .x6)
  let s3:=execInstrBr s2 (.LD .x8 .x6 0)
  let s4:=execInstrBr s3 (.JALR .x0 .x8 0)
  have pc : s.pc=0x1000 := by unfold s riscvDimensionInitial;split <;> rfl
  have reg : s.getReg .x12=N n := by unfold s riscvDimensionInitial;split <;> rfl
  have sp : s.getReg .x2=N tableBase := by unfold s riscvDimensionInitial;split <;> change N (dataBase image)=_ <;> rw [dataBaseEq]
  have p1 : s1.pc=0x1004 := by change s.pc+4=_;rw [pc];rfl
  have p2 : s2.pc=0x1008 := by change s1.pc+4=_;rw [p1];rfl
  have p3 : s3.pc=0x100c := by change s2.pc+4=_;rw [p2];rfl
  obtain ⟨scale,addr,valid,aligned⟩:=facts n hi
  have base : s2.getReg .x6=N (tableBase+8*n) := by change s.getReg .x2+(s.getReg .x12 <<< 3)=_;rw [sp,reg,scale,addr]
  have load : s3.getReg .x8=pcAt (body n) := by change s.getMem (s2.getReg .x6+0#64)=_;rw [base,BitVec.add_zero];exact tableRead b hi
  have selected : s4.pc=pcAt (body n) := by change (s3.getReg .x8+0#64) &&& ~~~1#64=_;rw [load,BitVec.add_zero,aligned]
  have r1 : Runs image s s1 1 1 := Runs.ordinary (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl
  have r2 : Runs image s1 s2 1 1 := Runs.ordinary (fetch_of_code image s1 1 (.base (.ADD .x6 .x2 .x6)) (by decide) p1 rfl) rfl
  have r3 : Runs image s2 s3 1 1 := by
    apply Runs.ordinary (fetch_of_code image s2 2 (.base (.LD .x8 .x6 0)) (by decide) p2 rfl)
    change (if accessValid (s2.getReg .x6+0#64) 8 then some s3 else none)=_
    rw [base,BitVec.add_zero,valid];rfl
  have r4 : Runs image s3 s4 1 1 := Runs.ordinary (fetch_of_code image s3 3 (.base (.JALR .x0 .x8 0)) (by decide) p3 rfl) rfl
  exact ⟨s4,r1.thenDo r2 |>.thenDo r3 |>.thenDo r4,selected,rfl,rfl,rfl⟩

end HermiteSVP.FirstColumnCopy
