import Submission.Table
import RiscvCandidate.Execution
import RiscvCandidate.ProgramInitialInput

set_option maxRecDepth 20000

namespace HermiteSVP.PairLayout
open Riscv RiscvCandidate RiscvZkvm.Rv64

private abbrev image := FirstColumnCopy.image
private theorem selectorWord {i : Nat} (h : i<4) : image.code[3084+i]? = header[i]? := by
  have hh : FirstColumnCopy.header.length=10 := rfl
  have ht : FirstColumnCopy.table.length=3072 := List.length_ofFn
  change (FirstColumnCopy.header ++ (FirstColumnCopy.table ++ (([0x513,0x73] ++ header) ++ blocks.flatten)))[3084+i]? = _
  rw [List.getElem?_append_right (by omega), hh, List.getElem?_append_right (by omega),ht,
    List.getElem?_append_left (by change 3084+i-10-3072<6;omega),
    List.getElem?_append_right (by change 2 ≤ 3084+i-10-3072;omega),show ([0x513,0x73] : List (BitVec 32)).length = 2 by rfl,
    show 3084+i-10-3072-2=i by omega]

def tableBase : Nat := 68719472640
private def dataWord (n : Nat) := N (∑ j ∈ Finset.range 8,
  (image.data[8*n+j]?.getD 0).toNat * 2^(8*j))

private def bytes (n : Fin 512) := List.ofFn (n := 8) fun j =>
  (pcAt (entry n)).extractLsb' (8*j.val) 8

private def packed := (List.finRange 512).flatMap bytes

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem packed_eq : image.data = packed := by rfl

private theorem tableChecked (n : Fin 512) : dataWord n=pcAt (entry n) := by
  unfold dataWord
  apply Eq.trans ?_ (DimensionOne.from_bytes _)
  apply congrArg N
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : j<8 := Finset.mem_range.mp hj
  have inside : n.val<(List.finRange 512).length := by simpa using n.isLt
  rw [packed_eq, packed, ProgramInitialInput.flatMap_get (List.finRange 512) bytes 8
    (by intro p hp;exact List.length_ofFn) n j inside hj']
  have bnd : j<(bytes ((List.finRange 512)[n.val])).length := by simpa only [bytes,List.length_ofFn] using hj'
  rw [List.getElem?_eq_getElem bnd]
  simp only [Option.getD_some, bytes, List.getElem_ofFn,List.getElem_finRange,Fin.coe_cast]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
private theorem facts (n : Nat) (hi : n ≤ 511) :
    (N n <<< 3)=N (8*n) ∧ (N tableBase + N (8*n))=N (tableBase+8*n) ∧
    accessValid (N (tableBase+8*n)) 8=true ∧ pcAt (entry n) &&& ~~~1#64 = pcAt (entry n) := by
  have finite : ∀ k : Fin 512, (N k.val <<< 3)=N (8*k.val) ∧ (N tableBase + N (8*k.val))=N (tableBase+8*k.val) ∧
    accessValid (N (tableBase+8*k.val)) 8=true ∧ pcAt (entry k) &&& ~~~1#64=pcAt (entry k) := by decide
  exact finite ⟨n,by omega⟩

set_option maxRecDepth 20000 in
private theorem dataLength : image.data.length = 4096 := by
  change RiscvArtifact.image.data.length=4096
  rfl

private theorem dataBaseEq : dataBase image=tableBase := by unfold dataBase;rw [dataLength];rfl

private theorem tableRead {n : Nat} (b : Basis n) (hi : n≤511) :
    (riscvDimensionInitial image b).getMem (N (tableBase+8*n)) = pcAt (entry n) := by
  apply Eq.trans ?_ (tableChecked ⟨n,by omega⟩)
  have hn := Nat.mul_le_mul hi hi
  have addr : (N (tableBase+8*n)).toNat = tableBase+8*n := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt];unfold tableBase;omega
  unfold riscvDimensionInitial;split <;>
    simp only [riscvInitial,MachineState.getMem_setReg] <;> change N _ = N _ <;>
    apply congrArg N <;> apply Finset.sum_congr rfl <;> intro j inside <;>
    rw [addr] <;>
    rw [if_neg (by unfold riscvInputBase tableBase;omega),if_pos (by rw [dataBaseEq];omega),dataBaseEq,
      show tableBase+8*n+j-tableBase=8*n+j by omega]

private theorem regs0 (s : State) (r : Reg) (different : r ≠ .x0) :
    (execInstrBr s (.JAL .x0 12336)).getReg r = s.getReg r := by
  rw [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ different.symm]

private theorem mem0 (s : State) : (execInstrBr s (.JAL .x0 12336)).mem=s.mem := rfl

private theorem regs1 (s : State) (r : Reg) (different : r ≠ .x6) :
    (execInstrBr s (.SLLI .x6 .x12 3)).getReg r = s.getReg r := by
  rw [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ different.symm]

private theorem mem1 (s : State) : (execInstrBr s (.SLLI .x6 .x12 3)).mem=s.mem := rfl

private theorem regs2 (s : State) (r : Reg) (different : r ≠ .x8) :
    (execInstrBr s (.ADD .x8 .x2 .x6)).getReg r = s.getReg r := by
  rw [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ different.symm]

private theorem mem2 (s : State) : (execInstrBr s (.ADD .x8 .x2 .x6)).mem=s.mem := rfl

private theorem regs3 (s : State) (r : Reg) (different : r ≠ .x8) :
    (execInstrBr s (.LD .x8 .x8 0)).getReg r = s.getReg r := by
  rw [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ different.symm]

private theorem mem3 (s : State) : (execInstrBr s (.LD .x8 .x8 0)).mem=s.mem := rfl

private theorem regs4 (s : State) (r : Reg) (different : r ≠ .x0) :
    (execInstrBr s (.JALR .x0 .x8 0)).getReg r = s.getReg r := by
  rw [execInstrBr,MachineState.getReg_setPC,MachineState.getReg_setReg_ne _ _ _ _ different.symm]

private theorem mem4 (s : State) : (execInstrBr s (.JALR .x0 .x8 0)).mem=s.mem := rfl

set_option maxHeartbeats 3500000 in
private theorem selectState {n : Nat} (s : State) (hi : n≤511)
    (pc : s.pc=0x1000) (reg : s.getReg .x12=N n) (sp : s.getReg .x2=N tableBase)
    (word : s.getMem (N (tableBase+8*n)) = pcAt (entry n)) :
    ∃ t,Runs image s t 5 5 ∧ t.pc=pcAt (entry n) ∧
      t.getReg .x10=s.getReg .x10 ∧ t.getReg .x11=s.getReg .x11 ∧ t.getReg .x12=s.getReg .x12 ∧ t.getReg .x6=N (8*n) ∧ t.mem=s.mem := by
  let first:=execInstrBr s (.JAL .x0 12336)
  let s1:=execInstrBr first (.SLLI .x6 .x12 3)
  let s2:=execInstrBr s1 (.ADD .x8 .x2 .x6)
  let s3:=execInstrBr s2 (.LD .x8 .x8 0)
  let s4:=execInstrBr s3 (.JALR .x0 .x8 0)
  have branchPC : first.pc=pcAt 3084 := by change s.pc+signExtend21 12336=_;rw [pc];rfl
  have rr : Runs image s first 1 1 := Runs.ordinary (fetch_of_code image s 0 _ (by decide) pc rfl) rfl
  have p1 : s1.pc=pcAt 3085 := by change first.pc+4#64=_;rw [branchPC,plusPC]
  have p2 : s2.pc=pcAt 3086 := by change s1.pc+4#64=_;rw [p1,plusPC]
  have p3 : s3.pc=pcAt 3087 := by change s2.pc+4#64=_;rw [p2,plusPC]
  obtain ⟨scale,addr,valid,aligned⟩:=facts n hi
  have sp1 : first.getReg .x2 = s.getReg .x2 := rfl
  have dim1 : first.getReg .x12 = s.getReg .x12 := rfl
  have sp2 : s1.getReg .x2 = first.getReg .x2 := rfl
  have stride1 : s1.getReg .x6 = N (8*n) := by change (first.getReg .x12 <<< 3) = _;rw [dim1,reg,scale]
  have base : s2.getReg .x8=N (tableBase+8*n) := by change s1.getReg .x2+s1.getReg .x6=_;rw [sp2,sp1,sp,stride1,addr]
  have load : s3.getReg .x8=pcAt (entry n) := by change s.getMem (s2.getReg .x8+0#64)=_;rw [base,BitVec.add_zero];exact word
  have selected : s4.pc=pcAt (entry n) := by change (s3.getReg .x8+0#64) &&& ~~~1#64=_;rw [load,BitVec.add_zero,aligned]
  have r1 : Runs image first s1 1 1 := Runs.ordinary (fetch_of_code image first 3084 (.base (.SLLI .x6 .x12 3)) (by decide) branchPC (by rw [selectorWord (i:=0) (by decide)];rfl)) rfl
  have r2 : Runs image s1 s2 1 1 := Runs.ordinary (fetch_of_code image s1 3085 (.base (.ADD .x8 .x2 .x6)) (by decide) p1 (by rw [selectorWord (i:=1) (by decide)];rfl)) rfl
  have r3 : Runs image s2 s3 1 1 := by
    apply Runs.ordinary (fetch_of_code image s2 3086 (.base (.LD .x8 .x8 0)) (by decide) p2 (by rw [selectorWord (i:=2) (by decide)];rfl))
    change (if accessValid (s2.getReg .x8+0#64) 8 then some s3 else none)=_
    rw [base,BitVec.add_zero,valid];rfl
  have r4 : Runs image s3 s4 1 1 := Runs.ordinary (fetch_of_code image s3 3087 (.base (.JALR .x0 .x8 0)) (by decide) p3 (by rw [selectorWord (i:=3) (by decide)];rfl)) rfl
  have stride : s4.getReg .x6 = N (8*n) := by
    calc s4.getReg .x6 = s3.getReg .x6 := regs4 s3 .x6 (by decide)
      _ = s2.getReg .x6 := regs3 s2 .x6 (by decide)
      _ = s1.getReg .x6 := regs2 s1 .x6 (by decide)
      _ = N (8*n) := stride1
  refine ⟨s4,rr.thenDo r1 |>.thenDo r2 |>.thenDo r3 |>.thenDo r4,selected,?_,?_,?_,stride,?_⟩
  · calc s4.getReg .x10 = s3.getReg .x10 := regs4 s3 .x10 (by decide)
      _ = s2.getReg .x10 := regs3 s2 .x10 (by decide)
      _ = s1.getReg .x10 := regs2 s1 .x10 (by decide)
      _ = first.getReg .x10 := regs1 first .x10 (by decide)
      _ = s.getReg .x10 := regs0 s .x10 (by decide)
  · calc s4.getReg .x11 = s3.getReg .x11 := regs4 s3 .x11 (by decide)
      _ = s2.getReg .x11 := regs3 s2 .x11 (by decide)
      _ = s1.getReg .x11 := regs2 s1 .x11 (by decide)
      _ = first.getReg .x11 := regs1 first .x11 (by decide)
      _ = s.getReg .x11 := regs0 s .x11 (by decide)
  · calc s4.getReg .x12 = s3.getReg .x12 := regs4 s3 .x12 (by decide)
      _ = s2.getReg .x12 := regs3 s2 .x12 (by decide)
      _ = s1.getReg .x12 := regs2 s1 .x12 (by decide)
      _ = first.getReg .x12 := regs1 first .x12 (by decide)
      _ = s.getReg .x12 := regs0 s .x12 (by decide)
  · calc s4.mem = s3.mem := mem4 s3
      _ = s2.mem := mem3 s2
      _ = s1.mem := mem2 s1
      _ = first.mem := mem1 first
      _ = s.mem := mem0 s

theorem select {n : Nat} (b : Basis n) (hi : n≤511) :
    let s:=riscvDimensionInitial image b
    ∃ t,Runs image s t 5 5 ∧ t.pc=pcAt (entry n) ∧
      t.getReg .x10=s.getReg .x10 ∧ t.getReg .x11=s.getReg .x11 ∧ t.getReg .x12=s.getReg .x12 ∧ t.getReg .x6=N (8*n) ∧ t.mem=s.mem := by
  dsimp only
  let s:=riscvDimensionInitial image b
  have pc : s.pc=0x1000 := by unfold s riscvDimensionInitial;split <;> rfl
  have reg : s.getReg .x12=N n := by unfold s riscvDimensionInitial;split <;> rfl
  have sp : s.getReg .x2=N tableBase := by unfold s riscvDimensionInitial;split <;> change N (dataBase image)=_ <;> rw [dataBaseEq]
  exact selectState s hi pc reg sp (tableRead b hi)

end HermiteSVP.PairLayout
