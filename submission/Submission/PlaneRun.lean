import RiscvArtifact
import RiscvCandidate.Execution
import Submission.Input
import Submission.PlaneMath

namespace HermiteSVP.Plane

open Riscv RiscvCandidate RiscvZkvm.Rv64 ProgramInitialInput

private abbrev image := RiscvArtifact.image

/-- Read one input word through the exact byte-packing definition. -/
private theorem input_word {n : Nat} (basis : Basis n) (nle : n≤8) (index : Nat)
    (inside : index<1+n*n) :
    (riscvInitial image basis).getMem (BitVec.ofNat 64 (riscvInputBase+8*index))=
      (riscvInputWords basis)[index]?.getD 0 := by
  simp only [riscvInitial,MachineState.getMem_setReg]
  change BitVec.ofNat 64 _ = _
  apply Eq.trans ?_ (DimensionOne.from_bytes ((riscvInputWords basis)[index]?.getD 0))
  apply congrArg (BitVec.ofNat 64)
  apply Finset.sum_congr rfl
  intro j hj
  have jbound : j<8 := Finset.mem_range.mp hj
  have nbound : n*n≤64 := by nlinarith
  have address : (BitVec.ofNat 64 (riscvInputBase+8*index)).toNat=riscvInputBase+8*index := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    unfold riscvInputBase;omega
  rw [address]
  have inRange : riscvInputBase≤riscvInputBase+8*index+j ∧
      riscvInputBase+8*index+j<riscvInputBase+8*(1+n*n) := by omega
  simp only [inRange]
  have offset : riscvInputBase+8*index+j-riscvInputBase=8*index+j := by omega
  rw [offset]
  have div : (8*index+j)/8=index := by omega
  have mod : (8*index+j)%8=j := by omega
  simp [riscvInputByte,div,mod]

private theorem input_entry {n : Nat} (basis : Basis n) (nle : n≤8) (i j : Fin n) :
    (riscvInitial image basis).getMem
      (BitVec.ofNat 64 (riscvInputBase+8*(1+n*i.val+j.val)))=BitVec.ofInt 64 (basis i j) := by
  rw [input_word basis nle _ (by have h:=entry_index i j;omega),input_words_entry]
  rfl

/-- Both output paths write naturally aligned adjacent doublewords. -/
private theorem stored_pair (s : State) (r t : Reg) (p q : Word)
    (dst : s.getReg .x11 = 131072#64) (first : s.getReg r = p) (second : s.getReg t = q) :
    let s1 := execInstrBr s (.SD .x11 r 0)
    let s2 := execInstrBr s1 (.SD .x11 t 8)
    s2.getMem 131072#64 = p ∧ s2.getMem 131080#64 = q := by
  change ((s.setMem (s.getReg .x11 + 0#64) (s.getReg r)).setMem
      (s.getReg .x11 + 8#64) (s.getReg t)).getMem 131072#64 = p ∧
    ((s.setMem (s.getReg .x11 + 0#64) (s.getReg r)).setMem
      (s.getReg .x11 + 8#64) (s.getReg t)).getMem 131080#64 = q
  rw [dst, first, second]
  change ((s.setMem 131072#64 p).setMem 131080#64 q).getMem 131072#64 = p ∧
    ((s.setMem 131072#64 p).setMem 131080#64 q).getMem 131080#64 = q
  rw [MachineState.getMem_setMem_ne (by decide), MachineState.getMem_setMem_eq,
    MachineState.getMem_setMem_eq]; exact ⟨rfl, rfl⟩

/-- Turn an instruction trace ending at a successful HALT into the two output coordinates. -/
private theorem halted_output {s final : State} {steps cycles : Nat} {p q : Word}
    (trace : Runs image s final steps cycles) (halt : fetch image final = some (.base .ECALL))
    (call : final.getReg .x5 = 1) (status : final.getReg .x10 = 0)
    (mem : final.getMem 131072#64 = p ∧ final.getMem 131080#64 = q)
    (hs : steps + 1 ≤ 34) (hc : cycles + 1 ≤ 34) :
    let result := execute image 34 s
    result.exit = .success ∧ riscvOutputAt (riscvDimensionOutputBase 2) result.state = ![p.toInt, q.toInt]
      ∧ result.cycles ≤ 34 := by
  have finished := trace.halt_success halt call status (34 - (steps + 1))
  have result : execute image 34 s = {exit := .success, state := final, cycles := cycles + 1} := by
    convert finished using 2; omega
  rw [result]; refine ⟨rfl, ?_, hc⟩
  funext i; fin_cases i
  · change (readBuffer final 131072 8).toInt = p.toInt
    rw [Starter.readBuffer_word _ _ (by decide) (by decide)]
    exact congrArg BitVec.toInt mem.1
  · change (readBuffer final 131080 8).toInt = q.toInt
    rw [Starter.readBuffer_word _ _ (by decide) (by decide)]
    exact congrArg BitVec.toInt mem.2

/-- The range test leaves x10 zero on the column path. -/
private theorem column_path {start s : State} {steps cycles : Nat} {p q : Word}
    (prefixRun : Runs image start s steps cycles) (pc : s.pc = 0x105c)
    (dst : s.getReg .x11 = 131072#64) (first : s.getReg .x5 = p) (second : s.getReg .x7 = q)
    (status : s.getReg .x10 = 0) (hs : steps + 4 ≤ 34) (hc : cycles + 4 ≤ 34) :
    let result := execute image 34 start
    result.exit = .success ∧ riscvOutputAt (riscvDimensionOutputBase 2) result.state = ![p.toInt, q.toInt]
      ∧ result.cycles ≤ 34 := by
  let s1 := execInstrBr s (.SD .x11 .x5 0)
  let s2 := execInstrBr s1 (.SD .x11 .x7 8)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  have p1 : s1.pc = 0x1060 := by change s.pc + 4 = _; rw [pc]; rfl
  have p2 : s2.pc = 0x1064 := by change s1.pc + 4 = _; rw [p1]; rfl
  have p3 : s3.pc = 0x1068 := by change s2.pc + 4 = _; rw [p2]; rfl
  have st1 : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s 23 (.base (.SD .x11 .x5 0)) (by decide) pc rfl)
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = some s1
    rw [dst]; rfl
  have st2 : Runs image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 24 (.base (.SD .x11 .x7 8)) (by decide) p1 rfl)
    change (if accessValid (s.getReg .x11 + 8#64) 8 then some s2 else none) = some s2
    rw [dst]; rfl
  have call : Runs image s2 s3 1 1 := Runs.ordinary
    (fetch_of_code image s2 25 (.base (.ADDI .x5 .x0 1)) (by decide) p2 rfl) rfl
  exact halted_output (prefixRun.thenDo st1 |>.thenDo st2 |>.thenDo call)
    (fetch_of_code image s3 26 (.base .ECALL) (by decide) p3 rfl) rfl status
    (stored_pair _ _ _ _ _ dst first second) hs hc

/-- The second word of the output buffer is initially zero and has never been written. -/
private theorem determinant_path {start s : State} {steps cycles : Nat} {p : Word}
    (prefixRun : Runs image start s steps cycles) (pc : s.pc = 0x1048)
    (dst : s.getReg .x11 = 131072#64) (det : s.getReg .x18 = p) (zero : s.getMem 131080#64 = 0)
    (hs : steps + 4 ≤ 34) (hc : cycles + 4 ≤ 34) :
    let result := execute image 34 start
    result.exit = .success ∧ riscvOutputAt (riscvDimensionOutputBase 2) result.state = ![p.toInt, 0]
      ∧ result.cycles ≤ 34 := by
  let s1 := execInstrBr s (.SD .x11 .x18 0)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  let s3 := execInstrBr s2 (.ADDI .x5 .x0 1)
  have p1 : s1.pc = 0x104c := by change s.pc + 4 = _; rw [pc]; rfl
  have p2 : s2.pc = 0x1050 := by change s1.pc + 4 = _; rw [p1]; rfl
  have p3 : s3.pc = 0x1054 := by change s2.pc + 4 = _; rw [p2]; rfl
  have st : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s 18 (.base (.SD .x11 .x18 0)) (by decide) pc rfl)
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = some s1
    rw [dst]; rfl
  have clear : Runs image s1 s2 1 1 := Runs.ordinary
    (fetch_of_code image s1 19 (.base (.ADDI .x10 .x0 0)) (by decide) p1 rfl) rfl
  have call : Runs image s2 s3 1 1 := Runs.ordinary
    (fetch_of_code image s2 20 (.base (.ADDI .x5 .x0 1)) (by decide) p2 rfl) rfl
  have memory : s3.getMem 131072#64 = p ∧ s3.getMem 131080#64 = 0 := by
    change (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x18)).getMem 131072#64 = p ∧
      (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x18)).getMem 131080#64 = 0
    rw [dst, det]; change (s.setMem 131072#64 p).getMem 131072#64 = p ∧
      (s.setMem 131072#64 p).getMem 131080#64 = 0
    rw [MachineState.getMem_setMem_eq, MachineState.getMem_setMem_ne (by decide)]; exact ⟨rfl, zero⟩
  exact halted_output (prefixRun.thenDo st |>.thenDo clear |>.thenDo call)
    (fetch_of_code image s3 21 (.base .ECALL) (by decide) p3 rfl) rfl rfl memory hs hc

private theorem load_entries (B : Basis 2) (s0 : State) (pc0 : s0.pc = 0x1000)
    (src : s0.getReg .x10 = 65536#64) (dst0 : s0.getReg .x11 = 131072#64)
    (m0 : s0.getMem (s0.getReg .x10 + 8#64) = BitVec.ofInt 64 (B 0 0))
    (m1 : s0.getMem (s0.getReg .x10 + 16#64) = BitVec.ofInt 64 (B 0 1))
    (m2 : s0.getMem (s0.getReg .x10 + 24#64) = BitVec.ofInt 64 (B 1 0))
    (m3 : s0.getMem (s0.getReg .x10 + 32#64) = BitVec.ofInt 64 (B 1 1)) :
    ∃ s4, Runs image s0 s4 4 4 ∧ s4.pc = 0x1010 ∧ s4.getReg .x11 = 131072#64 ∧
      s4.getReg .x5 = BitVec.ofInt 64 (B 0 0) ∧ s4.getReg .x6 = BitVec.ofInt 64 (B 0 1) ∧
      s4.getReg .x7 = BitVec.ofInt 64 (B 1 0) ∧ s4.getReg .x8 = BitVec.ofInt 64 (B 1 1) ∧
      s4.getMem 131080#64 = s0.getMem 131080#64 := by
  let s1 := execInstrBr s0 (.LD .x5 .x10 8)
  have pc1 : s1.pc = 0x1004 := by change s0.pc + 4 = _; rw [pc0]; rfl
  have step0 : Runs image s0 s1 1 1 := by
    apply Runs.ordinary
      (fetch_of_code image s0 0 (.base (.LD .x5 .x10 8)) (by decide) pc0 rfl)
    change (if accessValid (s0.getReg .x10 + signExtend12 8) 8 then some s1 else none) = _
    rw [show s0.getReg .x10 = 65536#64 from src]; rfl
  let s2 := execInstrBr s1 (.LD .x6 .x10 16)
  have pc2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [pc1]; rfl
  have step1 : Runs image s1 s2 1 1 := by
    apply Runs.ordinary
      (fetch_of_code image s1 1 (.base (.LD .x6 .x10 16)) (by decide) pc1 rfl)
    change (if accessValid (s1.getReg .x10 + signExtend12 16) 8 then some s2 else none) = _
    rw [show s1.getReg .x10 = 65536#64 from src]; rfl
  let s3 := execInstrBr s2 (.LD .x7 .x10 24)
  have pc3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [pc2]; rfl
  have step2 : Runs image s2 s3 1 1 := by
    apply Runs.ordinary
      (fetch_of_code image s2 2 (.base (.LD .x7 .x10 24)) (by decide) pc2 rfl)
    change (if accessValid (s2.getReg .x10 + signExtend12 24) 8 then some s3 else none) = _
    rw [show s2.getReg .x10 = 65536#64 from src]; rfl
  let s4 := execInstrBr s3 (.LD .x8 .x10 32)
  have pc4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [pc3]; rfl
  have step3 : Runs image s3 s4 1 1 := by
    apply Runs.ordinary
      (fetch_of_code image s3 3 (.base (.LD .x8 .x10 32)) (by decide) pc3 rfl)
    change (if accessValid (s3.getReg .x10 + signExtend12 32) 8 then some s4 else none) = _
    rw [show s3.getReg .x10 = 65536#64 from src]; rfl
  have a : s4.getReg .x5 = BitVec.ofInt 64 (B 0 0) := m0
  have b : s4.getReg .x6 = BitVec.ofInt 64 (B 0 1) := by
    change s0.getMem (s1.getReg .x10 + 16#64) = _
    rw [show s1.getReg .x10 = s0.getReg .x10 from rfl]; exact m1
  have c : s4.getReg .x7 = BitVec.ofInt 64 (B 1 0) := by
    change s0.getMem (s2.getReg .x10 + 24#64) = _
    rw [show s2.getReg .x10 = s0.getReg .x10 from rfl]; exact m2
  have d : s4.getReg .x8 = BitVec.ofInt 64 (B 1 1) := by
    change s0.getMem (s3.getReg .x10 + 32#64) = _
    rw [show s3.getReg .x10 = s0.getReg .x10 from rfl]; exact m3
  exact ⟨s4, step0.thenDo step1 |>.thenDo step2 |>.thenDo step3, pc4, dst0, a, b, c, d, rfl⟩

set_option maxRecDepth 12000 in
private theorem product_registers (B : Basis 2) (s4 : State) (pc4 : s4.pc = 0x1010)
    (dst4 : s4.getReg .x11 = 131072#64)
    (a : s4.getReg .x5 = BitVec.ofInt 64 (B 0 0)) (b : s4.getReg .x6 = BitVec.ofInt 64 (B 0 1))
    (c : s4.getReg .x7 = BitVec.ofInt 64 (B 1 0)) (d : s4.getReg .x8 = BitVec.ofInt 64 (B 1 1)) :
    ∃ s8, Runs image s4 s8 4 16 ∧ s8.pc = 0x1020 ∧ s8.getReg .x11 = 131072#64 ∧
      s8.getReg .x5 = BitVec.ofInt 64 (B 0 0) ∧ s8.getReg .x7 = BitVec.ofInt 64 (B 1 0) ∧
      s8.getReg .x13 = BitVec.ofInt 64 (B 0 0) * BitVec.ofInt 64 (B 1 1) ∧
      s8.getReg .x14 = BitVec.ofInt 64 (B 0 1) * BitVec.ofInt 64 (B 1 0) ∧
      s8.getReg .x15 = rv64_mulh (BitVec.ofInt 64 (B 0 0)) (BitVec.ofInt 64 (B 1 1)) ∧
      s8.getReg .x16 = rv64_mulh (BitVec.ofInt 64 (B 0 1)) (BitVec.ofInt 64 (B 1 0)) ∧
      s8.getMem 131080#64 = s4.getMem 131080#64 := by
  let s5 := execInstrBr s4 (.MUL .x13 .x5 .x8)
  have pc5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [pc4]; rfl
  have step4 : Runs image s4 s5 1 4 := Runs.ordinary
    (fetch_of_code image s4 4 (.base (.MUL .x13 .x5 .x8)) (by decide) pc4 rfl) rfl
  let s6 := execInstrBr s5 (.MUL .x14 .x6 .x7)
  have pc6 : s6.pc = 0x1018 := by change s5.pc + 4 = _; rw [pc5]; rfl
  have step5 : Runs image s5 s6 1 4 := Runs.ordinary
    (fetch_of_code image s5 5 (.base (.MUL .x14 .x6 .x7)) (by decide) pc5 rfl) rfl
  let s7 := execInstrBr s6 (.MULH .x15 .x5 .x8)
  have pc7 : s7.pc = 0x101c := by change s6.pc + 4 = _; rw [pc6]; rfl
  have step6 : Runs image s6 s7 1 4 := Runs.ordinary
    (fetch_of_code image s6 6 (.base (.MULH .x15 .x5 .x8)) (by decide) pc6 rfl) rfl
  let s8 := execInstrBr s7 (.MULH .x16 .x6 .x7)
  have pc8 : s8.pc = 0x1020 := by change s7.pc + 4 = _; rw [pc7]; rfl
  have step7 : Runs image s7 s8 1 4 := Runs.ordinary
    (fetch_of_code image s7 7 (.base (.MULH .x16 .x6 .x7)) (by decide) pc7 rfl) rfl
  refine ⟨s8, step4.thenDo step5 |>.thenDo step6 |>.thenDo step7, pc8, dst4, a, c, ?_, ?_, ?_, ?_, rfl⟩
  · change s4.getReg .x5 * s4.getReg .x8 = _; rw [a, d]
  · change s4.getReg .x6 * s4.getReg .x7 = _; rw [b, c]
  · change rv64_mulh (s4.getReg .x5) (s4.getReg .x8) = _; rw [a, d]
  · change rv64_mulh (s4.getReg .x6) (s4.getReg .x7) = _; rw [b, c]

set_option maxRecDepth 12000 in
private theorem determinant_registers (B : Basis 2) (s8 : State) (pc8 : s8.pc = 0x1020)
    (dst8 : s8.getReg .x11 = 131072#64) (a : s8.getReg .x5 = BitVec.ofInt 64 (B 0 0))
    (c : s8.getReg .x7 = BitVec.ofInt 64 (B 1 0))
    (p : s8.getReg .x13 = BitVec.ofInt 64 (B 0 0) * BitVec.ofInt 64 (B 1 1))
    (q : s8.getReg .x14 = BitVec.ofInt 64 (B 0 1) * BitVec.ofInt 64 (B 1 0))
    (hp : s8.getReg .x15 = rv64_mulh (BitVec.ofInt 64 (B 0 0)) (BitVec.ofInt 64 (B 1 1)))
    (hq : s8.getReg .x16 = rv64_mulh (BitVec.ofInt 64 (B 0 1)) (BitVec.ofInt 64 (B 1 0))) :
    ∃ s13, Runs image s8 s13 5 5 ∧ s13.pc = 0x1034 ∧ s13.getReg .x18 = low B ∧
      s13.getReg .x19 = high B ∧ s13.getReg .x20 = (low B).sshiftRight 63 ∧
      s13.getReg .x11 = 131072#64 ∧ s13.getReg .x5 = BitVec.ofInt 64 (B 0 0) ∧
      s13.getReg .x7 = BitVec.ofInt 64 (B 1 0) ∧
      s13.getMem 131080#64 = s8.getMem 131080#64 := by
  let s9 := execInstrBr s8 (.SLTU .x17 .x13 .x14)
  have pc9 : s9.pc = 0x1024 := by change s8.pc + 4 = _; rw [pc8]; rfl
  have step8 : Runs image s8 s9 1 1 := Runs.ordinary
    (fetch_of_code image s8 8 (.base (.SLTU .x17 .x13 .x14)) (by decide) pc8 rfl) rfl
  let s10 := execInstrBr s9 (.SUB .x18 .x13 .x14)
  have pc10 : s10.pc = 0x1028 := by change s9.pc + 4 = _; rw [pc9]; rfl
  have step9 : Runs image s9 s10 1 1 := Runs.ordinary
    (fetch_of_code image s9 9 (.base (.SUB .x18 .x13 .x14)) (by decide) pc9 rfl) rfl
  let s11 := execInstrBr s10 (.SUB .x19 .x15 .x16)
  have pc11 : s11.pc = 0x102c := by change s10.pc + 4 = _; rw [pc10]; rfl
  have step10 : Runs image s10 s11 1 1 := Runs.ordinary
    (fetch_of_code image s10 10 (.base (.SUB .x19 .x15 .x16)) (by decide) pc10 rfl) rfl
  let s12 := execInstrBr s11 (.SUB .x19 .x19 .x17)
  have pc12 : s12.pc = 0x1030 := by change s11.pc + 4 = _; rw [pc11]; rfl
  have step11 : Runs image s11 s12 1 1 := Runs.ordinary
    (fetch_of_code image s11 11 (.base (.SUB .x19 .x19 .x17)) (by decide) pc11 rfl) rfl
  let s13 := execInstrBr s12 (.SRAI .x20 .x18 63)
  have pc13 : s13.pc = 0x1034 := by change s12.pc + 4 = _; rw [pc12]; rfl
  have step12 : Runs image s12 s13 1 1 := Runs.ordinary
    (fetch_of_code image s12 12 (.base (.SRAI .x20 .x18 63)) (by decide) pc12 rfl) rfl
  have lo : s13.getReg .x18 = low B := by
    change s8.getReg .x13 - s8.getReg .x14 = _; rw [p, q]; rfl
  have hi : s13.getReg .x19 = high B := by
    change s8.getReg .x15 - s8.getReg .x16 - (if (s8.getReg .x13).ult (s8.getReg .x14) then 1 else 0) = _
    rw [p, q, hp, hq]; rfl
  have sign : s13.getReg .x20 = (low B).sshiftRight 63 := by
    change (s13.getReg .x18).sshiftRight 63 = _; rw [lo]
  have dst13 : s13.getReg .x11 = 131072#64 := dst8
  have a13 : s13.getReg .x5 = BitVec.ofInt 64 (B 0 0) := a
  have c13 : s13.getReg .x7 = BitVec.ofInt 64 (B 1 0) := c
  have run := step8.thenDo step9 |>.thenDo step10 |>.thenDo step11 |>.thenDo step12
  exact ⟨s13, run, pc13, lo, hi, sign, dst13, a13, c13, rfl⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
/-- Compute the signed two-word determinant, test its magnitude against the balanced cutoff,
and account for every instruction along all three possible paths. -/
theorem run (B : Basis 2) (input : RiscvDimensionInput B) :
    let result := execute RiscvArtifact.image 34 (riscvDimensionInitial RiscvArtifact.image B)
    result.exit = .success ∧ riscvOutputAt (riscvDimensionOutputBase 2) result.state = chosen B ∧
      result.cycles ≤ 34 := by
  let s0 := riscvDimensionInitial image B
  have pc0 : s0.pc = 0x1000 := rfl
  have src : s0.getReg .x10 = 65536#64 := rfl
  have m0 : s0.getMem (s0.getReg .x10 + 8#64) = BitVec.ofInt 64 (B 0 0) := by
    change (riscvInitial image B).getMem _ = _; exact input_entry B (by decide) 0 0
  have m1 : s0.getMem (s0.getReg .x10 + 16#64) = BitVec.ofInt 64 (B 0 1) := by
    change (riscvInitial image B).getMem _ = _; exact input_entry B (by decide) 0 1
  have m2 : s0.getMem (s0.getReg .x10 + 24#64) = BitVec.ofInt 64 (B 1 0) := by
    change (riscvInitial image B).getMem _ = _; exact input_entry B (by decide) 1 0
  have m3 : s0.getMem (s0.getReg .x10 + 32#64) = BitVec.ofInt 64 (B 1 1) := by
    change (riscvInitial image B).getMem _ = _; exact input_entry B (by decide) 1 1
  obtain ⟨s4, loads, pc4, dst4, a, b, c, d, mem4⟩ := load_entries B s0 pc0 src rfl m0 m1 m2 m3
  obtain ⟨s8, products, pc8, dst8, a8, c8, p, q, hp, hq, mem8⟩ := product_registers B s4 pc4 dst4 a b c d
  obtain ⟨s13, ops, pc13, lo, hi, sign, dst13, a13, c13, mem13⟩ := determinant_registers B s8 pc8 dst8 a8 c8 p q hp hq
  have arithmetic := loads.thenDo products |>.thenDo ops
  have signed (i : Fin 2) : (BitVec.ofInt 64 (B i 0)).toInt = B i 0 := by
    have bound := input.2 i 0
    change (B i 0).natAbs < 4294967296 at bound
    apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega
  have untouched : s13.getMem 131080#64 = 0 := by
    rw [mem13, mem8, mem4]
    change BitVec.ofNat 64 (∑ j ∈ Finset.range 8,
      ((if 65536 ≤ 131080 + j ∧ 131080 + j < 65576 then riscvInputByte B (131080 + j - 65536)
        else if dataBase image ≤ 131080 + j then image.data[131080 + j - dataBase image]?.getD 0
        else 0) : BitVec 8).toNat * 2 ^ (8 * j)) = BitVec.ofNat 64 0
    apply congrArg (BitVec.ofNat 64)
    apply Finset.sum_eq_zero
    intro j hj
    have width := Finset.mem_range.mp hj
    have base : dataBase image = 68719476736 := rfl
    rw [if_neg (by omega), if_neg (by omega)]; simp
  let s14 := execInstrBr s13 (.BNE .x19 .x20 36)
  have checkHigh : Runs image s13 s14 1 1 := Runs.ordinary
    (fetch_of_code image s13 13 (.base (.BNE .x19 .x20 36)) (by decide) pc13 rfl) rfl
  have reg14 (r : Reg) : s14.getReg r = s13.getReg r := by
    dsimp only [s14, execInstrBr]; split <;> rfl
  have zero14 : s14.getMem 131080#64 = 0 := by
    dsimp only [s14, execInstrBr]; split <;> exact untouched
  by_cases highOK : high B = (low B).sshiftRight 63
  · have pc14 : s14.pc = 0x1038 := by
      simp [s14, execInstrBr, hi, sign, highOK, MachineState.setPC, pc13]
    let s15 := execInstrBr s14 (.SRAI .x21 .x18 23)
    let s16 := execInstrBr s15 (.ADDI .x21 .x21 724)
    let s17 := execInstrBr s16 (.SLTIU .x10 .x21 1448)
    let s18 := execInstrBr s17 (.BEQ .x10 .x0 24)
    have pc15 : s15.pc = 0x103c := by change s14.pc + 4 = _; rw [pc14]; rfl
    have pc16 : s16.pc = 0x1040 := by change s15.pc + 4 = _; rw [pc15]; rfl
    have pc17 : s17.pc = 0x1044 := by change s16.pc + 4 = _; rw [pc16]; rfl
    have shift : Runs image s14 s15 1 1 := Runs.ordinary
      (fetch_of_code image s14 14 (.base (.SRAI .x21 .x18 23)) (by decide) pc14 rfl) rfl
    have bias : Runs image s15 s16 1 1 := Runs.ordinary
      (fetch_of_code image s15 15 (.base (.ADDI .x21 .x21 724)) (by decide) pc15 rfl) rfl
    have compare : Runs image s16 s17 1 1 := Runs.ordinary
      (fetch_of_code image s16 16 (.base (.SLTIU .x10 .x21 1448)) (by decide) pc16 rfl) rfl
    have branch : Runs image s17 s18 1 1 := Runs.ordinary
      (fetch_of_code image s17 17 (.base (.BEQ .x10 .x0 24)) (by decide) pc17 rfl) rfl
    have leading := arithmetic.thenDo checkHigh |>.thenDo shift |>.thenDo bias |>.thenDo compare |>.thenDo branch
    have flag : s17.getReg .x10 = (if inWindow (low B) then 1 else 0) := by
      change (if ((s14.getReg .x18).sshiftRight 23 + 724#64).ult 1448#64 then 1 else 0) = _
      rw [reg14, lo]; rfl
    have reg18 (r : Reg) : s18.getReg r = s17.getReg r := by
      dsimp only [s18, execInstrBr]; split <;> rfl
    have dst : s18.getReg .x11 = 131072#64 := (reg18 _).trans ((reg14 _).trans dst13)
    by_cases lowOK : inWindow (low B) = true
    · have value : s17.getReg .x10 = 1 := by simpa only [lowOK, if_true] using flag
      have pc18 : s18.pc = 0x1048 := by
        simp [s18, execInstrBr, value, show s17.getReg .x0 = 0 from rfl, MachineState.setPC, pc17]
      have zero18 : s18.getMem 131080#64 = 0 := by
        dsimp only [s18, execInstrBr]; split <;> exact zero14
      have ok := determinant_path leading pc18 dst ((reg18 _).trans ((reg14 _).trans lo)) zero18
        (by decide) (by decide)
      simpa only [chosen, if_pos (show Small B from ⟨highOK, lowOK⟩)] using ok
    · have value : s17.getReg .x10 = 0 := by rw [flag, if_neg lowOK]
      have pc18 : s18.pc = 0x105c := by
        simp [s18, execInstrBr, value, show s17.getReg .x0 = 0 from rfl, MachineState.setPC, pc17, signExtend13]
      have ok := column_path leading pc18 dst ((reg18 _).trans ((reg14 _).trans a13))
        ((reg18 _).trans ((reg14 _).trans c13)) ((reg18 _).trans value) (by decide) (by decide)
      simpa only [chosen, if_neg (show ¬Small B from fun h => lowOK h.2), signed] using ok
  · have pc14 : s14.pc = 0x1058 := by
      simp [s14, execInstrBr, hi, sign, highOK, MachineState.setPC, pc13, signExtend13]
    let ready := execInstrBr s14 (.ADDI .x10 .x0 0)
    have pcReady : ready.pc = 0x105c := by change s14.pc + 4 = _; rw [pc14]; rfl
    have clear : Runs image s14 ready 1 1 := Runs.ordinary
      (fetch_of_code image s14 22 (.base (.ADDI .x10 .x0 0)) (by decide) pc14 rfl) rfl
    have ok := column_path (arithmetic.thenDo checkHigh |>.thenDo clear) pcReady
      ((reg14 _).trans dst13) ((reg14 _).trans a13) ((reg14 _).trans c13) rfl (by decide) (by decide)
    simpa only [chosen, if_neg (show ¬Small B from fun h => highOK h.1), signed] using ok

end HermiteSVP.Plane
