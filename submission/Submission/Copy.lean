import Submission.Input
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- Copy an optional leading row, then process two rows per branch. Both stores
in a pair use offsets from the same output pointer. -/
def image : Image := ⟨[
  0x00361313, -- slli t1, a2, 3
  0x00167293, -- andi t0, a2, 1
  0x00658633, -- add  a2, a1, t1
  0x00028a63, -- beq  t0, zero, pairs
  0x00853383, -- ld   t2, 8(a0)
  0x0075b023, -- sd   t2, 0(a1)
  0x00650533, -- add  a0, a0, t1
  0x00858593, -- addi a1, a1, 8
  0x00853383, -- ld   t2, 8(a0)
  0x0075b023, -- sd   t2, 0(a1)
  0x00650533, -- add  a0, a0, t1
  0x00853383, -- ld   t2, 8(a0)
  0x0075b423, -- sd   t2, 8(a1)
  0x00650533, -- add  a0, a0, t1
  0x01058593, -- addi a1, a1, 16
  0xfec592e3, -- bne  a1, a2, pairs
  0x00100293, -- addi t0, zero, 1
  0x00000513, -- addi a0, zero, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := riscvInputBase + 8 * (1 + n * row)
private def destination (n row : Nat) := riscvDimensionOutputBase n + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (hn : n ≤ 1024) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hprod := Nat.mul_le_mul (le_refl n) hi.le
  unfold source destination riscvDimensionOutputBase riscvInputBase riscvOutputBase riscvMaxDimension MEMORY_BYTES
  by_cases hs : n ≤ 8
  · rw [if_pos hs]
    have := Nat.mul_le_mul hs hs
    omega
  · rw [if_neg hs]
    have := Nat.mul_le_mul hn hn
    omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination riscvDimensionOutputBase riscvOutputBase
  split <;> omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {n i j : Nat} (hn : n ≤ 1024) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds hn hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem destination_fits {n row : Nat} (hn : n ≤ 1024) (hr : row ≤ n) :
    destination n row < 2 ^ 64 := by
  unfold destination riscvDimensionOutputBase riscvOutputBase
  split <;> omega

/-- Register and memory invariants after `index` coordinates have been copied.
`base` is the coordinate addressed by the output pointer. The first store of a
pair leaves it pointing to that row for the second store at offset eight. -/
private structure AtRow (n index base : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (riscvInputBase + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n base)
  endPtr : s.getReg .x12 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i

private theorem copy_one {n index base pos : Nat} {input : Fin n → Word} {s : State}
    (hn : n ≤ 1024) (hi : index < n) (row : AtRow n index base input s)
    (startPC : s.pc = word (4096 + 4 * pos)) (bounded : pos + 3 < 2 ^ 40)
    (offset : BitVec 12) (target : s.getReg .x11 + signExtend12 offset = word (destination n index))
    (loadWord : (image.code[pos]?).bind decodeInstruction = some (.base (.LD .x7 .x10 8)))
    (storeWord : (image.code[pos+1]?).bind decodeInstruction = some (.base (.SD .x11 .x7 offset)))
    (addWord : (image.code[pos+2]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6))) :
    ∃ next, Runs image s next 3 3 ∧ AtRow n (index + 1) base input next ∧
      next.pc = word (4096 + 4 * (pos + 3)) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 offset)
  let next := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have pcPlus (p : Nat) : word (4096 + 4 * p) + 4 = word (4096 + 4 * (p + 1)) := by
    change word _ + word 4 = _; rw [← BitVec.ofNat_add]; apply congrArg word; omega
  have at1 : s1.pc = word (4096 + 4 * (pos + 1)) := by change s.pc + 4 = _; rw [startPC, pcPlus]
  have at2 : s2.pc = word (4096 + 4 * (pos + 2)) := by change s1.pc + 4 = _; rw [at1, pcPlus]
  have at3 : next.pc = word (4096 + 4 * (pos + 3)) := by change s2.pc + 4 = _; rw [at2, pcPlus]
  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds hn hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source riscvInputBase; omega
  have storeOK : accessValid (s1.getReg .x11 + signExtend12 offset) 8 = true := by
    change accessValid (s.getReg .x11 + signExtend12 offset) 8 = true
    rw [target]; exact access_word inMemory (destination_aligned _ _)
  have load : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s pos _ (by omega) startPC loadWord)
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : Runs image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 (pos+1) _ (by omega) at1 storeWord)
    change (if accessValid (s1.getReg .x11 + signExtend12 offset) 8 then some s2 else none) = _
    rw [storeOK]; rfl
  have advance : Runs image s2 next 1 1 := Runs.ordinary
    (fetch_of_code image s2 (pos+2) _ (by omega) at2 addWord) rfl
  refine ⟨next, load.thenDo store |>.thenDo advance, ?_, at3⟩
  have nextMem (a : Word) : next.getMem a = if a = word (destination n index) then
      input ⟨index, hi⟩ else s.getMem a := by
    change (s.setMem (s.getReg .x11 + signExtend12 offset) (s.getMem (s.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, target, srcWord, row.inputs ⟨index, hi⟩]
  refine ⟨row.stride, ?_, row.dst, row.endPtr, ?_, ?_⟩
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i; rw [nextMem, if_neg (read_write_separate hn i.isLt hi), row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
    · have bound := (address_bounds hn hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne, row.outputs i (by omega)]

private theorem advance_output {n index base pos : Nat} {input : Fin n → Word} {s : State}
    (row : AtRow n index base input s) (startPC : s.pc = word (4096 + 4 * pos))
    (bounded : pos < 2 ^ 40) (offset : BitVec 12)
    (target : s.getReg .x11 + signExtend12 offset = word (destination n index))
    (decoded : (image.code[pos]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 offset))) :
    ∃ next, Runs image s next 1 1 ∧ AtRow n index index input next ∧
      next.pc = word (4096 + 4 * (pos + 1)) := by
  let next := execInstrBr s (.ADDI .x11 .x11 offset)
  refine ⟨next, Runs.ordinary (fetch_of_code image s pos _ bounded startPC decoded) rfl,
    ⟨row.stride, row.src, target, row.endPtr, row.inputs, row.outputs⟩, ?_⟩
  change s.pc + word 4 = _
  rw [startPC, ← BitVec.ofNat_add]; apply congrArg word; omega

private theorem branch_preserves {n index base : Nat} {input : Fin n → Word} {s : State}
    (row : AtRow n index base input s) (pc : Word) : AtRow n index base input (s.setPC pc) :=
  ⟨row.stride, row.src, row.dst, row.endPtr, row.inputs, row.outputs⟩

/-- Eight instructions copy two coordinates. The branch goes to the halt sequence
once the output pointer is equal to the end pointer. -/
private theorem pair_step {n index : Nat} {input : Fin n → Word} {s : State}
    (hn : n ≤ 1024) (hi : index + 2 ≤ n) (row : AtRow n index index input s)
    (pc : s.pc = 0x1020) :
    ∃ next, Runs image s next 8 8 ∧ AtRow n (index + 2) (index + 2) input next ∧
      next.pc = if index + 2 < n then 0x1020 else 0x1040 := by
  obtain ⟨middle, first, row1, pc1⟩ := copy_one (pos := 8) hn (by omega) row pc (by decide) 0
    (by change s.getReg .x11 + 0#64 = _; rw [BitVec.add_zero, row.dst]) rfl rfl rfl
  obtain ⟨written, second, row2, pc2⟩ := copy_one (pos := 11) hn (by omega) row1 pc1 (by decide) 8
    (by change middle.getReg .x11 + word 8 = _; rw [row1.dst, ← BitVec.ofNat_add];
        apply congrArg word; unfold destination; omega) rfl rfl rfl
  obtain ⟨bumped, advance, row3, pc3⟩ := advance_output (pos := 14) row2 pc2 (by decide) 16
    (by change written.getReg .x11 + word 16 = _; rw [row2.dst, ← BitVec.ofNat_add];
        apply congrArg word; unfold destination; omega) rfl
  let next := execInstrBr bumped (.BNE .x11 .x12 (-28))
  have branch : Runs image bumped next 1 1 := Runs.ordinary
    (fetch_of_code image bumped 15 (.base (.BNE .x11 .x12 (-28))) (by decide) pc3 rfl) rfl
  refine ⟨next, first.thenDo second |>.thenDo advance |>.thenDo branch, ?_, ?_⟩
  · dsimp only [next, execInstrBr]; split <;> exact branch_preserves row3 _
  · by_cases more : index + 2 < n
    · have ne : word (destination n (index + 2)) ≠ word (destination n n) :=
        encoded_ne (destination_fits hn more.le) (destination_fits hn (le_refl n))
          (by unfold destination; omega)
      simp [next, execInstrBr, row3.dst, row3.endPtr, ne, more, MachineState.setPC, pc3, signExtend13, word]
    · have done : index + 2 = n := by omega
      simp [next, execInstrBr, row3.dst, row3.endPtr, done, MachineState.setPC, pc3, word]

private theorem copy_pairs {n start : Nat} {input : Fin n → Word} {s : State}
    (hn : n ≤ 1024) (hs : start < n) (row : AtRow n start start input s) (pc : s.pc = 0x1020)
    (k : Nat) (hk : start + 2*k ≤ n) :
    ∃ next, Runs image s next (8*k) (8*k) ∧ AtRow n (start + 2*k) (start + 2*k) input next ∧
      next.pc = if start + 2*k < n then 0x1020 else 0x1040 := by
  induction k with
  | zero => exact ⟨s, Runs.zero _ _, row, by simpa [hs] using pc⟩
  | succ k ih =>
    obtain ⟨middle, prev, row', pc'⟩ := ih (by omega)
    rw [if_pos (by omega)] at pc'
    obtain ⟨next, step, row'', nextPC⟩ := pair_step hn (by omega) row' pc'
    refine ⟨next, ?_, ?_, ?_⟩
    · simpa only [Nat.mul_succ] using prev.thenDo step
    · simpa only [Nat.mul_succ, ← Nat.add_assoc] using row''
    · simpa only [Nat.mul_succ, ← Nat.add_assoc] using nextPC

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    (hn : SupportedDimension n) (enough : 4 * n + 7 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word riscvInputBase)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      result.cycles = 4 * n + 7 := by
  let s1 := execInstrBr s (.SLLI .x6 .x12 3)
  let s2 := execInstrBr s1 (.ANDI .x5 .x12 1)
  let s3 := execInstrBr s2 (.ADD .x12 .x11 .x6)
  let s4 := execInstrBr s3 (.BEQ .x5 .x0 20)
  have p1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have p2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [p1]; rfl
  have p3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [p2]; rfl
  have init1 : Runs image s s1 1 1 := Runs.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl
  have init2 : Runs image s1 s2 1 1 := Runs.ordinary
    (fetch_of_code image s1 1 (.base (.ANDI .x5 .x12 1)) (by decide) p1 rfl) rfl
  have init3 : Runs image s2 s3 1 1 := Runs.ordinary
    (fetch_of_code image s2 2 (.base (.ADD .x12 .x11 .x6)) (by decide) p2 rfl) rfl
  have init4 : Runs image s3 s4 1 1 := Runs.ordinary
    (fetch_of_code image s3 3 (.base (.BEQ .x5 .x0 20)) (by decide) p3 rfl) rfl
  have entry := init1.thenDo init2 |>.thenDo init3 |>.thenDo init4
  have parity : s3.getReg .x5 = word (n % 2) := by
    change s.getReg .x12 &&& word 1 = _
    rw [count]; apply BitVec.eq_of_toNat_eq
    simp [word, BitVec.toNat_and, BitVec.toNat_ofNat]
    omega
  have zero : s3.getReg .x0 = 0 := rfl
  have row3 : AtRow n 0 0 input s3 := by
    refine ⟨?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega)⟩
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · change s.getReg .x11 + (s.getReg .x12 <<< 3) = _
      rw [dst, count, stride_shift, ← BitVec.ofNat_add]; rfl
  have row4 : AtRow n 0 0 input s4 := by
    dsimp only [s4, execInstrBr]; split <;> exact branch_preserves row3 _
  obtain ⟨start, prefixRun, startRow, startPC⟩ :
      ∃ start, Runs image s4 start (4*(n%2)) (4*(n%2)) ∧
        AtRow n (n%2) (n%2) input start ∧ start.pc = 0x1020 := by
    by_cases even : n % 2 = 0
    · rw [even]; refine ⟨s4, Runs.zero _ _, row4, ?_⟩
      simp [s4, execInstrBr, parity, even, zero, MachineState.setPC, p3, signExtend13, word]
    · have odd : n % 2 = 1 := by omega
      have firstPC : s4.pc = 0x1010 := by
        simp [s4, execInstrBr, parity, odd, zero, MachineState.setPC, p3, word]
      obtain ⟨written, first, row', pc'⟩ := copy_one (pos := 4) hn.2 (by have := hn.1; omega)
        row4 firstPC (by decide) 0
        (by change s4.getReg .x11 + 0#64 = _; rw [BitVec.add_zero, row4.dst]) rfl rfl rfl
      obtain ⟨start, bump, startRow, startPC⟩ := advance_output (pos := 7) row' pc' (by decide) 8
        (by change written.getReg .x11 + word 8 = _; rw [row'.dst, ← BitVec.ofNat_add];
            apply congrArg word; unfold destination; omega) rfl
      rw [odd]; exact ⟨start, first.thenDo bump, startRow, startPC⟩
  have divMod : n % 2 + 2*(n/2) = n := by omega
  obtain ⟨finish, pairs, copied, afterLoop⟩ := copy_pairs hn.2 (by have := hn.1; omega)
    startRow startPC (n/2) (by omega)
  rw [divMod] at copied afterLoop
  rw [if_neg (by omega)] at afterLoop
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have hp1 : h1.pc = 0x1044 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have hp2 : h2.pc = 0x1048 := by change h1.pc + 4 = _; rw [hp1]; rfl
  have setHalt : Runs image finish h1 1 1 := Runs.ordinary
    (fetch_of_code image finish 16 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl
  have setStatus : Runs image h1 h2 1 1 := Runs.ordinary
    (fetch_of_code image h1 17 (.base (.ADDI .x10 .x0 0)) (by decide) hp1 rfl) rfl
  have steps := entry.thenDo prefixRun |>.thenDo pairs |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 18 (.base .ECALL) (by decide) hp2 rfl)
    rfl rfl (fuel - (4*n + 7))
  dsimp only
  rw [show fuel = (4 + 4*(n%2) + 8*(n/2) + 1 + 1) + (fuel - (4*n+7) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

/-- The submitted image copies the first column on every admitted input and
halts in exactly `4 * n + 7` cycles, regardless of the signs or sizes of its entries. -/
theorem run {n : Nat} (basis : Basis n) (supported : SupportedDimension n)
    (input : RiscvDimensionInput basis) {fuel : Nat} (enough : 4 * n + 7 ≤ fuel) :
    let result := execute image fuel (riscvDimensionInitial image basis)
    result.exit = .success ∧
      riscvOutputAt (riscvDimensionOutputBase n) result.state =
        (fun i : Fin n => basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧
      result.cycles = 4 * n + 7 := by
  obtain ⟨pc, src, dst, count⟩ := Starter.initial_registers image basis
  obtain ⟨succeeded, outputs, cycles⟩ := execute_copy (riscvDimensionInitial image basis)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩)) supported enough
    pc src dst count (Starter.initial_firstColumn image basis supported.2)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  change (readBuffer _ (destination n i.val) 8).toInt = _
  have bounded := (address_bounds supported.2 i.isLt i.isLt).2
  unfold MEMORY_BYTES at bounded
  rw [Starter.readBuffer_word _ _ (destination_aligned _ _) (by omega), outputs]
  have entry := input.2 i ⟨0, Nat.zero_lt_of_lt i.isLt⟩
  change (basis i _).natAbs < 4294967296 at entry
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
