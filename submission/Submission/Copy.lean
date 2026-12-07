import Submission.Input
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

/-- `x6` holds the row stride. Each trip copies one signed coordinate, advances
both pointers, and decrements the row count. The final ECALL is a successful HALT. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, a2, 3
  0x00853383, -- ld   x7, 8(a0)
  0x0075b023, -- sd   x7, 0(a1)
  0x00650533, -- add  a0, a0, x6
  0x00858593, -- addi a1, a1, 8
  0xfff60613, -- addi a2, a2, -1
  0xfe0616e3, -- bne  a2, zero, -20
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

private theorem decrement {n i : Nat} (hi : i < n) :
    word (n - i) + signExtend12 (-1) = word (n - (i + 1)) := by
  unfold word
  rw [show n - i = (n - (i + 1)) + 1 by omega, BitVec.ofNat_add]
  rw [BitVec.add_assoc, show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1004 else 0x101c
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (riscvInputBase + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  count : s.getReg .x12 = word (n - index)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    (hn : n ≤ 1024) (hi : index < n) (row : AtRow n index input s) :
    ∃ next, Runs image s next 6 6 ∧ AtRow n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let s5 := execInstrBr s4 (.ADDI .x12 .x12 (-1))
  let next := execInstrBr s5 (.BNE .x12 .x0 (-20))

  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds hn hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source riscvInputBase; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word inMemory (destination_aligned _ _)

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : Runs image s1 s2 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 2 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have advanceSrc : Runs image s2 s3 1 1 := Runs.ordinary
    (fetch_of_code image s2 3 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl
  have advanceDst : Runs image s3 s4 1 1 := Runs.ordinary
    (fetch_of_code image s3 4 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl
  have countDown : Runs image s4 s5 1 1 := Runs.ordinary
    (fetch_of_code image s4 5 (.base (.ADDI .x12 .x12 (-1))) (by decide) at4 rfl) rfl
  have branch : Runs image s5 next 1 1 := Runs.ordinary
    (fetch_of_code image s5 6 (.base (.BNE .x12 .x0 (-20))) (by decide) at5 rfl) rfl
  refine ⟨next, load.thenDo store |>.thenDo advanceSrc |>.thenDo advanceDst |>.thenDo countDown
    |>.thenDo branch, ?_⟩

  -- The branch continues exactly when there is another row to copy.
  have counter : s5.getReg .x12 = word (n - (index + 1)) := by
    change s.getReg .x12 + signExtend12 (-1) = _; rw [row.count, decrement hi]
  have nextPC : next.pc = if index + 1 < n then 0x1004 else 0x101c := by
    by_cases more : index + 1 < n
    · have ne := encoded_ne (a := n - (index + 1)) (b := 0) (by omega) (by decide) (by omega)
      change word (n - (index + 1)) ≠ 0#64 at ne
      simp [next, execInstrBr, counter, ne, more, MachineState.setPC, at5,
        show s5.getReg .x0 = 0 from rfl, signExtend13]
    · have done : n - (index + 1) = 0 := by omega
      simp [next, execInstrBr, counter, done, more, MachineState.setPC, at5,
        show s5.getReg .x0 = 0 from rfl, word]
  have nextRegs (r : Reg) : next.getReg r = s5.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = if a = word (destination n index) then
      input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s5.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [afterBranch]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, srcWord, row.dst, row.inputs ⟨index, hi⟩]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; change s.getReg .x11 + word 8 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  · rw [nextRegs]; exact counter
  · intro i; rw [nextMem, if_neg (read_write_separate hn i.isLt hi), row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
    · have bound := (address_bounds hn hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne, row.outputs i (by omega)]

/-- Compose the checked six-instruction loop one row at a time. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    (hn : n ≤ 1024) (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, Runs image start finish (6 * k) (6 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, Runs.zero _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step hn (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    (hn : SupportedDimension n) (enough : 6 * n + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word riscvInputBase)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      result.cycles = 6 * n + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : Runs image s start 1 1 := Runs.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl
  have pos := hn.1
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < n then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · exact count
  obtain ⟨finish, rows, copied⟩ := copy_rows hn.2 atZero n (le_refl n)
  have afterLoop : finish.pc = 0x101c := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1020 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1024 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : Runs image finish s1 1 1 := Runs.ordinary
    (fetch_of_code image finish 7 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl
  have setStatus : Runs image s1 s2 1 1 := Runs.ordinary
    (fetch_of_code image s1 8 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 9 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (6 * n + 4))
  dsimp only
  rw [show fuel = (1 + 6 * n + 1 + 1) + (fuel - (6 * n + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, by dsimp; omega⟩

/-- The submitted image copies the first column on every admitted input and
halts in exactly `6 * n + 4` cycles, regardless of the signs or sizes of its entries. -/
theorem run {n : Nat} (basis : Basis n) (supported : SupportedDimension n)
    (input : RiscvDimensionInput basis) {fuel : Nat} (enough : 6 * n + 4 ≤ fuel) :
    let result := execute image fuel (riscvDimensionInitial image basis)
    result.exit = .success ∧
      riscvOutputAt (riscvDimensionOutputBase n) result.state =
        (fun i : Fin n => basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧
      result.cycles = 6 * n + 4 := by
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
