import Submission.Input
import Submission.Start
import RiscvCandidate.Execution

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64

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

private def startSlot (n : Nat) := 1024 - n
private def pcAt (pos : Nat) := word (4096 + 4 * pos)
private def center (n : Nat) (offset : Int) := BitVec.ofInt 64 ((riscvDimensionOutputBase n : Int) + 8 * n - offset)

private theorem pcPlus (pos : Nat) : pcAt pos + 4 = pcAt (pos + 1) := by
  change word _ + word 4 = _
  rw [← BitVec.ofNat_add]; apply congrArg word; omega

/-- The input cursor names the next word to load. The output prefix also tracks
how many words were stored between the load/store and the cursor increment. -/
private structure AtRow (n read written : Nat) (input : Fin n → Word) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (riscvInputBase + 8 * (n * read))
  left : s.getReg .x8 = center n 6144
  right : s.getReg .x9 = center n 2048
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < written → s.getMem (word (destination n i.val)) = input i

private theorem store_address {n index slot : Nat} {input : Fin n → Word} {s : State}
    (hn : n ≤ 1024) (hi : index < n) (whereSlot : slot = startSlot n + index)
    (row : AtRow n index index input s) :
    s.getReg (baseReg slot) + signExtend12 (imm slot) = word (destination n index) := by
  have eq : (slot : Int) + n = 1024 + index := by unfold startSlot at whereSlot; omega
  have sbound : slot < 1024 := by unfold startSlot at whereSlot; omega
  have lo : -2048 ≤ displacement slot := by unfold displacement; split <;> omega
  have up : displacement slot < 2048 := by unfold displacement; split <;> omega
  have signed : signExtend12 (imm slot) = BitVec.ofInt 64 (displacement slot) := by
    change BitVec.ofInt 64 ((BitVec.ofInt 12 (displacement slot)).toInt) = _
    rw [BitVec.toInt_ofInt_eq_self (by decide) lo up]
  unfold word
  rw [signed, ← BitVec.ofInt_natCast 64 (destination n index)]
  by_cases left : slot < 512
  · rw [baseReg, if_pos left, row.left, center, ← BitVec.ofInt_add]
    congr 1; simp only [displacement, if_pos left, destination, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; omega
  · rw [baseReg, if_neg left, row.right, center, ← BitVec.ofInt_add]
    congr 1; simp only [displacement, if_neg left, destination, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]; omega

private theorem write_row {n index slot : Nat} {input : Fin n → Word} {s : State} (hn : n ≤ 1024)
    (hi : index < n) (whereSlot : slot = startSlot n + index) (row : AtRow n index index input s)
    (pc : s.pc = pcAt (10+3*slot)) :
    ∃ next, Runs image s next 2 2 ∧ AtRow n index (index+1) input next ∧
      next.pc = pcAt (10+3*slot+2) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let next := execInstrBr s1 (.SD (baseReg slot) .x7 (imm slot))
  have bound : slot < 1024 := by unfold startSlot at whereSlot; omega
  have p1 : s1.pc = pcAt (10+3*slot+1) := by change s.pc + 4 = _; rw [pc, pcPlus]
  have p2 : next.pc = pcAt (10+3*slot+2) := by change s1.pc + 4 = _; rw [p1, pcPlus]
  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have sameReg : s1.getReg (baseReg slot) = s.getReg (baseReg slot) := by
    unfold baseReg; split <;> rfl
  have target : s1.getReg (baseReg slot) + signExtend12 (imm slot) = word (destination n index) :=
    sameReg ▸ store_address hn hi whereSlot row
  obtain ⟨separate, inMemory⟩ := address_bounds hn hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source riscvInputBase; omega
  have storeOK : accessValid (s1.getReg (baseReg slot) + signExtend12 (imm slot)) 8 = true := by
    rw [target]; exact access_word inMemory (destination_aligned _ _)
  have load : Runs image s s1 1 1 := by
    apply Runs.ordinary (fetch_of_code image s _ _ (by omega) pc (fetch_load bound))
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : Runs image s1 next 1 1 := by
    apply Runs.ordinary (fetch_of_code image s1 _ _ (by omega) p1 (fetch_store bound))
    change (if accessValid (s1.getReg (baseReg slot) + signExtend12 (imm slot)) 8 then some next else none) = _
    rw [storeOK]; rfl
  refine ⟨next, load.thenDo store, ?_, p2⟩
  have nextMem (a : Word) : next.getMem a = if a = word (destination n index) then
      input ⟨index, hi⟩ else s.getMem a := by
    change (s.setMem (s1.getReg (baseReg slot) + signExtend12 (imm slot)) (s.getMem (s.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, target, srcWord, row.inputs ⟨index, hi⟩]
  refine ⟨row.stride, row.src, row.left, row.right, ?_, ?_⟩
  · intro i; rw [nextMem, if_neg (read_write_separate hn i.isLt hi), row.inputs]
  · intro i earlier; by_cases same : i.val = index
    · subst index; rw [nextMem, if_pos rfl]
    · have bound := (address_bounds hn hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne, row.outputs i (by omega)]

private theorem full_row {n index : Nat} {input : Fin n → Word} {s : State} (hn : n ≤ 1024)
    (hi : index+1 < n) (row : AtRow n index index input s)
    (pc : s.pc = pcAt (10+3*(startSlot n+index))) :
    ∃ next, Runs image s next 3 3 ∧ AtRow n (index+1) (index+1) input next ∧
      next.pc = pcAt (10+3*(startSlot n+(index+1))) := by
  let slot := startSlot n + index
  have bound : slot < 1023 := by unfold slot startSlot; omega
  obtain ⟨written, stores, stored, pc2⟩ := write_row hn (by omega) (show slot = _ from rfl) row pc
  let next := execInstrBr written (.ADD .x10 .x10 .x6)
  have step : Runs image written next 1 1 := Runs.ordinary
    (fetch_of_code image written _ _ (by omega) pc2 (fetch_advance bound)) rfl
  refine ⟨next, stores.thenDo step, ⟨stored.stride, ?_, stored.left, stored.right,
    stored.inputs, stored.outputs⟩, ?_⟩
  · change written.getReg .x10 + written.getReg .x6 = _
    rw [stored.src, stored.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · change written.pc + 4 = _; rw [pc2, pcPlus]; congr 1

private theorem all_but_last {n : Nat} {input : Fin n → Word} {s : State}
    (hn : n ≤ 1024) (row : AtRow n 0 0 input s) (pc : s.pc = pcAt (10+3*startSlot n))
    (k : Nat) (hk : k < n) : ∃ next, Runs image s next (3*k) (3*k) ∧
      AtRow n k k input next ∧ next.pc = pcAt (10+3*(startSlot n+k)) := by
  induction k with
  | zero => exact ⟨s, Runs.zero _ _, row, pc⟩
  | succ k ih =>
    obtain ⟨mid, prev, row', pc'⟩ := ih (by omega)
    obtain ⟨next, step, row'', pc''⟩ := full_row hn hk row' pc'
    exact ⟨next, by simpa [Nat.mul_succ] using prev.thenDo step, row'', pc''⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    (hn : SupportedDimension n) (enough : 3*n+11 ≤ fuel)
    (pc : s.pc = 0x1004) (sourceBase : s.getReg .x10 = word riscvInputBase)
    (destinationBase : s.getReg .x11 = word (riscvDimensionOutputBase n)) (dimension : s.getReg .x12 = word n)
    (startStride : s.getReg .x6 = word (8*n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      result.cycles = 3*n+11 := by
  obtain ⟨start, entry, startPC, stride, src, left, right, memory⟩ := «initialize» s hn pc sourceBase destinationBase dimension startStride
  have row0 : AtRow n 0 0 input start := by
    refine ⟨stride, by simpa using src, left, right, ?_, fun _ h => False.elim (by omega)⟩
    intro i; change start.mem _ = _; rw [memory]; exact inputs i
  have positive := hn.1
  obtain ⟨penultimate, iterations, row, pc⟩ := all_but_last hn.2 row0 startPC (n-1) (by omega)
  have lastSlot : 1023 = startSlot n + (n-1) := by have := hn.2; unfold startSlot; omega
  obtain ⟨finish, stores, stored, afterStore⟩ := write_row hn.2 (by omega) lastSlot row (by rwa [lastSlot])
  let h1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let h2 := execInstrBr h1 (.ADDI .x10 .x0 0)
  have hp1 : h1.pc = pcAt 3082 := by change finish.pc + 4 = _; rw [afterStore, pcPlus]
  have hp2 : h2.pc = pcAt 3083 := by change h1.pc + 4 = _; rw [hp1, pcPlus]
  have setHalt : Runs image finish h1 1 1 := Runs.ordinary
    (fetch_of_code image finish 3081 _ (by decide) afterStore fetch_halt_code) rfl
  have setStatus : Runs image h1 h2 1 1 := Runs.ordinary
    (fetch_of_code image h1 3082 _ (by decide) hp1 fetch_status) rfl
  have steps := entry.thenDo iterations |>.thenDo stores |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image h2 3083 _ (by decide) hp2 fetch_ecall)
    rfl rfl (fuel-(3*n+11))
  dsimp only
  rw [show fuel = (9 + 3*(n-1) + 2 + 1 + 1) + (fuel-(3*n+11)+1) by omega, halted]
  exact ⟨rfl, fun i => stored.outputs i (by have := i.isLt; omega), by dsimp; omega⟩

/-- The submitted image copies the first column and halts in exactly `3*n+11`
cycles for every supported dimension and every admitted basis. -/
theorem runSmall {n : Nat} (basis : Basis n) (s : State) (supported : SupportedDimension n)
    (pc : s.pc = 0x1004) (src : s.getReg .x10 = word riscvInputBase)
    (dst : s.getReg .x11 = word (riscvDimensionOutputBase n)) (count : s.getReg .x12 = word n)
    (stride : s.getReg .x6 = word (8*n)) (mem : s.mem=(riscvDimensionInitial image basis).mem)
    (input : RiscvDimensionInput basis) {fuel : Nat} (enough : 3*n+11 ≤ fuel) :
    let result := execute image fuel s
    result.exit = .success ∧
      riscvOutputAt (riscvDimensionOutputBase n) result.state =
        (fun i : Fin n => basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩) ∧
      result.cycles = 3*n+11 := by
  obtain ⟨succeeded, outputs, cycles⟩ := execute_copy s
    (fun i => BitVec.ofInt 64 (basis i ⟨0, Nat.zero_lt_of_lt i.isLt⟩)) supported enough
    pc src dst count stride (by intro i; change s.mem _ = _; rw [mem]; exact Starter.initial_firstColumn image basis supported.2 i)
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
