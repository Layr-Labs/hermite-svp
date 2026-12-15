import Submission.Input
import Submission.Codec

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 22-instruction sentinel-loop multi-limb first-column copy:
    eliminates all three decrement counters (`inner1`, `inner2`, `outer`) by comparing
    pointers directly against `x8 = end1 / end2` and `a5 = output_end`.
    Cost: `(6 + 2 * mi + 3 * mo) * k + 9` cycles (down from `(7 + 2 * mi + 4 * mo) * k + 7`),
    and 88 code bytes (down from 92). -/
def image : Image := ⟨[
  0x00850513, --  0: addi a0, a0, 8
  0x00369893, --  1: slli x17, a3, 3      (8 * mi)
  0x03160333, --  2: mul  x6, a2, x17     (8 * k * mi)
  0x40d70933, --  3: sub  x18, a4, a3     (mo - mi)
  0x00391913, --  4: slli x18, x18, 3     (8 * (mo - mi))
  0x00050393, --  5: addi x7, a0, 0       (outer pc = 0x1014)
  0x01150433, --  6: add  x8, a0, x17     (end1 = a0 + 8 * mi)
  0x0003b483, --  7: ld   x9, 0(x7)       (inner1 pc = 0x101c)
  0x0095b023, --  8: sd   x9, 0(a1)
  0x00838393, --  9: addi x7, x7, 8
  0x00858593, -- 10: addi a1, a1, 8
  0xfe8398e3, -- 11: bne  x7, x8, -16
  0x43f4d493, -- 12: srai x9, x9, 63      (pc = 0x1030)
  0x01258433, -- 13: add  x8, a1, x18     (end2 = a1 + 8 * (mo - mi))
  0x0095b023, -- 14: sd   x9, 0(a1)       (inner2 pc = 0x1038)
  0x00858593, -- 15: addi a1, a1, 8
  0xfe859ce3, -- 16: bne  a1, x8, -8
  0x00650533, -- 17: add  a0, a0, x6      (pc = 0x1044)
  0xfcf596e3, -- 18: bne  a1, a5, -52     (pc = 0x1048 -> 0x1014)
  0x00100293, -- 19: addi t0, zero, 1     (pc = 0x104c)
  0x00000513, -- 20: addi a0, zero, 0     (pc = 0x1050)
  0x00000073  -- 21: ecall                (pc = 0x1054)
], []⟩

private abbrev word := BitVec.ofNat 64
private def source (n mi row limb : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + row * (n * mi) + limb)
private def destination (n mi mo row limb : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + n * (n * mi)) + 8 * (row * mo + limb)

def padded (input : Nat → Nat → Word) (mi row limb : Nat) : Word :=
  if limb < mi then input row limb else (input row (mi - 1)).sshiftRight 63

private structure Sizes (n mi mo : Nat) : Prop where
  npos : 0 < n
  nmax : n ≤ 1024
  ipos : 0 < mi
  imax : mi ≤ 5
  order : mi < mo
  omax : mo ≤ 9

private theorem source_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb ≤ mi) :
    source n mi row limb ≤ destination n mi mo 0 0 := by
  have ir : mi ≤ n * mi := Nat.le_mul_of_pos_left _ sizes.npos
  have rows := Nat.mul_le_mul_right (n * mi) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at rows
  unfold source destination
  omega

private theorem source_strict_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb < mi) :
    source n mi row limb + 8 ≤ destination n mi mo 0 0 := by
  have ir : mi ≤ n * mi := Nat.le_mul_of_pos_left _ sizes.npos
  have rows := Nat.mul_le_mul_right (n * mi) (Nat.succ_le_of_lt hr)
  simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at rows
  unfold source destination
  omega

private theorem destination_bounds_le {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row ≤ n) (hl : limb ≤ mo) :
    destination n mi mo row limb + 8 ≤ MEMORY_BYTES := by
  have nn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul sizes.nmax sizes.nmax
  have nni : n * (n * mi) ≤ 1024 * 1024 * 5 := by
    simpa only [← Nat.mul_assoc] using Nat.mul_le_mul nn sizes.imax
  have no : n * mo ≤ 1024 * 9 := Nat.mul_le_mul sizes.nmax sizes.omax
  have rows : row * mo ≤ n * mo := Nat.mul_le_mul_right mo hr
  have hl9 : limb ≤ 9 := le_trans hl sizes.omax
  unfold destination MEMORY_BYTES DIMENSION_INPUT_BASE
  omega

private theorem destination_bounds {n mi mo row limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hl : limb < mo) :
    destination n mi mo row limb + 8 ≤ MEMORY_BYTES :=
  destination_bounds_le sizes (le_of_lt hr) (le_of_lt hl)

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

private theorem source_destination_ne {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hj : j < n) (hli : li < mi) (hlj : lj < mo) :
    word (source n mi i li) ≠ word (destination n mi mo j lj) := by
  have sep := source_strict_bounds sizes hi hli
  have finish := destination_bounds sizes hj hlj
  have order : destination n mi mo 0 0 ≤ destination n mi mo j lj := by
    unfold destination; omega
  unfold MEMORY_BYTES at finish
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem destination_ne {n mi mo i j li lj : Nat} (sizes : Sizes n mi mo)
    (hi : i < n) (hj : j < n) (hli : li < mo) (hlj : lj < mo)
    (different : i ≠ j ∨ li ≠ lj) :
    word (destination n mi mo i li) ≠ word (destination n mi mo j lj) := by
  have bi := destination_bounds sizes hi hli
  have bj := destination_bounds sizes hj hlj
  unfold MEMORY_BYTES at bi bj
  apply encoded_ne (by omega) (by omega)
  intro same
  by_cases rows : i = j
  · subst j; unfold destination at same; omega
  · rcases lt_or_gt_of_ne rows with h | h
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at step
      unfold destination at same; omega
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul, Nat.add_mul, Nat.one_mul] at step
      unfold destination at same; omega

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private structure CopyAccess (n mi mo : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ row < n, ∀ limb < mi,
    regions.permits image (word (source n mi row limb)).toNat 8 false = true
  store : ∀ row < n, ∀ limb < mo,
    regions.permits image (word (destination n mi mo row limb)).toNat 8 true = true

private structure MemoryReady (n mi mo : Nat) (input : Nat → Nat → Word)
    (row upto : Nat) (s : State) : Prop where
  inputs : ∀ i < n, ∀ limb < mi, s.getMem (word (source n mi i limb)) = input i limb
  outputs : ∀ i < n, ∀ limb < mo, (i < row ∨ i = row ∧ limb < upto) →
    s.getMem (word (destination n mi mo i limb)) = padded input mi i limb

private theorem MemoryReady.congr {n mi mo row upto : Nat} {input : Nat → Nat → Word}
    {s t : State} (ready : MemoryReady n mi mo input row upto s)
    (mem : ∀ a, t.getMem a = s.getMem a) : MemoryReady n mi mo input row upto t := by
  constructor
  · intro i hi limb hl; rw [mem]; exact ready.inputs i hi limb hl
  · intro i hi limb hl before; rw [mem]; exact ready.outputs i hi limb hl before

private theorem MemoryReady.store {n mi mo row upto : Nat} {input : Nat → Nat → Word}
    {s t : State} (sizes : Sizes n mi mo) (hr : row < n) (hu : upto < mo)
    (ready : MemoryReady n mi mo input row upto s)
    (mem : ∀ a, t.getMem a = if a = word (destination n mi mo row upto)
      then padded input mi row upto else s.getMem a) :
    MemoryReady n mi mo input row (upto + 1) t := by
  constructor
  · intro i hi limb hl
    rw [mem, if_neg (source_destination_ne sizes hi hr hl hu), ready.inputs i hi limb hl]
  · intro i hi limb hl before
    by_cases same : i = row ∧ limb = upto
    · rcases same with ⟨rfl, rfl⟩; rw [mem, if_pos rfl]
    · have ne : i ≠ row ∨ limb ≠ upto := by omega
      rw [mem, if_neg (destination_ne sizes hi hr hl hu ne)]
      exact ready.outputs i hi limb hl (by omega)

private theorem MemoryReady.advance {n mi mo row : Nat} {input : Nat → Nat → Word}
    {s : State} (ready : MemoryReady n mi mo input row mo s) :
    MemoryReady n mi mo input (row + 1) 0 s := by
  refine ⟨ready.inputs, ?_⟩
  intro i hi limb hl before
  exact ready.outputs i hi limb hl (by omega)

private structure RowRegisters (n mi mo row : Nat) (s : State) : Prop where
  stride : s.getReg .x6 = word (8 * (n * mi))
  src : s.getReg .x10 = word (source n mi row 0)
  endOut : s.getReg .x15 = word (destination n mi mo n 0)
  inBytes : s.getReg .x17 = word (8 * mi)
  padBytes : s.getReg .x18 = word (8 * (mo - mi))

private structure AtRow (n mi mo row : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if row < n then 0x1014 else 0x104c
  regs : RowRegisters n mi mo row s
  dst : s.getReg .x11 = word (destination n mi mo row 0)
  memory : MemoryReady n mi mo input row 0 s

private structure AtCopy (n mi mo row index : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if index < mi then 0x101c else 0x1030
  regs : RowRegisters n mi mo row s
  dst : s.getReg .x11 = word (destination n mi mo row index)
  src : s.getReg .x7 = word (source n mi row index)
  endSrc : s.getReg .x8 = word (source n mi row mi)
  last : 0 < index → s.getReg .x9 = input row (index - 1)
  memory : MemoryReady n mi mo input row index s

private structure AtPad (n mi mo row index : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = if index < mo then 0x1038 else 0x1044
  regs : RowRegisters n mi mo row s
  dst : s.getReg .x11 = word (destination n mi mo row index)
  endDst : s.getReg .x8 = word (destination n mi mo row mo)
  sign : s.getReg .x9 = (input row (mi - 1)).sshiftRight 63
  memory : MemoryReady n mi mo input row index s

private theorem copy_step {n mi mo row index : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hi : index < mi) (stateAt : AtCopy n mi mo row index input s) :
    ∃ next, GuardedRuns regions image s next 5 5 ∧ AtCopy n mi mo row (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x9 .x7 0)
  let s2 := execInstrBr s1 (.SD .x11 .x9 0)
  let s3 := execInstrBr s2 (.ADDI .x7 .x7 8)
  let s4 := execInstrBr s3 (.ADDI .x11 .x11 8)
  let next := execInstrBr s4 (.BNE .x7 .x8 (-16))
  have pc : s.pc = 0x101c := stateAt.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1020 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1024 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1028 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x102c := by change s3.pc + 4 = _; rw [at3]; rfl
  have bound := destination_bounds sizes hr (lt_trans hi sizes.order)
  have sep := source_strict_bounds sizes hr hi
  have zeroBound := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
  have loadOK : accessValid (s.getReg .x7) 8 = true := by
    rw [stateAt.src]; apply access_word (by omega)
    unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [stateAt.dst]; apply access_word bound
    unfold destination DIMENSION_INPUT_BASE; omega
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.LD .x9 .x7 0)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x7 + 0#64).toNat 8 false = true
      rw [BitVec.add_zero, stateAt.src]; exact access.load row hr index hi
    change (if accessValid (s.getReg .x7 + 0#64) 8 then some s1 else none) = _
    rw [BitVec.add_zero, loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 8 (.base (.SD .x11 .x9 0)) (by decide) at1 rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, stateAt.dst]; exact access.store row hr index (lt_trans hi sizes.order)
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have moveSrc : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 9 (.base (.ADDI .x7 .x7 8)) (by decide) at2 rfl) rfl rfl
  have moveDst : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 10 (.base (.ADDI .x11 .x11 8)) (by decide) at3 rfl) rfl rfl
  have branch : GuardedRuns regions image s4 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 11 (.base (.BNE .x7 .x8 (-16))) (by decide) at4 rfl) rfl rfl
  refine ⟨next, (((load.thenDo store).thenDo moveSrc).thenDo moveDst).thenDo branch, ?_⟩
  have nextSrc : s4.getReg .x7 = word (source n mi row (index + 1)) := by
    change s.getReg .x7 + word 8 = _
    rw [stateAt.src, ← BitVec.ofNat_add]; apply congrArg word; unfold source; omega
  have nextEndSrc : s4.getReg .x8 = word (source n mi row mi) := stateAt.endSrc
  have nextPC : next.pc = if index + 1 < mi then 0x101c else 0x1030 := by
    by_cases more : index + 1 < mi
    · have b1 := source_bounds sizes hr (le_of_lt more)
      have b2 := source_bounds sizes hr (le_refl mi)
      unfold MEMORY_BYTES at zeroBound
      have ne := encoded_ne (a := source n mi row (index + 1)) (b := source n mi row mi)
        (by omega) (by omega) (by unfold source; omega)
      simp [next, execInstrBr, nextSrc, nextEndSrc, ne, more, MachineState.setPC, at4, signExtend13]
    · have heq : index + 1 = mi := by omega
      simp [next, execInstrBr, nextSrc, nextEndSrc, heq, MachineState.setPC, at4]
  have nextRegs (r : Reg) : next.getReg r = s4.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = if a = word (destination n mi mo row index)
      then padded input mi row index else s.getMem a := by
    have branchMem : next.getMem a = s4.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [branchMem]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x7 + 0#64))).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, BitVec.add_zero, stateAt.dst, stateAt.src, stateAt.memory.inputs row hr index hi]
    simp only [padded, if_pos hi]
  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, MemoryReady.store sizes hr (lt_trans hi sizes.order) stateAt.memory nextMem⟩
  · constructor <;> rw [nextRegs]
    · exact stateAt.regs.stride
    · exact stateAt.regs.src
    · exact stateAt.regs.endOut
    · exact stateAt.regs.inBytes
    · exact stateAt.regs.padBytes
  · rw [nextRegs]; change s.getReg .x11 + word 8 = _
    rw [stateAt.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  · rw [nextRegs]; exact nextSrc
  · rw [nextRegs]; exact nextEndSrc
  · intro _; rw [nextRegs]
    change s.getMem (s.getReg .x7 + 0#64) = _
    rw [BitVec.add_zero, stateAt.src, stateAt.memory.inputs row hr index hi]
    simp

private theorem copy_steps {n mi mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (stateAt : AtCopy n mi mo row 0 input s) (k : Nat) (hk : k ≤ mi) :
    ∃ finish, GuardedRuns regions image s finish (5 * k) (5 * k) ∧
      AtCopy n mi mo row k input finish := by
  induction k with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, stateAt⟩
  | succ k ih =>
    obtain ⟨middle, previous, midway⟩ := ih (by omega)
    obtain ⟨finish, step, last⟩ := copy_step sizes access hr (by omega) midway
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, last⟩

private theorem pad_step {n mi mo row index : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hi : index < mo) (hmi : mi ≤ index) (stateAt : AtPad n mi mo row index input s) :
    ∃ next, GuardedRuns regions image s next 3 3 ∧ AtPad n mi mo row (index + 1) input next := by
  let s1 := execInstrBr s (.SD .x11 .x9 0)
  let s2 := execInstrBr s1 (.ADDI .x11 .x11 8)
  let next := execInstrBr s2 (.BNE .x11 .x8 (-8))
  have pc : s.pc = 0x1038 := stateAt.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x103c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1040 := by change s1.pc + 4 = _; rw [at1]; rfl
  have storeOK : accessValid (s.getReg .x11) 8 = true := by
    rw [stateAt.dst]; apply access_word (destination_bounds sizes hr hi)
    unfold destination DIMENSION_INPUT_BASE; omega
  have store : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 14 (.base (.SD .x11 .x9 0)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, stateAt.dst]; exact access.store row hr index hi
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s1 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have moveDst : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 15 (.base (.ADDI .x11 .x11 8)) (by decide) at1 rfl) rfl rfl
  have branch : GuardedRuns regions image s2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 16 (.base (.BNE .x11 .x8 (-8))) (by decide) at2 rfl) rfl rfl
  refine ⟨next, (store.thenDo moveDst).thenDo branch, ?_⟩
  have nextDst : s2.getReg .x11 = word (destination n mi mo row (index + 1)) := by
    change s.getReg .x11 + word 8 = _
    rw [stateAt.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have nextEndDst : s2.getReg .x8 = word (destination n mi mo row mo) := stateAt.endDst
  have nextPC : next.pc = if index + 1 < mo then 0x1038 else 0x1044 := by
    by_cases more : index + 1 < mo
    · have b1 := destination_bounds_le sizes (le_of_lt hr) (le_of_lt more)
      have b2 := destination_bounds_le sizes (le_of_lt hr) (le_refl mo)
      unfold MEMORY_BYTES at b1 b2
      have ne := encoded_ne (a := destination n mi mo row (index + 1)) (b := destination n mi mo row mo)
        (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, nextDst, nextEndDst, ne, more, MachineState.setPC, at2, signExtend13]
    · have heq : index + 1 = mo := by omega
      simp [next, execInstrBr, nextDst, nextEndDst, heq, MachineState.setPC, at2]
  have nextRegs (r : Reg) : next.getReg r = s2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = if a = word (destination n mi mo row index)
      then padded input mi row index else s.getMem a := by
    have branchMem : next.getMem a = s2.getMem a := by
      dsimp [next, execInstrBr]; split <;> simp
    rw [branchMem]
    change (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x9)).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, stateAt.dst, stateAt.sign]
    simp only [padded, if_neg (by omega : ¬index < mi)]
  refine ⟨nextPC, ?_, ?_, ?_, ?_, MemoryReady.store sizes hr hi stateAt.memory nextMem⟩
  · constructor <;> rw [nextRegs]
    · exact stateAt.regs.stride
    · exact stateAt.regs.src
    · exact stateAt.regs.endOut
    · exact stateAt.regs.inBytes
    · exact stateAt.regs.padBytes
  · rw [nextRegs]; exact nextDst
  · rw [nextRegs]; exact nextEndDst
  · rw [nextRegs]; exact stateAt.sign

private theorem pad_steps {n mi mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (stateAt : AtPad n mi mo row mi input s) (k : Nat) (hk : k ≤ mo - mi) :
    ∃ finish, GuardedRuns regions image s finish (3 * k) (3 * k) ∧
      AtPad n mi mo row (mi + k) input finish := by
  induction k with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using stateAt⟩
  | succ k ih =>
    obtain ⟨middle, previous, midway⟩ := ih (by omega)
    obtain ⟨finish, step, last⟩ := pad_step sizes access hr (by have := sizes.order; omega) (by omega) midway
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, by simpa only [Nat.add_assoc] using last⟩

def rowCost (mi mo : Nat) : Nat := 6 + 2 * mi + 3 * mo

private theorem row_step {n mi mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (stateAt : AtRow n mi mo row input s) :
    ∃ next, GuardedRuns regions image s next (rowCost mi mo) (rowCost mi mo) ∧
      AtRow n mi mo (row + 1) input next := by
  let s1 := execInstrBr s (.ADDI .x7 .x10 0)
  let s2 := execInstrBr s1 (.ADD .x8 .x10 .x17)
  have pc : s.pc = 0x1014 := stateAt.pc.trans (if_pos hr)
  have at1 : s1.pc = 0x1018 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x101c := by change s1.pc + 4 = _; rw [at1]; rfl
  have setRead : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 5 (.base (.ADDI .x7 .x10 0)) (by decide) pc rfl) rfl rfl
  have setEnd1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 6 (.base (.ADD .x8 .x10 .x17)) (by decide) at1 rfl) rfl rfl
  have copyStart : AtCopy n mi mo row 0 input s2 := by
    refine ⟨?_, ?_, stateAt.dst, ?_, ?_, fun h => False.elim (by omega), ?_⟩
    · rw [if_pos sizes.ipos]; exact at2
    · exact ⟨stateAt.regs.stride, stateAt.regs.src, stateAt.regs.endOut,
        stateAt.regs.inBytes, stateAt.regs.padBytes⟩
    · change s.getReg .x10 + 0#64 = _; rw [BitVec.add_zero]; exact stateAt.regs.src
    · change s.getReg .x10 + s.getReg .x17 = _
      rw [stateAt.regs.src, stateAt.regs.inBytes, ← BitVec.ofNat_add]
      apply congrArg word; unfold source; omega
    · exact stateAt.memory.congr (fun _ => rfl)
  obtain ⟨copied, copying, copyEnd⟩ := copy_steps sizes access hr copyStart mi (le_refl mi)
  have copiedPC : copied.pc = 0x1030 := by simpa using copyEnd.pc
  let s3 := execInstrBr copied (.SRAI .x9 .x9 63)
  let s4 := execInstrBr s3 (.ADD .x8 .x11 .x18)
  have at3 : s3.pc = 0x1034 := by change copied.pc + 4 = _; rw [copiedPC]; rfl
  have at4 : s4.pc = 0x1038 := by change s3.pc + 4 = _; rw [at3]; rfl
  have extend : GuardedRuns regions image copied s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image copied 12 (.base (.SRAI .x9 .x9 63)) (by decide) copiedPC rfl) rfl rfl
  have setEnd2 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 13 (.base (.ADD .x8 .x11 .x18)) (by decide) at3 rfl) rfl rfl
  have padStart : AtPad n mi mo row mi input s4 := by
    refine ⟨?_, ?_, copyEnd.dst, ?_, ?_, ?_⟩
    · rw [if_pos sizes.order]; exact at4
    · exact ⟨copyEnd.regs.stride, copyEnd.regs.src, copyEnd.regs.endOut,
        copyEnd.regs.inBytes, copyEnd.regs.padBytes⟩
    · change copied.getReg .x11 + copied.getReg .x18 = _
      rw [copyEnd.dst, copyEnd.regs.padBytes, ← BitVec.ofNat_add]
      apply congrArg word; unfold destination; have := sizes.order; omega
    · change (copied.getReg .x9).sshiftRight 63 = _
      rw [copyEnd.last sizes.ipos]
    · exact copyEnd.memory.congr (fun _ => rfl)
  obtain ⟨paddedState, padding, padEnd⟩ := pad_steps sizes access hr padStart (mo - mi) (le_refl _)
  have endIndex : mi + (mo - mi) = mo := by have := sizes.order; omega
  rw [endIndex] at padEnd
  have paddedPC : paddedState.pc = 0x1044 := by simpa using padEnd.pc
  let s5 := execInstrBr paddedState (.ADD .x10 .x10 .x6)
  let next := execInstrBr s5 (.BNE .x11 .x15 (-52))
  have at5 : s5.pc = 0x1048 := by change paddedState.pc + 4 = _; rw [paddedPC]; rfl
  have moveSrc : GuardedRuns regions image paddedState s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image paddedState 17 (.base (.ADD .x10 .x10 .x6)) (by decide) paddedPC rfl) rfl rfl
  have branch : GuardedRuns regions image s5 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 18 (.base (.BNE .x11 .x15 (-52))) (by decide) at5 rfl) rfl rfl
  have steps := ((((((setRead.thenDo setEnd1).thenDo copying).thenDo extend).thenDo setEnd2).thenDo padding).thenDo moveSrc).thenDo branch
  have cost : 1 + 1 + 5 * mi + 1 + 1 + 3 * (mo - mi) + 1 + 1 = rowCost mi mo := by
    unfold rowCost; have := sizes.order; omega
  rw [cost] at steps
  refine ⟨next, steps, ?_⟩
  have dstEq : destination n mi mo row mo = destination n mi mo (row + 1) 0 := by
    unfold destination; ring
  have s5Dst : s5.getReg .x11 = word (destination n mi mo (row + 1) 0) := by
    change paddedState.getReg .x11 = _; rw [padEnd.dst, dstEq]
  have s5End : s5.getReg .x15 = word (destination n mi mo n 0) := padEnd.regs.endOut
  have nextPC : next.pc = if row + 1 < n then 0x1014 else 0x104c := by
    by_cases more : row + 1 < n
    · have b1 := destination_bounds_le sizes (le_of_lt more) (Nat.zero_le mo)
      have b2 := destination_bounds_le sizes (le_refl n) (Nat.zero_le mo)
      unfold MEMORY_BYTES at b1 b2
      have hmo_pos : 0 < mo := lt_trans sizes.ipos sizes.order
      have hmul_lt : (row + 1) * mo < n * mo := Nat.mul_lt_mul_of_pos_right more hmo_pos
      have ne := encoded_ne (a := destination n mi mo (row + 1) 0) (b := destination n mi mo n 0)
        (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, s5Dst, s5End, ne, more, MachineState.setPC, at5, signExtend13]
    · have heq : row + 1 = n := by omega
      simp [next, execInstrBr, s5Dst, s5End, heq, MachineState.setPC, at5]
  have nextRegs (r : Reg) : next.getReg r = s5.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = paddedState.getMem a := by
    dsimp [next, execInstrBr]; split <;> rfl
  refine ⟨nextPC, ?_, ?_, padEnd.memory.advance.congr nextMem⟩
  · constructor <;> rw [nextRegs]
    · exact padEnd.regs.stride
    · change paddedState.getReg .x10 + paddedState.getReg .x6 = _
      rw [padEnd.regs.src, padEnd.regs.stride, ← BitVec.ofNat_add]
      apply congrArg word; unfold source; ring
    · exact s5End
    · exact padEnd.regs.inBytes
    · exact padEnd.regs.padBytes
  · rw [nextRegs]; exact s5Dst

private theorem row_steps {n mi mo : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (stateAt : AtRow n mi mo 0 input s) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image s finish (rowCost mi mo * k) (rowCost mi mo * k) ∧
      AtRow n mi mo k input finish := by
  induction k with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, stateAt⟩
  | succ k ih =>
    obtain ⟨middle, previous, midway⟩ := ih (by omega)
    obtain ⟨finish, step, last⟩ := row_step sizes access (by omega) midway
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, last⟩

private theorem execute_copy {n mi mo fuel : Nat} (s : State) (input : Nat → Nat → Word)
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (enough : rowCost mi mo * n + 9 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n mi mo 0 0))
    (count : s.getReg .x12 = word n) (inputWidth : s.getReg .x13 = word mi)
    (outputWidth : s.getReg .x14 = word mo)
    (endOut : s.getReg .x15 = word (destination n mi mo n 0))
    (inputs : ∀ row < n, ∀ limb < mi, s.getMem (word (source n mi row limb)) = input row limb) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ row < n, ∀ limb < mo, result.state.getMem (word (destination n mi mo row limb)) =
        padded input mi row limb) ∧ result.cycles = rowCost mi mo * n + 9 := by
  let s1 := execInstrBr s (.ADDI .x10 .x10 8)
  let s2 := execInstrBr s1 (.SLLI .x17 .x13 3)
  let s3 := execInstrBr s2 (.MUL .x6 .x12 .x17)
  let s4 := execInstrBr s3 (.SUB .x18 .x14 .x13)
  let s5 := execInstrBr s4 (.SLLI .x18 .x18 3)
  have at1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x100c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1010 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1014 := by change s4.pc + 4 = _; rw [at4]; rfl
  have g0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x10 .x10 8)) (by decide) pc rfl) rfl rfl
  have g1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.SLLI .x17 .x13 3)) (by decide) at1 rfl) rfl rfl
  have g2 : GuardedRuns regions image s2 s3 1 2 := GuardedRuns.ordinary
    (fetch_of_code image s2 2 (.base (.MUL .x6 .x12 .x17)) (by decide) at2 rfl) rfl rfl
  have g3 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 3 (.base (.SUB .x18 .x14 .x13)) (by decide) at3 rfl) rfl rfl
  have g4 : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 4 (.base (.SLLI .x18 .x18 3)) (by decide) at4 rfl) rfl rfl
  have shift8 (x : Nat) : word x <<< 3 = word (8 * x) := by
    rw [BitVec.shiftLeft_eq_mul_twoPow]
    change word x * word 8 = word (8 * x)
    rw [← BitVec.ofNat_mul, Nat.mul_comm]
  have row0 : AtRow n mi mo 0 input s5 := by
    refine ⟨?_, ?_, dst, ?_⟩
    · rw [if_pos sizes.npos]; exact at5
    · constructor
      · change s.getReg .x12 * (s.getReg .x13 <<< 3) = _
        rw [count, inputWidth, shift8, ← BitVec.ofNat_mul]
        apply congrArg word; ring
      · change s.getReg .x10 + word 8 = _
        rw [src, ← BitVec.ofNat_add]; apply congrArg word; unfold source; omega
      · exact endOut
      · change s.getReg .x13 <<< 3 = _; rw [inputWidth, shift8]
      · change (s.getReg .x14 - s.getReg .x13) <<< 3 = _
        rw [outputWidth, inputWidth]
        have out : word mo = word (mo - mi) + word mi := by
          rw [← BitVec.ofNat_add]; congr 1; have := sizes.order; omega
        rw [out, BitVec.add_sub_cancel, shift8]
    · refine ⟨inputs, ?_⟩
      intro i hi limb hl before; omega
  obtain ⟨finish, rows, rowEnd⟩ := row_steps sizes access row0 n (le_refl n)
  have finishedPC : finish.pc = 0x104c := by simpa using rowEnd.pc
  let s6 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s7 := execInstrBr s6 (.ADDI .x10 .x0 0)
  have at6 : s6.pc = 0x1050 := by change finish.pc + 4 = _; rw [finishedPC]; rfl
  have at7 : s7.pc = 0x1054 := by change s6.pc + 4 = _; rw [at6]; rfl
  have setHalt : GuardedRuns regions image finish s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 19 (.base (.ADDI .x5 .x0 1)) (by decide) finishedPC rfl) rfl rfl
  have setStatus : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 20 (.base (.ADDI .x10 .x0 0)) (by decide) at6 rfl) rfl rfl
  have steps := ((((((g0.thenDo g1).thenDo g2).thenDo g3).thenDo g4).thenDo rows).thenDo setHalt).thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s7 21 (.base .ECALL) (by decide) at7 rfl)
    rfl rfl (fuel - (rowCost mi mo * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + rowCost mi mo * n + 1 + 1) +
    (fuel - (rowCost mi mo * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i hi limb hl => rowEnd.memory.outputs i hi limb hl (Or.inl hi), by dsimp; omega⟩

private theorem copyAccess {p n a b : Nat} (sizes : Sizes n (inputLimbs p) (outputLimbs p a b))
    (S : Nat) : CopyAccess n (inputLimbs p) (outputLimbs p a b) (dimensionRegions p n image S a b) := by
  constructor
  · intro row hr limb hl
    have sep := source_strict_bounds sizes hr hl
    have finish := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
    have address : source n (inputLimbs p) row limb < 2 ^ 64 := by unfold MEMORY_BYTES at finish; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n)
        (source n (inputLimbs p) row limb) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      constructor
      · unfold source; omega
      · simpa only [destination, Nat.zero_mul, Nat.add_zero, Nat.mul_zero, inputBytes, Nat.mul_assoc] using sep
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro row hr limb hl
    have finish := destination_bounds sizes hr hl
    have address : destination n (inputLimbs p) (outputLimbs p a b) row limb < 2 ^ 64 := by
      unfold MEMORY_BYTES at finish; omega
    have rows := Nat.mul_le_mul_right (outputLimbs p a b) (Nat.succ_le_of_lt hr)
    simp only [Nat.succ_mul] at rows
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n a b)
        (destination n (inputLimbs p) (outputLimbs p a b) row limb) 8 = true := by
      simp only [regionContains, decide_eq_true_eq, riscvDimensionOutputBase, inputBytes, outputBytes,
        destination, Nat.mul_assoc]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt address]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem decodeSigned_congr {width : Nat} {f g : Nat → Word}
    (same : ∀ j < width, f j = g j) : decodeSigned width f = decodeSigned width g := by
  induction width generalizing f g with
  | zero => rfl
  | succ width ih =>
    cases width with
    | zero => exact congrArg BitVec.toInt (same 0 (by decide))
    | succ width =>
      change (f 0).toNat + (2 : Int) ^ 64 * decodeSigned (width + 1) (fun j => f (j + 1)) =
        (g 0).toNat + (2 : Int) ^ 64 * decodeSigned (width + 1) (fun j => g (j + 1))
      rw [same 0 (by omega), ih (fun j hj => same (j + 1) (by omega))]

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 1024)
    (S a b : Nat) (order : inputLimbs p < outputLimbs p a b) (outMax : outputLimbs p a b ≤ 9)
    (enough : rowCost (inputLimbs p) (outputLimbs p a b) * n + 9 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p n image S a b))
    result.exit = .success ∧ riscvDimensionOutput p n a b result.state =
      (fun i : Fin n => basis i ⟨0, pos⟩) ∧
      result.cycles = rowCost (inputLimbs p) (outputLimbs p a b) * n + 9 := by
  have inputPositive : 0 < inputLimbs p := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have inputMax : inputLimbs p ≤ 5 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have sizes : Sizes n (inputLimbs p) (outputLimbs p a b) :=
    ⟨pos, by omega, inputPositive, inputMax, order, outMax⟩
  let encoded : Nat → Nat → Word := fun row limb =>
    if h : row < n then signedLimb (basis ⟨row, h⟩ ⟨0, pos⟩) limb else 0
  let initial := riscvDimensionInitial p image basis S a b
  have base : riscvDimensionOutputBase p n = destination n (inputLimbs p) (outputLimbs p a b) 0 0 := by
    simp [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc]
  have endBase : riscvDimensionOutputBase p n + outputBytes p n a b =
      destination n (inputLimbs p) (outputLimbs p a b) n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, outputBytes, destination, Nat.mul_assoc]
  have words : ∀ row < n, ∀ limb < inputLimbs p,
      initial.getMem (word (source n (inputLimbs p) row limb)) = encoded row limb := by
    intro row hr limb hl
    have got := dimensionInitial_limb hp hn image basis S a b ⟨row, hr⟩ ⟨0, pos⟩ limb hl
    simpa only [initial, encoded, dif_pos hr, source, Nat.mul_zero, Nat.add_zero, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using got
  obtain ⟨halted, outputs, cycles⟩ := execute_copy initial encoded sizes (copyAccess sizes S) enough
    rfl rfl (congrArg word base) rfl rfl rfl (congrArg word endBase) words
  refine ⟨halted, ?_, cycles⟩
  funext i
  have encoded_eq (j : Nat) : encoded i.val j = signedLimb (basis i ⟨0, pos⟩) j := by
    simp only [encoded, dif_pos i.isLt, Fin.eta]
  change decodeSigned (outputLimbs p a b) (fun j =>
    (execute image W initial (some (dimensionRegions p n image S a b))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * outputLimbs p a b + j)))) = _
  calc
    _ = decodeSigned (outputLimbs p a b) (fun j => padded encoded (inputLimbs p) i.val j) := by
      apply decodeSigned_congr
      intro j hj
      simpa only [riscvDimensionOutputBase, inputBytes, destination, Nat.mul_assoc] using outputs i.val i.isLt j hj
    _ = decodeSigned (inputLimbs p) (signedLimb (basis i ⟨0, pos⟩)) := by
      simpa only [padded, encoded_eq] using
        Starter.decodeSigned_sign_extend inputPositive order.le (signedLimb (basis i ⟨0, pos⟩))
    _ = basis i ⟨0, pos⟩ := by
      have bits : riscvDimensionEntryBits p ≤ 64 * inputLimbs p - 1 := by
        simp only [inputLimbs, WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
        omega
      have cap := (input.2 i ⟨0, pos⟩).trans_le (Nat.pow_le_pow_right (by decide) bits)
      have absolute : |basis i ⟨0, pos⟩| < (2 : Int) ^ (64 * inputLimbs p - 1) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast cap
      exact decodeSigned_signedLimb inputPositive _ (abs_lt.mp absolute).1.le (abs_lt.mp absolute).2

end HermiteSVP.FirstColumnCopy
