import Submission.Input
import Submission.Codec
import RiscvZkvm.Rv64.Logic.BitAux

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- Dispatched first-column copy with shared small-layout loops and a 32-row unrolled
    `(3, 5)` body (370 instructions).

    Entry registers: `a0` input base, `a1` output base, `a2 = k`, `a3 = IL`, `a4 = OL`,
    `a5` output end. The verified layout bands are `(IL, OL) ∈ {(1,3), (1,4), (2,4), (2,5), (3,5)}`.
    The large body starts at row `(-k) mod 32` after biasing the output pointer by `-40*q`, so one
    partial block aligns the remaining whole 32-row blocks. The small loops may write one word
    past the logical output; the next row overwrites it, and the final write lands in scratch. -/

def image : Image := ⟨[
  0x00850513, 0x00300393, 0x06768a63, 0x00200393, 0x02768a63, 0x00361313, 0x00371e13, 0x00053483,
  0x0095b023, 0x43f4d493, 0x0095b423, 0x0095b823, 0x0095bc23, 0x00650533, 0x01c585b3, 0xfef590e3,
  0x57c0006f, 0x00461313, 0x00371e13, 0x00053483, 0x0095b023, 0x00853483, 0x0095b423, 0x43f4d493,
  0x0095b823, 0x0095bc23, 0x0295b023, 0x00650533, 0x01c585b3, 0xfcf59ce3, 0x5440006f, 0x00361313,
  0x00461393, 0x00730333, 0x01f67393, 0x02038463, 0x407003b3, 0x01f3f393, 0x00539e13, 0x00339e93,
  0x01de03b3, 0x407585b3, 0x00000417, 0x00740433, 0x00c40067, 0x00053483, 0x0095b023, 0x00853483,
  0x0095b423, 0x01053483, 0x0095b823, 0x43f4d493, 0x0095bc23, 0x0295b023, 0x00650533, 0x00053483,
  0x0295b423, 0x00853483, 0x0295b823, 0x01053483, 0x0295bc23, 0x43f4d493, 0x0495b023, 0x0495b423,
  0x00650533, 0x00053483, 0x0495b823, 0x00853483, 0x0495bc23, 0x01053483, 0x0695b023, 0x43f4d493,
  0x0695b423, 0x0695b823, 0x00650533, 0x00053483, 0x0695bc23, 0x00853483, 0x0895b023, 0x01053483,
  0x0895b423, 0x43f4d493, 0x0895b823, 0x0895bc23, 0x00650533, 0x00053483, 0x0a95b023, 0x00853483,
  0x0a95b423, 0x01053483, 0x0a95b823, 0x43f4d493, 0x0a95bc23, 0x0c95b023, 0x00650533, 0x00053483,
  0x0c95b423, 0x00853483, 0x0c95b823, 0x01053483, 0x0c95bc23, 0x43f4d493, 0x0e95b023, 0x0e95b423,
  0x00650533, 0x00053483, 0x0e95b823, 0x00853483, 0x0e95bc23, 0x01053483, 0x1095b023, 0x43f4d493,
  0x1095b423, 0x1095b823, 0x00650533, 0x00053483, 0x1095bc23, 0x00853483, 0x1295b023, 0x01053483,
  0x1295b423, 0x43f4d493, 0x1295b823, 0x1295bc23, 0x00650533, 0x00053483, 0x1495b023, 0x00853483,
  0x1495b423, 0x01053483, 0x1495b823, 0x43f4d493, 0x1495bc23, 0x1695b023, 0x00650533, 0x00053483,
  0x1695b423, 0x00853483, 0x1695b823, 0x01053483, 0x1695bc23, 0x43f4d493, 0x1895b023, 0x1895b423,
  0x00650533, 0x00053483, 0x1895b823, 0x00853483, 0x1895bc23, 0x01053483, 0x1a95b023, 0x43f4d493,
  0x1a95b423, 0x1a95b823, 0x00650533, 0x00053483, 0x1a95bc23, 0x00853483, 0x1c95b023, 0x01053483,
  0x1c95b423, 0x43f4d493, 0x1c95b823, 0x1c95bc23, 0x00650533, 0x00053483, 0x1e95b023, 0x00853483,
  0x1e95b423, 0x01053483, 0x1e95b823, 0x43f4d493, 0x1e95bc23, 0x2095b023, 0x00650533, 0x00053483,
  0x2095b423, 0x00853483, 0x2095b823, 0x01053483, 0x2095bc23, 0x43f4d493, 0x2295b023, 0x2295b423,
  0x00650533, 0x00053483, 0x2295b823, 0x00853483, 0x2295bc23, 0x01053483, 0x2495b023, 0x43f4d493,
  0x2495b423, 0x2495b823, 0x00650533, 0x00053483, 0x2495bc23, 0x00853483, 0x2695b023, 0x01053483,
  0x2695b423, 0x43f4d493, 0x2695b823, 0x2695bc23, 0x00650533, 0x00053483, 0x2895b023, 0x00853483,
  0x2895b423, 0x01053483, 0x2895b823, 0x43f4d493, 0x2895bc23, 0x2a95b023, 0x00650533, 0x00053483,
  0x2a95b423, 0x00853483, 0x2a95b823, 0x01053483, 0x2a95bc23, 0x43f4d493, 0x2c95b023, 0x2c95b423,
  0x00650533, 0x00053483, 0x2c95b823, 0x00853483, 0x2c95bc23, 0x01053483, 0x2e95b023, 0x43f4d493,
  0x2e95b423, 0x2e95b823, 0x00650533, 0x00053483, 0x2e95bc23, 0x00853483, 0x3095b023, 0x01053483,
  0x3095b423, 0x43f4d493, 0x3095b823, 0x3095bc23, 0x00650533, 0x00053483, 0x3295b023, 0x00853483,
  0x3295b423, 0x01053483, 0x3295b823, 0x43f4d493, 0x3295bc23, 0x3495b023, 0x00650533, 0x00053483,
  0x3495b423, 0x00853483, 0x3495b823, 0x01053483, 0x3495bc23, 0x43f4d493, 0x3695b023, 0x3695b423,
  0x00650533, 0x00053483, 0x3695b823, 0x00853483, 0x3695bc23, 0x01053483, 0x3895b023, 0x43f4d493,
  0x3895b423, 0x3895b823, 0x00650533, 0x00053483, 0x3895bc23, 0x00853483, 0x3a95b023, 0x01053483,
  0x3a95b423, 0x43f4d493, 0x3a95b823, 0x3a95bc23, 0x00650533, 0x00053483, 0x3c95b023, 0x00853483,
  0x3c95b423, 0x01053483, 0x3c95b823, 0x43f4d493, 0x3c95bc23, 0x3e95b023, 0x00650533, 0x00053483,
  0x3e95b423, 0x00853483, 0x3e95b823, 0x01053483, 0x3e95bc23, 0x43f4d493, 0x4095b023, 0x4095b423,
  0x00650533, 0x00053483, 0x4095b823, 0x00853483, 0x4095bc23, 0x01053483, 0x4295b023, 0x43f4d493,
  0x4295b423, 0x4295b823, 0x00650533, 0x00053483, 0x4295bc23, 0x00853483, 0x4495b023, 0x01053483,
  0x4495b423, 0x43f4d493, 0x4495b823, 0x4495bc23, 0x00650533, 0x00053483, 0x4695b023, 0x00853483,
  0x4695b423, 0x01053483, 0x4695b823, 0x43f4d493, 0x4695bc23, 0x4895b023, 0x00650533, 0x00053483,
  0x4895b423, 0x00853483, 0x4895b823, 0x01053483, 0x4895bc23, 0x43f4d493, 0x4a95b023, 0x4a95b423,
  0x00650533, 0x00053483, 0x4a95b823, 0x00853483, 0x4a95bc23, 0x01053483, 0x4c95b023, 0x43f4d493,
  0x4c95b423, 0x4c95b823, 0x00650533, 0x00053483, 0x4c95bc23, 0x00853483, 0x4e95b023, 0x01053483,
  0x4e95b423, 0x43f4d493, 0x4e95b823, 0x4e95bc23, 0x00650533, 0x50058593, 0xaef59ee3, 0x00100293,
  0x00000513, 0x00000073,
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
  scratchStore : regions.permits image (word (destination n mi mo n 0)).toNat 8 true = true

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

private theorem MemoryReady.weaken {n mi mo row upto upto' : Nat} {input : Nat → Nat → Word}
    {s : State} (ready : MemoryReady n mi mo input row upto s) (h : upto' ≤ upto) :
    MemoryReady n mi mo input row upto' s := by
  refine ⟨ready.inputs, ?_⟩
  intro i hi limb hl before
  exact ready.outputs i hi limb hl (by omega)

/-! ## Machine-level building blocks -/

deriving instance DecidableEq for Instruction

private def pcw (c : Nat) : Word := word (4096 + 4 * c)

/-- Branch offsets from the instruction at index `c` to the instruction at index `tgt`. -/
private def offOf21 (c tgt : Nat) : BitVec 21 := BitVec.ofInt 21 (4 * ((tgt : Int) - (c : Int)))
private def offOf (c tgt : Nat) : BitVec 13 := BitVec.ofInt 13 (4 * ((tgt : Int) - (c : Int)))

/-- Instruction `i` sits at code index `c` of the image. -/
private def Code (c : Nat) (i : Instr) : Prop :=
  c < 370 ∧ (image.code[c]?).bind decodeInstruction = some (.base i)

private instance (c : Nat) (i : Instr) : Decidable (Code c i) := by
  unfold Code; infer_instance

private theorem pcw_succ (c : Nat) : pcw c + 4 = pcw (c + 1) := by
  unfold pcw word
  rw [show (4 : Word) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  apply congrArg
  omega

private theorem shr3 (k : Nat) (h : k < 2 ^ 64) : word k >>> 3 = word (k / 8) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  rw [Nat.shiftRight_eq_div_pow]
  have : k / 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]

private theorem twoPow_eq (s : Nat) : BitVec.twoPow 64 s = word (2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_twoPow]

private theorem shl_ofNat (x s : Nat) : word x <<< s = word (x * 2 ^ s) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, twoPow_eq, ← BitVec.ofNat_mul]

/-- What a one-instruction step did to the machine state. -/
private structure Effect (s t : State) (rd : Reg) (v : Word) (pc : Word) : Prop where
  pc : t.pc = pc
  val : rd ≠ .x0 → t.getReg rd = v
  other : ∀ r, r ≠ rd → t.getReg r = s.getReg r
  mem : ∀ a, t.getMem a = s.getMem a

private theorem effect_reg (s : State) (rd : Reg) (v : Word) :
    Effect s ((s.setReg rd v).setPC (s.pc + 4)) rd v (s.pc + 4) := by
  refine ⟨rfl, fun h => ?_, fun r h => ?_, fun a => ?_⟩
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_eq h
  · rw [MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm h)
  · cases rd <;> rfl

private theorem fetch_code {s : State} {c : Nat} {i : Instr} (hc : Code c i)
    (pc : s.pc = pcw c) : fetch image s = some (.base i) :=
  fetch_of_code image s c (.base i) (by have := hc.1; omega) pc hc.2

private theorem do_alu {s : State} {c : Nat} {i : Instr} {rd : Reg} {v : Word}
    {regions : MemoryRegions}
    (hc : Code c i) (pc : s.pc = pcw c)
    (allowed : instructionMemoryAllowed (some regions) image s (.base i) = true)
    (stepped : ordinaryStep s (.base i) = some (execInstrBr s i))
    (cyc : instructionCycles (.base i) = 1)
    (sem : execInstrBr s i = (s.setReg rd v).setPC (s.pc + 4)) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ Effect s t rd v (pcw (c + 1)) := by
  refine ⟨execInstrBr s i, ?_, ?_⟩
  · have g := GuardedRuns.ordinary (fetch_code hc pc) allowed stepped
    rwa [cyc] at g
  · have e : Effect s (execInstrBr s i) rd v (s.pc + 4) := by
      rw [sem]; exact effect_reg s rd v
    have : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [← this]; exact e

private theorem do_beq {s : State} {c tgt : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    {regions : MemoryRegions}
    (hc : Code c (.BEQ rs1 rs2 off)) (pc : s.pc = pcw c)
    (target : pcw c + signExtend13 off = pcw tgt) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧
      t.pc = (if s.getReg rs1 = s.getReg rs2 then pcw tgt else pcw (c + 1)) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have key : execInstrBr s (.BEQ rs1 rs2 off) = if s.getReg rs1 == s.getReg rs2
      then s.setPC (s.pc + signExtend13 off) else s.setPC (s.pc + 4) := rfl
  refine ⟨execInstrBr s (.BEQ rs1 rs2 off), GuardedRuns.ordinary (fetch_code hc pc) rfl rfl,
    ?_, ?_, ?_⟩
  · have h1 : s.pc + signExtend13 off = pcw tgt := by rw [pc]; exact target
    have h2 : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [key]
    by_cases h : s.getReg rs1 = s.getReg rs2
    · rw [if_pos (beq_iff_eq.mpr h), if_pos h]; exact h1
    · rw [if_neg (by simpa using h), if_neg h]; exact h2
  · intro r
    rw [key]
    split <;> simp
  · intro a
    rw [key]
    split <;> rfl

private theorem do_bne {s : State} {c tgt : Nat} {rs1 rs2 : Reg} {off : BitVec 13}
    {regions : MemoryRegions}
    (hc : Code c (.BNE rs1 rs2 off)) (pc : s.pc = pcw c)
    (target : pcw c + signExtend13 off = pcw tgt) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧
      t.pc = (if s.getReg rs1 = s.getReg rs2 then pcw (c + 1) else pcw tgt) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have key : execInstrBr s (.BNE rs1 rs2 off) = if s.getReg rs1 != s.getReg rs2
      then s.setPC (s.pc + signExtend13 off) else s.setPC (s.pc + 4) := rfl
  refine ⟨execInstrBr s (.BNE rs1 rs2 off), GuardedRuns.ordinary (fetch_code hc pc) rfl rfl,
    ?_, ?_, ?_⟩
  · have h1 : s.pc + signExtend13 off = pcw tgt := by rw [pc]; exact target
    have h2 : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [key]
    by_cases h : s.getReg rs1 = s.getReg rs2
    · rw [if_neg (by simp [h]), if_pos h]; exact h2
    · rw [if_pos (bne_iff_ne.mpr h), if_neg h]; exact h1
  · intro r
    rw [key]
    split <;> simp
  · intro a
    rw [key]
    split <;> rfl

private theorem word_and_one_zero_of_even {N : Nat} (hN : N < 2 ^ 64) (h : N % 2 = 0) :
    word N &&& (1 : Word) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (1 : Word).toNat = 1 := by decide
  have h0 : (0 : Word).toNat = 0 := by decide
  rw [h1, h0]
  change N % 2 ^ 64 &&& 1 = 0
  rw [Nat.mod_eq_of_lt hN]
  have hm : N &&& 1 = N % 2 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod N 1
  rw [h] at hm
  exact hm

private theorem word_and31 {N : Nat} (hN : N < 2 ^ 64) :
    word N &&& word 31 = word (N % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hN]
  have h31 : 31 % 2 ^ 64 = 31 := by decide
  rw [h31, show 31 = 2 ^ 5 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hmod : N % 32 < 2 ^ 64 := by
    have := Nat.mod_lt N (by decide : 0 < 32); omega
  rw [Nat.mod_eq_of_lt hmod]

private theorem word_zero_sub_and31 {q : Nat} (hq : 0 < q) (hq32 : q < 32) :
    (word 0 - word q) &&& word 31 = word (32 - q) := by
  have hq64 : q < 2 ^ 64 := by omega
  have hzero : word 0 - word q = word (2 ^ 64 - q) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h0 : 0 % 2 ^ 64 = 0 := by decide
    rw [h0, Nat.mod_eq_of_lt hq64]
    rw [show 2 ^ 64 - q + 0 = 2 ^ 64 - q by omega]
  rw [hzero, word_and31 (by omega)]
  apply congrArg word
  omega

private theorem word_sub_word {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : b ≤ a) :
    word a - word b = word (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [show 2 ^ 64 - b + a = 2 ^ 64 + (a - b) by omega, Nat.add_mod_left]

private theorem jalr_body_target (q : Nat) (hq : q < 32) :
    ((word (4096 + 4 * 42) + word (40 * q) + signExtend12 (BitVec.ofNat 12 12)) &&&
      ~~~(1 : Word)) = pcw (45 + 10 * q) := by
  have hse : signExtend12 (BitVec.ofNat 12 12) = word 12 := by decide
  rw [hse]
  have hsum : word (4096 + 4 * 42) + word (40 * q) + word 12 =
      word (4096 + 4 * (45 + 10 * q)) := by
    rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
    apply congrArg word
    ring
  rw [hsum]
  apply RiscvZkvm.Rv64.BitAux.word_andn_one_of_even
  apply word_and_one_zero_of_even
  · have : q < 2 ^ 64 := by omega
    omega
  · omega

private theorem do_jal_x0 {s : State} {c tgt : Nat} {off : BitVec 21}
    {regions : MemoryRegions}
    (hc : Code c (.JAL .x0 off)) (pc : s.pc = pcw c)
    (target : pcw c + signExtend21 off = pcw tgt) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw tgt ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have key : execInstrBr s (.JAL .x0 off) = s.setPC (s.pc + signExtend21 off) := rfl
  refine ⟨execInstrBr s (.JAL .x0 off), GuardedRuns.ordinary (fetch_code hc pc) rfl rfl,
    ?_, ?_, ?_⟩
  · have h1 : s.pc + signExtend21 off = pcw tgt := by rw [pc]; exact target
    rw [key]; exact h1
  · intro r; rw [key]; cases r <;> rfl
  · intro a; rw [key]; rfl

private theorem do_jalr_x0 {s : State} {c tgt : Nat} {rs1 : Reg} {off : BitVec 12}
    {regions : MemoryRegions}
    (hc : Code c (.JALR .x0 rs1 off)) (pc : s.pc = pcw c)
    (target : (s.getReg rs1 + signExtend12 off) &&& ~~~(1 : Word) = pcw tgt) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw tgt ∧
      (∀ r, t.getReg r = s.getReg r) ∧ (∀ a, t.getMem a = s.getMem a) := by
  have key : execInstrBr s (.JALR .x0 rs1 off) =
      s.setPC ((s.getReg rs1 + signExtend12 off) &&& ~~~(1 : Word)) := rfl
  refine ⟨execInstrBr s (.JALR .x0 rs1 off), GuardedRuns.ordinary (fetch_code hc pc) rfl rfl,
    ?_, ?_, ?_⟩
  · rw [key, target]
    rfl
  · intro r; rw [key]; cases r <;> rfl
  · intro a; rw [key]; rfl

private theorem do_ld {s : State} {c : Nat} {rd rs1 : Reg} {off : BitVec 12}
    {regions : MemoryRegions}
    (hc : Code c (.LD rd rs1 off)) (pc : s.pc = pcw c)
    (perm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 false = true)
    (valid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧
      Effect s t rd (s.getMem (s.getReg rs1 + signExtend12 off)) (pcw (c + 1)) := by
  have step : ordinaryStep s (.base (.LD rd rs1 off)) = some (execInstrBr s (.LD rd rs1 off)) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then _ else none) = _
    rw [valid]; rfl
  have g : GuardedRuns regions image s (execInstrBr s (.LD rd rs1 off)) 1 1 :=
    GuardedRuns.ordinary (fetch_code hc pc) perm step
  refine ⟨_, g, ?_⟩
  have e : Effect s (execInstrBr s (.LD rd rs1 off)) rd
      (s.getMem (s.getReg rs1 + signExtend12 off)) (s.pc + 4) := effect_reg s rd _
  have : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
  rw [← this]; exact e

private theorem do_sd {s : State} {c : Nat} {rs1 rs2 : Reg} {off : BitVec 12}
    {regions : MemoryRegions}
    (hc : Code c (.SD rs1 rs2 off)) (pc : s.pc = pcw c)
    (perm : regions.permits image (s.getReg rs1 + signExtend12 off).toNat 8 true = true)
    (valid : accessValid (s.getReg rs1 + signExtend12 off) 8 = true) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw (c + 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧
      (∀ a, t.getMem a = if a = s.getReg rs1 + signExtend12 off then s.getReg rs2
        else s.getMem a) := by
  have step : ordinaryStep s (.base (.SD rs1 rs2 off)) = some (execInstrBr s (.SD rs1 rs2 off)) := by
    change (if accessValid (s.getReg rs1 + signExtend12 off) 8 then _ else none) = _
    rw [valid]; rfl
  have g : GuardedRuns regions image s (execInstrBr s (.SD rs1 rs2 off)) 1 1 :=
    GuardedRuns.ordinary (fetch_code hc pc) perm step
  refine ⟨_, g, ?_, ?_, ?_⟩
  · have : s.pc + 4 = pcw (c + 1) := by rw [pc]; exact pcw_succ c
    rw [← this]; rfl
  · intro r; cases r <;> rfl
  · intro a
    change (s.setMem (s.getReg rs1 + signExtend12 off) (s.getReg rs2)).getMem a = _
    simp [MachineState.getMem, MachineState.setMem]

private theorem dest_ne {n mi mo a b : Nat} (sizes : Sizes n mi mo) (ha : a ≤ n) (hb : b ≤ n)
    (h : a ≠ b) : word (destination n mi mo a 0) ≠ word (destination n mi mo b 0) := by
  have bi := destination_bounds_le sizes ha (Nat.zero_le mo)
  have bj := destination_bounds_le sizes hb (Nat.zero_le mo)
  unfold MEMORY_BYTES at bi bj
  apply encoded_ne (by omega) (by omega)
  intro same
  apply h
  unfold destination at same
  have hmo : 0 < mo := lt_trans sizes.ipos sizes.order
  have : a * mo = b * mo := by omega
  exact Nat.eq_of_mul_eq_mul_right hmo this

private theorem dest_eq_iff {n mi mo a b : Nat} (sizes : Sizes n mi mo) (ha : a ≤ n) (hb : b ≤ n) :
    word (destination n mi mo a 0) = word (destination n mi mo b 0) ↔ a = b :=
  ⟨fun h => by_contra fun ne => dest_ne sizes ha hb ne h, fun h => by rw [h]⟩

/-! ## Limb steps -/

private theorem load_step {n mi mo row l c : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hl : l < mi)
    (hc : Code c (.LD .x9 .x10 (BitVec.ofNat 12 (8 * l))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * l)) = word (8 * l))
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row 0))
    (mem : MemoryReady n mi mo input row l s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ Effect s t .x9 (input row l) (pcw (c + 1)) := by
  have addr : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * l)) =
      word (source n mi row l) := by
    rw [hse, src, ← BitVec.ofNat_add]; apply congrArg word; unfold source; omega
  have sep := source_strict_bounds sizes hr hl
  have zeroBound := destination_bounds sizes sizes.npos (lt_trans sizes.ipos sizes.order)
  have valid : accessValid (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * l))) 8 = true := by
    rw [addr]; apply access_word (by omega)
    unfold source DIMENSION_INPUT_BASE; omega
  have perm : regions.permits image
      (s.getReg .x10 + signExtend12 (BitVec.ofNat 12 (8 * l))).toNat 8 false = true := by
    rw [addr]; exact access.load row hr l hl
  obtain ⟨t, g, e⟩ := do_ld hc pc perm valid
  rw [addr, mem.inputs row hr l hl] at e
  exact ⟨t, g, e⟩

private theorem store_step_at {n mi mo row l c B off : Nat} {rs1 : Reg}
    {input : Nat → Nat → Word} {s : State} {regions : MemoryRegions} (sizes : Sizes n mi mo)
    (access : CopyAccess n mi mo regions) (hr : row < n) (hl : l < mo)
    (hc : Code c (.SD rs1 .x9 (BitVec.ofNat 12 off))) (hse : signExtend12 (BitVec.ofNat 12 off) = word off)
    (haddr : B + off = destination n mi mo row l)
    (pc : s.pc = pcw c) (dst : s.getReg rs1 = word B)
    (x9 : s.getReg .x9 = padded input mi row l)
    (mem : MemoryReady n mi mo input row l s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw (c + 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemoryReady n mi mo input row (l + 1) t := by
  have addr : s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off) =
      word (destination n mi mo row l) := by
    rw [hse, dst, ← BitVec.ofNat_add]; apply congrArg word; omega
  have bound := destination_bounds sizes hr hl
  have valid : accessValid (s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off)) 8 = true := by
    rw [addr]; apply access_word bound
    unfold destination DIMENSION_INPUT_BASE; omega
  have perm : regions.permits image
      (s.getReg rs1 + signExtend12 (BitVec.ofNat 12 off)).toNat 8 true = true := by
    rw [addr]; exact access.store row hr l hl
  obtain ⟨t, g, pcn, regs, mems⟩ := do_sd hc pc perm valid
  refine ⟨t, g, pcn, regs, MemoryReady.store sizes hr hl mem ?_⟩
  intro a
  rw [mems a, addr, x9]

private theorem store_step {n mi mo row l c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (hl : l < mo)
    (hc : Code c (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * l))))
    (hse : signExtend12 (BitVec.ofNat 12 (off + 8 * l)) = word (off + 8 * l))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (dst : s.getReg .x11 = word D)
    (x9 : s.getReg .x9 = padded input mi row l)
    (mem : MemoryReady n mi mo input row l s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw (c + 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemoryReady n mi mo input row (l + 1) t := by
  apply store_step_at sizes access hr hl hc hse _ pc dst x9 mem
  unfold destination at hD ⊢
  omega


private theorem source_destination_over_ne {n mi mo row i limb : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hi : i < n) (hl : limb < mi) :
    word (source n mi i limb) ≠ word (destination n mi mo row mo) := by
  have sep := source_strict_bounds sizes hi hl
  have finish := destination_bounds_le sizes (Nat.le_of_lt hr) (Nat.le_refl mo)
  have order : destination n mi mo 0 0 ≤ destination n mi mo row mo := by
    unfold destination
    omega
  unfold MEMORY_BYTES at finish
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem destination_over_ne {n mi mo row i li : Nat} (sizes : Sizes n mi mo)
    (hr : row < n) (hi : i < n) (hl : li < mo)
    (before : i < row ∨ i = row ∧ li < mo) :
    word (destination n mi mo i li) ≠ word (destination n mi mo row mo) := by
  have hli : li ≤ mo := by omega
  have bi := destination_bounds_le sizes (Nat.le_of_lt hi) hli
  have bj := destination_bounds_le sizes (Nat.le_of_lt hr) (Nat.le_refl mo)
  have hmul : i * mo + li < row * mo + mo := by
    rcases before with h | h
    · have step := Nat.mul_le_mul_right mo (Nat.succ_le_of_lt h)
      simp only [Nat.succ_mul] at step
      omega
    · rcases h with ⟨rfl, hlt⟩
      omega
  unfold MEMORY_BYTES at bi bj
  apply encoded_ne (by omega) (by omega)
  unfold destination
  omega

private theorem MemoryReady.overstore {n mi mo row : Nat} {input : Nat → Nat → Word}
    {s t : State} {v : Word} (sizes : Sizes n mi mo) (hr : row < n)
    (ready : MemoryReady n mi mo input row mo s)
    (mem : ∀ a, t.getMem a = if a = word (destination n mi mo row mo) then v
      else s.getMem a) : MemoryReady n mi mo input row mo t := by
  constructor
  · intro i hi limb hl
    rw [mem, if_neg (source_destination_over_ne sizes hr hi hl)]
    exact ready.inputs i hi limb hl
  · intro i hi limb hl before
    rw [mem, if_neg (destination_over_ne sizes hr hi hl before)]
    exact ready.outputs i hi limb hl before

private theorem overstore_perm {n mi mo row : Nat} {regions : MemoryRegions}
    (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions) (hr : row < n) :
    regions.permits image (word (destination n mi mo row mo)).toNat 8 true = true := by
  by_cases h : row + 1 < n
  · have heq : destination n mi mo row mo = destination n mi mo (row + 1) 0 := by
      unfold destination
      ring
    rw [heq]
    exact access.store (row + 1) h 0 (by have := sizes.order; omega)
  · have heq : destination n mi mo row mo = destination n mi mo n 0 := by
      have hrn : row + 1 = n := by omega
      unfold destination
      rw [← hrn]
      ring
    rw [heq]
    exact access.scratchStore

/-- Store one padding limb past the logical row. Intermediate rows write the next
row's limb zero, which is overwritten before it is observed; the final row writes scratch. -/
private theorem overstore_step {n mi mo row c off D : Nat} {input : Nat → Nat → Word}
    {s : State} {regions : MemoryRegions} (sizes : Sizes n mi mo)
    (access : CopyAccess n mi mo regions) (hr : row < n)
    (hc : Code c (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * mo))))
    (hse : signExtend12 (BitVec.ofNat 12 (off + 8 * mo)) = word (off + 8 * mo))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (dst : s.getReg .x11 = word D)
    (mem : MemoryReady n mi mo input row mo s) :
    ∃ t, GuardedRuns regions image s t 1 1 ∧ t.pc = pcw (c + 1) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemoryReady n mi mo input row mo t := by
  have addr : s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * mo)) =
      word (destination n mi mo row mo) := by
    rw [hse, dst, ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination at hD ⊢
    omega
  have bound := destination_bounds_le sizes (Nat.le_of_lt hr) (Nat.le_refl mo)
  have valid : accessValid (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * mo))) 8 = true := by
    rw [addr]
    apply access_word bound
    unfold destination DIMENSION_INPUT_BASE
    omega
  have perm : regions.permits image
      (s.getReg .x11 + signExtend12 (BitVec.ofNat 12 (off + 8 * mo))).toNat 8 true = true := by
    rw [addr]
    exact overstore_perm sizes access hr
  obtain ⟨t, g, pcn, regs, mems⟩ := do_sd hc pc perm valid
  refine ⟨t, g, pcn, regs, MemoryReady.overstore (v := s.getReg .x9) sizes hr mem ?_⟩
  intro a
  rw [mems a, addr]


/-! ## One row -/

/-- The straight-line code of one row starting at index `c`: copy `mi` limbs, extend the sign,
store the remaining `mo - mi` limbs and advance the source pointer. Output stores use offset
`off` from the destination register. -/
private def BodyCode (c mi mo off : Nat) : Prop :=
  (∀ l < mi, Code (c + 2 * l) (.LD .x9 .x10 (BitVec.ofNat 12 (8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (8 * l)) = word (8 * l) ∧
      Code (c + 2 * l + 1) (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * l)) = word (off + 8 * l)) ∧
  Code (c + 2 * mi) (.SRAI .x9 .x9 63) ∧
  (∀ l < mo - mi, Code (c + 2 * mi + 1 + l)
        (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (mi + l)))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * (mi + l))) = word (off + 8 * (mi + l))) ∧
  Code (c + mi + mo + 1) (.ADD .x10 .x10 .x6)

private instance (c mi mo off : Nat) : Decidable (BodyCode c mi mo off) := by
  unfold BodyCode; infer_instance

private theorem copy_pairs {n mi mo row c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n)
    (code : ∀ l < mi, Code (c + 2 * l) (.LD .x9 .x10 (BitVec.ofNat 12 (8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (8 * l)) = word (8 * l) ∧
      Code (c + 2 * l + 1) (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * l))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * l)) = word (off + 8 * l))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row 0))
    (dst : s.getReg .x11 = word D) (mem : MemoryReady n mi mo input row 0 s)
    (k : Nat) (hk : k ≤ mi) :
    ∃ t, GuardedRuns regions image s t (2 * k) (2 * k) ∧ t.pc = pcw (c + 2 * k) ∧
      (∀ r, r ≠ .x9 → t.getReg r = s.getReg r) ∧
      (0 < k → t.getReg .x9 = input row (k - 1)) ∧ MemoryReady n mi mo input row k t := by
  induction k with
  | zero =>
    exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ _ => rfl,
      fun h => absurd h (lt_irrefl 0), mem⟩
  | succ k ih =>
    obtain ⟨m, g1, pcm, frame, _, memm⟩ := ih (by omega)
    obtain ⟨hld, hse1, hsd, hse2⟩ := code k (by omega)
    have srcm : m.getReg .x10 = word (source n mi row 0) := by
      rw [frame _ (by decide), src]
    have dstm : m.getReg .x11 = word D := by rw [frame _ (by decide), dst]
    obtain ⟨m1, gl, el⟩ := load_step sizes access hr (by omega) hld hse1 pcm srcm memm
    have x9v : m1.getReg .x9 = padded input mi row k := by
      rw [el.val (by decide)]; simp [padded, show k < mi by omega]
    have dst1 : m1.getReg .x11 = word D := by rw [el.other _ (by decide), dstm]
    obtain ⟨m2, gs, pcs, regs2, mem2⟩ := store_step sizes access hr
      (by have := sizes.order; omega) hsd hse2 hD el.pc dst1 x9v (memm.congr el.mem)
    have total := (g1.thenDo gl).thenDo gs
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega] at total
    refine ⟨m2, total, ?_, ?_, ?_, mem2⟩
    · rw [pcs, show c + 2 * k + 1 + 1 = c + 2 * (k + 1) by omega]
    · intro r hr9; rw [regs2, el.other r hr9, frame r hr9]
    · intro _; rw [regs2, x9v]; simp [padded, show k < mi by omega]

private theorem pad_stores {n mi mo row c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n)
    (code : ∀ l < mo - mi, Code (c + l) (.SD .x11 .x9 (BitVec.ofNat 12 (off + 8 * (mi + l)))) ∧
      signExtend12 (BitVec.ofNat 12 (off + 8 * (mi + l))) = word (off + 8 * (mi + l)))
    (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (dst : s.getReg .x11 = word D)
    (x9 : s.getReg .x9 = (input row (mi - 1)).sshiftRight 63)
    (mem : MemoryReady n mi mo input row mi s) (k : Nat) (hk : k ≤ mo - mi) :
    ∃ t, GuardedRuns regions image s t k k ∧ t.pc = pcw (c + k) ∧
      (∀ r, t.getReg r = s.getReg r) ∧ MemoryReady n mi mo input row (mi + k) t := by
  induction k with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ => rfl, by simpa using mem⟩
  | succ k ih =>
    obtain ⟨m, g1, pcm, frame, memm⟩ := ih (by omega)
    obtain ⟨hsd, hse⟩ := code k (by omega)
    have x9m : m.getReg .x9 = padded input mi row (mi + k) := by
      rw [frame, x9]; simp [padded]
    have dstm : m.getReg .x11 = word D := by rw [frame, dst]
    obtain ⟨m2, gs, pcs, regs2, mem2⟩ := store_step (l := mi + k) sizes access hr
      (by omega) hsd hse hD pcm dstm x9m memm
    refine ⟨m2, g1.thenDo gs, ?_, fun r => by rw [regs2, frame], mem2⟩
    exact pcs

private theorem row_body {n mi mo row c off D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hr : row < n) (code : BodyCode c mi mo off) (hD : destination n mi mo row 0 = D + off)
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row 0))
    (dst : s.getReg .x11 = word D) (stride : s.getReg .x6 = word (8 * (n * mi)))
    (mem : MemoryReady n mi mo input row 0 s) :
    ∃ t, GuardedRuns regions image s t (mi + mo + 2) (mi + mo + 2) ∧
      t.pc = pcw (c + (mi + mo + 2)) ∧
      (∀ r, r ≠ .x9 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      t.getReg .x10 = word (source n mi (row + 1) 0) ∧
      MemoryReady n mi mo input (row + 1) 0 t := by
  obtain ⟨hcopy, hsrai, hpad, hadd⟩ := code
  have order := sizes.order
  obtain ⟨m, g1, pcm, frame1, x9m, memm⟩ :=
    copy_pairs sizes access hr hcopy hD pc src dst mem mi (le_refl mi)
  obtain ⟨m1, g2, e2⟩ := do_alu (regions := regions) (i := .SRAI .x9 .x9 63) (rd := .x9) hsrai pcm rfl rfl rfl rfl
  have x9s : m1.getReg .x9 = (input row (mi - 1)).sshiftRight 63 := by
    rw [e2.val (by decide), x9m sizes.ipos]; rfl
  have dst1 : m1.getReg .x11 = word D := by
    rw [e2.other _ (by decide), frame1 _ (by decide), dst]
  obtain ⟨m2, g3, pc3, regs3, mem3⟩ := pad_stores sizes access hr hpad hD e2.pc dst1 x9s
    (memm.congr e2.mem) (mo - mi) (le_refl _)
  have endIndex : mi + (mo - mi) = mo := by omega
  rw [endIndex] at mem3
  have pc3' : m2.pc = pcw (c + mi + mo + 1) := by
    rw [pc3, show c + 2 * mi + 1 + (mo - mi) = c + mi + mo + 1 by omega]
  obtain ⟨m3, g4, e4⟩ := do_alu (regions := regions) (i := .ADD .x10 .x10 .x6) (rd := .x10)
    hadd pc3' rfl rfl rfl rfl
  have src2 : m2.getReg .x10 = word (source n mi row 0) := by
    rw [regs3, e2.other _ (by decide), frame1 _ (by decide), src]
  have str2 : m2.getReg .x6 = word (8 * (n * mi)) := by
    rw [regs3, e2.other _ (by decide), frame1 _ (by decide), stride]
  have total := ((g1.thenDo g2).thenDo g3).thenDo g4
  rw [show 2 * mi + 1 + (mo - mi) + 1 = mi + mo + 2 by omega] at total
  refine ⟨m3, total, ?_, ?_, ?_, ?_⟩
  · rw [e4.pc, show c + mi + mo + 1 + 1 = c + (mi + mo + 2) by omega]
  · intro r h9 h10
    rw [e4.other r h10, regs3 r, e2.other r h9, frame1 r h9]
  · rw [e4.val (by decide), src2, str2, ← BitVec.ofNat_add]
    apply congrArg word; unfold source; ring
  · exact mem3.advance.congr (fun a => e4.mem a)


/-! ## Loops -/

private theorem block_rows {n mi mo row0 c m off0 D : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hm : row0 + m ≤ n) (hD : destination n mi mo row0 0 = D + off0)
    (code : ∀ j < m, BodyCode (c + (mi + mo + 2) * j) mi mo (off0 + 8 * mo * j))
    (pc : s.pc = pcw c) (src : s.getReg .x10 = word (source n mi row0 0))
    (dst : s.getReg .x11 = word D)
    (stride : s.getReg .x6 = word (8 * (n * mi)))
    (mem : MemoryReady n mi mo input row0 0 s) (j : Nat) (hj : j ≤ m) :
    ∃ t, GuardedRuns regions image s t ((mi + mo + 2) * j) ((mi + mo + 2) * j) ∧
      t.pc = pcw (c + (mi + mo + 2) * j) ∧
      (∀ r, r ≠ .x9 → r ≠ .x10 → t.getReg r = s.getReg r) ∧
      t.getReg .x10 = word (source n mi (row0 + j) 0) ∧
      MemoryReady n mi mo input (row0 + j) 0 t := by
  induction j with
  | zero =>
    exact ⟨s, GuardedRuns.zero _ _ _, by simpa using pc, fun _ _ _ => rfl,
      by simpa using src, by simpa using mem⟩
  | succ j ih =>
    obtain ⟨t, g1, pct, frame, srct, memt⟩ := ih (by omega)
    have dstt : t.getReg .x11 = word D := by
      rw [frame _ (by decide) (by decide)]; exact dst
    have strt : t.getReg .x6 = word (8 * (n * mi)) := by
      rw [frame _ (by decide) (by decide)]; exact stride
    have hDj : destination n mi mo (row0 + j) 0 = D + (off0 + 8 * mo * j) := by
      calc
        destination n mi mo (row0 + j) 0 = destination n mi mo row0 0 + 8 * mo * j := by
          unfold destination; ring
        _ = D + (off0 + 8 * mo * j) := by rw [hD]; ring
    obtain ⟨t2, g2, pc2, frame2, src2, mem2⟩ := row_body (row := row0 + j)
      (off := off0 + 8 * mo * j) sizes access (by omega) (code j (by omega))
      hDj pct srct dstt strt memt
    have e : (mi + mo + 2) * (j + 1) = (mi + mo + 2) * j + (mi + mo + 2) := Nat.mul_succ _ _
    refine ⟨t2, ?_, ?_, ?_, src2, mem2⟩
    · rw [e]; exact g1.thenDo g2
    · rw [pc2, e, Nat.add_assoc]
    · intro r h9 h10; rw [frame2 r h9 h10, frame r h9 h10]

/-- The state at the head of a row loop: `row` rows are done, the loop runs until `stop`. -/
private structure Head (n mi mo stop head exit row : Nat) (er : Reg)
    (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = pcw (if row < stop then head else exit)
  stride : s.getReg .x6 = word (8 * (n * mi))
  src : s.getReg .x10 = word (source n mi row 0)
  dst : s.getReg .x11 = word (destination n mi mo row 0)
  endOut : s.getReg .x15 = word (destination n mi mo n 0)
  stopReg : s.getReg er = word (destination n mi mo stop 0)
  memory : MemoryReady n mi mo input row 0 s

private theorem loop_step {n mi mo stop head exit row m : Nat} {er : Reg}
    {input : Nat → Nat → Word} {s : State} {regions : MemoryRegions}
    (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hm : 0 < m) (hstop : stop ≤ n) (hrow : row + m ≤ stop)
    (her : er ≠ .x9 ∧ er ≠ .x10 ∧ er ≠ .x11)
    (code : ∀ j < m, BodyCode (head + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (hadd : Code (head + (mi + mo + 2) * m) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * m))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * m)) = word (8 * mo * m))
    (hbne : Code (head + (mi + mo + 2) * m + 1)
      (.BNE .x11 er (offOf (head + (mi + mo + 2) * m + 1) head)))
    (htarget : pcw (head + (mi + mo + 2) * m + 1) +
      signExtend13 (offOf (head + (mi + mo + 2) * m + 1) head) = pcw head)
    (hexit : exit = head + (mi + mo + 2) * m + 2)
    (cur : Head n mi mo stop head exit row er input s) :
    ∃ next, GuardedRuns regions image s next ((mi + mo + 2) * m + 2) ((mi + mo + 2) * m + 2) ∧
      Head n mi mo stop head exit (row + m) er input next := by
  have pc0 : s.pc = pcw head := by rw [cur.pc, if_pos (by omega)]
  obtain ⟨t, g1, pc1, frame, src1, mem1⟩ := block_rows (off0 := 0)
    (D := destination n mi mo row 0) sizes access (by omega) (by simp)
    (by simpa using code) pc0 cur.src cur.dst cur.stride cur.memory m (le_refl m)
  have dst1 : t.getReg .x11 = word (destination n mi mo row 0) := by
    rw [frame _ (by decide) (by decide)]; exact cur.dst
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * m)))
    (rd := .x11) hadd pc1 rfl rfl rfl rfl
  have dst2 : t2.getReg .x11 = word (destination n mi mo (row + m) 0) := by
    rw [e2.val (by decide), dst1, hse, ← BitVec.ofNat_add]
    apply congrArg word; unfold destination; ring
  have stop2 : t2.getReg er = word (destination n mi mo stop 0) := by
    rw [e2.other er her.2.2, frame er her.1 her.2.1]; exact cur.stopReg
  obtain ⟨t3, g3, pc3, regs3, mem3⟩ := do_bne (regions := regions) hbne e2.pc htarget
  refine ⟨t3, (g1.thenDo g2).thenDo g3, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pc3, dst2, stop2]
    by_cases more : row + m < stop
    · rw [if_neg (dest_ne sizes (by omega) hstop (by omega)), if_pos more]
    · have heq : row + m = stop := by omega
      rw [heq, if_pos rfl, if_neg (lt_irrefl stop)]
      congr 1; omega
  · rw [regs3, e2.other _ (by decide), frame _ (by decide) (by decide)]; exact cur.stride
  · rw [regs3, e2.other _ (by decide)]; exact src1
  · rw [regs3]; exact dst2
  · rw [regs3, e2.other _ (by decide), frame _ (by decide) (by decide)]; exact cur.endOut
  · rw [regs3]; exact stop2
  · exact mem1.congr (fun a => by rw [mem3, e2.mem])

private theorem loop_runs {n mi mo stop head exit row m : Nat} {er : Reg}
    {input : Nat → Nat → Word} {s : State} {regions : MemoryRegions}
    (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hm : 0 < m) (hstop : stop ≤ n)
    (her : er ≠ .x9 ∧ er ≠ .x10 ∧ er ≠ .x11)
    (code : ∀ j < m, BodyCode (head + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (hadd : Code (head + (mi + mo + 2) * m) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * m))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * m)) = word (8 * mo * m))
    (hbne : Code (head + (mi + mo + 2) * m + 1)
      (.BNE .x11 er (offOf (head + (mi + mo + 2) * m + 1) head)))
    (htarget : pcw (head + (mi + mo + 2) * m + 1) +
      signExtend13 (offOf (head + (mi + mo + 2) * m + 1) head) = pcw head)
    (hexit : exit = head + (mi + mo + 2) * m + 2)
    (cur : Head n mi mo stop head exit row er input s) (t : Nat) (ht : row + m * t ≤ stop) :
    ∃ f, GuardedRuns regions image s f (((mi + mo + 2) * m + 2) * t)
        (((mi + mo + 2) * m + 2) * t) ∧
      Head n mi mo stop head exit (row + m * t) er input f := by
  induction t with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using cur⟩
  | succ t ih =>
    rw [Nat.mul_succ] at ht
    obtain ⟨mid, g1, h1⟩ := ih (by omega)
    obtain ⟨next, g2, h2⟩ := loop_step sizes access hm hstop (by omega) her code hadd hse hbne
      htarget hexit h1
    refine ⟨next, ?_, ?_⟩
    · rw [Nat.mul_succ]; exact g1.thenDo g2
    · simpa only [Nat.mul_succ, Nat.add_assoc] using h2

/-! ## Entering and leaving the loops -/

private theorem epilogue {c : Nat} {s : State} {regions : MemoryRegions}
    (c1 : Code c (.ADDI .x5 .x0 (BitVec.ofNat 12 1)))
    (c2 : Code (c + 1) (.ADDI .x10 .x0 (BitVec.ofNat 12 0)))
    (c3 : Code (c + 2) .ECALL) (pc : s.pc = pcw c) :
    ∃ f, GuardedRuns regions image s f 2 2 ∧ fetch image f = some (.base .ECALL) ∧
      f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧ (∀ a, f.getMem a = s.getMem a) := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .ADDI .x5 .x0 (BitVec.ofNat 12 1))
    (rd := .x5) c1 pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .ADDI .x10 .x0 (BitVec.ofNat 12 0))
    (rd := .x10) c2 e1.pc rfl rfl rfl rfl
  refine ⟨t2, g1.thenDo g2, fetch_code c3 e2.pc, ?_, ?_, fun a => by rw [e2.mem, e1.mem]⟩
  · rw [e2.other .x5 (by decide), e1.val (by decide)]
    exact (by decide : (0#64 + signExtend12 (BitVec.ofNat 12 1) = 1))
  · rw [e2.val (by decide)]
    exact (by decide : (0#64 + signExtend12 (BitVec.ofNat 12 0) = 0))

/-- The program reaches its final `ECALL` after `T` cycles with all outputs written. -/
private def Reaches (n mi mo : Nat) (input : Nat → Nat → Word) (regions : MemoryRegions)
    (s : State) (T : Nat) : Prop :=
  ∃ f, GuardedRuns regions image s f T T ∧ f.getReg .x5 = 1 ∧ f.getReg .x10 = 0 ∧
    fetch image f = some (.base .ECALL) ∧ MemoryReady n mi mo input n 0 f

private theorem Reaches.prepend {n mi mo a T : Nat} {input : Nat → Nat → Word}
    {regions : MemoryRegions} {s t : State} (g : GuardedRuns regions image s t a a)
    (h : Reaches n mi mo input regions t T) : Reaches n mi mo input regions s (a + T) := by
  obtain ⟨f, g2, h5, h10, hf, hm⟩ := h
  exact ⟨f, g.thenDo g2, h5, h10, hf, hm⟩

private theorem Reaches.halt {n mi mo T : Nat} {input : Nat → Nat → Word}
    {regions : MemoryRegions} {s : State} (h : Reaches n mi mo input regions s T) (fuel : Nat)
    (hf : T + 1 ≤ fuel) :
    (execute image fuel s (some regions)).exit = .success ∧
      (∀ row < n, ∀ limb < mo,
        (execute image fuel s (some regions)).state.getMem (word (destination n mi mo row limb)) =
          padded input mi row limb) ∧
      (execute image fuel s (some regions)).cycles = T + 1 := by
  obtain ⟨f, g, h5, h10, hfetch, hm⟩ := h
  have halted := g.halt_success hfetch h5 h10 (fuel - T - 1)
  rw [show T + (fuel - T - 1 + 1) = fuel by omega] at halted
  rw [halted]
  exact ⟨rfl, fun i hi limb hl => hm.outputs i hi limb hl (Or.inl hi), rfl⟩

/-- Registers `a0`..`a5` and the input buffer, as the dispatch code leaves them. -/
private structure Ctx (n mi mo : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  src : s.getReg .x10 = word (source n mi 0 0)
  dst : s.getReg .x11 = word (destination n mi mo 0 0)
  cnt : s.getReg .x12 = word n
  inw : s.getReg .x13 = word mi
  outw : s.getReg .x14 = word mo
  endOut : s.getReg .x15 = word (destination n mi mo n 0)
  memory : MemoryReady n mi mo input 0 0 s

private theorem Ctx.eff {n mi mo : Nat} {input : Nat → Nat → Word} {s t : State} {rd : Reg}
    {v pc : Word} (ctx : Ctx n mi mo input s) (e : Effect s t rd v pc)
    (h : rd ≠ .x10 ∧ rd ≠ .x11 ∧ rd ≠ .x12 ∧ rd ≠ .x13 ∧ rd ≠ .x14 ∧ rd ≠ .x15 := by decide) :
    Ctx n mi mo input t := by
  obtain ⟨h10, h11, h12, h13, h14, h15⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ctx.memory.congr e.mem⟩
  · rw [e.other _ (Ne.symm h10)]; exact ctx.src
  · rw [e.other _ (Ne.symm h11)]; exact ctx.dst
  · rw [e.other _ (Ne.symm h12)]; exact ctx.cnt
  · rw [e.other _ (Ne.symm h13)]; exact ctx.inw
  · rw [e.other _ (Ne.symm h14)]; exact ctx.outw
  · rw [e.other _ (Ne.symm h15)]; exact ctx.endOut

private theorem Ctx.same {n mi mo : Nat} {input : Nat → Nat → Word} {s t : State}
    (ctx : Ctx n mi mo input s) (regs : ∀ r, t.getReg r = s.getReg r)
    (mem : ∀ a, t.getMem a = s.getMem a) : Ctx n mi mo input t :=
  ⟨by rw [regs]; exact ctx.src, by rw [regs]; exact ctx.dst, by rw [regs]; exact ctx.cnt,
    by rw [regs]; exact ctx.inw, by rw [regs]; exact ctx.outw, by rw [regs]; exact ctx.endOut,
    ctx.memory.congr mem⟩

/-- `addi t2, zero, K; beq r, t2, target`: a two-instruction compare-and-branch. -/
private theorem cmp_branch {n mi mo c tgt K : Nat} {r : Reg} {input : Nat → Nat → Word}
    {s : State} {regions : MemoryRegions} (hr : r ≠ .x7)
    (c1 : Code c (.ADDI .x7 .x0 (BitVec.ofNat 12 K)))
    (hK : signExtend12 (BitVec.ofNat 12 K) = word K)
    (c2 : Code (c + 1) (.BEQ r .x7 (offOf (c + 1) tgt)))
    (target : pcw (c + 1) + signExtend13 (offOf (c + 1) tgt) = pcw tgt)
    (pc : s.pc = pcw c) (ctx : Ctx n mi mo input s) :
    ∃ t, GuardedRuns regions image s t 2 2 ∧
      t.pc = (if s.getReg r = word K then pcw tgt else pcw (c + 2)) ∧
      Ctx n mi mo input t := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .ADDI .x7 .x0 (BitVec.ofNat 12 K))
    (rd := .x7) c1 pc rfl rfl rfl rfl
  have x7v : t1.getReg .x7 = word K := by
    rw [e1.val (by decide), hK]
    exact (by simp [MachineState.getReg] : s.getReg .x0 + word K = word K)
  obtain ⟨t2, g2, pc2, regs2, mem2⟩ := do_beq (regions := regions) c2 e1.pc target
  refine ⟨t2, g1.thenDo g2, ?_, (ctx.eff e1).same regs2 mem2⟩
  rw [pc2, e1.other r hr, x7v]


/-! ## The specialised paths -/

private theorem shl_ofNat' (x s m : Nat) (h : 2 ^ s = m) : word x <<< s = word (x * m) := by
  rw [shl_ofNat, h]

/-- Flat one-row loop for a fixed band: `slli t1, a2, sh` then the row loop. -/
private theorem flat_path {n mi mo sh c0 : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (hsh : 8 * mi = 2 ^ sh) (hsh6 : sh < 64)
    (c_sl : Code c0 (.SLLI .x6 .x12 (BitVec.ofNat 6 sh)))
    (body : ∀ j < 1, BodyCode (c0 + 1 + (mi + mo + 2) * j) mi mo (8 * mo * j))
    (hadd : Code (c0 + 1 + (mi + mo + 2) * 1) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * mo * 1))))
    (hse : signExtend12 (BitVec.ofNat 12 (8 * mo * 1)) = word (8 * mo * 1))
    (hbne : Code (c0 + 1 + (mi + mo + 2) * 1 + 1)
      (.BNE .x11 .x15 (offOf (c0 + 1 + (mi + mo + 2) * 1 + 1) (c0 + 1))))
    (htarget : pcw (c0 + 1 + (mi + mo + 2) * 1 + 1) +
      signExtend13 (offOf (c0 + 1 + (mi + mo + 2) * 1 + 1) (c0 + 1)) = pcw (c0 + 1))
    (e1 : Code (c0 + 1 + (mi + mo + 2) * 1 + 2) (.ADDI .x5 .x0 (BitVec.ofNat 12 1)))
    (e2 : Code (c0 + 1 + (mi + mo + 2) * 1 + 2 + 1) (.ADDI .x10 .x0 (BitVec.ofNat 12 0)))
    (e3 : Code (c0 + 1 + (mi + mo + 2) * 1 + 2 + 2) .ECALL)
    (pc : s.pc = pcw c0) (ctx : Ctx n mi mo input s) :
    Reaches n mi mo input regions s (1 + ((mi + mo + 2) * 1 + 2) * n + 2) := by
  obtain ⟨t1, g1, e⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 sh))
    (rd := .x6) c_sl pc rfl rfl rfl rfl
  have hs : (BitVec.ofNat 6 sh).toNat = sh := by
    rw [BitVec.toNat_ofNat]
    have h : (2 : Nat) ^ 6 = 64 := by norm_num
    exact Nat.mod_eq_of_lt (by omega)
  have hhead : Head n mi mo n (c0 + 1) (c0 + 1 + (mi + mo + 2) * 1 + 2) 0 .x15 input t1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e.pc, if_pos sizes.npos]
    · rw [e.val (by decide), hs, ctx.cnt, shl_ofNat' n sh (8 * mi) hsh.symm]
      apply congrArg word; ring
    · rw [e.other _ (by decide)]; exact ctx.src
    · rw [e.other _ (by decide)]; exact ctx.dst
    · rw [e.other _ (by decide)]; exact ctx.endOut
    · rw [e.other _ (by decide)]; exact ctx.endOut
    · exact ctx.memory.congr e.mem
  obtain ⟨f, g2, hf⟩ := loop_runs (m := 1) (t := n) sizes access (by omega) (le_refl n) (by decide)
    body hadd hse hbne htarget rfl hhead (by omega)
  have hpc : f.pc = pcw (c0 + 1 + (mi + mo + 2) * 1 + 2) := by
    rw [hf.pc, if_neg (by omega)]
  obtain ⟨f2, g3, hfetch, h5, h10, hmem⟩ := epilogue (regions := regions) e1 e2 e3 hpc
  have hm := hf.memory
  rw [show 0 + 1 * n = n by omega] at hm
  exact ⟨f2, (g1.thenDo g2).thenDo g3, h5, h10, hfetch, hm.congr hmem⟩

/-- State at the head of the shared `(1,3)/(1,4)` loop. `row` rows are complete. -/
private structure Mi1Head (n mo row : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = pcw (if row < n then 7 else 16)
  stride : s.getReg .x6 = word (8 * (n * 1))
  outStride : s.getReg .x28 = word (8 * mo)
  src : s.getReg .x10 = word (source n 1 row 0)
  dst : s.getReg .x11 = word (destination n 1 mo row 0)
  endOut : s.getReg .x15 = word (destination n 1 mo n 0)
  memory : MemoryReady n 1 mo input row 0 s

private theorem mi1_step {n mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 1 mo) (access : CopyAccess n 1 mo regions)
    (hmo : mo = 3 ∨ mo = 4) (hr : row < n) (cur : Mi1Head n mo row input s) :
    ∃ t, GuardedRuns regions image s t 9 9 ∧ Mi1Head n mo (row + 1) input t := by
  have pc0 : s.pc = pcw 7 := by rw [cur.pc, if_pos hr]
  obtain ⟨t1, g1, e1⟩ := load_step (l := 0) (c := 7) sizes access hr (by omega)
    (by decide +kernel) (by decide) pc0 cur.src cur.memory
  have x9_1 : t1.getReg .x9 = padded input 1 row 0 := by
    rw [e1.val (by decide)]; simp [padded]
  have dst1 : t1.getReg .x11 = word (destination n 1 mo row 0) := by
    rw [e1.other _ (by decide)]; exact cur.dst
  obtain ⟨t2, g2, pc2, regs2, mem2⟩ := store_step (l := 0) (c := 8) (off := 0)
    (D := destination n 1 mo row 0) sizes access hr (by omega) (by decide +kernel) (by decide)
    (by simp) e1.pc dst1 x9_1 (cur.memory.congr e1.mem)
  obtain ⟨t3, g3, e3⟩ := do_alu (regions := regions) (i := .SRAI .x9 .x9 63) (rd := .x9)
    (by decide +kernel) pc2 rfl rfl rfl rfl
  have x9_2 : t2.getReg .x9 = input row 0 := by
    rw [regs2, e1.val (by decide)]
  have x9_3 : t3.getReg .x9 = (input row 0).sshiftRight 63 := by
    rw [e3.val (by decide), x9_2]; rfl
  have dst3 : t3.getReg .x11 = word (destination n 1 mo row 0) := by
    rw [e3.other .x11 (by decide), regs2]; exact dst1
  have x9pad1 : t3.getReg .x9 = padded input 1 row 1 := by
    rw [x9_3]; simp [padded]
  obtain ⟨t4, g4, pc4, regs4, mem4⟩ := store_step (l := 1) (c := 10) (off := 0)
    (D := destination n 1 mo row 0) sizes access hr (by have := sizes.order; omega)
    (by decide +kernel) (by decide) (by simp) e3.pc dst3 x9pad1 (mem2.congr e3.mem)
  have dst4 : t4.getReg .x11 = word (destination n 1 mo row 0) := by
    rw [regs4]; exact dst3
  have x9_4 : t4.getReg .x9 = (input row 0).sshiftRight 63 := by
    rw [regs4]; exact x9_3
  have x9pad2 : t4.getReg .x9 = padded input 1 row 2 := by
    rw [x9_4]; simp [padded]
  obtain ⟨t5, g5, pc5, regs5, mem5⟩ := store_step (l := 2) (c := 11) (off := 0)
    (D := destination n 1 mo row 0) sizes access hr (by have := sizes.order; omega)
    (by decide +kernel) (by decide) (by simp) pc4 dst4 x9pad2 mem4
  have dst5 : t5.getReg .x11 = word (destination n 1 mo row 0) := by
    rw [regs5]; exact dst4
  have rest : ∃ t, GuardedRuns regions image t5 t 1 1 ∧ t.pc = pcw 13 ∧
      (∀ r, t.getReg r = t5.getReg r) ∧ MemoryReady n 1 mo input row mo t := by
    rcases hmo with rfl | rfl
    · simpa using overstore_step (row := row) (c := 12) (off := 0)
        (D := destination n 1 3 row 0) sizes access hr (by decide +kernel) (by decide)
        (by simp) pc5 dst5 mem5
    · have x9pad3 : t5.getReg .x9 = padded input 1 row 3 := by
        rw [regs5, x9_4]; simp [padded]
      simpa using store_step (l := 3) (c := 12) (off := 0)
        (D := destination n 1 4 row 0) sizes access hr (by decide)
        (by decide +kernel) (by decide) (by simp) pc5 dst5 x9pad3 mem5
  obtain ⟨t6, g6, pc6, regs6, mem6⟩ := rest
  have dst6 : t6.getReg .x11 = word (destination n 1 mo row 0) := by
    rw [regs6]; exact dst5
  have src6 : t6.getReg .x10 = word (source n 1 row 0) := by
    rw [regs6, regs5, regs4, e3.other .x10 (by decide), regs2, e1.other .x10 (by decide)]
    exact cur.src
  have stride6 : t6.getReg .x6 = word (8 * (n * 1)) := by
    rw [regs6, regs5, regs4, e3.other .x6 (by decide), regs2, e1.other .x6 (by decide)]
    exact cur.stride
  obtain ⟨t7, g7, e7⟩ := do_alu (regions := regions) (i := .ADD .x10 .x10 .x6) (rd := .x10)
    (by decide +kernel) pc6 rfl rfl rfl rfl
  have src7 : t7.getReg .x10 = word (source n 1 (row + 1) 0) := by
    rw [e7.val (by decide), src6, stride6, ← BitVec.ofNat_add]
    apply congrArg word
    unfold source
    ring
  have dst7 : t7.getReg .x11 = word (destination n 1 mo row 0) := by
    rw [e7.other _ (by decide)]; exact dst6
  have out7 : t7.getReg .x28 = word (8 * mo) := by
    rw [e7.other .x28 (by decide), regs6, regs5, regs4, e3.other .x28 (by decide),
      regs2, e1.other .x28 (by decide)]
    exact cur.outStride
  obtain ⟨t8, g8, e8⟩ := do_alu (regions := regions) (i := .ADD .x11 .x11 .x28) (rd := .x11)
    (by decide +kernel) e7.pc rfl rfl rfl rfl
  have dst8 : t8.getReg .x11 = word (destination n 1 mo (row + 1) 0) := by
    rw [e8.val (by decide), dst7, out7, ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    ring
  have end8 : t8.getReg .x15 = word (destination n 1 mo n 0) := by
    rw [e8.other .x15 (by decide), e7.other .x15 (by decide), regs6, regs5, regs4,
      e3.other .x15 (by decide), regs2, e1.other .x15 (by decide)]
    exact cur.endOut
  have mem8 : MemoryReady n 1 mo input (row + 1) 0 t8 :=
    mem6.advance.congr (fun a => by rw [e8.mem, e7.mem])
  have c15 : Code 15 (.BNE .x11 .x15 (offOf 15 7)) := by decide +kernel
  obtain ⟨t9, g9, pc9, regs9, mem9⟩ := do_bne (regions := regions) (tgt := 7) c15 e8.pc
    (by decide +kernel)
  have dst9 : t9.getReg .x11 = word (destination n 1 mo (row + 1) 0) := by
    rw [regs9]; exact dst8
  have end9 : t9.getReg .x15 = word (destination n 1 mo n 0) := by
    rw [regs9]; exact end8
  have pcNext : t9.pc = pcw (if row + 1 < n then 7 else 16) := by
    rw [pc9, dst8, end8]
    by_cases hnext : row + 1 < n
    · rw [if_neg (dest_ne sizes (by omega) (by omega) (by omega)), if_pos hnext]
    · have heq : row + 1 = n := by omega
      rw [heq, if_pos rfl, if_neg (lt_irrefl n)]
  have head : Mi1Head n mo (row + 1) input t9 := by
    refine ⟨pcNext, ?_, ?_, ?_, ?_, ?_, mem8.congr mem9⟩
    · rw [regs9, e8.other .x6 (by decide), e7.other .x6 (by decide)]; exact stride6
    · rw [regs9, e8.other .x28 (by decide)]; exact out7
    · rw [regs9, e8.other .x10 (by decide)]; exact src7
    · rw [regs9]; exact dst8
    · rw [regs9]; exact end8
  have cycles : 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 9 := by decide
  refine ⟨t9, ?_, head⟩
  rw [← cycles]
  exact ((((((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7).thenDo
    g8).thenDo g9)

private theorem mi1_rows {n mo row0 : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 1 mo) (access : CopyAccess n 1 mo regions)
    (hmo : mo = 3 ∨ mo = 4) (cur : Mi1Head n mo row0 input s)
    (j : Nat) (hj : row0 + j ≤ n) :
    ∃ t, GuardedRuns regions image s t (9 * j) (9 * j) ∧
      Mi1Head n mo (row0 + j) input t := by
  induction j with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using cur⟩
  | succ j ih =>
    obtain ⟨mid, g1, h1⟩ := ih (by omega)
    obtain ⟨next, g2, h2⟩ := mi1_step sizes access hmo (by omega) h1
    refine ⟨next, ?_, ?_⟩
    · rw [Nat.mul_succ]; exact g1.thenDo g2
    · simpa only [Nat.add_assoc] using h2

/-- Shared `(1,3)/(1,4)` path entered at instruction 5. -/
private theorem mi1_path {n mo : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 1 mo) (access : CopyAccess n 1 mo regions)
    (hmo : mo = 3 ∨ mo = 4) (pc : s.pc = pcw 5) (ctx : Ctx n 1 mo input s) :
    Reaches n 1 mo input regions s (9 * n + 5) := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 3))
    (rd := .x6) (by decide +kernel) pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .SLLI .x28 .x14 (BitVec.ofNat 6 3))
    (rd := .x28) (by decide +kernel) e1.pc rfl rfl rfl rfl
  have ctx2 : Ctx n 1 mo input t2 := (ctx.eff e1).eff e2
  have v1 : t1.getReg .x6 = word (8 * (n * 1)) := by
    rw [e1.val (by decide), ctx.cnt]
    have hs : (BitVec.ofNat 6 3).toNat = 3 := by decide
    rw [hs, shl_ofNat' n 3 8 (by norm_num)]
    apply congrArg word
    ring
  have v2 : t2.getReg .x28 = word (8 * mo) := by
    rw [e2.val (by decide), e1.other _ (by decide), ctx.outw]
    have hs : (BitVec.ofNat 6 3).toNat = 3 := by decide
    rw [hs, shl_ofNat' mo 3 8 (by norm_num)]
    apply congrArg word
    ring
  have head0 : Mi1Head n mo 0 input t2 := by
    refine ⟨?_, ?_, v2, ctx2.src, ctx2.dst, ctx2.endOut, ctx2.memory⟩
    · rw [e2.pc, if_pos sizes.npos]
    · rw [e2.other _ (by decide)]; exact v1
  obtain ⟨f, gloop, hf⟩ := mi1_rows sizes access hmo head0 n (by omega)
  have hpc : f.pc = pcw 16 := by
    rw [hf.pc, if_neg (by omega)]
  obtain ⟨f2, gj, pcj, regsj, memj⟩ := do_jal_x0 (regions := regions) (c := 16) (tgt := 367)
    (off := offOf21 16 367) (by decide +kernel) hpc (by decide +kernel)
  obtain ⟨f3, gE, hfetch, h5, h10, hmemE⟩ := epilogue (regions := regions) (c := 367)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) pcj
  have hm := hf.memory
  rw [show 0 + n = n by omega] at hm
  have hall := (g1.thenDo g2).thenDo (gloop.thenDo (gj.thenDo gE))
  have hreach : Reaches n 1 mo input regions s _ :=
    ⟨f3, hall, h5, h10, hfetch, hm.congr (fun a => by rw [hmemE, memj])⟩
  convert hreach using 1 <;> omega

/-- State at the head of the shared `(2,4)/(2,5)` loop. `row` rows are complete. -/
private structure Il2Head (n mo row : Nat) (input : Nat → Nat → Word) (s : State) : Prop where
  pc : s.pc = pcw (if row < n then 19 else 30)
  stride : s.getReg .x6 = word (8 * (n * 2))
  outStride : s.getReg .x28 = word (8 * mo)
  src : s.getReg .x10 = word (source n 2 row 0)
  dst : s.getReg .x11 = word (destination n 2 mo row 0)
  endOut : s.getReg .x15 = word (destination n 2 mo n 0)
  memory : MemoryReady n 2 mo input row 0 s

private theorem il2_step {n mo row : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 2 mo) (access : CopyAccess n 2 mo regions)
    (hmo : mo = 4 ∨ mo = 5) (hr : row < n) (cur : Il2Head n mo row input s) :
    ∃ t, GuardedRuns regions image s t 11 11 ∧ Il2Head n mo (row + 1) input t := by
  have pc0 : s.pc = pcw 19 := by rw [cur.pc, if_pos hr]
  obtain ⟨t1, g1, e1⟩ := load_step (l := 0) (c := 19) sizes access hr (by omega)
    (by decide +kernel) (by decide) pc0 cur.src cur.memory
  have x9_1 : t1.getReg .x9 = input row 0 := by
    rw [e1.val (by decide)]
  have dst1 : t1.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [e1.other _ (by decide)]; exact cur.dst
  obtain ⟨t2, g2, pc2, regs2, mem2⟩ := store_step (l := 0) (c := 20) (off := 0)
    (D := destination n 2 mo row 0) sizes access hr (by omega) (by decide +kernel) (by decide)
    (by simp) e1.pc dst1 (by simpa [padded] using x9_1) (cur.memory.congr e1.mem)
  have src2 : t2.getReg .x10 = word (source n 2 row 0) := by
    rw [regs2, e1.other _ (by decide)]; exact cur.src
  obtain ⟨t3, g3, e3⟩ := load_step (l := 1) (c := 21) sizes access hr (by omega)
    (by decide +kernel) (by decide) pc2 src2 mem2
  have x9_3 : t3.getReg .x9 = input row 1 := by
    rw [e3.val (by decide)]
  have dst3 : t3.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [e3.other _ (by decide), regs2]; exact dst1
  obtain ⟨t4, g4, pc4, regs4, mem4⟩ := store_step (l := 1) (c := 22) (off := 0)
    (D := destination n 2 mo row 0) sizes access hr (by omega) (by decide +kernel) (by decide)
    (by simp) e3.pc dst3 (by simpa [padded] using x9_3) (mem2.congr e3.mem)
  obtain ⟨t5, g5, e5⟩ := do_alu (regions := regions) (i := .SRAI .x9 .x9 63) (rd := .x9)
    (by decide +kernel) pc4 rfl rfl rfl rfl
  have x9_4 : t4.getReg .x9 = input row 1 := by
    rw [regs4, e3.val (by decide)]
  have x9_5 : t5.getReg .x9 = (input row 1).sshiftRight 63 := by
    rw [e5.val (by decide), x9_4]; rfl
  have dst5 : t5.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [e5.other .x11 (by decide), regs4]; exact dst3
  have x9pad2 : t5.getReg .x9 = padded input 2 row 2 := by
    rw [x9_5]; simp [padded]
  obtain ⟨t6, g6, pc6, regs6, mem6⟩ := store_step (l := 2) (c := 24) (off := 0)
    (D := destination n 2 mo row 0) sizes access hr (by have := sizes.order; omega)
    (by decide +kernel) (by decide) (by simp) e5.pc dst5 x9pad2 (mem4.congr e5.mem)
  have dst6 : t6.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [regs6]; exact dst5
  have x9_6 : t6.getReg .x9 = (input row 1).sshiftRight 63 := by
    rw [regs6]; exact x9_5
  have x9pad3 : t6.getReg .x9 = padded input 2 row 3 := by
    rw [x9_6]; simp [padded]
  obtain ⟨t7, g7, pc7, regs7, mem7⟩ := store_step (l := 3) (c := 25) (off := 0)
    (D := destination n 2 mo row 0) sizes access hr (by have := sizes.order; omega)
    (by decide +kernel) (by decide) (by simp) pc6 dst6 x9pad3 mem6
  have dst7 : t7.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [regs7]; exact dst6
  have rest : ∃ t, GuardedRuns regions image t7 t 1 1 ∧ t.pc = pcw 27 ∧
      (∀ r, t.getReg r = t7.getReg r) ∧ MemoryReady n 2 mo input row mo t := by
    rcases hmo with rfl | rfl
    · simpa using overstore_step (row := row) (c := 26) (off := 0)
        (D := destination n 2 4 row 0) sizes access hr (by decide +kernel) (by decide)
        (by simp) pc7 dst7 mem7
    · have x9pad4 : t7.getReg .x9 = padded input 2 row 4 := by
        rw [regs7, x9_6]; simp [padded]
      simpa using store_step (l := 4) (c := 26) (off := 0)
        (D := destination n 2 5 row 0) sizes access hr (by decide)
        (by decide +kernel) (by decide) (by simp) pc7 dst7 x9pad4 mem7
  obtain ⟨t8, g8, pc8, regs8, mem8⟩ := rest
  have dst8 : t8.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [regs8]; exact dst7
  have src8 : t8.getReg .x10 = word (source n 2 row 0) := by
    rw [regs8, regs7, regs6, e5.other .x10 (by decide), regs4, e3.other .x10 (by decide),
      regs2, e1.other .x10 (by decide)]
    exact cur.src
  have stride8 : t8.getReg .x6 = word (8 * (n * 2)) := by
    rw [regs8, regs7, regs6, e5.other .x6 (by decide), regs4, e3.other .x6 (by decide),
      regs2, e1.other .x6 (by decide)]
    exact cur.stride
  obtain ⟨t9, g9, e9⟩ := do_alu (regions := regions) (i := .ADD .x10 .x10 .x6) (rd := .x10)
    (by decide +kernel) pc8 rfl rfl rfl rfl
  have src9 : t9.getReg .x10 = word (source n 2 (row + 1) 0) := by
    rw [e9.val (by decide), src8, stride8, ← BitVec.ofNat_add]
    apply congrArg word
    unfold source
    ring
  have dst9 : t9.getReg .x11 = word (destination n 2 mo row 0) := by
    rw [e9.other _ (by decide)]; exact dst8
  have out9 : t9.getReg .x28 = word (8 * mo) := by
    rw [e9.other .x28 (by decide), regs8, regs7, regs6, e5.other .x28 (by decide),
      regs4, e3.other .x28 (by decide), regs2, e1.other .x28 (by decide)]
    exact cur.outStride
  obtain ⟨t10, g10, e10⟩ := do_alu (regions := regions) (i := .ADD .x11 .x11 .x28) (rd := .x11)
    (by decide +kernel) e9.pc rfl rfl rfl rfl
  have dst10 : t10.getReg .x11 = word (destination n 2 mo (row + 1) 0) := by
    rw [e10.val (by decide), dst9, out9, ← BitVec.ofNat_add]
    apply congrArg word
    unfold destination
    ring
  have end10 : t10.getReg .x15 = word (destination n 2 mo n 0) := by
    rw [e10.other .x15 (by decide), e9.other .x15 (by decide), regs8, regs7, regs6,
      e5.other .x15 (by decide), regs4, e3.other .x15 (by decide), regs2,
      e1.other .x15 (by decide)]
    exact cur.endOut
  have mem10 : MemoryReady n 2 mo input (row + 1) 0 t10 :=
    mem8.advance.congr (fun a => by rw [e10.mem, e9.mem])
  have c29 : Code 29 (.BNE .x11 .x15 (offOf 29 19)) := by decide +kernel
  obtain ⟨t11, g11, pc11, regs11, mem11⟩ := do_bne (regions := regions) (tgt := 19) c29 e10.pc
    (by decide +kernel)
  have dst11 : t11.getReg .x11 = word (destination n 2 mo (row + 1) 0) := by
    rw [regs11]; exact dst10
  have end11 : t11.getReg .x15 = word (destination n 2 mo n 0) := by
    rw [regs11]; exact end10
  have pcNext : t11.pc = pcw (if row + 1 < n then 19 else 30) := by
    rw [pc11, dst10, end10]
    by_cases hnext : row + 1 < n
    · rw [if_neg (dest_ne sizes (by omega) (by omega) (by omega)), if_pos hnext]
    · have heq : row + 1 = n := by omega
      rw [heq, if_pos rfl, if_neg (lt_irrefl n)]
  have head : Il2Head n mo (row + 1) input t11 := by
    refine ⟨pcNext, ?_, ?_, ?_, ?_, ?_, mem10.congr mem11⟩
    · rw [regs11, e10.other .x6 (by decide), e9.other .x6 (by decide)]; exact stride8
    · rw [regs11, e10.other .x28 (by decide)]; exact out9
    · rw [regs11, e10.other .x10 (by decide)]; exact src9
    · rw [regs11]; exact dst10
    · rw [regs11]; exact end10
  have cycles : 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = 11 := by decide
  refine ⟨t11, ?_, head⟩
  rw [← cycles]
  exact ((((((((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7).thenDo
    g8).thenDo g9).thenDo g10).thenDo g11)

private theorem il2_rows {n mo row0 : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 2 mo) (access : CopyAccess n 2 mo regions)
    (hmo : mo = 4 ∨ mo = 5) (cur : Il2Head n mo row0 input s)
    (j : Nat) (hj : row0 + j ≤ n) :
    ∃ t, GuardedRuns regions image s t (11 * j) (11 * j) ∧
      Il2Head n mo (row0 + j) input t := by
  induction j with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, by simpa using cur⟩
  | succ j ih =>
    obtain ⟨mid, g1, h1⟩ := ih (by omega)
    obtain ⟨next, g2, h2⟩ := il2_step sizes access hmo (by omega) h1
    refine ⟨next, ?_, ?_⟩
    · rw [Nat.mul_succ]; exact g1.thenDo g2
    · simpa only [Nat.add_assoc] using h2

/-- Shared `(2,4)/(2,5)` path entered at instruction 17. -/
private theorem il2_path {n mo : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 2 mo) (access : CopyAccess n 2 mo regions)
    (hmo : mo = 4 ∨ mo = 5) (pc : s.pc = pcw 17) (ctx : Ctx n 2 mo input s) :
    Reaches n 2 mo input regions s (11 * n + 5) := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 4))
    (rd := .x6) (by decide +kernel) pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .SLLI .x28 .x14 (BitVec.ofNat 6 3))
    (rd := .x28) (by decide +kernel) e1.pc rfl rfl rfl rfl
  have ctx2 : Ctx n 2 mo input t2 := (ctx.eff e1).eff e2
  have v1 : t1.getReg .x6 = word (8 * (n * 2)) := by
    rw [e1.val (by decide), ctx.cnt]
    have hs : (BitVec.ofNat 6 4).toNat = 4 := by decide
    rw [hs, shl_ofNat' n 4 16 (by norm_num)]
    apply congrArg word
    ring
  have v2 : t2.getReg .x28 = word (8 * mo) := by
    rw [e2.val (by decide), e1.other _ (by decide), ctx.outw]
    have hs : (BitVec.ofNat 6 3).toNat = 3 := by decide
    rw [hs, shl_ofNat' mo 3 8 (by norm_num)]
    apply congrArg word
    ring
  have head0 : Il2Head n mo 0 input t2 := by
    refine ⟨?_, ?_, v2, ctx2.src, ctx2.dst, ctx2.endOut, ctx2.memory⟩
    · rw [e2.pc, if_pos sizes.npos]
    · rw [e2.other _ (by decide)]; exact v1
  obtain ⟨f, gloop, hf⟩ := il2_rows sizes access hmo head0 n (by omega)
  have hpc : f.pc = pcw 30 := by
    rw [hf.pc, if_neg (by omega)]
  obtain ⟨f2, gj, pcj, regsj, memj⟩ := do_jal_x0 (regions := regions) (c := 30) (tgt := 367)
    (off := offOf21 30 367) (by decide +kernel) hpc (by decide +kernel)
  obtain ⟨f3, gE, hfetch, h5, h10, hmemE⟩ := epilogue (regions := regions) (c := 367)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) pcj
  have hm := hf.memory
  rw [show 0 + n = n by omega] at hm
  have hall := (g1.thenDo g2).thenDo (gloop.thenDo (gj.thenDo gE))
  have hreach : Reaches n 2 mo input regions s _ :=
    ⟨f3, hall, h5, h10, hfetch, hm.congr (fun a => by rw [hmemE, memj])⟩
  convert hreach using 1 <;> omega

/-- The `(IL, OL) = (3, 5)` path: a partial first block enters the 32-row unrolled body,
then aligned 32-row blocks run until the output end pointer. -/
private theorem main_path {n : Nat} {input : Nat → Nat → Word} {s : State}
    {regions : MemoryRegions} (sizes : Sizes n 3 5) (access : CopyAccess n 3 5 regions)
    (pc : s.pc = pcw 31) (ctx : Ctx n 3 5 input s) :
    ∃ T, (T = 7 + (10 * 32 + 2) * (n / 32) ∨
      ∃ q, 0 < q ∧ q < 32 ∧ n % 32 ≠ 0 ∧
        T = 18 + 10 * (32 - q) + (10 * 32 + 2) * (n / 32)) ∧
      Reaches n 3 5 input regions s T := by
  have n64 : n < 2 ^ 64 := by have := sizes.nmax; omega
  have hs3 : (BitVec.ofNat 6 3).toNat = 3 := by decide
  have hs4 : (BitVec.ofNat 6 4).toNat = 4 := by decide
  have hs5 : (BitVec.ofNat 6 5).toNat = 5 := by decide
  have hs6 : (BitVec.ofNat 6 6).toNat = 6 := by decide
  have hs31 : signExtend12 (BitVec.ofNat 12 31) = word 31 := by decide
  have hs1280 : signExtend12 (BitVec.ofNat 12 1280) = word 1280 := by decide
  have hdest : 40 * ((32 - n % 32) % 32) ≤ destination n 3 5 0 0 := by
    unfold destination DIMENSION_INPUT_BASE
    have := Nat.mod_lt n (by decide : 0 < 32)
    have := Nat.mod_lt (32 - n % 32) (by decide : 0 < 32)
    omega
  have hdb := destination_bounds_le sizes (Nat.zero_le n) (show 0 ≤ 5 by omega)
  have hdest64 : destination n 3 5 0 0 < 2 ^ 64 := by unfold MEMORY_BYTES at hdb; omega
  have hmod32 : n % 32 < 32 := Nat.mod_lt _ (by decide)
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .SLLI .x6 .x12 (BitVec.ofNat 6 3))
    (rd := .x6) (by decide +kernel) pc rfl rfl rfl rfl
  obtain ⟨t2, g2, e2⟩ := do_alu (regions := regions) (i := .SLLI .x7 .x12 (BitVec.ofNat 6 4))
    (rd := .x7) (by decide +kernel) e1.pc rfl rfl rfl rfl
  obtain ⟨t3, g3, e3⟩ := do_alu (regions := regions) (i := .ADD .x6 .x6 .x7) (rd := .x6)
    (by decide +kernel) e2.pc rfl rfl rfl rfl
  obtain ⟨t4, g4, e4⟩ := do_alu (regions := regions) (i := .ANDI .x7 .x12 (BitVec.ofNat 12 31))
    (rd := .x7) (by decide +kernel) e3.pc rfl rfl rfl rfl
  have ctx4 : Ctx n 3 5 input t4 := (((ctx.eff e1).eff e2).eff e3).eff e4
  have x12_4 : t4.getReg .x12 = word n := by
    rw [e4.other _ (by decide), e3.other _ (by decide), e2.other _ (by decide),
      e1.other _ (by decide)]
    exact ctx.cnt
  have v1 : t1.getReg .x6 = word (n * 8) := by
    rw [e1.val (by decide), hs3, ctx.cnt, shl_ofNat' n 3 8 (by norm_num)]
  have v2 : t2.getReg .x7 = word (n * 16) := by
    rw [e2.val (by decide), hs4, e1.other _ (by decide), ctx.cnt,
      shl_ofNat' n 4 16 (by norm_num)]
  have v3 : t3.getReg .x6 = word (8 * (n * 3)) := by
    rw [e3.val (by decide), e2.other _ (by decide), v1, v2, ← BitVec.ofNat_add]
    apply congrArg word; ring
  have x12_3 : t3.getReg .x12 = word n := by
    rw [e3.other _ (by decide), e2.other _ (by decide), e1.other _ (by decide)]
    exact ctx.cnt
  have v4 : t4.getReg .x7 = word (n % 32) := by
    rw [e4.val (by decide)]
    change (t3.getReg .x12 &&& signExtend12 (BitVec.ofNat 12 31)) = word (n % 32)
    rw [x12_3, hs31, word_and31 n64]
  have c51 : Code 35 (.BEQ .x7 .x0 (offOf 35 45)) := by decide +kernel
  obtain ⟨t5, g5, pc5, regs5, mem5⟩ := do_beq (regions := regions) (tgt := 45) c51 e4.pc
    (by decide +kernel)
  have ctx5 : Ctx n 3 5 input t5 := ctx4.same regs5 mem5
  have v3' : t4.getReg .x6 = word (8 * (n * 3)) := by
    rw [e4.other _ (by decide)]; exact v3
  have stride5 : t5.getReg .x6 = word (8 * (n * 3)) := by rw [regs5]; exact v3'
  have pc5' : t5.pc = if n % 32 = 0 then pcw 45 else pcw 36 := by
    rw [pc5, v4]
    by_cases hz : n % 32 = 0
    · rw [hz]
      have hx0 : t4.getReg .x0 = 0 := by simp [MachineState.getReg]
      rw [hx0]
      simp
    · rw [if_neg (by simp [MachineState.getReg, encoded_ne (by omega) (by omega) hz]), if_neg hz]
  by_cases hz : n % 32 = 0
  · -- q = 0: the first block is complete.
    have pc61 : t5.pc = pcw 45 := by rw [pc5', if_pos hz]
    have head0 : Head n 3 5 n 45 367 0 .x15 input t5 := by
      refine ⟨?_, stride5, ctx5.src, ctx5.dst, ctx5.endOut, ctx5.endOut, ctx5.memory⟩
      rw [pc61, if_pos sizes.npos]
    have codeF : ∀ j < 32, BodyCode (45 + (3 + 5 + 2) * j) 3 5 (8 * 5 * j) := by
      decide +kernel
    have addF : Code (45 + (3 + 5 + 2) * 32) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * 5 * 32))) := by
      decide +kernel
    have seF : signExtend12 (BitVec.ofNat 12 (8 * 5 * 32)) = word (8 * 5 * 32) := by decide
    have bneF : Code (45 + (3 + 5 + 2) * 32 + 1)
        (.BNE .x11 .x15 (offOf (45 + (3 + 5 + 2) * 32 + 1) 45)) := by decide +kernel
    have tgtF : pcw (45 + (3 + 5 + 2) * 32 + 1) +
        signExtend13 (offOf (45 + (3 + 5 + 2) * 32 + 1) 45) = pcw 45 := by decide +kernel
    have hdiv : 32 * (n / 32) = n := by
      have h := Nat.mod_add_div n 32
      omega
    obtain ⟨f, gf, hf⟩ := loop_runs (m := 32) (t := n / 32) sizes access (by decide) (le_refl n)
      (by decide) codeF addF seF bneF tgtF (by decide) head0 (by omega)
    have hrows : 0 + 32 * (n / 32) = n := by omega
    have hpcf : f.pc = pcw 367 := by
      rw [hf.pc, hrows, if_neg (lt_irrefl n)]
    obtain ⟨f3, gE, hfetch, h5, h10, hmemE⟩ := epilogue (regions := regions) (c := 367)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hpcf
    have hm := hf.memory
    rw [show 0 + 32 * (n / 32) = n by omega] at hm
    have hall := (((g1.thenDo g2).thenDo g3).thenDo g4).thenDo
      (g5.thenDo (gf.thenDo gE))
    refine ⟨5 + ((3 + 5 + 2) * 32 + 2) * (n / 32) + 2, Or.inl (by ring), ?_⟩
    refine ⟨f3, ?_, h5, h10, hfetch, hm.congr hmemE⟩
    convert hall using 1 <;> ring
  · -- q > 0: bias the output pointer, enter the body at row q, finish the partial block,
    -- then execute floor(n/32) aligned blocks.
    have hqpos : 0 < (32 - n % 32) % 32 := by
      have hmod := Nat.mod_lt n (by decide : 0 < 32)
      have hp := Nat.mod_lt (32 - n % 32) (by decide : 0 < 32)
      omega
    have hq_eq : (32 - n % 32) % 32 = 32 - n % 32 := by
      have hmod := Nat.mod_lt n (by decide : 0 < 32)
      have hp := Nat.mod_lt (32 - n % 32) (by decide : 0 < 32)
      omega
    have hq32 : (32 - n % 32) % 32 < 32 := Nat.mod_lt _ (by decide)
    have hm_eq : 32 - (32 - n % 32) % 32 = n % 32 := by omega
    have hF : n % 32 + 32 * (n / 32) = n := Nat.mod_add_div n 32
    set q : Nat := (32 - n % 32) % 32 with hqdef
    have hq0 : 0 < q := hqpos
    have hq32' : q < 32 := hq32
    have hq_eq' : q = 32 - n % 32 := hq_eq
    have hm_eq' : 32 - q = n % 32 := hm_eq
    have pc52 : t5.pc = pcw 36 := by rw [pc5', if_neg hz]
    obtain ⟨t6, g6, e6⟩ := do_alu (regions := regions) (i := .SUB .x7 .x0 .x7) (rd := .x7)
      (by decide +kernel) pc52 rfl rfl rfl rfl
    have v6 : t6.getReg .x7 = word 0 - word (n % 32) := by
      rw [e6.val (by decide)]
      have hx0 : t5.getReg .x0 = 0 := by simp [MachineState.getReg]
      have hx7 : t5.getReg .x7 = word (n % 32) := by rw [regs5]; exact v4
      rw [hx0, hx7]
      rfl
    obtain ⟨t7, g7, e7⟩ := do_alu (regions := regions) (i := .ANDI .x7 .x7 (BitVec.ofNat 12 31))
      (rd := .x7) (by decide +kernel) e6.pc rfl rfl rfl rfl
    have v7 : t7.getReg .x7 = word q := by
      rw [e7.val (by decide), v6]
      change ((word 0 - word (n % 32)) &&& signExtend12 (BitVec.ofNat 12 31)) = word q
      rw [hs31, word_zero_sub_and31 (by omega) hmod32]
      apply congrArg word
      omega
    obtain ⟨t8, g8, e8⟩ := do_alu (regions := regions) (i := .SLLI .x28 .x7 (BitVec.ofNat 6 5))
      (rd := .x28) (by decide +kernel) e7.pc rfl rfl rfl rfl
    have v8 : t8.getReg .x28 = word (q * 32) := by
      rw [e8.val (by decide), v7, hs5, shl_ofNat' q 5 32 (by norm_num)]
    obtain ⟨t9, g9, e9⟩ := do_alu (regions := regions) (i := .SLLI .x29 .x7 (BitVec.ofNat 6 3))
      (rd := .x29) (by decide +kernel) e8.pc rfl rfl rfl rfl
    have v9 : t9.getReg .x29 = word (q * 8) := by
      rw [e9.val (by decide), e8.other _ (by decide), v7, hs3,
        shl_ofNat' q 3 8 (by norm_num)]
    obtain ⟨t10, g10, e10⟩ := do_alu (regions := regions) (i := .ADD .x7 .x28 .x29) (rd := .x7)
      (by decide +kernel) e9.pc rfl rfl rfl rfl
    have v8' : t9.getReg .x28 = word (q * 32) := by
      rw [e9.other _ (by decide)]; exact v8
    have v10 : t10.getReg .x7 = word (40 * q) := by
      rw [e10.val (by decide), v8', v9, ← BitVec.ofNat_add]
      apply congrArg word
      ring
    have ctx10 : Ctx n 3 5 input t10 := ((((ctx5.eff e6).eff e7).eff e8).eff e9).eff e10
    obtain ⟨t11, g11, e11⟩ := do_alu (regions := regions) (i := .SUB .x11 .x11 .x7) (rd := .x11)
      (by decide +kernel) e10.pc rfl rfl rfl rfl
    have hqdest : 40 * q ≤ destination n 3 5 0 0 := by
      simpa only [hqdef] using hdest
    have h40 : 40 * q < 2 ^ 64 := by omega
    have v11 : t11.getReg .x11 = word (destination n 3 5 0 0 - 40 * q) := by
      rw [e11.val (by decide), ctx10.dst, v10, word_sub_word hdest64 h40 hqdest]
    obtain ⟨t12, g12, e12⟩ := do_alu (regions := regions) (i := .AUIPC .x8 0) (rd := .x8)
      (by decide +kernel) e11.pc rfl rfl rfl rfl
    have v12 : t12.getReg .x8 = word (4096 + 4 * 42) := by
      rw [e12.val (by decide), e11.pc]
      simp [pcw]
    have v7_12 : t12.getReg .x7 = word (40 * q) := by
      rw [e12.other _ (by decide), e11.other _ (by decide)]; exact v10
    obtain ⟨t13, g13, e13⟩ := do_alu (regions := regions) (i := .ADD .x8 .x8 .x7) (rd := .x8)
      (by decide +kernel) e12.pc rfl rfl rfl rfl
    have v13 : t13.getReg .x8 = word (4096 + 4 * 42) + word (40 * q) := by
      rw [e13.val (by decide), v12, v7_12]
    have c60 : Code 44 (.JALR .x0 .x8 (BitVec.ofNat 12 12)) := by decide +kernel
    have jtarget : (t13.getReg .x8 + signExtend12 (BitVec.ofNat 12 12)) &&& ~~~(1 : Word) =
        pcw (45 + 10 * q) := by
      rw [v13]
      exact jalr_body_target q hq32'
    obtain ⟨t14, g14, pc14, regs14, mem14⟩ := do_jalr_x0 (regions := regions) (c := 44)
      (tgt := 45 + 10 * q) (rs1 := .x8) (off := BitVec.ofNat 12 12) c60 e13.pc jtarget
    have v11_13 : t13.getReg .x11 = word (destination n 3 5 0 0 - 40 * q) := by
      rw [e13.other _ (by decide), e12.other _ (by decide)]; exact v11
    have dst14 : t14.getReg .x11 = word (destination n 3 5 0 0 - 40 * q) := by
      rw [regs14]; exact v11_13
    have src13 : t13.getReg .x10 = word (source n 3 0 0) := by
      rw [e13.other _ (by decide), e12.other _ (by decide), e11.other _ (by decide)]
      exact ctx10.src
    have src14 : t14.getReg .x10 = word (source n 3 0 0) := by rw [regs14]; exact src13
    have end13 : t13.getReg .x15 = word (destination n 3 5 n 0) := by
      rw [e13.other _ (by decide), e12.other _ (by decide), e11.other _ (by decide)]
      exact ctx10.endOut
    have end14 : t14.getReg .x15 = word (destination n 3 5 n 0) := by rw [regs14]; exact end13
    have stride14 : t14.getReg .x6 = word (8 * (n * 3)) := by
      rw [regs14, e13.other .x6 (by decide), e12.other .x6 (by decide),
        e11.other .x6 (by decide), e10.other .x6 (by decide), e9.other .x6 (by decide),
        e8.other .x6 (by decide), e7.other .x6 (by decide), e6.other .x6 (by decide),
        regs5]
      exact v3'
    have mem14' : MemoryReady n 3 5 input 0 0 t14 :=
      ctx10.memory.congr (fun a => by rw [mem14, e13.mem, e12.mem, e11.mem])
    have codeF : ∀ j < 32, BodyCode (45 + (3 + 5 + 2) * j) 3 5 (8 * 5 * j) := by
      decide +kernel
    have codeP : ∀ j < 32 - q, BodyCode (45 + 10 * q + (3 + 5 + 2) * j) 3 5
        (40 * q + 8 * 5 * j) := by
      intro j hj
      have hj32 : q + j < 32 := by omega
      have h := codeF (q + j) hj32
      convert h using 1 <;> ring
    have addF : Code (45 + (3 + 5 + 2) * 32) (.ADDI .x11 .x11 (BitVec.ofNat 12 (8 * 5 * 32))) := by
      decide +kernel
    have seF : signExtend12 (BitVec.ofNat 12 (8 * 5 * 32)) = word (8 * 5 * 32) := by decide
    have bneF : Code (45 + (3 + 5 + 2) * 32 + 1)
        (.BNE .x11 .x15 (offOf (45 + (3 + 5 + 2) * 32 + 1) 45)) := by decide +kernel
    have tgtF : pcw (45 + (3 + 5 + 2) * 32 + 1) +
        signExtend13 (offOf (45 + (3 + 5 + 2) * 32 + 1) 45) = pcw 45 := by decide +kernel
    have hD : destination n 3 5 0 0 = (destination n 3 5 0 0 - 40 * q) + 40 * q := by
      omega
    have hm_le : 0 + (32 - q) ≤ n := by omega
    obtain ⟨tP, gP, pcP, frameP, srcP, memP⟩ := block_rows (row0 := 0)
      (c := 45 + 10 * q) (m := 32 - q) (off0 := 40 * q)
      (D := destination n 3 5 0 0 - 40 * q) sizes access hm_le hD codeP pc14 src14 dst14
      stride14 mem14' (32 - q) (le_refl _)
    have pcP' : tP.pc = pcw 365 := by
      rw [pcP]
      congr 1
      omega
    have dstP : tP.getReg .x11 = word (destination n 3 5 0 0 - 40 * q) := by
      rw [frameP _ (by decide) (by decide)]; exact dst14
    have srcP' : tP.getReg .x10 = word (source n 3 (32 - q) 0) := by
      simpa only [Nat.zero_add] using srcP
    have memP' : MemoryReady n 3 5 input (32 - q) 0 tP := by
      simpa only [Nat.zero_add] using memP
    have strideP : tP.getReg .x6 = word (8 * (n * 3)) := by
      rw [frameP _ (by decide) (by decide)]; exact stride14
    have endP : tP.getReg .x15 = word (destination n 3 5 n 0) := by
      rw [frameP _ (by decide) (by decide)]; exact end14
    obtain ⟨tA, gA, eA⟩ := do_alu (regions := regions)
      (i := .ADDI .x11 .x11 (BitVec.ofNat 12 1280)) (rd := .x11)
      (by decide +kernel) pcP' rfl rfl rfl rfl
    have dstA : tA.getReg .x11 = word (destination n 3 5 (32 - q) 0) := by
      rw [eA.val (by decide), dstP, hs1280, ← BitVec.ofNat_add]
      apply congrArg word
      have heq : destination n 3 5 (32 - q) 0 =
          destination n 3 5 0 0 + 40 * (32 - q) := by
        unfold destination
        ring
      rw [heq]
      have hqle : 40 * q ≤ destination n 3 5 0 0 := hqdest
      omega
    have endA : tA.getReg .x15 = word (destination n 3 5 n 0) := by
      rw [eA.other _ (by decide)]; exact endP
    have memA : MemoryReady n 3 5 input (32 - q) 0 tA := memP'.congr eA.mem
    have pcA : tA.pc = pcw 366 := by simpa using eA.pc
    have c382 : Code 366 (.BNE .x11 .x15 (offOf 366 45)) := by decide +kernel
    obtain ⟨tB, gB, pcB, regsB, memB⟩ := do_bne (regions := regions) (tgt := 45) c382 pcA
      (by decide +kernel)
    have pcHead : tB.pc = pcw (if 32 - q < n then 45 else 367) := by
      rw [pcB, dstA, endA]
      by_cases hmn : 32 - q < n
      · rw [if_neg (dest_ne sizes (by omega) (by omega) (by omega)), if_pos hmn]
      · have heq : 32 - q = n := by omega
        rw [heq, if_pos rfl, if_neg (lt_irrefl n)]
    have head2 : Head n 3 5 n 45 367 (32 - q) .x15 input tB := by
      refine ⟨pcHead, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [regsB, eA.other _ (by decide)]; exact strideP
      · rw [regsB, eA.other _ (by decide)]; exact srcP'
      · rw [regsB]; exact dstA
      · rw [regsB]; exact endA
      · rw [regsB]; exact endA
      · exact memA.congr memB
    have hrows : 32 - q + 32 * (n / 32) = n := by omega
    obtain ⟨f, gf, hf⟩ := loop_runs (m := 32) (t := n / 32) sizes access (by decide) (le_refl n)
      (by decide) codeF addF seF bneF tgtF (by decide) head2 (by omega)
    have hpcf : f.pc = pcw 367 := by
      rw [hf.pc, hrows, if_neg (lt_irrefl n)]
    obtain ⟨f3, gE, hfetch, h5, h10, hmemE⟩ := epilogue (regions := regions) (c := 367)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hpcf
    have hm := hf.memory
    rw [show 32 - q + 32 * (n / 32) = n by omega] at hm
    have hall := ((((((((((((((((((g1.thenDo g2).thenDo g3).thenDo g4).thenDo g5).thenDo g6).thenDo g7).thenDo g8).thenDo g9).thenDo g10).thenDo g11).thenDo g12).thenDo g13).thenDo g14).thenDo gP).thenDo gA).thenDo gB).thenDo gf).thenDo gE)
    refine ⟨18 + 10 * (32 - q) + ((3 + 5 + 2) * 32 + 2) * (n / 32),
      Or.inr ⟨q, hq0, hq32', hz, rfl⟩, ?_⟩
    refine ⟨f3, ?_, h5, h10, hfetch, hm.congr hmemE⟩
    convert hall using 1 <;> ring

/-- The layout bands covered by the specialised paths. -/
def Band (n mi mo : Nat) : Prop :=
  (mi = 1 ∧ (mo = 3 ∨ mo = 4) ∧ n ≤ 188) ∨ (mi = 2 ∧ mo = 4 ∧ n ≤ 320) ∨
    (mi = 2 ∧ mo = 5 ∧ n ≤ 444) ∨ (mi = 3 ∧ mo = 5 ∧ n ≤ 512)

private theorem execute_copy {n mi mo fuel : Nat} (s : State) (input : Nat → Nat → Word)
    {regions : MemoryRegions} (sizes : Sizes n mi mo) (access : CopyAccess n mi mo regions)
    (band : Band n mi mo) (enough : 5163 ≤ fuel)
    (pc : s.pc = pcw 0) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n mi mo 0 0))
    (count : s.getReg .x12 = word n) (inputWidth : s.getReg .x13 = word mi)
    (outputWidth : s.getReg .x14 = word mo)
    (endOut : s.getReg .x15 = word (destination n mi mo n 0))
    (inputs : ∀ row < n, ∀ limb < mi, s.getMem (word (source n mi row limb)) = input row limb) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ row < n, ∀ limb < mo, result.state.getMem (word (destination n mi mo row limb)) =
        padded input mi row limb) ∧ result.cycles ≤ 5163 := by
  obtain ⟨t1, g1, e1⟩ := do_alu (regions := regions) (i := .ADDI .x10 .x10 (BitVec.ofNat 12 8))
    (rd := .x10) (by decide +kernel) pc rfl rfl rfl rfl
  have ctx1 : Ctx n mi mo input t1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun i hi limb hl => ?_, fun i hi limb hl h => by omega⟩⟩
    · rw [e1.val (by decide), src, show signExtend12 (BitVec.ofNat 12 8) = word 8 from by decide,
        ← BitVec.ofNat_add]
      apply congrArg word; unfold source DIMENSION_INPUT_BASE; omega
    · rw [e1.other _ (by decide)]; exact dst
    · rw [e1.other _ (by decide)]; exact count
    · rw [e1.other _ (by decide)]; exact inputWidth
    · rw [e1.other _ (by decide)]; exact outputWidth
    · rw [e1.other _ (by decide)]; exact endOut
    · rw [e1.mem]; exact inputs i hi limb hl
  have d0a : Code 1 (.ADDI .x7 .x0 (BitVec.ofNat 12 3)) := by decide +kernel
  have d0b : Code 2 (.BEQ .x13 .x7 (offOf 2 31)) := by decide +kernel
  have d1a : Code 3 (.ADDI .x7 .x0 (BitVec.ofNat 12 2)) := by decide +kernel
  have d1b : Code 4 (.BEQ .x13 .x7 (offOf 4 17)) := by decide +kernel
  obtain ⟨T, hT, reach⟩ : ∃ T, T + 1 ≤ 5163 ∧ Reaches n mi mo input regions s T := by
    rcases band with ⟨rfl, hmo, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩ | ⟨rfl, rfl, hn⟩
    · -- (IL, OL) = (1, 3) or (1, 4)
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 31)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 17)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_neg (by decide)] at d1pc
      have reach := mi1_path sizes access hmo d1pc d1ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g reach))⟩
    · -- (IL, OL) = (2, 4)
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 31)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 17)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_pos rfl] at d1pc
      have reach := il2_path sizes access (Or.inl rfl) d1pc d1ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g reach))⟩
    · -- (IL, OL) = (2, 5)
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 31)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_neg (by decide)] at d0pc
      obtain ⟨d1t, d1g, d1pc, d1ctx⟩ := cmp_branch (regions := regions) (tgt := 17)
        (by decide) d1a (by decide) d1b (by decide +kernel) d0pc d0ctx
      rw [d0ctx.inw, if_pos rfl] at d1pc
      have reach := il2_path sizes access (Or.inr rfl) d1pc d1ctx
      exact ⟨_, by omega, Reaches.prepend g1 (Reaches.prepend d0g (Reaches.prepend d1g reach))⟩
    · -- (IL, OL) = (3, 5)
      obtain ⟨d0t, d0g, d0pc, d0ctx⟩ := cmp_branch (regions := regions) (tgt := 31)
        (by decide) d0a (by decide) d0b (by decide +kernel) e1.pc ctx1
      rw [ctx1.inw, if_pos rfl] at d0pc
      obtain ⟨T, hT, reach⟩ := main_path sizes access d0pc d0ctx
      have hdivmod := Nat.mod_add_div n 32
      have hmod := Nat.mod_lt n (by decide : 0 < 32)
      refine ⟨1 + (2 + T), ?_, Reaches.prepend g1 (Reaches.prepend d0g reach)⟩
      rcases hT with hT | ⟨q, hq0, hq32, hnz, hT⟩
      · rw [hT]
        omega
      · rw [hT]
        omega
  obtain ⟨hx, hm, hc⟩ := reach.halt fuel (by omega)
  dsimp only
  exact ⟨hx, hm, by omega⟩

private theorem copyAccess {p n a b : Nat} (sizes : Sizes n (inputLimbs p) (outputLimbs p a b))
    (S : Nat) (scratch : fixedSpaceBits p n image a b + 64 ≤ S) :
    CopyAccess n (inputLimbs p) (outputLimbs p a b) (dimensionRegions p n image S a b) := by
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
  · have finish := destination_bounds_le sizes (Nat.le_refl n) (Nat.zero_le _)
    have address : destination n (inputLimbs p) (outputLimbs p a b) n 0 < 2 ^ 64 := by
      unfold MEMORY_BYTES at finish
      omega
    have endBase : riscvDimensionOutputBase p n + outputBytes p n a b =
        destination n (inputLimbs p) (outputLimbs p a b) n 0 := by
      simp [riscvDimensionOutputBase, inputBytes, outputBytes, destination, Nat.mul_assoc]
    have allowed : regionContains
        (riscvDimensionOutputBase p n + outputBytes p n a b,
          (S - fixedSpaceBits p n image a b) / 8)
        (destination n (inputLimbs p) (outputLimbs p a b) n 0) 8 = true := by
      simp only [regionContains, decide_eq_true_eq]
      rw [endBase]
      have hbytes : 8 ≤ (S - fixedSpaceBits p n image a b) / 8 := by omega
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
    (S a b : Nat) (band : Band n (inputLimbs p) (outputLimbs p a b)) (enough : 5163 ≤ W)
    (scratch : fixedSpaceBits p n image a b + 64 ≤ S)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S a b)
      (some (dimensionRegions p n image S a b))
    result.exit = .success ∧ riscvDimensionOutput p n a b result.state =
      (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 5163 := by
  have inputPositive : 0 < inputLimbs p := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have inputMax : inputLimbs p ≤ 5 := by
    simp only [inputLimbs, riscvDimensionEntryBits, BASIS_DIMENSION_DIVISOR, BASIS_ROUNDING_BITS,
      WORD_BITS, SIGN_BIT_COUNT, Nat.ceilDiv_eq_add_pred_div]
    omega
  have order : inputLimbs p < outputLimbs p a b := by
    unfold Band at band; omega
  have outMax : outputLimbs p a b ≤ 9 := by
    unfold Band at band; omega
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
  obtain ⟨halted, outputs, cycles⟩ := execute_copy initial encoded sizes (copyAccess sizes S scratch) band
    enough rfl rfl (congrArg word base) rfl rfl rfl (congrArg word endBase) words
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
