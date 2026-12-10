import RiscvMachine
import RiscvZkvm.Rv64.Logic.MemRegionWriteWide

/-!
# Architectural data-memory footprint

The pinned interpreter stores data in aligned 64-bit cells. A subword load
selects only its reported slice. A subword store reads the backing cell to
preserve adjacent bytes, then masks in its payload. These regressions prove
the architectural byte footprint, not a trace of internal cell accesses.
The challenge's HALT and RAND64 handling is outside the ordinary-step dispatcher.
-/

namespace HermiteSVP.Riscv.MemoryAccessTests

open RiscvZkvm.Rv64

def withMem (s : State) (m : Word → Word) : State := { s with mem := m }

@[simp] theorem withMem_reg (s : State) (m : Word → Word) (r : Reg) :
    (withMem s m).getReg r = s.getReg r := by cases r <;> rfl

@[simp] theorem withMem_pc (s : State) (m : Word → Word) :
    (withMem s m).pc = s.pc := rfl

@[simp] theorem withMem_setReg (s : State) (m : Word → Word) (r : Reg) (v : Word) :
    (withMem s m).setReg r v = withMem (s.setReg r v) m := by
  cases r <;> rfl

@[simp] theorem withMem_setPC (s : State) (m : Word → Word) (v : Word) :
    (withMem s m).setPC v = withMem (s.setPC v) m := rfl

@[simp] theorem setReg_mem (s : State) (r : Reg) (v : Word) :
    (s.setReg r v).mem = s.mem := by cases r <;> rfl

@[simp] theorem setPC_mem (s : State) (v : Word) :
    (s.setPC v).mem = s.mem := rfl

@[simp] theorem setMem_else (s : State) (base a value : Word) (h : base ≠ a) :
    (s.setMem base value).mem a = s.mem a := by
  simp [MachineState.setMem, Ne.symm h]

def access (s : State) : Instruction → Option (Word × Nat × Bool)
  | .base op => memAccess s op
  | _ => none

def backing (addr : Word) (width : Nat) : Word :=
  if width = 8 then addr else alignToDword addr

def writeCell (s : State) (i : Instruction) : Option Word := do
  let (addr, width, store) ← access s i
  if store then some (backing addr width) else none

theorem no_access_independent (s : State) (m : Word → Word) (i : Instruction)
    (h : access s i = none) :
    ordinaryStep (withMem s m) i = (ordinaryStep s i).map (withMem · m) := by
  cases i with
  | base op => cases op <;>
      simp_all [access, memAccess, ordinaryStep, memoryArgumentsValid, execInstrBr,
        Option.map] <;> split <;> simp_all
  | word op rd rs1 rs2 => simp [ordinaryStep]
  | sraiw rd rs shift => simp [ordinaryStep]

private theorem guarded_some {p : Prop} [Decidable p] {s t : State}
    (h : (if p then some s else none) = some t) : p ∧ s = t := by
  by_cases hh : p <;> simp_all

@[simp] theorem ite_mem (p : Prop) [Decidable p] (s t : State) (a : Word) :
    (if p then s else t).mem a = if p then s.mem a else t.mem a := by
  split <;> rfl

theorem writes_in_reported_backing_cell (s t : State) (i : Instruction) (a : Word)
    (h : ordinaryStep s i = some t) (ha : writeCell s i ≠ some a) :
    t.mem a = s.mem a := by
  cases i with
  | base op =>
    cases op <;>
      simp_all [writeCell, access, memAccess, backing, ordinaryStep, memoryArgumentsValid,
        execInstrBr, MachineState.setByte, MachineState.setHalfword, MachineState.setWord32] <;>
      first
      | (obtain ⟨_, rfl⟩ := guarded_some h; simp_all)
      | (subst t; simp_all)
  | word op rd rs1 rs2 =>
    simp only [ordinaryStep, Option.some.injEq] at h
    subst t
    simp
  | sraiw rd rs shift =>
    simp only [ordinaryStep, Option.some.injEq] at h
    subst t
    simp

theorem no_access_preserves_memory (s t : State) (i : Instruction)
    (h : access s i = none) (hs : ordinaryStep s i = some t) :
    t.mem = s.mem := by
  funext a
  exact writes_in_reported_backing_cell s t i a hs (by simp [writeCell, h])

/-- Compare exactly the load's selected slice. A store has no memory input to
observable non-memory state, even though it may read a word to preserve lanes. -/
def loadAgrees (s t : State) : Option (Word × Nat × Bool) → Prop
  | some (a, 1, false) => s.getByte a = t.getByte a
  | some (a, 2, false) => s.getHalfword a = t.getHalfword a
  | some (a, 4, false) => s.getWord32 a = t.getWord32 a
  | some (a, 8, false) => s.getMem a = t.getMem a
  | _ => True

def nonmem (s : State) : State := withMem s (fun _ => 0)

@[simp] theorem nonmem_setReg (s : State) (r : Reg) (v : Word) :
    nonmem (s.setReg r v) = (nonmem s).setReg r v :=
  (withMem_setReg s _ r v).symm

@[simp] theorem nonmem_setPC (s : State) (v : Word) :
    nonmem (s.setPC v) = (nonmem s).setPC v := rfl

@[simp] theorem nonmem_withMem (s : State) (m : Word → Word) :
    nonmem (withMem s m) = nonmem s := rfl

@[simp] theorem nonmem_store (s : State) (a v : Word) :
    nonmem (s.setMem a v) = nonmem s := rfl

@[simp] theorem nonmem_map_if (p : Prop) [Decidable p] (a b : Option State) :
    (if p then a else b).map nonmem = if p then a.map nonmem else b.map nonmem := by
  split <;> rfl

theorem nonmemory_observations_only_use_reported_load (s : State)
    (m : Word → Word) (i : Instruction) (h : loadAgrees s (withMem s m) (access s i)) :
    (ordinaryStep (withMem s m) i).map nonmem = (ordinaryStep s i).map nonmem := by
  cases i with
  | base op => cases op <;>
    simp_all [loadAgrees, access, memAccess, ordinaryStep, memoryArgumentsValid,
      execInstrBr, MachineState.setByte, MachineState.setHalfword, MachineState.setWord32] <;>
    split <;> simp_all
  | word op rd rs1 rs2 => simp [ordinaryStep]
  | sraiw rd rs shift => simp [ordinaryStep]

/-- The start byte of the actual lane, relative to the backing cell.
The alignment theorem below translates this to the address reported by
memAccess, even for halfword/word lanes. -/
def laneStart (a : Word) (w : Nat) : Nat :=
  if w = 8 then 0 else byteOffset a / w * w

def coveredWrite (s : State) (i : Instruction) (a : Word) (j : Nat) : Prop :=
  ∃ addr w, access s i = some (addr, w, true) ∧ backing addr w = a ∧
    laneStart addr w ≤ j ∧ j < laneStart addr w + w

theorem outside_architectural_store (s t : State) (i : Instruction) (a : Word) (j : Nat)
    (h : ordinaryStep s i = some t) (hj : j < 8) (hout : ¬ coveredWrite s i a j) :
    extractByte (t.mem a) j = extractByte (s.mem a) j := by
  by_cases hw : writeCell s i = some a
  · cases i with
    | base op =>
      cases op <;> simp [writeCell, access, memAccess, backing] at hw
      case SD rs1 rs2 offset =>
        subst a
        exact (hout ⟨_, 8, rfl, rfl, by simp [laneStart], by simpa [laneStart]⟩).elim
      case SB rs1 rs2 offset =>
        subst a
        let addr := s.getReg rs1 + signExtend12 offset
        have hoff : byteOffset addr < 8 := byteOffset_lt_8
        have hne : j ≠ byteOffset addr := by
          intro e; subst j
          exact hout ⟨addr, 1, rfl, rfl, by simp [laneStart], by simp [laneStart]⟩
        simp only [ordinaryStep, memoryArgumentsValid, memAccess] at h
        obtain ⟨_, rfl⟩ := guarded_some h
        simpa [execInstrBr, MachineState.setByte, MachineState.setMem, MachineState.getMem,
          addr] using
          extractByte_replaceByte_diff (s.mem (alignToDword addr)) ((s.getReg rs2).truncate 8)
            hj hoff hne
      case SH rs1 rs2 offset =>
        subst a
        let addr := s.getReg rs1 + signExtend12 offset
        have hoff : byteOffset addr < 8 := byteOffset_lt_8
        have hout' : ¬ (byteOffset addr / 2 * 2 ≤ j ∧ j < byteOffset addr / 2 * 2 + 2) := by
          intro hh
          exact hout ⟨addr, 2, rfl, rfl, by simpa [laneStart] using hh.1,
            by simpa [laneStart] using hh.2⟩
        have h₀ : j ≠ 2 * (byteOffset addr / 2) := by omega
        have h₁ : j ≠ 2 * (byteOffset addr / 2) + 1 := by omega
        simp only [ordinaryStep, memoryArgumentsValid, memAccess] at h
        obtain ⟨_, rfl⟩ := guarded_some h
        have he := extractByte_replaceHalfword (s.mem (alignToDword addr))
          ((s.getReg rs2).truncate 16) (show byteOffset addr / 2 < 4 by omega) hj
        simp only [h₀, h₁, ite_false] at he
        simpa [execInstrBr, MachineState.setHalfword, MachineState.setMem,
          MachineState.getMem, addr] using he
      case SW rs1 rs2 offset =>
        subst a
        let addr := s.getReg rs1 + signExtend12 offset
        have hoff : byteOffset addr < 8 := byteOffset_lt_8
        have hout' : ¬ (byteOffset addr / 4 * 4 ≤ j ∧ j < byteOffset addr / 4 * 4 + 4) := by
          intro hh
          exact hout ⟨addr, 4, rfl, rfl, by simpa [laneStart] using hh.1,
            by simpa [laneStart] using hh.2⟩
        have h₀ : j ≠ 4 * (byteOffset addr / 4) := by omega
        have h₁ : j ≠ 4 * (byteOffset addr / 4) + 1 := by omega
        have h₂ : j ≠ 4 * (byteOffset addr / 4) + 2 := by omega
        have h₃ : j ≠ 4 * (byteOffset addr / 4) + 3 := by omega
        simp only [ordinaryStep, memoryArgumentsValid, memAccess] at h
        obtain ⟨_, rfl⟩ := guarded_some h
        have he := extractByte_replaceWord32 (s.mem (alignToDword addr))
          ((s.getReg rs2).truncate 32) (show byteOffset addr / 4 < 2 by omega) hj
        simp only [h₀, h₁, h₂, h₃, ite_false] at he
        simpa [execInstrBr, MachineState.setWord32, MachineState.setMem,
          MachineState.getMem, addr] using he
    | word op rd rs1 rs2 => simp [writeCell, access] at hw
    | sraiw rd rs shift => simp [writeCell, access] at hw
  · rw [writes_in_reported_backing_cell s t i a h hw]

theorem lane_start_is_reported_addr (addr : Word) (w : Nat)
    (hw : w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8)
    (halign : accessValid addr w = true) :
    (backing addr w).toNat + laneStart addr w = addr.toNat := by
  have ha : addr.toNat % w = 0 := by
    simp [accessValid, rangeValid] at halign
    exact halign.2
  have hlo : byteOffset addr = addr.toNat % 8 := by
    unfold byteOffset
    simp only [BitVec.toNat_and, show (7#64).toNat = 7 from rfl]
    simpa using Nat.and_two_pow_sub_one_eq_mod addr.toNat 3
  have hdecomp : (alignToDword addr).toNat + byteOffset addr = addr.toNat := by
    have hb := congrArg BitVec.toNat (alignToDword_add_byteOffset addr)
    rw [BitVec.toNat_add, BitVec.toNat_ofNat] at hb
    have hcap : addr.toNat < 2^64 := addr.isLt
    have hword : (alignToDword addr).toNat < 2^64 := (alignToDword addr).isLt
    have hless : (alignToDword addr).toNat + byteOffset addr < 2^64 := by
      unfold alignToDword
      simp only [BitVec.toNat_and, BitVec.toNat_not, show (7#64).toNat = 7 from rfl]
      have hhighmod : (addr.toNat &&& (2^64 - 1 - 7)) % 8 = 0 := by
        rw [show (8 : Nat) = 2^3 from rfl, Nat.and_mod_two_pow,
            show (2^64 - 1 - 7 : Nat) % 2^3 = 0 from by decide]
        simp
      have hhighlt : (addr.toNat &&& (2^64 - 1 - 7)) < 2^64 := by
        simpa [alignToDword, BitVec.toNat_and, BitVec.toNat_not] using hword
      omega
    have hoff : byteOffset addr < 2^64 := by omega
    rw [Nat.mod_eq_of_lt hoff, Nat.mod_eq_of_lt hless] at hb
    exact hb
  rcases hw with rfl | rfl | rfl | rfl <;> simp [backing, laneStart] <;> omega

theorem report_aligned_of_step (s t : State) (i : Instruction) (addr : Word)
    (w : Nat) (store : Bool) (ha : access s i = some (addr, w, store))
    (hs : ordinaryStep s i = some t) :
    (w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8) ∧ accessValid addr w = true := by
  cases i with
  | base op =>
    cases op <;> simp [access, memAccess, Prod.mk.injEq] at ha <;>
      rcases ha with ⟨rfl, rfl, rfl⟩ <;>
      simp only [ordinaryStep, memoryArgumentsValid, memAccess] at hs <;>
      exact ⟨by decide, (guarded_some hs).1⟩
  | word op rd rs1 rs2 => simp [access] at ha
  | sraiw rd rs shift => simp [access] at ha

theorem no_change_outside_reported_bytes (s t : State) (i : Instruction) (a : Word) (j : Nat)
    (hs : ordinaryStep s i = some t) (hj : j < 8)
    (h : ¬ ∃ addr w, access s i = some (addr, w, true) ∧
      addr.toNat ≤ a.toNat + j ∧ a.toNat + j < addr.toNat + w) :
    extractByte (t.mem a) j = extractByte (s.mem a) j := by
  apply outside_architectural_store s t i a j hs hj
  rintro ⟨addr, w, hr, rfl, hlo, hhi⟩
  have hh := report_aligned_of_step s t i addr w true hr hs
  have he := lane_start_is_reported_addr addr w hh.1 hh.2
  exact h ⟨addr, w, hr, by omega, by omega⟩

/-- Exercise the decoder-selected word path, including 64-bit sign extension.
Dividing the signed minimum by negative one wraps to the minimum and leaves zero remainder.
A zero low word used as divisor gives -1 or the original dividend. -/
private def decodedWordResult (encoding : BitVec 32) (a b : Word) : Option Word := do
  let instruction ← decodeInstruction encoding
  let state ← ordinaryStep ((initialMachine.setReg .x6 a).setReg .x7 b) instruction
  pure (state.getReg .x5)

example :
    decodedWordResult 0x027342bb 0x80000000 0xffffffff = some 0xffffffff80000000 ∧
    decodedWordResult 0x027362bb 0x80000000 0xffffffff = some 0 ∧
    decodedWordResult 0x027342bb 0x80000000 0x100000000 = some 0xffffffffffffffff ∧
    decodedWordResult 0x027362bb 0x80000000 0x100000000 = some 0xffffffff80000000 := by
  decide

/--
info: 'HermiteSVP.Riscv.MemoryAccessTests.no_access_independent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_access_independent

/--
info: 'HermiteSVP.Riscv.MemoryAccessTests.no_access_preserves_memory' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_access_preserves_memory

/--
info: 'HermiteSVP.Riscv.MemoryAccessTests.nonmemory_observations_only_use_reported_load' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nonmemory_observations_only_use_reported_load

/--
info: 'HermiteSVP.Riscv.MemoryAccessTests.no_change_outside_reported_bytes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_change_outside_reported_bytes

end HermiteSVP.Riscv.MemoryAccessTests
