import RiscvCandidate.LimbLoops

namespace HermiteSVP.RiscvCandidate

open Riscv RiscvZkvm.Rv64

set_option maxRecDepth 4096
attribute [local irreducible] limbRowBodyEnd limbRowBodyState

def limbMemoryValue (state : State) (pointer : BitVec 64) : Nat → Nat
  | 0 => 0
  | count + 1 =>
      (state.getMem pointer).toNat + limbBase * limbMemoryValue state (pointer + 8) count

private theorem pointer_succ (pointer : BitVec 64) (i : Nat) :
    pointer + 8 + BitVec.ofNat 64 (8 * i) =
      pointer + BitVec.ofNat 64 (8 * (i + 1)) := by
  rw [BitVec.add_assoc]
  congr 1
  change BitVec.ofNat 64 8 + BitVec.ofNat 64 (8 * i) = _
  rw [← BitVec.ofNat_add]
  congr 1
  omega

theorem limbMemoryValue_congr (first second : State) (pointer : BitVec 64) (count : Nat)
    (cells : ∀ i < count, first.getMem (pointer + BitVec.ofNat 64 (8 * i)) =
      second.getMem (pointer + BitVec.ofNat 64 (8 * i))) :
    limbMemoryValue first pointer count = limbMemoryValue second pointer count := by
  induction count generalizing pointer with
  | zero => rfl
  | succ count ih =>
      simp only [limbMemoryValue]
      rw [show first.getMem pointer = second.getMem pointer by
        simpa using cells 0 (by omega)]
      rw [ih (pointer + 8) (fun i hi => by
        rw [pointer_succ]
        exact cells (i + 1) (by omega))]

theorem limbRowExit_memory (state : State) (address : BitVec 64) :
    (limbRowExit state).getMem address =
      if address = state.getReg .x14 then state.getReg .x9 else state.getMem address := by
  change (if address == state.getReg .x14 + 0 then state.getReg .x9 else state.getMem address) = _
  simp

def limbRowCompute (count : Nat) (state : State) : State :=
  limbRowExit (limbRowIterate count state)

theorem limbRowCompute_zero (state : State) :
    limbRowCompute 0 state = limbRowExit state := rfl

theorem limbRowCompute_succ (count : Nat) (state : State) :
    limbRowCompute (count + 1) state = limbRowCompute count (limbRowBodyEnd state) := by
  exact congrArg limbRowExit (limbRowIterate_succ count state)

theorem limbRowCompute_eq (count : Nat) (state : State) :
    limbRowCompute count state = limbRowExit (limbRowIterate count state) := rfl

/-- The only written cells are the destination limbs and the final carry cell. -/
theorem limbRowCompute_memory_frame (count : Nat) (state : State) (address : BitVec 64)
    (outside : ∀ i ≤ count, address ≠ state.getReg .x14 + BitVec.ofNat 64 (8 * i)) :
    (limbRowCompute count state).getMem address = state.getMem address := by
  induction count generalizing state with
  | zero =>
      rw [limbRowCompute_zero, limbRowExit_memory, if_neg]
      simpa using outside 0 (by omega)
  | succ count ih =>
      rw [limbRowCompute_succ, ih (limbRowBodyEnd state)]
      · rw [limbRowBodyEnd_memory, if_neg]
        simpa using outside 0 (by omega)
      · intro i hi
        rw [(limbRowBodyEnd_registers state).2.2.2.1, pointer_succ]
        exact outside (i + 1) (by omega)

/-- Full arithmetic meaning of the concrete digit loop. Buffers are disjoint,
and destination addresses are distinct; these explicit hypotheses rule out
aliasing or 64-bit address wraparound. The output includes the carry cell. -/
theorem limbRowCompute_correct (count : Nat) (state : State)
    (scalar : (state.getReg .x5).toNat < limbBase)
    (carry : (state.getReg .x9).toNat < limbBase)
    (source : ∀ i < count,
      (state.getMem (state.getReg .x12 + BitVec.ofNat 64 (8 * i))).toNat < limbBase)
    (destination : ∀ i < count,
      (state.getMem (state.getReg .x14 + BitVec.ofNat 64 (8 * i))).toNat < limbBase)
    (separate : ∀ i < count, ∀ j ≤ count,
      state.getReg .x12 + BitVec.ofNat 64 (8 * i) ≠
        state.getReg .x14 + BitVec.ofNat 64 (8 * j))
    (distinct : ∀ i ≤ count, ∀ j ≤ count, i ≠ j →
      state.getReg .x14 + BitVec.ofNat 64 (8 * i) ≠
        state.getReg .x14 + BitVec.ofNat 64 (8 * j)) :
    limbMemoryValue (limbRowCompute count state) (state.getReg .x14) (count + 1) =
      (state.getReg .x5).toNat * limbMemoryValue state (state.getReg .x12) count +
        limbMemoryValue state (state.getReg .x14) count + (state.getReg .x9).toNat ∧
      ∀ i ≤ count,
        ((limbRowCompute count state).getMem
          (state.getReg .x14 + BitVec.ofNat 64 (8 * i))).toNat < limbBase := by
  induction count generalizing state with
  | zero =>
      simp only [limbRowCompute_zero, limbMemoryValue, mul_zero, add_zero, zero_add]
      rw [limbRowExit_memory, if_pos rfl]
      refine ⟨rfl, ?_⟩
      intro i hi
      have : i = 0 := by omega
      simpa [this, limbRowExit_memory] using carry
  | succ count ih =>
      rw [limbRowCompute_succ]
      let next := limbRowBodyEnd state
      have regs := limbRowBodyEnd_registers state
      have sourceCell (i : Nat) (hi : i < count) :
          next.getMem (next.getReg .x12 + BitVec.ofNat 64 (8 * i)) =
            state.getMem (state.getReg .x12 + 8 + BitVec.ofNat 64 (8 * i)) := by
        rw [regs.2.2.1, limbRowBodyEnd_memory, if_neg]
        rw [pointer_succ]
        simpa using separate (i + 1) (by omega) 0 (by omega)
      have destinationCell (i : Nat) (hi : i < count) :
          next.getMem (next.getReg .x14 + BitVec.ofNat 64 (8 * i)) =
            state.getMem (state.getReg .x14 + 8 + BitVec.ofNat 64 (8 * i)) := by
        rw [regs.2.2.2.1, limbRowBodyEnd_memory, if_neg]
        rw [pointer_succ]
        simpa using distinct (i + 1) (by omega) 0 (by omega) (by omega)
      obtain ⟨low, high, carryNext⟩ := limbRowBodyEnd_exact state scalar
        (by simpa using source 0 (by omega))
        (by simpa using destination 0 (by omega)) carry
      obtain ⟨tailValue, tailValid⟩ := ih next
        (by change ((limbRowBodyEnd state).getReg .x5).toNat < limbBase
            rw [regs.1]
            exact scalar) carryNext
        (fun i hi => by rw [sourceCell i hi, pointer_succ]; exact source (i + 1) (by omega))
        (fun i hi => by rw [destinationCell i hi, pointer_succ]; exact destination (i + 1) (by omega))
        (fun i hi j hj => by
          rw [regs.2.2.1, regs.2.2.2.1, pointer_succ, pointer_succ]
          exact separate (i + 1) (by omega) (j + 1) (by omega))
        (fun i hi j hj hij => by
          rw [regs.2.2.2.1, pointer_succ, pointer_succ]
          exact distinct (i + 1) (by omega) (j + 1) (by omega) (by omega))
      have firstCell :
          (limbRowCompute count next).getMem (state.getReg .x14) =
            next.getMem (state.getReg .x14) := by
        apply limbRowCompute_memory_frame
        intro i hi
        rw [regs.2.2.2.1, pointer_succ]
        simpa using distinct 0 (by omega) (i + 1) (by omega) (by omega)
      have sourceTail :
          limbMemoryValue next (next.getReg .x12) count =
            limbMemoryValue state (state.getReg .x12 + 8) count := by
        rw [regs.2.2.1]
        apply limbMemoryValue_congr
        intro i hi
        have cell := sourceCell i hi
        rw [regs.2.2.1] at cell
        exact cell
      have destinationTail :
          limbMemoryValue next (next.getReg .x14) count =
            limbMemoryValue state (state.getReg .x14 + 8) count := by
        rw [regs.2.2.2.1]
        apply limbMemoryValue_congr
        intro i hi
        have cell := destinationCell i hi
        rw [regs.2.2.2.1] at cell
        exact cell
      refine ⟨?_, ?_⟩
      · change limbMemoryValue (limbRowCompute count next) (state.getReg .x14) (count + 2) = _
        rw [limbMemoryValue]
        rw [firstCell, low]
        rw [sourceTail, destinationTail, regs.1, high] at tailValue
        rw [regs.2.2.2.1] at tailValue
        rw [tailValue]
        simp only [limbMemoryValue]
        have split := Nat.mod_add_div
          ((state.getReg .x5).toNat * (state.getMem (state.getReg .x12)).toNat +
            (state.getMem (state.getReg .x14)).toNat + (state.getReg .x9).toNat) limbBase
        nlinarith [split]
      · intro i hi
        cases i with
        | zero =>
            rw [show BitVec.ofNat 64 (8 * 0) = 0#64 by rfl, BitVec.add_zero]
            change ((limbRowCompute count next).getMem (state.getReg .x14)).toNat < limbBase
            rw [firstCell, low]
            exact Nat.mod_lt
                ((state.getReg .x5).toNat * (state.getMem (state.getReg .x12)).toNat +
                  (state.getMem (state.getReg .x14)).toNat + (state.getReg .x9).toNat)
                (show 0 < limbBase by decide)
        | succ i =>
            have result := tailValid i (by omega)
            rw [regs.2.2.2.1, pointer_succ] at result
            exact result

theorem limbRowEntry_getMem (state : State) (address : BitVec 64) :
    (limbRowEntry state).getMem address = state.getMem address :=
  congrArg (fun memory => memory address) (limbRowEntry_memory state)

theorem limbMemoryValue_entry (state : State) (pointer : BitVec 64) (count : Nat) :
    limbMemoryValue (limbRowEntry state) pointer count = limbMemoryValue state pointer count :=
  limbMemoryValue_congr _ _ _ _ (fun _ _ => limbRowEntry_getMem state _)

/-- Arithmetic refinement for the complete concrete routine, including the
entry branch and the final carry store. -/
theorem limbRowEnd_correct (count : Nat) (state : State)
    (scalar : (state.getReg .x5).toNat < limbBase)
    (carry : (state.getReg .x9).toNat < limbBase)
    (source : ∀ i < count,
      (state.getMem (state.getReg .x12 + BitVec.ofNat 64 (8 * i))).toNat < limbBase)
    (destination : ∀ i < count,
      (state.getMem (state.getReg .x14 + BitVec.ofNat 64 (8 * i))).toNat < limbBase)
    (separate : ∀ i < count, ∀ j ≤ count,
      state.getReg .x12 + BitVec.ofNat 64 (8 * i) ≠
        state.getReg .x14 + BitVec.ofNat 64 (8 * j))
    (distinct : ∀ i ≤ count, ∀ j ≤ count, i ≠ j →
      state.getReg .x14 + BitVec.ofNat 64 (8 * i) ≠
        state.getReg .x14 + BitVec.ofNat 64 (8 * j)) :
    limbMemoryValue (limbRowEnd count state) (state.getReg .x14) (count + 1) =
      (state.getReg .x5).toNat * limbMemoryValue state (state.getReg .x12) count +
        limbMemoryValue state (state.getReg .x14) count + (state.getReg .x9).toNat ∧
      ∀ i ≤ count,
        ((limbRowEnd count state).getMem
          (state.getReg .x14 + BitVec.ofNat 64 (8 * i))).toNat < limbBase := by
  have result := limbRowCompute_correct count (limbRowEntry state)
    (by simpa only [limbRowEntry_register] using scalar)
    (by simpa only [limbRowEntry_register] using carry)
    (by simpa only [limbRowEntry_register, limbRowEntry_getMem] using source)
    (by simpa only [limbRowEntry_register, limbRowEntry_getMem] using destination)
    (by simpa only [limbRowEntry_register] using separate)
    (by simpa only [limbRowEntry_register] using distinct)
  simpa only [limbRowCompute, limbRowEnd, limbRowEntry_register,
    limbMemoryValue_entry] using result

theorem limbRowEnd_memory_frame (count : Nat) (state : State) (address : BitVec 64)
    (outside : ∀ i ≤ count, address ≠ state.getReg .x14 + BitVec.ofNat 64 (8 * i)) :
    (limbRowEnd count state).getMem address = state.getMem address := by
  have result := limbRowCompute_memory_frame count (limbRowEntry state) address
    (by simpa only [limbRowEntry_register] using outside)
  simpa only [limbRowCompute, limbRowEnd, limbRowEntry_getMem] using result

end HermiteSVP.RiscvCandidate
