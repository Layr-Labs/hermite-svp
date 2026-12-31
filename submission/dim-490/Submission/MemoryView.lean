import Submission.LimbMemory

/-! Bridge the pinned machine's word buffers to the no-wrap array memory view. -/
namespace HermiteSVP.Lll.LimbMemory
open RiscvZkvm.Rv64 Riscv

theorem readWords_length (s : State) (base : Word) (n : Nat) :
    (s.readWords base n).length=n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp only [MachineState.readWords_succ, List.length_cons, ih]

theorem readWords_ofNat (s : State) (base n : Nat) :
    s.readWords (BitVec.ofNat 64 base) n=readLimbs s base n := by
  induction n generalizing base with
  | zero => simp [readLimbs]
  | succ n ih =>
    have ha : (BitVec.ofNat 64 base : Word)+8=BitVec.ofNat 64 (base+8) := by
      rw [BitVec.ofNat_add]
      rfl
    rw [MachineState.readWords_succ, ha, ih]
    simp [readLimbs, List.range_succ_eq_map, List.map_map, Function.comp_def,
      Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem writeWords_ofNat (s : State) (base : Nat) (ws : List Word) :
    s.writeWords (BitVec.ofNat 64 base) ws=writeLimbs s base ws := by
  induction ws generalizing s base with
  | nil => rfl
  | cons w ws ih =>
    have ha : (BitVec.ofNat 64 base : Word)+8=BitVec.ofNat 64 (base+8) := by
      rw [BitVec.ofNat_add]
      rfl
    rw [MachineState.writeWords_cons, ha, ih, writeLimbs]

theorem readWords_writeWords (s : State) (base : Word) (ws : List Word)
    (noWrap : base.toNat+8*ws.length≤2^64) :
    (s.writeWords base ws).readWords base ws.length=ws := by
  have h := readLimbs_writeLimbs s base.toNat ws noWrap
  rw [← writeWords_ofNat, ← readWords_ofNat] at h
  simpa only [BitVec.ofNat_toNat, BitVec.setWidth_eq] using h

theorem readWords_of_mem_eq (s t : State) (hmem : s.mem=t.mem) (base : Word) (n : Nat) :
    s.readWords base n=t.readWords base n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih =>
    simp only [MachineState.readWords_succ, ih, MachineState.getMem, hmem]

theorem readWords_of_write_effect (initial result : State) (base : Word) (ws : List Word)
    (effect : result.mem=(initial.writeWords base ws).mem)
    (noWrap : base.toNat+8*ws.length≤2^64) :
    result.readWords base ws.length=ws := by
  rw [readWords_of_mem_eq result (initial.writeWords base ws) effect,
    readWords_writeWords initial base ws noWrap]

end HermiteSVP.Lll.LimbMemory

#print axioms HermiteSVP.Lll.LimbMemory.readWords_writeWords
#print axioms HermiteSVP.Lll.LimbMemory.readWords_of_write_effect
