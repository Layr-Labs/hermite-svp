import RiscvCandidate.ProgramDivBodyBlocks

namespace HermiteSVP.RiscvCandidate.ProgramDivBody

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv

set_option maxRecDepth 20000
set_option maxHeartbeats 800000

def Preserved (start finish : State) : Prop :=
  ∀ reg ∈ [Reg.x2, .x16, .x17, .x18, .x19, .x20],
    finish.getReg reg = start.getReg reg

theorem Preserved.trans {first second third : State}
    (left : Preserved first second) (right : Preserved second third) :
    Preserved first third := fun reg member => (right reg member).trans (left reg member)

theorem Preserved.refl (state : State) : Preserved state state := fun _ _ => rfl

theorem Preserved.sp {first second : State} (h : Preserved first second) :
    second.getReg .x2 = first.getReg .x2 := h _ (by simp)

theorem Preserved.q {first second : State} (h : Preserved first second) :
    second.getReg .x16 = first.getReg .x16 := h _ (by simp)

theorem Preserved.d {first second : State} (h : Preserved first second) :
    second.getReg .x18 = first.getReg .x18 := h _ (by simp)

theorem Preserved.frame {first second : State} (h : Preserved first second) :
    ProgramFrame144.frameBase second = ProgramFrame144.frameBase first :=
  congrArg (fun value => value + signExtend12 (-144)) h.sp

theorem preserved_block (block : Block) (state : State) :
    Preserved state (blockEnd block state) := by
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact blockEnd_registers block state _ (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)

theorem preserved_branch (state : State) : Preserved state (branchEnd state) := by
  intro reg member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact branchEnd_registers state _ (by decide)

def Outside (address base : BitVec 64) (bytes : Nat) : Prop :=
  ∀ offset < bytes, address ≠ wordAddress base offset

abbrev OutsideSlot (address base : BitVec 64) : Prop := Outside address base 4096
abbrev OutsideStack (state : State) (address : BitVec 64) : Prop :=
  Outside address (ProgramFrame144.frameBase state) 144

theorem stores_of_slot_memory (start finish : State) (base : BitVec 64) (negative : Bool)
    (digits : List Nat) (stored : Stores start base negative digits)
    (memory : ∀ offset < 4096,
      finish.getMem (wordAddress base offset) = start.getMem (wordAddress base offset)) :
    Stores finish base negative digits := by
  refine ⟨?_, (memory 8 (by decide)).trans stored.2.1, stored.2.2.1,
    stored.2.2.2.1, stored.2.2.2.2.1, stored.2.2.2.2.2.1, ?_⟩
  · have atZero := memory 0 (by decide)
    have sign : finish.getMem base = start.getMem base := by simpa [wordAddress] using atZero
    exact sign.trans stored.1
  · intro i
    have bound : digits.length ≤ 256 := stored.2.2.1
    exact (memory (16 + 8 * i.val) (by omega)).trans (stored.2.2.2.2.2.2 i)

theorem outside_of_disjoint {first second : BitVec 64} {bytes : Nat}
    (firstSafe : SlotSafe first) (secondSafe : RegionSafe second bytes)
    (disjoint : RegionsDisjoint first 4096 second bytes)
    (offset : Nat) (inside : offset < 4096) :
    Outside (wordAddress first offset) second bytes :=
  fun other otherInside => wordAddress_separate firstSafe secondSafe disjoint
    offset other inside otherInside

theorem stored_nonnegative_sign (state : State) (base : BitVec 64) (negative : Bool)
    (digits : List Nat) (stored : Stores state base negative digits)
    (nonnegative : 0 ≤ signedLimbValue negative digits) : negative = false := by
  by_cases empty : digits = []
  · exact stored.2.2.2.2.1 empty
  · have positive : 0 < limbValue digits := by
      exact ProgramCompare.value_lt_of_length_lt [] digits
        (by simp [ValidLimbs]) stored.2.2.2.2.2.1 (List.length_pos_iff.mpr empty)
    cases negative
    · rfl
    · simp only [signedLimbValue, Bool.true_eq, ↓reduceIte] at nonnegative
      omega

theorem smallFrame_address (state : State) (offset : Nat) :
    wordAddress (ProgramShift.frameBase state) offset =
      wordAddress (ProgramFrame144.frameBase state) (96 + offset) := by
  simp only [wordAddress, ProgramShift.frameBase, ProgramFrame144.frameBase,
    BitVec.ofNat_add, BitVec.add_assoc]
  congr 1
  rw [← BitVec.add_assoc]
  change signExtend12 (-48) + BitVec.ofNat 64 offset =
    (signExtend12 (-144) + BitVec.ofNat 64 96) + BitVec.ofNat 64 offset
  rfl

theorem outside_smallFrame (state : State) (address : BitVec 64)
    (outside : OutsideStack state address) :
    Outside address (ProgramShift.frameBase state) 48 := by
  intro offset inside
  rw [smallFrame_address]
  exact outside (96 + offset) (by omega)

theorem smallFrame_safe (state : State)
    (safe : RegionSafe (ProgramFrame144.frameBase state) 144) :
    RegionSafe (ProgramShift.frameBase state) 48 := by
  have base : ProgramShift.frameBase state =
      wordAddress (ProgramFrame144.frameBase state) 96 := by
    simpa [wordAddress] using smallFrame_address state 0
  rw [base]
  have value := wordAddress_toNat safe 96 (by decide)
  constructor
  · rw [value]
    simp [Nat.add_mod, safe.1]
  · rw [value]
    have bounded := safe.2
    omega

theorem smallFrame_disjoint (state : State) (base : BitVec 64)
    (safe : RegionSafe (ProgramFrame144.frameBase state) 144)
    (disjoint : RegionsDisjoint base 4096 (ProgramFrame144.frameBase state) 144) :
    RegionsDisjoint base 4096 (ProgramShift.frameBase state) 48 := by
  have baseEq : ProgramShift.frameBase state =
      wordAddress (ProgramFrame144.frameBase state) 96 := by
    simpa [wordAddress] using smallFrame_address state 0
  have value := wordAddress_toNat safe 96 (by decide)
  rw [RegionsDisjoint, baseEq, value]
  rcases disjoint with left | right <;> omega

end HermiteSVP.RiscvCandidate.ProgramDivBody
