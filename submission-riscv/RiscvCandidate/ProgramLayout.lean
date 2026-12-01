import RiscvCandidate.Program

/-!
Address bounds used by the candidate's integer routines. Memory safety is
checked against the protected executor's 64 GiB ceiling and word alignment.
Disjointness is stated on natural addresses, so it excludes wraparound.
-/

namespace HermiteSVP.RiscvCandidate.ProgramLayout

open Riscv RiscvZkvm.Rv64

def RegionSafe (base : BitVec 64) (bytes : Nat) : Prop :=
  base.toNat % 8 = 0 ∧ base.toNat + bytes ≤ 2 ^ 36

def RegionsDisjoint (first : BitVec 64) (firstBytes : Nat)
    (second : BitVec 64) (secondBytes : Nat) : Prop :=
  first.toNat + firstBytes ≤ second.toNat ∨
    second.toNat + secondBytes ≤ first.toNat

def wordAddress (base : BitVec 64) (offset : Nat) : BitVec 64 :=
  base + BitVec.ofNat 64 offset

theorem wordAddress_toNat {base : BitVec 64} {bytes : Nat}
    (safe : RegionSafe base bytes) (offset : Nat) (inside : offset ≤ bytes) :
    (wordAddress base offset).toNat = base.toNat + offset := by
  have off : offset < 2 ^ 64 := by have := safe.2; omega
  have word : (BitVec.ofNat 64 offset).toNat = offset := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt off]
  unfold wordAddress
  rw [BitVec.toNat_add_of_lt (by rw [word]; have := safe.2; omega), word]

theorem wordAddress_access {base : BitVec 64} {bytes : Nat}
    (safe : RegionSafe base bytes) (offset : Nat)
    (aligned : offset % 8 = 0) (inside : offset + 8 ≤ bytes) :
    accessValid (wordAddress base offset) 8 = true := by
  unfold accessValid rangeValid
  rw [wordAddress_toNat safe offset (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · change base.toNat + offset + 8 ≤ 2 ^ 36
    have := safe.2
    omega
  · simp [Nat.add_mod, safe.1, aligned]

theorem wordAddress_injective {base : BitVec 64} {bytes : Nat}
    (safe : RegionSafe base bytes) (first second : Nat)
    (hfirst : first ≤ bytes) (hsecond : second ≤ bytes) :
    wordAddress base first = wordAddress base second ↔ first = second := by
  constructor
  · intro equal
    have values := congrArg BitVec.toNat equal
    rw [wordAddress_toNat safe first hfirst, wordAddress_toNat safe second hsecond] at values
    omega
  · rintro rfl
    rfl

theorem wordAddress_separate {first second : BitVec 64} {firstBytes secondBytes : Nat}
    (firstSafe : RegionSafe first firstBytes) (secondSafe : RegionSafe second secondBytes)
    (disjoint : RegionsDisjoint first firstBytes second secondBytes)
    (firstOffset secondOffset : Nat)
    (firstInside : firstOffset < firstBytes) (secondInside : secondOffset < secondBytes) :
    wordAddress first firstOffset ≠ wordAddress second secondOffset := by
  intro equal
  have values := congrArg BitVec.toNat equal
  rw [wordAddress_toNat firstSafe firstOffset (by omega),
    wordAddress_toNat secondSafe secondOffset (by omega)] at values
  rcases disjoint with left | right <;> omega

theorem RegionsDisjoint.symm {first second : BitVec 64} {firstBytes secondBytes : Nat}
    (disjoint : RegionsDisjoint first firstBytes second secondBytes) :
    RegionsDisjoint second secondBytes first firstBytes :=
  Or.symm disjoint

def SlotSafe (base : BitVec 64) : Prop := RegionSafe base Program.integerBytes

def SlotsDisjoint (first second : BitVec 64) : Prop :=
  RegionsDisjoint first Program.integerBytes second Program.integerBytes

theorem slotWord_access {base : BitVec 64} (safe : SlotSafe base)
    (index : Nat) (inside : index < 512) :
    accessValid (wordAddress base (8 * index)) 8 = true := by
  apply wordAddress_access safe
  · omega
  · change 8 * index + 8 ≤ 4096
    omega

theorem slotLimb_access {base : BitVec 64} (safe : SlotSafe base)
    (index : Nat) (inside : index < Program.limbCapacity) :
    accessValid (wordAddress base (16 + 8 * index)) 8 = true := by
  apply wordAddress_access safe
  · omega
  · change 16 + 8 * index + 8 ≤ 4096
    change index < 256 at inside
    omega

theorem slotLimb_distinct {base : BitVec 64} (safe : SlotSafe base)
    (first second : Nat) (hfirst : first < Program.limbCapacity)
    (hsecond : second < Program.limbCapacity) (different : first ≠ second) :
    wordAddress base (16 + 8 * first) ≠ wordAddress base (16 + 8 * second) := by
  have firstBound : 16 + 8 * first ≤ Program.integerBytes := by
    change 16 + 8 * first ≤ 4096
    change first < 256 at hfirst
    omega
  have secondBound : 16 + 8 * second ≤ Program.integerBytes := by
    change 16 + 8 * second ≤ 4096
    change second < 256 at hsecond
    omega
  intro equal
  have offsets := (wordAddress_injective safe (16 + 8 * first)
    (16 + 8 * second) firstBound secondBound).mp equal
  omega

end HermiteSVP.RiscvCandidate.ProgramLayout
