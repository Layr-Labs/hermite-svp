import Submission.Bits
import Submission.Input

/-!
# The submitted image and the claimed bounds

The 94 instruction words below are exactly the `code` array of `programs.json`;
`RiscvMain.image_matches_artifact` checks that against the generated artifact.
-/

set_option maxRecDepth 20000

namespace HermiteSVP.Greedy

open Riscv RiscvCandidate RiscvZkvm.Rv64 HermiteSVP.Starter

/-- A 64-bit word built from a natural address or count. -/
abbrev word := BitVec.ofNat 64

/-- A 64-bit word built from a mathematical integer. -/
abbrev val := BitVec.ofInt 64

/-- The submitted image: 94 RV64IM instructions, no embedded data. -/
def image : Image := ⟨[
  0x00850313, 0x00300e13, 0x00800493, 0x029603b3, 0x00000d13, 0x0580006f,
  0x00000913, 0x000309b3, 0x00000a13, 0x00d98cb3, 0x000cba83, 0x00e98b33,
  0x000b3b03, 0x00f98bb3, 0x000bbb83, 0x030b0b33, 0x031b8bb3, 0x016a8ab3,
  0x017a8ab3, 0x000c0463, 0x015cb023, 0x035a8ab3, 0x01590933, 0x007989b3,
  0x001a0a13, 0xfcca40e3, 0x00008067, 0x000d0db3, 0x03cdf8b3, 0x03cdddb3,
  0x03cdf833, 0x03cdddb3, 0x03cdf7b3, 0x03cdddb3, 0x03cdf733, 0x03cdddb3,
  0x03cdf6b3, 0xfff80813, 0xfff88893, 0x06c6d063, 0x04c75e63, 0x04c7dc63,
  0x04d70a63, 0x04d78863, 0x029686b3, 0x02970733, 0x029787b3, 0x00080f33,
  0x00088fb3, 0x00000813, 0x00000893, 0x00000c13, 0xf49ff0ef, 0x00090eb3,
  0x000f0833, 0x000f88b3, 0x00000c13, 0xf35ff0ef, 0x01d95a63, 0x00100c13,
  0xf29ff0ef, 0x00000d13, 0xf75ff06f, 0x001d0d13, 0x0f300f13, 0xf7ed44e3,
  0x00000693, 0x00000f93, 0xfff00e93, 0x00000813, 0x00000893, 0x00000c13,
  0x00068733, 0x000687b3, 0xef1ff0ef, 0x000ec463, 0x01d95663, 0x00090eb3,
  0x00068fb3, 0x00868693, 0x02960f33, 0xfde6cee3, 0x01f309b3, 0x00000a13,
  0x00058ab3, 0x0009bb03, 0x016ab023, 0x007989b3, 0x008a8a93, 0x001a0a13,
  0xfeca46e3, 0x00100293, 0x00000513, 0x00000073], []⟩

/-- Claimed multiplier: `9863382151/8541939510 ≥ 2/√3`. -/
def gNum : Nat := 9863382151
def gDen : Nat := 8541939510

/-- Peak space: `fixedSpaceBits` at `k = p = 3`; the program keeps no scratch. -/
def spaceBound : Nat := 5952

/-- Fuel bound `260 · 243 · (154616463369 + 1) + 1000`: 260 cycles bound one scan
step (measured worst case 252), 243 bounds a clean scan, and the potential
`Σ‖b_j‖²` bounds the number of commits. -/
def cycleBound : Nat := 9768668155717600

/-! ## Addresses of the basis entries

The input buffer holds `k` at `DIMENSION_INPUT_BASE` and then the matrix in
row-major order, so entry `(m, c)` of the working basis lives at `entryAddr k m c`.
Lattice vectors are the *columns*, updated in place. -/

/-- First matrix entry, one word past the stored dimension. -/
def ebase : Nat := DIMENSION_INPUT_BASE + 8

def entryAddr (k m c : Nat) : Nat := ebase + 8 * (m * k + c)

theorem entryAddr_cast (k m c : Nat) :
    ((ebase : Int) + 8 * (k : Int) * (m : Int)) + 8 * (c : Int)
      = ((entryAddr k m c : Nat) : Int) := by
  simp only [entryAddr]
  push_cast
  ring

theorem entryAddr_lt (k m c : Nat) (hk : k ≤ 3) (hm : m < k) (hc : c < k) :
    entryAddr k m c < 2 ^ 64 := by
  simp only [entryAddr, ebase, DIMENSION_INPUT_BASE]
  have : m * k ≤ 3 * 3 := Nat.mul_le_mul (by omega) (by omega)
  omega

theorem entryAddr_bound (k m c : Nat) (hm : m < k) (hc : c < k) :
    m * k + c + 1 ≤ k * k := by
  calc m * k + c + 1 ≤ m * k + k := by omega
    _ = (m + 1) * k := by ring
    _ ≤ k * k := Nat.mul_le_mul_right k hm

theorem toNat_word {a : Nat} (h : a < 2 ^ 64) : (word a).toNat = a := by
  simp only [word, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem val_natCast (n : Nat) : val (n : Int) = word n := by simp

/-- Doubleword accesses to a basis entry are in range and aligned. -/
theorem entry_accessValid (k m c : Nat) (hk : k ≤ 3) (hm : m < k) (hc : c < k) :
    accessValid (word (entryAddr k m c)) 8 = true := by
  have hlt := entryAddr_lt k m c hk hm hc
  have hmod : entryAddr k m c % 8 = 0 := by
    simp only [entryAddr, ebase, DIMENSION_INPUT_BASE]
    omega
  simp only [accessValid, rangeValid, MEMORY_BYTES, toNat_word hlt, hmod,
    Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨by omega, trivial⟩

/-- Basis entries lie inside the writable input region, so both loads and
stores to them are permitted. -/
theorem entry_permits {p k m c S a b : Nat} {regions : MemoryRegions} (store : Bool)
    (hreg : regions = dimensionRegions p k image S a b)
    (hp : p ≤ 4) (hk : k ≤ 3) (hm : m < k) (hc : c < k) :
    regions.permits image (word (entryAddr k m c)).toNat 8 store = true := by
  have hil : inputLimbs p = 1 := by interval_cases p <;> decide
  have hlt := entryAddr_lt k m c hk hm hc
  have hbd := entryAddr_bound k m c hm hc
  have hin : regionContains (DIMENSION_INPUT_BASE, inputBytes p k)
      (entryAddr k m c) 8 = true := by
    simp only [regionContains, inputBytes, hil, entryAddr, ebase, decide_eq_true_eq]
    omega
  rw [toNat_word hlt, hreg]
  simp [MemoryRegions.permits, dimensionRegions, hin]

/-! ## Budgeted runs

`GuardedRuns` fixes the step and cycle counts exactly, but the scan has paths of
different lengths. `RunsWithin` bounds them instead, which composes just as well:
a block that finishes early simply leaves more fuel to its continuation. -/

def RunsWithin (regions : MemoryRegions) (image : Image) (st f : State) (S C : Nat) : Prop :=
  ∃ steps cycles : Nat, GuardedRuns regions image st f steps cycles ∧ steps ≤ S ∧ cycles ≤ C

theorem RunsWithin.of {regions : MemoryRegions} {image : Image} {st f : State}
    {s c S C : Nat} (g : GuardedRuns regions image st f s c) (hs : s ≤ S) (hc : c ≤ C) :
    RunsWithin regions image st f S C := ⟨s, c, g, hs, hc⟩

theorem RunsWithin.rfl' {regions : MemoryRegions} {image : Image} {st : State}
    {S C : Nat} : RunsWithin regions image st st S C :=
  ⟨0, 0, GuardedRuns.zero regions image st, Nat.zero_le _, Nat.zero_le _⟩

theorem RunsWithin.trans {regions : MemoryRegions} {image : Image} {x y z : State}
    {S₁ C₁ S₂ C₂ : Nat} (h₁ : RunsWithin regions image x y S₁ C₁)
    (h₂ : RunsWithin regions image y z S₂ C₂) :
    RunsWithin regions image x z (S₁ + S₂) (C₁ + C₂) := by
  obtain ⟨s₁, c₁, g₁, hs₁, hc₁⟩ := h₁
  obtain ⟨s₂, c₂, g₂, hs₂, hc₂⟩ := h₂
  exact ⟨s₁ + s₂, c₁ + c₂, g₁.thenDo g₂, by omega, by omega⟩

theorem RunsWithin.mono {regions : MemoryRegions} {image : Image} {x y : State}
    {S C S' C' : Nat} (h : RunsWithin regions image x y S C) (hS : S ≤ S') (hC : C ≤ C') :
    RunsWithin regions image x y S' C' := by
  obtain ⟨s, c, g, hs, hc⟩ := h
  exact ⟨s, c, g, by omega, by omega⟩

/-- A budgeted run that ends in a successful HALT, with fuel to spare. -/
theorem RunsWithin.halt {regions : MemoryRegions} {image : Image} {st f : State}
    {S C W : Nat} (h : RunsWithin regions image st f S C)
    (fetched : fetch image f = some (.base .ECALL))
    (halted : f.getReg .x5 = 1) (status : f.getReg .x10 = 0) (hW : S + 1 ≤ W) :
    (execute image W st (some regions)).exit = .success ∧
      (execute image W st (some regions)).state = f ∧
      (execute image W st (some regions)).cycles ≤ C + 1 := by
  obtain ⟨steps, cycles, g, hs, hc⟩ := h
  have hsplit : W = steps + ((W - steps - 1) + 1) := by omega
  rw [hsplit, g.halt_success fetched halted status (W - steps - 1)]
  refine ⟨rfl, rfl, ?_⟩
  show cycles + 1 ≤ C + 1
  omega

end HermiteSVP.Greedy
