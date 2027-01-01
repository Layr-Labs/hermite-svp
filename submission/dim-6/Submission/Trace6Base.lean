import Submission.Bounds

namespace HermiteSVP.RiscvChallenge

set_option maxRecDepth 4000
set_option maxHeartbeats 500000

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- The 240-byte temporary area used by the dimension-six arithmetic prefix. -/
def scratchBase6 (p : Nat) : Nat := riscvDimensionOutputBase p 6 + outputBytes p 6 69241 1

/-- Everything outside the six-dimensional temporary words is unchanged. -/
structure MemPreserved6 (p : Nat) (basis : Basis 6) (S : Nat) (s : State) : Prop where
  outside : ∀ a : Word, (∀ off : Nat, off < 240 → off % 8 = 0 →
    a ≠ word (scratchBase6 p + off)) →
    s.mem a = (riscvDimensionInitial p image basis S 69241 1).mem a

structure ScratchAccess6 (p S : Nat) (regions : MemoryRegions) : Prop where
  permit : ∀ off : Nat, off < 240 → off % 8 = 0 → ∀ store : Bool,
    regions.permits image (word (scratchBase6 p + off)).toNat 8 store = true
  valid : ∀ off : Nat, off < 240 → off % 8 = 0 →
    accessValid (word (scratchBase6 p + off)) 8 = true

private theorem scratchBase6_lt {p : Nat} (hp : p ≤ 6) : scratchBase6 p + 240 < 2^64 := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 69241 1 = 1 := by interval_cases p <;> decide
  simp [scratchBase6, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow,
    DIMENSION_INPUT_BASE]

/-- Construct read/write permissions for all 30 doublewords from a large enough reservation. -/
theorem staticScratchAccess6 {p S : Nat} (hp : p ≤ 6)
    (enough : 240 ≤ (S - fixedSpaceBits p 6 image 69241 1) / 8) :
    ScratchAccess6 p S (dimensionRegions p 6 image S 69241 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 69241 1 = 1 := by interval_cases p <;> decide
  have hb : scratchBase6 p + 240 < 2^64 := scratchBase6_lt hp
  constructor
  · intro off hoff halign store
    have allowed : regionContains
        (dimensionRegions p 6 image S 69241 1).scratch
        (scratchBase6 p + off) 8 = true := by
      simp [regionContains, dimensionRegions, scratchBase6, outputBytes, ow]
      omega
    have haddr : scratchBase6 p + off < 2^64 := by omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp only [MemoryRegions.permits, dimensionRegions, Bool.or_eq_true]
    exact Or.inl (Or.inr allowed)
  · intro off hoff halign
    apply access_word (address := scratchBase6 p + off)
    · unfold MEMORY_BYTES
      omega
    · unfold scratchBase6 riscvDimensionOutputBase inputBytes outputBytes DIMENSION_INPUT_BASE
      simp [iw, ow]
      omega

theorem memPreserved6_initial {p : Nat} (basis : Basis 6) (S : Nat) :
    MemPreserved6 p basis S (riscvDimensionInitial p image basis S 69241 1) := by
  constructor
  intro a ha
  rfl

theorem scratchAddress6_word (p off : Nat) (hoff : off < 240) :
    word (scratchBase6 p) + signExtend12 (BitVec.ofNat 12 off) = word (scratchBase6 p + off) := by
  calc
    _ = word (scratchBase6 p) + word off := by
      congr 1
      interval_cases off <;> decide
    _ = _ := (BitVec.ofNat_add _ _).symm

theorem memPreserved6_of_mem {p : Nat} {basis : Basis 6} {S : Nat} {s t : State}
    (h : s.mem = t.mem) (mem : MemPreserved6 p basis S s) : MemPreserved6 p basis S t := by
  constructor
  intro a ha
  change t.mem a = _
  rw [← h]
  exact mem.outside a ha

theorem memPreserved6_store {p : Nat} {basis : Basis 6} {S : Nat} {s : State}
    (mem : MemPreserved6 p basis S s) (off : Nat) (hoff : off < 240) (halign : off % 8 = 0)
    (v : Word) :
    MemPreserved6 p basis S (s.setMem (word (scratchBase6 p + off)) v) := by
  constructor
  intro a ha
  change (s.setMem (word (scratchBase6 p + off)) v).getMem a = _
  rw [show (s.setMem (word (scratchBase6 p + off)) v).getMem a =
    (if a = word (scratchBase6 p + off) then v else s.mem a) from by
      simp [MachineState.getMem, MachineState.setMem]]
  rw [if_neg (ha off hoff halign)]
  exact mem.outside a ha

theorem memPreserved6_input {p : Nat} (hp : p ≤ 6) {basis : Basis 6} {S : Nat} {s : State}
    (mem : MemPreserved6 p basis S s) (i j : Fin 6) :
    s.getMem (word (source 6 i.val j.val)) =
      (riscvDimensionInitial p image basis S 69241 1).getMem (word (source 6 i.val j.val)) := by
  apply mem.outside
  intro off hoff halign heq
  have hs := scratchBase6_lt hp
  have hi : source 6 i.val j.val < scratchBase6 p := by
    have iw : inputLimbs p = 1 := by interval_cases p <;> decide
    have ow : outputLimbs p 69241 1 = 1 := by interval_cases p <;> decide
    simp [source, scratchBase6, riscvDimensionOutputBase, inputBytes, outputBytes,
      iw, ow, DIMENSION_INPUT_BASE] at *
    omega
  have hsrc : source 6 i.val j.val < 2^64 := by omega
  have hoff : scratchBase6 p + off < 2^64 := by omega
  have hc := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsrc, Nat.mod_eq_of_lt hoff] at hc
  omega

theorem readMem_writeMem6 (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

theorem scratchAddr6_ne {p : Nat} (hp : p ≤ 6) {a b : Nat}
    (ha : a < 240) (hb : b < 240) (hne : a ≠ b) :
    word (scratchBase6 p + a) ≠ word (scratchBase6 p + b) := by
  intro heq
  have hlt := scratchBase6_lt hp
  have ha' : scratchBase6 p + a < 2^64 := by omega
  have hb' : scratchBase6 p + b < 2^64 := by omega
  have hc := congrArg BitVec.toNat heq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hc
  omega

private theorem initial_scratch6_zero {p : Nat} (hp : p ≤ 6) (basis : Basis 6) (S : Nat)
    (off : Nat) (hoff : off < 240) :
    (riscvDimensionInitial p image basis S 69241 1).getMem
      (word (scratchBase6 p + off)) = 0 := by
  change (riscvDimensionInitial p image basis S 69241 1).mem _ = 0
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 69241 1 = 1 := by interval_cases p <;> decide
  have hdata : dataBase image = 2^64 := by rfl
  have hout : scratchBase6 p + off < 2^64 := by
    have h := scratchBase6_lt hp
    omega
  simp [riscvDimensionInitial, MachineState.setReg, hdata, scratchBase6,
    riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, word, BitVec.toNat_ofNat]
  have hout' : DIMENSION_INPUT_BASE + 296 + 48 + off < 2^64 := by
    simpa [scratchBase6, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow] using hout
  have hmod : (DIMENSION_INPUT_BASE + 296 + 48 + off) % 18446744073709551616 =
      DIMENSION_INPUT_BASE + 296 + 48 + off := Nat.mod_eq_of_lt hout'
  rw [hmod]
  rw [if_neg (by omega), if_neg (by omega)]

/-- Once every temporary word has been reset, the whole initial memory is restored. -/
theorem memPreserved6_restore {p : Nat} (hp : p ≤ 6) {basis : Basis 6} {S : Nat} {s : State}
    (mem : MemPreserved6 p basis S s)
    (zeros : ∀ off : Nat, off < 240 → off % 8 = 0 →
      s.getMem (word (scratchBase6 p + off)) = 0) :
    s.mem = (riscvDimensionInitial p image basis S 69241 1).mem := by
  funext a
  by_cases ha : ∃ off : Nat, off < 240 ∧ off % 8 = 0 ∧ a = word (scratchBase6 p + off)
  · obtain ⟨off, hoff, halign, rfl⟩ := ha
    change s.getMem (word (scratchBase6 p + off)) =
      (riscvDimensionInitial p image basis S 69241 1).getMem (word (scratchBase6 p + off))
    rw [zeros off hoff halign, initial_scratch6_zero hp basis S off hoff]
  · apply mem.outside
    intro off hoff halign heq
    exact ha ⟨off, hoff, halign, heq⟩

end HermiteSVP.RiscvChallenge
