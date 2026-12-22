import Submission.StepLib

/-!
# `StepLib2` — the remaining opcodes for the 43-instruction centred-mod program

`Submission.StepLib` covers `ADD`, `SUB`, `MUL`, `ADDI`, `LUI`, `SLT`, `LD`, `SD`
and the halt sequence. The W = 57 `dim-2` image additionally uses

* `REM` (instructions 12 and 19), price 4,
* `OR` (instruction 26), price 1, and
* `SLTIU … , 1` (instruction 27), price 1.

This file adds one `Running` combinator per opcode, in exactly the style of
`StepLib`, plus the transport lemmas they rest on.

## The `OR` design decision

`OR` has no useful `Int`-level model: the bitwise or of two *signed* snapshot
values is not a function of any ring operation, and the two words the program
ors (`w0`, `w1`) are centred remainders, so they are genuinely signed.

The program never needs the *value* of the or — it only feeds it to
`SLTIU rd, rs, 1`, i.e. an is-zero test. So `Running.orOp` carries the
canonical snapshot

  `ior x y := (iw x ||| iw y).toInt`

which is opaque as a number but satisfies two facts that are all the chain
needs: `iw (ior x y) = iw x ||| iw y` (so it really is the machine's word), and
`ior x y = 0 ↔ x = 0 ∧ y = 0` for in-range `x`, `y` (`ior_eq_zero_iff`). The
latter is proved at the `BitVec` level via `BitVec.or_eq_zero_iff`, which holds
unconditionally, so negative operands are fine.

`Running.orIsZero` fuses `OR` + `SLTIU …, 1` into a single two-step, two-cycle
advance whose snapshot for `rd` is already `if f rs1 = 0 ∧ f rs2 = 0 then 1 else 0`,
which is the form instructions 26–29 want.
-/

namespace HermiteSVP.StepLib

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare

/-! ## Zero words -/

/-- The image of the integer `0` is the zero word. -/
theorem iw_zero : iw 0 = (0 : Word) := by decide

/-- An in-range snapshot value images to the zero word exactly when it is zero. -/
theorem iw_eq_zero_iff {x : Int} (lo : -(2 : Int) ^ 63 ≤ x) (hi : x < (2 : Int) ^ 63) :
    iw x = (0 : Word) ↔ x = 0 := by
  rw [← iw_zero]
  exact iw_inj lo hi (by norm_num) (by norm_num)

/-! ## `REM` — the machine's signed remainder is `Int.tmod`

`execInstrBr` sends `.REM rd rs1 rs2` to `rv64_rem`, and
`rv64_rem a b = if b == 0#64 then a else BitVec.srem a b`
(`RiscvZkvm/Rv64/Instructions.lean`). `BitVec.toInt_srem` gives
`(a.srem b).toInt = a.toInt.tmod b.toInt`, and `Int.tmod x 0 = x` matches the
divisor-zero case exactly, so no `f rs2 ≠ 0` side condition is needed. -/

theorem rem_iw {x y : Int} (lox : -(2 : Int) ^ 63 ≤ x) (hix : x < (2 : Int) ^ 63)
    (loy : -(2 : Int) ^ 63 ≤ y) (hiy : y < (2 : Int) ^ 63) :
    rv64_rem (iw x) (iw y) = iw (Int.tmod x y) := by
  unfold rv64_rem
  by_cases hy : y = 0
  · subst hy
    simp
  · have hne : ¬ (iw y = (0 : Word)) := fun hz => hy ((iw_eq_zero_iff loy hiy).mp hz)
    rw [if_neg (by simpa using hne)]
    conv_lhs => rw [← BitVec.ofInt_toInt (x := BitVec.srem (iw x) (iw y))]
    rw [BitVec.toInt_srem, toInt_iw lox hix, toInt_iw loy hiy]

/-! ## `SLTIU rd, rs1, 1` — the is-zero test

`SLTIU` compares *unsigned*, so it has no general `Int` model either. At the one
immediate the program uses, `1`, `rs1 <ᵤ 1` is literally `rs1 = 0`, which does
transport. -/

/-- Unsigned "less than one" is "is zero", on any word. -/
theorem ult_one (a : Word) : BitVec.ult a (1 : Word) = decide (a = 0) := by
  rw [BitVec.ult_eq_decide]
  refine decide_eq_decide.mpr ?_
  rw [show (1 : Word).toNat = 1 from rfl, Nat.lt_one_iff, ← BitVec.toNat_inj]
  exact Iff.rfl

/-- `SLTIU rd, rs1, 1` on an in-range snapshot value. -/
theorem sltiu_one_flag {x : Int} (lo : -(2 : Int) ^ 63 ≤ x) (hi : x < (2 : Int) ^ 63) :
    (if BitVec.ult (iw x) (1 : Word) then (1 : Word) else 0) = iw (if x = 0 then 1 else 0) := by
  rw [ult_one, decide_eq_decide.mpr (iw_eq_zero_iff lo hi)]
  by_cases hc : x = 0
  · rw [decide_eq_true hc, if_pos hc]; decide
  · rw [decide_eq_false hc, if_neg hc]; decide

/-! ## `OR` — the is-both-zero test -/

/-- The 64-bit bitwise or of two snapshot values, read back as an integer.
Opaque as a number; what matters is `iw_ior` and `ior_eq_zero_iff`. -/
def ior (x y : Int) : Int := (iw x ||| iw y).toInt

/-- `ior` really is the machine's or. -/
theorem iw_ior (x y : Int) : iw (ior x y) = iw x ||| iw y := BitVec.ofInt_toInt

/-- `ior` is always a legal snapshot value: it is some word's `toInt`. -/
theorem ior_lo (x y : Int) : -(2 : Int) ^ 63 ≤ ior x y := by
  unfold ior
  exact BitVec.le_toInt _

theorem ior_hi (x y : Int) : ior x y < (2 : Int) ^ 63 := by
  unfold ior
  exact BitVec.toInt_lt

/-- The whole point of the `OR`: on in-range snapshot values — of either sign —
the bitwise or is zero exactly when both operands are. -/
theorem ior_eq_zero_iff {x y : Int} (lox : -(2 : Int) ^ 63 ≤ x) (hix : x < (2 : Int) ^ 63)
    (loy : -(2 : Int) ^ 63 ≤ y) (hiy : y < (2 : Int) ^ 63) :
    ior x y = 0 ↔ (x = 0 ∧ y = 0) := by
  constructor
  · intro h
    have h0 : (iw x ||| iw y) = (0 : Word) := by
      have hc := congrArg iw h
      rwa [iw_ior, iw_zero] at hc
    have hsplit : iw x = (0 : Word) ∧ iw y = (0 : Word) := by
      simpa using BitVec.or_eq_zero_iff.mp (by simpa using h0)
    exact ⟨(iw_eq_zero_iff lox hix).mp hsplit.1, (iw_eq_zero_iff loy hiy).mp hsplit.2⟩
  · rintro ⟨hx, hy⟩
    subst hx; subst hy
    show (iw 0 ||| iw 0).toInt = 0
    decide

/-! ## The combinators -/

variable {regions : MemoryRegions} {image : Image} {start : State}
  {index steps cycles : Nat} {s : State} {f : Reg → Int} {m : Word → Word}

/-- `REM rd, rs1, rs2`, four modeled cycles. The snapshot effect is `Int.tmod`,
with no divisor-nonzero side condition: the machine returns the dividend on a
zero divisor and `Int.tmod x 0 = x`. -/
theorem Running.rem (h : Running regions image start index steps cycles s f m) {rd rs1 rs2 : Reg}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (lo2 : -(2 : Int) ^ 63 ≤ f rs2) (hi2 : f rs2 < (2 : Int) ^ 63)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.REM rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 4)
      (execInstrBr s (.REM rd rs1 rs2)) (upd f rd (Int.tmod (f rs1) (f rs2))) m :=
  h.aluStep hrd (by
    show (s.setReg rd (rv64_rem (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, rem_iw lo1 hi1 lo2 hi2]) rfl hbound hcode rfl rfl

/-- `OR rd, rs1, rs2`, one cycle. No side condition; the snapshot is the opaque
`ior`, whose zero-ness is `ior_eq_zero_iff`. -/
theorem Running.orOp (h : Running regions image start index steps cycles s f m) {rd rs1 rs2 : Reg}
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.OR rd rs1 rs2)) (upd f rd (ior (f rs1) (f rs2))) m :=
  h.aluStep hrd (by
    show (s.setReg rd (s.getReg rs1 ||| s.getReg rs2)).setPC (s.pc + 4) = _
    rw [h.regs rs1, h.regs rs2, iw_ior]) rfl hbound hcode rfl rfl

/-- `SLTIU rd, rs1, imm` at the one immediate the program uses, `signExtend12 imm = 1`:
the unsigned compare degenerates to an is-zero test, one cycle. -/
theorem Running.sltiu (h : Running regions image start index steps cycles s f m)
    {rd rs1 : Reg} {imm : BitVec 12}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (himm : signExtend12 imm = (1 : Word) := by decide)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction
      = some (.base (.SLTIU rd rs1 imm)) := by rfl) :
    Running regions image start (index + 1) (steps + 1) (cycles + 1)
      (execInstrBr s (.SLTIU rd rs1 imm)) (upd f rd (if f rs1 = 0 then 1 else 0)) m :=
  h.aluStep hrd (by
    show (s.setReg rd (if BitVec.ult (s.getReg rs1) (signExtend12 imm) then 1 else 0)).setPC
      (s.pc + 4) = _
    rw [h.regs rs1, himm, sltiu_one_flag lo1 hi1]) rfl hbound hcode rfl rfl

/-- `OR rt, rs1, rs2` immediately followed by `SLTIU rd, rt, 1`: two steps, two
cycles, and the snapshot for `rd` is already the composite "both operands are
zero" flag that instructions 26–29 consume. The scratch register `rt` keeps the
opaque `ior` snapshot; the program overwrites it before any further use. -/
theorem Running.orIsZero (h : Running regions image start index steps cycles s f m)
    {rt rd rs1 rs2 : Reg} {imm : BitVec 12}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (lo2 : -(2 : Int) ^ 63 ≤ f rs2) (hi2 : f rs2 < (2 : Int) ^ 63)
    (himm : signExtend12 imm = (1 : Word) := by decide)
    (hrt : rt ≠ .x0 := by decide)
    (hrd : rd ≠ .x0 := by decide)
    (hbound : index < 2 ^ 40 := by decide)
    (hbound' : index + 1 < 2 ^ 40 := by decide)
    (hcode : (image.code[index]?).bind decodeInstruction
      = some (.base (.OR rt rs1 rs2)) := by rfl)
    (hcode' : (image.code[index + 1]?).bind decodeInstruction
      = some (.base (.SLTIU rd rt imm)) := by rfl) :
    Running regions image start (index + 2) (steps + 2) (cycles + 2)
      (execInstrBr (execInstrBr s (.OR rt rs1 rs2)) (.SLTIU rd rt imm))
      (upd (upd f rt (ior (f rs1) (f rs2))) rd (if f rs1 = 0 ∧ f rs2 = 0 then 1 else 0)) m := by
  have h1 := h.orOp (rd := rt) (rs1 := rs1) (rs2 := rs2) hrt hbound hcode
  have h2 := h1.sltiu (rd := rd) (rs1 := rt) (imm := imm)
    (by rw [upd_same]; exact ior_lo _ _) (by rw [upd_same]; exact ior_hi _ _)
    himm hrd hbound' hcode'
  have heq : (if ior (f rs1) (f rs2) = 0 then (1 : Int) else 0)
      = (if f rs1 = 0 ∧ f rs2 = 0 then 1 else 0) :=
    if_congr (ior_eq_zero_iff lo1 hi1 lo2 hi2) rfl rfl
  rw [upd_same, heq] at h2
  exact h2

end HermiteSVP.StepLib

#print axioms HermiteSVP.StepLib.iw_zero
#print axioms HermiteSVP.StepLib.iw_eq_zero_iff
#print axioms HermiteSVP.StepLib.rem_iw
#print axioms HermiteSVP.StepLib.ult_one
#print axioms HermiteSVP.StepLib.sltiu_one_flag
#print axioms HermiteSVP.StepLib.iw_ior
#print axioms HermiteSVP.StepLib.ior_lo
#print axioms HermiteSVP.StepLib.ior_hi
#print axioms HermiteSVP.StepLib.ior_eq_zero_iff
#print axioms HermiteSVP.StepLib.Running.rem
#print axioms HermiteSVP.StepLib.Running.orOp
#print axioms HermiteSVP.StepLib.Running.sltiu
#print axioms HermiteSVP.StepLib.Running.orIsZero
