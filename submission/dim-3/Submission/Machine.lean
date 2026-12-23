import Submission.StepLib2
import Submission.Spec

/-!
# The 74-instruction identity-padded centred-mod image at cutoff three

Seventy-four instructions, fully straight line, ninety-eight modeled cycles.

The image reads the dimension `k` from `x12`, materialises the two padding
selectors `[k < 2]` and `[k < 3]` and the mask `[k ≥ 3]` with `addi` + `slt`,
builds the row stride `8k` with an `add` doubling chain, and loads a **virtual
`3 × 3` matrix** from the three row pointers. Every read past the `k × k` basis
buffer lands in the reserved, zero-initialised output/scratch region, so the
padded matrix is `diag(B, I)` once the selectors have patched the diagonal and
masked the slot of row zero that aliases `B₁₀` at `k = 2`.

It then forms `d = det M'` by cofactor expansion along row zero, materialises
`a = |d|` branchlessly (`slt`/`add`/`mul`/`sub`), reduces the first column of
`M'` coordinatewise modulo `d` with three `REM`s, centres each remainder into
`(−a/2, a/2]` with two `slt`s and a `mul`, and rescues the degenerate all-zero
representative with a three-instruction `or`/`or`/`sltiu` is-zero test.

Only the twelve instruction classes already carried by the compiled
`StepLib`/`StepLib2` of the accepted `dim-2` submission appear: `LD`, `SD`,
`ADD`, `SUB`, `MUL`, `REM`, `SLT`, `SLTIU`, `OR`, `ADDI`, `LUI`, `ECALL`. In
particular there is no `SLTI`, no `SLLI`, no `SRAI`, and **no `0x3b` RV64 W-op**:
every arithmetic instruction uses the 64-bit `0x33`/`0x13` opcodes.

Cycle accounting: `74` instructions, of which `15` are `MUL` at two cycles and
`3` are `REM` at four, give `56 + 15·2 + 3·4 = 98` modeled cycles, the final
`ECALL` being one of them.

## Why the execution proof is cut into twelve opaque segments

A single `Running` chain of seventy-four steps is quadratic to elaborate: the
register snapshot it threads is a seventy-four-deep `upd` tower, and *every*
side condition of *every* later step has to `whnf` that tower from scratch,
while the carried `MachineState` grows one `execInstrBr` layer per instruction
and the code index stays an unreduced `0 + 1 + ⋯ + 1`.

The twelve `seg₀₁ … seg₁₂` lemmas below cut the chain into basic blocks of five
to seven instructions. Each one

* takes the machine state, the register snapshot `f` and the memory `m`
  **abstract**, with one scalar equation `f .xN = v` per register it reads,
* runs its five-to-seven steps, and
* returns `∃ t g, Running … t g m ∧ ⋯` — re-abstracting *both* the state and the
  snapshot, exposing only the scalar values the downstream blocks consume.

So no tower is ever deeper than seven, every code index inside a block is a
literal plus at most six, and the whole file elaborates in seconds instead of
tens of minutes.
-/

namespace HermiteSVP.StepLib

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare

variable {regions : MemoryRegions} {image : Image} {start : State}
  {index steps cycles : Nat} {s : State} {f : Reg → Int} {m : Word → Word}

/-- `OR rt, rs1, rs2` ; `OR rt, rt, rs3` ; `SLTIU rd, rt, 1`: three steps, three
cycles, and the snapshot for `rd` is already the composite is-zero flag
`[w₀ = 0 ∧ w₁ = 0 ∧ w₂ = 0]`, associated exactly as `Spec.out` writes it.

This is the three-operand analogue of `Running.orIsZero`. The scratch register
`rt` keeps the opaque `ior` snapshot; the image overwrites it before any further
use. `ior` is a legal snapshot value for any arguments (`ior_lo` / `ior_hi`), so
the second `or` needs no new range hypothesis. -/
theorem Running.isZero3 (h : Running regions image start index steps cycles s f m)
    {rt rd rs1 rs2 rs3 : Reg} {imm : BitVec 12}
    (lo1 : -(2 : Int) ^ 63 ≤ f rs1) (hi1 : f rs1 < (2 : Int) ^ 63)
    (lo2 : -(2 : Int) ^ 63 ≤ f rs2) (hi2 : f rs2 < (2 : Int) ^ 63)
    (lo3 : -(2 : Int) ^ 63 ≤ f rs3) (hi3 : f rs3 < (2 : Int) ^ 63)
    (hrs3 : rs3 ≠ rt := by decide)
    (himm : signExtend12 imm = (1 : Word) := by decide)
    (hrt : rt ≠ .x0 := by decide)
    (hrd : rd ≠ .x0 := by decide)
    (hb0 : index < 2 ^ 40 := by decide)
    (hb1 : index + 1 < 2 ^ 40 := by decide)
    (hb2 : index + 2 < 2 ^ 40 := by decide)
    (hc0 : (image.code[index]?).bind decodeInstruction
      = some (.base (.OR rt rs1 rs2)) := by rfl)
    (hc1 : (image.code[index + 1]?).bind decodeInstruction
      = some (.base (.OR rt rt rs3)) := by rfl)
    (hc2 : (image.code[index + 2]?).bind decodeInstruction
      = some (.base (.SLTIU rd rt imm)) := by rfl) :
    Running regions image start (index + 3) (steps + 3) (cycles + 3)
      (execInstrBr (execInstrBr (execInstrBr s (.OR rt rs1 rs2)) (.OR rt rt rs3))
        (.SLTIU rd rt imm))
      (upd (upd (upd f rt (ior (f rs1) (f rs2))) rt (ior (ior (f rs1) (f rs2)) (f rs3)))
        rd (if (f rs1 = 0 ∧ f rs2 = 0) ∧ f rs3 = 0 then 1 else 0)) m := by
  have k1 := h.orOp (rd := rt) (rs1 := rs1) (rs2 := rs2) hrt hb0 hc0
  have k2 := k1.orOp (rd := rt) (rs1 := rt) (rs2 := rs3) hrt hb1 hc1
  rw [upd_same, upd_ne f (ior (f rs1) (f rs2)) hrs3] at k2
  have k3 := k2.sltiu (rd := rd) (rs1 := rt) (imm := imm)
    (by rw [upd_same]; exact ior_lo _ _) (by rw [upd_same]; exact ior_hi _ _)
    himm hrd hb2 hc2
  rw [upd_same] at k3
  have hiff : ior (ior (f rs1) (f rs2)) (f rs3) = 0
      ↔ ((f rs1 = 0 ∧ f rs2 = 0) ∧ f rs3 = 0) := by
    rw [ior_eq_zero_iff (ior_lo _ _) (ior_hi _ _) lo3 hi3, ior_eq_zero_iff lo1 hi1 lo2 hi2]
  rw [if_congr hiff rfl rfl] at k3
  exact k3

/-- **Chunk boundary bookkeeping.** Normalise a block's code index, step count
and cycle count to the literals the next block's `hcode` / `hbound` autoParams
expect. Purely an arithmetic relabelling: nothing about the run changes. -/
theorem Running.recount (h : Running regions image start index steps cycles s f m)
    {i st cy : Nat} (hi : index = i := by norm_num) (hs : steps = st := by omega)
    (hc : cycles = cy := by omega) :
    Running regions image start i st cy s f m := by
  subst hi; subst hs; subst hc; exact h

/-- Normalise only the code index at a chunk boundary, leaving the step and
cycle counts as they stand. -/
theorem Running.reindex (h : Running regions image start index steps cycles s f m)
    {i : Nat} (hi : index = i := by norm_num) :
    Running regions image start i steps cycles s f m := by
  subst hi; exact h

/-- Turn a base-register snapshot that is a known `Nat` byte address, plus a
literal displacement, into the absolute address the memory combinators want. -/
theorem addr_of_snap {s : State} {r : Reg} {g : Reg → Int} {off : BitVec 12}
    (base o : Nat) {addr : Nat}
    (hreg : s.getReg r = iw (g r)) (hsnap : g r = ((base : Nat) : Int))
    (hoff : (signExtend12 off : Word) = BitVec.ofNat 64 o)
    (haddr : addr = base + o) :
    s.getReg r + signExtend12 off = BitVec.ofNat 64 addr := by
  subst haddr
  rw [hreg, hsnap, hoff]
  show (BitVec.ofInt 64 ((base : Nat) : Int) : Word) + BitVec.ofNat 64 o
    = BitVec.ofNat 64 (base + o)
  rw [BitVec.ofInt_natCast, word_add]

end HermiteSVP.StepLib

namespace HermiteSVP.Machine

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

set_option maxRecDepth 100000

def image : Image := ⟨[
  0x00200193, --  0  addi  x3, x0, 2
  0x00300213, --  1  addi  x4, x0, 3
  0x003626b3, --  2  slt   x13, x12, x3
  0x00462733, --  3  slt   x14, x12, x4
  0x00c1a7b3, --  4  slt   x15, x3, x12
  0x00c60833, --  5  add   x16, x12, x12
  0x01080833, --  6  add   x16, x16, x16
  0x01080833, --  7  add   x16, x16, x16
  0x00850893, --  8  addi  x17, x10, 8
  0x01088933, --  9  add   x18, x17, x16
  0x010909b3, -- 10  add   x19, x18, x16
  0x0008ba03, -- 11  ld    x20, 0(x17)
  0x0088ba83, -- 12  ld    x21, 8(x17)
  0x0108bb03, -- 13  ld    x22, 16(x17)
  0x00093b83, -- 14  ld    x23, 0(x18)
  0x00893c03, -- 15  ld    x24, 8(x18)
  0x01093c83, -- 16  ld    x25, 16(x18)
  0x0009bd03, -- 17  ld    x26, 0(x19)
  0x0089bd83, -- 18  ld    x27, 8(x19)
  0x0109be03, -- 19  ld    x28, 16(x19)
  0x02fb0b33, -- 20  mul   x22, x22, x15
  0x00dc0c33, -- 21  add   x24, x24, x13
  0x00ee0e33, -- 22  add   x28, x28, x14
  0x03cc02b3, -- 23  mul   x5, x24, x28
  0x03bc8333, -- 24  mul   x6, x25, x27
  0x406282b3, -- 25  sub   x5, x5, x6
  0x03cb8333, -- 26  mul   x6, x23, x28
  0x03ac83b3, -- 27  mul   x7, x25, x26
  0x40730333, -- 28  sub   x6, x6, x7
  0x03bb83b3, -- 29  mul   x7, x23, x27
  0x03ac0eb3, -- 30  mul   x29, x24, x26
  0x41d383b3, -- 31  sub   x7, x7, x29
  0x025a02b3, -- 32  mul   x5, x20, x5
  0x026a8333, -- 33  mul   x6, x21, x6
  0x027b03b3, -- 34  mul   x7, x22, x7
  0x406282b3, -- 35  sub   x5, x5, x6
  0x007282b3, -- 36  add   x5, x5, x7
  0x0002a333, -- 37  slt   x6, x5, x0
  0x00630333, -- 38  add   x6, x6, x6
  0x02628333, -- 39  mul   x6, x5, x6
  0x40628333, -- 40  sub   x6, x5, x6
  0x406003b3, -- 41  sub   x7, x0, x6
  0x025a6eb3, -- 42  rem   x29, x20, x5
  0x01de8f33, -- 43  add   x30, x29, x29
  0x01e32fb3, -- 44  slt   x31, x6, x30
  0x007f24b3, -- 45  slt   x9, x30, x7
  0x409f8fb3, -- 46  sub   x31, x31, x9
  0x03f30fb3, -- 47  mul   x31, x6, x31
  0x41fe8a33, -- 48  sub   x20, x29, x31
  0x025beeb3, -- 49  rem   x29, x23, x5
  0x01de8f33, -- 50  add   x30, x29, x29
  0x01e32fb3, -- 51  slt   x31, x6, x30
  0x007f24b3, -- 52  slt   x9, x30, x7
  0x409f8fb3, -- 53  sub   x31, x31, x9
  0x03f30fb3, -- 54  mul   x31, x6, x31
  0x41fe8bb3, -- 55  sub   x23, x29, x31
  0x025d6eb3, -- 56  rem   x29, x26, x5
  0x01de8f33, -- 57  add   x30, x29, x29
  0x01e32fb3, -- 58  slt   x31, x6, x30
  0x007f24b3, -- 59  slt   x9, x30, x7
  0x409f8fb3, -- 60  sub   x31, x31, x9
  0x03f30fb3, -- 61  mul   x31, x6, x31
  0x41fe8d33, -- 62  sub   x26, x29, x31
  0x017a6eb3, -- 63  or    x29, x20, x23
  0x01aeeeb3, -- 64  or    x29, x29, x26
  0x001ebf13, -- 65  sltiu x30, x29, 1
  0x03e30f33, -- 66  mul   x30, x6, x30
  0x01ea0a33, -- 67  add   x20, x20, x30
  0x0145b023, -- 68  sd    x20, 0(x11)
  0x0175b423, -- 69  sd    x23, 8(x11)
  0x01a5b823, -- 70  sd    x26, 16(x11)
  0x00100293, -- 71  addi  x5, x0, 1
  0x00000513, -- 72  addi  x10, x0, 0
  0x00000073 -- 73  ecall
], []⟩

/-! ## Magnitude bookkeeping

Every intermediate of the run stays far below `2 ^ 63`; the bounds below are the
crude additive/multiplicative estimates, which is all the bounded rewrites of
`StepLib` need. -/

/-- A 0/1 indicator has magnitude at most one. -/
theorem flag_bnd (c : Prop) [Decidable c] : |(if c then (1 : Int) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

/-- The difference of two 0/1 indicators — the net `slt` selector — lies in
`{−1, 0, 1}`. -/
theorem sel_bnd (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] :
    |(if c₁ then (1 : Int) else 0) - (if c₂ then (1 : Int) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

/-- `Int.tmod` never grows its dividend: `|a % b| = |a| % |b| ≤ |a|`, uniformly
in `b` — including `b = 0`, where `Int.tmod a 0 = a`. -/
theorem abs_tmod_le (a b : Int) : |Int.tmod a b| ≤ |a| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs a, Int.natAbs_tmod]
  exact_mod_cast Nat.mod_le a.natAbs b.natAbs

/-- The identity-padded determinant of a 17-bit matrix stays below `2 ^ 54`. -/
theorem padDet_bnd {m00 m01 m02 m10 m11 m12 m20 m21 m22 nn1 nn2 ii2 : Int}
    (h00 : |m00| ≤ 131071) (h01 : |m01| ≤ 131071) (h02 : |m02| ≤ 131071)
    (h10 : |m10| ≤ 131071) (h11 : |m11| ≤ 131071) (h12 : |m12| ≤ 131071)
    (h20 : |m20| ≤ 131071) (h21 : |m21| ≤ 131071) (h22 : |m22| ≤ 131071)
    (hn1 : |nn1| ≤ 1) (hn2 : |nn2| ≤ 1) (hi2 : |ii2| ≤ 1) :
    |m00 * ((m11 + nn1) * (m22 + nn2) - m12 * m21)
        - m01 * (m10 * (m22 + nn2) - m12 * m20)
        + m02 * ii2 * (m10 * m21 - (m11 + nn1) * m20)| ≤ 18014398509481984 :=
  bnd_mono
    (bnd_add
      (bnd_sub
        (bnd_mul h00 (bnd_sub (bnd_mul (bnd_add h11 hn1) (bnd_add h22 hn2)) (bnd_mul h12 h21)))
        (bnd_mul h01 (bnd_sub (bnd_mul h10 (bnd_add h22 hn2)) (bnd_mul h12 h20))))
      (bnd_mul (bnd_mul h02 hi2)
        (bnd_sub (bnd_mul h10 h21) (bnd_mul (bnd_add h11 hn1) h20))))
    (by norm_num)

/-- `a = d − d·(sg + sg)` is `|d|`, so a bound on `d` bounds it. -/
theorem padAbs_bnd {d sg : Int} (hd : |d| ≤ 18014398509481984) (hsg : |sg| ≤ 1) :
    |d - d * (sg + sg)| ≤ 54043195528445952 :=
  bnd_mono (bnd_sub hd (bnd_mul hd (bnd_add hsg hsg))) (by norm_num)

/-- A centred coordinate `w = r − a·σ`. -/
theorem padW_bnd {a r sel : Int} (ha : |a| ≤ 54043195528445952) (hr : |r| ≤ 131071)
    (hsel : |sel| ≤ 1) : |r - a * sel| ≤ 54043195528577024 :=
  bnd_mono (bnd_sub hr (bnd_mul ha hsel)) (by norm_num)

/-- The rescued first coordinate `v₀ = w₀ + a·z`. -/
theorem padV_bnd {a w z : Int} (ha : |a| ≤ 54043195528445952)
    (hw : |w| ≤ 54043195528577024) (hz : |z| ≤ 1) :
    |w + a * z| ≤ 108086391057022976 :=
  bnd_mono (bnd_add hw (bnd_mul ha hz)) (by norm_num)

/-- `na = x0 − a`, with `x0`'s snapshot pinned to zero. -/
theorem padNeg_bnd {z a : Int} (hz : |z| ≤ 0) (ha : |a| ≤ 54043195528445952) :
    |z - a| ≤ 54043195528445952 :=
  bnd_mono (bnd_sub hz ha) (by norm_num)

/-- The doubled remainder fed to the two `slt`s. -/
theorem padT2_bnd {r : Int} (hr : |r| ≤ 131071) : |r + r| ≤ 262142 := bnd_add hr hr

/-- `Spec.absArith d` is a branchless `|d|`, so a bound on `d` bounds it. -/
theorem absArith_bnd {d : Int} (hd : |d| ≤ 18014398509481984) :
    |Spec.absArith d| ≤ 54043195528445952 := by
  unfold Spec.absArith
  exact padAbs_bnd hd (flag_bnd _)

/-- The negated absolute value the image parks in `x7`. -/
theorem negAbs_bnd {d : Int} (hd : |d| ≤ 18014398509481984) :
    |(0 : Int) - Spec.absArith d| ≤ 54043195528445952 :=
  padNeg_bnd (by norm_num) (absArith_bnd hd)

/-- A centred coordinate, with the remainder in its own `Spec` form. -/
theorem cen_bnd {a c d : Int} (ha : |a| ≤ 54043195528445952) (hc : |c| ≤ 131071) :
    |Spec.cen a (Int.tmod c d)| ≤ 54043195528577024 := by
  unfold Spec.cen Spec.sel
  exact padW_bnd ha ((abs_tmod_le c d).trans hc) (sel_bnd _ _)

/-! ### Output range

The three committed words must round-trip through `BitVec.toInt`, so they need a
`2 ^ 63` bound. The padding selectors are pinned explicitly rather than left to
unification, so no `Decidable ?c` metavariable survives into `hA`'s type. -/

theorem prog_fst_bnd {kk m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int}
    (h00 : |m00| ≤ 131071) (h01 : |m01| ≤ 131071) (h02 : |m02| ≤ 131071)
    (h10 : |m10| ≤ 131071) (h11 : |m11| ≤ 131071) (h12 : |m12| ≤ 131071)
    (h20 : |m20| ≤ 131071) (h21 : |m21| ≤ 131071) (h22 : |m22| ≤ 131071) :
    |(Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22).1| ≤ 108086391057022976 := by
  have hA := absArith_bnd (padDet_bnd (nn1 := if kk < 0 + 2 then 1 else 0)
    (nn2 := if kk < 0 + 3 then 1 else 0) (ii2 := if 0 + 2 < kk then 1 else 0)
    h00 h01 h02 h10 h11 h12 h20 h21 h22 (flag_bnd _) (flag_bnd _) (flag_bnd _))
  simp only [Spec.prog, Spec.out]
  exact padV_bnd hA (cen_bnd hA h00) (flag_bnd _)

theorem prog_snd_bnd {kk m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int}
    (h00 : |m00| ≤ 131071) (h01 : |m01| ≤ 131071) (h02 : |m02| ≤ 131071)
    (h10 : |m10| ≤ 131071) (h11 : |m11| ≤ 131071) (h12 : |m12| ≤ 131071)
    (h20 : |m20| ≤ 131071) (h21 : |m21| ≤ 131071) (h22 : |m22| ≤ 131071) :
    |(Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22).2.1| ≤ 54043195528577024 := by
  have hA := absArith_bnd (padDet_bnd (nn1 := if kk < 0 + 2 then 1 else 0)
    (nn2 := if kk < 0 + 3 then 1 else 0) (ii2 := if 0 + 2 < kk then 1 else 0)
    h00 h01 h02 h10 h11 h12 h20 h21 h22 (flag_bnd _) (flag_bnd _) (flag_bnd _))
  simp only [Spec.prog, Spec.out]
  exact cen_bnd hA h10

theorem prog_thd_bnd {kk m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int}
    (h00 : |m00| ≤ 131071) (h01 : |m01| ≤ 131071) (h02 : |m02| ≤ 131071)
    (h10 : |m10| ≤ 131071) (h11 : |m11| ≤ 131071) (h12 : |m12| ≤ 131071)
    (h20 : |m20| ≤ 131071) (h21 : |m21| ≤ 131071) (h22 : |m22| ≤ 131071) :
    |(Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22).2.2| ≤ 54043195528577024 := by
  have hA := absArith_bnd (padDet_bnd (nn1 := if kk < 0 + 2 then 1 else 0)
    (nn2 := if kk < 0 + 3 then 1 else 0) (ii2 := if 0 + 2 < kk then 1 else 0)
    h00 h01 h02 h10 h11 h12 h20 h21 h22 (flag_bnd _) (flag_bnd _) (flag_bnd _))
  simp only [Spec.prog, Spec.out]
  exact cen_bnd hA h20

/-- **The integer image of the whole program, block by block.** Given the twelve
intermediate values the twelve segments expose, `Spec.prog` is exactly the
triple the three `sd`s commit. Stated as an implication chain so the machine
proof can discharge it with the equations it already carries. -/
theorem prog_split (kk m00 m01 m02 m10 m11 m12 m20 m21 m22 d a w0 w1 w2 : Int)
    (hd : d = m00 * ((m11 + (if kk < 0 + 2 then 1 else 0)) * (m22 + (if kk < 0 + 3 then 1 else 0))
            - m12 * m21)
          - m01 * (m10 * (m22 + (if kk < 0 + 3 then 1 else 0)) - m12 * m20)
          + m02 * (if 0 + 2 < kk then 1 else 0)
            * (m10 * m21 - (m11 + (if kk < 0 + 2 then 1 else 0)) * m20))
    (ha : a = Spec.absArith d)
    (hw0 : w0 = Spec.cen a (Int.tmod m00 d))
    (hw1 : w1 = Spec.cen a (Int.tmod m10 d))
    (hw2 : w2 = Spec.cen a (Int.tmod m20 d)) :
    Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22
      = (w0 + a * (if (w0 = 0 ∧ w1 = 0) ∧ w2 = 0 then 1 else 0), w1, w2) := by
  subst hd; subst ha; subst hw0; subst hw1; subst hw2
  simp only [Spec.prog, Spec.out] <;> norm_num

/-! ## The twelve opaque segments

Each segment takes the state, the register snapshot `f` and the memory abstract,
runs five to seven instructions, and hands back a *fresh* opaque state and
snapshot. The scalar equations it exports name every register the downstream
blocks read, as an expression in the **entry** snapshot `f` — so each one is
closed by `rfl`, the `upd` tower collapsing definitionally, and `run_core`
rewrites them into named values once per boundary.
-/

section Segments

variable {regions : MemoryRegions} {start s : State} {steps cycles : Nat}
  {f : Reg → Int} {m : Word → Word}

/-- **Segment 1, instructions 0–4.** The two literal selector constants and the
three identity-padding selectors. -/
theorem seg01 {kk : Nat} (h : Running regions image start 0 steps cycles s f m)
    (hx0 : f .x0 = 0) (hx12 : f .x12 = (kk : Int)) (hk : kk ≤ 3) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 5 (steps + 5) (cycles + 5) t g m ∧
      g .x0 = f .x0 ∧ g .x10 = f .x10 ∧ g .x11 = f .x11 ∧ g .x12 = f .x12 ∧
      g .x13 = (if f .x12 < f .x0 + 2 then (1 : Int) else 0) ∧
      g .x14 = (if f .x12 < f .x0 + 3 then (1 : Int) else 0) ∧
      g .x15 = (if f .x0 + 2 < f .x12 then (1 : Int) else 0) := by
  have hkb : |f .x12| ≤ 3 := by
    rw [hx12, abs_of_nonneg (Int.natCast_nonneg kk)]; exact_mod_cast hk
  have hc2b : |f .x0 + 2| ≤ 2 := by rw [hx0]; norm_num
  have hc3b : |f .x0 + 3| ≤ 3 := by rw [hx0]; norm_num
  have k1 := h.addi (rd := .x3) (rs1 := .x0) (imm := 2) (c := 2)
  have k2 := k1.addi (rd := .x4) (rs1 := .x0) (imm := 3) (c := 3)
  have k3 := k2.slt (rd := .x13) (rs1 := .x12) (rs2 := .x3)
    (lo1 := by simp only [upd]; exact (range_of_bnd hkb (by norm_num)).1)
    (hi1 := by simp only [upd]; exact (range_of_bnd hkb (by norm_num)).2)
    (lo2 := by simp only [upd]; exact (range_of_bnd hc2b (by norm_num)).1)
    (hi2 := by simp only [upd]; exact (range_of_bnd hc2b (by norm_num)).2)
  have k4 := k3.slt (rd := .x14) (rs1 := .x12) (rs2 := .x4)
    (lo1 := by simp only [upd]; exact (range_of_bnd hkb (by norm_num)).1)
    (hi1 := by simp only [upd]; exact (range_of_bnd hkb (by norm_num)).2)
    (lo2 := by simp only [upd]; exact (range_of_bnd hc3b (by norm_num)).1)
    (hi2 := by simp only [upd]; exact (range_of_bnd hc3b (by norm_num)).2)
  have k5 := k4.slt (rd := .x15) (rs1 := .x3) (rs2 := .x12)
    (lo1 := by simp only [upd]; exact (range_of_bnd hc2b (by norm_num)).1)
    (hi1 := by simp only [upd]; exact (range_of_bnd hc2b (by norm_num)).2)
    (lo2 := by simp only [upd]; exact (range_of_bnd hkb (by norm_num)).1)
    (hi2 := by simp only [upd]; exact (range_of_bnd hkb (by norm_num)).2)
  exact ⟨_, _, k5.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 2, instructions 5–10.** The row stride `8k` and the three row
pointers. -/
theorem seg02 (h : Running regions image start 5 steps cycles s f m) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 11 (steps + 6) (cycles + 6) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x13 = f .x13 ∧ g .x14 = f .x14 ∧ g .x15 = f .x15 ∧
      g .x17 = f .x10 + 8 ∧
      g .x18 = f .x10 + 8
        + (f .x12 + f .x12 + (f .x12 + f .x12) + (f .x12 + f .x12 + (f .x12 + f .x12))) ∧
      g .x19 = f .x10 + 8
        + (f .x12 + f .x12 + (f .x12 + f .x12) + (f .x12 + f .x12 + (f .x12 + f .x12)))
        + (f .x12 + f .x12 + (f .x12 + f .x12) + (f .x12 + f .x12 + (f .x12 + f .x12))) := by
  have k1 := h.add (rd := .x16) (rs1 := .x12) (rs2 := .x12)
  have k2 := k1.add (rd := .x16) (rs1 := .x16) (rs2 := .x16)
  have k3 := k2.add (rd := .x16) (rs1 := .x16) (rs2 := .x16)
  have k4 := k3.addi (rd := .x17) (rs1 := .x10) (imm := 8) (c := 8)
  have k5 := k4.add (rd := .x18) (rs1 := .x17) (rs2 := .x16)
  have k6 := k5.add (rd := .x19) (rs1 := .x18) (rs2 := .x16)
  exact ⟨_, _, k6.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 3, instructions 11–16.** The first six words of the virtual
`3 × 3` matrix: row zero through the first row pointer, row one through the
second. -/
theorem seg03 {kk : Nat} {m00 m01 m02 m10 m11 m12 : Int}
    (h : Running regions image start 11 steps cycles s f m)
    (hk : kk ≤ 3)
    (hx17 : f .x17 = 2097160) (hx18 : f .x18 = 2097160 + 8 * (kk : Int))
    (hM00 : m (BitVec.ofNat 64 2097160) = iw m00)
    (hM01 : m (BitVec.ofNat 64 2097168) = iw m01)
    (hM02 : m (BitVec.ofNat 64 2097176) = iw m02)
    (hM10 : m (BitVec.ofNat 64 (2097160 + 8 * kk)) = iw m10)
    (hM11 : m (BitVec.ofNat 64 (2097168 + 8 * kk)) = iw m11)
    (hM12 : m (BitVec.ofNat 64 (2097176 + 8 * kk)) = iw m12)
    (pL00 : regions.permits image 2097160 8 false = true)
    (pL01 : regions.permits image 2097168 8 false = true)
    (pL02 : regions.permits image 2097176 8 false = true)
    (pL10 : regions.permits image (2097160 + 8 * kk) 8 false = true)
    (pL11 : regions.permits image (2097168 + 8 * kk) 8 false = true)
    (pL12 : regions.permits image (2097176 + 8 * kk) 8 false = true) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 17 (steps + 6) (cycles + 6) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x13 = f .x13 ∧ g .x14 = f .x14 ∧ g .x15 = f .x15 ∧ g .x19 = f .x19 ∧
      g .x20 = m00 ∧ g .x21 = m01 ∧ g .x22 = m02 ∧
      g .x23 = m10 ∧ g .x24 = m11 ∧ g .x25 = m12 := by
  have k1 := h.ld (rd := .x20) (rs1 := .x17) (off := 0) (addr := 2097160) (v := m00)
    (haddr := addr_of_snap 2097160 0 (h.regs .x17)
      (by simp only [upd, hx17] <;> norm_num) (by decide) (by omega))
    (hperm := pL00) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM00)
  have k2 := k1.ld (rd := .x21) (rs1 := .x17) (off := 8) (addr := 2097168) (v := m01)
    (haddr := addr_of_snap 2097160 8 (k1.regs .x17)
      (by simp only [upd, hx17] <;> norm_num) (by decide) (by omega))
    (hperm := pL01) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM01)
  have k3 := k2.ld (rd := .x22) (rs1 := .x17) (off := 16) (addr := 2097176) (v := m02)
    (haddr := addr_of_snap 2097160 16 (k2.regs .x17)
      (by simp only [upd, hx17] <;> norm_num) (by decide) (by omega))
    (hperm := pL02) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM02)
  have k4 := k3.ld (rd := .x23) (rs1 := .x18) (off := 0) (addr := 2097160 + 8 * kk) (v := m10)
    (haddr := addr_of_snap (2097160 + 8 * kk) 0 (k3.regs .x18)
      (by simp only [upd, hx18] <;> (push_cast; ring)) (by decide) (by omega))
    (hperm := pL10) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM10)
  have k5 := k4.ld (rd := .x24) (rs1 := .x18) (off := 8) (addr := 2097168 + 8 * kk) (v := m11)
    (haddr := addr_of_snap (2097160 + 8 * kk) 8 (k4.regs .x18)
      (by simp only [upd, hx18] <;> (push_cast; ring)) (by decide) (by omega))
    (hperm := pL11) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM11)
  have k6 := k5.ld (rd := .x25) (rs1 := .x18) (off := 16) (addr := 2097176 + 8 * kk) (v := m12)
    (haddr := addr_of_snap (2097160 + 8 * kk) 16 (k5.regs .x18)
      (by simp only [upd, hx18] <;> (push_cast; ring)) (by decide) (by omega))
    (hperm := pL12) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM12)
  exact ⟨_, _, k6.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 4, instructions 17–22.** Row two of the virtual matrix, then the
identity patch `M' = diag(B, I)`. -/
theorem seg04 {kk : Nat} {m20 m21 m22 : Int}
    (h : Running regions image start 17 steps cycles s f m)
    (hk : kk ≤ 3)
    (hx19 : f .x19 = 2097160 + 16 * (kk : Int))
    (hM20 : m (BitVec.ofNat 64 (2097160 + 16 * kk)) = iw m20)
    (hM21 : m (BitVec.ofNat 64 (2097168 + 16 * kk)) = iw m21)
    (hM22 : m (BitVec.ofNat 64 (2097176 + 16 * kk)) = iw m22)
    (pL20 : regions.permits image (2097160 + 16 * kk) 8 false = true)
    (pL21 : regions.permits image (2097168 + 16 * kk) 8 false = true)
    (pL22 : regions.permits image (2097176 + 16 * kk) 8 false = true) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 23 (steps + 6) (cycles + 7) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x20 = f .x20 ∧ g .x21 = f .x21 ∧ g .x23 = f .x23 ∧ g .x25 = f .x25 ∧
      g .x22 = f .x22 * f .x15 ∧ g .x24 = f .x24 + f .x13 ∧ g .x28 = m22 + f .x14 ∧
      g .x26 = m20 ∧ g .x27 = m21 := by
  have k1 := h.ld (rd := .x26) (rs1 := .x19) (off := 0) (addr := 2097160 + 16 * kk) (v := m20)
    (haddr := addr_of_snap (2097160 + 16 * kk) 0 (h.regs .x19)
      (by simp only [upd, hx19] <;> (push_cast; ring)) (by decide) (by omega))
    (hperm := pL20) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM20)
  have k2 := k1.ld (rd := .x27) (rs1 := .x19) (off := 8) (addr := 2097168 + 16 * kk) (v := m21)
    (haddr := addr_of_snap (2097160 + 16 * kk) 8 (k1.regs .x19)
      (by simp only [upd, hx19] <;> (push_cast; ring)) (by decide) (by omega))
    (hperm := pL21) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM21)
  have k3 := k2.ld (rd := .x28) (rs1 := .x19) (off := 16) (addr := 2097176 + 16 * kk) (v := m22)
    (haddr := addr_of_snap (2097160 + 16 * kk) 16 (k2.regs .x19)
      (by simp only [upd, hx19] <;> (push_cast; ring)) (by decide) (by omega))
    (hperm := pL22) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hM22)
  have k4 := k3.mul (rd := .x22) (rs1 := .x22) (rs2 := .x15)
  have k5 := k4.add (rd := .x24) (rs1 := .x24) (rs2 := .x13)
  have k6 := k5.add (rd := .x28) (rs1 := .x28) (rs2 := .x14)
  exact ⟨_, _, k6.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Segments

section Segments2

variable {regions : MemoryRegions} {start s : State} {steps cycles : Nat}
  {f : Reg → Int} {m : Word → Word}

/-- **Segment 5, instructions 23–28.** The first two cofactors of row zero. -/
theorem seg05 (h : Running regions image start 23 steps cycles s f m) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 29 (steps + 6) (cycles + 10) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x20 = f .x20 ∧ g .x21 = f .x21 ∧ g .x22 = f .x22 ∧
      g .x23 = f .x23 ∧ g .x24 = f .x24 ∧ g .x26 = f .x26 ∧ g .x27 = f .x27 ∧
      g .x5 = f .x24 * f .x28 - f .x25 * f .x27 ∧
      g .x6 = f .x23 * f .x28 - f .x25 * f .x26 := by
  have k1 := h.mul (rd := .x5) (rs1 := .x24) (rs2 := .x28)
  have k2 := k1.mul (rd := .x6) (rs1 := .x25) (rs2 := .x27)
  have k3 := k2.sub (rd := .x5) (rs1 := .x5) (rs2 := .x6)
  have k4 := k3.mul (rd := .x6) (rs1 := .x23) (rs2 := .x28)
  have k5 := k4.mul (rd := .x7) (rs1 := .x25) (rs2 := .x26)
  have k6 := k5.sub (rd := .x6) (rs1 := .x6) (rs2 := .x7)
  exact ⟨_, _, k6.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 6, instructions 29–31.** The third cofactor of row zero. -/
theorem seg06 (h : Running regions image start 29 steps cycles s f m) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 32 (steps + 3) (cycles + 5) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧ g .x5 = f .x5 ∧ g .x6 = f .x6 ∧
      g .x20 = f .x20 ∧ g .x21 = f .x21 ∧ g .x22 = f .x22 ∧
      g .x23 = f .x23 ∧ g .x26 = f .x26 ∧
      g .x7 = f .x23 * f .x27 - f .x24 * f .x26 := by
  have k1 := h.mul (rd := .x7) (rs1 := .x23) (rs2 := .x27)
  have k2 := k1.mul (rd := .x29) (rs1 := .x24) (rs2 := .x26)
  have k3 := k2.sub (rd := .x7) (rs1 := .x7) (rs2 := .x29)
  exact ⟨_, _, k3.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 7, instructions 32–36.** The cofactor expansion itself. -/
theorem seg07 (h : Running regions image start 32 steps cycles s f m) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 37 (steps + 5) (cycles + 8) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x20 = f .x20 ∧ g .x23 = f .x23 ∧ g .x26 = f .x26 ∧
      g .x5 = f .x20 * f .x5 - f .x21 * f .x6 + f .x22 * f .x7 := by
  have k1 := h.mul (rd := .x5) (rs1 := .x20) (rs2 := .x5)
  have k2 := k1.mul (rd := .x6) (rs1 := .x21) (rs2 := .x6)
  have k3 := k2.mul (rd := .x7) (rs1 := .x22) (rs2 := .x7)
  have k4 := k3.sub (rd := .x5) (rs1 := .x5) (rs2 := .x6)
  have k5 := k4.add (rd := .x5) (rs1 := .x5) (rs2 := .x7)
  exact ⟨_, _, k5.recount, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 8, instructions 37–41.** The branchless absolute value and its
negation. -/
theorem seg08 {d : Int}
    (h : Running regions image start 37 steps cycles s f m)
    (hx0 : f .x0 = 0) (h5 : f .x5 = d) (hd : |d| ≤ 18014398509481984) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 42 (steps + 5) (cycles + 6) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x20 = f .x20 ∧ g .x23 = f .x23 ∧ g .x26 = f .x26 ∧ g .x5 = f .x5 ∧
      g .x6 = f .x5 - f .x5 * ((if f .x5 < f .x0 then (1 : Int) else 0)
        + (if f .x5 < f .x0 then (1 : Int) else 0)) ∧
      g .x7 = f .x0 - (f .x5 - f .x5 * ((if f .x5 < f .x0 then (1 : Int) else 0)
        + (if f .x5 < f .x0 then (1 : Int) else 0))) := by
  have hzb : |f .x0| ≤ 0 := by rw [hx0]; norm_num
  have hdb : |f .x5| ≤ 18014398509481984 := by rw [h5]; exact hd
  have k1 := h.slt (rd := .x6) (rs1 := .x5) (rs2 := .x0)
    (lo1 := (range_of_bnd hdb (by norm_num)).1)
    (hi1 := (range_of_bnd hdb (by norm_num)).2)
    (lo2 := (range_of_bnd hzb (by norm_num)).1)
    (hi2 := (range_of_bnd hzb (by norm_num)).2)
  have k2 := k1.add (rd := .x6) (rs1 := .x6) (rs2 := .x6)
  have k3 := k2.mul (rd := .x6) (rs1 := .x5) (rs2 := .x6)
  have k4 := k3.sub (rd := .x6) (rs1 := .x5) (rs2 := .x6)
  have k5 := k4.sub (rd := .x7) (rs1 := .x0) (rs2 := .x6)
  exact ⟨_, _, k5.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end Segments2

section Segments3

variable {regions : MemoryRegions} {start s : State} {steps cycles : Nat}
  {f : Reg → Int} {m : Word → Word}

/-- **Segment 9, instructions 42–48.** Centre the first coordinate. -/
theorem seg09 {c d a : Int}
    (h : Running regions image start 42 steps cycles s f m)
    (h20 : f .x20 = c) (h5 : f .x5 = d) (h6 : f .x6 = a) (h7 : f .x7 = 0 - a)
    (hc : |c| ≤ 131071) (hd : |d| ≤ 18014398509481984)
    (ha : |a| ≤ 54043195528445952) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 49 (steps + 7) (cycles + 11) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧ g .x23 = f .x23 ∧ g .x26 = f .x26 ∧
      g .x5 = f .x5 ∧ g .x6 = f .x6 ∧ g .x7 = f .x7 ∧
      g .x20 = Int.tmod (f .x20) (f .x5) - f .x6 *
        ((if f .x6 < Int.tmod (f .x20) (f .x5) + Int.tmod (f .x20) (f .x5)
            then (1 : Int) else 0)
          - (if Int.tmod (f .x20) (f .x5) + Int.tmod (f .x20) (f .x5) < f .x7
            then (1 : Int) else 0)) := by
  have k1 := h.rem (rd := .x29) (rs1 := .x20) (rs2 := .x5)
    (lo1 := by simp only [upd, h20]; exact (range_of_bnd hc (by norm_num)).1)
    (hi1 := by simp only [upd, h20]; exact (range_of_bnd hc (by norm_num)).2)
    (lo2 := by simp only [upd, h5]; exact (range_of_bnd hd (by norm_num)).1)
    (hi2 := by simp only [upd, h5]; exact (range_of_bnd hd (by norm_num)).2)
  have k2 := k1.add (rd := .x30) (rs1 := .x29) (rs2 := .x29)
  have k3 := k2.slt (rd := .x31) (rs1 := .x6) (rs2 := .x30)
    (lo1 := by simp only [upd, h6]; exact (range_of_bnd ha (by norm_num)).1)
    (hi1 := by simp only [upd, h6]; exact (range_of_bnd ha (by norm_num)).2)
    (lo2 := by simp only [upd, h20, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).1)
    (hi2 := by simp only [upd, h20, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).2)
  have k4 := k3.slt (rd := .x9) (rs1 := .x30) (rs2 := .x7)
    (lo1 := by simp only [upd, h20, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).1)
    (hi1 := by simp only [upd, h20, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).2)
    (lo2 := by simp only [upd, h7]; exact (range_of_bnd (padNeg_bnd (by norm_num) ha) (by norm_num)).1)
    (hi2 := by simp only [upd, h7]; exact (range_of_bnd (padNeg_bnd (by norm_num) ha) (by norm_num)).2)
  have k5 := k4.sub (rd := .x31) (rs1 := .x31) (rs2 := .x9)
  have k6 := k5.mul (rd := .x31) (rs1 := .x6) (rs2 := .x31)
  have k7 := k6.sub (rd := .x20) (rs1 := .x29) (rs2 := .x31)
  exact ⟨_, _, k7.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 10, instructions 49–55.** Centre the second coordinate. -/
theorem seg10 {c d a : Int}
    (h : Running regions image start 49 steps cycles s f m)
    (h23 : f .x23 = c) (h5 : f .x5 = d) (h6 : f .x6 = a) (h7 : f .x7 = 0 - a)
    (hc : |c| ≤ 131071) (hd : |d| ≤ 18014398509481984)
    (ha : |a| ≤ 54043195528445952) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 56 (steps + 7) (cycles + 11) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧ g .x20 = f .x20 ∧ g .x26 = f .x26 ∧
      g .x5 = f .x5 ∧ g .x6 = f .x6 ∧ g .x7 = f .x7 ∧
      g .x23 = Int.tmod (f .x23) (f .x5) - f .x6 *
        ((if f .x6 < Int.tmod (f .x23) (f .x5) + Int.tmod (f .x23) (f .x5)
            then (1 : Int) else 0)
          - (if Int.tmod (f .x23) (f .x5) + Int.tmod (f .x23) (f .x5) < f .x7
            then (1 : Int) else 0)) := by
  have k1 := h.rem (rd := .x29) (rs1 := .x23) (rs2 := .x5)
    (lo1 := by simp only [upd, h23]; exact (range_of_bnd hc (by norm_num)).1)
    (hi1 := by simp only [upd, h23]; exact (range_of_bnd hc (by norm_num)).2)
    (lo2 := by simp only [upd, h5]; exact (range_of_bnd hd (by norm_num)).1)
    (hi2 := by simp only [upd, h5]; exact (range_of_bnd hd (by norm_num)).2)
  have k2 := k1.add (rd := .x30) (rs1 := .x29) (rs2 := .x29)
  have k3 := k2.slt (rd := .x31) (rs1 := .x6) (rs2 := .x30)
    (lo1 := by simp only [upd, h6]; exact (range_of_bnd ha (by norm_num)).1)
    (hi1 := by simp only [upd, h6]; exact (range_of_bnd ha (by norm_num)).2)
    (lo2 := by simp only [upd, h23, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).1)
    (hi2 := by simp only [upd, h23, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).2)
  have k4 := k3.slt (rd := .x9) (rs1 := .x30) (rs2 := .x7)
    (lo1 := by simp only [upd, h23, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).1)
    (hi1 := by simp only [upd, h23, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).2)
    (lo2 := by simp only [upd, h7]; exact (range_of_bnd (padNeg_bnd (by norm_num) ha) (by norm_num)).1)
    (hi2 := by simp only [upd, h7]; exact (range_of_bnd (padNeg_bnd (by norm_num) ha) (by norm_num)).2)
  have k5 := k4.sub (rd := .x31) (rs1 := .x31) (rs2 := .x9)
  have k6 := k5.mul (rd := .x31) (rs1 := .x6) (rs2 := .x31)
  have k7 := k6.sub (rd := .x23) (rs1 := .x29) (rs2 := .x31)
  exact ⟨_, _, k7.recount, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 11, instructions 56–62.** Centre the third coordinate. -/
theorem seg11 {c d a : Int}
    (h : Running regions image start 56 steps cycles s f m)
    (h26 : f .x26 = c) (h5 : f .x5 = d) (h6 : f .x6 = a) (h7 : f .x7 = 0 - a)
    (hc : |c| ≤ 131071) (hd : |d| ≤ 18014398509481984)
    (ha : |a| ≤ 54043195528445952) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 63 (steps + 7) (cycles + 11) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧ g .x20 = f .x20 ∧ g .x23 = f .x23 ∧
      g .x6 = f .x6 ∧
      g .x26 = Int.tmod (f .x26) (f .x5) - f .x6 *
        ((if f .x6 < Int.tmod (f .x26) (f .x5) + Int.tmod (f .x26) (f .x5)
            then (1 : Int) else 0)
          - (if Int.tmod (f .x26) (f .x5) + Int.tmod (f .x26) (f .x5) < f .x7
            then (1 : Int) else 0)) := by
  have k1 := h.rem (rd := .x29) (rs1 := .x26) (rs2 := .x5)
    (lo1 := by simp only [upd, h26]; exact (range_of_bnd hc (by norm_num)).1)
    (hi1 := by simp only [upd, h26]; exact (range_of_bnd hc (by norm_num)).2)
    (lo2 := by simp only [upd, h5]; exact (range_of_bnd hd (by norm_num)).1)
    (hi2 := by simp only [upd, h5]; exact (range_of_bnd hd (by norm_num)).2)
  have k2 := k1.add (rd := .x30) (rs1 := .x29) (rs2 := .x29)
  have k3 := k2.slt (rd := .x31) (rs1 := .x6) (rs2 := .x30)
    (lo1 := by simp only [upd, h6]; exact (range_of_bnd ha (by norm_num)).1)
    (hi1 := by simp only [upd, h6]; exact (range_of_bnd ha (by norm_num)).2)
    (lo2 := by simp only [upd, h26, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).1)
    (hi2 := by simp only [upd, h26, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).2)
  have k4 := k3.slt (rd := .x9) (rs1 := .x30) (rs2 := .x7)
    (lo1 := by simp only [upd, h26, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).1)
    (hi1 := by simp only [upd, h26, h5]; exact (range_of_bnd (padT2_bnd ((abs_tmod_le c d).trans hc)) (by norm_num)).2)
    (lo2 := by simp only [upd, h7]; exact (range_of_bnd (padNeg_bnd (by norm_num) ha) (by norm_num)).1)
    (hi2 := by simp only [upd, h7]; exact (range_of_bnd (padNeg_bnd (by norm_num) ha) (by norm_num)).2)
  have k5 := k4.sub (rd := .x31) (rs1 := .x31) (rs2 := .x9)
  have k6 := k5.mul (rd := .x31) (rs1 := .x6) (rs2 := .x31)
  have k7 := k6.sub (rd := .x26) (rs1 := .x29) (rs2 := .x31)
  exact ⟨_, _, k7.recount, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Segment 12, instructions 63–67.** The degenerate rescue: a fused
`or`/`or`/`sltiu` is-zero test, scaled by `a` and added to the first
coordinate. -/
theorem seg12 {w0 w1 w2 : Int}
    (h : Running regions image start 63 steps cycles s f m)
    (h20 : f .x20 = w0) (h23 : f .x23 = w1) (h26 : f .x26 = w2)
    (hb0 : |w0| ≤ 54043195528577024) (hb1 : |w1| ≤ 54043195528577024)
    (hb2 : |w2| ≤ 54043195528577024) :
    ∃ (t : State) (g : Reg → Int),
      Running regions image start 68 (steps + 5) (cycles + 6) t g m ∧
      g .x0 = f .x0 ∧ g .x11 = f .x11 ∧
      g .x23 = f .x23 ∧ g .x26 = f .x26 ∧
      g .x20 = f .x20 + f .x6 *
        (if (f .x20 = 0 ∧ f .x23 = 0) ∧ f .x26 = 0 then (1 : Int) else 0) := by
  have k1 := h.isZero3 (rt := .x29) (rd := .x30)
    (rs1 := .x20) (rs2 := .x23) (rs3 := .x26) (imm := 1)
    (lo1 := by simp only [h20]; exact (range_of_bnd hb0 (by norm_num)).1)
    (hi1 := by simp only [h20]; exact (range_of_bnd hb0 (by norm_num)).2)
    (lo2 := by simp only [h23]; exact (range_of_bnd hb1 (by norm_num)).1)
    (hi2 := by simp only [h23]; exact (range_of_bnd hb1 (by norm_num)).2)
    (lo3 := by simp only [h26]; exact (range_of_bnd hb2 (by norm_num)).1)
    (hi3 := by simp only [h26]; exact (range_of_bnd hb2 (by norm_num)).2)
  have k2 := k1.mul (rd := .x30) (rs1 := .x6) (rs2 := .x30)
  have k3 := k2.add (rd := .x20) (rs1 := .x20) (rs2 := .x30)
  exact ⟨_, _, k3.recount, rfl, rfl, rfl, rfl, rfl⟩

end Segments3

/-! ## The machine-level run -/

set_option maxHeartbeats 1000000 in
/-- **The machine-level run.** Seventy-four checked instructions, ninety-eight
modeled cycles, and the three committed output words in integer form — which are
exactly `Spec.prog`'s three coordinates at the dimension word in `x12`.

Assembled from the twelve opaque segments by `obtain`, so the only `upd` tower
the elaborator ever sees here is the five-instruction one of the halt
sequence. -/
theorem run_core {regions : MemoryRegions} {s : State} {W : Nat}
    (outBase kk : Nat) (m00 m01 m02 m10 m11 m12 m20 m21 m22 : Int)
    (hpc : s.pc = pcAt 0)
    (hx0 : snapOf s .x0 = 0)
    (hx10 : snapOf s .x10 = 2097152)
    (hx11 : snapOf s .x11 = (outBase : Int))
    (hx12 : snapOf s .x12 = (kk : Int))
    (hk : kk ≤ 3)
    (hM00 : s.getMem (BitVec.ofNat 64 2097160) = iw m00)
    (hM01 : s.getMem (BitVec.ofNat 64 2097168) = iw m01)
    (hM02 : s.getMem (BitVec.ofNat 64 2097176) = iw m02)
    (hM10 : s.getMem (BitVec.ofNat 64 (2097160 + 8 * kk)) = iw m10)
    (hM11 : s.getMem (BitVec.ofNat 64 (2097168 + 8 * kk)) = iw m11)
    (hM12 : s.getMem (BitVec.ofNat 64 (2097176 + 8 * kk)) = iw m12)
    (hM20 : s.getMem (BitVec.ofNat 64 (2097160 + 16 * kk)) = iw m20)
    (hM21 : s.getMem (BitVec.ofNat 64 (2097168 + 16 * kk)) = iw m21)
    (hM22 : s.getMem (BitVec.ofNat 64 (2097176 + 16 * kk)) = iw m22)
    (pL00 : regions.permits image 2097160 8 false = true)
    (pL01 : regions.permits image 2097168 8 false = true)
    (pL02 : regions.permits image 2097176 8 false = true)
    (pL10 : regions.permits image (2097160 + 8 * kk) 8 false = true)
    (pL11 : regions.permits image (2097168 + 8 * kk) 8 false = true)
    (pL12 : regions.permits image (2097176 + 8 * kk) 8 false = true)
    (pL20 : regions.permits image (2097160 + 16 * kk) 8 false = true)
    (pL21 : regions.permits image (2097168 + 16 * kk) 8 false = true)
    (pL22 : regions.permits image (2097176 + 16 * kk) 8 false = true)
    (pS0 : regions.permits image outBase 8 true = true)
    (pS1 : regions.permits image (outBase + 8) 8 true = true)
    (pS2 : regions.permits image (outBase + 16) 8 true = true)
    (hfit : outBase + 24 ≤ MEMORY_BYTES)
    (halign : outBase % 8 = 0)
    (h00 : |m00| ≤ 131071) (h01 : |m01| ≤ 131071) (h02 : |m02| ≤ 131071)
    (h10 : |m10| ≤ 131071) (h11 : |m11| ≤ 131071) (h12 : |m12| ≤ 131071)
    (h20 : |m20| ≤ 131071) (h21 : |m21| ≤ 131071) (h22 : |m22| ≤ 131071)
    (hW : 98 ≤ W) :
    let result := execute image W s (some regions)
    result.exit = .success ∧ result.cycles ≤ 98 ∧
      result.state.getMem (BitVec.ofNat 64 outBase)
        = iw (Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22).1 ∧
      result.state.getMem (BitVec.ofNat 64 (outBase + 8))
        = iw (Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22).2.1 ∧
      result.state.getMem (BitVec.ofNat 64 (outBase + 16))
        = iw (Spec.prog kk m00 m01 m02 m10 m11 m12 m20 m21 m22).2.2 := by
  -- opaque names for the five intermediates the segments hand up
  obtain ⟨d0, hd0⟩ : ∃ x : Int, x =
      m00 * ((m11 + (if (kk : Int) < 0 + 2 then 1 else 0))
            * (m22 + (if (kk : Int) < 0 + 3 then 1 else 0)) - m12 * m21)
        - m01 * (m10 * (m22 + (if (kk : Int) < 0 + 3 then 1 else 0)) - m12 * m20)
        + m02 * (if (0 : Int) + 2 < (kk : Int) then 1 else 0)
          * (m10 * m21 - (m11 + (if (kk : Int) < 0 + 2 then 1 else 0)) * m20) := ⟨_, rfl⟩
  obtain ⟨a0, ha0⟩ : ∃ x : Int, x = Spec.absArith d0 := ⟨_, rfl⟩
  obtain ⟨w0, hw0⟩ : ∃ x : Int, x = Spec.cen a0 (Int.tmod m00 d0) := ⟨_, rfl⟩
  obtain ⟨w1, hw1⟩ : ∃ x : Int, x = Spec.cen a0 (Int.tmod m10 d0) := ⟨_, rfl⟩
  obtain ⟨w2, hw2⟩ : ∃ x : Int, x = Spec.cen a0 (Int.tmod m20 d0) := ⟨_, rfl⟩
  have hdet : |d0| ≤ 18014398509481984 := by
    rw [hd0]
    exact padDet_bnd h00 h01 h02 h10 h11 h12 h20 h21 h22
      (flag_bnd _) (flag_bnd _) (flag_bnd _)
  have hA : |a0| ≤ 54043195528445952 := by rw [ha0]; exact absArith_bnd hdet
  have bw0 : |w0| ≤ 54043195528577024 := by rw [hw0]; exact cen_bnd hA h00
  have bw1 : |w1| ≤ 54043195528577024 := by rw [hw1]; exact cen_bnd hA h10
  have bw2 : |w2| ≤ 54043195528577024 := by rw [hw2]; exact cen_bnd hA h20
  -- entry
  have e0 : Running regions image s 0 0 0 s (snapOf s) s.getMem := Running.enter hpc
  -- 0..4
  obtain ⟨t1, f1, r1, b1_0, b1_10, b1_11, b1_12, b1_13, b1_14, b1_15⟩ := seg01 e0 hx0 hx12 hk
  have q1_0 : f1 .x0 = 0 := by rw [b1_0, hx0]
  have q1_10 : f1 .x10 = 2097152 := by rw [b1_10, hx10]
  have q1_11 : f1 .x11 = (outBase : Int) := by rw [b1_11, hx11]
  have q1_12 : f1 .x12 = (kk : Int) := by rw [b1_12, hx12]
  have q1_13 : f1 .x13 = (if (kk : Int) < 0 + 2 then (1 : Int) else 0) := by
    rw [b1_13, hx0, hx12]
  have q1_14 : f1 .x14 = (if (kk : Int) < 0 + 3 then (1 : Int) else 0) := by
    rw [b1_14, hx0, hx12]
  have q1_15 : f1 .x15 = (if (0 : Int) + 2 < (kk : Int) then (1 : Int) else 0) := by
    rw [b1_15, hx0, hx12]
  -- 5..10
  obtain ⟨t2, f2, r2, b2_0, b2_11, b2_13, b2_14, b2_15, b2_17, b2_18, b2_19⟩ := seg02 r1
  have q2_0 : f2 .x0 = 0 := b2_0.trans q1_0
  have q2_11 : f2 .x11 = (outBase : Int) := b2_11.trans q1_11
  have q2_13 := b2_13.trans q1_13
  have q2_14 := b2_14.trans q1_14
  have q2_15 := b2_15.trans q1_15
  have q2_17 : f2 .x17 = 2097160 := by rw [b2_17, q1_10] <;> norm_num
  have q2_18 : f2 .x18 = 2097160 + 8 * (kk : Int) := by rw [b2_18, q1_10, q1_12] <;> ring
  have q2_19 : f2 .x19 = 2097160 + 16 * (kk : Int) := by rw [b2_19, q1_10, q1_12] <;> ring
  -- 11..16
  obtain ⟨t3, f3, r3, b3_0, b3_11, b3_13, b3_14, b3_15, b3_19,
      b3_20, b3_21, b3_22, b3_23, b3_24, b3_25⟩ :=
    seg03 r2 hk q2_17 q2_18 hM00 hM01 hM02 hM10 hM11 hM12 pL00 pL01 pL02 pL10 pL11 pL12
  have q3_0 : f3 .x0 = 0 := b3_0.trans q2_0
  have q3_11 : f3 .x11 = (outBase : Int) := b3_11.trans q2_11
  have q3_13 := b3_13.trans q2_13
  have q3_14 := b3_14.trans q2_14
  have q3_15 := b3_15.trans q2_15
  have q3_19 := b3_19.trans q2_19
  -- 17..22
  obtain ⟨t4, f4, r4, b4_0, b4_11, b4_20, b4_21, b4_23, b4_25,
      b4_22, b4_24, b4_28, b4_26, b4_27⟩ :=
    seg04 r3 hk q3_19 hM20 hM21 hM22 pL20 pL21 pL22
  have q4_0 : f4 .x0 = 0 := b4_0.trans q3_0
  have q4_11 : f4 .x11 = (outBase : Int) := b4_11.trans q3_11
  have q4_20 : f4 .x20 = m00 := b4_20.trans b3_20
  have q4_21 : f4 .x21 = m01 := b4_21.trans b3_21
  have q4_23 : f4 .x23 = m10 := b4_23.trans b3_23
  have q4_25 : f4 .x25 = m12 := b4_25.trans b3_25
  have q4_26 : f4 .x26 = m20 := b4_26
  have q4_27 : f4 .x27 = m21 := b4_27
  have q4_22 : f4 .x22 = m02 * (if (0 : Int) + 2 < (kk : Int) then (1 : Int) else 0) := by
    rw [b4_22, b3_22, q3_15]
  have q4_24 : f4 .x24 = m11 + (if (kk : Int) < 0 + 2 then (1 : Int) else 0) := by
    rw [b4_24, b3_24, q3_13]
  have q4_28 : f4 .x28 = m22 + (if (kk : Int) < 0 + 3 then (1 : Int) else 0) := by
    rw [b4_28, q3_14]
  -- 23..28
  obtain ⟨t5, f5, r5, b5_0, b5_11, b5_20, b5_21, b5_22, b5_23, b5_24, b5_26, b5_27,
      b5_5, b5_6⟩ := seg05 r4
  have q5_0 : f5 .x0 = 0 := b5_0.trans q4_0
  have q5_11 : f5 .x11 = (outBase : Int) := b5_11.trans q4_11
  have q5_20 : f5 .x20 = m00 := b5_20.trans q4_20
  have q5_21 : f5 .x21 = m01 := b5_21.trans q4_21
  have q5_22 := b5_22.trans q4_22
  have q5_23 : f5 .x23 = m10 := b5_23.trans q4_23
  have q5_24 := b5_24.trans q4_24
  have q5_26 : f5 .x26 = m20 := b5_26.trans q4_26
  have q5_27 : f5 .x27 = m21 := b5_27.trans q4_27
  have q5_5 : f5 .x5 = (m11 + (if (kk : Int) < 0 + 2 then (1 : Int) else 0))
      * (m22 + (if (kk : Int) < 0 + 3 then (1 : Int) else 0)) - m12 * m21 := by
    rw [b5_5, q4_24, q4_28, q4_25, q4_27]
  have q5_6 : f5 .x6 = m10 * (m22 + (if (kk : Int) < 0 + 3 then (1 : Int) else 0))
      - m12 * m20 := by
    rw [b5_6, q4_23, q4_28, q4_25, q4_26]
  -- 29..31
  obtain ⟨t6, f6, r6, b6_0, b6_11, b6_5, b6_6, b6_20, b6_21, b6_22, b6_23, b6_26, b6_7⟩ :=
    seg06 r5
  have q6_0 : f6 .x0 = 0 := b6_0.trans q5_0
  have q6_11 : f6 .x11 = (outBase : Int) := b6_11.trans q5_11
  have q6_5 := b6_5.trans q5_5
  have q6_6 := b6_6.trans q5_6
  have q6_20 : f6 .x20 = m00 := b6_20.trans q5_20
  have q6_21 : f6 .x21 = m01 := b6_21.trans q5_21
  have q6_22 := b6_22.trans q5_22
  have q6_23 : f6 .x23 = m10 := b6_23.trans q5_23
  have q6_26 : f6 .x26 = m20 := b6_26.trans q5_26
  have q6_7 : f6 .x7 = m10 * m21
      - (m11 + (if (kk : Int) < 0 + 2 then (1 : Int) else 0)) * m20 := by
    rw [b6_7, q5_23, q5_27, q5_24, q5_26]
  -- 32..36
  obtain ⟨t7, f7, r7, b7_0, b7_11, b7_20, b7_23, b7_26, b7_5⟩ := seg07 r6
  have q7_0 : f7 .x0 = 0 := b7_0.trans q6_0
  have q7_11 : f7 .x11 = (outBase : Int) := b7_11.trans q6_11
  have q7_20 : f7 .x20 = m00 := b7_20.trans q6_20
  have q7_23 : f7 .x23 = m10 := b7_23.trans q6_23
  have q7_26 : f7 .x26 = m20 := b7_26.trans q6_26
  have q7_5 : f7 .x5 = d0 := by
    rw [b7_5, q6_20, q6_5, q6_21, q6_6, q6_22, q6_7]; exact hd0.symm
  -- 37..41
  obtain ⟨t8, f8, r8, b8_0, b8_11, b8_20, b8_23, b8_26, b8_5, b8_6, b8_7⟩ :=
    seg08 r7 q7_0 q7_5 hdet
  have q8_0 : f8 .x0 = 0 := b8_0.trans q7_0
  have q8_11 : f8 .x11 = (outBase : Int) := b8_11.trans q7_11
  have q8_20 : f8 .x20 = m00 := b8_20.trans q7_20
  have q8_23 : f8 .x23 = m10 := b8_23.trans q7_23
  have q8_26 : f8 .x26 = m20 := b8_26.trans q7_26
  have q8_5 : f8 .x5 = d0 := b8_5.trans q7_5
  have q8_6 : f8 .x6 = a0 := by
    rw [b8_6, q7_5, q7_0, ha0] <;> simp only [Spec.absArith]
  have q8_7 : f8 .x7 = 0 - a0 := by
    rw [b8_7, q7_5, q7_0, ha0] <;> simp only [Spec.absArith]
  -- 42..48
  obtain ⟨t9, f9, r9, b9_0, b9_11, b9_23, b9_26, b9_5, b9_6, b9_7, b9_20⟩ :=
    seg09 r8 q8_20 q8_5 q8_6 q8_7 h00 hdet hA
  have q9_0 : f9 .x0 = 0 := b9_0.trans q8_0
  have q9_11 : f9 .x11 = (outBase : Int) := b9_11.trans q8_11
  have q9_23 : f9 .x23 = m10 := b9_23.trans q8_23
  have q9_26 : f9 .x26 = m20 := b9_26.trans q8_26
  have q9_5 : f9 .x5 = d0 := b9_5.trans q8_5
  have q9_6 : f9 .x6 = a0 := b9_6.trans q8_6
  have q9_7 : f9 .x7 = 0 - a0 := b9_7.trans q8_7
  have q9_20 : f9 .x20 = w0 := by
    rw [b9_20, q8_20, q8_5, q8_6, q8_7, hw0] <;> simp only [Spec.cen, Spec.sel]
  -- 49..55
  obtain ⟨tA, fA, rA, bA_0, bA_11, bA_20, bA_26, bA_5, bA_6, bA_7, bA_23⟩ :=
    seg10 r9 q9_23 q9_5 q9_6 q9_7 h10 hdet hA
  have qA_0 : fA .x0 = 0 := bA_0.trans q9_0
  have qA_11 : fA .x11 = (outBase : Int) := bA_11.trans q9_11
  have qA_20 : fA .x20 = w0 := bA_20.trans q9_20
  have qA_26 : fA .x26 = m20 := bA_26.trans q9_26
  have qA_5 : fA .x5 = d0 := bA_5.trans q9_5
  have qA_6 : fA .x6 = a0 := bA_6.trans q9_6
  have qA_7 : fA .x7 = 0 - a0 := bA_7.trans q9_7
  have qA_23 : fA .x23 = w1 := by
    rw [bA_23, q9_23, q9_5, q9_6, q9_7, hw1] <;> simp only [Spec.cen, Spec.sel]
  -- 56..62
  obtain ⟨tB, fB, rB, bB_0, bB_11, bB_20, bB_23, bB_6, bB_26⟩ :=
    seg11 rA qA_26 qA_5 qA_6 qA_7 h20 hdet hA
  have qB_0 : fB .x0 = 0 := bB_0.trans qA_0
  have qB_11 : fB .x11 = (outBase : Int) := bB_11.trans qA_11
  have qB_20 : fB .x20 = w0 := bB_20.trans qA_20
  have qB_23 : fB .x23 = w1 := bB_23.trans qA_23
  have qB_6 : fB .x6 = a0 := bB_6.trans qA_6
  have qB_26 : fB .x26 = w2 := by
    rw [bB_26, qA_26, qA_5, qA_6, qA_7, hw2] <;> simp only [Spec.cen, Spec.sel]
  -- 63..67
  obtain ⟨tC, fC, rC, bC_0, bC_11, bC_23, bC_26, bC_20⟩ :=
    seg12 rB qB_20 qB_23 qB_26 bw0 bw1 bw2
  have qC_0 : fC .x0 = 0 := bC_0.trans qB_0
  have qC_11 : fC .x11 = (outBase : Int) := bC_11.trans qB_11
  have qC_23 : fC .x23 = w1 := bC_23.trans qB_23
  have qC_26 : fC .x26 = w2 := bC_26.trans qB_26
  have qC_20 : fC .x20
      = w0 + a0 * (if (w0 = 0 ∧ w1 = 0) ∧ w2 = 0 then (1 : Int) else 0) := by
    rw [bC_20, qB_20, qB_23, qB_26, qB_6]
  -- 68..70: commit the three output words
  have c1 := rC.sd (rs1 := .x11) (rs2 := .x20) (off := 0) (addr := outBase)
    (haddr := addr_of_snap outBase 0 (rC.regs .x11) qC_11 (by decide) (by omega))
    (hperm := pS0) (hfit := by omega) (halign := by omega)
  have c2 := c1.sd (rs1 := .x11) (rs2 := .x23) (off := 8) (addr := outBase + 8)
    (haddr := addr_of_snap outBase 8 (c1.regs .x11) qC_11 (by decide) (by omega))
    (hperm := pS1) (hfit := by omega) (halign := by omega)
  have c3 := c2.sd (rs1 := .x11) (rs2 := .x26) (off := 16) (addr := outBase + 16)
    (haddr := addr_of_snap outBase 16 (c2.regs .x11) qC_11 (by decide) (by omega))
    (hperm := pS2) (hfit := by omega) (halign := by omega)
  -- 71..72: arm the HALT
  have c4 := c3.addi (rd := .x5) (rs1 := .x0) (imm := 1) (c := 1)
  have c5 := c4.addi (rd := .x10) (rs1 := .x0) (imm := 0) (c := 0)
  have rF := c5.reindex (i := 73)
  -- 73: ECALL
  obtain ⟨hexit, hstate, hcycles⟩ := rF.finish
    (selector := by show fC .x0 + 1 = 1
                    rw [qC_0] <;> norm_num)
    (status := by show fC .x0 + 0 = 0
                  rw [qC_0] <;> norm_num)
    (fetched := rF.fetchEcall) (fuel := by omega)
  have hprog := prog_split (kk : Int) m00 m01 m02 m10 m11 m12 m20 m21 m22
    d0 a0 w0 w1 w2 hd0 ha0 hw0 hw1 hw2
  have hne01 : (BitVec.ofNat 64 outBase : Word) ≠ BitVec.ofNat 64 (outBase + 8) := by
    refine word_ne ?_ ?_ (by omega) <;> (unfold MEMORY_BYTES at hfit; omega)
  have hne02 : (BitVec.ofNat 64 outBase : Word) ≠ BitVec.ofNat 64 (outBase + 16) := by
    refine word_ne ?_ ?_ (by omega) <;> (unfold MEMORY_BYTES at hfit; omega)
  have hne12 : (BitVec.ofNat 64 (outBase + 8) : Word) ≠ BitVec.ofNat 64 (outBase + 16) := by
    refine word_ne ?_ ?_ (by omega) <;> (unfold MEMORY_BYTES at hfit; omega)
  refine ⟨hexit, by omega, ?_, ?_, ?_⟩
  · rw [hstate, rF.mems (BitVec.ofNat 64 outBase), qC_20, hprog]
    simp [hne02, hne01]
  · rw [hstate, rF.mems (BitVec.ofNat 64 (outBase + 8)), qC_23, hprog]
    simp [hne12]
  · rw [hstate, rF.mems (BitVec.ofNat 64 (outBase + 16)), qC_26, hprog]
    simp

end HermiteSVP.Machine
