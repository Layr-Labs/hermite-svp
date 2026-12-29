import Submission.Tower.FlagTableCode

/-!
# `S12` Bit-Sliced Mod-4 Flag Coset Hash (`FlagHashCode`)

100% relocatable 46-instruction RV64IM coset hash `φ_m : M_m → F_2^{a_m}` matching
`Submission/Math/FlagHom.lean` (`#120`) bit-for-bit, using the 5-instruction bit-sliced
mod-4 half-adder (`#115`/`#117`) over the `S12` column table `T_α[0..k-1]` produced by
`Submission/Tower/FlagTableCode.lean`:
- `flagMatVec`: exact integer product `u_j = ∑_{i=0}^{k-1} bit_j(T[i]) · (w_i / 2^{c_shift})`,
- `flagPhiBits`: exact packed `BitVec 64` coset hash `(u_j & 1)` for `j < loBits` and
  `((u_j >> 1) & 1)` for `hiStart ≤ j < k`,
- `flagHashCode` (46 instrs, `≤ 24 * k + 22` cycles, zero memory writes, preserves `IsBabaiSaved`),
- `flagHash_spec`: exact bit-for-bit equality `sf.getReg .x10 = flagPhiBits ...`!
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

-- =====================================================================
-- Section 1: Pure `mkBv64`, `flagMatVec`, `flagPhiBits` & Mod-4 Half-Adder
-- =====================================================================

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

/-- Build a `BitVec 64` directly from its 64 LSB-first bit predicate `f : Nat → Bool`. -/
def mkBv64 (f : Nat → Bool) : BitVec 64 :=
  packBits 64 (List.ofFn fun b : Fin 64 => f b.val)

theorem mkBv64_getLsbD (f : Nat → Bool) {b : Nat} (hb : b < 64) :
    (mkBv64 f).getLsbD b = f b := by
  unfold mkBv64 packBits
  rw [BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, bitsToNatLE_testBit]
  simp only [List.length_ofFn, hb, ↓reduceDIte, List.getElem_ofFn]

/-- Exact integer matrix-vector product `u_j = ∑_{i=0}^{k-1} P[j, i] · v_i` where `P[j, i] = bit_j(T[i])`. -/
def flagMatVec (k : Nat) (T : Nat → Nat) (v : Fin k → Int) (j : Nat) : Int :=
  ∑ i : Fin k, (if (T i.val).testBit j then (1 : Int) else 0) * v i

/-- Exact bit-level coset hash `φ_m(w)` packed into a `BitVec 64`:
- bits `0 .. loBits - 1`: `(u_j mod 2)` for `0 ≤ j < loBits`,
- bits `loBits .. loBits + (k - hiStart) - 1`: `((u_{hiStart + t} / 2) mod 2)` for `0 ≤ t < k - hiStart`,
- all higher bits `0`. -/
def flagPhiBits (k : Nat) (T : Nat → Nat) (w : Fin k → Int) (c_shift loBits hiStart : Nat) : BitVec 64 :=
  let v : Fin k → Int := fun i => w i / (2 ^ c_shift : Int)
  mkBv64 fun b =>
    if b < loBits then
      decide (flagMatVec k T v b % 2 = 1)
    else if b < loBits + (k - hiStart) then
      decide ((flagMatVec k T v (hiStart + (b - loBits)) / 2) % 2 = 1)
    else
      false

/-- Exact single-step invariant of the 5-instruction bit-sliced mod-4 half-adder! -/
theorem bitslice_mod4_step (acc0 acc1 t w : BitVec 64) (c_shift : Nat) (hc : c_shift < 62) :
    ∀ j, j < 64 →
      let v := w >>> c_shift
      let m0 := 0#64 - (v &&& 1#64)
      let m1 := 0#64 - ((v >>> 1) &&& 1#64)
      let b0 := t &&& m0
      let b1 := t &&& m1
      let acc1' := (acc1 ^^^ b1) ^^^ (acc0 &&& b0)
      let acc0' := acc0 ^^^ b0
      ((acc0'.getLsbD j).toNat + 2 * (acc1'.getLsbD j).toNat : Int) % 4 =
      (((acc0.getLsbD j).toNat + 2 * (acc1.getLsbD j).toNat : Int) +
        (if t.getLsbD j then (1 : Int) else 0) * (w.toInt / (2 ^ c_shift : Int))) % 4 := by
  intro j hj
  dsimp only
  set v : BitVec 64 := w >>> c_shift
  have hv : v.toNat = w.toNat / 2 ^ c_shift := by
    dsimp only [v]; rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hw_mod4 : (w.toInt / (2 ^ c_shift : Int)) % (4 : Int) =
      ((v &&& 1#64).toNat : Int) + (2 : Int) * (((v >>> 1) &&& 1#64).toNat : Int) := by
    have h1 : (w.toInt / (2 ^ c_shift : Int)) % (4 : Int) =
        (((w.toNat / 2 ^ c_shift) % 4 : Nat) : Int) := by
      rw [bv64_toInt_eq w]
      by_cases h : w.toNat < 2 ^ 63
      · simp only [h, ↓reduceIte]
        have hdiv : (w.toNat : Int) / (2 ^ c_shift : Int) = ((w.toNat / 2 ^ c_shift : Nat) : Int) := by
          rw [show (2 ^ c_shift : Int) = ((2 ^ c_shift : Nat) : Int) by push_cast; rfl]
          exact (Int.natCast_ediv w.toNat (2 ^ c_shift)).symm
        rw [hdiv]; omega
      · simp only [h, ↓reduceIte]
        have hpow : (2 ^ 64 : Int) = (2 ^ (64 - c_shift) : Int) * (2 ^ c_shift : Int) := by
          rw [← pow_add, show 64 - c_shift + c_shift = 64 by omega]
        have hdiv0 : (w.toNat : Int) / (2 ^ c_shift : Int) = ((w.toNat / 2 ^ c_shift : Nat) : Int) := by
          rw [show (2 ^ c_shift : Int) = ((2 ^ c_shift : Nat) : Int) by push_cast; rfl]
          exact (Int.natCast_ediv w.toNat (2 ^ c_shift)).symm
        have hdiv : ((w.toNat : Int) - ((2 ^ 64 : Nat) : Int)) / (2 ^ c_shift : Int) =
            ((w.toNat / 2 ^ c_shift : Nat) : Int) - (2 ^ (64 - c_shift) : Int) := by
          rw [show ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) by rfl, hpow,
              Int.sub_mul_ediv_right _ _ (by positivity), hdiv0]
        rw [hdiv]
        have hdvd4 : (4 : Int) ∣ (2 ^ (64 - c_shift) : Int) := by
          have : (2 ^ (64 - c_shift) : Int) = 4 * (2 ^ (64 - c_shift - 2) : Int) := by
            rw [show (4 : Int) = 2 ^ 2 by decide, ← pow_add,
                show 2 + (64 - c_shift - 2) = 64 - c_shift by omega]
          exact ⟨_, this⟩
        obtain ⟨q, hq⟩ := hdvd4
        rw [hq, show ((w.toNat / 2 ^ c_shift : Nat) : Int) - 4 * q =
            ((w.toNat / 2 ^ c_shift : Nat) : Int) + 4 * (-q) by ring, Int.add_mul_emod_self_left]
        omega
    rw [h1]
    have hb0 : (v &&& 1#64).toNat = v.toNat % 2 := by
      rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hb1 : ((v >>> 1) &&& 1#64).toNat = (v.toNat / 2) % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, show (1#64).toNat = 1 from rfl,
          Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow, show 2 ^ 1 = 2 from rfl]
    rw [hb0, hb1, hv]; omega
  have hb0_le : (v &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  have hb1_le : ((v >>> 1) &&& 1#64).toNat ≤ 1 := by
    rw [BitVec.toNat_and, show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]; omega
  have hm0_bit : (0#64 - (v &&& 1#64)).getLsbD j = decide ((v &&& 1#64).toNat = 1) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb0_le with h0 | h1
    · have heq : v &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq h0
      rw [heq, show (0#64 : BitVec 64) - 0#64 = 0#64 by decide, BitVec.getLsbD_zero]; rfl
    · have heq : v &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq h1
      rw [heq, show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 by decide,
          BitVec.getLsbD_allOnes, decide_eq_true hj]; rfl
  have hm1_bit : (0#64 - ((v >>> 1) &&& 1#64)).getLsbD j = decide (((v >>> 1) &&& 1#64).toNat = 1) := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb1_le with h0 | h1
    · have heq : (v >>> 1) &&& 1#64 = 0#64 := BitVec.eq_of_toNat_eq h0
      rw [heq, show (0#64 : BitVec 64) - 0#64 = 0#64 by decide, BitVec.getLsbD_zero]; rfl
    · have heq : (v >>> 1) &&& 1#64 = 1#64 := BitVec.eq_of_toNat_eq h1
      rw [heq, show (0#64 : BitVec 64) - 1#64 = BitVec.allOnes 64 by decide,
          BitVec.getLsbD_allOnes, decide_eq_true hj]; rfl
  have hmod_rhs :
      (((acc0.getLsbD j).toNat + 2 * (acc1.getLsbD j).toNat : Int) +
        (if t.getLsbD j then (1 : Int) else 0) * (w.toInt / (2 ^ c_shift : Int))) % (4 : Int) =
      (((acc0.getLsbD j).toNat + 2 * (acc1.getLsbD j).toNat : Int) +
        (if t.getLsbD j then (1 : Int) else 0) *
          (((v &&& 1#64).toNat : Int) + (2 : Int) * (((v >>> 1) &&& 1#64).toNat : Int))) % (4 : Int) := by
    have hrem : (w.toInt / (2 ^ c_shift : Int)) -
        (((v &&& 1#64).toNat : Int) + (2 : Int) * (((v >>> 1) &&& 1#64).toNat : Int)) =
        4 * ((w.toInt / (2 ^ c_shift : Int)) / 4) := by omega
    cases t.getLsbD j <;> simp only [↓reduceIte, Bool.false_eq_true, zero_mul, one_mul]; omega
  rw [hmod_rhs]
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, hm0_bit, hm1_bit]
  have hcase : ∀ (a0 a1 tb : Bool) (c0 c1 : Nat), c0 ≤ 1 → c1 ≤ 1 →
      ((((a0 ^^ (tb && decide (c0 = 1))).toNat : Int) +
        2 * (((a1 ^^ (tb && decide (c1 = 1))) ^^ (a0 && (tb && decide (c0 = 1)))).toNat : Int)) % 4 =
       ((a0.toNat : Int) + 2 * (a1.toNat : Int) +
        (if tb = true then (1 : Int) else 0) * ((c0 : Int) + 2 * (c1 : Int))) % 4) := by
    intro a0 a1 tb c0 c1 hc0 hc1
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc0 with rfl | rfl <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc1 with rfl | rfl <;>
    cases a0 <;> cases a1 <;> cases tb <;> decide
  exact hcase (acc0.getLsbD j) (acc1.getLsbD j) (t.getLsbD j) _ _ hb0_le hb1_le

-- =====================================================================
-- Section 2: Relocatable Bit-Sliced Mod-4 `flagHashCode` (46 Instrs)
-- =====================================================================

/-- Relocatable 46-instruction RV64IM bit-sliced mod-4 `S12` coset hash `φ_m(w)`. -/
def flagHashCode : List Instruction :=
  [ -- Prologue [0..5] (6 instrs)
    .base (.ADDI .x28 .x0  (0 : BitVec 12))          -- 0:  acc0Lo = 0
  , .base (.ADDI .x29 .x0  (0 : BitVec 12))          -- 1:  acc0Hi = 0
  , .base (.ADDI .x30 .x0  (0 : BitVec 12))          -- 2:  acc1Lo = 0
  , .base (.ADDI .x31 .x0  (0 : BitVec 12))          -- 3:  acc1Hi = 0
  , .base (.SLLI .x16 .x12 (3 : BitVec 6))           -- 4:  8 * k
  , .base (.ADD  .x16 .x11 .x16)                     -- 5:  wEnd = wPtr + 8 * k
  -- Loop body Part 1 [6..19] (14 instrs)
  , .base (.LD   .x5  .x11 (0 : BitVec 12))          -- 6:  w_i
  , .base (.SRL  .x5  .x5  .x13)                     -- 7:  v = w_i >>> c_shift
  , .base (.ANDI .x6  .x5  (1 : BitVec 12))          -- 8:  v & 1
  , .base (.SUB  .x6  .x0  .x6)                      -- 9:  m0 = -(v & 1)
  , .base (.SRLI .x7  .x5  (1 : BitVec 6))           -- 10: v >>> 1
  , .base (.ANDI .x7  .x7  (1 : BitVec 12))          -- 11: (v >>> 1) & 1
  , .base (.SUB  .x7  .x0  .x7)                      -- 12: m1 = -((v >>> 1) & 1)
  , .base (.LD   .x5  .x10 (0 : BitVec 12))          -- 13: T_lo = T[i].lo
  , .base (.AND  .x17 .x5  .x6)                      -- 14: b0 = T_lo & m0
  , .base (.AND  .x5  .x5  .x7)                      -- 15: b1 = T_lo & m1
  , .base (.XOR  .x30 .x30 .x5)                      -- 16: acc1Lo ^= b1
  , .base (.AND  .x5  .x28 .x17)                     -- 17: carry = acc0Lo & b0
  , .base (.XOR  .x30 .x30 .x5)                      -- 18: acc1Lo ^= carry
  , .base (.XOR  .x28 .x28 .x17)                     -- 19: acc0Lo ^= b0
  -- Loop body Part 2 [20..29] (10 instrs)
  , .base (.LD   .x5  .x10 (BitVec.ofNat 12 8))      -- 20: T_hi = T[i].hi
  , .base (.AND  .x17 .x5  .x6)                      -- 21: b0 = T_hi & m0
  , .base (.AND  .x5  .x5  .x7)                      -- 22: b1 = T_hi & m1
  , .base (.XOR  .x31 .x31 .x5)                      -- 23: acc1Hi ^= b1
  , .base (.AND  .x5  .x29 .x17)                     -- 24: carry = acc0Hi & b0
  , .base (.XOR  .x31 .x31 .x5)                      -- 25: acc1Hi ^= carry
  , .base (.XOR  .x29 .x29 .x17)                     -- 26: acc0Hi ^= b0
  , .base (.ADDI .x10 .x10 (BitVec.ofNat 12 16))     -- 27: tCur += 16
  , .base (.ADDI .x11 .x11 (BitVec.ofNat 12 8))      -- 28: wCur += 8
  , .base (.BNE  .x11 .x16 (relBranchOff 29 6))      -- 29: if wCur != wEnd goto 6
  -- Epilogue [30..45] (16 instrs)
  , .base (.ADDI .x5  .x0  (1 : BitVec 12))          -- 30: 1
  , .base (.SLL  .x5  .x5  .x14)                     -- 31: 1 << loBits
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))   -- 32: loMask = (1 << loBits) - 1
  , .base (.AND  .x10 .x28 .x5)                      -- 33: lo_part = acc0Lo & loMask
  , .base (.BGEU .x15 .x12 (relBranchOff 34 45))     -- 34: if hiStart >= k goto ret (45)
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 64))     -- 35: 64
  , .base (.BLTU .x15 .x5  (relBranchOff 36 39))     -- 36: if hiStart < 64 goto 39
  , .base (.ADDI .x6  .x31 (0 : BitVec 12))          -- 37: hiStart == 64: hi_part = acc1Hi
  , .base (.JAL  .x0  (relJalOff 38 43))             -- 38: goto 43
  , .base (.SRL  .x6  .x30 .x15)                     -- 39: acc1Lo >>> hiStart
  , .base (.SUB  .x5  .x5  .x15)                     -- 40: 64 - hiStart
  , .base (.SLL  .x7  .x31 .x5)                      -- 41: acc1Hi <<< (64 - hiStart)
  , .base (.OR   .x6  .x6  .x7)                      -- 42: hi_part
  , .base (.SLL  .x6  .x6  .x14)                     -- 43: hi_part <<< loBits
  , .base (.OR   .x10 .x10 .x6)                      -- 44: φ_m(w) = lo_part | (hi_part <<< loBits)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 45: ret
  ]

theorem flagHashCode_length : flagHashCode.length = 46 := rfl

theorem flagHashCode_encodable : flagHashCode.all isEncodable = true := by
  simp only [flagHashCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Helper 1: `flagHashCode` loop Part 1 `[6..19]` (14 steps). -/
private theorem flagHash_step_lo {regions : MemoryRegions} {image : Image}
    {base tPtr wPtr k i c_shift : Nat} {s : State}
    (hslice : SliceAt image base flagHashCode)
    (hT : BufOk regions image tPtr (2 * k) false)
    (hW : BufOk regions image wPtr k false)
    (hi : i < k) (hc : c_shift < 62)
    (hpc : s.pc = pcAt (base + 6))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * i))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * i))
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 c_shift) :
    let w := rdW s (wPtr + 8 * i)
    let v := w >>> c_shift
    let m0 := 0#64 - (v &&& 1#64)
    let m1 := 0#64 - ((v >>> 1) &&& 1#64)
    let tLo := rdW s (tPtr + 16 * i)
    let b0 := tLo &&& m0
    let b1 := tLo &&& m1
    ∃ s' : State, GuardedRuns regions image s s' 14 14 ∧
      s'.pc = pcAt (base + 20) ∧ s'.mem = s.mem ∧
      s'.getReg .x6 = m0 ∧ s'.getReg .x7 = m1 ∧
      s'.getReg .x28 = s.getReg .x28 ^^^ b0 ∧
      s'.getReg .x30 = (s.getReg .x30 ^^^ b1) ^^^ (s.getReg .x28 &&& b0) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x30 →
        s'.getReg r = s.getReg r) := by
  have hwAddr : s.getReg .x11 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (wPtr + 8 * i) := by
    rw [sext12_zero, BitVec.add_zero, hx11]
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc) hpc hW hi hwAddr (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc1) hpc1 (by decide)
  have hx5_2eq : s2.getReg .x5 = rdW s (wPtr + 8 * i) >>> c_shift := by
    rw [hx5_2, hx5_1, hr1 .x13 (by decide), hx13, bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx7_6, hr6⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by decide) hpc6) hpc6 (by decide)
  have r17 := (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7
  have hm7s : s7.mem = s.mem := hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))
  have hoth7 : ∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → s7.getReg r = s.getReg r := fun r hr =>
    (hr7 r hr.2.2).trans ((hr6 r hr.2.2).trans ((hr5 r hr.2.2).trans
      ((hr4 r hr.2.1).trans ((hr3 r hr.2.1).trans ((hr2 r hr.1).trans (hr1 r hr.1))))))
  have hm0_7 : s7.getReg .x6 = 0#64 - ((rdW s (wPtr + 8 * i) >>> c_shift) &&& 1#64) := by
    rw [hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide), hx6_4, getReg_x0,
        hx6_3, hx5_2eq, sext12_one]
  have hm1_7 : s7.getReg .x7 = 0#64 - (((rdW s (wPtr + 8 * i) >>> c_shift) >>> 1) &&& 1#64) := by
    rw [hx7_7, getReg_x0, hx7_6, hx7_5, hr4 .x5 (by decide), hr3 .x5 (by decide), hx5_2eq,
        show (1 : BitVec 6).toNat = 1 from rfl, sext12_one]
  have htAddr : s7.getReg .x10 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (tPtr + 8 * (2 * i)) := by
    rw [sext12_zero, BitVec.add_zero, hoth7 .x10 (by decide), hx10, show tPtr + 16 * i = tPtr + 8 * (2 * i) by omega]
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by decide) hpc7)
      hpc7 hT (by omega : 2 * i < 2 * k) htAddr (by decide)
  have hx5_8eq : s8.getReg .x5 = rdW s (tPtr + 16 * i) := by
    rw [hx5_8, show tPtr + 8 * (2 * i) = tPtr + 16 * i by omega]
    unfold rdW MachineState.getMem; rw [hm7s]
  obtain ⟨s9, r9, hpc9, hm9, hx17_9, hr9⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx5_10, hr10⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx30_11, hr11⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx5_12, hr12⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx30_13, hr13⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx28_14, hr14⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc13) hpc13 (by decide)
  have r814 := (((((r8.thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14
  have hoth814 : ∀ r, r ≠ .x5 ∧ r ≠ .x17 ∧ r ≠ .x28 ∧ r ≠ .x30 → s14.getReg r = s7.getReg r := fun r hr =>
    (hr14 r hr.2.2.1).trans ((hr13 r hr.2.2.2).trans ((hr12 r hr.1).trans
      ((hr11 r hr.2.2.2).trans ((hr10 r hr.1).trans ((hr9 r hr.2.1).trans (hr8 r hr.1))))))
  have hb0_9 : s9.getReg .x17 = rdW s (tPtr + 16 * i) &&& (0#64 - ((rdW s (wPtr + 8 * i) >>> c_shift) &&& 1#64)) := by
    rw [hx17_9, hx5_8eq, hr8 .x6 (by decide), hm0_7]
  have hb1_10 : s10.getReg .x5 = rdW s (tPtr + 16 * i) &&& (0#64 - (((rdW s (wPtr + 8 * i) >>> c_shift) >>> 1) &&& 1#64)) := by
    rw [hx5_10, hr9 .x5 (by decide), hx5_8eq, hr9 .x7 (by decide), hr8 .x7 (by decide), hm1_7]
  refine ⟨s14, r17.thenDo r814, hpc14,
    hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9.trans (hm8.trans hm7s)))))),
    (hoth814 .x6 (by decide)).trans hm0_7, (hoth814 .x7 (by decide)).trans hm1_7, ?_, ?_,
    fun r hr => (hoth814 r ⟨hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩).trans (hoth7 r ⟨hr.1, hr.2.1, hr.2.2.1⟩)⟩
  · rw [hx28_14, hr13 .x28 (by decide), hr12 .x28 (by decide), hr11 .x28 (by decide),
        hr10 .x28 (by decide), hr9 .x28 (by decide), hr8 .x28 (by decide), hoth7 .x28 (by decide),
        hr13 .x17 (by decide), hr12 .x17 (by decide), hr11 .x17 (by decide), hr10 .x17 (by decide), hb0_9]
  · rw [hr14 .x30 (by decide), hx30_13, hr12 .x30 (by decide), hx30_11,
        hr10 .x30 (by decide), hr9 .x30 (by decide), hr8 .x30 (by decide), hoth7 .x30 (by decide),
        hb1_10, hx5_12, hr11 .x28 (by decide), hr10 .x28 (by decide), hr9 .x28 (by decide),
        hr8 .x28 (by decide), hoth7 .x28 (by decide), hr11 .x17 (by decide), hr10 .x17 (by decide), hb0_9]

/-- Helper 2: `flagHashCode` loop Part 2 `[20..29]` (10 steps). -/
private theorem flagHash_step_hi {regions : MemoryRegions} {image : Image}
    {base tPtr wPtr k i : Nat} {m0 m1 : BitVec 64} {s : State}
    (hslice : SliceAt image base flagHashCode)
    (hT : BufOk regions image tPtr (2 * k) false)
    (hwEnd : wPtr + 8 * k < 2 ^ 64) (hi : i < k)
    (hpc : s.pc = pcAt (base + 20))
    (hx6 : s.getReg .x6 = m0) (hx7 : s.getReg .x7 = m1)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * i))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * i))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (wPtr + 8 * k)) :
    let tHi := rdW s (tPtr + 16 * i + 8)
    let b0 := tHi &&& m0
    let b1 := tHi &&& m1
    ∃ s' : State, GuardedRuns regions image s s' 10 10 ∧
      s'.pc = (if i + 1 < k then pcAt (base + 6) else pcAt (base + 30)) ∧
      s'.mem = s.mem ∧
      s'.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * (i + 1)) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * (i + 1)) ∧
      s'.getReg .x29 = s.getReg .x29 ^^^ b0 ∧
      s'.getReg .x31 = (s.getReg .x31 ^^^ b1) ^^^ (s.getReg .x29 &&& b0) ∧
      (∀ r, r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x17 ∧ r ≠ .x29 ∧ r ≠ .x31 →
        s'.getReg r = s.getReg r) := by
  have htAddr : s.getReg .x10 + signExtend12 (BitVec.ofNat 12 8) = BitVec.ofNat 64 (tPtr + 8 * (2 * i + 1)) := by
    rw [hx10, bv64_add_sext12_nat (by decide), show tPtr + 16 * i + 8 = tPtr + 8 * (2 * i + 1) by omega]
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 20) (by decide) hpc)
      hpc hT (by omega : 2 * i + 1 < 2 * k) htAddr (by decide)
  have hx5_1eq : s1.getReg .x5 = rdW s (tPtr + 16 * i + 8) := by
    rw [hx5_1, show tPtr + 8 * (2 * i + 1) = tPtr + 16 * i + 8 by omega]
  obtain ⟨s2, r2, hpc2, hm2, hx17_2, hr2⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 21) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 22) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 23) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx5_5, hr5⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 24) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx31_6, hr6⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 25) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx29_7, hr7⟩ :=
    step_xor_ex (regions := regions) (fetch_of_slice hslice (k := 26) (by decide) hpc6) hpc6 (by decide)
  have hoth7 : ∀ r, r ≠ .x5 ∧ r ≠ .x17 ∧ r ≠ .x29 ∧ r ≠ .x31 → s7.getReg r = s.getReg r := fun r hr =>
    (hr7 r hr.2.2.1).trans ((hr6 r hr.2.2.2).trans ((hr5 r hr.1).trans
      ((hr4 r hr.2.2.2).trans ((hr3 r hr.1).trans ((hr2 r hr.2.1).trans (hr1 r hr.1))))))
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 27) (by decide) hpc7) hpc7 (by decide)
      ((hoth7 .x10 (by decide)).trans hx10) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx11_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 28) (by decide) hpc8) hpc8 (by decide)
      ((hr8 .x11 (by decide)).trans ((hoth7 .x11 (by decide)).trans hx11)) (by decide)
  have r19 := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hm9s : s9.mem = s.mem :=
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * (i + 1)) := by
    rw [hr9 .x10 (by decide), hx10_8, show tPtr + 16 * i + 16 = tPtr + 16 * (i + 1) by omega]
  have hx11_9eq : s9.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * (i + 1)) := by
    rw [hx11_9, show wPtr + 8 * i + 8 = wPtr + 8 * (i + 1) by omega]
  have hx16_9 : s9.getReg .x16 = BitVec.ofNat 64 (wPtr + 8 * k) :=
    (hr9 .x16 (by decide)).trans ((hr8 .x16 (by decide)).trans ((hoth7 .x16 (by decide)).trans hx16))
  have hb0_2 : s2.getReg .x17 = rdW s (tPtr + 16 * i + 8) &&& m0 := by
    rw [hx17_2, hx5_1eq, hr1 .x6 (by decide), hx6]
  have hb1_3 : s3.getReg .x5 = rdW s (tPtr + 16 * i + 8) &&& m1 := by
    rw [hx5_3, hr2 .x5 (by decide), hx5_1eq, hr2 .x7 (by decide), hr1 .x7 (by decide), hx7]
  have hx29_9 : s9.getReg .x29 = s.getReg .x29 ^^^ (rdW s (tPtr + 16 * i + 8) &&& m0) := by
    rw [hr9 .x29 (by decide), hr8 .x29 (by decide), hx29_7, hr6 .x29 (by decide), hr5 .x29 (by decide),
        hr4 .x29 (by decide), hr3 .x29 (by decide), hr2 .x29 (by decide), hr1 .x29 (by decide),
        hr6 .x17 (by decide), hr5 .x17 (by decide), hr4 .x17 (by decide), hr3 .x17 (by decide), hb0_2]
  have hx31_9 : s9.getReg .x31 =
      (s.getReg .x31 ^^^ (rdW s (tPtr + 16 * i + 8) &&& m1)) ^^^
      (s.getReg .x29 &&& (rdW s (tPtr + 16 * i + 8) &&& m0)) := by
    rw [hr9 .x31 (by decide), hr8 .x31 (by decide), hr7 .x31 (by decide), hx31_6, hr5 .x31 (by decide),
        hx31_4, hr3 .x31 (by decide), hr2 .x31 (by decide), hr1 .x31 (by decide), hb1_3, hx5_5,
        hr4 .x29 (by decide), hr3 .x29 (by decide), hr2 .x29 (by decide), hr1 .x29 (by decide),
        hr4 .x17 (by decide), hr3 .x17 (by decide), hb0_2]
  have hoth9 : ∀ r, r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x17 ∧ r ≠ .x29 ∧ r ≠ .x31 →
      s9.getReg r = s.getReg r := fun r hr =>
    (hr9 r hr.2.2.1).trans ((hr8 r hr.2.1).trans (hoth7 r ⟨hr.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2⟩))
  by_cases hnext : i + 1 < k
  · have hne : s9.getReg .x11 ≠ s9.getReg .x16 := by
      rw [hx11_9eq, hx16_9]; intro he; have := congrArg BitVec.toNat he
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc9)
        hpc9 hne (pcAt_br base (by omega) (by decide) (by decide))
    refine ⟨sf, r19.thenDo rf, by simp only [hnext, ↓reduceIte]; exact hpcf, hmf.trans hm9s,
      (hrf .x10).trans hx10_9, (hrf .x11).trans hx11_9eq, (hrf .x29).trans hx29_9,
      (hrf .x31).trans hx31_9, fun r hr => (hrf r).trans (hoth9 r hr)⟩
  · have heq : s9.getReg .x11 = s9.getReg .x16 := by
      rw [hx11_9eq, hx16_9, show i + 1 = k by omega]
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslice (k := 29) (by decide) hpc9) hpc9 heq
    refine ⟨sf, r19.thenDo rf, by simp only [hnext, ↓reduceIte]; exact hpcf, hmf.trans hm9s,
      (hrf .x10).trans hx10_9, (hrf .x11).trans hx11_9eq, (hrf .x29).trans hx29_9,
      (hrf .x31).trans hx31_9, fun r hr => (hrf r).trans (hoth9 r hr)⟩

/-- Helper 3: `flagHashCode` epilogue `[30..45]` (`≤ 16` steps) packs `(acc0Lo, acc1Lo, acc1Hi)`
into `mkBv64` bit-for-bit! -/
private theorem flagHash_epilogue {regions : MemoryRegions} {image : Image}
    {base k loBits hiStart ret : Nat} {u : Nat → Int} {s : State}
    (hslice : SliceAt image base flagHashCode)
    (hk65 : k ≤ 65) (hlo : loBits < 64) (_hlo_le : loBits ≤ k)
    (hhi1 : 1 ≤ hiStart) (hhi_le : hiStart ≤ k) (_ham : loBits + (k - hiStart) ≤ 64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt (base + 30)) (hra : s.getReg .x1 = pcAt ret)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 loBits)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 hiStart)
    (hacc0 : ∀ j, j < 64 → (s.getReg .x28).getLsbD j = decide (u j % 2 = 1))
    (hacc1Lo : ∀ j, j < 64 →
      (s.getReg .x30).getLsbD j = (if j < k then decide ((u j / 2) % 2 = 1) else false))
    (hacc1Hi : ∀ j, j < 64 →
      (s.getReg .x31).getLsbD j = (if 64 + j < k then decide ((u (64 + j) / 2) % 2 = 1) else false)) :
    ∃ sf : State, GuardedRunsLe regions image s sf 16 16 ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      sf.getReg .x10 = mkBv64 (fun b =>
        if b < loBits then decide (u b % 2 = 1)
        else if b < loBits + (k - hiStart) then decide ((u (hiStart + (b - loBits)) / 2) % 2 = 1)
        else false) := by
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 30) (by decide) hpc) hpc (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 31) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 32) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx10_4, hr4⟩ :=
    step_and_ex (regions := regions) (fetch_of_slice hslice (k := 33) (by decide) hpc3) hpc3 (by decide)
  have r04 := ((r1.thenDo r2).thenDo r3).thenDo r4
  have hm4s : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hoth4 : ∀ r, r ≠ .x5 ∧ r ≠ .x10 → s4.getReg r = s.getReg r := fun r hr =>
    (hr4 r hr.2).trans ((hr3 r hr.1).trans ((hr2 r hr.1).trans (hr1 r hr.1)))
  have hloMask_bit : ∀ b, b < 64 → (s3.getReg .x5).getLsbD b = decide (b < loBits) := by
    intro b hb
    have hpow : (s2.getReg .x5).toNat = 2 ^ loBits := by
      rw [hx5_2, hx5_1, sext12_one, hr1 .x14 (by decide), hx14, bv64_toNat_eq (by omega),
          Nat.mod_eq_of_lt hlo, BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl,
          Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hlo)]
    have hs2eq : s2.getReg .x5 = BitVec.ofNat 64 (2 ^ loBits) :=
      BitVec.eq_of_toNat_eq (by rw [hpow, bv64_toNat_eq (Nat.pow_lt_pow_right (by decide) hlo)])
    have hs3eq : s3.getReg .x5 = BitVec.ofNat 64 (2 ^ loBits - 1) := by
      rw [hx5_3, hs2eq, bv64_sub_one (by positivity) (Nat.pow_lt_pow_right (by decide) hlo)]
    rw [hs3eq, BitVec.getLsbD_ofNat, decide_eq_true hb, Bool.true_and, Nat.testBit_two_pow_sub_one]
  have hloPart_bit : ∀ b, b < 64 → (s4.getReg .x10).getLsbD b =
      if b < loBits then decide (u b % 2 = 1) else false := by
    intro b hb
    rw [hx10_4, BitVec.getLsbD_and, hr3 .x28 (by decide), hr2 .x28 (by decide),
        hr1 .x28 (by decide), hacc0 b hb, hloMask_bit b hb]
    by_cases hbl : b < loBits
    · simp only [hbl, decide_true, Bool.and_true, ↓reduceIte]
    · simp only [hbl, decide_false, Bool.and_false, ↓reduceIte]
  by_cases hEq : hiStart = k
  · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
      step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpc4) hpc4
        (by rw [hoth4 .x15 (by decide), hx15, hoth4 .x12 (by decide), hx12,
                bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        (pcAt_br base (by omega) (by decide) (by decide))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc5) hpc5
        ((hr5 .x1).trans ((hoth4 .x1 (by decide)).trans hra)) hret
    refine ⟨sf, (GuardedRunsLe.of_exact ((r04.thenDo r5).thenDo rf)).mono (by decide) (by decide),
      hpcf, hmf.trans (hm5.trans hm4s), fun r hr => by
        have hne := isBabaiSaved_ne_flagTemps hr
        exact (hrf r).trans ((hr5 r).trans (hoth4 r ⟨hne.1, hne.2.2.2.1⟩)), ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [hrf .x10, hr5 .x10, hloPart_bit b hb, mkBv64_getLsbD _ hb]
    by_cases hbl : b < loBits
    · simp only [hbl, ↓reduceIte]
    · simp only [hbl, ↓reduceIte, show ¬(b < loBits + (k - hiStart)) by omega]
  · obtain ⟨s5, r5, hpc5, hm5, hr5⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 34) (by decide) hpc4) hpc4
        (by rw [hoth4 .x15 (by decide), hx15, hoth4 .x12 (by decide), hx12,
                bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
    obtain ⟨s6, r6, hpc6, hm6, hx5_6, hr6⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc5) hpc5 (by decide)
    have hx5_6eq : s6.getReg .x5 = BitVec.ofNat 64 64 := by rw [hx5_6, sext12_ofNat (by decide)]
    have hhi_extract : ∃ s7 : State, GuardedRunsLe regions image s6 s7 5 5 ∧
        s7.pc = pcAt (base + 43) ∧ s7.mem = s6.mem ∧
        (∀ b, b < 64 → (s7.getReg .x6).getLsbD b =
          if b < k - hiStart then decide ((u (hiStart + b) / 2) % 2 = 1) else false) ∧
        (∀ r, r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 → s7.getReg r = s6.getReg r) := by
      by_cases h64 : hiStart < 64
      · obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_bltu_taken_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc6) hpc6
            (by rw [hr6 .x15 (by decide), hr5 .x15, hoth4 .x15 (by decide), hx15, hx5_6eq,
                    bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact h64)
            (pcAt_br base (by omega) (by decide) (by decide))
        obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
          step_srl_ex (regions := regions) (fetch_of_slice hslice (k := 39) (by decide) hpct1) hpct1 (by decide)
        obtain ⟨t3, rt3, hpct3, hmt3, hx5_3, hrt3⟩ :=
          step_sub_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpct2) hpct2 (by decide)
        obtain ⟨t4, rt4, hpct4, hmt4, hx7_4, hrt4⟩ :=
          step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpct3) hpct3 (by decide)
        obtain ⟨t5, rt5, hpct5, hmt5, hx6_5, hrt5⟩ :=
          step_or_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpct4) hpct4 (by decide)
        have hx5_3eq : t3.getReg .x5 = BitVec.ofNat 64 (64 - hiStart) := by
          rw [hx5_3, hrt2 .x5 (by decide), hrt1 .x5, hx5_6eq,
              hrt2 .x15 (by decide), hrt1 .x15, hr6 .x15 (by decide), hr5 .x15, hoth4 .x15 (by decide), hx15]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
          omega
        refine ⟨t5, GuardedRunsLe.of_exact ((((rt1.thenDo rt2).thenDo rt3).thenDo rt4).thenDo rt5),
          hpct5, hmt5.trans (hmt4.trans (hmt3.trans (hmt2.trans hmt1))), ?_,
          fun r hr => (hrt5 r hr.2.1).trans ((hrt4 r hr.2.2).trans ((hrt3 r hr.1).trans
            ((hrt2 r hr.2.1).trans (hrt1 r))))⟩
        intro b hb
        rw [hx6_5, BitVec.getLsbD_or, hrt4 .x6 (by decide), hrt3 .x6 (by decide), hx6_2,
            hrt1 .x30, hr6 .x30 (by decide), hr5 .x30, hoth4 .x30 (by decide),
            hrt1 .x15, hr6 .x15 (by decide), hr5 .x15, hoth4 .x15 (by decide), hx15,
            bv64_toNat_eq (by omega), Nat.mod_eq_of_lt h64,
            hx7_4, hrt3 .x31 (by decide), hrt2 .x31 (by decide), hrt1 .x31,
            hr6 .x31 (by decide), hr5 .x31, hoth4 .x31 (by decide), hx5_3eq,
            bv64_toNat_eq (by omega), Nat.mod_eq_of_lt (by omega : 64 - hiStart < 64),
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft]
        by_cases hsum64 : hiStart + b < 64
        · have hb_lt : b < 64 - hiStart := by omega
          simp only [hb, hb_lt, decide_true, Bool.not_true, Bool.false_and, Bool.true_and, Bool.or_false]
          rw [hacc1Lo (hiStart + b) hsum64]
          by_cases hbk : b < k - hiStart
          · simp only [hbk, show hiStart + b < k by omega, ↓reduceIte]
          · simp only [hbk, show ¬(hiStart + b < k) by omega, ↓reduceIte]
        · have hnotlt : ¬(b < 64 - hiStart) := by omega
          have hlo0 : (s.getReg .x30).getLsbD (hiStart + b) = false :=
            BitVec.getLsbD_of_ge _ _ (by omega)
          rw [hlo0, Bool.false_or]
          simp only [hb, hnotlt, decide_true, decide_false, Bool.not_false, Bool.true_and]
          rw [hacc1Hi (b - (64 - hiStart)) (by omega),
              show 64 + (b - (64 - hiStart)) = hiStart + b by omega]
          by_cases hbk : b < k - hiStart
          · simp only [hbk, show hiStart + b < k by omega, ↓reduceIte]
          · simp only [hbk, show ¬(hiStart + b < k) by omega, ↓reduceIte]
      · have hhi64 : hiStart = 64 := by omega
        have hk65eq : k = 65 := by omega
        obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
          step_bltu_nt_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc6) hpc6
            (by rw [hr6 .x15 (by decide), hr5 .x15, hoth4 .x15 (by decide), hx15, hx5_6eq,
                    bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
        obtain ⟨t2, rt2, hpct2, hmt2, hx6_2, hrt2⟩ :=
          step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 37) (by decide) hpct1) hpct1 (by decide)
        obtain ⟨t3, rt3, hpct3, hmt3, hrt3⟩ :=
          step_j_ex (regions := regions) (fetch_of_slice hslice (k := 38) (by decide) hpct2) hpct2
            (pcAt_jl base (by omega) (by decide) (by decide))
        refine ⟨t3, (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3)).mono (by decide) (by decide),
          hpct3, hmt3.trans (hmt2.trans hmt1), ?_,
          fun r hr => (hrt3 r).trans ((hrt2 r hr.2.1).trans (hrt1 r))⟩
        intro b hb
        rw [hrt3 .x6, hx6_2, hrt1 .x31, hr6 .x31 (by decide), hr5 .x31, hoth4 .x31 (by decide),
            hacc1Hi b hb, hhi64, hk65eq]
        by_cases hb0 : b < 65 - 64
        · simp only [hb0, show 64 + b < 65 by omega, ↓reduceIte]
        · simp only [hb0, show ¬(64 + b < 65) by omega, ↓reduceIte]
    obtain ⟨s7, r7, hpc7, hm7, hhiBit, hoth7⟩ := hhi_extract
    obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ :=
      step_sll_ex (regions := regions) (fetch_of_slice hslice (k := 43) (by decide) hpc7) hpc7 (by decide)
    obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ :=
      step_or_ex (regions := regions) (fetch_of_slice hslice (k := 44) (by decide) hpc8) hpc8 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 45) (by decide) hpc9) hpc9
        ((hr9 .x1 (by decide)).trans ((hr8 .x1 (by decide)).trans ((hoth7 .x1 (by decide)).trans
          ((hr6 .x1 (by decide)).trans ((hr5 .x1).trans ((hoth4 .x1 (by decide)).trans hra)))))) hret
    refine ⟨sf, ((((GuardedRunsLe.of_exact ((r04.thenDo r5).thenDo r6)).thenDo r7).thenDo
        (GuardedRunsLe.of_exact ((r8.thenDo r9).thenDo rf)))).mono (by decide) (by decide),
      hpcf, hmf.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hm4s))))),
      fun r hr => by
        have hne := isBabaiSaved_ne_flagTemps hr
        exact (hrf r).trans ((hr9 r hne.2.2.2.1).trans ((hr8 r hne.2.1).trans
          ((hoth7 r ⟨hne.1, hne.2.1, hne.2.2.1⟩).trans ((hr6 r hne.1).trans
            ((hr5 r).trans (hoth4 r ⟨hne.1, hne.2.2.2.1⟩)))))), ?_⟩
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    rw [hrf .x10, hx10_9, BitVec.getLsbD_or, hr8 .x10 (by decide), hoth7 .x10 (by decide),
        hr6 .x10 (by decide), hr5 .x10, hloPart_bit b hb,
        hx6_8, hoth7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14, hoth4 .x14 (by decide), hx14,
        bv64_toNat_eq (by omega), Nat.mod_eq_of_lt hlo, BitVec.getLsbD_shiftLeft, mkBv64_getLsbD _ hb]
    by_cases hbl : b < loBits
    · simp only [hbl, decide_true, Bool.not_true, Bool.and_false, Bool.false_and, Bool.or_false, ↓reduceIte]
    · simp only [hbl, hb, decide_true, decide_false, Bool.not_false, Bool.true_and, Bool.false_or, ↓reduceIte]
      rw [hhiBit (b - loBits) (by omega)]
      by_cases hbh : b < loBits + (k - hiStart)
      · simp only [hbh, show b - loBits < k - hiStart by omega, ↓reduceIte]
      · simp only [hbh, show ¬(b - loBits < k - hiStart) by omega, ↓reduceIte]

/-- **Exact Specification of `flagHashCode` (`S12` Bit-Sliced Mod-4 Coset Hash):**
Runs in `≤ 24 * k + 22` steps and cycles, writes NO memory (`sf.mem = s.mem`), preserves
`IsBabaiSaved`, and returns `a0 = flagPhiBits k T (readIntVec s wPtr k) c_shift loBits hiStart`
bit-for-bit! -/
theorem flagHash_spec {regions : MemoryRegions} {image : Image}
    {base tPtr wPtr k c_shift loBits hiStart ret : Nat} {T : Nat → Nat} {s : State}
    (hslice : SliceAt image base flagHashCode)
    (hT : BufOk regions image tPtr (2 * k) false)
    (hW : BufOk regions image wPtr k false)
    (hwEnd : wPtr + 8 * k < 2 ^ 64)
    (hk1 : 1 ≤ k) (hk65 : k ≤ 65) (hc : c_shift < 62)
    (hlo : loBits < 64) (hlo_le : loBits ≤ k)
    (hhi1 : 1 ≤ hiStart) (hhi_le : hiStart ≤ k) (ham : loBits + (k - hiStart) ≤ 64)
    (hT_lt : ∀ i, i < k → T i < 2 ^ k)
    (hT_mem : ∀ i, i < k → pairVal (rdW s (tPtr + 16 * i)) (rdW s (tPtr + 16 * i + 8)) = T i)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 tPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 wPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 c_shift)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 loBits)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 hiStart) :
    ∃ sf : State, GuardedRunsLe regions image s sf (24 * k + 22) (24 * k + 22) ∧
      sf.pc = pcAt ret ∧ sf.mem = s.mem ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) ∧
      sf.getReg .x10 = flagPhiBits k T (readIntVec s wPtr k) c_shift loBits hiStart := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx28_1, hr1⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx29_2, hr2⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx30_3, hr3⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx31_4, hr4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx16_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx16_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  have r06 := ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  have hm6s : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hoth6 : ∀ r, r ≠ .x16 ∧ r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 → s6.getReg r = s.getReg r := fun r hr =>
    (hr6 r hr.1).trans ((hr5 r hr.1).trans ((hr4 r hr.2.2.2.2).trans
      ((hr3 r hr.2.2.2.1).trans ((hr2 r hr.2.2.1).trans (hr1 r hr.2.1)))))
  have hx16_6eq : s6.getReg .x16 = BitVec.ofNat 64 (wPtr + 8 * k) := by
    rw [hx16_6, hr5 .x11 (by decide), hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide),
        hr1 .x11 (by decide), hx11, hx16_5, hr4 .x12 (by decide), hr3 .x12 (by decide),
        hr2 .x12 (by decide), hr1 .x12 (by decide), hx12, slli3_eq_mul8 (by omega), bv64_add]
  let U : Nat → Nat → Int := fun n j =>
    ∑ i ∈ Finset.range n, (if (T i).testBit j then (1 : Int) else 0) * ((rdW s (wPtr + 8 * i)).toInt / (2 ^ c_shift : Int))
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = (if i < k then pcAt (base + 6) else pcAt (base + 30)) ∧
    st.mem = s.mem ∧
    st.getReg .x10 = BitVec.ofNat 64 (tPtr + 16 * i) ∧
    st.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * i) ∧
    st.getReg .x12 = BitVec.ofNat 64 k ∧
    st.getReg .x13 = BitVec.ofNat 64 c_shift ∧
    st.getReg .x14 = BitVec.ofNat 64 loBits ∧
    st.getReg .x15 = BitVec.ofNat 64 hiStart ∧
    st.getReg .x16 = BitVec.ofNat 64 (wPtr + 8 * k) ∧
    (∀ j, j < 64 →
      (((st.getReg .x28).getLsbD j).toNat + 2 * ((st.getReg .x30).getLsbD j).toNat : Int) % 4 = U i j % 4) ∧
    (∀ j, j < 64 →
      (((st.getReg .x29).getLsbD j).toNat + 2 * ((st.getReg .x31).getLsbD j).toNat : Int) % 4 = U i (64 + j) % 4) ∧
    (∀ r, IsBabaiSaved r → st.getReg r = s.getReg r)
  obtain ⟨sm, rm, _, hInvm⟩ :=
    GuardedRunsLe.loop_up (regions := regions) (image := image) (Inv := Inv)
      (R := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (stStep := 24) (cyStep := 24) k (fun i st hi hI => by
        rcases hI with ⟨hpci, hmi, hx10i, hx11i, hx12i, hx13i, hx14i, hx15i, hx16i, hloInv, hhiInv, hsavi⟩
        have hpc6i : st.pc = pcAt (base + 6) := by simpa only [hi, ↓reduceIte] using hpci
        obtain ⟨t1, rt1, hpct1, hmt1, hx6_1, hx7_1, hx28_1, hx30_1, hrt1⟩ :=
          flagHash_step_lo hslice hT hW hi hc hpc6i hx10i hx11i hx13i
        obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hx11_2, hx29_2, hx31_2, hrt2⟩ :=
          flagHash_step_hi hslice hT hwEnd hi hpct1 hx6_1 hx7_1
            ((hrt1 .x10 (by decide)).trans hx10i) ((hrt1 .x11 (by decide)).trans hx11i)
            ((hrt1 .x16 (by decide)).trans hx16i)
        have hmem_t1 : t1.mem = s.mem := hmt1.trans hmi
        have hTi_lo : ∀ j, j < 64 → (rdW st (tPtr + 16 * i)).getLsbD j = (T i).testBit j := fun j hj => by
          have h1 : rdW st (tPtr + 16 * i) = rdW s (tPtr + 16 * i) := by unfold rdW MachineState.getMem; rw [hmi]
          rw [h1, ← hT_mem i hi, pairVal_testBit]; simp only [hj, ↓reduceIte]
        have hTi_hi : ∀ j, j < 64 → (rdW t1 (tPtr + 16 * i + 8)).getLsbD j = (T i).testBit (64 + j) := fun j hj => by
          have h1 : rdW t1 (tPtr + 16 * i + 8) = rdW s (tPtr + 16 * i + 8) := by
            unfold rdW MachineState.getMem; rw [hmem_t1]
          rw [h1, ← hT_mem i hi, pairVal_testBit]
          simp only [show ¬(64 + j < 64) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        have hwi_eq : rdW st (wPtr + 8 * i) = rdW s (wPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmi]
        refine ⟨t2, GuardedRunsLe.of_exact (rt1.thenDo rt2), trivial, hpct2, hmt2.trans hmem_t1,
          hx10_2, hx11_2,
          (hrt2 .x12 (by decide)).trans ((hrt1 .x12 (by decide)).trans hx12i),
          (hrt2 .x13 (by decide)).trans ((hrt1 .x13 (by decide)).trans hx13i),
          (hrt2 .x14 (by decide)).trans ((hrt1 .x14 (by decide)).trans hx14i),
          (hrt2 .x15 (by decide)).trans ((hrt1 .x15 (by decide)).trans hx15i),
          (hrt2 .x16 (by decide)).trans ((hrt1 .x16 (by decide)).trans hx16i), ?_, ?_, fun r hr => ?_⟩
        · intro j hj
          rw [hrt2 .x28 (by decide), hrt2 .x30 (by decide), hx28_1, hx30_1]
          have hstep := bitslice_mod4_step (st.getReg .x28) (st.getReg .x30)
            (rdW st (tPtr + 16 * i)) (rdW st (wPtr + 8 * i)) c_shift hc j hj
          rw [hstep, Int.add_emod, hloInv j hj, hTi_lo j hj, hwi_eq, ← Int.add_emod]
          simp only [U, Finset.sum_range_succ]
        · intro j hj
          rw [hx29_2, hx31_2, hrt1 .x29 (by decide), hrt1 .x31 (by decide)]
          have hstep := bitslice_mod4_step (st.getReg .x29) (st.getReg .x31)
            (rdW t1 (tPtr + 16 * i + 8)) (rdW st (wPtr + 8 * i)) c_shift hc j hj
          rw [hstep, Int.add_emod, hhiInv j hj, hTi_hi j hj, hwi_eq, ← Int.add_emod]
          simp only [U, Finset.sum_range_succ]
        · have hne := isBabaiSaved_ne_flagTemps hr
          exact (hrt2 r ⟨hne.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1,
            hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩).trans
            ((hrt1 r ⟨hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.1,
              hne.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩).trans (hsavi r hr)))
      ⟨by simp only [show 0 < k by omega, ↓reduceIte]; exact hpc6, hm6s,
       by rw [Nat.mul_zero, Nat.add_zero]; exact (hoth6 .x10 (by decide)).trans hx10,
       by rw [Nat.mul_zero, Nat.add_zero]; exact (hoth6 .x11 (by decide)).trans hx11,
       (hoth6 .x12 (by decide)).trans hx12, (hoth6 .x13 (by decide)).trans hx13,
       (hoth6 .x14 (by decide)).trans hx14, (hoth6 .x15 (by decide)).trans hx15, hx16_6eq,
       fun j _ => by
         have h28 : s6.getReg .x28 = 0#64 := by
           rw [hr6 .x28 (by decide), hr5 .x28 (by decide), hr4 .x28 (by decide),
               hr3 .x28 (by decide), hr2 .x28 (by decide), hx28_1, sext12_zero]
         have h30 : s6.getReg .x30 = 0#64 := by
           rw [hr6 .x30 (by decide), hr5 .x30 (by decide), hr4 .x30 (by decide), hx30_3, sext12_zero]
         rw [h28, h30, BitVec.getLsbD_zero]; simp only [U, Finset.sum_range_zero]; rfl,
       fun j _ => by
         have h29 : s6.getReg .x29 = 0#64 := by
           rw [hr6 .x29 (by decide), hr5 .x29 (by decide), hr4 .x29 (by decide),
               hr3 .x29 (by decide), hx29_2, sext12_zero]
         have h31 : s6.getReg .x31 = 0#64 := by
           rw [hr6 .x31 (by decide), hr5 .x31 (by decide), hx31_4, sext12_zero]
         rw [h29, h31, BitVec.getLsbD_zero]; simp only [U, Finset.sum_range_zero]; rfl,
       fun r hr => by
         have hne := isBabaiSaved_ne_flagTemps hr
         exact hoth6 r ⟨hne.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.1,
           hne.2.2.2.2.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
           hne.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩⟩
  rcases hInvm with ⟨hpcm, hmm, _, _, hx12m, _, hx14m, hx15m, _, hloM, hhiM, hsavm⟩
  have hU_eq : ∀ j, U k j = flagMatVec k T (fun i : Fin k => readIntVec s wPtr k i / (2 ^ c_shift : Int)) j := fun j => by
    unfold U flagMatVec readIntVec
    refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ heq; exact congrArg Fin.val heq
    · intro i _; exact ⟨i.val, Finset.mem_range.mpr i.isLt, Fin.ext rfl⟩
    · intro _ _; rfl
  have hU_zero : ∀ j, k ≤ j → U k j = 0 := fun j hj => by
    unfold U
    refine Finset.sum_eq_zero fun i hi => ?_
    have hlt : T i < 2 ^ j := lt_of_lt_of_le (hT_lt i (Finset.mem_range.mp hi)) (Nat.pow_le_pow_right (by decide) hj)
    rw [Nat.testBit_lt_two_pow hlt]; simp only [Bool.false_eq_true, ↓reduceIte, zero_mul]
  have hmod4_extract : ∀ (b0 b1 : Bool) (x : Int),
      ((b0.toNat : Int) + 2 * (b1.toNat : Int)) % 4 = x % 4 →
      b0 = decide (x % 2 = 1) ∧ b1 = decide ((x / 2) % 2 = 1) := by
    intro b0 b1 x h
    have hx_mod := Int.emod_nonneg x (by decide : (4 : Int) ≠ 0)
    have hx_lt := Int.emod_lt_of_pos x (by decide : (0 : Int) < 4)
    have hx2 : x % 2 = (x % 4) % 2 := by omega
    have hxd2 : (x / 2) % 2 = (x % 4) / 2 := by omega
    rw [hx2, hxd2, ← h]
    cases b0 <;> cases b1 <;> decide
  have hpc30 : sm.pc = pcAt (base + 30) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
  obtain ⟨sf, rf, hpcf, hmf, hsavf, hx10f⟩ :=
    flagHash_epilogue (u := fun j => flagMatVec k T (fun i : Fin k => readIntVec s wPtr k i / (2 ^ c_shift : Int)) j)
      hslice hk65 hlo hlo_le hhi1 hhi_le ham hret hpc30
      ((hsavm .x1 (by decide)).trans hra) hx12m hx14m hx15m
      (fun j hj => (hmod4_extract _ _ _ ((hloM j hj).trans (by rw [hU_eq j]))).1)
      (fun j hj => by
        have h1 := (hmod4_extract _ _ _ ((hloM j hj).trans (by rw [hU_eq j]))).2
        by_cases hjk : j < k
        · simp only [hjk, ↓reduceIte]; exact h1
        · simp only [hjk, ↓reduceIte]
          rw [h1, ← hU_eq j, hU_zero j (by omega)]; rfl)
      (fun j hj => by
        have h1 := (hmod4_extract _ _ _ ((hhiM j hj).trans (by rw [hU_eq (64 + j)]))).2
        by_cases hjk : 64 + j < k
        · simp only [hjk, ↓reduceIte]; exact h1
        · simp only [hjk, ↓reduceIte]
          rw [h1, ← hU_eq (64 + j), hU_zero (64 + j) (by omega)]; rfl)
  refine ⟨sf, (((GuardedRunsLe.of_exact r06).thenDo rm).thenDo rf).mono (by omega) (by omega),
    hpcf, hmf.trans hmm, fun r hr => (hsavf r hr).trans (hsavm r hr), hx10f⟩

end Submission.Tower
