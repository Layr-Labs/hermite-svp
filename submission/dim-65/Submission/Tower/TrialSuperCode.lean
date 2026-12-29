import Submission.Tower.TrialScaleCode

/-!
# Relocatable Step-1 Superlattice Last-Row Injector (`TrialSuperCode`)

93-instruction relocatable RV64IM routine `injectSuperRowLastCode myBase scalePB0Base`
(`≤ 450,000` cyc for `1 ≤ m, k ≤ 65`, zero stack, preserves ALL `IsBabaiSaved` registers):
- Overwrites ONLY row `m - 1` of `OFF_PB0` with the exact low-256-bit superlattice generator row:
  `OFF_PB0[m - 1][c] := (OFF_B_ORIG[m - 1][c] + ∑_{j=0}^{m-2} OFF_B_ORIG[j][c] * ψ[j]) mod 2^256`
  for all `c < k` (leaving rows `0 .. m - 2` of `OFF_PB0` untouched at `p · B_act[r][c]`).
- Rewrites `OFF_PSI_ARR[0..m-1]` to `e_{m-1}` (`0` for `j < m - 1`, `1` for `j = m - 1`, 4 words each),
  so `Step1Trial`'s `PsiInv` tracks `U[r, m - 1] mod p` directly (`p ∣ U[r, m - 1] ↔ row r ∈ p · L'`)!
- Uses ONLY `[sb + 0x100, sb + 0x960)`, `OFF_PB0[m-1]`, and `OFF_PSI_ARR[0..m-1]` — strictly inside
  `Step1Written` and disjoint from `OFF_B_ORIG`, `OFF_PB0[0..m-2]`, `OFF_P_LIMBS`, `OFF_T_SQ`,
  `OFF_QCNT256`, `OFF_LEVEL_DESC`, Region C, and `.rodata`!

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Babai

def SUPER_SAVE_OFF : Nat := 0x100
def SUPER_TMP_OFF  : Nat := 0x140

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi


private theorem bv64_add_sext12_zero (n : Nat) :
    BitVec.ofNat 64 n + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 n := by
  rw [show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero]

private theorem bv64_add_neg1 {n : Nat} (hn : 1 ≤ n) (hlt : n < 2 ^ 64) :
    BitVec.ofNat 64 n + signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (n - 1) := by
  have h1 : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.ofNat 64 (2 ^ 64 - 1) := by decide
  rw [h1, bv64_add]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]
  rw [show n + (2 ^ 64 - 1) = (n - 1) + 2 ^ 64 by omega, Nat.add_mod_right]

private theorem bv64_shl_nat (n s : Nat) (_hs : s < 64) :
    BitVec.ofNat 64 n <<< s = BitVec.ofNat 64 (n * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.mod_mul_mod]

private theorem bv64_mul_nat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem memOnlyIn_to_memExcept {s s' : State} {lo hi : Nat} {P : Nat → Prop}
    (h : MemOnlyIn s s' lo hi) (hsub : ∀ a, lo ≤ a → a < hi → P a) :
    MemExcept s s' P := fun a ha hnot =>
  h a ha (if h1 : a < lo then Or.inl h1 else Or.inr (by by_contra h2; exact hnot (hsub a (by omega) (by omega))))


private theorem saveAddr_bv (sb i off : Nat) (h : off = 256 + 8 * i) (ho : off < 2048) :
    BitVec.ofNat 64 sb + signExtend12 (BitVec.ofNat 12 off) = BitVec.ofNat 64 (sb + SUPER_SAVE_OFF + 8 * i) := by
  rw [Common.bv64_add_sext12_nat ho]; congr 1; unfold SUPER_SAVE_OFF; omega

private theorem add_carry2_step (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    let t := a + c
    let k1 := if BitVec.ult t c then 1#64 else 0#64
    let r := t + b
    let k2 := if BitVec.ult r b then 1#64 else 0#64
    let cout := k1 + k2
    cout.toNat ≤ 1 ∧
    r.toNat + cout.toNat * 2 ^ 64 = a.toNat + b.toNat + c.toNat := by
  dsimp only
  have h1 := add_carry_eq_right a c
  have h2 := add_carry_eq_right (a + c) b
  have ha := a.isLt; have hb := b.isLt; have ht := (a + c).isLt; have hr := (a + c + b).isLt
  have hk1 : (if BitVec.ult (a + c) c then 1#64 else 0#64).toNat ≤ 1 := by
    split_ifs <;> decide
  have hk2 : (if BitVec.ult (a + c + b) b then 1#64 else 0#64).toNat ≤ 1 := by
    split_ifs <;> decide
  have hsum : (a + c + b).toNat +
      ((if BitVec.ult (a + c) c then 1#64 else 0#64).toNat +
       (if BitVec.ult (a + c + b) b then 1#64 else 0#64).toNat) * 2 ^ 64 =
      a.toNat + b.toNat + c.toNat := by linarith
  have hk12 : (if BitVec.ult (a + c) c then 1#64 else 0#64).toNat +
      (if BitVec.ult (a + c + b) b then 1#64 else 0#64).toNat ≤ 1 := by omega
  have hcout : ((if BitVec.ult (a + c) c then 1#64 else 0#64) +
      (if BitVec.ult (a + c + b) b then 1#64 else 0#64)).toNat =
      (if BitVec.ult (a + c) c then 1#64 else 0#64).toNat +
      (if BitVec.ult (a + c + b) b then 1#64 else 0#64).toNat := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
  exact ⟨by omega, by rw [hcout]; exact hsum⟩

private theorem add4_mod256_exact (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64) :
    let r0 := a0 + b0
    let c0 := if BitVec.ult r0 b0 then 1#64 else 0#64
    let t1 := a1 + c0
    let k1a := if BitVec.ult t1 c0 then 1#64 else 0#64
    let r1 := t1 + b1
    let k1b := if BitVec.ult r1 b1 then 1#64 else 0#64
    let c1 := k1a + k1b
    let t2 := a2 + c1
    let k2a := if BitVec.ult t2 c1 then 1#64 else 0#64
    let r2 := t2 + b2
    let k2b := if BitVec.ult r2 b2 then 1#64 else 0#64
    let c2 := k2a + k2b
    let r3 := a3 + c2 + b3
    r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192 =
      ((a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192) +
       (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192)) % 2 ^ 256 := by
  dsimp only
  have h0 := add_carry_eq_right a0 b0
  have hc0 : (if BitVec.ult (a0 + b0) b0 then 1#64 else 0#64).toNat ≤ 1 := by split_ifs <;> decide
  have h1 := add_carry2_step a1 b1 (if BitVec.ult (a0 + b0) b0 then 1#64 else 0#64) hc0
  have h2 := add_carry2_step a2 b2 _ h1.1
  set c2 := (if BitVec.ult (a2 + _) _ then 1#64 else 0#64) +
            (if BitVec.ult (a2 + _ + b2) b2 then 1#64 else 0#64)
  have h3 : (a3 + c2 + b3).toNat = (a3.toNat + b3.toNat + c2.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_add_mod,
        show a3.toNat + c2.toNat + b3.toNat = a3.toNat + b3.toNat + c2.toNat by omega]
  set r0 := a0 + b0
  set r1 := a1 + (if BitVec.ult r0 b0 then 1#64 else 0#64) + b1
  set r2 := a2 + ((if BitVec.ult (a1 + (if BitVec.ult r0 b0 then 1#64 else 0#64)) (if BitVec.ult r0 b0 then 1#64 else 0#64) then 1#64 else 0#64) +
                  (if BitVec.ult r1 b1 then 1#64 else 0#64)) + b2
  set r3 := a3 + c2 + b3
  have hr0 := r0.isLt; have hr1 := r1.isLt; have hr2 := r2.isLt; have hr3 := r3.isLt
  have hq := Nat.div_add_mod (a3.toNat + b3.toNat + c2.toNat) (2 ^ 64)
  set q := (a3.toNat + b3.toNat + c2.toNat) / 2 ^ 64
  have htot :
      (a0.toNat + a1.toNat * 2 ^ 64 + a2.toNat * 2 ^ 128 + a3.toNat * 2 ^ 192) +
      (b0.toNat + b1.toNat * 2 ^ 64 + b2.toNat * 2 ^ 128 + b3.toNat * 2 ^ 192) =
      (r0.toNat + r1.toNat * 2 ^ 64 + r2.toNat * 2 ^ 128 + r3.toNat * 2 ^ 192) + q * 2 ^ 256 := by
    have h1' : r1.toNat + _ * 2 ^ 64 = a1.toNat + b1.toNat + (if BitVec.ult r0 b0 then 1#64 else 0#64).toNat := h1.2
    have h2' : r2.toNat + c2.toNat * 2 ^ 64 = a2.toNat + b2.toNat + _ := h2.2
    have h3' : 2 ^ 64 * q + r3.toNat = a3.toNat + b3.toNat + c2.toNat := by rw [h3]; exact hq
    have hpow : 2 ^ 256 = 2 ^ 64 * 2 ^ 192 := by decide
    have hpow2 : 2 ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
    have hpow3 : 2 ^ 192 = 2 ^ 64 * 2 ^ 128 := by decide
    linarith [h0, h1', h2', h3', hpow, hpow2, hpow3]
  rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt]
  have hpow1 : 2 ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
  have hpow2 : 2 ^ 64 * 2 ^ 128 = 2 ^ 192 := by decide
  have hpow3 : 2 ^ 64 * 2 ^ 192 = 2 ^ 256 := by decide
  omega

/-- Relocatable 93-instruction Step-1 superlattice last-row injector.
Inputs: `x10 = sb`, `x11 = m` (`1 ≤ m ≤ 65`), `x12 = k` (`1 ≤ k ≤ 65`), `x1 = pcAt ret`.
Calls `scalePB0Code` at `scalePB0Base`. Preserves ALL `IsBabaiSaved` registers! -/
def injectSuperRowLastCode (myBase scalePB0Base : Nat) : List Instruction :=
  [ -- Chunk 1 (`[0..20]`): save state at `sb + 0x100..0x130`, compute row pointers
    .base (.SD   .x10 .x1  (BitVec.ofNat 12 256))                       --  0: save[0] = ra
  , .base (.SD   .x10 .x8  (BitVec.ofNat 12 264))                       --  1: save[1] = old x8
  , .base (.ADDI .x8  .x10 (0 : BitVec 12))                             --  2: x8 = sb
  , .base (.SD   .x8  .x12 (BitVec.ofNat 12 272))                       --  3: save[2] = k
  , .base (.ADDI .x13 .x11 (BitVec.ofInt 12 (-1)))                      --  4: x13 = m - 1
  , .base (.SD   .x8  .x13 (BitVec.ofNat 12 304))                       --  5: save[6] = jRem = m - 1
  , .base (.MUL  .x14 .x13 .x12)                                        --  6: x14 = (m - 1) * k
  , .base (.SLLI .x14 .x14 (5 : BitVec 6))                              --  7: x14 = 32 * (m - 1) * k
  , .base (.LUI  .x5  (BitVec.ofNat 20 0x1))                            --  8: x5 = 0x1000 = OFF_PB0
  , .base (.ADD  .x5  .x8  .x5)                                         --  9: x5 = sb + OFF_PB0
  , .base (.ADD  .x5  .x5  .x14)                                        -- 10: x5 = dstRowPtr
  , .base (.SD   .x8  .x5  (BitVec.ofNat 12 280))                       -- 11: save[3] = dstRowPtr
  , .base (.LUI  .x6  (BitVec.ofNat 20 0x30))                           -- 12: x6 = 0x30000 = OFF_B_ORIG
  , .base (.ADD  .x6  .x8  .x6)                                         -- 13: x6 = sb + OFF_B_ORIG
  , .base (.SD   .x8  .x6  (BitVec.ofNat 12 288))                       -- 14: save[4] = srcRowPtr
  , .base (.ADD  .x6  .x6  .x14)                                        -- 15: x6 = sb + OFF_B_ORIG + 32*(m-1)*k
  , .base (.LUI  .x7  (BitVec.ofNat 20 0x464))                          -- 16: x7 = 0x464000
  , .base (.ADD  .x7  .x8  .x7)                                         -- 17: x7 = sb + 0x464000
  , .base (.ADDI .x7  .x7  (BitVec.ofNat 12 32))                        -- 18: x7 = sb + OFF_PSI_ARR
  , .base (.SD   .x8  .x7  (BitVec.ofNat 12 296))                       -- 19: save[5] = psiPtr
  , .base (.SLLI .x7  .x12 (2 : BitVec 6))                              -- 20: x7 = 4 * k (copy words)
  -- Chunk 2 (`[21..27]`): copy row `m - 1` (`4 * k` words) from `OFF_B_ORIG` to `OFF_PB0`
  , .base (.BEQ  .x7  .x0  (relBranchOff 21 28))                        -- 21: if wRem == 0 goto 28
  , .base (.LD   .x14 .x6  (0 : BitVec 12))                             -- 22: tmp = *src
  , .base (.SD   .x5  .x14 (0 : BitVec 12))                             -- 23: *dst = tmp
  , .base (.ADDI .x5  .x5  (BitVec.ofNat 12 8))                         -- 24: dst += 8
  , .base (.ADDI .x6  .x6  (BitVec.ofNat 12 8))                         -- 25: src += 8
  , .base (.ADDI .x7  .x7  (BitVec.ofInt 12 (-1)))                      -- 26: wRem -= 1
  , .base (.BNE  .x7  .x0  (relBranchOff 27 22))                        -- 27: if wRem != 0 goto 22
  -- Chunk 3 (`[28..83]`): outer loop `j = 0 .. m - 2`
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 304))                       -- 28: x5 = jRem
  , .base (.BEQ  .x5  .x0  (relBranchOff 29 84))                        -- 29: if jRem == 0 goto 84
  , .base (.ADDI .x10 .x8  (BitVec.ofNat 12 320))                       -- 30: a0 = sb + 0x140 (tmpRow)
  , .base (.LD   .x11 .x8  (BitVec.ofNat 12 288))                       -- 31: a1 = srcRowPtr
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 296))                       -- 32: a2 = psiPtr
  , .base (.LD   .x13 .x8  (BitVec.ofNat 12 272))                       -- 33: a3 = k
  , .base (.JAL  .x1  (relJalOff (myBase + 34) scalePB0Base))           -- 34: call scalePB0
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 296))                       -- 35: x6 = psiPtr
  , .base (.SD   .x6  .x0  (0 : BitVec 12))                             -- 36: psiPtr[0] = 0
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 8))                         -- 37: psiPtr[1] = 0
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 16))                        -- 38: psiPtr[2] = 0
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 24))                        -- 39: psiPtr[3] = 0
  , .base (.ADDI .x6  .x6  (BitVec.ofNat 12 32))                        -- 40: psiPtr += 32
  , .base (.SD   .x8  .x6  (BitVec.ofNat 12 296))                       -- 41: save[5] = psiPtr'
  , .base (.LD   .x10 .x8  (BitVec.ofNat 12 280))                       -- 42: x10 = dstRowPtr
  , .base (.ADDI .x11 .x8  (BitVec.ofNat 12 320))                       -- 43: x11 = sb + 0x140 (tmpRow)
  , .base (.LD   .x12 .x8  (BitVec.ofNat 12 272))                       -- 44: x12 = cRem = k
  -- 4-limb add loop (`[45..74]`): `dst[c] := (dst[c] + tmp[c]) mod 2^256`
  , .base (.LD   .x5  .x10 (0 : BitVec 12))                             -- 45: a0
  , .base (.LD   .x6  .x11 (0 : BitVec 12))                             -- 46: b0
  , .base (.ADD  .x5  .x5  .x6)                                         -- 47: r0 = a0 + b0
  , .base (.SLTU .x7  .x5  .x6)                                         -- 48: c0
  , .base (.SD   .x10 .x5  (0 : BitVec 12))                             -- 49: dst[0] = r0
  , .base (.LD   .x5  .x10 (BitVec.ofNat 12 8))                         -- 50: a1
  , .base (.LD   .x6  .x11 (BitVec.ofNat 12 8))                         -- 51: b1
  , .base (.ADD  .x13 .x5  .x7)                                         -- 52: t1 = a1 + c0
  , .base (.SLTU .x14 .x13 .x7)                                         -- 53: k1a
  , .base (.ADD  .x5  .x13 .x6)                                         -- 54: r1 = t1 + b1
  , .base (.SLTU .x15 .x5  .x6)                                         -- 55: k1b
  , .base (.ADD  .x7  .x14 .x15)                                        -- 56: c1 = k1a + k1b
  , .base (.SD   .x10 .x5  (BitVec.ofNat 12 8))                         -- 57: dst[1] = r1
  , .base (.LD   .x5  .x10 (BitVec.ofNat 12 16))                        -- 58: a2
  , .base (.LD   .x6  .x11 (BitVec.ofNat 12 16))                        -- 59: b2
  , .base (.ADD  .x13 .x5  .x7)                                         -- 60: t2 = a2 + c1
  , .base (.SLTU .x14 .x13 .x7)                                         -- 61: k2a
  , .base (.ADD  .x5  .x13 .x6)                                         -- 62: r2 = t2 + b2
  , .base (.SLTU .x15 .x5  .x6)                                         -- 63: k2b
  , .base (.ADD  .x7  .x14 .x15)                                        -- 64: c2 = k2a + k2b
  , .base (.SD   .x10 .x5  (BitVec.ofNat 12 16))                        -- 65: dst[2] = r2
  , .base (.LD   .x5  .x10 (BitVec.ofNat 12 24))                        -- 66: a3
  , .base (.LD   .x6  .x11 (BitVec.ofNat 12 24))                        -- 67: b3
  , .base (.ADD  .x5  .x5  .x7)                                         -- 68: a3 + c2
  , .base (.ADD  .x5  .x5  .x6)                                         -- 69: r3 = a3 + c2 + b3
  , .base (.SD   .x10 .x5  (BitVec.ofNat 12 24))                        -- 70: dst[3] = r3
  , .base (.ADDI .x10 .x10 (BitVec.ofNat 12 32))                        -- 71: dst += 32
  , .base (.ADDI .x11 .x11 (BitVec.ofNat 12 32))                        -- 72: tmp += 32
  , .base (.ADDI .x12 .x12 (BitVec.ofInt 12 (-1)))                      -- 73: cRem -= 1
  , .base (.BNE  .x12 .x0  (relBranchOff 74 45))                        -- 74: if cRem != 0 goto 45
  -- Outer loop footer (`[75..83]`):
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 288))                       -- 75: srcRowPtr
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 272))                       -- 76: k
  , .base (.SLLI .x6  .x6  (5 : BitVec 6))                              -- 77: 32 * k
  , .base (.ADD  .x5  .x5  .x6)                                         -- 78: srcRowPtr += 32 * k
  , .base (.SD   .x8  .x5  (BitVec.ofNat 12 288))                       -- 79: save[4] = srcRowPtr'
  , .base (.LD   .x5  .x8  (BitVec.ofNat 12 304))                       -- 80: jRem
  , .base (.ADDI .x5  .x5  (BitVec.ofInt 12 (-1)))                      -- 81: jRem -= 1
  , .base (.SD   .x8  .x5  (BitVec.ofNat 12 304))                       -- 82: save[6] = jRem'
  , .base (.BNE  .x5  .x0  (relBranchOff 83 30))                        -- 83: if jRem != 0 goto 30
  -- Chunk 4 (`[84..92]`): write `OFF_PSI_ARR[m - 1] := 1`, restore `ra` & `x8`, return
  , .base (.LD   .x6  .x8  (BitVec.ofNat 12 296))                       -- 84: psiPtr = OFF_PSI_ARR + 32*(m-1)
  , .base (.ADDI .x5  .x0  (BitVec.ofNat 12 1))                         -- 85: 1
  , .base (.SD   .x6  .x5  (0 : BitVec 12))                             -- 86: psi[m-1][0] = 1
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 8))                         -- 87: psi[m-1][1] = 0
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 16))                        -- 88: psi[m-1][2] = 0
  , .base (.SD   .x6  .x0  (BitVec.ofNat 12 24))                        -- 89: psi[m-1][3] = 0
  , .base (.LD   .x1  .x8  (BitVec.ofNat 12 256))                       -- 90: restore ra
  , .base (.LD   .x8  .x8  (BitVec.ofNat 12 264))                       -- 91: restore x8
  , .base (.JALR .x0  .x1  (0 : BitVec 12))                             -- 92: ret
  ]

theorem injectSuperRowLastCode_length (myBase scalePB0Base : Nat) :
    (injectSuperRowLastCode myBase scalePB0Base).length = 93 := rfl

theorem injectSuperRowLastCode_encodable (myBase scalePB0Base : Nat) :
    (injectSuperRowLastCode myBase scalePB0Base).all isEncodable = true := by
  simp only [injectSuperRowLastCode, List.all_cons, List.all_nil, Bool.and_true, isEncodable,
    encodeInstr?, relBranchOff_even, relJalOff_even]
  rfl

/-- Exact memory footprint modified by `injectSuperRowLastCode`:
save+tmp scratch `[sb+0x100, sb+0x960)`, row `m - 1` of `OFF_PB0`, and `OFF_PSI_ARR[0..m-1]`.
Strictly inside `Step1Written` and disjoint from `OFF_PB0[0..m-2]` and `OFF_B_ORIG`! -/
def SuperRowWritten (sb m k a : Nat) : Prop :=
  InRange a (sb + 0x100) (sb + 0x960) ∨
  InRange a (sb + 0x001000 + 32 * (m - 1) * k) (sb + 0x001000 + 32 * m * k) ∨
  InRange a (sb + 0x464020) (sb + 0x464020 + 32 * m)

private theorem isBabaiSaved_ne_superTemps {r : Reg} (hr : IsBabaiSaved r) (h1 : r ≠ .x1) (h8 : r ≠ .x8) :
    r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 := by
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact absurd rfl h1 | exact absurd rfl h8 | decide

private theorem getU4_expand (s : State) (ptr : Nat) :
    getU s ptr 4 =
      (rdW s ptr).toNat + (rdW s (ptr + 8)).toNat * 2 ^ 64 +
      (rdW s (ptr + 16)).toNat * 2 ^ 128 + (rdW s (ptr + 24)).toNat * 2 ^ 192 := by
  rw [getU_succ, getU_succ, getU_succ, getU_succ, getU_zero]
  simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.pow_zero]

private theorem copyLoop_spec {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base dstBase srcBase nWords : Nat}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hDst : BufOk regions image dstBase nWords true)
    (hSrc : BufOk regions image srcBase nWords false)
    (hDisj : dstBase + 8 * nWords ≤ srcBase ∨ srcBase + 8 * nWords ≤ dstBase) :
    ∀ rem idx (s : State),
      idx + rem = nWords →
      s.pc = pcAt (myBase + (if rem = 0 then 28 else 22)) →
      s.getReg .x5 = BitVec.ofNat 64 (dstBase + 8 * idx) →
      s.getReg .x6 = BitVec.ofNat 64 (srcBase + 8 * idx) →
      s.getReg .x7 = BitVec.ofNat 64 rem →
      (∀ t < idx, rdW s (dstBase + 8 * t) = rdW s (srcBase + 8 * t)) →
      ∃ sf : State,
        GuardedRunsLe regions image s sf (6 * rem) (6 * rem) ∧
        sf.pc = pcAt (myBase + 28) ∧
        MemOnlyIn s sf dstBase (dstBase + 8 * nWords) ∧
        (∀ t < nWords, rdW sf (dstBase + 8 * t) = rdW s (srcBase + 8 * t)) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x14 → sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero =>
    intro idx s hsum hpc _ _ _ hdone
    simp only [↓reduceIte] at hpc
    refine ⟨s, GuardedRunsLe.of_exact (GuardedRuns.zero (regions := regions) (image := image) s), hpc, MemOnlyIn.refl s _ _, fun t ht => hdone t (by omega), fun _ _ _ _ _ => rfl⟩
  | succ r ih =>
    intro idx s hsum hpc hx5 hx6 hx7 hdone
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hpc
    have hidx : idx < nWords := by omega
    have hD64 : dstBase + 8 * nWords ≤ 2 ^ 64 := by have h := hDst.2.1; unfold MEMORY_BYTES at h; omega
    have hS64 : srcBase + 8 * nWords ≤ 2 ^ 64 := by have h := hSrc.2.1; unfold MEMORY_BYTES at h; omega
    obtain ⟨s1, r1, pc1, m1, hx14, o1⟩ := step_ld_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 22) (by rw [injectSuperRowLastCode_length]; decide) hpc) hpc hSrc (i := idx) hidx
      (by rw [hx6, bv64_add_sext12_zero]) (by decide)
    obtain ⟨s2, r2, pc2, w2, n2, o2⟩ := step_sd_buf_ex (regions := regions)
      (fetch_of_slice hslice (k := 23) (by rw [injectSuperRowLastCode_length]; decide) pc1) pc1 hDst (i := idx) hidx
      (by rw [o1 .x5 (by decide), hx5, bv64_add_sext12_zero])
    obtain ⟨s3, r3, pc3, m3, hx5', o3⟩ := step_addi_ex (regions := regions)
      (fetch_of_slice hslice (k := 24) (by rw [injectSuperRowLastCode_length]; decide) pc2) pc2 (by decide)
    obtain ⟨s4, r4, pc4, m4, hx6', o4⟩ := step_addi_ex (regions := regions)
      (fetch_of_slice hslice (k := 25) (by rw [injectSuperRowLastCode_length]; decide) pc3) pc3 (by decide)
    obtain ⟨s5, r5, pc5, m5, hx7', o5⟩ := step_addi_ex (regions := regions)
      (fetch_of_slice hslice (k := 26) (by rw [injectSuperRowLastCode_length]; decide) pc4) pc4 (by decide)
    have hx5_5 : s5.getReg .x5 = BitVec.ofNat 64 (dstBase + 8 * (idx + 1)) := by
      rw [o5 .x5 (by decide), o4 .x5 (by decide), hx5', o2, o1 .x5 (by decide), hx5, Common.bv64_add_sext12_nat (by decide),
          show dstBase + 8 * idx + 8 = dstBase + 8 * (idx + 1) by omega]
    have hx6_5 : s5.getReg .x6 = BitVec.ofNat 64 (srcBase + 8 * (idx + 1)) := by
      rw [o5 .x6 (by decide), hx6', o3 .x6 (by decide), o2, o1 .x6 (by decide), hx6, Common.bv64_add_sext12_nat (by decide),
          show srcBase + 8 * idx + 8 = srcBase + 8 * (idx + 1) by omega]
    have hx7_5 : s5.getReg .x7 = BitVec.ofNat 64 r := by
      rw [hx7', o4 .x7 (by decide), o3 .x7 (by decide), o2, o1 .x7 (by decide), hx7]
      exact bv64_add_neg1 (by omega) (by omega)
    have hmo5 : MemOnlyIn s s5 dstBase (dstBase + 8 * nWords) := fun a ha hnot => by
      have hm52 : s5.mem = s2.mem := m5.trans (m4.trans m3)
      have hne : a ≠ dstBase + 8 * idx := by rcases hnot with h | h <;> omega
      calc rdW s5 a = rdW s2 a := by unfold rdW MachineState.getMem; rw [hm52]
        _ = rdW s1 a := n2 a ha hne
        _ = rdW s a := by unfold rdW MachineState.getMem; rw [m1]
    have hdone5 : ∀ t < idx + 1, rdW s5 (dstBase + 8 * t) = rdW s5 (srcBase + 8 * t) := by
      intro t ht
      have hsrcEq : rdW s5 (srcBase + 8 * t) = rdW s (srcBase + 8 * t) :=
        hmo5 _ (by omega) (by rcases hDisj with h | h <;> [right; left] <;> omega)
      rw [hsrcEq]
      by_cases hteq : t = idx
      · subst hteq
        have h1 : rdW s5 (dstBase + 8 * t) = rdW s2 (dstBase + 8 * t) := by
          unfold rdW MachineState.getMem; rw [m5, m4, m3]
        rw [h1, w2, hx14]
      · have hne : dstBase + 8 * t ≠ dstBase + 8 * idx := by omega
        calc rdW s5 (dstBase + 8 * t) = rdW s2 (dstBase + 8 * t) := by unfold rdW MachineState.getMem; rw [m5, m4, m3]
          _ = rdW s1 (dstBase + 8 * t) := n2 _ (by omega) hne
          _ = rdW s (dstBase + 8 * t) := by unfold rdW MachineState.getMem; rw [m1]
          _ = rdW s (srcBase + 8 * t) := hdone t (by omega)
    have hoth5 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x14 → s5.getReg reg = s.getReg reg :=
      fun reg h5 h6 h7 h14 => (o5 reg h7).trans ((o4 reg h6).trans ((o3 reg h5).trans ((o2 reg).trans (o1 reg h14))))
    have hsrcPres : ∀ t < nWords, rdW s5 (srcBase + 8 * t) = rdW s (srcBase + 8 * t) := fun t ht =>
      hmo5 _ (by omega) (by rcases hDisj with h | h <;> [right; left] <;> omega)
    cases r with
    | zero =>
      obtain ⟨s6, r6, pc6, m6, o6⟩ := step_bne_nt_ex (regions := regions)
        (fetch_of_slice hslice (k := 27) (by rw [injectSuperRowLastCode_length]; decide) pc5) pc5
        (by rw [hx7_5, getReg_x0])
      refine ⟨s6, (GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).mono (by decide) (by decide),
        pc6, hmo5.trans (MemOnlyIn.of_mem_eq m6 _ _),
        fun t ht => by
          have h1 : rdW s6 (dstBase + 8 * t) = rdW s5 (dstBase + 8 * t) := by unfold rdW MachineState.getMem; rw [m6]
          rw [h1, hdone5 t (by omega), hsrcPres t ht],
        fun reg h5 h6 h7 h14 => (o6 reg).trans (hoth5 reg h5 h6 h7 h14)⟩
    | succ r' =>
      obtain ⟨s6, r6, pc6, m6, o6⟩ := step_bne_taken_ex (regions := regions)
        (fetch_of_slice hslice (k := 27) (by rw [injectSuperRowLastCode_length]; decide) pc5) pc5
        (by rw [hx7_5, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
        (pcAt_br myBase rfl (by decide) (by decide))
      obtain ⟨sf, rf, hpcf, hmof, hdonef, hothf⟩ :=
        ih (idx + 1) s6 (by omega) (by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; exact pc6)
          ((o6 .x5).trans hx5_5) ((o6 .x6).trans hx6_5) ((o6 .x7).trans hx7_5)
          (fun t ht => by unfold rdW MachineState.getMem; rw [m6]; exact hdone5 t ht)
      refine ⟨sf, ((GuardedRunsLe.of_exact (((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6)).thenDo rf).mono (by omega) (by omega),
        hpcf, (hmo5.trans (MemOnlyIn.of_mem_eq m6 _ _)).trans hmof,
        fun t ht => (hdonef t ht).trans (by unfold rdW MachineState.getMem; rw [m6]; exact hsrcPres t ht),
        fun reg h5 h6 h7 h14 => (hothf reg h5 h6 h7 h14).trans ((o6 reg).trans (hoth5 reg h5 h6 h7 h14))⟩

/-- Exact single-entry 4-limb add step `[45..74]` (`30` steps, `30` cyc). -/
private theorem add4_one_step {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base dstPtr tmpPtr cRem : Nat} {s : State}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hDst : BufOk regions image dstPtr 4 true)
    (hTmp : BufOk regions image tmpPtr 4 false)
    (hDisj : dstPtr + 32 ≤ tmpPtr ∨ tmpPtr + 32 ≤ dstPtr)
    (hcPos : 1 ≤ cRem) (hcLt : cRem < 2 ^ 63)
    (hpc : s.pc = pcAt (myBase + 45))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 dstPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 tmpPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 cRem) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf 30 30 ∧
      sf.pc = pcAt (myBase + if cRem = 1 then 75 else 45) ∧
      MemOnlyIn s sf dstPtr (dstPtr + 32) ∧
      getU sf dstPtr 4 = (getU s dstPtr 4 + getU s tmpPtr 4) % 2 ^ 256 ∧
      sf.getReg .x10 = BitVec.ofNat 64 (dstPtr + 32) ∧
      sf.getReg .x11 = BitVec.ofNat 64 (tmpPtr + 32) ∧
      sf.getReg .x12 = BitVec.ofNat 64 (cRem - 1) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
        sf.getReg r = s.getReg r) := by
  have hD64 : dstPtr + 32 ≤ 2 ^ 64 := by have h := hDst.2.1; unfold MEMORY_BYTES at h; omega
  have hT64 : tmpPtr + 32 ≤ 2 ^ 64 := by have h := hTmp.2.1; unfold MEMORY_BYTES at h; omega
  have hfl : ∀ t < 93, t < (injectSuperRowLastCode myBase scalePB0Base).length := fun t ht => by
    rw [injectSuperRowLastCode_length]; exact ht
  -- Limb 0 `[45..49]`
  obtain ⟨u0, ru0, pcu0, mu0, g5_0, o0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 45) (hfl _ (by decide)) hpc) hpc hDst.toRead (i := 0) (by decide) (by rw [hx10, bv64_add_sext12_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u1, ru1, pcu1, mu1, g6_1, o1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 46) (hfl _ (by decide)) pcu0) pcu0 hTmp (i := 0) (by decide) (by rw [o0 .x11 (by decide), hx11, bv64_add_sext12_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨u2, ru2, pcu2, mu2, g5_2, o2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 47) (hfl _ (by decide)) pcu1) pcu1 (by decide)
  obtain ⟨u3, ru3, pcu3, mu3, g7_3, o3⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 48) (hfl _ (by decide)) pcu2) pcu2 (by decide)
  obtain ⟨u4, ru4, pcu4, w4, n4, o4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 49) (hfl _ (by decide)) pcu3) pcu3 hDst (i := 0) (by decide) (by rw [o3 .x10 (by decide), o2 .x10 (by decide), o1 .x10 (by decide), o0 .x10 (by decide), hx10, bv64_add_sext12_zero, Nat.mul_zero, Nat.add_zero])
  have hmu3 : u3.mem = s.mem := mu3.trans (mu2.trans (mu1.trans mu0))
  have ha0 : u1.getReg .x5 = rdW s dstPtr := by rw [o1 .x5 (by decide), g5_0, Nat.mul_zero, Nat.add_zero]
  have hb0 : u1.getReg .x6 = rdW s tmpPtr := by rw [g6_1, Nat.mul_zero, Nat.add_zero]; unfold rdW MachineState.getMem; rw [mu0]
  have hr0_eq : u3.getReg .x5 = rdW s dstPtr + rdW s tmpPtr := by rw [o3 .x5 (by decide), g5_2, ha0, hb0]
  have hc0_eq : u4.getReg .x7 = if BitVec.ult (rdW s dstPtr + rdW s tmpPtr) (rdW s tmpPtr) then 1#64 else 0#64 := by
    rw [o4, g7_3, g5_2, o2 .x6 (by decide), ha0, hb0]
  have hmo4 : MemOnlyIn s u4 dstPtr (dstPtr + 32) := fun a ha hnot => by
    rw [n4 a ha (by rcases hnot with h | h <;> omega)]; unfold rdW MachineState.getMem; rw [hmu3]
  have h10_4 : u4.getReg .x10 = BitVec.ofNat 64 dstPtr := by rw [o4, o3 .x10 (by decide), o2 .x10 (by decide), o1 .x10 (by decide), o0 .x10 (by decide), hx10]
  have h11_4 : u4.getReg .x11 = BitVec.ofNat 64 tmpPtr := by rw [o4, o3 .x11 (by decide), o2 .x11 (by decide), o1 .x11 (by decide), o0 .x11 (by decide), hx11]
  have hoth4 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → u4.getReg r = s.getReg r := fun r h5 h6 h7 =>
    (o4 r).trans ((o3 r h7).trans ((o2 r h5).trans ((o1 r h6).trans (o0 r h5))))
  -- Limb 1 `[50..57]`
  obtain ⟨v0, rv0, pcv0, mv0, g5_v0, ov0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 50) (hfl _ (by decide)) pcu4) pcu4 hDst.toRead (i := 1) (by decide) (by rw [h10_4, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨v1, rv1, pcv1, mv1, g6_v1, ov1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 51) (hfl _ (by decide)) pcv0) pcv0 hTmp (i := 1) (by decide) (by rw [ov0 .x11 (by decide), h11_4, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨v2, rv2, pcv2, mv2, g13_v2, ov2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 52) (hfl _ (by decide)) pcv1) pcv1 (by decide)
  obtain ⟨v3, rv3, pcv3, mv3, g14_v3, ov3⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 53) (hfl _ (by decide)) pcv2) pcv2 (by decide)
  obtain ⟨v4, rv4, pcv4, mv4, g5_v4, ov4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 54) (hfl _ (by decide)) pcv3) pcv3 (by decide)
  obtain ⟨v5, rv5, pcv5, mv5, g15_v5, ov5⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 55) (hfl _ (by decide)) pcv4) pcv4 (by decide)
  obtain ⟨v6, rv6, pcv6, mv6, g7_v6, ov6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 56) (hfl _ (by decide)) pcv5) pcv5 (by decide)
  obtain ⟨v7, rv7, pcv7, wv7, nv7, ov7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 57) (hfl _ (by decide)) pcv6) pcv6 hDst (i := 1) (by decide)
    (by rw [ov6 .x10 (by decide), ov5 .x10 (by decide), ov4 .x10 (by decide), ov3 .x10 (by decide), ov2 .x10 (by decide), ov1 .x10 (by decide), ov0 .x10 (by decide), h10_4, Common.bv64_add_sext12_nat (by decide)])
  have hmv6 : v6.mem = u4.mem := mv6.trans (mv5.trans (mv4.trans (mv3.trans (mv2.trans (mv1.trans mv0)))))
  have ha1 : v1.getReg .x5 = rdW s (dstPtr + 8) := by
    rw [ov1 .x5 (by decide), g5_v0, Nat.mul_one, n4 _ (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmu3]
  have hb1 : v1.getReg .x6 = rdW s (tmpPtr + 8) := by
    rw [g6_v1, Nat.mul_one]; unfold rdW MachineState.getMem; rw [mv0]
    exact hmo4 _ (by omega) (by rcases hDisj with h | h <;> [right; left] <;> omega)
  have hc0_v1 : v1.getReg .x7 = if BitVec.ult (rdW s dstPtr + rdW s tmpPtr) (rdW s tmpPtr) then 1#64 else 0#64 := by
    rw [ov1 .x7 (by decide), ov0 .x7 (by decide), hc0_eq]
  set c0v := if BitVec.ult (rdW s dstPtr + rdW s tmpPtr) (rdW s tmpPtr) then 1#64 else 0#64
  have hr1_eq : v6.getReg .x5 = rdW s (dstPtr + 8) + c0v + rdW s (tmpPtr + 8) := by
    rw [ov6 .x5 (by decide), ov5 .x5 (by decide), g5_v4, ov3 .x13 (by decide), g13_v2, ha1, hc0_v1, ov3 .x6 (by decide), ov2 .x6 (by decide), hb1]
  have hc1_eq : v7.getReg .x7 =
      (if BitVec.ult (rdW s (dstPtr + 8) + c0v) c0v then 1#64 else 0#64) +
      (if BitVec.ult (rdW s (dstPtr + 8) + c0v + rdW s (tmpPtr + 8)) (rdW s (tmpPtr + 8)) then 1#64 else 0#64) := by
    rw [ov7, g7_v6, ov5 .x14 (by decide), ov4 .x14 (by decide), g14_v3, g13_v2, ov2 .x7 (by decide), ha1, hc0_v1,
        g15_v5, g5_v4, ov4 .x6 (by decide), ov3 .x13 (by decide), g13_v2, ha1, hc0_v1, ov3 .x6 (by decide), ov2 .x6 (by decide), hb1]
  have hmo7 : MemOnlyIn u4 v7 dstPtr (dstPtr + 32) := fun a ha hnot => by
    rw [nv7 a ha (by rcases hnot with h | h <;> omega)]; unfold rdW MachineState.getMem; rw [hmv6]
  have h10_7 : v7.getReg .x10 = BitVec.ofNat 64 dstPtr := by
    rw [ov7, ov6 .x10 (by decide), ov5 .x10 (by decide), ov4 .x10 (by decide), ov3 .x10 (by decide), ov2 .x10 (by decide), ov1 .x10 (by decide), ov0 .x10 (by decide), h10_4]
  have h11_7 : v7.getReg .x11 = BitVec.ofNat 64 tmpPtr := by
    rw [ov7, ov6 .x11 (by decide), ov5 .x11 (by decide), ov4 .x11 (by decide), ov3 .x11 (by decide), ov2 .x11 (by decide), ov1 .x11 (by decide), ov0 .x11 (by decide), h11_4]
  have hoth7 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → v7.getReg r = u4.getReg r :=
    fun r h5 h6 h7 h13 h14 h15 => (ov7 r).trans ((ov6 r h7).trans ((ov5 r h15).trans ((ov4 r h5).trans ((ov3 r h14).trans ((ov2 r h13).trans ((ov1 r h6).trans (ov0 r h5)))))))
  -- Limb 2 `[58..65]`
  obtain ⟨z0, rz0, pcz0, mz0, g5_z0, oz0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 58) (hfl _ (by decide)) pcv7) pcv7 hDst.toRead (i := 2) (by decide) (by rw [h10_7, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨z1, rz1, pcz1, mz1, g6_z1, oz1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 59) (hfl _ (by decide)) pcz0) pcz0 hTmp (i := 2) (by decide) (by rw [oz0 .x11 (by decide), h11_7, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨z2, rz2, pcz2, mz2, g13_z2, oz2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 60) (hfl _ (by decide)) pcz1) pcz1 (by decide)
  obtain ⟨z3, rz3, pcz3, mz3, g14_z3, oz3⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 61) (hfl _ (by decide)) pcz2) pcz2 (by decide)
  obtain ⟨z4, rz4, pcz4, mz4, g5_z4, oz4⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 62) (hfl _ (by decide)) pcz3) pcz3 (by decide)
  obtain ⟨z5, rz5, pcz5, mz5, g15_z5, oz5⟩ := step_sltu_ex (regions := regions) (fetch_of_slice hslice (k := 63) (hfl _ (by decide)) pcz4) pcz4 (by decide)
  obtain ⟨z6, rz6, pcz6, mz6, g7_z6, oz6⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 64) (hfl _ (by decide)) pcz5) pcz5 (by decide)
  obtain ⟨z7, rz7, pcz7, wz7, nz7, oz7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 65) (hfl _ (by decide)) pcz6) pcz6 hDst (i := 2) (by decide)
    (by rw [oz6 .x10 (by decide), oz5 .x10 (by decide), oz4 .x10 (by decide), oz3 .x10 (by decide), oz2 .x10 (by decide), oz1 .x10 (by decide), oz0 .x10 (by decide), h10_7, Common.bv64_add_sext12_nat (by decide)])
  have hmz6 : z6.mem = v7.mem := mz6.trans (mz5.trans (mz4.trans (mz3.trans (mz2.trans (mz1.trans mz0)))))
  set c1v := (if BitVec.ult (rdW s (dstPtr + 8) + c0v) c0v then 1#64 else 0#64) +
             (if BitVec.ult (rdW s (dstPtr + 8) + c0v + rdW s (tmpPtr + 8)) (rdW s (tmpPtr + 8)) then 1#64 else 0#64)
  have ha2 : z1.getReg .x5 = rdW s (dstPtr + 16) := by
    rw [oz1 .x5 (by decide), g5_z0, nv7 _ (by omega) (by omega)]
    have h1 : rdW v6 (dstPtr + 8 * 2) = rdW u4 (dstPtr + 8 * 2) := by unfold rdW MachineState.getMem; rw [hmv6]
    rw [h1, n4 _ (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmu3]
  have hb2 : z1.getReg .x6 = rdW s (tmpPtr + 16) := by
    rw [g6_z1]; unfold rdW MachineState.getMem; rw [mz0]
    exact (hmo4.trans hmo7) _ (by omega) (by rcases hDisj with h | h <;> [right; left] <;> omega)
  have hc1_z1 : z1.getReg .x7 = c1v := by rw [oz1 .x7 (by decide), oz0 .x7 (by decide), hc1_eq]
  have hr2_eq : z6.getReg .x5 = rdW s (dstPtr + 16) + c1v + rdW s (tmpPtr + 16) := by
    rw [oz6 .x5 (by decide), oz5 .x5 (by decide), g5_z4, oz3 .x13 (by decide), g13_z2, ha2, hc1_z1, oz3 .x6 (by decide), oz2 .x6 (by decide), hb2]
  have hc2_eq : z7.getReg .x7 =
      (if BitVec.ult (rdW s (dstPtr + 16) + c1v) c1v then 1#64 else 0#64) +
      (if BitVec.ult (rdW s (dstPtr + 16) + c1v + rdW s (tmpPtr + 16)) (rdW s (tmpPtr + 16)) then 1#64 else 0#64) := by
    rw [oz7, g7_z6, oz5 .x14 (by decide), oz4 .x14 (by decide), g14_z3, g13_z2, oz2 .x7 (by decide), ha2, hc1_z1,
        g15_z5, g5_z4, oz4 .x6 (by decide), oz3 .x13 (by decide), g13_z2, ha2, hc1_z1, oz3 .x6 (by decide), oz2 .x6 (by decide), hb2]
  have hmoZ : MemOnlyIn v7 z7 dstPtr (dstPtr + 32) := fun a ha hnot => by
    rw [nz7 a ha (by rcases hnot with h | h <;> omega)]; unfold rdW MachineState.getMem; rw [hmz6]
  have h10_Z : z7.getReg .x10 = BitVec.ofNat 64 dstPtr := by
    rw [oz7, oz6 .x10 (by decide), oz5 .x10 (by decide), oz4 .x10 (by decide), oz3 .x10 (by decide), oz2 .x10 (by decide), oz1 .x10 (by decide), oz0 .x10 (by decide), h10_7]
  have h11_Z : z7.getReg .x11 = BitVec.ofNat 64 tmpPtr := by
    rw [oz7, oz6 .x11 (by decide), oz5 .x11 (by decide), oz4 .x11 (by decide), oz3 .x11 (by decide), oz2 .x11 (by decide), oz1 .x11 (by decide), oz0 .x11 (by decide), h11_7]
  have hothZ : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → z7.getReg r = v7.getReg r :=
    fun r h5 h6 h7 h13 h14 h15 => (oz7 r).trans ((oz6 r h7).trans ((oz5 r h15).trans ((oz4 r h5).trans ((oz3 r h14).trans ((oz2 r h13).trans ((oz1 r h6).trans (oz0 r h5)))))))
  -- Limb 3 `[66..70]` + Footer `[71..74]`
  obtain ⟨f0, rf0, pcf0, mf0, g5_f0, of0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 66) (hfl _ (by decide)) pcz7) pcz7 hDst.toRead (i := 3) (by decide) (by rw [h10_Z, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨f1, rf1, pcf1, mf1, g6_f1, of1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 67) (hfl _ (by decide)) pcf0) pcf0 hTmp (i := 3) (by decide) (by rw [of0 .x11 (by decide), h11_Z, Common.bv64_add_sext12_nat (by decide)]) (by decide)
  obtain ⟨f2, rf2, pcf2, mf2, g5_f2, of2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 68) (hfl _ (by decide)) pcf1) pcf1 (by decide)
  obtain ⟨f3, rf3, pcf3, mf3, g5_f3, of3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 69) (hfl _ (by decide)) pcf2) pcf2 (by decide)
  obtain ⟨f4, rf4, pcf4, wf4, nf4, of4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 70) (hfl _ (by decide)) pcf3) pcf3 hDst (i := 3) (by decide)
    (by rw [of3 .x10 (by decide), of2 .x10 (by decide), of1 .x10 (by decide), of0 .x10 (by decide), h10_Z, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨f5, rf5, pcf5, mf5, g10_f5, of5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 71) (hfl _ (by decide)) pcf4) pcf4 (by decide)
  obtain ⟨f6, rf6, pcf6, mf6, g11_f6, of6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 72) (hfl _ (by decide)) pcf5) pcf5 (by decide)
  obtain ⟨f7, rf7, pcf7, mf7, g12_f7, of7⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 73) (hfl _ (by decide)) pcf6) pcf6 (by decide)
  have hmf3 : f3.mem = z7.mem := mf3.trans (mf2.trans (mf1.trans mf0))
  have hmf74 : f7.mem = f4.mem := mf7.trans (mf6.trans mf5)
  have hmoF : MemOnlyIn z7 f7 dstPtr (dstPtr + 32) := fun a ha hnot => by
    have h1 : rdW f7 a = rdW f4 a := by unfold rdW MachineState.getMem; rw [hmf74]
    rw [h1, nf4 a ha (by rcases hnot with h | h <;> omega)]; unfold rdW MachineState.getMem; rw [hmf3]
  have hmoAll : MemOnlyIn s f7 dstPtr (dstPtr + 32) := (hmo4.trans hmo7).trans (hmoZ.trans hmoF)
  set c2v := (if BitVec.ult (rdW s (dstPtr + 16) + c1v) c1v then 1#64 else 0#64) +
             (if BitVec.ult (rdW s (dstPtr + 16) + c1v + rdW s (tmpPtr + 16)) (rdW s (tmpPtr + 16)) then 1#64 else 0#64)
  have ha3 : f1.getReg .x5 = rdW s (dstPtr + 24) := by
    rw [of1 .x5 (by decide), g5_f0, nz7 _ (by omega) (by omega)]
    have h1 : rdW z6 (dstPtr + 8 * 3) = rdW v7 (dstPtr + 8 * 3) := by unfold rdW MachineState.getMem; rw [hmz6]
    rw [h1, nv7 _ (by omega) (by omega)]
    have h2 : rdW v6 (dstPtr + 8 * 3) = rdW u4 (dstPtr + 8 * 3) := by unfold rdW MachineState.getMem; rw [hmv6]
    rw [h2, n4 _ (by omega) (by omega)]; unfold rdW MachineState.getMem; rw [hmu3]
  have hb3 : f1.getReg .x6 = rdW s (tmpPtr + 24) := by
    rw [g6_f1]; unfold rdW MachineState.getMem; rw [mf0]
    exact ((hmo4.trans hmo7).trans hmoZ) _ (by omega) (by rcases hDisj with h | h <;> [right; left] <;> omega)
  have hr3_eq : f3.getReg .x5 = rdW s (dstPtr + 24) + c2v + rdW s (tmpPtr + 24) := by
    rw [g5_f3, g5_f2, ha3, of1 .x7 (by decide), of0 .x7 (by decide), hc2_eq, of2 .x6 (by decide), hb3]
  have hgetU_f7 : getU f7 dstPtr 4 = (getU s dstPtr 4 + getU s tmpPtr 4) % 2 ^ 256 := by
    have hw0 : rdW f7 dstPtr = rdW s dstPtr + rdW s tmpPtr := by
      calc rdW f7 dstPtr = rdW f4 dstPtr := by unfold rdW MachineState.getMem; rw [hmf74]
        _ = rdW f3 dstPtr := nf4 _ (by omega) (by omega)
        _ = rdW z7 dstPtr := by unfold rdW MachineState.getMem; rw [hmf3]
        _ = rdW z6 dstPtr := nz7 _ (by omega) (by omega)
        _ = rdW v7 dstPtr := by unfold rdW MachineState.getMem; rw [hmz6]
        _ = rdW v6 dstPtr := nv7 _ (by omega) (by omega)
        _ = rdW u4 dstPtr := by unfold rdW MachineState.getMem; rw [hmv6]
        _ = u3.getReg .x5 := by simpa only [Nat.mul_zero, Nat.add_zero] using w4
        _ = _ := hr0_eq
    have hw1 : rdW f7 (dstPtr + 8) = rdW s (dstPtr + 8) + c0v + rdW s (tmpPtr + 8) := by
      calc rdW f7 (dstPtr + 8) = rdW f4 (dstPtr + 8) := by unfold rdW MachineState.getMem; rw [hmf74]
        _ = rdW f3 (dstPtr + 8) := nf4 _ (by omega) (by omega)
        _ = rdW z7 (dstPtr + 8) := by unfold rdW MachineState.getMem; rw [hmf3]
        _ = rdW z6 (dstPtr + 8) := nz7 _ (by omega) (by omega)
        _ = rdW v7 (dstPtr + 8) := by unfold rdW MachineState.getMem; rw [hmz6]
        _ = v6.getReg .x5 := by simpa only [Nat.mul_one] using wv7
        _ = _ := hr1_eq
    have hw2 : rdW f7 (dstPtr + 16) = rdW s (dstPtr + 16) + c1v + rdW s (tmpPtr + 16) := by
      calc rdW f7 (dstPtr + 16) = rdW f4 (dstPtr + 16) := by unfold rdW MachineState.getMem; rw [hmf74]
        _ = rdW f3 (dstPtr + 16) := nf4 _ (by omega) (by omega)
        _ = rdW z7 (dstPtr + 16) := by unfold rdW MachineState.getMem; rw [hmf3]
        _ = z6.getReg .x5 := wz7
        _ = _ := hr2_eq
    have hw3 : rdW f7 (dstPtr + 24) = rdW s (dstPtr + 24) + c2v + rdW s (tmpPtr + 24) := by
      calc rdW f7 (dstPtr + 24) = rdW f4 (dstPtr + 24) := by unfold rdW MachineState.getMem; rw [hmf74]
        _ = f3.getReg .x5 := wf4
        _ = _ := hr3_eq
    rw [getU4_expand f7, getU4_expand s dstPtr, getU4_expand s tmpPtr, hw0, hw1, hw2, hw3]
    exact add4_mod256_exact _ _ _ _ _ _ _ _
  have hx10_f7 : f7.getReg .x10 = BitVec.ofNat 64 (dstPtr + 32) := by
    rw [of7 .x10 (by decide), of6 .x10 (by decide), g10_f5, of4, of3 .x10 (by decide), of2 .x10 (by decide), of1 .x10 (by decide), of0 .x10 (by decide), h10_Z, Common.bv64_add_sext12_nat (by decide)]
  have hx11_f7 : f7.getReg .x11 = BitVec.ofNat 64 (tmpPtr + 32) := by
    rw [of7 .x11 (by decide), g11_f6, of5 .x11 (by decide), of4, of3 .x11 (by decide), of2 .x11 (by decide), of1 .x11 (by decide), of0 .x11 (by decide), h11_Z, Common.bv64_add_sext12_nat (by decide)]
  have hx12_f7 : f7.getReg .x12 = BitVec.ofNat 64 (cRem - 1) := by
    have h12_4 : f4.getReg .x12 = BitVec.ofNat 64 cRem := by
      rw [of4, of3 .x12 (by decide), of2 .x12 (by decide), of1 .x12 (by decide), of0 .x12 (by decide),
          hothZ .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hoth7 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
          hoth4 .x12 (by decide) (by decide) (by decide), hx12]
    rw [g12_f7, of6 .x12 (by decide), of5 .x12 (by decide), h12_4]
    exact bv64_add_neg1 (by omega) (by omega)
  have hoth_f7 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
      f7.getReg r = s.getReg r := fun r h5 h6 h7 h10 h11 h12 h13 h14 h15 =>
    (of7 r h12).trans ((of6 r h11).trans ((of5 r h10).trans ((of4 r).trans ((of3 r h5).trans ((of2 r h5).trans ((of1 r h6).trans ((of0 r h5).trans
      ((hothZ r h5 h6 h7 h13 h14 h15).trans ((hoth7 r h5 h6 h7 h13 h14 h15).trans (hoth4 r h5 h6 h7))))))))))
  have hrun29 := ((((ru0.thenDo ru1).thenDo (ru2.thenDo ru3)).thenDo ru4).thenDo
      ((((rv0.thenDo rv1).thenDo (rv2.thenDo rv3)).thenDo ((rv4.thenDo rv5).thenDo (rv6.thenDo rv7))))).thenDo
    (((((rz0.thenDo rz1).thenDo (rz2.thenDo rz3)).thenDo ((rz4.thenDo rz5).thenDo (rz6.thenDo rz7)))).thenDo
      ((((rf0.thenDo rf1).thenDo (rf2.thenDo rf3)).thenDo ((rf4.thenDo rf5).thenDo (rf6.thenDo rf7)))))
  by_cases hc1 : cRem = 1
  · subst hc1
    obtain ⟨f8, rf8, pcf8, mf8, of8⟩ := step_bne_nt_ex (regions := regions)
      (fetch_of_slice hslice (k := 74) (hfl _ (by decide)) pcf7) pcf7
      (by rw [hx12_f7, getReg_x0])
    refine ⟨f8, (GuardedRunsLe.of_exact (hrun29.thenDo rf8)).mono (by decide) (by decide),
      by simpa only [↓reduceIte] using pcf8, hmoAll.trans (MemOnlyIn.of_mem_eq mf8 _ _),
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [mf8]).trans hgetU_f7,
      (of8 .x10).trans hx10_f7, (of8 .x11).trans hx11_f7, (of8 .x12).trans hx12_f7,
      fun r h5 h6 h7 h10 h11 h12 h13 h14 h15 => (of8 r).trans (hoth_f7 r h5 h6 h7 h10 h11 h12 h13 h14 h15)⟩
  · obtain ⟨f8, rf8, pcf8, mf8, of8⟩ := step_bne_taken_ex (regions := regions)
      (fetch_of_slice hslice (k := 74) (hfl _ (by decide)) pcf7) pcf7
      (by rw [hx12_f7, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
          rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
      (pcAt_br myBase rfl (by decide) (by decide))
    refine ⟨f8, (GuardedRunsLe.of_exact (hrun29.thenDo rf8)).mono (by decide) (by decide),
      by simpa only [hc1, ↓reduceIte] using pcf8, hmoAll.trans (MemOnlyIn.of_mem_eq mf8 _ _),
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [mf8]).trans hgetU_f7,
      (of8 .x10).trans hx10_f7, (of8 .x11).trans hx11_f7, (of8 .x12).trans hx12_f7,
      fun r h5 h6 h7 h10 h11 h12 h13 h14 h15 => (of8 r).trans (hoth_f7 r h5 h6 h7 h10 h11 h12 h13 h14 h15)⟩

/-- Exact 4-limb vector-add loop `[45..74]` across `k` entries (`30 * k` cyc). -/
private theorem add4Vec_spec {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base dstBase tmpBase k : Nat}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hDst : BufOk regions image dstBase (4 * k) true)
    (hTmp : BufOk regions image tmpBase (4 * k) false)
    (hDisj : dstBase + 32 * k ≤ tmpBase ∨ tmpBase + 32 * k ≤ dstBase)
    (hk1 : 1 ≤ k) (hkLt : k < 2 ^ 63) :
    ∀ rem idx (s : State),
      1 ≤ rem → idx + rem = k →
      s.pc = pcAt (myBase + 45) →
      s.getReg .x10 = BitVec.ofNat 64 (dstBase + 32 * idx) →
      s.getReg .x11 = BitVec.ofNat 64 (tmpBase + 32 * idx) →
      s.getReg .x12 = BitVec.ofNat 64 rem →
      ∃ sf : State,
        GuardedRunsLe regions image s sf (30 * rem) (30 * rem) ∧
        sf.pc = pcAt (myBase + 75) ∧
        MemOnlyIn s sf (dstBase + 32 * idx) (dstBase + 32 * k) ∧
        (∀ c, idx ≤ c → c < k →
          getU sf (dstBase + 32 * c) 4 = (getU s (dstBase + 32 * c) 4 + getU s (tmpBase + 32 * c) 4) % 2 ^ 256) ∧
        (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 → r ≠ .x13 → r ≠ .x14 → r ≠ .x15 →
          sf.getReg r = s.getReg r) := by
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro idx s _ hsum hpc hx10 hx11 hx12
    have hD64 : dstBase + 32 * k ≤ 2 ^ 64 := by have h := hDst.2.1; unfold MEMORY_BYTES at h; omega
    have hT64 : tmpBase + 32 * k ≤ 2 ^ 64 := by have h := hTmp.2.1; unfold MEMORY_BYTES at h; omega
    have hD1 := hDst.sub (off := 4 * idx) (n := 4) (by omega)
    have hT1 := hTmp.sub (off := 4 * idx) (n := 4) (by omega)
    have hD1' : BufOk regions image (dstBase + 32 * idx) 4 true := by
      simpa only [show 8 * (4 * idx) = 32 * idx by omega] using hD1
    have hT1' : BufOk regions image (tmpBase + 32 * idx) 4 false := by
      simpa only [show 8 * (4 * idx) = 32 * idx by omega] using hT1
    obtain ⟨s1, r1, pc1, hmo1, hget1, hx10_1, hx11_1, hx12_1, hoth1⟩ :=
      add4_one_step hslice hD1' hT1' (by rcases hDisj with h | h <;> [left; right] <;> omega)
        (by omega) (by omega) hpc hx10 hx11 hx12
    cases r with
    | zero =>
      simp only [Nat.zero_add, ↓reduceIte] at pc1
      refine ⟨s1, r1.mono (by omega) (by omega), pc1,
        fun a ha hnot => hmo1 a ha (by rcases hnot with h | h <;> [left; right] <;> omega),
        fun c hc1 hc2 => (by have heq : c = idx := (by omega); rw [heq]; exact hget1), hoth1⟩
    | succ r' =>
      have hne1 : r' + 1 + 1 ≠ 1 := by omega
      simp only [hne1, ↓reduceIte] at pc1
      obtain ⟨sf, rf, hpcf, hmof, hgetf, hothf⟩ :=
        ih (idx + 1) s1 (by omega) (by omega) pc1
          (by rw [hx10_1, show dstBase + 32 * idx + 32 = dstBase + 32 * (idx + 1) by omega])
          (by rw [hx11_1, show tmpBase + 32 * idx + 32 = tmpBase + 32 * (idx + 1) by omega])
          (by rw [hx12_1, show r' + 1 + 1 - 1 = r' + 1 by omega])
      have hmo1W : MemOnlyIn s s1 (dstBase + 32 * idx) (dstBase + 32 * k) :=
        fun a ha hnot => hmo1 a ha (by rcases hnot with h | h <;> [left; right] <;> omega)
      have hmofW : MemOnlyIn s1 sf (dstBase + 32 * idx) (dstBase + 32 * k) :=
        fun a ha hnot => hmof a ha (by rcases hnot with h | h <;> [left; right] <;> omega)
      have hmoAll : MemOnlyIn s sf (dstBase + 32 * idx) (dstBase + 32 * k) := hmo1W.trans hmofW
      refine ⟨sf, (r1.thenDo rf).mono (by omega) (by omega), hpcf, hmoAll, fun c hc1 hc2 => ?_,
        fun reg h5 h6 h7 h10 h11 h12 h13 h14 h15 =>
          (hothf reg h5 h6 h7 h10 h11 h12 h13 h14 h15).trans (hoth1 reg h5 h6 h7 h10 h11 h12 h13 h14 h15)⟩
      by_cases hceq : c = idx
      · subst hceq
        have hpres : getU sf (dstBase + 32 * c) 4 = getU s1 (dstBase + 32 * c) 4 :=
          getU_congr fun w hw => hmof _ (by omega) (Or.inl (by omega))
        rw [hpres, hget1]
      · rw [hgetf c (by omega) hc2]
        have h1 : getU s1 (dstBase + 32 * c) 4 = getU s (dstBase + 32 * c) 4 :=
          getU_congr fun w hw => hmo1 _ (by omega) (Or.inr (by omega))
        have h2 : getU s1 (tmpBase + 32 * c) 4 = getU s (tmpBase + 32 * c) 4 :=
          getU_congr fun w hw => hmo1 _ (by omega) (by rcases hDisj with h | h <;> [right; left] <;> omega)
        rw [h1, h2]

/-- **Master Specification of `injectSuperRowLastCode` (`93` instrs, `≤ 450,000` cyc):**
Computes exact superlattice last row `OFF_PB0[m-1][c] := (B_orig[m-1][c] + ∑_{j<m-1} B_orig[j][c] * ψ[j]) mod 2^256`,
rewrites `OFF_PSI_ARR` to `e_{m-1}`, preserves ALL `IsBabaiSaved` registers and all memory outside
`SuperRowWritten sb m k`! -/
private theorem superRow_chunk1 {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base sb m k ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (_hk1 : 1 ≤ k) (_hk65 : k ≤ 65)
    (hSaveBuf : BufOk regions image (sb + SUPER_SAVE_OFF) 7 true)
    (hsb64 : sb + 0x500000 < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) :
    ∃ a20 : State,
      GuardedRunsLe regions image s0 a20 22 22 ∧
      a20.pc = pcAt (myBase + 21) ∧
      MemOnlyIn s0 a20 (sb + 0x100) (sb + 0x138) ∧
      rdW a20 (sb + 256) = pcAt ret ∧
      rdW a20 (sb + 264) = s0.getReg .x8 ∧
      rdW a20 (sb + 272) = BitVec.ofNat 64 k ∧
      rdW a20 (sb + 280) = BitVec.ofNat 64 (sb + 0x001000 + 32 * (m - 1) * k) ∧
      rdW a20 (sb + 288) = BitVec.ofNat 64 (sb + 0x030000) ∧
      rdW a20 (sb + 296) = BitVec.ofNat 64 (sb + 0x464020) ∧
      rdW a20 (sb + 304) = BitVec.ofNat 64 (m - 1) ∧
      a20.getReg .x8 = BitVec.ofNat 64 sb ∧
      a20.getReg .x5 = BitVec.ofNat 64 (sb + 0x001000 + 32 * (m - 1) * k) ∧
      a20.getReg .x6 = BitVec.ofNat 64 (sb + 0x030000 + 32 * (m - 1) * k) ∧
      a20.getReg .x7 = BitVec.ofNat 64 (4 * k) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → a20.getReg r = s0.getReg r) := by
  have hfl : ∀ t < 93, t < (injectSuperRowLastCode myBase scalePB0Base).length := fun t ht => by
    rw [injectSuperRowLastCode_length]; exact ht
  set dstRow := sb + 0x001000 + 32 * (m - 1) * k
  -- Chunk 1 (`[0..20]`): 21 instructions, 22 cycles
  obtain ⟨a0, ra0, pca0, wa0, na0, oa0⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (hfl _ (by decide)) hpc) hpc hSaveBuf (i := 0) (by decide) (by rw [hx10, saveAddr_bv sb 0 256 rfl (by decide)])
  obtain ⟨a1, ra1, pca1, wa1, na1, oa1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (hfl _ (by decide)) pca0) pca0 hSaveBuf (i := 1) (by decide) (by rw [oa0, hx10, saveAddr_bv sb 1 264 rfl (by decide)])
  obtain ⟨a2, ra2, pca2, ma2, g8_a2, oa2⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 2) (hfl _ (by decide)) pca1) pca1 (by decide)
  have hx8_a2 : a2.getReg .x8 = BitVec.ofNat 64 sb := by rw [g8_a2, oa1, oa0, hx10, bv64_add_sext12_zero]
  obtain ⟨a3, ra3, pca3, wa3, na3, oa3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (hfl _ (by decide)) pca2) pca2 hSaveBuf (i := 2) (by decide) (by rw [hx8_a2, saveAddr_bv sb 2 272 rfl (by decide)])
  obtain ⟨a4, ra4, pca4, ma4, g13_a4, oa4⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 4) (hfl _ (by decide)) pca3) pca3 (by decide)
  rw [show myBase + 1 + 1 + 1 + 1 + 1 = myBase + 5 by omega] at pca4
  have hx13_a4 : a4.getReg .x13 = BitVec.ofNat 64 (m - 1) := by
    rw [g13_a4, oa3, oa2 .x11 (by decide), oa1, oa0, hx11]; exact bv64_add_neg1 (by omega) (by omega)
  obtain ⟨a5, ra5, pca5, wa5, na5, oa5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (hfl _ (by decide)) pca4) pca4 hSaveBuf (i := 6) (by decide) (by rw [oa4 .x8 (by decide), oa3, hx8_a2, saveAddr_bv sb 6 304 rfl (by decide)])
  obtain ⟨a6, ra6, pca6, ma6, g14_a6, oa6⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslice (k := 6) (hfl _ (by decide)) pca5) pca5 (by decide)
  obtain ⟨a7, ra7, pca7, ma7, g14_a7, oa7⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 7) (hfl _ (by decide)) pca6) pca6 (by decide)
  obtain ⟨a8, ra8, pca8, ma8, g5_a8, oa8⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 8) (hfl _ (by decide)) pca7) pca7 (by decide)
  rw [show myBase + 5 + 1 + 1 + 1 + 1 = myBase + 9 by omega] at pca8
  obtain ⟨a9, ra9, pca9, ma9, g5_a9, oa9⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 9) (hfl _ (by decide)) pca8) pca8 (by decide)
  obtain ⟨a10, ra10, pca10, ma10, g5_a10, oa10⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 10) (hfl _ (by decide)) pca9) pca9 (by decide)
  have hx8_a10 : a10.getReg .x8 = BitVec.ofNat 64 sb := by
    rw [oa10 .x8 (by decide), oa9 .x8 (by decide), oa8 .x8 (by decide), oa7 .x8 (by decide), oa6 .x8 (by decide), oa5, oa4 .x8 (by decide), oa3, hx8_a2]
  have hx14_a7 : a7.getReg .x14 = BitVec.ofNat 64 (32 * (m - 1) * k) := by
    rw [g14_a7, g14_a6, oa5 .x13, hx13_a4, oa5 .x12, oa4 .x12 (by decide), oa3 .x12, oa2 .x12 (by decide), oa1 .x12, oa0 .x12, hx12,
        bv64_mul_nat, show (5 : BitVec 6).toNat = 5 by decide, bv64_shl_nat _ _ (by decide)]
    congr 1; ring
  have hx5_a10 : a10.getReg .x5 = BitVec.ofNat 64 dstRow := by
    rw [g5_a10, g5_a9, oa8 .x8 (by decide), oa7 .x8 (by decide), oa6 .x8 (by decide), oa5, oa4 .x8 (by decide), oa3, hx8_a2,
        g5_a8, show (((BitVec.ofNat 20 0x1).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x1000 by decide,
        oa9 .x14 (by decide), oa8 .x14 (by decide), hx14_a7, bv64_add, bv64_add]
  obtain ⟨a11, ra11, pca11, wa11, na11, oa11⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 11) (hfl _ (by decide)) pca10) pca10 hSaveBuf (i := 3) (by decide) (by rw [hx8_a10, saveAddr_bv sb 3 280 rfl (by decide)])
  obtain ⟨a12, ra12, pca12, ma12, g6_a12, oa12⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 12) (hfl _ (by decide)) pca11) pca11 (by decide)
  rw [show myBase + 9 + 1 + 1 + 1 + 1 = myBase + 13 by omega] at pca12
  obtain ⟨a13, ra13, pca13, ma13, g6_a13, oa13⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 13) (hfl _ (by decide)) pca12) pca12 (by decide)
  have hx6_a13 : a13.getReg .x6 = BitVec.ofNat 64 (sb + 0x030000) := by
    rw [g6_a13, oa12 .x8 (by decide), oa11, hx8_a10, g6_a12,
        show (((BitVec.ofNat 20 0x30).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x030000 by decide, bv64_add]
  obtain ⟨a14, ra14, pca14, wa14, na14, oa14⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 14) (hfl _ (by decide)) pca13) pca13 hSaveBuf (i := 4) (by decide) (by rw [oa13 .x8 (by decide), oa12 .x8 (by decide), oa11, hx8_a10, saveAddr_bv sb 4 288 rfl (by decide)])
  obtain ⟨a15, ra15, pca15, ma15, g6_a15, oa15⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 15) (hfl _ (by decide)) pca14) pca14 (by decide)
  obtain ⟨a16, ra16, pca16, ma16, g7_a16, oa16⟩ := step_lui_ex (regions := regions) (fetch_of_slice hslice (k := 16) (hfl _ (by decide)) pca15) pca15 (by decide)
  rw [show myBase + 13 + 1 + 1 + 1 + 1 = myBase + 17 by omega] at pca16
  obtain ⟨a17, ra17, pca17, ma17, g7_a17, oa17⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 17) (hfl _ (by decide)) pca16) pca16 (by decide)
  obtain ⟨a18, ra18, pca18, ma18, g7_a18, oa18⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 18) (hfl _ (by decide)) pca17) pca17 (by decide)
  have hx8_a18 : a18.getReg .x8 = BitVec.ofNat 64 sb := by
    rw [oa18 .x8 (by decide), oa17 .x8 (by decide), oa16 .x8 (by decide), oa15 .x8 (by decide), oa14, oa13 .x8 (by decide), oa12 .x8 (by decide), oa11, hx8_a10]
  have hx7_a18 : a18.getReg .x7 = BitVec.ofNat 64 (sb + 0x464020) := by
    rw [g7_a18, g7_a17, oa16 .x8 (by decide), oa15 .x8 (by decide), oa14, oa13 .x8 (by decide), oa12 .x8 (by decide), oa11, hx8_a10,
        g7_a16, show (((BitVec.ofNat 20 0x464).zeroExtend 32 <<< 12).signExtend 64) = BitVec.ofNat 64 0x464000 by decide,
        bv64_add, Common.bv64_add_sext12_nat (by decide)]
  obtain ⟨a19, ra19, pca19, wa19, na19, oa19⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 19) (hfl _ (by decide)) pca18) pca18 hSaveBuf (i := 5) (by decide) (by rw [hx8_a18, saveAddr_bv sb 5 296 rfl (by decide)])
  obtain ⟨a20, ra20, pca20, ma20, g7_a20, oa20⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 20) (hfl _ (by decide)) pca19) pca19 (by decide)
  rw [show myBase + 17 + 1 + 1 + 1 + 1 = myBase + 21 by omega] at pca20
  have hrunC1 : GuardedRunsLe regions image s0 a20 22 22 :=
    (GuardedRunsLe.of_exact (((((ra0.thenDo ra1).thenDo (ra2.thenDo ra3)).thenDo ((ra4.thenDo ra5).thenDo (ra6.thenDo ra7))).thenDo
      (((ra8.thenDo ra9).thenDo (ra10.thenDo ra11)).thenDo ((ra12.thenDo ra13).thenDo (ra14.thenDo ra15)))).thenDo
      (((ra16.thenDo ra17).thenDo (ra18.thenDo ra19)).thenDo ra20))).mono (by decide) (by decide)
  have hmoC1 : MemOnlyIn s0 a20 (sb + 0x100) (sb + 0x138) := by
    have hsd : ∀ {sa sb1 : State} {i : Nat}, i < 7 →
        (∀ a < 2 ^ 64, a ≠ sb + SUPER_SAVE_OFF + 8 * i → rdW sb1 a = rdW sa a) →
        MemOnlyIn sa sb1 (sb + 0x100) (sb + 0x138) := fun hi hne a ha hnot =>
      hne a ha (by unfold SUPER_SAVE_OFF; rcases hnot with h | h <;> omega)
    exact (hsd (by decide) na0).trans ((hsd (by decide) na1).trans ((MemOnlyIn.of_mem_eq ma2 _ _).trans
      ((hsd (by decide) na3).trans ((MemOnlyIn.of_mem_eq ma4 _ _).trans ((hsd (by decide) na5).trans
      ((MemOnlyIn.of_mem_eq (ma10.trans (ma9.trans (ma8.trans (ma7.trans ma6)))) _ _).trans
      ((hsd (by decide) na11).trans ((MemOnlyIn.of_mem_eq (ma13.trans ma12) _ _).trans
      ((hsd (by decide) na14).trans ((MemOnlyIn.of_mem_eq (ma18.trans (ma17.trans (ma16.trans ma15))) _ _).trans
      ((hsd (by decide) na19).trans (MemOnlyIn.of_mem_eq ma20 _ _))))))))))))
  have hS0 : rdW a20 (sb + 256) = pcAt ret := by
    have hlt : sb + 256 < 2 ^ 64 := by omega
    have h1 : rdW a20 (sb + 256) = rdW a19 (sb + 256) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1, na19 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h2 : rdW a18 (sb + 256) = rdW a14 (sb + 256) := by unfold rdW MachineState.getMem; rw [ma18, ma17, ma16, ma15]
    rw [h2, na14 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h3 : rdW a13 (sb + 256) = rdW a11 (sb + 256) := by unfold rdW MachineState.getMem; rw [ma13, ma12]
    rw [h3, na11 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h4 : rdW a10 (sb + 256) = rdW a5 (sb + 256) := by unfold rdW MachineState.getMem; rw [ma10, ma9, ma8, ma7, ma6]
    rw [h4, na5 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h5 : rdW a4 (sb + 256) = rdW a3 (sb + 256) := by unfold rdW MachineState.getMem; rw [ma4]
    rw [h5, na3 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h6 : rdW a2 (sb + 256) = rdW a1 (sb + 256) := by unfold rdW MachineState.getMem; rw [ma2]
    rw [h6, na1 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    simpa only [SUPER_SAVE_OFF, Nat.mul_zero, Nat.add_zero] using wa0.trans hra
  have hS1 : rdW a20 (sb + 264) = s0.getReg .x8 := by
    have hlt : sb + 264 < 2 ^ 64 := by omega
    have h1 : rdW a20 (sb + 264) = rdW a19 (sb + 264) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1, na19 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h2 : rdW a18 (sb + 264) = rdW a14 (sb + 264) := by unfold rdW MachineState.getMem; rw [ma18, ma17, ma16, ma15]
    rw [h2, na14 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h3 : rdW a13 (sb + 264) = rdW a11 (sb + 264) := by unfold rdW MachineState.getMem; rw [ma13, ma12]
    rw [h3, na11 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h4 : rdW a10 (sb + 264) = rdW a5 (sb + 264) := by unfold rdW MachineState.getMem; rw [ma10, ma9, ma8, ma7, ma6]
    rw [h4, na5 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h5 : rdW a4 (sb + 264) = rdW a3 (sb + 264) := by unfold rdW MachineState.getMem; rw [ma4]
    rw [h5, na3 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h6 : rdW a2 (sb + 264) = rdW a1 (sb + 264) := by unfold rdW MachineState.getMem; rw [ma2]
    rw [h6]; simpa only [SUPER_SAVE_OFF, Nat.mul_one] using wa1.trans (oa0 .x8)
  have hS2 : rdW a20 (sb + 272) = BitVec.ofNat 64 k := by
    have hlt : sb + 272 < 2 ^ 64 := by omega
    have h1 : rdW a20 (sb + 272) = rdW a19 (sb + 272) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1, na19 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h2 : rdW a18 (sb + 272) = rdW a14 (sb + 272) := by unfold rdW MachineState.getMem; rw [ma18, ma17, ma16, ma15]
    rw [h2, na14 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h3 : rdW a13 (sb + 272) = rdW a11 (sb + 272) := by unfold rdW MachineState.getMem; rw [ma13, ma12]
    rw [h3, na11 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h4 : rdW a10 (sb + 272) = rdW a5 (sb + 272) := by unfold rdW MachineState.getMem; rw [ma10, ma9, ma8, ma7, ma6]
    rw [h4, na5 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h5 : rdW a4 (sb + 272) = rdW a3 (sb + 272) := by unfold rdW MachineState.getMem; rw [ma4]
    rw [h5]; simpa only [SUPER_SAVE_OFF] using wa3.trans ((oa2 .x12 (by decide)).trans ((oa1 .x12).trans ((oa0 .x12).trans hx12)))
  have hS3 : rdW a20 (sb + 280) = BitVec.ofNat 64 dstRow := by
    have hlt : sb + 280 < 2 ^ 64 := by omega
    have h1 : rdW a20 (sb + 280) = rdW a19 (sb + 280) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1, na19 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h2 : rdW a18 (sb + 280) = rdW a14 (sb + 280) := by unfold rdW MachineState.getMem; rw [ma18, ma17, ma16, ma15]
    rw [h2, na14 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h3 : rdW a13 (sb + 280) = rdW a11 (sb + 280) := by unfold rdW MachineState.getMem; rw [ma13, ma12]
    rw [h3]; simpa only [SUPER_SAVE_OFF] using wa11.trans hx5_a10
  have hS4 : rdW a20 (sb + 288) = BitVec.ofNat 64 (sb + 0x030000) := by
    have hlt : sb + 288 < 2 ^ 64 := by omega
    have h1 : rdW a20 (sb + 288) = rdW a19 (sb + 288) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1, na19 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h2 : rdW a18 (sb + 288) = rdW a14 (sb + 288) := by unfold rdW MachineState.getMem; rw [ma18, ma17, ma16, ma15]
    rw [h2]; simpa only [SUPER_SAVE_OFF] using wa14.trans hx6_a13
  have hS5 : rdW a20 (sb + 296) = BitVec.ofNat 64 (sb + 0x464020) := by
    have h1 : rdW a20 (sb + 296) = rdW a19 (sb + 296) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1]; simpa only [SUPER_SAVE_OFF] using wa19.trans hx7_a18
  have hS6 : rdW a20 (sb + 304) = BitVec.ofNat 64 (m - 1) := by
    have hlt : sb + 304 < 2 ^ 64 := by omega
    have h1 : rdW a20 (sb + 304) = rdW a19 (sb + 304) := by unfold rdW MachineState.getMem; rw [ma20]
    rw [h1, na19 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h2 : rdW a18 (sb + 304) = rdW a14 (sb + 304) := by unfold rdW MachineState.getMem; rw [ma18, ma17, ma16, ma15]
    rw [h2, na14 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h3 : rdW a13 (sb + 304) = rdW a11 (sb + 304) := by unfold rdW MachineState.getMem; rw [ma13, ma12]
    rw [h3, na11 _ hlt (by unfold SUPER_SAVE_OFF; omega)]
    have h4 : rdW a10 (sb + 304) = rdW a5 (sb + 304) := by unfold rdW MachineState.getMem; rw [ma10, ma9, ma8, ma7, ma6]
    rw [h4]; simpa only [SUPER_SAVE_OFF] using wa5.trans hx13_a4
  have hx8_a20 : a20.getReg .x8 = BitVec.ofNat 64 sb := by rw [oa20 .x8 (by decide), oa19, hx8_a18]
  have hx5_a20 : a20.getReg .x5 = BitVec.ofNat 64 dstRow := by
    rw [oa20 .x5 (by decide), oa19, oa18 .x5 (by decide), oa17 .x5 (by decide), oa16 .x5 (by decide), oa15 .x5 (by decide),
        oa14, oa13 .x5 (by decide), oa12 .x5 (by decide), oa11, hx5_a10]
  have hx6_a20 : a20.getReg .x6 = BitVec.ofNat 64 (sb + 0x030000 + 32 * (m - 1) * k) := by
    rw [oa20 .x6 (by decide), oa19 .x6, oa18 .x6 (by decide), oa17 .x6 (by decide), oa16 .x6 (by decide), g6_a15,
        oa14 .x6, hx6_a13, oa14 .x14, oa13 .x14 (by decide), oa12 .x14 (by decide), oa11 .x14, oa10 .x14 (by decide),
        oa9 .x14 (by decide), oa8 .x14 (by decide), hx14_a7, bv64_add]
  have hx7_a20 : a20.getReg .x7 = BitVec.ofNat 64 (4 * k) := by
    rw [g7_a20, oa19, oa18 .x12 (by decide), oa17 .x12 (by decide), oa16 .x12 (by decide), oa15 .x12 (by decide),
        oa14, oa13 .x12 (by decide), oa12 .x12 (by decide), oa11, oa10 .x12 (by decide), oa9 .x12 (by decide),
        oa8 .x12 (by decide), oa7 .x12 (by decide), oa6 .x12 (by decide), oa5, oa4 .x12 (by decide), oa3,
        oa2 .x12 (by decide), oa1, oa0, hx12, show (2 : BitVec 6).toNat = 2 by decide, bv64_shl_nat _ _ (by decide)]
    congr 1; ring
  have hsav_a20 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → a20.getReg r = s0.getReg r := fun r hr h1 h8 => by
    have hne := isBabaiSaved_ne_superTemps hr h1 h8
    exact (oa20 r hne.2.2.1).trans ((oa19 r).trans ((oa18 r hne.2.2.1).trans ((oa17 r hne.2.2.1).trans ((oa16 r hne.2.2.1).trans
      ((oa15 r hne.2.1).trans ((oa14 r).trans ((oa13 r hne.2.1).trans ((oa12 r hne.2.1).trans ((oa11 r).trans
      ((oa10 r hne.1).trans ((oa9 r hne.1).trans ((oa8 r hne.1).trans ((oa7 r hne.2.2.2.2.2.2.2.1).trans
      ((oa6 r hne.2.2.2.2.2.2.2.1).trans ((oa5 r).trans ((oa4 r hne.2.2.2.2.2.2.1).trans ((oa3 r).trans
      ((oa2 r h8).trans ((oa1 r).trans (oa0 r))))))))))))))))))))
  exact ⟨a20, hrunC1, pca20, hmoC1, hS0, hS1, hS2, hS3, hS4, hS5, hS6, hx8_a20, hx5_a20, hx6_a20, hx7_a20, hsav_a20⟩

private theorem superRow_chunk12 {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base sb m k ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hSaveBuf : BufOk regions image (sb + SUPER_SAVE_OFF) 7 true)
    (hPB0Last : BufOk regions image (sb + 0x001000 + 32 * (m - 1) * k) (4 * k) true)
    (hBOrig   : BufOk regions image (sb + 0x030000) (4 * m * k) false)
    (hsb64 : sb + 0x500000 < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) :
    ∃ b1 : State,
      GuardedRunsLe regions image s0 b1 (23 + 24 * k) (23 + 24 * k) ∧
      b1.pc = pcAt (myBase + 28) ∧
      MemExcept s0 b1 (fun a => (sb + 0x100 ≤ a ∧ a < sb + 0x138) ∨
        (sb + 0x001000 + 32 * (m - 1) * k ≤ a ∧ a < sb + 0x001000 + 32 * m * k)) ∧
      b1.getReg .x8 = BitVec.ofNat 64 sb ∧
      rdW b1 (sb + 256) = pcAt ret ∧
      rdW b1 (sb + 264) = s0.getReg .x8 ∧
      rdW b1 (sb + 272) = BitVec.ofNat 64 k ∧
      rdW b1 (sb + 280) = BitVec.ofNat 64 (sb + 0x001000 + 32 * (m - 1) * k) ∧
      rdW b1 (sb + 288) = BitVec.ofNat 64 (sb + 0x030000) ∧
      rdW b1 (sb + 296) = BitVec.ofNat 64 (sb + 0x464020) ∧
      rdW b1 (sb + 304) = BitVec.ofNat 64 (m - 1) ∧
      (∀ c < k, getU b1 (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
        (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range 0, getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → b1.getReg r = s0.getReg r) := by
  have hfl : ∀ t < 93, t < (injectSuperRowLastCode myBase scalePB0Base).length := fun t ht => by
    rw [injectSuperRowLastCode_length]; exact ht
  have hmk : m * k ≤ 4225 := Nat.mul_le_mul hm65 hk65
  have hm1k : (m - 1) * k ≤ 4225 := le_trans (Nat.mul_le_mul_right k (by omega)) hmk
  set dstRow := sb + 0x001000 + 32 * (m - 1) * k
  obtain ⟨a20, hrunC1, pca20, hmoC1, hS0, hS1, hS2, hS3, hS4, hS5, hS6, hx8_a20, hx5_a20, hx6_a20, hx7_a20, hsav_a20⟩ :=
    superRow_chunk1 hslice hm1 hm65 hk1 hk65 hSaveBuf hsb64 hpc hra hx10 hx11 hx12
  -- Chunk 2 (`[21..27]`): copy row `m - 1` (`4 * k` words, `1 + 24 * k` cyc)
  obtain ⟨b0, rb0, pcb0, mb0, ob0⟩ := step_beq_nt_ex (regions := regions)
    (fetch_of_slice hslice (k := 21) (hfl _ (by decide)) pca20) pca20
    (by rw [hx7_a20, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
  rw [show myBase + 21 + 1 = myBase + 22 by omega] at pcb0
  have hBOrigLast : BufOk regions image (sb + 0x030000 + 32 * (m - 1) * k) (4 * k) false := by
    have h1 := hBOrig.sub (off := 4 * (m - 1) * k) (n := 4 * k) (by
      have : 4 * (m - 1) * k + 4 * k = 4 * m * k := by
        rw [show 4 * (m - 1) * k + 4 * k = 4 * ((m - 1) + 1) * k by ring, Nat.sub_add_cancel hm1]
      clear * - this; omega)
    simpa only [show 8 * (4 * (m - 1) * k) = 32 * (m - 1) * k by ring] using h1
  obtain ⟨b1, rb1, pcb1, hmoB1, hcopyB1, hothB1⟩ :=
    copyLoop_spec hslice hPB0Last hBOrigLast (Or.inl (by dsimp only [dstRow]; clear * - hk65; omega))
      (4 * k) 0 b0 (Nat.zero_add _) (by simp only [show 4 * k ≠ 0 by omega, ↓reduceIte]; exact pcb0)
      (by rw [ob0 .x5, hx5_a20]; simp only [Nat.mul_zero, Nat.add_zero]; rfl)
      (by rw [ob0 .x6, hx6_a20]; simp only [Nat.mul_zero, Nat.add_zero])
      (by rw [ob0 .x7, hx7_a20]) (fun _ h => absurd h (Nat.not_lt_zero _))
  have hrunC2 : GuardedRunsLe regions image s0 b1 (23 + 24 * k) (23 + 24 * k) :=
    ((hrunC1.thenDo (GuardedRunsLe.of_exact rb0)).thenDo rb1).mono (by clear * -; omega) (by clear * -; omega)
  have hmeB1 : MemExcept s0 b1 (fun a => (sb + 0x100 ≤ a ∧ a < sb + 0x138) ∨
      (sb + 0x001000 + 32 * (m - 1) * k ≤ a ∧ a < sb + 0x001000 + 32 * m * k)) :=
    (memOnlyIn_to_memExcept hmoC1 fun a h1 h2 => Or.inl ⟨h1, h2⟩).trans
      ((MemExcept.of_mem_eq mb0 _).trans (memOnlyIn_to_memExcept hmoB1 fun a h1 h2 => Or.inr (by
        have h3 : 32 * (m - 1) * k + 8 * (4 * k) = 32 * m * k := by
          rw [show 32 * (m - 1) * k + 8 * (4 * k) = 32 * ((m - 1) + 1) * k by ring, Nat.sub_add_cancel hm1]
        dsimp only [dstRow] at h1 h2; exact ⟨h1, by clear * - h2 h3; omega⟩)))
  have hSaveB1 : ∀ i < 7, rdW b1 (sb + (256 + 8 * i)) = rdW a20 (sb + (256 + 8 * i)) := fun i hi => by
    have h1 : rdW b1 (sb + (256 + 8 * i)) = rdW b0 (sb + (256 + 8 * i)) :=
      hmoB1 _ (by clear * - hsb64 hi; omega) (Or.inl (by dsimp only [dstRow]; clear * - hi; omega))
    rw [h1]; unfold rdW MachineState.getMem; rw [mb0]
  have hx8_b1 : b1.getReg .x8 = BitVec.ofNat 64 sb := (hothB1 .x8 (by decide) (by decide) (by decide) (by decide)).trans ((ob0 .x8).trans hx8_a20)
  have hsav_b1 : ∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → b1.getReg r = s0.getReg r := fun r hr h1 h8 => by
    have hne := isBabaiSaved_ne_superTemps hr h1 h8
    exact (hothB1 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.2.2.2.2.1).trans ((ob0 r).trans (hsav_a20 r hr h1 h8))
  -- Chunk 3 (`[28..83]`): outer loop induction over `jRem = m - 1` down to `0`
  have hCopyInit : ∀ c < k, getU b1 (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
      (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
       ∑ j ∈ Finset.range 0, getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256 := by
    intro c hc
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
    have hlt256 : getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 < 2 ^ 256 := by
      have h := getU_lt s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4
      rw [show 64 * 4 = 256 by decide] at h; exact h
    rw [Nat.mod_eq_of_lt hlt256, getU4_expand, getU4_expand]
    have hwEq : ∀ t < 4, rdW b1 (sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * t) =
        rdW s0 (sb + 0x030000 + 32 * ((m - 1) * k + c) + 8 * t) := fun t ht => by
      have hc1 := hcopyB1 (4 * c + t) (by omega)
      have ha1 : dstRow + 8 * (4 * c + t) = sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * t := by dsimp only [dstRow]; ring
      have ha2 : sb + 0x030000 + 32 * (m - 1) * k + 8 * (4 * c + t) = sb + 0x030000 + 32 * ((m - 1) * k + c) + 8 * t := by ring
      rw [← ha1, hc1, ha2]; unfold rdW MachineState.getMem; rw [mb0]
      have hlt_a : sb + 0x030000 + 32 * ((m - 1) * k + c) + 8 * t < 2 ^ 64 := by
        clear * - hsb64 hm1k hc hk65 ht; omega
      have hge_a : sb + 0x138 ≤ sb + 0x030000 + 32 * ((m - 1) * k + c) + 8 * t := by clear * -; omega
      exact hmoC1 _ hlt_a (Or.inr hge_a)
    have h0 := hwEq 0 (by decide); have h1 := hwEq 1 (by decide)
    have h2 := hwEq 2 (by decide); have h3 := hwEq 3 (by decide)
    simp only [Nat.mul_zero, Nat.add_zero] at h0
    simp only [Nat.mul_one] at h1
    rw [h0, h1, h2, h3]
  exact ⟨b1, hrunC2, pcb1, hmeB1, hx8_b1,
    (hSaveB1 0 (by decide)).trans hS0, (hSaveB1 1 (by decide)).trans hS1,
    (hSaveB1 2 (by decide)).trans hS2, (hSaveB1 3 (by decide)).trans hS3,
    (hSaveB1 4 (by decide)).trans hS4, (hSaveB1 5 (by decide)).trans hS5,
    (hSaveB1 6 (by decide)).trans hS6, hCopyInit, hsav_b1⟩

private theorem superRow_outerLoop {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base sb m k ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hScale : SliceAt image scalePB0Base scalePB0Code)
    (hJalLo : -(1048576 : Int) ≤ 4 * ((scalePB0Base : Int) - ((myBase + 34 : Nat) : Int)))
    (hJalHi : 4 * ((scalePB0Base : Int) - ((myBase + 34 : Nat) : Int)) < 1048576)
    (hMyHi : myBase + 93 < 2 ^ 17)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hSaveBuf : BufOk regions image (sb + SUPER_SAVE_OFF) 7 true)
    (hTmpBuf  : BufOk regions image (sb + SUPER_TMP_OFF) (4 * k) true)
    (hPB0Last : BufOk regions image (sb + 0x001000 + 32 * (m - 1) * k) (4 * k) true)
    (hBOrig   : BufOk regions image (sb + 0x030000) (4 * m * k) false)
    (hPsiBuf  : BufOk regions image (sb + 0x464020) (4 * m) true)
    (hsb64 : sb + 0x500000 < 2 ^ 64) :
    ∀ rem jIdx (s : State),
      1 ≤ rem → jIdx + rem = m - 1 →
      s.pc = pcAt (myBase + 30) →
      s.getReg .x8 = BitVec.ofNat 64 sb →
      rdW s (sb + 256) = pcAt ret →
      rdW s (sb + 264) = s0.getReg .x8 →
      rdW s (sb + 272) = BitVec.ofNat 64 k →
      rdW s (sb + 280) = BitVec.ofNat 64 (sb + 0x001000 + 32 * (m - 1) * k) →
      rdW s (sb + 288) = BitVec.ofNat 64 (sb + 0x030000 + 32 * jIdx * k) →
      rdW s (sb + 296) = BitVec.ofNat 64 (sb + 0x464020 + 32 * jIdx) →
      rdW s (sb + 304) = BitVec.ofNat 64 rem →
      (∀ t < m * k, getU s (sb + 0x030000 + 32 * t) 4 = getU s0 (sb + 0x030000 + 32 * t) 4) →
      (∀ t, jIdx ≤ t → t < m - 1 → getU s (sb + 0x464020 + 32 * t) 4 = getU s0 (sb + 0x464020 + 32 * t) 4 ∧
        rdW s (sb + 0x464020 + 32 * t + 24) = 0#64) →
      (∀ t < jIdx, getU s (sb + 0x464020 + 32 * t) 4 = 0) →
      (∀ c < k, getU s (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
        (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range jIdx, getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256) →
      ∃ sf : State,
        GuardedRunsLe regions image s sf (rem * (96 * k + 35)) (rem * (96 * k + 35)) ∧
        sf.pc = pcAt (myBase + 84) ∧
        MemExcept s sf (SuperRowWritten sb m k) ∧
        sf.getReg .x8 = BitVec.ofNat 64 sb ∧
        rdW sf (sb + 256) = pcAt ret ∧
        rdW sf (sb + 264) = s0.getReg .x8 ∧
        rdW sf (sb + 296) = BitVec.ofNat 64 (sb + 0x464020 + 32 * (m - 1)) ∧
        (∀ t < m - 1, getU sf (sb + 0x464020 + 32 * t) 4 = 0) ∧
        (∀ c < k, getU sf (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
          (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
           ∑ j ∈ Finset.range (m - 1), getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256) ∧
        (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → sf.getReg r = s.getReg r) := by
  have hfl : ∀ t < 93, t < (injectSuperRowLastCode myBase scalePB0Base).length := fun t ht => by
    rw [injectSuperRowLastCode_length]; exact ht
  have hmk : m * k ≤ 4225 := Nat.mul_le_mul hm65 hk65
  have h32mk : 32 * m * k ≤ 135200 := by rw [Nat.mul_assoc]; clear * - hmk; omega
  have hm1k : (m - 1) * k ≤ 4225 := le_trans (Nat.mul_le_mul_right k (by omega)) hmk
  have h32m1k : 32 * (m - 1) * k ≤ 135200 := by rw [Nat.mul_assoc]; clear * - hm1k; omega
  set dstRow := sb + 0x001000 + 32 * (m - 1) * k
  intro rem
  induction rem with
  | zero => intro _ _ h1; omega
  | succ r ih =>
    intro jIdx s _ hsum hpc hx8 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hBOrigS hPsiHi hPsiLo hAccS
    -- `[30..34]`: setup and call `scalePB0`
    obtain ⟨d0, rd0, pcd0, md0, g10_d0, od0⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 30) (hfl _ (by decide)) hpc) hpc (by decide)
    obtain ⟨d1, rd1, pcd1, md1, g11_d1, od1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 31) (hfl _ (by decide)) pcd0) pcd0 hSaveBuf.toRead (i := 4) (by decide) (by rw [od0 .x8 (by decide), hx8, saveAddr_bv sb 4 288 rfl (by decide)]) (by decide)
    obtain ⟨d2, rd2, pcd2, md2, g12_d2, od2⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 32) (hfl _ (by decide)) pcd1) pcd1 hSaveBuf.toRead (i := 5) (by decide) (by rw [od1 .x8 (by decide), od0 .x8 (by decide), hx8, saveAddr_bv sb 5 296 rfl (by decide)]) (by decide)
    obtain ⟨d3, rd3, pcd3, md3, g13_d3, od3⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 33) (hfl _ (by decide)) pcd2) pcd2 hSaveBuf.toRead (i := 2) (by decide) (by rw [od2 .x8 (by decide), od1 .x8 (by decide), od0 .x8 (by decide), hx8, saveAddr_bv sb 2 272 rfl (by decide)]) (by decide)
    rw [show myBase + 30 + 1 + 1 + 1 + 1 = myBase + 34 by omega] at pcd3
    obtain ⟨d4, rd4, pcd4, md4, g1_d4, od4⟩ := step_jal_ex (regions := regions) (idx := myBase + 34) (target := scalePB0Base)
      (fetch_of_slice hslice (k := 34) (hfl _ (by decide)) pcd3) pcd3
      (by simpa only [Nat.zero_add] using pcAt_add_signExtend21_rel (base := 0) hJalLo hJalHi) (by decide)
    have hmd4 : d4.mem = s.mem := md4.trans (md3.trans (md2.trans (md1.trans md0)))
    have hBOrigRow : BufOk regions image (sb + 0x030000 + 32 * jIdx * k) (4 * k) false := by
      have h1 := hBOrig.sub (off := 4 * jIdx * k) (n := 4 * k) (by
        have : 4 * jIdx * k + 4 * k = 4 * (jIdx + 1) * k := by ring
        have : 4 * (jIdx + 1) * k ≤ 4 * m * k := Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 (by omega))
        omega)
      simpa only [show 8 * (4 * jIdx * k) = 32 * jIdx * k by ring] using h1
    have hPsi1 : BufOk regions image (sb + 0x464020 + 32 * jIdx) 4 true := by
      have h1 := hPsiBuf.sub (off := 4 * jIdx) (n := 4) (by omega)
      simpa only [show 8 * (4 * jIdx) = 32 * jIdx by omega] using h1
    have hTmpEnd : sb + SUPER_TMP_OFF + 32 * k ≤ sb + 0x960 := by unfold SUPER_TMP_OFF; omega
    obtain ⟨e0, re0, pce0, hmoE0, hscE0, hsavE0⟩ :=
      scalePB0_spec (regions := regions) (ret := myBase + 35) hScale hTmpBuf hBOrigRow hPsi1.toRead
        (Or.inl (by unfold SUPER_TMP_OFF; omega)) (Or.inl (by unfold SUPER_TMP_OFF; omega))
        (by omega) (by unfold rdW MachineState.getMem; rw [hmd4]; exact (hPsiHi jIdx le_rfl (by omega)).2)
        (by omega) pcd4 g1_d4
        (by rw [od4 .x10 (by decide), od3 .x10 (by decide), od2 .x10 (by decide), od1 .x10 (by decide), g10_d0, hx8, Common.bv64_add_sext12_nat (by decide)]; rfl)
        (by rw [od4 .x11 (by decide), od3 .x11 (by decide), od2 .x11 (by decide), g11_d1]; unfold rdW MachineState.getMem; rw [md0]; rw [show sb + SUPER_SAVE_OFF + 8 * 4 = sb + 288 by unfold SUPER_SAVE_OFF; omega]; exact hs4)
        (by rw [od4 .x12 (by decide), od3 .x12 (by decide), g12_d2]; unfold rdW MachineState.getMem; rw [md1, md0]; rw [show sb + SUPER_SAVE_OFF + 8 * 5 = sb + 296 by unfold SUPER_SAVE_OFF; omega]; exact hs5)
        (by rw [od4 .x13 (by decide), g13_d3]; unfold rdW MachineState.getMem; rw [md2, md1, md0]; rw [show sb + SUPER_SAVE_OFF + 8 * 2 = sb + 272 by unfold SUPER_SAVE_OFF; omega]; exact hs2)
    have hx8_e0 : e0.getReg .x8 = BitVec.ofNat 64 sb :=
      (hsavE0 .x8 (by decide)).trans ((od4 .x8 (by decide)).trans ((od3 .x8 (by decide)).trans ((od2 .x8 (by decide)).trans ((od1 .x8 (by decide)).trans ((od0 .x8 (by decide)).trans hx8)))))
    have hSaveE0 : ∀ a, sb + 256 ≤ a → a < sb + 312 → rdW e0 a = rdW s a := fun a h1 h2 =>
      (hmoE0 a (by omega) (Or.inl (by unfold SUPER_TMP_OFF; omega))).trans (by unfold rdW MachineState.getMem; rw [hmd4])
    -- `[35..41]`: zero `psi[jIdx]` and advance `psiPtr`
    obtain ⟨z0, rz0, pcz0, mz0, g6_z0, oz0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 35) (hfl _ (by decide)) pce0) pce0 hSaveBuf.toRead (i := 5) (by decide) (by rw [hx8_e0, saveAddr_bv sb 5 296 rfl (by decide)]) (by decide)
    have hx6_z0 : z0.getReg .x6 = BitVec.ofNat 64 (sb + 0x464020 + 32 * jIdx) := by
      rw [g6_z0, show sb + SUPER_SAVE_OFF + 8 * 5 = sb + 296 by unfold SUPER_SAVE_OFF; omega, hSaveE0 _ (by omega) (by omega), hs5]
    obtain ⟨z1, rz1, pcz1, wz1, nz1, oz1⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 36) (hfl _ (by decide)) pcz0) pcz0 hPsi1 (i := 0) (by decide) (by rw [hx6_z0, bv64_add_sext12_zero]; simp only [Nat.mul_zero, Nat.add_zero])
    obtain ⟨z2, rz2, pcz2, wz2, nz2, oz2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 37) (hfl _ (by decide)) pcz1) pcz1 hPsi1 (i := 1) (by decide) (by rw [oz1, hx6_z0, Common.bv64_add_sext12_nat (by decide)])
    obtain ⟨z3, rz3, pcz3, wz3, nz3, oz3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 38) (hfl _ (by decide)) pcz2) pcz2 hPsi1 (i := 2) (by decide) (by rw [oz2, oz1, hx6_z0, Common.bv64_add_sext12_nat (by decide)])
    obtain ⟨z4, rz4, pcz4, wz4, nz4, oz4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 39) (hfl _ (by decide)) pcz3) pcz3 hPsi1 (i := 3) (by decide) (by rw [oz3, oz2, oz1, hx6_z0, Common.bv64_add_sext12_nat (by decide)])
    rw [show myBase + 35 + 1 + 1 + 1 + 1 + 1 = myBase + 40 by omega] at pcz4
    obtain ⟨z5, rz5, pcz5, mz5, g6_z5, oz5⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 40) (hfl _ (by decide)) pcz4) pcz4 (by decide)
    have hx8_z5 : z5.getReg .x8 = BitVec.ofNat 64 sb := by rw [oz5 .x8 (by decide), oz4, oz3, oz2, oz1, oz0 .x8 (by decide), hx8_e0]
    obtain ⟨z6, rz6, pcz6, wz6, nz6, oz6⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 41) (hfl _ (by decide)) pcz5) pcz5 hSaveBuf (i := 5) (by decide) (by rw [hx8_z5, saveAddr_bv sb 5 296 rfl (by decide)])
    -- `[42..44]`: load `dstRowPtr, tmpRow, k`
    obtain ⟨z7, rz7, pcz7, mz7, g10_z7, oz7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 42) (hfl _ (by decide)) pcz6) pcz6 hSaveBuf.toRead (i := 3) (by decide) (by rw [oz6, hx8_z5, saveAddr_bv sb 3 280 rfl (by decide)]) (by decide)
    obtain ⟨z8, rz8, pcz8, mz8, g11_z8, oz8⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 43) (hfl _ (by decide)) pcz7) pcz7 (by decide)
    obtain ⟨z9, rz9, pcz9, mz9, g12_z9, oz9⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 44) (hfl _ (by decide)) pcz8) pcz8 hSaveBuf.toRead (i := 2) (by decide) (by rw [oz8 .x8 (by decide), oz7 .x8 (by decide), oz6, hx8_z5, saveAddr_bv sb 2 272 rfl (by decide)]) (by decide)
    rw [show myBase + 40 + 1 + 1 + 1 + 1 + 1 = myBase + 45 by omega] at pcz9
    have hmz96 : z9.mem = z6.mem := mz9.trans (mz8.trans mz7)
    have hmoZ4 : MemOnlyIn e0 z4 (sb + 0x464020 + 32 * jIdx) (sb + 0x464020 + 32 * jIdx + 32) := by
      have hsd : ∀ {sa sb1 : State} {i : Nat}, i < 4 →
          (∀ a < 2 ^ 64, a ≠ sb + 0x464020 + 32 * jIdx + 8 * i → rdW sb1 a = rdW sa a) →
          MemOnlyIn sa sb1 (sb + 0x464020 + 32 * jIdx) (sb + 0x464020 + 32 * jIdx + 32) := fun hi hne a ha hnot =>
        hne a ha (by rcases hnot with h | h <;> omega)
      exact (MemOnlyIn.of_mem_eq mz0 _ _).trans ((hsd (by decide) nz1).trans ((hsd (by decide) nz2).trans ((hsd (by decide) nz3).trans (hsd (by decide) nz4))))
    have hmoZ9_e0 : ∀ a < 2 ^ 64, a ≠ sb + 296 →
        (a < sb + 0x464020 + 32 * jIdx ∨ sb + 0x464020 + 32 * jIdx + 32 ≤ a) → rdW z9 a = rdW e0 a := fun a ha h296 hpsi => by
      have h1 : rdW z9 a = rdW z6 a := by unfold rdW MachineState.getMem; rw [hmz96]
      rw [h1, nz6 a ha (by unfold SUPER_SAVE_OFF; omega)]
      have h2 : rdW z5 a = rdW z4 a := by unfold rdW MachineState.getMem; rw [mz5]
      rw [h2]; exact hmoZ4 a ha hpsi
    have hpsiZero_z9 : getU z9 (sb + 0x464020 + 32 * jIdx) 4 = 0 := by
      rw [getU4_expand]
      have hEq : ∀ i < 4, rdW z9 (sb + 0x464020 + 32 * jIdx + 8 * i) = 0#64 := fun i hi => by
        have h1 : rdW z9 (sb + 0x464020 + 32 * jIdx + 8 * i) = rdW z6 (sb + 0x464020 + 32 * jIdx + 8 * i) := by unfold rdW MachineState.getMem; rw [hmz96]
        rw [h1, nz6 _ (by omega) (by unfold SUPER_SAVE_OFF; omega)]
        have h2 : rdW z5 (sb + 0x464020 + 32 * jIdx + 8 * i) = rdW z4 (sb + 0x464020 + 32 * jIdx + 8 * i) := by unfold rdW MachineState.getMem; rw [mz5]
        rw [h2]
        interval_cases i
        · rw [nz4 _ (by omega) (by omega), nz3 _ (by omega) (by omega), nz2 _ (by omega) (by omega), wz1, getReg_x0]
        · rw [nz4 _ (by omega) (by omega), nz3 _ (by omega) (by omega), wz2, getReg_x0]
        · rw [nz4 _ (by omega) (by omega), wz3, getReg_x0]
        · rw [wz4, getReg_x0]
      have h0 := hEq 0 (by decide); have h1 := hEq 1 (by decide); have h2 := hEq 2 (by decide); have h3 := hEq 3 (by decide)
      rw [Nat.mul_zero, Nat.add_zero] at h0; rw [Nat.mul_one] at h1
      rw [h0, h1, h2, h3]; rfl
    -- `[45..74]`: call `add4Vec_spec` (`30 * k` cyc)
    obtain ⟨w0, rw0, pcw0, hmoW0, haddW0, hothW0⟩ :=
      add4Vec_spec hslice hPB0Last hTmpBuf.toRead (Or.inr (by dsimp only [dstRow]; unfold SUPER_TMP_OFF; clear * - hk65; omega))
        hk1 (by omega) k 0 z9 hk1 (Nat.zero_add k) pcz9
        (by rw [oz9 .x10 (by decide), oz8 .x10 (by decide), g10_z7, show sb + SUPER_SAVE_OFF + 8 * 3 = sb + 280 by unfold SUPER_SAVE_OFF; omega,
                nz6 _ (by omega) (by unfold SUPER_SAVE_OFF; omega), show rdW z5 (sb + 280) = rdW z4 (sb + 280) by unfold rdW MachineState.getMem; rw [mz5],
                hmoZ4 _ (by omega) (Or.inl (by omega)), hSaveE0 _ (by omega) (by omega), hs3, Nat.mul_zero, Nat.add_zero])
        (by rw [oz9 .x11 (by decide), g11_z8, oz7 .x8 (by decide), oz6, hx8_z5, Common.bv64_add_sext12_nat (by decide), Nat.mul_zero, Nat.add_zero]; rfl)
        (by rw [g12_z9, show sb + SUPER_SAVE_OFF + 8 * 2 = sb + 272 by unfold SUPER_SAVE_OFF; omega,
                show rdW z8 (sb + 272) = rdW z6 (sb + 272) by unfold rdW MachineState.getMem; rw [mz8, mz7],
                nz6 _ (by omega) (by unfold SUPER_SAVE_OFF; omega), show rdW z5 (sb + 272) = rdW z4 (sb + 272) by unfold rdW MachineState.getMem; rw [mz5],
                hmoZ4 _ (by omega) (Or.inl (by omega)), hSaveE0 _ (by omega) (by omega), hs2])
    have hx8_w0 : w0.getReg .x8 = BitVec.ofNat 64 sb :=
      (hothW0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        ((oz9 .x8 (by decide)).trans ((oz8 .x8 (by decide)).trans ((oz7 .x8 (by decide)).trans ((oz6 .x8).trans hx8_z5))))
    have hSaveW0 : ∀ a, sb + 256 ≤ a → a < sb + 312 → rdW w0 a = rdW z6 a := fun a h1 h2 =>
      (hmoW0 a (by clear * - hsb64 h2; omega) (Or.inl (by dsimp only [dstRow]; clear * - h2; omega))).trans (by unfold rdW MachineState.getMem; rw [hmz96])
    -- `[75..83]`: advance `srcRowPtr` & decrement `jRem`
    obtain ⟨y0, ry0, pcy0, my0, g5_y0, oy0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 75) (hfl _ (by decide)) pcw0) pcw0 hSaveBuf.toRead (i := 4) (by decide) (by rw [hx8_w0, saveAddr_bv sb 4 288 rfl (by decide)]) (by decide)
    obtain ⟨y1, ry1, pcy1, my1, g6_y1, oy1⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 76) (hfl _ (by decide)) pcy0) pcy0 hSaveBuf.toRead (i := 2) (by decide) (by rw [oy0 .x8 (by decide), hx8_w0, saveAddr_bv sb 2 272 rfl (by decide)]) (by decide)
    obtain ⟨y2, ry2, pcy2, my2, g6_y2, oy2⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 77) (hfl _ (by decide)) pcy1) pcy1 (by decide)
    obtain ⟨y3, ry3, pcy3, my3, g5_y3, oy3⟩ := step_add_ex (regions := regions) (fetch_of_slice hslice (k := 78) (hfl _ (by decide)) pcy2) pcy2 (by decide)
    have hx8_y3 : y3.getReg .x8 = BitVec.ofNat 64 sb := by rw [oy3 .x8 (by decide), oy2 .x8 (by decide), oy1 .x8 (by decide), oy0 .x8 (by decide), hx8_w0]
    obtain ⟨y4, ry4, pcy4, wy4, ny4, oy4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 79) (hfl _ (by decide)) pcy3) pcy3 hSaveBuf (i := 4) (by decide) (by rw [hx8_y3, saveAddr_bv sb 4 288 rfl (by decide)])
    rw [show myBase + 75 + 1 + 1 + 1 + 1 + 1 = myBase + 80 by omega] at pcy4
    obtain ⟨y5, ry5, pcy5, my5, g5_y5, oy5⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 80) (hfl _ (by decide)) pcy4) pcy4 hSaveBuf.toRead (i := 6) (by decide) (by rw [oy4, hx8_y3, saveAddr_bv sb 6 304 rfl (by decide)]) (by decide)
    obtain ⟨y6, ry6, pcy6, my6, g5_y6, oy6⟩ := step_addi_ex (regions := regions) (fetch_of_slice hslice (k := 81) (hfl _ (by decide)) pcy5) pcy5 (by decide)
    obtain ⟨y7, ry7, pcy7, wy7, ny7, oy7⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 82) (hfl _ (by decide)) pcy6) pcy6 hSaveBuf (i := 6) (by decide) (by rw [oy6 .x8 (by decide), oy5 .x8 (by decide), oy4, hx8_y3, saveAddr_bv sb 6 304 rfl (by decide)])
    rw [show myBase + 80 + 1 + 1 + 1 = myBase + 83 by omega] at pcy7
    have hmy3 : y3.mem = w0.mem := my3.trans (my2.trans (my1.trans my0))
    have hmy6 : y6.mem = y4.mem := my6.trans my5
    have hx5_y6 : y6.getReg .x5 = BitVec.ofNat 64 r := by
      rw [g5_y6, g5_y5, show sb + SUPER_SAVE_OFF + 8 * 6 = sb + 304 by unfold SUPER_SAVE_OFF; omega,
          ny4 _ (by omega) (by unfold SUPER_SAVE_OFF; omega), show rdW y3 (sb + 304) = rdW w0 (sb + 304) by unfold rdW MachineState.getMem; rw [hmy3],
          hSaveW0 _ (by omega) (by omega), nz6 _ (by omega) (by unfold SUPER_SAVE_OFF; omega),
          show rdW z5 (sb + 304) = rdW z4 (sb + 304) by unfold rdW MachineState.getMem; rw [mz5],
          hmoZ4 _ (by omega) (Or.inl (by omega)), hSaveE0 _ (by omega) (by omega), hs6]
      exact bv64_add_neg1 (by omega) (by omega)
    have hx5_y3 : y3.getReg .x5 = BitVec.ofNat 64 (sb + 0x030000 + 32 * (jIdx + 1) * k) := by
      rw [g5_y3, oy2 .x5 (by decide), oy1 .x5 (by decide), g5_y0, g6_y2, g6_y1,
          show sb + SUPER_SAVE_OFF + 8 * 4 = sb + 288 by unfold SUPER_SAVE_OFF; omega,
          show sb + SUPER_SAVE_OFF + 8 * 2 = sb + 272 by unfold SUPER_SAVE_OFF; omega,
          show rdW y0 (sb + 272) = rdW w0 (sb + 272) by unfold rdW MachineState.getMem; rw [my0],
          hSaveW0 _ (by omega) (by omega), hSaveW0 _ (by omega) (by omega),
          nz6 _ (by omega) (by unfold SUPER_SAVE_OFF; omega), nz6 _ (by omega) (by unfold SUPER_SAVE_OFF; omega),
          show rdW z5 (sb + 288) = rdW z4 (sb + 288) by unfold rdW MachineState.getMem; rw [mz5],
          show rdW z5 (sb + 272) = rdW z4 (sb + 272) by unfold rdW MachineState.getMem; rw [mz5],
          hmoZ4 _ (by omega) (Or.inl (by omega)), hmoZ4 _ (by omega) (Or.inl (by omega)),
          hSaveE0 _ (by omega) (by omega), hSaveE0 _ (by omega) (by omega), hs4, hs2,
          show (5 : BitVec 6).toNat = 5 by decide, bv64_shl_nat _ _ (by decide), bv64_add]
      congr 1; ring
    have hmoY7_w0 : MemOnlyIn w0 y7 (sb + 0x100) (sb + 0x138) := fun a ha hnot => by
      rw [ny7 a ha (by unfold SUPER_SAVE_OFF; rcases hnot with h | h <;> omega)]
      have h1 : rdW y6 a = rdW y4 a := by unfold rdW MachineState.getMem; rw [hmy6]
      rw [h1, ny4 a ha (by unfold SUPER_SAVE_OFF; rcases hnot with h | h <;> omega)]
      unfold rdW MachineState.getMem; rw [hmy3]
    have hmeY7_s : MemExcept s y7 (SuperRowWritten sb m k) := by
      have hm1' : MemExcept s e0 (SuperRowWritten sb m k) :=
        (MemExcept.of_mem_eq hmd4 _).trans (memOnlyIn_to_memExcept hmoE0 fun a h1 h2 => Or.inl (by unfold SUPER_TMP_OFF at h1 h2; exact ⟨by omega, by omega⟩))
      have hm2' : MemExcept e0 z9 (SuperRowWritten sb m k) := fun a ha hnot =>
        hmoZ9_e0 a ha (fun heq => hnot (Or.inl ⟨by omega, by omega⟩))
          (by by_cases h1 : a < sb + 0x464020 + 32 * jIdx; · exact Or.inl h1
              · exact Or.inr (by by_contra h2; exact hnot (Or.inr (Or.inr ⟨by omega, by omega⟩))))
      have hm3' : MemExcept z9 w0 (SuperRowWritten sb m k) :=
        memOnlyIn_to_memExcept hmoW0 fun a h1 h2 => Or.inr (Or.inl (by
          have h3 : 32 * (m - 1) * k + 32 * k = 32 * m * k := by
            rw [show 32 * (m - 1) * k + 32 * k = 32 * ((m - 1) + 1) * k by ring, Nat.sub_add_cancel hm1]
          dsimp only [dstRow] at h1 h2; exact ⟨by clear * - h1; omega, by clear * - h2 h3; omega⟩))
      have hm4' : MemExcept w0 y7 (SuperRowWritten sb m k) :=
        memOnlyIn_to_memExcept hmoY7_w0 fun a h1 h2 => Or.inl ⟨h1, by omega⟩
      exact hm1'.trans (hm2'.trans (hm3'.trans hm4'))
    have hAccY7 : ∀ c < k, getU y7 (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
        (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (jIdx + 1), getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256 := by
      intro c hc
      have hY7W : getU y7 (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 = getU w0 (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 :=
        getU_congr fun w hw => hmoY7_w0 _ (by clear * - hsb64 hm1k hc hk65 hw; omega) (Or.inr (by clear * -; omega))
      have hAddr : dstRow + 32 * c = sb + 0x001000 + 32 * ((m - 1) * k + c) := by dsimp only [dstRow]; ring
      rw [hY7W, ← hAddr, haddW0 c (Nat.zero_le c) hc, hAddr]
      have hZ9dst : getU z9 (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 = getU s (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 :=
        getU_congr fun w hw =>
          have hlt_a : sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * w < 2 ^ 64 := by clear * - hsb64 hm1k hc hk65 hw; omega
          have hne_a : sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * w ≠ sb + 296 := by omega
          have hlt_p : sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * w < sb + 0x464020 + 32 * jIdx := by clear * - hm1k hc hk65 hw; omega
          have hge_t : sb + SUPER_TMP_OFF + 32 * k ≤ sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * w := by unfold SUPER_TMP_OFF; clear * - hk65; omega
          (hmoZ9_e0 _ hlt_a hne_a (Or.inl hlt_p)).trans
            ((hmoE0 _ hlt_a (Or.inr hge_t)).trans (by unfold rdW MachineState.getMem; rw [hmd4]))
      have hZ9tmp : getU z9 (sb + SUPER_TMP_OFF + 32 * c) 4 =
          (getU s0 (sb + 0x030000 + 32 * (jIdx * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * jIdx) 4) % 2 ^ 256 := by
        have h1 : getU z9 (sb + SUPER_TMP_OFF + 32 * c) 4 = getU e0 (sb + SUPER_TMP_OFF + 32 * c) 4 :=
          getU_congr fun w hw => hmoZ9_e0 _ (by omega) (by unfold SUPER_TMP_OFF; omega) (Or.inl (by unfold SUPER_TMP_OFF; omega))
        rw [h1, hscE0 c hc]
        have h2 : getU d4 (sb + 0x030000 + 32 * jIdx * k + 32 * c) 4 = getU s0 (sb + 0x030000 + 32 * (jIdx * k + c)) 4 := by
          have ha : sb + 0x030000 + 32 * jIdx * k + 32 * c = sb + 0x030000 + 32 * (jIdx * k + c) := by ring
          rw [ha]
          have hlt_mk : jIdx * k + c < m * k := by
            have h1 : (jIdx + 1) * k ≤ m * k := Nat.mul_le_mul_right k (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans (hBOrigS _ hlt_mk)
        have h3 : getU d4 (sb + 0x464020 + 32 * jIdx) 4 = getU s0 (sb + 0x464020 + 32 * jIdx) 4 :=
          (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd4]).trans (hPsiHi jIdx le_rfl (by omega)).1
        rw [h2, h3]
      rw [hZ9dst, hZ9tmp, hAccS c hc, Nat.mod_add_mod, Nat.add_mod_mod, Finset.sum_range_succ, Nat.add_assoc]
    have hrunStep : GuardedRunsLe regions image s y7 (96 * k + 34) (96 * k + 34) := by
      have rPre := ((rd0.thenDo rd1).thenDo (rd2.thenDo rd3)).thenDo rd4
      have rMid := (((rz0.thenDo rz1).thenDo (rz2.thenDo rz3)).thenDo ((rz4.thenDo rz5).thenDo (rz6.thenDo rz7))).thenDo (rz8.thenDo rz9)
      have rPost := ((ry0.thenDo ry1).thenDo (ry2.thenDo ry3)).thenDo ((ry4.thenDo ry5).thenDo (ry6.thenDo ry7))
      exact (((((GuardedRunsLe.of_exact rPre).thenDo re0).thenDo (GuardedRunsLe.of_exact rMid)).thenDo rw0).thenDo
        (GuardedRunsLe.of_exact rPost)).mono (by omega) (by omega)
    have hPsi296_y7 : rdW y7 (sb + 296) = BitVec.ofNat 64 (sb + 0x464020 + 32 * (jIdx + 1)) := by
      rw [ny7 _ (by omega) (by unfold SUPER_SAVE_OFF; omega),
          show rdW y6 (sb + 296) = rdW y4 (sb + 296) by unfold rdW MachineState.getMem; rw [hmy6],
          ny4 _ (by omega) (by unfold SUPER_SAVE_OFF; omega),
          show rdW y3 (sb + 296) = rdW w0 (sb + 296) by unfold rdW MachineState.getMem; rw [hmy3],
          hSaveW0 _ (by omega) (by omega), show sb + 296 = sb + SUPER_SAVE_OFF + 8 * 5 by unfold SUPER_SAVE_OFF; omega,
          wz6, g6_z5, oz4, oz3, oz2, oz1, hx6_z0, Common.bv64_add_sext12_nat (by decide), show sb + 0x464020 + 32 * jIdx + 32 = sb + 0x464020 + 32 * (jIdx + 1) by omega]
    have hSaveUnch : ∀ off, off = 256 ∨ off = 264 ∨ off = 272 ∨ off = 280 → rdW y7 (sb + off) = rdW s (sb + off) := fun off hoff => by
      have hne1 : sb + off ≠ sb + SUPER_SAVE_OFF + 8 * 6 := by unfold SUPER_SAVE_OFF; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      have hne2 : sb + off ≠ sb + SUPER_SAVE_OFF + 8 * 4 := by unfold SUPER_SAVE_OFF; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      have hne3 : sb + off ≠ sb + SUPER_SAVE_OFF + 8 * 5 := by unfold SUPER_SAVE_OFF; rcases hoff with rfl | rfl | rfl | rfl <;> omega
      rw [ny7 _ (by omega) hne1, show rdW y6 (sb + off) = rdW y4 (sb + off) by unfold rdW MachineState.getMem; rw [hmy6],
          ny4 _ (by omega) hne2, show rdW y3 (sb + off) = rdW w0 (sb + off) by unfold rdW MachineState.getMem; rw [hmy3],
          hSaveW0 _ (by rcases hoff with rfl | rfl | rfl | rfl <;> omega) (by rcases hoff with rfl | rfl | rfl | rfl <;> omega),
          nz6 _ (by omega) hne3, show rdW z5 (sb + off) = rdW z4 (sb + off) by unfold rdW MachineState.getMem; rw [mz5],
          hmoZ4 _ (by omega) (Or.inl (by rcases hoff with rfl | rfl | rfl | rfl <;> omega)),
          hSaveE0 _ (by rcases hoff with rfl | rfl | rfl | rfl <;> omega) (by rcases hoff with rfl | rfl | rfl | rfl <;> omega)]
    have hPsiZeroAll_y7 : ∀ t < jIdx + 1, getU y7 (sb + 0x464020 + 32 * t) 4 = 0 := fun t ht => by
      have h1 : getU y7 (sb + 0x464020 + 32 * t) 4 = getU z9 (sb + 0x464020 + 32 * t) 4 :=
        getU_congr fun w hw => (hmoY7_w0 _ (by omega) (Or.inr (by omega))).trans
          (hmoW0 _ (by clear * - hsb64 hm65 ht hw hsum; omega) (Or.inr (by dsimp only [dstRow]; clear * - h32m1k hk65; omega)))
      rw [h1]
      by_cases hteq : t = jIdx
      · subst hteq; exact hpsiZero_z9
      · exact (getU_congr fun w hw => (hmoZ9_e0 _ (by omega) (by omega) (Or.inl (by omega))).trans
          ((hmoE0 _ (by omega) (Or.inr (by unfold SUPER_TMP_OFF; omega))).trans (by unfold rdW MachineState.getMem; rw [hmd4]))).trans (hPsiLo t (by omega))
    have hsav_y7 : ∀ reg, IsBabaiSaved reg → reg ≠ .x1 → reg ≠ .x8 → y7.getReg reg = s.getReg reg := fun reg hreg h1 h8 => by
      have hne := isBabaiSaved_ne_superTemps hreg h1 h8
      exact (oy7 reg).trans ((oy6 reg hne.1).trans ((oy5 reg hne.1).trans ((oy4 reg).trans ((oy3 reg hne.1).trans ((oy2 reg hne.2.1).trans
        ((oy1 reg hne.2.1).trans ((oy0 reg hne.1).trans ((hothW0 reg hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
          hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2).trans
          ((oz9 reg hne.2.2.2.2.2.1).trans ((oz8 reg hne.2.2.2.2.1).trans ((oz7 reg hne.2.2.2.1).trans ((oz6 reg).trans
          ((oz5 reg hne.2.1).trans ((oz4 reg).trans ((oz3 reg).trans ((oz2 reg).trans ((oz1 reg).trans ((oz0 reg hne.2.1).trans
          ((hsavE0 reg hreg).trans ((od4 reg h1).trans ((od3 reg hne.2.2.2.2.2.2.1).trans ((od2 reg hne.2.2.2.2.2.1).trans
          ((od1 reg hne.2.2.2.2.1).trans (od0 reg hne.2.2.2.1))))))))))))))))))))))))
    have hx8_y7 : y7.getReg .x8 = BitVec.ofNat 64 sb := by rw [oy7, oy6 .x8 (by decide), oy5 .x8 (by decide), oy4, hx8_y3]
    cases r with
    | zero =>
      obtain ⟨y8, ry8, pcy8, my8, oy8⟩ := step_bne_nt_ex (regions := regions)
        (fetch_of_slice hslice (k := 83) (hfl _ (by decide)) pcy7) pcy7 (by rw [oy7, hx5_y6, getReg_x0])
      have hJeq : jIdx + 1 = m - 1 := by omega
      have hrunStep_mono : 96 * k + 34 + 1 ≤ 1 * (96 * k + 35) := by clear * -; omega
      refine ⟨y8, (hrunStep.thenDo (GuardedRunsLe.of_exact ry8)).mono hrunStep_mono hrunStep_mono, pcy8,
        hmeY7_s.trans (MemExcept.of_mem_eq my8 _), (oy8 .x8).trans hx8_y7,
        by unfold rdW MachineState.getMem; rw [my8]; exact (hSaveUnch 256 (Or.inl rfl)).trans hs0,
        by unfold rdW MachineState.getMem; rw [my8]; exact (hSaveUnch 264 (Or.inr (Or.inl rfl))).trans hs1,
        by have h1 : rdW y8 (sb + 296) = rdW y7 (sb + 296) := by unfold rdW MachineState.getMem; rw [my8]
           rw [h1, hPsi296_y7, hJeq],
        fun t ht => by rw [← hJeq] at ht; exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [my8]).trans (hPsiZeroAll_y7 t ht),
        fun c hc => by
          have h1 := hAccY7 c hc; rw [hJeq] at h1
          exact (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [my8]).trans h1,
        fun reg hreg h1 h8 => (oy8 reg).trans (hsav_y7 reg hreg h1 h8)⟩
    | succ r' =>
      obtain ⟨y8, ry8, pcy8, my8, oy8⟩ := step_bne_taken_ex (regions := regions)
        (fetch_of_slice hslice (k := 83) (hfl _ (by decide)) pcy7) pcy7
        (by rw [oy7, hx5_y6, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
        (pcAt_br myBase rfl (by decide) (by decide))
      have hmy8_rd : ∀ a, rdW y8 a = rdW y7 a := fun a => by unfold rdW MachineState.getMem; rw [my8]
      obtain ⟨sf, rf, hpcf, hmef, hx8f, hs0f, hs1f, hs5f, hpsif, haccf, hsavf⟩ :=
        ih (jIdx + 1) y8 (by omega) (by omega) pcy8 ((oy8 .x8).trans hx8_y7)
          ((hmy8_rd _).trans ((hSaveUnch 256 (Or.inl rfl)).trans hs0))
          ((hmy8_rd _).trans ((hSaveUnch 264 (Or.inr (Or.inl rfl))).trans hs1))
          ((hmy8_rd _).trans ((hSaveUnch 272 (Or.inr (Or.inr (Or.inl rfl)))).trans hs2))
          ((hmy8_rd _).trans ((hSaveUnch 280 (Or.inr (Or.inr (Or.inr rfl)))).trans hs3))
          ((hmy8_rd _).trans (by rw [ny7 _ (by omega) (by unfold SUPER_SAVE_OFF; omega),
              show rdW y6 (sb + 288) = rdW y4 (sb + 288) by unfold rdW MachineState.getMem; rw [hmy6],
              show sb + 288 = sb + SUPER_SAVE_OFF + 8 * 4 by unfold SUPER_SAVE_OFF; omega, wy4, hx5_y3]))
          ((hmy8_rd _).trans hPsi296_y7)
          ((hmy8_rd _).trans (by rw [show sb + 304 = sb + SUPER_SAVE_OFF + 8 * 6 by unfold SUPER_SAVE_OFF; omega, wy7, hx5_y6]))
          (fun t ht => (getU_congr fun w hw => (hmy8_rd _).trans (hmeY7_s _ (by clear * - hsb64 hmk ht hw; omega) (by
            intro hIn; unfold SuperRowWritten at hIn; rcases hIn with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
            · clear * - h2; omega
            · clear * - h32mk h2; omega
            · clear * - hmk ht hw h1; omega))).trans (hBOrigS t ht))
          (fun t ht1 ht2 => ⟨(getU_congr fun w hw => (hmy8_rd _).trans ((hmoY7_w0 _ (by clear * - hsb64 hm65 ht2 hw; omega) (Or.inr (by clear * -; omega))).trans
            ((hmoW0 _ (by clear * - hsb64 hm65 ht2 hw; omega) (Or.inr (by dsimp only [dstRow]; clear * - h32m1k hk65; omega))).trans
              ((hmoZ9_e0 _ (by clear * - hsb64 hm65 ht2 hw; omega) (by clear * -; omega) (Or.inr (by clear * - ht1; omega))).trans
                ((hmoE0 _ (by clear * - hsb64 hm65 ht2 hw; omega) (Or.inr (by unfold SUPER_TMP_OFF; clear * - hk65; omega))).trans (by unfold rdW MachineState.getMem; rw [hmd4])))))).trans (hPsiHi t (by omega) ht2).1,
            ((hmy8_rd _).trans ((hmoY7_w0 _ (by clear * - hsb64 hm65 ht2; omega) (Or.inr (by clear * -; omega))).trans
              ((hmoW0 _ (by clear * - hsb64 hm65 ht2; omega) (Or.inr (by dsimp only [dstRow]; clear * - h32m1k hk65; omega))).trans
                ((hmoZ9_e0 _ (by clear * - hsb64 hm65 ht2; omega) (by clear * -; omega) (Or.inr (by clear * - ht1; omega))).trans
                  ((hmoE0 _ (by clear * - hsb64 hm65 ht2; omega) (Or.inr (by unfold SUPER_TMP_OFF; clear * - hk65; omega))).trans (by unfold rdW MachineState.getMem; rw [hmd4])))))).trans (hPsiHi t (by omega) ht2).2⟩)
          (fun t ht => (getU_congr fun _ _ => hmy8_rd _).trans (hPsiZeroAll_y7 t ht))
          (fun c hc => (getU_congr fun _ _ => hmy8_rd _).trans (hAccY7 c hc))
      have hMonoRec : 96 * k + 34 + 1 + (r' + 1) * (96 * k + 35) ≤ (r' + 1 + 1) * (96 * k + 35) := by
        have : (r' + 1 + 1) * (96 * k + 35) = (r' + 1) * (96 * k + 35) + (96 * k + 35) := by ring
        clear * - this; omega
      refine ⟨sf, ((hrunStep.thenDo (GuardedRunsLe.of_exact ry8)).thenDo rf).mono hMonoRec hMonoRec,
        hpcf, (hmeY7_s.trans (MemExcept.of_mem_eq my8 _)).trans hmef, hx8f, hs0f, hs1f, hs5f, hpsif, haccf,
        fun reg hreg h1 h8 => (hsavf reg hreg h1 h8).trans ((oy8 reg).trans (hsav_y7 reg hreg h1 h8))⟩

/-- **Master Specification of `injectSuperRowLastCode` (`93` instrs, `≤ 450,000` cyc):**
Computes exact superlattice last row `OFF_PB0[m-1][c] := (B_orig[m-1][c] + ∑_{j<m-1} B_orig[j][c] * ψ[j]) mod 2^256`,
rewrites `OFF_PSI_ARR` to `e_{m-1}`, preserves ALL `IsBabaiSaved` registers and all memory outside
`SuperRowWritten sb m k`! -/
theorem injectSuperRowLast_spec {regions : MemoryRegions} {image : Image}
    {myBase scalePB0Base sb m k ret : Nat} {s0 : State}
    (hslice : SliceAt image myBase (injectSuperRowLastCode myBase scalePB0Base))
    (hScale : SliceAt image scalePB0Base scalePB0Code)
    (hJalLo : -(1048576 : Int) ≤ 4 * ((scalePB0Base : Int) - ((myBase + 34 : Nat) : Int)))
    (hJalHi : 4 * ((scalePB0Base : Int) - ((myBase + 34 : Nat) : Int)) < 1048576)
    (hMyHi : myBase + 93 < 2 ^ 17)
    (hm1 : 1 ≤ m) (hm65 : m ≤ 65) (hk1 : 1 ≤ k) (hk65 : k ≤ 65)
    (hSaveBuf : BufOk regions image (sb + SUPER_SAVE_OFF) 7 true)
    (hTmpBuf  : BufOk regions image (sb + SUPER_TMP_OFF) (4 * k) true)
    (hPB0Last : BufOk regions image (sb + 0x001000 + 32 * (m - 1) * k) (4 * k) true)
    (hBOrig   : BufOk regions image (sb + 0x030000) (4 * m * k) false)
    (hPsiBuf  : BufOk regions image (sb + 0x464020) (4 * m) true)
    (hsb64 : sb + 0x500000 < 2 ^ 64)
    (hPsi3 : ∀ j < m - 1, rdW s0 (sb + 0x464020 + 32 * j + 24) = 0#64)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s0.pc = pcAt myBase) (hra : s0.getReg .x1 = pcAt ret)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 sb)
    (hx11 : s0.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s0.getReg .x12 = BitVec.ofNat 64 k) :
    ∃ sf : State,
      GuardedRunsLe regions image s0 sf 450000 450000 ∧
      sf.pc = pcAt ret ∧
      MemExcept s0 sf (SuperRowWritten sb m k) ∧
      (∀ c < k,
        getU sf (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
          (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
           ∑ j ∈ Finset.range (m - 1),
             getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 *
             getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256) ∧
      (∀ j < m, getU sf (sb + 0x464020 + 32 * j) 4 = if j = m - 1 then 1 else 0) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → sf.getReg r = s0.getReg r) := by
  have hfl : ∀ t < 93, t < (injectSuperRowLastCode myBase scalePB0Base).length := fun t ht => by
    rw [injectSuperRowLastCode_length]; exact ht
  have hmk : m * k ≤ 4225 := Nat.mul_le_mul hm65 hk65
  have h32mk : 32 * m * k ≤ 135200 := by rw [Nat.mul_assoc]; clear * - hmk; omega
  have hm1k : (m - 1) * k ≤ 4225 := le_trans (Nat.mul_le_mul_right k (by omega)) hmk
  obtain ⟨b1, hrunC2, pcb1, hmeB1, hx8_b1, hS0, hS1, hS2, hS3, hS4, hS5, hS6, hCopyInit, hsav_b1⟩ :=
    superRow_chunk12 hslice hm1 hm65 hk1 hk65 hSaveBuf hPB0Last hBOrig hsb64 hpc hra hx10 hx11 hx12
  obtain ⟨c0, rc0, pcc0, mc0, g5_c0, oc0⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 28) (hfl _ (by decide)) pcb1) pcb1 hSaveBuf.toRead (i := 6) (by decide)
    (by rw [hx8_b1, saveAddr_bv sb 6 304 rfl (by decide)]) (by decide)
  have hx5_c0 : c0.getReg .x5 = BitVec.ofNat 64 (m - 1) := by
    rw [g5_c0, show sb + SUPER_SAVE_OFF + 8 * 6 = sb + 304 by unfold SUPER_SAVE_OFF; omega, hS6]
  -- Combine `[28..29]` with `hOuterLoop` (or trivial branch when `m = 1`):
  have hAt84 : ∃ u : State,
      GuardedRunsLe regions image b1 u ((m - 1) * (96 * k + 35) + 2) ((m - 1) * (96 * k + 35) + 2) ∧
      u.pc = pcAt (myBase + 84) ∧
      MemExcept b1 u (SuperRowWritten sb m k) ∧
      u.getReg .x8 = BitVec.ofNat 64 sb ∧
      rdW u (sb + 256) = pcAt ret ∧
      rdW u (sb + 264) = s0.getReg .x8 ∧
      rdW u (sb + 296) = BitVec.ofNat 64 (sb + 0x464020 + 32 * (m - 1)) ∧
      (∀ t < m - 1, getU u (sb + 0x464020 + 32 * t) 4 = 0) ∧
      (∀ c < k, getU u (sb + 0x001000 + 32 * ((m - 1) * k + c)) 4 =
        (getU s0 (sb + 0x030000 + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (m - 1), getU s0 (sb + 0x030000 + 32 * (j * k + c)) 4 * getU s0 (sb + 0x464020 + 32 * j) 4) % 2 ^ 256) ∧
      (∀ r, IsBabaiSaved r → r ≠ .x1 → r ≠ .x8 → u.getReg r = b1.getReg r) := by
    by_cases hm_eq1 : m = 1
    · subst hm_eq1
      obtain ⟨c1, rc1, pcc1, mc1, oc1⟩ := step_beq_taken_ex (regions := regions)
        (fetch_of_slice hslice (k := 29) (hfl _ (by decide)) pcc0) pcc0 (by rw [hx5_c0, getReg_x0])
        (pcAt_br myBase rfl (by decide) (by decide))
      have hm10 : c1.mem = b1.mem := mc1.trans mc0
      refine ⟨c1, (GuardedRunsLe.of_exact (rc0.thenDo rc1)).mono (by clear * -; omega) (by clear * -; omega), pcc1,
        MemExcept.of_mem_eq hm10 _, (oc1 .x8).trans ((oc0 .x8 (by decide)).trans hx8_b1),
        by unfold rdW MachineState.getMem; rw [hm10]; exact hS0,
        by unfold rdW MachineState.getMem; rw [hm10]; exact hS1,
        by have h1 : rdW c1 (sb + 296) = rdW b1 (sb + 296) := by unfold rdW MachineState.getMem; rw [hm10]
           rw [h1]; simpa only [Nat.sub_self, Nat.mul_zero, Nat.add_zero] using hS5,
        fun _ h => absurd h (Nat.not_lt_zero _),
        fun c hc => (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm10]).trans (hCopyInit c hc),
        fun r hr h1 h8 => (oc1 r).trans (oc0 r (isBabaiSaved_ne_superTemps hr h1 h8).1)⟩
    · obtain ⟨c1, rc1, pcc1, mc1, oc1⟩ := step_beq_nt_ex (regions := regions)
        (fetch_of_slice hslice (k := 29) (hfl _ (by decide)) pcc0) pcc0
        (by rw [hx5_c0, getReg_x0]; intro heq; have htn := congrArg BitVec.toNat heq
            rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at htn; omega)
      have hm10 : c1.mem = b1.mem := mc1.trans mc0
      have hmc1 : ∀ a, rdW c1 a = rdW b1 a := fun a => by unfold rdW MachineState.getMem; rw [hm10]
      obtain ⟨u, ru, pcu, hmeu, hx8u, hs0u, hs1u, hs5u, hpsiu, haccu, hsavu⟩ :=
        superRow_outerLoop hslice hScale hJalLo hJalHi hMyHi hm1 hm65 hk1 hk65 hSaveBuf hTmpBuf hPB0Last hBOrig hPsiBuf hsb64 (m - 1) 0 c1 (by omega) (Nat.zero_add _) pcc1
          ((oc1 .x8).trans ((oc0 .x8 (by decide)).trans hx8_b1))
          ((hmc1 _).trans (hS0))
          ((hmc1 _).trans (hS1))
          ((hmc1 _).trans (hS2))
          ((hmc1 _).trans (hS3))
          ((hmc1 _).trans (by simpa only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero] using hS4))
          ((hmc1 _).trans (by simpa only [Nat.mul_zero, Nat.add_zero] using hS5))
          ((hmc1 _).trans (hS6))
          (fun t ht => getU_congr fun w hw => (hmc1 _).trans (hmeB1 _ (by clear * - hsb64 hmk ht hw; omega) (by
            intro hIn; rcases hIn with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · clear * - h2; omega
            · clear * - h32mk h2; omega)))
          (fun t _ ht2 => ⟨getU_congr fun w hw => (hmc1 _).trans (hmeB1 _ (by clear * - hsb64 hm65 ht2 hw; omega) (by
            intro hIn; rcases hIn with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · clear * - h2; omega
            · clear * - h32mk h2; omega)),
            ((hmc1 _).trans (hmeB1 _ (by clear * - hsb64 hm65 ht2; omega) (by
              intro hIn; rcases hIn with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · clear * - h2; omega
              · clear * - h32mk h2; omega))).trans (hPsi3 t ht2)⟩)
          (fun _ h => absurd h (Nat.not_lt_zero _))
          (fun c hc => (getU_congr fun _ _ => hmc1 _).trans (hCopyInit c hc))
      refine ⟨u, ((GuardedRunsLe.of_exact (rc0.thenDo rc1)).thenDo ru).mono (by clear * -; omega) (by clear * -; omega),
        pcu, (MemExcept.of_mem_eq hm10 _).trans hmeu, hx8u, hs0u, hs1u, hs5u, hpsiu, haccu,
        fun r hr h1 h8 => (hsavu r hr h1 h8).trans ((oc1 r).trans (oc0 r (isBabaiSaved_ne_superTemps hr h1 h8).1))⟩
  -- Chunk 4 (`[84..92]`): write `OFF_PSI_ARR[m - 1] := 1`, restore `ra` & `x8`, return (`9` steps, `9` cyc)
  obtain ⟨u, ru, pcu, hmeu, hx8u, hs0u, hs1u, hs5u, hpsiu, haccu, hsavu⟩ := hAt84
  have hPsiLast : BufOk regions image (sb + 0x464020 + 32 * (m - 1)) 4 true := by
    have h1 := hPsiBuf.sub (off := 4 * (m - 1)) (n := 4) (by omega)
    simpa only [show 8 * (4 * (m - 1)) = 32 * (m - 1) by omega] using h1
  obtain ⟨f0, rf0, pcf0, mf0, g6_f0, of0⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 84) (hfl _ (by decide)) pcu) pcu hSaveBuf.toRead (i := 5) (by decide) (by rw [hx8u, saveAddr_bv sb 5 296 rfl (by decide)]) (by decide)
  obtain ⟨f1, rf1, pcf1, mf1, g5_f1, of1⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 85) (hfl _ (by decide)) pcf0) pcf0 (by decide)
  have hx6_f1 : f1.getReg .x6 = BitVec.ofNat 64 (sb + 0x464020 + 32 * (m - 1)) := by
    rw [of1 .x6 (by decide), g6_f0, show sb + SUPER_SAVE_OFF + 8 * 5 = sb + 296 by unfold SUPER_SAVE_OFF; omega, hs5u]
  obtain ⟨f2, rf2, pcf2, wf2, nf2, of2⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 86) (hfl _ (by decide)) pcf1) pcf1 hPsiLast (i := 0) (by decide) (by rw [hx6_f1, bv64_add_sext12_zero]; simp only [Nat.mul_zero, Nat.add_zero])
  obtain ⟨f3, rf3, pcf3, wf3, nf3, of3⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 87) (hfl _ (by decide)) pcf2) pcf2 hPsiLast (i := 1) (by decide) (by rw [of2, hx6_f1, Common.bv64_add_sext12_nat (by decide)])
  obtain ⟨f4, rf4, pcf4, wf4, nf4, of4⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 88) (hfl _ (by decide)) pcf3) pcf3 hPsiLast (i := 2) (by decide) (by rw [of3, of2, hx6_f1, Common.bv64_add_sext12_nat (by decide)])
  rw [show myBase + 84 + 1 + 1 + 1 + 1 + 1 = myBase + 89 by omega] at pcf4
  obtain ⟨f5, rf5, pcf5, wf5, nf5, of5⟩ := step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 89) (hfl _ (by decide)) pcf4) pcf4 hPsiLast (i := 3) (by decide) (by rw [of4, of3, of2, hx6_f1, Common.bv64_add_sext12_nat (by decide)])
  have hx8_f5 : f5.getReg .x8 = BitVec.ofNat 64 sb := by rw [of5, of4, of3, of2, of1 .x8 (by decide), of0 .x8 (by decide), hx8u]
  obtain ⟨f6, rf6, pcf6, mf6, g1_f6, of6⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 90) (hfl _ (by decide)) pcf5) pcf5 hSaveBuf.toRead (i := 0) (by decide) (by rw [hx8_f5, saveAddr_bv sb 0 256 rfl (by decide)]) (by decide)
  obtain ⟨f7, rf7, pcf7, mf7, g8_f7, of7⟩ := step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 91) (hfl _ (by decide)) pcf6) pcf6 hSaveBuf.toRead (i := 1) (by decide) (by rw [of6 .x8 (by decide), hx8_f5, saveAddr_bv sb 1 264 rfl (by decide)]) (by decide)
  rw [show myBase + 89 + 1 + 1 + 1 = myBase + 92 by omega] at pcf7
  have hmoF5 : MemOnlyIn u f5 (sb + 0x464020 + 32 * (m - 1)) (sb + 0x464020 + 32 * m) := by
    have hsd : ∀ {sa sb1 : State} {i : Nat}, i < 4 →
        (∀ a < 2 ^ 64, a ≠ sb + 0x464020 + 32 * (m - 1) + 8 * i → rdW sb1 a = rdW sa a) →
        MemOnlyIn sa sb1 (sb + 0x464020 + 32 * (m - 1)) (sb + 0x464020 + 32 * m) := fun hi hne a ha hnot =>
      hne a ha (by rcases hnot with h | h <;> omega)
    exact (MemOnlyIn.of_mem_eq (mf1.trans mf0) _ _).trans ((hsd (by decide) nf2).trans ((hsd (by decide) nf3).trans ((hsd (by decide) nf4).trans (hsd (by decide) nf5))))
  have hx1_f7 : f7.getReg .x1 = pcAt ret := by
    rw [of7 .x1 (by decide), g1_f6, show sb + SUPER_SAVE_OFF + 8 * 0 = sb + 256 by unfold SUPER_SAVE_OFF; omega,
        hmoF5 _ (by omega) (Or.inl (by omega)), hs0u]
  obtain ⟨sf, rsf, hpcf, hmsf, hrf⟩ := step_ret_ex (regions := regions)
    (fetch_of_slice hslice (k := 92) (hfl _ (by decide)) pcf7) pcf7 hx1_f7 hret
  have hrunC4 := (((rf0.thenDo rf1).thenDo (rf2.thenDo rf3)).thenDo ((rf4.thenDo rf5).thenDo (rf6.thenDo rf7))).thenDo rsf
  have hmsf5 : sf.mem = f5.mem := hmsf.trans (mf7.trans mf6)
  have htotCyc : 23 + 24 * k + ((m - 1) * (96 * k + 35) + 2) + 9 ≤ 450000 := by
    have h1 : (m - 1) * (96 * k + 35) ≤ 64 * (96 * 65 + 35) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmeB1_sup : MemExcept s0 b1 (SuperRowWritten sb m k) := fun a ha hnot =>
    hmeB1 a ha fun h => hnot (match h with | Or.inl h => Or.inl ⟨h.1, by omega⟩ | Or.inr h => Or.inr (Or.inl h))
  refine ⟨sf, ((hrunC2.thenDo ru).thenDo (GuardedRunsLe.of_exact hrunC4)).mono htotCyc htotCyc, hpcf,
    (hmeB1_sup.trans hmeu).trans ((memOnlyIn_to_memExcept hmoF5 fun a h1 h2 => Or.inr (Or.inr ⟨by omega, h2⟩)).trans
      (MemExcept.of_mem_eq hmsf5 _)),
    fun c hc => (getU_congr fun w hw => by
      have h1 : rdW sf (sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * w) = rdW f5 (sb + 0x001000 + 32 * ((m - 1) * k + c) + 8 * w) := by
        unfold rdW MachineState.getMem; rw [hmsf5]
      exact h1.trans (hmoF5 _ (by clear * - hsb64 hm1k hc hk65 hw; omega) (Or.inl (by clear * - hm1k hc hk65 hw; omega)))).trans (haccu c hc),
    fun j hj => ?_, fun r hr h1 => ?_⟩
  · by_cases hjeq : j = m - 1
    · subst hjeq; rw [ite_eq_left rfl, getU4_expand]
      have hw0 : rdW sf (sb + 0x464020 + 32 * (m - 1)) = 1#64 := by
        calc rdW sf (sb + 0x464020 + 32 * (m - 1)) = rdW f5 (sb + 0x464020 + 32 * (m - 1)) := by unfold rdW MachineState.getMem; rw [hmsf5]
          _ = rdW f4 (sb + 0x464020 + 32 * (m - 1)) := nf5 _ (by omega) (by omega)
          _ = rdW f3 (sb + 0x464020 + 32 * (m - 1)) := nf4 _ (by omega) (by omega)
          _ = rdW f2 (sb + 0x464020 + 32 * (m - 1)) := nf3 _ (by omega) (by omega)
          _ = f1.getReg .x5 := by simpa only [Nat.mul_zero, Nat.add_zero] using wf2
          _ = 1#64 := by rw [g5_f1]; decide
      have hw1 : rdW sf (sb + 0x464020 + 32 * (m - 1) + 8) = 0#64 := by
        calc rdW sf (sb + 0x464020 + 32 * (m - 1) + 8) = rdW f5 (sb + 0x464020 + 32 * (m - 1) + 8) := by unfold rdW MachineState.getMem; rw [hmsf5]
          _ = rdW f4 (sb + 0x464020 + 32 * (m - 1) + 8) := nf5 _ (by omega) (by omega)
          _ = rdW f3 (sb + 0x464020 + 32 * (m - 1) + 8) := nf4 _ (by omega) (by omega)
          _ = 0#64 := by simpa only [Nat.mul_one] using wf3.trans (getReg_x0 _)
      have hw2 : rdW sf (sb + 0x464020 + 32 * (m - 1) + 16) = 0#64 := by
        calc rdW sf (sb + 0x464020 + 32 * (m - 1) + 16) = rdW f5 (sb + 0x464020 + 32 * (m - 1) + 16) := by unfold rdW MachineState.getMem; rw [hmsf5]
          _ = rdW f4 (sb + 0x464020 + 32 * (m - 1) + 16) := nf5 _ (by omega) (by omega)
          _ = 0#64 := wf4.trans (getReg_x0 _)
      have hw3 : rdW sf (sb + 0x464020 + 32 * (m - 1) + 24) = 0#64 := by
        calc rdW sf (sb + 0x464020 + 32 * (m - 1) + 24) = rdW f5 (sb + 0x464020 + 32 * (m - 1) + 24) := by unfold rdW MachineState.getMem; rw [hmsf5]
          _ = 0#64 := wf5.trans (getReg_x0 _)
      rw [hw0, hw1, hw2, hw3]; rfl
    · rw [ite_eq_right hjeq]
      exact (getU_congr fun w hw => by
        have h1 : rdW sf (sb + 0x464020 + 32 * j + 8 * w) = rdW f5 (sb + 0x464020 + 32 * j + 8 * w) := by
          unfold rdW MachineState.getMem; rw [hmsf5]
        exact h1.trans (hmoF5 _ (by omega) (Or.inl (by omega)))).trans (hpsiu j (by omega))
  · by_cases h8 : r = .x8
    · subst h8
      rw [hrf .x8, g8_f7, show sb + SUPER_SAVE_OFF + 8 * 1 = sb + 264 by unfold SUPER_SAVE_OFF; omega,
          show rdW f6 (sb + 264) = rdW f5 (sb + 264) by unfold rdW MachineState.getMem; rw [mf6],
          hmoF5 _ (by omega) (Or.inl (by omega)), hs1u]
    · have hne := isBabaiSaved_ne_superTemps hr h1 h8
      exact (hrf r).trans ((of7 r h8).trans ((of6 r h1).trans ((of5 r).trans ((of4 r).trans ((of3 r).trans ((of2 r).trans
        ((of1 r hne.1).trans ((of0 r hne.2.1).trans ((hsavu r hr h1 h8).trans (hsav_b1 r hr h1 h8))))))))))

end Submission.Tower

