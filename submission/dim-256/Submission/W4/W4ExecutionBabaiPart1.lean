import Submission.W4.W4BabaiMath

/-!
# Wave-4 Babai Nearest-Plane Subroutine Execution (`Submission/W4/W4ExecutionBabai.lean`)

Verified RV64IM execution of `blkW4_BABAI_SUB` (`sub_babai_at`):
`IDX_W4_BABAI_SUB → return (pcAt retIdx)` for `slot ∈ {0, 1}`.

Unpacks `m*` seed coordinates from `w4QueryBuf[5..10]` (`seed : Fin 6 → Word`), executes
top-down fixed-precision Babai nearest-plane rounding using `w4MuTilde`, writes the exact
integer coefficients `u_i = babaiU` into `w4U1[i]` (`slot = 0`) or `w4U2[i]` (`slot = 1`),
and packs the exact `B`-bit cell key `babaiSeedKey5` into `w4QueryBuf[0..4]`, preserving
all `W4CoreInv`, `W4PrepState`, `w4QueryBuf[5..10]`, `w4Table`, and the other `w4U` array!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace HermiteSVP.W4.ExecutionBabai

open scoped BigOperators
open RiscvZkvm.Rv64 HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll WordArithmetic StraightExecution ControlLoop64 CellLayout64 CellHeap64
  CellControl64 Digit32 Digit32Cell Digit32MemorySplice SignedMemory LimbMemory
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.DualSvp HermiteSVP.Bkz.Layout
  HermiteSVP.Bkz.W3Layout HermiteSVP.Bkz.Program HermiteSVP.Bkz.Primitives
  HermiteSVP.Bkz.LiveState HermiteSVP.Bkz.W3LiveState HermiteSVP.Bkz.W3Macros
  HermiteSVP.Bkz.W3ControlBlocks HermiteSVP.Bkz.W2GlobalCoroutine HermiteSVP.Bkz.W3Coroutine
  HermiteSVP.Bkz.SlideDualBridge HermiteSVP.Bkz.W3MathBridge
open HermiteSVP.W4.Encode HermiteSVP.W4.Layout HermiteSVP.W4.Transport
  HermiteSVP.W4.Primitives HermiteSVP.W4.Program HermiteSVP.W4.Macros
  HermiteSVP.W4.Leaves HermiteSVP.W4.ExecutionSlideCall HermiteSVP.W4.SlideMath
  HermiteSVP.W4.ExecutionSlide HermiteSVP.W4.ExecutionEscape HermiteSVP.W4.ExecutionPrep
  HermiteSVP.W4.Log2DrawMath HermiteSVP.W4.BabaiSoundness HermiteSVP.W4.RandBkzBridge
  HermiteSVP.W4.BabaiMath

/-! ## Section 1: Compact Instruction, Pointer, & Bit-Manipulation Helpers -/

theorem ex_or {whole : Image} {regions : Option MemoryRegions} {idx : Nat}
    (hb : idx < 2 ^ 40) (rd rs1 rs2 : Reg) (hrd : rd ≠ .x0)
    (hcode : (whole.code[idx]?).bind decodeInstruction = some (.base (.OR rd rs1 rs2)))
    (s : State) (hpc : s.pc = pcAt idx) :
    ∃ t, Cps whole regions s t 1 1 ∧ t.pc = pcAt (idx + 1) ∧ t.mem = s.mem ∧
      t.getReg rd = (s.getReg rs1 ||| s.getReg rs2) ∧ (∀ r, r ≠ rd → t.getReg r = s.getReg r) := by
  have h := alu_step_at (regions := regions) hb (.OR rd rs1 rs2) rfl hcode s hpc
  exact ⟨_, h.1, h.2.1, h.2.2,
    by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_eq hrd],
    fun r hne => by simp only [execInstrBr, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hne.symm]⟩

theorem w4U1_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4U1.base w4 + W4Region.w4U1.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4U1, idx⟩).pointer w4 heap := by
  change BitVec.ofNat 64 (heap + (W4Region.w4U1.base w4 + W4Region.w4U1.stride w4 * idx) + 16) =
    BitVec.ofNat 64 (heap + (W4Region.w4U1.base w4 + idx * W4Region.w4U1.stride w4) + 16)
  rw [Nat.mul_comm]

theorem w4U2_ptr_eq (w4 : W4Config) (heap idx : Nat) :
    BitVec.ofNat 64 (heap + (W4Region.w4U2.base w4 + W4Region.w4U2.stride w4 * idx) + 16) =
      (W4AnyCell.ofW4 ⟨.w4U2, idx⟩).pointer w4 heap := by
  change BitVec.ofNat 64 (heap + (W4Region.w4U2.base w4 + W4Region.w4U2.stride w4 * idx) + 16) =
    BitVec.ofNat 64 (heap + (W4Region.w4U2.base w4 + idx * W4Region.w4U2.stride w4) + 16)
  rw [Nat.mul_comm]

theorem w4U1_base16_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) :
    W4Region.w4U1.base w4 + 16 < 2 ^ 44 := by
  have h1 := hs.region_limit_lt_44 .w4U1 (by decide)
  have h2 : W4Region.w4U1.size w4 = (16 + 8 * w4.w4WorkCap) * w4.bkzCfg.maxDim := rfl
  have h3 := hs.cfg_valid.1
  have h4 : 16 ≤ (16 + 8 * w4.w4WorkCap) * w4.bkzCfg.maxDim := by
    calc 16 = 16 * 1 := by omega
      _ ≤ (16 + 8 * w4.w4WorkCap) * w4.bkzCfg.maxDim := Nat.mul_le_mul (by omega) (by omega)
  unfold W4Region.limit at h1; omega

theorem w4U2_base16_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) :
    W4Region.w4U2.base w4 + 16 < 2 ^ 44 := by
  have h1 := hs.region_limit_lt_44 .w4U2 (by decide)
  have h2 : W4Region.w4U2.size w4 = (16 + 8 * w4.w4WorkCap) * w4.bkzCfg.maxDim := rfl
  have h3 := hs.cfg_valid.1
  have h4 : 16 ≤ (16 + 8 * w4.w4WorkCap) * w4.bkzCfg.maxDim := by
    calc 16 = 16 * 1 := by omega
      _ ≤ (16 + 8 * w4.w4WorkCap) * w4.bkzCfg.maxDim := Nat.mul_le_mul (by omega) (by omega)
  unfold W4Region.limit at h1; omega

theorem w4Work_idx_lt_44 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) {idx : Nat} (hi : idx < 16) :
    W4Region.w4Work.base w4 + 16 + W4Region.w4Work.stride w4 * idx < 2 ^ 44 := by
  have hlim := hs.region_limit_lt_44 .w4Work (by decide)
  have hsz : W4Region.w4Work.size w4 = W4Region.w4Work.stride w4 * 16 := rfl
  have hst : W4Region.w4Work.stride w4 = 16 + 8 * w4.w4WorkCap := rfl
  have h1 : W4Region.w4Work.stride w4 * idx + 16 ≤ W4Region.w4Work.stride w4 * 16 := by
    have hle : W4Region.w4Work.stride w4 * (idx + 1) ≤ W4Region.w4Work.stride w4 * 16 :=
      Nat.mul_le_mul_left _ (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hle; omega
  unfold W4Region.limit at hlim; omega

theorem w4Work_stride_lt_33 {maxDim S a b : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) :
    W4Region.w4Work.stride w4 < 2 ^ 33 := by
  have hlim := hs.region_limit_lt_44 .w4Work (by decide)
  have hsz : W4Region.w4Work.size w4 = W4Region.w4Work.stride w4 * 16 := rfl
  have hst : W4Region.w4Work.stride w4 = 16 + 8 * w4.w4WorkCap := rfl
  have h1 := hs.w4_workCap_lt
  omega

theorem bv_shl3_eq {n : Nat} (hn : n < 2 ^ 60) :
    BitVec.ofNat 64 n <<< (3#6).toNat = BitVec.ofNat 64 (8 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 2 ^ (3 % 2 ^ 6) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring

theorem bv_shl5_eq {n : Nat} (hn : n < 2 ^ 58) :
    BitVec.ofNat 64 n <<< (5#6).toNat = BitVec.ofNat 64 (32 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [show 2 ^ (5 % 2 ^ 6) = 32 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  ring

theorem bv_shr5_eq {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (5#6).toNat = BitVec.ofNat 64 (n / 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show 2 ^ (5 % 2 ^ 6) = 32 by decide, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem bv_shr6_eq {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> (6#6).toNat = BitVec.ofNat 64 (n / 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [show 2 ^ (6 % 2 ^ 6) = 64 by decide, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

theorem bv_and31_eq {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& (31#64 : Word) = BitVec.ofNat 64 (n % 32) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, show 31 % 2 ^ 64 = 2 ^ 5 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 5 = 32 by decide]
  symm; exact Nat.mod_eq_of_lt (by omega)

theorem bv_and63_eq {n : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n &&& (63#64 : Word) = BitVec.ofNat 64 (n % 64) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hn, show 63 % 2 ^ 64 = 2 ^ 6 - 1 by norm_num,
    Nat.and_two_pow_sub_one_eq_mod, show 2 ^ 6 = 64 by decide]
  symm; exact Nat.mod_eq_of_lt (by omega)

theorem bv_srl_and1_eq (w : Word) {sh : Nat} (hsh : sh < 64) :
    (w >>> ((BitVec.ofNat 64 sh).toNat % 64)) &&& (1#64 : Word) =
      BitVec.ofNat 64 ((w.toNat >>> sh) &&& 1) := by
  apply BitVec.eq_of_toNat_eq
  have hsh' : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hsh (by norm_num : 64 < 2 ^ 64)), Nat.mod_eq_of_lt hsh]
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hsh', BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have h1 : (w.toNat >>> sh) &&& 1 < 2 ^ 64 := lt_of_le_of_lt Nat.and_le_right (by norm_num)
  rw [Nat.mod_eq_of_lt (by norm_num : 1 < 2 ^ 64), Nat.mod_eq_of_lt h1]

theorem bv_one_shl_eq {sh : Nat} (hsh : sh < 64) :
    (1#64 : Word) <<< ((BitVec.ofNat 64 sh).toNat % 64) = BitVec.ofNat 64 (2 ^ sh) := by
  apply BitVec.eq_of_toNat_eq
  have hsh' : (BitVec.ofNat 64 sh).toNat % 64 = sh := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans hsh (by norm_num : 64 < 2 ^ 64)), Nat.mod_eq_of_lt hsh]
  rw [BitVec.toNat_shiftLeft, hsh', BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by norm_num : 1 < 2 ^ 64), Nat.shiftLeft_eq, Nat.one_mul]

/-- Pure bitwise OR of a sum of disjoint bits with `2 ^ r` (where bit `r` was previously `0`)! -/
theorem bv_or_bit_sum {W : Nat} (hW : W ≤ 64) (g g' : Nat → Nat)
    (hg : ∀ k < W, g k ≤ 1) (hg' : ∀ k < W, g' k ≤ 1)
    {r : Nat} (hr : r < W) (hgr : g r = 0)
    (hstep : ∀ k < W, g' k = if k = r then 1 else g k) :
    BitVec.ofNat 64 (∑ k ∈ Finset.range W, g k * 2 ^ k) ||| BitVec.ofNat 64 (2 ^ r) =
      BitVec.ofNat 64 (∑ k ∈ Finset.range W, g' k * 2 ^ k) := by
  have hsum_lt : (∑ k ∈ Finset.range W, g k * 2 ^ k) < 2 ^ 64 :=
    lt_of_lt_of_le (nat_sum_bits_lt g hg) (Nat.pow_le_pow_right (by decide) hW)
  have hsum'_lt : (∑ k ∈ Finset.range W, g' k * 2 ^ k) < 2 ^ 64 :=
    lt_of_lt_of_le (nat_sum_bits_lt g' hg') (Nat.pow_le_pow_right (by decide) hW)
  have h2r_lt : 2 ^ r < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hor_lt : ((∑ k ∈ Finset.range W, g k * 2 ^ k) ||| 2 ^ r) < 2 ^ 64 :=
    Nat.or_lt_two_pow hsum_lt h2r_lt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum_lt, Nat.mod_eq_of_lt h2r_lt, Nat.mod_eq_of_lt hsum'_lt]
  apply Nat.eq_of_testBit_eq; intro m
  rw [Nat.testBit_lor]
  have htb : ∀ (x : Nat), x.testBit m = (((x >>> m) &&& 1) == 1) := fun x => by
    rw [nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : x / 2 ^ m % 2 = 1 <;> simp [h]
  rw [htb, htb, htb, nat_sum_bits_testBit g hg m, nat_sum_bits_testBit g' hg' m]
  have hpow_bit : ((2 ^ r >>> m) &&& 1) = if m = r then 1 else 0 := by
    rw [nat_and_one_eq_mod2, Nat.shiftRight_eq_div_pow]
    by_cases hmr : m = r
    · subst hmr; rw [ite_eq_left rfl, Nat.div_self (Nat.two_pow_pos _)]
    · rw [ite_eq_right hmr]
      rcases lt_or_gt_of_ne hmr with hlt | hgt
      · have hpow : 2 ^ r = 2 ^ m * 2 ^ (r - m) := by rw [← Nat.pow_add]; congr 1; omega
        have hdvd : 2 ∣ 2 ^ (r - m) := dvd_pow_self 2 (by omega)
        rw [hpow, Nat.mul_div_cancel_left _ (Nat.two_pow_pos m)]
        rcases hdvd with ⟨c, hc⟩; rw [hc, Nat.mul_mod_right]
      · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) hgt)]
  rw [hpow_bit]
  by_cases hmW : m < W
  · rw [ite_eq_left hmW, ite_eq_left hmW, hstep m hmW]
    by_cases hmr : m = r
    · subst hmr; simp [hgr]
    · simp [hmr]
  · rw [ite_eq_right hmW, ite_eq_right hmW, ite_eq_right (by omega : m ≠ r)]; rfl

theorem atOffset_add_shl3 (ptr : Word) {i : Nat} (hi : i < 2 ^ 60) :
    ptr + (BitVec.ofNat 64 i <<< (3#6).toNat) = atOffset ptr i := by
  rw [bv_shl3_eq hi]; rfl

theorem w4Work_limb_ne {w4 : W4Config} {heap : Nat} (idx : Nat) (hidx : idx < 16)
    (space : heap + w4TotalScratchBytes w4 ≤ 2 ^ 64) {a b : Nat}
    (ha : a < w4.w4WorkCap) (hb : b < w4.w4WorkCap) (hne : a ≠ b) :
    atOffset ((W4AnyCell.ofW4 ⟨.w4Work, idx⟩).pointer w4 heap) a ≠
      atOffset ((W4AnyCell.ofW4 ⟨.w4Work, idx⟩).pointer w4 heap) b := by
  let c : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, idx⟩
  rw [c.word_digit, c.word_digit]
  have h1 := c.word_nat w4 heap (by change idx < 16; omega) space (a + 2) (by change a + 2 < w4.w4WorkCap + 2; omega)
  have h2 := c.word_nat w4 heap (by change idx < 16; omega) space (b + 2) (by change b + 2 < w4.w4WorkCap + 2; omega)
  intro heq; have := congrArg BitVec.toNat heq; omega

/-! ## Section 2: Unpacking `seed` into `w4Work[0]` (`ZERO_W0`, `BITS_LOOP`, `TRIM_LOOP`, `babai_unpack_at`) -/

theorem babai_zero_w0_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (cnt : Nat) (hcnt : cnt ≤ w4.w4WorkCap) (hcnt60 : cnt < 2 ^ 60) :
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 0⟩
    ∀ (rem j : Nat) (s : State),
      j + rem = cnt →
      s.pc = pcAt IDX_W4_BABAI_ZERO_W0 →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x8 = BitVec.ofNat 64 cnt →
      s.getReg .x9 = BitVec.ofNat 64 j →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 7 + 2 ∧
        t.pc = pcAt IDX_W4_BABAI_BITS_INIT ∧
        (∀ d, j ≤ d → d < cnt → t.getMem (atOffset (dstC.pointer w4 heap) d) = 0#64) ∧
        (∀ addr, (∀ d, j ≤ d → d < cnt → addr ≠ atOffset (dstC.pointer w4 heap) d) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x9, .x10] → t.getReg r = s.getReg r) := by
  intro dstC rem
  have hseg := (w4Segs_BABAI_SUB w4 esc hw3).seg_BABAI_ZERO_W0; unfold segW4_BABAI_ZERO_W0 at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5
  induction rem with
  | zero =>
    intro j s hsum hpc h20 h8 h9
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_ZERO_W0; omega) (by unfold IDX_W4_BABAI_BITS_INIT; omega)
      .x9 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x9).toNat < (s.getReg .x8).toNat := by
      rw [h9, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    exact ⟨s1, bs1, k1, by omega, pc1, fun _ h1 h2 => by omega, fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro j s hsum hpc h20 h8 h9
    have hjlt : j < cnt := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_ZERO_W0; omega) (by unfold IDX_W4_BABAI_BITS_INIT; omega)
      .x9 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x9).toNat < (s.getReg .x8).toNat := by
      rw [h9, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hjlt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_ZERO_W0; omega) .x10 .x9 (by decide) 3#6 (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_ZERO_W0; omega) .x10 .x20 .x10 (by decide) (codeSlice_head c2) s2 pc2
    have h3_10 : s3.getReg .x10 = atOffset (dstC.pointer w4 heap) j := by
      rw [r3_10, r2 .x20 (by decide), r1 .x20, h20, r2_10, r1 .x9, h9, atOffset_add_shl3 _ (by omega)]
    have haddr : s3.getReg .x10 + signExtend12 0 = atOffset (dstC.pointer w4 heap) j := by
      rw [h3_10, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    have hval3 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s3.getReg .x10 + signExtend12 0) := by
      rw [haddr]; exact acc.w4AnyCell_digit dstC (by change 0 < 16; decide) j (by change j < w4.w4WorkCap; omega)
    obtain ⟨s4, k4, pc4, m4_eq, m4_oth, r4⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_BABAI_ZERO_W0; omega) .x10 .x0 0 (codeSlice_head c3) s3 pc3 hval3
    obtain ⟨s5, k5, pc5, m5, r5_9, r5⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_ZERO_W0; omega) .x9 .x9 (by decide) 1 (codeSlice_head c4) s4 pc4
    obtain ⟨s6, k6, pc6, m6, r6⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_ZERO_W0; omega) (by unfold IDX_W4_BABAI_ZERO_W0; omega) (codeSlice_head c5) s5 pc5
    have hpres6 : ∀ r, r ∉ [.x9, .x10] → s6.getReg r = s.getReg r := fun r hr =>
      (r6 r).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r).trans ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))
    obtain ⟨t, stR, cR, hstR, pcR, hZ, hOth, rR⟩ :=
      ih (j + 1) s6 (by omega) pc6 ((hpres6 .x20 (by decide)).trans h20) ((hpres6 .x8 (by decide)).trans h8)
        (by rw [r6 .x9, r5_9, r4 .x9, r3 .x9 (by decide), r2 .x9 (by decide), r1 .x9, h9, bv_add_one])
    have hm64 : s6.mem = s4.mem := m6.trans m5
    have hm30 : s3.mem = s.mem := m3.trans (m2.trans m1)
    refine ⟨t, _, (((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans cR, by omega, pcR, ?_, ?_, fun r hr => (rR r hr).trans (hpres6 r hr)⟩
    · intro d hd1 hd2
      by_cases hdj : d = j
      · subst hdj
        rw [hOth _ (fun u hu1 hu2 => w4Work_limb_ne 0 (by decide) acc.space (by omega) (by omega) (by omega)),
          show s6.getMem _ = s4.getMem _ from congrFun hm64 _, ← haddr, m4_eq, MachineState.getReg_x0]
      · exact hZ d (by omega) hd2
    · intro addr had
      rw [hOth addr (fun d hd1 hd2 => had d (by omega) hd2), show s6.getMem addr = s4.getMem addr from congrFun hm64 _,
        m4_oth addr (by rw [haddr]; exact had j le_rfl hjlt), show s3.getMem addr = s.getMem addr from congrFun hm30 _]

theorem babai_bits_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (hvQb : W4Region.w4QueryBuf.base w4 < 2 ^ 44)
    (acc : W4Access w4 (w4Image w4 esc) regions heap)
    (seed : Fin 6 → Word) (eI seedOff : Nat)
    (heI_le : eI ≤ 384) (hoff_le : seedOff + eI ≤ 384)
    (hcap : (eI + 31) / 32 + w4.wMuDigits ≤ w4.w4WorkCap) (hw64 : w4.wMuDigits ≤ 64) :
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 0⟩
    let limbVal : Nat → Nat → Word := fun b d =>
      BitVec.ofNat 64 (∑ k ∈ Finset.range 32, if 32 * d + k < b then seedBit seed (seedOff + 32 * d + k) * 2 ^ k else 0)
    ∀ (rem b : Nat) (s : State),
      b + rem = eI →
      s.pc = pcAt IDX_W4_BABAI_BITS_LOOP →
      s.getReg .x29 = BitVec.ofNat 64 heap →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x6 = BitVec.ofNat 64 eI →
      s.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits →
      s.getReg .x9 = BitVec.ofNat 64 seedOff →
      s.getReg .x10 = BitVec.ofNat 64 b →
      (∀ u : Fin 6, s.getMem ((⟨.w4QueryBuf, 5 + u.val⟩ : W4Word).address w4 heap) = seed u) →
      (∀ d < (eI + 31) / 32, s.getMem (atOffset (dstC.pointer w4 heap) (w4.wMuDigits + d)) = limbVal b d) →
      ∃ t st, Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 35 + 2 ∧
        t.pc = pcAt IDX_W4_BABAI_BITS_TRIM ∧
        (∀ d < (eI + 31) / 32, t.getMem (atOffset (dstC.pointer w4 heap) (w4.wMuDigits + d)) = limbVal eI d) ∧
        (∀ addr, (∀ d < (eI + 31) / 32, addr ≠ atOffset (dstC.pointer w4 heap) (w4.wMuDigits + d)) →
          t.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → t.getReg r = s.getReg r) := by
  intro dstC limbVal rem
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hseg := sl.seg_BABAI_BITS_LOOP; unfold segW4_BABAI_BITS_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c9, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c10, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c11, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c12, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c13, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c14, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c15, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c16, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c17, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c18, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c19, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c20, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdArr, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 c19 c20
  have hnseg := sl.seg_BABAI_BITS_NEXT; unfold segW4_BABAI_BITS_NEXT at hnseg
  obtain ⟨n0, h⟩ := codeSlice_w4Seq_cons hnseg; obtain ⟨n1, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at n1
  -- Decompose `w4LdArr .x13 .x12 (w4QueryBuf.base)` explicitly (memory-level, no `W4Realizes` needed!)
  have hqb_ne_w0 : ∀ (u : Fin 6) (d : Nat), d < (eI + 31) / 32 →
      (⟨.w4QueryBuf, 5 + u.val⟩ : W4Word).address w4 heap ≠ atOffset (dstC.pointer w4 heap) (w4.wMuDigits + d) := by
    intro u d hd
    rw [dstC.word_digit]
    exact (dstC.word_ne_w4Word w4 heap ⟨.w4QueryBuf, 5 + u.val⟩ (by change 0 < 16; decide)
      (by change 5 + u.val < 16; omega) acc.space (w4.wMuDigits + d + 2) (by change w4.wMuDigits + d + 2 < w4.w4WorkCap + 2; omega)).symm
  induction rem with
  | zero =>
    intro b s hsum hpc h29 h20 h6 h7 h9 h10 hSeed hLimbs
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_BITS_LOOP; omega) (by unfold IDX_W4_BABAI_BITS_TRIM; omega)
      .x10 .x6 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x10).toNat < (s.getReg .x6).toNat := by
      rw [h10, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    have hbe : b = eI := by omega
    subst hbe
    exact ⟨s1, bs1, k1, by omega, pc1, fun d hd => (congrFun m1 _).trans (hLimbs d hd),
      fun addr _ => congrFun m1 addr, fun r _ => r1 r⟩
  | succ rem' ih =>
    intro b s hsum hpc h29 h20 h6 h7 h9 h10 hSeed hLimbs
    have hblt : b < eI := by omega
    have hpos384 : seedOff + b < 384 := by omega
    have hw6 : (seedOff + b) / 64 < 6 := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_BITS_LOOP; omega) (by unfold IDX_W4_BABAI_BITS_TRIM; omega)
      .x10 .x6 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x10).toNat < (s.getReg .x6).toNat := by
      rw [h10, h6, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hblt
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_11, r2⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x11 .x9 .x10 (by decide) (codeSlice_head c1) s1 pc1
    have h2_11 : s2.getReg .x11 = BitVec.ofNat 64 (seedOff + b) := by
      rw [r2_11, r1 .x9, h9, r1 .x10, h10, ← BitVec.ofNat_add]
    obtain ⟨s3, k3, pc3, m3, r3_12, r3⟩ := ex_srli (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x12 .x11 (by decide) 6#6 (codeSlice_head c2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_12, r4⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x12 .x12 (by decide) 5 (codeSlice_head c3) s3 pc3
    have h4_12 : s4.getReg .x12 = BitVec.ofNat 64 (5 + (seedOff + b) / 64) := by
      rw [r4_12, r3_12, h2_11, bv_shr6_eq (by omega), show signExtend12 (5 : BitVec 12) = BitVec.ofNat 64 5 by decide,
        ← BitVec.ofNat_add, Nat.add_comm]
    -- Execute `w4LdArr .x13 .x12 (w4QueryBuf.base)` directly via its 4 constituent instructions:
    have hc4_seq : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_BITS_LOOP + (0 + (1 + (1 + (1 + (1 + 1))))))
        (w4Seq [loadConst7 .x31 (W4Region.w4QueryBuf.base w4), [.ADD .x31 .x29 .x31], [.SLLI .x16 .x12 3#6], [.ADD .x31 .x31 .x16], [.LD .x13 .x31 0]]) := by
      unfold w4LdArr at c4; exact c4
    obtain ⟨l0, hl⟩ := codeSlice_w4Seq_cons hc4_seq; obtain ⟨l1, hl⟩ := codeSlice_w4Seq_cons hl
    obtain ⟨l2, hl⟩ := codeSlice_w4Seq_cons hl; obtain ⟨l3, hl⟩ := codeSlice_w4Seq_cons hl
    obtain ⟨l4, _⟩ := codeSlice_w4Seq_cons hl
    simp only [List.length_cons, List.length_nil, len_loadConst7, Nat.add_assoc] at l1 l2 l3 l4
    obtain ⟨q1, kq1, pcq1, mq1, rq1_31, rq1⟩ := ex_loadConst7 (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x31 (by decide) _ hvQb l0 s4 pc4
    obtain ⟨q2, kq2, pcq2, mq2, rq2_31, rq2⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x31 .x29 .x31 (by decide) (codeSlice_head l1) q1 pcq1
    obtain ⟨q3, kq3, pcq3, mq3, rq3_16, rq3⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x16 .x12 (by decide) 3#6 (codeSlice_head l2) q2 pcq2
    obtain ⟨q4, kq4, pcq4, mq4, rq4_31, rq4⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x31 .x31 .x16 (by decide) (codeSlice_head l3) q3 pcq3
    have hq4_31 : q4.getReg .x31 = (⟨.w4QueryBuf, 5 + (seedOff + b) / 64⟩ : W4Word).address w4 heap := by
      have h29_4 : s4.getReg .x29 = BitVec.ofNat 64 heap := (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide)).trans ((r1 .x29).trans h29)))
      rw [rq4_31, rq3 .x31 (by decide), rq2_31, rq1 .x29 (by decide), h29_4, rq1_31, rq3_16,
        rq2 .x12 (by decide), rq1 .x12 (by decide), h4_12, bv_shl3_eq (by omega), ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      change BitVec.ofNat 64 (heap + W4Region.w4QueryBuf.base w4 + 8 * (5 + (seedOff + b) / 64)) =
        BitVec.ofNat 64 (heap + (W4Region.w4QueryBuf.base w4 + 8 * (5 + (seedOff + b) / 64)))
      rw [Nat.add_assoc]
    have hq4_val : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (q4.getReg .x31 + signExtend12 0) := by
      rw [hq4_31, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact acc.w4Word ⟨.w4QueryBuf, 5 + (seedOff + b) / 64⟩ (by change 5 + (seedOff + b) / 64 < 16; omega)
    obtain ⟨s5, kq5, pc5, mq5, r5_13, rq5⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x13 .x31 (by decide) 0 (codeSlice_head l4) q4 pcq4 hq4_val
    have k5 : Cps (w4Image w4 esc) regions s4 s5 11 11 := (((kq1.trans kq2).trans kq3).trans kq4).trans kq5
    have m5 : s5.mem = s4.mem := mq5.trans (mq4.trans (mq3.trans (mq2.trans mq1)))
    have h5_13 : s5.getReg .x13 = seed ⟨(seedOff + b) / 64, hw6⟩ := by
      rw [r5_13, hq4_31, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero,
        show q4.getMem _ = s.getMem _ from congrFun ((mq4.trans (mq3.trans (mq2.trans mq1))).trans (m4.trans (m3.trans (m2.trans m1)))) _]
      exact hSeed ⟨(seedOff + b) / 64, hw6⟩
    have r5_oth : ∀ r, r ∉ [.x13, .x16, .x31] → s5.getReg r = s4.getReg r := fun r hr =>
      (rq5 r (fun h => hr (by simp [h]))).trans ((rq4 r (fun h => hr (by simp [h]))).trans ((rq3 r (fun h => hr (by simp [h]))).trans ((rq2 r (fun h => hr (by simp [h]))).trans (rq1 r (fun h => hr (by simp [h]))))))
    have pc5' : s5.pc = pcAt (IDX_W4_BABAI_BITS_LOOP + (0 + (1 + (1 + (1 + (1 + (1 + 11))))))) := by
      rw [pc5]
    obtain ⟨s6, k6, pc6, m6, r6_14, r6⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x0 (by decide) 63 (codeSlice_head c5) s5 pc5'
    obtain ⟨s7, k7, pc7, m7, r7_14, r7⟩ := ex_and (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x11 .x14 (by decide) (codeSlice_head c6) s6 pc6
    obtain ⟨s8, k8, pc8, m8, r8_13, r8⟩ := ex_srl (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x13 .x13 .x14 (by decide) (codeSlice_head c7) s7 pc7
    obtain ⟨s9, k9, pc9, m9, r9_14, r9⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x0 (by decide) 1 (codeSlice_head c8) s8 pc8
    obtain ⟨s10, k10, pc10, m10, r10_13, r10⟩ := ex_and (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x13 .x13 .x14 (by decide) (codeSlice_head c9) s9 pc9
    obtain ⟨s11, bs11, k11, hbs11, pc11, m11, r11⟩ := ex_bne_jal (regions := regions)
      (by unfold IDX_W4_BABAI_BITS_LOOP; omega) (by unfold IDX_W4_BABAI_BITS_NEXT; omega)
      .x13 .x0 (codeSlice_head c10) (codeSlice_head (codeSlice_tail c10)) s10 pc10
    have h10_13 : s10.getReg .x13 = BitVec.ofNat 64 (seedBit seed (seedOff + b)) := by
      have h7_14 : s7.getReg .x14 = BitVec.ofNat 64 ((seedOff + b) % 64) := by
        rw [r7_14, r6 .x11 (by decide), r5_oth .x11 (by decide), r4 .x11 (by decide), r3 .x11 (by decide), h2_11,
          r6_14, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 (63 : BitVec 12) = 63#64 by decide,
          bv_and63_eq (by omega)]
      rw [r10_13, r9 .x13 (by decide), r8_13, r7 .x13 (by decide), r6 .x13 (by decide), h5_13, h7_14,
        r9_14, MachineState.getReg_x0, show (0#64 : Word) + signExtend12 (1 : BitVec 12) = 1#64 by decide,
        bv_srl_and1_eq _ (Nat.mod_lt _ (by decide))]
      unfold seedBit; simp only [hw6, ↓reduceDIte]
    have hm11 : s11.mem = s.mem := m11.trans (m10.trans (m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1)))))))))
    have hpres11 : ∀ r, r ∉ [.x11, .x12, .x13, .x14, .x16, .x31] → s11.getReg r = s.getReg r := fun r hr =>
      (r11 r).trans ((r10 r (fun h => hr (by subst h; decide))).trans ((r9 r (fun h => hr (by subst h; decide))).trans ((r8 r (fun h => hr (by subst h; decide))).trans
        ((r7 r (fun h => hr (by subst h; decide))).trans ((r6 r (fun h => hr (by subst h; decide))).trans ((r5_oth r (fun h => hr ((by decide : ∀ x ∈ ([.x13, .x16, .x31] : List Reg), x ∈ [.x11, .x12, .x13, .x14, .x16, .x31]) r h))).trans
          ((r4 r (fun h => hr (by subst h; decide))).trans ((r3 r (fun h => hr (by subst h; decide))).trans ((r2 r (fun h => hr (by subst h; decide))).trans (r1 r))))))))))
    have hToNext : ∃ sA stA, Cps (w4Image w4 esc) regions s11 sA stA stA ∧ stA ≤ 10 ∧
        sA.pc = pcAt IDX_W4_BABAI_BITS_NEXT ∧
        (∀ d < (eI + 31) / 32, sA.getMem (atOffset (dstC.pointer w4 heap) (w4.wMuDigits + d)) = limbVal (b + 1) d) ∧
        (∀ addr, (∀ d < (eI + 31) / 32, addr ≠ atOffset (dstC.pointer w4 heap) (w4.wMuDigits + d)) →
          sA.getMem addr = s.getMem addr) ∧
        (∀ r, r ∉ [.x11, .x12, .x13, .x14, .x15, .x16, .x31] → sA.getReg r = s.getReg r) := by
      have hbit01 := seedBit_le_one seed (seedOff + b)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hbit01 with hbit0 | hbit1
      · have heq0 : s10.getReg .x13 = s10.getReg .x0 := by rw [h10_13, hbit0, MachineState.getReg_x0]
        rw [ite_eq_right (not_not.mpr heq0)] at pc11
        refine ⟨s11, 0, Cps.refl _ _ _, by decide, pc11, ?_, fun addr _ => congrFun hm11 addr,
          fun r hr => hpres11 r (fun h => hr ((by decide : ∀ x ∈ ([.x11, .x12, .x13, .x14, .x16, .x31] : List Reg), x ∈ [.x11, .x12, .x13, .x14, .x15, .x16, .x31]) r h))⟩
        intro d hd
        rw [show s11.getMem _ = s.getMem _ from congrFun hm11 _, hLimbs d hd]
        dsimp only [limbVal]; apply congrArg (BitVec.ofNat 64); apply Finset.sum_congr rfl; intro k hk
        have hk32 : k < 32 := Finset.mem_range.mp hk
        by_cases h1 : 32 * d + k < b
        · rw [ite_eq_left h1, ite_eq_left (by omega : 32 * d + k < b + 1)]
        · by_cases h2 : 32 * d + k = b
          · rw [ite_eq_right h1, ite_eq_left (by omega : 32 * d + k < b + 1), show seedOff + 32 * d + k = seedOff + b by omega, hbit0, Nat.zero_mul]
          · rw [ite_eq_right h1, ite_eq_right (by omega : ¬ 32 * d + k < b + 1)]
      · have hne0 : s10.getReg .x13 ≠ s10.getReg .x0 := by rw [h10_13, hbit1, MachineState.getReg_x0]; decide
        rw [ite_eq_left hne0] at pc11
        have h11_10 : s11.getReg .x10 = BitVec.ofNat 64 b := (hpres11 .x10 (by decide)).trans h10
        have h11_7 : s11.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits := (hpres11 .x7 (by decide)).trans h7
        have h11_20 : s11.getReg .x20 = dstC.pointer w4 heap := (hpres11 .x20 (by decide)).trans h20
        have h11_13 : s11.getReg .x13 = 1#64 := by rw [r11 .x13, h10_13, hbit1]
        obtain ⟨a1, ka1, pca1, ma1, ra1_14, ra1⟩ := ex_srli (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x10 (by decide) 5#6 (codeSlice_head c11) s11 pc11
        obtain ⟨a2, ka2, pca2, ma2, ra2_14, ra2⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x14 .x7 (by decide) (codeSlice_head c12) a1 pca1
        obtain ⟨a3, ka3, pca3, ma3, ra3_14, ra3⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x14 (by decide) 3#6 (codeSlice_head c13) a2 pca2
        obtain ⟨a4, ka4, pca4, ma4, ra4_14, ra4⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x20 .x14 (by decide) (codeSlice_head c14) a3 pca3
        have ha4_14 : a4.getReg .x14 = atOffset (dstC.pointer w4 heap) (w4.wMuDigits + b / 32) := by
          rw [ra4_14, ra3 .x20 (by decide), ra2 .x20 (by decide), ra1 .x20 (by decide), h11_20,
            ra3_14, ra2_14, ra1_14, h11_10, bv_shr5_eq (by omega), ra1 .x7 (by decide), h11_7,
            ← BitVec.ofNat_add, Nat.add_comm (b / 32), atOffset_add_shl3 _ (by omega)]
        have ha4_addr : a4.getReg .x14 + signExtend12 0 = atOffset (dstC.pointer w4 heap) (w4.wMuDigits + b / 32) := by
          rw [ha4_14, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
        have hb32_lt : b / 32 < (eI + 31) / 32 := by omega
        have ha4_rw : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (a4.getReg .x14 + signExtend12 0) := by
          rw [ha4_addr]; exact acc.w4AnyCell_digit dstC (by change 0 < 16; decide) (w4.wMuDigits + b / 32) (by change w4.wMuDigits + b / 32 < w4.w4WorkCap; omega)
        obtain ⟨a5, ka5, pca5, ma5, ra5_15, ra5⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x15 .x14 (by decide) 0 (codeSlice_head c15) a4 pca4 ha4_rw
        obtain ⟨a6, ka6, pca6, ma6, ra6_12, ra6⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x12 .x0 (by decide) 31 (codeSlice_head c16) a5 pca5
        obtain ⟨a7, ka7, pca7, ma7, ra7_12, ra7⟩ := ex_and (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x12 .x10 .x12 (by decide) (codeSlice_head c17) a6 pca6
        obtain ⟨a8, ka8, pca8, ma8, ra8_13, ra8⟩ := ex_sll (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x13 .x13 .x12 (by decide) (codeSlice_head c18) a7 pca7
        obtain ⟨a9, ka9, pca9, ma9, ra9_15, ra9⟩ := ex_or (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x15 .x15 .x13 (by decide) (codeSlice_head c19) a8 pca8
        have ha9_14 : a9.getReg .x14 = a4.getReg .x14 :=
          (ra9 .x14 (by decide)).trans ((ra8 .x14 (by decide)).trans ((ra7 .x14 (by decide)).trans ((ra6 .x14 (by decide)).trans (ra5 .x14 (by decide)))))
        obtain ⟨a10, ka10, pca10, ma10_eq, ma10_oth, ra10⟩ := ex_store_mem (regions := regions) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) .x14 .x15 0 (codeSlice_head c20) a9 pca9 (by rw [ha9_14]; exact ha4_rw)
        have hma9 : a9.mem = s.mem := (ma9.trans (ma8.trans (ma7.trans (ma6.trans (ma5.trans (ma4.trans (ma3.trans (ma2.trans ma1)))))))).trans hm11
        have ha9_15 : a9.getReg .x15 = limbVal (b + 1) (b / 32) := by
          have ha5_15 : a5.getReg .x15 = limbVal b (b / 32) := by
            rw [ra5_15, ha4_addr, show a4.getMem _ = s.getMem _ from congrFun ((ma4.trans (ma3.trans (ma2.trans ma1))).trans hm11) _, hLimbs (b / 32) hb32_lt]
          have ha7_12 : a7.getReg .x12 = BitVec.ofNat 64 (b % 32) := by
            rw [ra7_12, ra6 .x10 (by decide), ra5 .x10 (by decide), ra4 .x10 (by decide), ra3 .x10 (by decide),
              ra2 .x10 (by decide), ra1 .x10 (by decide), h11_10, ra6_12, MachineState.getReg_x0,
              show (0#64 : Word) + signExtend12 (31 : BitVec 12) = 31#64 by decide, bv_and31_eq (by omega)]
          have ha8_13 : a8.getReg .x13 = BitVec.ofNat 64 (2 ^ (b % 32)) := by
            rw [ra8_13, ra7 .x13 (by decide), ra6 .x13 (by decide), ra5 .x13 (by decide), ra4 .x13 (by decide),
              ra3 .x13 (by decide), ra2 .x13 (by decide), ra1 .x13 (by decide), h11_13, ha7_12,
              bv_one_shl_eq (by omega)]
          rw [ra9_15, ra8 .x15 (by decide), ra7 .x15 (by decide), ra6 .x15 (by decide), ha5_15, ha8_13]
          dsimp only [limbVal]
          have h1 : ∀ k < 32, (if 32 * (b / 32) + k < b then seedBit seed (seedOff + 32 * (b / 32) + k) else 0) ≤ 1 := fun k _ => by
            split_ifs; exact seedBit_le_one _ _; exact Nat.zero_le 1
          have h2 : ∀ k < 32, (if 32 * (b / 32) + k < b + 1 then seedBit seed (seedOff + 32 * (b / 32) + k) else 0) ≤ 1 := fun k _ => by
            split_ifs; exact seedBit_le_one _ _; exact Nat.zero_le 1
          have hrew1 : (∑ k ∈ Finset.range 32, if 32 * (b / 32) + k < b then seedBit seed (seedOff + 32 * (b / 32) + k) * 2 ^ k else 0) =
              ∑ k ∈ Finset.range 32, (if 32 * (b / 32) + k < b then seedBit seed (seedOff + 32 * (b / 32) + k) else 0) * 2 ^ k :=
            Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          have hrew2 : (∑ k ∈ Finset.range 32, if 32 * (b / 32) + k < b + 1 then seedBit seed (seedOff + 32 * (b / 32) + k) * 2 ^ k else 0) =
              ∑ k ∈ Finset.range 32, (if 32 * (b / 32) + k < b + 1 then seedBit seed (seedOff + 32 * (b / 32) + k) else 0) * 2 ^ k :=
            Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          rw [hrew1, hrew2]
          exact bv_or_bit_sum (by decide : 32 ≤ 64) _ _ h1 h2 (Nat.mod_lt b (by decide))
            (by rw [ite_eq_right (by omega)]) (fun k hk => by
              by_cases hkr : k = b % 32
              · subst hkr; rw [ite_eq_left rfl, ite_eq_left (by omega), show seedOff + 32 * (b / 32) + b % 32 = seedOff + b by omega, hbit1]
              · rw [ite_eq_right hkr]
                by_cases hlt' : 32 * (b / 32) + k < b
                · rw [ite_eq_left hlt', ite_eq_left (by omega)]
                · rw [ite_eq_right hlt', ite_eq_right (by omega)])
        refine ⟨a10, 10, ((((((((ka1.trans ka2).trans ka3).trans ka4).trans ka5).trans ka6).trans ka7).trans ka8).trans ka9).trans ka10,
          le_rfl, by simpa only [IDX_W4_BABAI_BITS_LOOP, IDX_W4_BABAI_BITS_NEXT] using pca10, ?_, ?_, fun r hr => ?_⟩
        · intro d hd
          by_cases hdb : d = b / 32
          · subst hdb; rw [← ha4_addr, ← ha9_14, ma10_eq, ha9_15]
          · rw [ma10_oth _ (by rw [ha9_14, ha4_addr]; exact w4Work_limb_ne 0 (by decide) acc.space (by omega) (by omega) (by omega)),
              show a9.getMem _ = s.getMem _ from congrFun hma9 _, hLimbs d hd]
            dsimp only [limbVal]; apply congrArg (BitVec.ofNat 64); apply Finset.sum_congr rfl; intro k hk
            have hk32 : k < 32 := Finset.mem_range.mp hk
            have hne : 32 * d + k ≠ b := by omega
            by_cases hlt' : 32 * d + k < b
            · rw [ite_eq_left hlt', ite_eq_left (by omega)]
            · rw [ite_eq_right hlt', ite_eq_right (by omega)]
        · intro addr had
          rw [ma10_oth addr (by rw [ha9_14, ha4_addr]; exact had (b / 32) hb32_lt), show a9.getMem addr = s.getMem addr from congrFun hma9 _]
        · exact (ra10 r).trans ((ra9 r (fun h => hr (by subst h; decide))).trans ((ra8 r (fun h => hr (by subst h; decide))).trans
            ((ra7 r (fun h => hr (by subst h; decide))).trans ((ra6 r (fun h => hr (by subst h; decide))).trans ((ra5 r (fun h => hr (by subst h; decide))).trans
              ((ra4 r (fun h => hr (by subst h; decide))).trans ((ra3 r (fun h => hr (by subst h; decide))).trans ((ra2 r (fun h => hr (by subst h; decide))).trans
                ((ra1 r (fun h => hr (by subst h; decide))).trans (hpres11 r (fun h => hr ((by decide : ∀ x ∈ ([.x11, .x12, .x13, .x14, .x16, .x31] : List Reg), x ∈ [.x11, .x12, .x13, .x14, .x15, .x16, .x31]) r h))))))))))))
    obtain ⟨sA, stA, kA, hstA, pcA, hLimbsA, hOthA, rA⟩ := hToNext
    obtain ⟨sN1, kN1, pcN1, mN1, rN1_10, rN1⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_BITS_NEXT; omega) .x10 .x10 (by decide) 1 (codeSlice_head n0) sA pcA
    obtain ⟨sN2, kN2, pcN2, mN2, rN2⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_BITS_NEXT; omega) (by unfold IDX_W4_BABAI_BITS_LOOP; omega) (codeSlice_head n1) sN1 pcN1
    have hpresN : ∀ r, r ∉ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31] → sN2.getReg r = s.getReg r := fun r hr =>
      (rN2 r).trans ((rN1 r (fun h => hr (by subst h; decide))).trans (rA r (fun h => hr ((by decide : ∀ x ∈ ([.x11, .x12, .x13, .x14, .x15, .x16, .x31] : List Reg), x ∈ [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x31]) r h))))
    have hmNA : sN2.mem = sA.mem := mN2.trans mN1
    obtain ⟨t, stR, cR, hstR, pcR, hLimbsR, hOthR, rR⟩ :=
      ih (b + 1) sN2 (by omega) pcN2 ((hpresN .x29 (by decide)).trans h29) ((hpresN .x20 (by decide)).trans h20)
        ((hpresN .x6 (by decide)).trans h6) ((hpresN .x7 (by decide)).trans h7) ((hpresN .x9 (by decide)).trans h9)
        (by rw [rN2 .x10, rN1_10, rA .x10 (by decide), h10, bv_add_one])
        (fun u => (congrFun hmNA _).trans ((hOthA _ (hqb_ne_w0 u)).trans (hSeed u)))
        (fun d hd => (congrFun hmNA _).trans (hLimbsA d hd))
    have hcIter := ((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans kA).trans kN1).trans kN2
    refine ⟨t, _, hcIter.trans cR,
      by omega, pcR, hLimbsR, fun addr had => (hOthR addr had).trans ((congrFun hmNA addr).trans (hOthA addr had)),
      fun r hr => (rR r hr).trans (hpresN r hr)⟩

theorem babai_trim_loop_at {w4 : W4Config} {esc : W4EscParams} {regions : Option MemoryRegions} {heap : Nat}
    (hw3 : w4.bkzCfg.w3Mode = true) (acc : W4Access w4 (w4Image w4 esc) regions heap) :
    let dstC : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 0⟩
    ∀ (rem len : Nat) (s : State),
      len ≤ w4.w4WorkCap → len < 2 ^ 60 → 1 ≤ len → rem + 1 = len →
      s.pc = pcAt IDX_W4_BABAI_TRIM_LOOP →
      s.getReg .x20 = dstC.pointer w4 heap →
      s.getReg .x12 = 1#64 →
      s.getReg .x8 = BitVec.ofNat 64 len →
      ∃ len' t st, 1 ≤ len' ∧ len' ≤ len ∧
        Cps (w4Image w4 esc) regions s t st st ∧ st ≤ rem * 10 + 4 ∧
        t.pc = pcAt IDX_W4_BABAI_TRIM_DONE ∧ t.mem = s.mem ∧
        t.getReg .x8 = BitVec.ofNat 64 len' ∧
        (∀ d, len' ≤ d → d < len → s.getMem (atOffset (dstC.pointer w4 heap) d) = 0#64) ∧
        (len' = 1 ∨ s.getMem (atOffset (dstC.pointer w4 heap) (len' - 1)) ≠ 0#64) ∧
        (∀ r, r ∉ [.x8, .x10, .x11] → t.getReg r = s.getReg r) := by
  intro dstC rem
  have hseg := (w4Segs_BABAI_SUB w4 esc hw3).seg_BABAI_TRIM_LOOP; unfold segW4_BABAI_TRIM_LOOP at hseg
  obtain ⟨c0, h⟩ := codeSlice_w4Seq_cons hseg; obtain ⟨c1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨c6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨c7, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, Nat.add_assoc] at c1 c2 c3 c4 c5 c6 c7
  induction rem with
  | zero =>
    intro len s hcap h60 h1 hsum hpc h20 h12 h8
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) (by unfold IDX_W4_BABAI_TRIM_DONE; omega)
      .x12 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hnot : ¬ (s.getReg .x12).toNat < (s.getReg .x8).toNat := by
      rw [h12, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [ite_eq_right hnot] at pc1
    exact ⟨len, s1, bs1, h1, le_rfl, k1, by omega, pc1, m1, (r1 .x8).trans h8,
      fun _ h1' h2' => by omega, Or.inl (by omega), fun r _ => r1 r⟩
  | succ rem' ih =>
    intro len s hcap h60 h1 hsum hpc h20 h12 h8
    have hlen2 : 1 < len := by omega
    obtain ⟨s1, bs1, k1, hbs1, pc1, m1, r1⟩ := ex_bltu_jal (regions := regions)
      (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) (by unfold IDX_W4_BABAI_TRIM_DONE; omega)
      .x12 .x8 (codeSlice_head c0) (codeSlice_head (codeSlice_tail c0)) s hpc
    have hlt : (s.getReg .x12).toNat < (s.getReg .x8).toNat := by
      rw [h12, h8, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact hlen2
    rw [ite_eq_left hlt] at pc1
    obtain ⟨s2, k2, pc2, m2, r2_10, r2⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) .x10 .x8 (by decide) (-1) (codeSlice_head c1) s1 pc1
    obtain ⟨s3, k3, pc3, m3, r3_10, r3⟩ := ex_slli (regions := regions) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) .x10 .x10 (by decide) 3#6 (codeSlice_head c2) s2 pc2
    obtain ⟨s4, k4, pc4, m4, r4_10, r4⟩ := ex_add (regions := regions) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) .x10 .x20 .x10 (by decide) (codeSlice_head c3) s3 pc3
    have h4_10 : s4.getReg .x10 = atOffset (dstC.pointer w4 heap) (len - 1) := by
      rw [r4_10, r3 .x20 (by decide), r2 .x20 (by decide), r1 .x20, h20, r3_10, r2_10, r1 .x8, h8,
        bv_sub_one (by omega) (by omega), atOffset_add_shl3 _ (by omega)]
    have haddr4 : s4.getReg .x10 + signExtend12 0 = atOffset (dstC.pointer w4 heap) (len - 1) := by
      rw [h4_10, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    have hval4 : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regions (s4.getReg .x10 + signExtend12 0) := by
      rw [haddr4]; exact acc.w4AnyCell_digit dstC (by change 0 < 16; decide) (len - 1) (by change len - 1 < w4.w4WorkCap; omega)
    obtain ⟨s5, k5, pc5, m5, r5_11, r5⟩ := ex_load_mem (regions := regions) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) .x11 .x10 (by decide) 0 (codeSlice_head c4) s4 pc4 hval4
    obtain ⟨s6, bs6, k6, hbs6, pc6, m6, r6⟩ := ex_beq_jal (regions := regions)
      (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) (by unfold IDX_W4_BABAI_TRIM_DONE; omega)
      .x11 .x0 (codeSlice_head c5) (codeSlice_head (codeSlice_tail c5)) s5 pc5
    have hm6 : s6.mem = s.mem := m6.trans (m5.trans (m4.trans (m3.trans (m2.trans m1))))
    have h5_11 : s5.getReg .x11 = s.getMem (atOffset (dstC.pointer w4 heap) (len - 1)) := by
      rw [r5_11, haddr4, show s4.getMem _ = s.getMem _ from congrFun (m4.trans (m3.trans (m2.trans m1))) _]
    have hpres6 : ∀ r, r ∉ [.x10, .x11] → s6.getReg r = s.getReg r := fun r hr =>
      (r6 r).trans ((r5 r (fun h => hr (by simp [h]))).trans ((r4 r (fun h => hr (by simp [h]))).trans
        ((r3 r (fun h => hr (by simp [h]))).trans ((r2 r (fun h => hr (by simp [h]))).trans (r1 r)))))
    by_cases htop0 : s.getMem (atOffset (dstC.pointer w4 heap) (len - 1)) = 0#64
    · have heq : s5.getReg .x11 = s5.getReg .x0 := by rw [h5_11, htop0, MachineState.getReg_x0]
      rw [ite_eq_left heq] at pc6
      obtain ⟨s7, k7, pc7, m7, r7_8, r7⟩ := ex_addi (regions := regions) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) .x8 .x8 (by decide) (-1) (codeSlice_head c6) s6 pc6
      obtain ⟨s8, k8, pc8, m8, r8⟩ := ex_jal_x0 (regions := regions) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) (by unfold IDX_W4_BABAI_TRIM_LOOP; omega) (codeSlice_head c7) s7 pc7
      have hm8 : s8.mem = s.mem := (m8.trans m7).trans hm6
      have hpres8 : ∀ r, r ∉ [.x8, .x10, .x11] → s8.getReg r = s.getReg r := fun r hr =>
        (r8 r).trans ((r7 r (fun h => hr (by simp [h]))).trans (hpres6 r (fun h => hr (by simp [h]))))
      obtain ⟨len', t, stR, h1', hle', cR, hstR, pcR, mR, rR8, hZR, hTopR, rROth⟩ :=
        ih (len - 1) s8 (by omega) (by omega) (by omega) (by omega) pc8
          ((hpres8 .x20 (by decide)).trans h20) ((hpres8 .x12 (by decide)).trans h12)
          (by rw [r8 .x8, r7_8, hpres6 .x8 (by decide), h8, bv_sub_one (by omega) (by omega)])
      refine ⟨len', t, _, h1', by omega, (((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans cR,
        by omega, pcR, mR.trans hm8, rR8, ?_, ?_, fun r hr => (rROth r hr).trans (hpres8 r hr)⟩
      · intro d hd1 hd2
        by_cases hdeq : d = len - 1
        · subst hdeq; exact htop0
        · rw [show s.getMem _ = s8.getMem _ from (congrFun hm8 _).symm]; exact hZR d hd1 (by omega)
      · rcases hTopR with h | h
        · exact Or.inl h
        · exact Or.inr (by rw [show s.getMem _ = s8.getMem _ from (congrFun hm8 _).symm]; exact h)
    · have hne : s5.getReg .x11 ≠ s5.getReg .x0 := by rw [h5_11, MachineState.getReg_x0]; exact htop0
      rw [ite_eq_right hne] at pc6
      exact ⟨len, s6, _, h1, le_rfl, ((((k1.trans k2).trans k3).trans k4).trans k5).trans k6, by omega,
        pc6, hm6, (hpres6 .x8 (by decide)).trans h8, fun _ h1' h2' => by omega, Or.inr htop0,
        fun r hr => hpres6 r (fun h => hr (by simp [h]))⟩

/-- Helper: reconstruct exact `Digit32.value` of the unpacked limbs from `babai_bits_loop_at`! -/
theorem unpack_limbs_value {m w eBits : Nat} (eAlloc : Fin m → Nat) (seed : Fin 6 → Word)
    (i : Fin m) (he_pos : 0 < eAlloc i) :
    let cnt := (eAlloc i + 31) / 32 + w
    let ws : List Word := List.ofFn (fun d : Fin cnt =>
      if d.val < w then 0#64
      else BitVec.ofNat 64 (∑ k ∈ Finset.range 32,
        if 32 * (d.val - w) + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * (d.val - w) + k) * 2 ^ k else 0))
    Digit32.Digits ws ∧ Digit32.value ws = unpackZRaw eAlloc seed i * 2 ^ (32 * w) := by
  intro cnt ws
  have hbase : Digit32.base = 2 ^ 32 := by unfold Digit32.base; norm_num
  have h32_64 : 2 ^ 32 < 2 ^ 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 32 < 64)
  have hdig : Digit32.Digits ws := by
    intro x hx
    rcases List.mem_ofFn.mp hx with ⟨d, rfl⟩
    unfold Digit32.Digit; rw [hbase]
    split_ifs
    · simp only [BitVec.toNat_ofNat, Nat.zero_mod]; exact Nat.two_pow_pos 32
    · rw [BitVec.toNat_ofNat]
      have hlt32 : (∑ k ∈ Finset.range 32,
          if 32 * (d.val - w) + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * (d.val - w) + k) * 2 ^ k else 0) < 2 ^ 32 := by
        have hrew : (∑ k ∈ Finset.range 32,
            if 32 * (d.val - w) + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * (d.val - w) + k) * 2 ^ k else 0) =
            ∑ k ∈ Finset.range 32, (if 32 * (d.val - w) + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * (d.val - w) + k) else 0) * 2 ^ k :=
          Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        rw [hrew]
        exact nat_sum_bits_lt _ (fun k _ => by split_ifs; exact seedBit_le_one _ _; exact Nat.zero_le 1)
      rw [Nat.mod_eq_of_lt (lt_trans hlt32 h32_64)]; exact hlt32
  refine ⟨hdig, ?_⟩
  let q := (eAlloc i + 31) / 32
  let hiWs : List Word := List.ofFn (fun d : Fin q =>
    BitVec.ofNat 64 (∑ k ∈ Finset.range 32,
      if 32 * d.val + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * d.val + k) * 2 ^ k else 0))
  have hsplit : ws = List.replicate w 0#64 ++ hiWs := by
    apply List.ext_getElem
    · simp only [ws, hiWs, cnt, q, List.length_ofFn, List.length_append, List.length_replicate]; omega
    · intro j hj1 hj2
      simp only [ws, List.length_ofFn, cnt, q] at hj1
      simp only [ws, List.getElem_ofFn]
      by_cases hjw : j < w
      · rw [ite_eq_left hjw, List.getElem_append_left (by simp [hjw]), List.getElem_replicate]
      · rw [ite_eq_right hjw, List.getElem_append_right (by simp; omega)]
        simp only [hiWs, List.length_replicate, List.getElem_ofFn]
  rw [hsplit, digit32_value_replicate_zero_append]
  apply congrArg (· * 2 ^ (32 * w))
  -- Show `Digit32.value hiWs = unpackZRaw eAlloc seed i`!
  have hval_ofFn : ∀ (r : Nat) (f : Nat → Nat), (∀ d < r, f d < 2 ^ 32) →
      Digit32.value (List.ofFn (fun d : Fin r => BitVec.ofNat 64 (f d.val))) =
        ∑ d ∈ Finset.range r, f d * 2 ^ (32 * d) := by
    intro r
    induction r with
    | zero => intro _ _; simp [Digit32.value]
    | succ r ih =>
      intro f hf
      have hcons : List.ofFn (fun d : Fin (r + 1) => BitVec.ofNat 64 (f d.val)) =
          BitVec.ofNat 64 (f 0) :: List.ofFn (fun d : Fin r => BitVec.ofNat 64 (f (d.val + 1))) := by
        rw [List.ofFn_succ]; rfl
      rw [hcons, Digit32.value, ih (fun d => f (d + 1)) (fun d hd => hf (d + 1) (by omega)),
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (lt_trans (hf 0 (Nat.zero_lt_succ r)) h32_64),
        Finset.sum_range_succ', hbase, Nat.mul_zero, pow_zero, Nat.mul_one, Finset.mul_sum, Nat.add_comm]
      apply congrArg (· + f 0); apply Finset.sum_congr rfl; intro d _
      rw [show 32 * (d + 1) = 32 + 32 * d by omega, Nat.pow_add, Nat.mul_left_comm]
  rw [hval_ofFn q (fun d => ∑ k ∈ Finset.range 32,
      if 32 * d + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * d + k) * 2 ^ k else 0)
    (fun d _ => by
      have hrew : (∑ k ∈ Finset.range 32, if 32 * d + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * d + k) * 2 ^ k else 0) =
          ∑ k ∈ Finset.range 32, (if 32 * d + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * d + k) else 0) * 2 ^ k :=
        Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
      rw [hrew]; exact nat_sum_bits_lt _ (fun k _ => by split_ifs; exact seedBit_le_one _ _; exact Nat.zero_le 1))]
  have hprod : (∑ d ∈ Finset.range q, (∑ k ∈ Finset.range 32,
        if 32 * d + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * d + k) * 2 ^ k else 0) * 2 ^ (32 * d)) =
      ∑ p ∈ Finset.range q ×ˢ Finset.range 32,
        if 32 * p.1 + p.2 < eAlloc i then seedBit seed (seedStart eAlloc i.val + (32 * p.1 + p.2)) * 2 ^ (32 * p.1 + p.2) else 0 := by
    rw [Finset.sum_product]; apply Finset.sum_congr rfl; intro d _
    rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro k _
    split_ifs
    · rw [Nat.mul_assoc, ← Nat.pow_add, Nat.add_comm k, Nat.add_assoc]
    · simp
  rw [hprod]
  have hbij : (∑ p ∈ Finset.range q ×ˢ Finset.range 32,
        if 32 * p.1 + p.2 < eAlloc i then seedBit seed (seedStart eAlloc i.val + (32 * p.1 + p.2)) * 2 ^ (32 * p.1 + p.2) else 0) =
      ∑ b ∈ Finset.range (32 * q),
        if b < eAlloc i then seedBit seed (seedStart eAlloc i.val + b) * 2 ^ b else 0 := by
    refine Finset.sum_nbij (fun p => 32 * p.1 + p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp; simp only [Finset.mem_product, Finset.mem_range] at hp; exact Finset.mem_range.mpr (by omega)
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range] at hp1 hp2
      dsimp only at heq
      exact Prod.ext (by omega) (by omega)
    · intro b hb; have hb' := Finset.mem_range.mp hb
      exact ⟨(b / 32, b % 32), by simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_range]; exact ⟨Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt b (by decide)⟩, Nat.div_add_mod b 32⟩
  rw [hbij]
  unfold unpackZRaw
  symm
  have hle : eAlloc i ≤ 32 * q := by dsimp only [q]; omega
  have hsumEq : (∑ b ∈ Finset.range (eAlloc i), seedBit seed (seedStart eAlloc i.val + b) * 2 ^ b) =
      ∑ b ∈ Finset.range (eAlloc i), if b < eAlloc i then seedBit seed (seedStart eAlloc i.val + b) * 2 ^ b else 0 :=
    Finset.sum_congr rfl fun b hb => (ite_eq_left (Finset.mem_range.mp hb)).symm
  rw [hsumEq]
  exact Finset.sum_subset (Finset.range_mono hle) (fun b _ hnot => by
    simp only [Finset.mem_range, not_lt] at hnot; exact ite_eq_right (by omega))

/-- Unpacking coordinate `i` from `seed` into `w4Work[0]` (`IDX_W4_BABAI_I_LOOP → IDX_W4_BABAI_ACC_INIT`). -/
theorem babai_unpack_at {maxDim S a b p k mStar : Nat} {w4 : W4Config} {esc : W4EscParams}
    (hs : W4SpaceOk maxDim w4 esc S a b) (bp : W4BabaiParams w4 esc)
    (hkp : k ≤ p) (hp : p ≤ maxDim) (hm1 : 1 ≤ mStar) (hmk : mStar ≤ k)
    {basis : Basis k} {bMat : Hex.Matrix Int k k}
    {pAlloc eAlloc : Fin mStar → Nat} {muInt : Fin mStar → Fin mStar → Int}
    (seed : Fin 6 → Word) (i : Fin mStar) {s0 : State}
    {live : BkzCell → Prop} {w3Live : W3Cell → Prop} {w4Live : W4Cell → Prop}
    {cells : AnyCell → Int} {w3Cells : W3Cell → Int} {w4Cells : W4Cell → Int}
    {words : BkzWord → Word} {w3Words : W3Word → Word} {w4Words : W4Word → Word}
    (core0 : W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat s0
      live w3Live w4Live cells w3Cells w4Cells words w3Words w4Words)
    (prep0 : W4PrepState w4 esc bMat mStar hm1 hmk w4Live w4Cells w4Words pAlloc eAlloc muInt)
    (hSeed : ∀ u : Fin 6, w4Words ⟨.w4QueryBuf, 5 + u.val⟩ = seed u)
    (hZ0 : w4Words ⟨.w4ZRaw, 0⟩ = BitVec.ofNat 64 i.val)
    (hZ3 : w4Words ⟨.w4ZRaw, 3⟩ = BitVec.ofNat 64 (seedStart eAlloc i.val))
    (hpc0 : s0.pc = pcAt IDX_W4_BABAI_I_LOOP) :
    let regs4 := some (w4ExtRegs w4 esc p k S a b)
    ∃ t st w4Live' w4Cells' w4Words',
      Cps (w4Image w4 esc) regs4 s0 t st st ∧
      st ≤ 40 * eAlloc i + 17 * w4.wMuDigits + 260 ∧
      t.pc = pcAt IDX_W4_BABAI_ACC_INIT ∧
      W4CoreInv (maxDim := maxDim) (S := S) (a := a) (b := b) (p := p) w4 esc basis bMat t
        live w3Live w4Live' cells w3Cells w4Cells' words w3Words w4Words' ∧
      (∀ w : W4Word, w ≠ ⟨.w4ZRaw, 3⟩ → w4Words' w = w4Words w) ∧
      w4Words' ⟨.w4ZRaw, 3⟩ = BitVec.ofNat 64 (seedStart eAlloc i.val + eAlloc i) ∧
      (∀ c : W4Cell, c ≠ ⟨.w4Work, 0⟩ → (w4Live c → w4Live' c) ∧ w4Cells' c = w4Cells c) ∧
      w4Live' ⟨.w4Work, 0⟩ ∧
      w4Cells' ⟨.w4Work, 0⟩ = (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) := by
  intro regs4
  have pp := bp.prep
  have hacc := hs.w4Access hkp hp
  have hw3 := hs.w3_on
  have hk1024 : k ≤ 1024 := (hkp.trans hp).trans hs.maxDim_le
  have hkCfg : k ≤ w4.bkzCfg.maxDim := (hkp.trans hp).trans hs.dim_le_cfg
  have hmu1 := pp.hwMu1; have hmu64 := pp.hwMu_le; have hcapGe := bp.hwWorkCap_ge
  have hvZ0 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvZ3 : W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 3 < 2 ^ 44 :=
    hs.w4Word_offset_lt_44 .w4ZRaw (by decide) 3 (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
  have hvE := hs.w4Region_base_lt_44 .w4E
  have hvQb := hs.w4Region_base_lt_44 .w4QueryBuf
  have hW0b := w4Work_idx_lt_44 hs (idx := 0) (by decide)
  have hpart := (start_partition eAlloc).1 i
  have heI_le : eAlloc i ≤ 384 := by
    have h1 : eAlloc i ≤ ∑ j : Fin mStar, eAlloc j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have := pp.heBits_le; have := prep0.hsumE; omega
  have hoff_le : seedStart eAlloc i.val + eAlloc i ≤ 384 := by
    have h1 : seedStart eAlloc i.val + eAlloc i ≤ ∑ j : Fin mStar, eAlloc j := hpart
    have := pp.heBits_le; have := prep0.hsumE; omega
  have sl := w4Segs_BABAI_SUB w4 esc hw3
  have hi_s := sl.seg_BABAI_I_LOOP; unfold segW4_BABAI_I_LOOP at hi_s
  obtain ⟨a0, h⟩ := codeSlice_w4Seq_cons hi_s; obtain ⟨a1, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a3, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a4, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a5, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a6, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a7, h⟩ := codeSlice_w4Seq_cons h
  obtain ⟨a8, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨a9, _⟩ := codeSlice_w4Seq_cons h
  simp only [List.length_cons, List.length_nil, len_w4LdConst, len_w4LdArr, len_loadCellPtrConst, len_loadConst5, Nat.add_assoc] at a1 a2 a3 a4 a5 a6 a7 a8 a9
  have ha0' : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_I_LOOP (w4LdConst .x5 (W4WordKind.w4ZRaw.toRegion.base w4 + 8 * 0)) := by simpa [W4WordKind.toRegion] using a0
  have ha1' : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_I_LOOP + 9) (w4LdArr .x6 .x5 (W4WordKind.w4E.toRegion.base w4)) := a1
  obtain ⟨s1, k1, pc1, m1, r1_5, r1⟩ := ex_w4_ld_const_slice (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
    .x5 (by decide) .w4ZRaw 0 (by change 0 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hvZ0 ha0' s0 hpc0 core0.w3.reg29 core0.realizes hacc
  obtain ⟨s2, k2, pc2, m2, r2_6, r2⟩ := ex_w4_ld_arr_slice (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
    .x6 .x5 (by decide) (by decide) .w4E (by change i.val < w4.bkzCfg.maxDim; omega) hvE (by omega)
    ha1' s1 pc1 ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29) (r1_5.trans hZ0) (core0.realizes.of_mem_eq m1) hacc
  obtain ⟨s3, k3, pc3, m3, r3_20, r3⟩ := ex_w4_loadCellPtrConst (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
    .x20 (by decide) (by decide) (W4Region.w4Work.base w4) (W4Region.w4Work.stride w4) 0 hW0b a2 s2 pc2
    ((r2 .x29 (by decide) (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29))
  obtain ⟨s4, k4, pc4, m4, r4_7, r4⟩ := ex_loadConst5 (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
    .x7 (by decide) w4.wMuDigits (by omega) a3 s3 pc3
  let w0C : W4AnyCell := W4AnyCell.ofW4 ⟨.w4Work, 0⟩
  have hw0P : w0C.placed w4 := by change 0 < 16; decide
  have h4_20 : s4.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r4 .x20 (by decide)).trans (r3_20.trans (w4Work_ptr_eq w4 _ 0))
  have h4_6 : s4.getReg .x6 = BitVec.ofNat 64 (eAlloc i) :=
    (r4 .x6 (by decide)).trans ((r3 .x6 (by decide)).trans (r2_6.trans (prep0.w4E_eq i)))
  have h4_29 : s4.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
    (r4 .x29 (by decide)).trans ((r3 .x29 (by decide)).trans ((r2 .x29 (by decide) (by decide) (by decide)).trans ((r1 .x29 (by decide) (by decide)).trans core0.w3.reg29)))
  have h4_30 : s4.getReg .x30 = BitVec.ofNat 64 k :=
    (r4 .x30 (by decide)).trans ((r3 .x30 (by decide)).trans ((r2 .x30 (by decide) (by decide) (by decide)).trans ((r1 .x30 (by decide) (by decide)).trans core0.w3.reg30)))
  have hm40 : s4.mem = s0.mem := m4.trans (m3.trans (m2.trans m1))
  have hsgn_addr : s4.getReg .x20 + signExtend12 (-8) = w0C.pointer w4 (bkzHeap p k a b) - 8 := by
    rw [h4_20, show signExtend12 (-8 : BitVec 12) = (-8 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 8).symm
  obtain ⟨s5, k5, pc5, m5_eq, m5_oth, r5⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
    .x20 .x0 (-8) (codeSlice_head a4) s4 pc4 (by rw [hsgn_addr]; exact hacc.w4AnyCell_sign w0C hw0P)
  obtain ⟨s6, bs6, k6, hbs6, pc6, m6, r6⟩ := ex_beq_jal (regions := regs4)
    (by unfold IDX_W4_BABAI_I_LOOP; omega) (by unfold IDX_W4_BABAI_UNPACK_NZ; omega)
    .x6 .x0 (codeSlice_head a5) (codeSlice_head (codeSlice_tail a5)) s5 pc5
  have h6_20 : s6.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r6 .x20).trans ((r5 .x20).trans h4_20)
  have h6_29 : s6.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r6 .x29).trans ((r5 .x29).trans h4_29)
  have h6_30 : s6.getReg .x30 = BitVec.ofNat 64 k := (r6 .x30).trans ((r5 .x30).trans h4_30)
  have h6_6 : s6.getReg .x6 = BitVec.ofNat 64 (eAlloc i) := (r6 .x6).trans ((r5 .x6).trans h4_6)
  have h6_7 : s6.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits := (r6 .x7).trans ((r5 .x7).trans r4_7)
  by_cases he0 : eAlloc i = 0
  · -- Fast path: `e_i = 0` → `w4Work[0] := 0`, jump to `ACC_INIT`
    have heq0 : s5.getReg .x6 = s5.getReg .x0 := by rw [r5 .x6, h4_6, he0, MachineState.getReg_x0]
    rw [ite_eq_left heq0] at pc6
    obtain ⟨s7, k7, pc7, m7, r7_8, r7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega) .x8 .x0 (by decide) 1 (codeSlice_head a6) s6 pc6
    have h7_20 : s7.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r7 .x20 (by decide)).trans h6_20
    have hlen_addr : s7.getReg .x20 + signExtend12 (-16) = w0C.pointer w4 (bkzHeap p k a b) - 16 := by
      rw [h7_20, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
    obtain ⟨s8, k8, pc8, m8_eq, m8_oth, r8⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
      .x20 .x8 (-16) (codeSlice_head a7) s7 pc7 (by rw [hlen_addr]; exact hacc.w4AnyCell_length w0C hw0P)
    have hd0_addr : s8.getReg .x20 + signExtend12 0 = atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0 := by
      rw [r8 .x20, h7_20, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]; simp [atOffset]
    obtain ⟨s9, k9, pc9, m9_eq, m9_oth, r9⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega)
      .x20 .x0 0 (codeSlice_head a8) s8 pc8 (by rw [hd0_addr]; exact hacc.w4AnyCell_digit w0C hw0P 0 (by change 0 < w4.w4WorkCap; omega))
    obtain ⟨s10, k10, pc10, m10, r10⟩ := ex_jal_x0 (regions := regs4) (by unfold IDX_W4_BABAI_I_LOOP; omega) (by unfold IDX_W4_BABAI_ACC_INIT; omega) (codeSlice_head a9) s9 pc9
    have hfr10 : ∀ addr, (∀ d < w0C.capacity w4, addr ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) →
        addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 8 →
        s10.getMem addr = s0.getMem addr := fun addr hd hl hs' => by
      rw [show s10.getMem addr = s9.getMem addr from congrFun m10 _,
        m9_oth addr (by rw [hd0_addr]; exact hd 0 (by change 0 < w4.w4WorkCap; omega)),
        m8_oth addr (by rw [hlen_addr]; exact hl),
        show s7.getMem addr = s5.getMem addr from congrFun (m7.trans m6) _,
        m5_oth addr (by rw [hsgn_addr]; exact hs'), show s4.getMem addr = s0.getMem addr from congrFun hm40 _]
    have hlen10 : s10.getMem (w0C.pointer w4 (bkzHeap p k a b) - 16) = 1#64 := by
      have hne016 : w0C.pointer w4 (bkzHeap p k a b) - 16 ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0 := by
        rw [← w0C.length_address, w0C.word_digit]
        have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 2 (by change 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      rw [show s10.getMem _ = s9.getMem _ from congrFun m10 _, m9_oth _ (by rw [hd0_addr]; exact hne016),
        ← hlen_addr, m8_eq, r7_8, MachineState.getReg_x0]; decide
    have hsgn10 : s10.getMem (w0C.pointer w4 (bkzHeap p k a b) - 8) = 0#64 := by
      have hne80 : w0C.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0 := by
        rw [← w0C.sign_address, w0C.word_digit]
        have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 2 (by change 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      have hne816 : w0C.pointer w4 (bkzHeap p k a b) - 8 ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 := by
        rw [← w0C.sign_address, ← w0C.length_address]
        have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      rw [show s10.getMem _ = s9.getMem _ from congrFun m10 _, m9_oth _ (by rw [hd0_addr]; exact hne80),
        m8_oth _ (by rw [hlen_addr]; exact hne816), show s7.getMem _ = s5.getMem _ from congrFun (m7.trans m6) _,
        ← hsgn_addr, m5_eq, MachineState.getReg_x0]
    have hd0_10 : s10.getMem (atOffset (w0C.pointer w4 (bkzHeap p k a b)) 0) = 0#64 := by
      rw [show s10.getMem _ = s9.getMem _ from congrFun m10 _, ← hd0_addr, m9_eq, MachineState.getReg_x0]
    have hws10 : Digit32Cell.words s10 (w0C.pointer w4 (bkzHeap p k a b)) = [0#64] := by
      have hlen_u : Digit32Cell.usedLength s10 (w0C.pointer w4 (bkzHeap p k a b)) = 1 := by
        unfold Digit32Cell.usedLength; rw [hlen10]; decide
      unfold Digit32Cell.words; rw [hlen_u]; simp only [MachineState.readWords]
      have : s10.getMem (w0C.pointer w4 (bkzHeap p k a b)) = 0#64 := by simpa [atOffset] using hd0_10
      rw [this]
    have hval10 : Digit32Cell.Valid s10 (w0C.pointer w4 (bkzHeap p k a b)) (w0C.capacity w4) :=
      { positive := by unfold Digit32Cell.usedLength; rw [hlen10]; decide
        fits := by unfold Digit32Cell.usedLength; rw [hlen10]; change 1 ≤ w4.w4WorkCap; omega
        signBit := Or.inl (by simpa using hsgn10)
        digits := by rw [hws10]; intro x hx; simp only [List.mem_singleton] at hx; subst hx; unfold Digit32.Digit Digit32.base; norm_num
        canonical := Or.inl hws10 }
    have hival10 : Digit32Cell.value s10 (w0C.pointer w4 (bkzHeap p k a b)) = 0 := by
      unfold Digit32Cell.value Digit32Cell.signedValue; rw [hws10]; unfold Digit32Cell.sign; rw [hsgn10]; simp [Digit32.value]
    have hreal10 := core0.realizes.of_outside_w4AnyCell hacc.space w0C hw0P 0 hval10 hival10 hfr10
    have hcore10 := core0.of_w4_step
      ((r10 .x29).trans ((r9 .x29).trans ((r8 .x29).trans ((r7 .x29 (by decide)).trans h6_29))))
      ((r10 .x30).trans ((r9 .x30).trans ((r8 .x30).trans ((r7 .x30 (by decide)).trans h6_30))))
      (controlFrame_of_outside_w4AnyCell hacc.space w0C hw0P hfr10) hreal10
    have huz0 : unpackZRaw eAlloc seed i = 0 := by unfold unpackZRaw; rw [he0]; simp
    refine ⟨s10, _, _, _, w4Words, (((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10),
      by omega, pc10, hcore10, fun _ _ => rfl, by rw [he0, Nat.add_zero]; exact hZ3,
      fun c hc => ⟨fun hl => Or.inr hl, by simp [updateW4Cells, w0C, W4AnyCell.ofW4, hc]⟩, Or.inl rfl, by simp [updateW4Cells, w0C, W4AnyCell.ofW4, huz0]⟩
  · -- Non-zero path: `e_i > 0` → `UNPACK_NZ → ZERO_W0 → BITS_INIT → BITS_LOOP → BITS_TRIM → TRIM_LOOP → TRIM_DONE`
    have hne0 : s5.getReg .x6 ≠ s5.getReg .x0 := by
      rw [r5 .x6, h4_6, MachineState.getReg_x0]; intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat] at this; omega
    rw [ite_eq_right hne0] at pc6
    have hunz := sl.seg_BABAI_UNPACK_NZ; unfold segW4_BABAI_UNPACK_NZ at hunz
    obtain ⟨u0, h⟩ := codeSlice_w4Seq_cons hunz; obtain ⟨u1, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨u2, h⟩ := codeSlice_w4Seq_cons h; obtain ⟨u3, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, Nat.add_assoc] at u1 u2 u3
    have hbi := sl.seg_BABAI_BITS_INIT; unfold segW4_BABAI_BITS_INIT at hbi
    obtain ⟨b0, h⟩ := codeSlice_w4Seq_cons hbi; obtain ⟨b1, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, len_w4LdConst, Nat.add_assoc] at b1
    have hbt := sl.seg_BABAI_BITS_TRIM; unfold segW4_BABAI_BITS_TRIM at hbt
    obtain ⟨t0, h⟩ := codeSlice_w4Seq_cons hbt; obtain ⟨t1, h⟩ := codeSlice_w4Seq_cons h
    obtain ⟨t2, _⟩ := codeSlice_w4Seq_cons h
    simp only [List.length_cons, List.length_nil, len_w4SdConst, Nat.add_assoc] at t1 t2
    have htd := sl.seg_BABAI_TRIM_DONE; unfold segW4_BABAI_TRIM_DONE at htd
    obtain ⟨td0, _⟩ := codeSlice_w4Seq_cons htd
    obtain ⟨s7, k7, pc7, m7, r7_8, r7⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_UNPACK_NZ; omega) .x8 .x6 (by decide) 31 (codeSlice_head u0) s6 pc6
    obtain ⟨s8, k8, pc8, m8, r8_8, r8⟩ := ex_srli (regions := regs4) (by unfold IDX_W4_BABAI_UNPACK_NZ; omega) .x8 .x8 (by decide) 5#6 (codeSlice_head u1) s7 pc7
    obtain ⟨s9, k9, pc9, m9, r9_8, r9⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_UNPACK_NZ; omega) .x8 .x8 .x7 (by decide) (codeSlice_head u2) s8 pc8
    obtain ⟨s10, k10, pc10, m10, r10_9, r10⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_UNPACK_NZ; omega) .x9 .x0 (by decide) 0 (codeSlice_head u3) s9 pc9
    set cnt := (eAlloc i + 31) / 32 + w4.wMuDigits
    have hcnt_le : cnt ≤ w4.w4WorkCap := by dsimp only [cnt]; omega
    have h10_8 : s10.getReg .x8 = BitVec.ofNat 64 cnt := by
      rw [r10 .x8 (by decide), r9_8, r8_8, r7_8, h6_6, show signExtend12 (31 : BitVec 12) = BitVec.ofNat 64 31 by decide,
        ← BitVec.ofNat_add, bv_shr5_eq (by omega), r8 .x7 (by decide), r7 .x7 (by decide), h6_7, ← BitVec.ofNat_add]
    have hpres10 : ∀ r, r ∉ [.x8, .x9] → s10.getReg r = s6.getReg r := fun r hr =>
      (r10 r (fun h => hr (by simp [h]))).trans ((r9 r (fun h => hr (by simp [h]))).trans ((r8 r (fun h => hr (by simp [h]))).trans (r7 r (fun h => hr (by simp [h])))))
    have hm10_5 : s10.mem = s5.mem := (m10.trans (m9.trans (m8.trans m7))).trans m6
    obtain ⟨s11, st11, k11, hst11, pc11, hZ11, hOth11, r11⟩ :=
      babai_zero_w0_at hw3 hacc cnt hcnt_le (by dsimp only [cnt]; omega) cnt 0 s10 (Nat.zero_add cnt)
        (by simpa only [IDX_W4_BABAI_UNPACK_NZ, IDX_W4_BABAI_ZERO_W0] using pc10)
        ((hpres10 .x20 (by decide)).trans h6_20) h10_8 (by rw [r10_9, MachineState.getReg_x0]; decide)
    -- `BITS_INIT`: load `seedOff` from `w4ZRaw[3]` (untouched by `s5` and `ZERO_W0`!) and set `x10 := 0`
    have h11_29 : s11.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) := (r11 .x29 (by decide)).trans ((hpres10 .x29 (by decide)).trans h6_29)
    have h11_30 : s11.getReg .x30 = BitVec.ofNat 64 k := (r11 .x30 (by decide)).trans ((hpres10 .x30 (by decide)).trans h6_30)
    have h11_20 : s11.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r11 .x20 (by decide)).trans ((hpres10 .x20 (by decide)).trans h6_20)
    have h11_6 : s11.getReg .x6 = BitVec.ofNat 64 (eAlloc i) := (r11 .x6 (by decide)).trans ((hpres10 .x6 (by decide)).trans h6_6)
    have h11_7 : s11.getReg .x7 = BitVec.ofNat 64 w4.wMuDigits := (r11 .x7 (by decide)).trans ((hpres10 .x7 (by decide)).trans h6_7)
    have h11_8 : s11.getReg .x8 = BitVec.ofNat 64 cnt := (r11 .x8 (by decide)).trans h10_8
    have hfr11_out : ∀ addr, (∀ d < cnt, addr ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) →
        addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 8 → s11.getMem addr = s0.getMem addr := fun addr hd hs' => by
      rw [hOth11 addr (fun d _ hd2 => hd d hd2), show s10.getMem addr = s5.getMem addr from congrFun hm10_5 _,
        m5_oth addr (by rw [hsgn_addr]; exact hs'), show s4.getMem addr = s0.getMem addr from congrFun hm40 _]
    -- Execute `w4LdConst .x9 (w4ZRaw.base + 24)` via `loadConst7 + ADD + LD`:
    have hb0_seq : CodeSlice (w4Image w4 esc) IDX_W4_BABAI_BITS_INIT
        (w4Seq [loadConst7 .x31 (W4Region.w4ZRaw.base w4 + 24), [.ADD .x31 .x29 .x31], [.LD .x9 .x31 0]]) := by
      unfold w4LdConst at b0; exact b0
    obtain ⟨bl0, hbl⟩ := codeSlice_w4Seq_cons hb0_seq; obtain ⟨bl1, hbl⟩ := codeSlice_w4Seq_cons hbl
    obtain ⟨bl2, _⟩ := codeSlice_w4Seq_cons hbl
    simp only [List.length_cons, List.length_nil, len_loadConst7, Nat.add_assoc] at bl1 bl2
    obtain ⟨bi1, kbi1, pcbi1, mbi1, rbi1_31, rbi1⟩ := ex_loadConst7 (regions := regs4) (by unfold IDX_W4_BABAI_BITS_INIT; omega) .x31 (by decide) _ hvZ3 bl0 s11 pc11
    obtain ⟨bi2, kbi2, pcbi2, mbi2, rbi2_31, rbi2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_BITS_INIT; omega) .x31 .x29 .x31 (by decide) (codeSlice_head bl1) bi1 pcbi1
    have hbi2_31 : bi2.getReg .x31 = (⟨.w4ZRaw, 3⟩ : W4Word).address w4 (bkzHeap p k a b) := by
      rw [rbi2_31, rbi1 .x29 (by decide), h11_29, rbi1_31, ← BitVec.ofNat_add]; rfl
    have hbi2_rw : NormalizedQuotientSafety.ReadWrite (w4Image w4 esc) regs4 (bi2.getReg .x31 + signExtend12 0) := by
      rw [hbi2_31, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
      exact hacc.w4Word ⟨.w4ZRaw, 3⟩ (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
    obtain ⟨bi3, kbi3, pcbi3, mbi3, rbi3_9, rbi3⟩ := ex_load_mem (regions := regs4) (by unfold IDX_W4_BABAI_BITS_INIT; omega) .x9 .x31 (by decide) 0 (codeSlice_head bl2) bi2 pcbi2 hbi2_rw
    obtain ⟨s12, k12, pc12, m12, r12_10, r12⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_BITS_INIT; omega) .x10 .x0 (by decide) 0
      (codeSlice_head b1) bi3 pcbi3
    have hm12_11 : s12.mem = s11.mem := m12.trans (mbi3.trans (mbi2.trans mbi1))
    have hpres12 : ∀ r, r ∉ [.x9, .x10, .x31] → s12.getReg r = s11.getReg r := fun r hr =>
      (r12 r (fun h => hr (by simp [h]))).trans ((rbi3 r (fun h => hr (by simp [h]))).trans ((rbi2 r (fun h => hr (by simp [h]))).trans (rbi1 r (fun h => hr (by simp [h])))))
    have h12_9 : s12.getReg .x9 = BitVec.ofNat 64 (seedStart eAlloc i.val) := by
      rw [r12 .x9 (by decide), rbi3_9, hbi2_31, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero,
        show bi2.getMem _ = s11.getMem _ from congrFun (mbi2.trans mbi1) _,
        hfr11_out _ (fun d hd => by rw [w0C.word_digit]; exact (w0C.word_ne_w4Word w4 _ ⟨.w4ZRaw, 3⟩ hw0P (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hacc.space (d + 2) (by change d + 2 < w4.w4WorkCap + 2; omega)).symm)
          (by rw [← w0C.sign_address]; exact (w0C.word_ne_w4Word w4 _ ⟨.w4ZRaw, 3⟩ hw0P (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)).symm)]
      exact (core0.realizes.w4WordVal ⟨.w4ZRaw, 3⟩ (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)).trans hZ3
    -- Run `babai_bits_loop_at`!
    obtain ⟨s13, st13, k13, hst13, pc13, hLimbs13, hOth13, r13⟩ :=
      babai_bits_loop_at hw3 hvQb hacc seed (eAlloc i) (seedStart eAlloc i.val) heI_le hoff_le hcnt_le hmu64 (eAlloc i) 0 s12 (Nat.zero_add _)
        (by simpa only [IDX_W4_BABAI_BITS_INIT, IDX_W4_BABAI_BITS_LOOP] using pc12)
        ((hpres12 .x29 (by decide)).trans h11_29) ((hpres12 .x20 (by decide)).trans h11_20)
        ((hpres12 .x6 (by decide)).trans h11_6) ((hpres12 .x7 (by decide)).trans h11_7) h12_9
        (by rw [r12_10, MachineState.getReg_x0]; decide)
        (fun u => by
          rw [show s12.getMem _ = s11.getMem _ from congrFun hm12_11 _,
            hfr11_out _ (fun d hd => by rw [w0C.word_digit]; exact (w0C.word_ne_w4Word w4 _ ⟨.w4QueryBuf, 5 + u.val⟩ hw0P (by change 5 + u.val < 16; omega) hacc.space (d + 2) (by change d + 2 < w4.w4WorkCap + 2; omega)).symm)
              (by rw [← w0C.sign_address]; exact (w0C.word_ne_w4Word w4 _ ⟨.w4QueryBuf, 5 + u.val⟩ hw0P (by change 5 + u.val < 16; omega) hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)).symm)]
          exact (core0.realizes.w4WordVal ⟨.w4QueryBuf, 5 + u.val⟩ (by change 5 + u.val < 16; omega)).trans (hSeed u))
        (fun d hd => by
          rw [show s12.getMem _ = s11.getMem _ from congrFun hm12_11 _, hZ11 (w4.wMuDigits + d) (Nat.zero_le _) (by dsimp only [cnt]; omega)]
          simp)
    -- `BITS_TRIM`: update `w4ZRaw[3] := seedOff + e_i` and set `x12 := 1`
    obtain ⟨s14, k14, pc14, m14, r14_9, r14⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_BITS_TRIM; omega) .x9 .x9 .x6 (by decide) (codeSlice_head t0) s13 pc13
    have h14_9 : s14.getReg .x9 = BitVec.ofNat 64 (seedStart eAlloc i.val + eAlloc i) := by
      rw [r14_9, r13 .x9 (by decide), h12_9, r13 .x6 (by decide), hpres12 .x6 (by decide), h11_6, ← BitVec.ofNat_add]
    have h14_29 : s14.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r14 .x29 (by decide)).trans ((r13 .x29 (by decide)).trans ((hpres12 .x29 (by decide)).trans h11_29))
    have ht1_seq : CodeSlice (w4Image w4 esc) (IDX_W4_BABAI_BITS_TRIM + 1)
        (w4Seq [loadConst7 .x31 (W4Region.w4ZRaw.base w4 + 24), [.ADD .x31 .x29 .x31], [.SD .x31 .x9 0]]) := by
      unfold w4SdConst at t1; exact t1
    obtain ⟨st0', hst'⟩ := codeSlice_w4Seq_cons ht1_seq; obtain ⟨st1', hst'⟩ := codeSlice_w4Seq_cons hst'
    obtain ⟨st2', _⟩ := codeSlice_w4Seq_cons hst'
    simp only [List.length_cons, List.length_nil, len_loadConst7, Nat.add_assoc] at st1' st2'
    obtain ⟨bt1, kbt1, pcbt1, mbt1, rbt1_31, rbt1⟩ := ex_loadConst7 (regions := regs4) (by unfold IDX_W4_BABAI_BITS_TRIM; omega) .x31 (by decide) _ hvZ3 st0' s14 pc14
    obtain ⟨bt2, kbt2, pcbt2, mbt2, rbt2_31, rbt2⟩ := ex_add (regions := regs4) (by unfold IDX_W4_BABAI_BITS_TRIM; omega) .x31 .x29 .x31 (by decide) (codeSlice_head st1') bt1 pcbt1
    have hbt2_31 : bt2.getReg .x31 = (⟨.w4ZRaw, 3⟩ : W4Word).address w4 (bkzHeap p k a b) := by
      rw [rbt2_31, rbt1 .x29 (by decide), h14_29, rbt1_31, ← BitVec.ofNat_add]; rfl
    have hbt2_addr : bt2.getReg .x31 + signExtend12 0 = (⟨.w4ZRaw, 3⟩ : W4Word).address w4 (bkzHeap p k a b) := by
      rw [hbt2_31, show signExtend12 (0 : BitVec 12) = 0#64 from rfl, BitVec.add_zero]
    obtain ⟨bt3, kbt3, pcbt3, mbt3_eq, mbt3_oth, rbt3⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_BITS_TRIM; omega)
      .x31 .x9 0 (codeSlice_head st2') bt2 pcbt2 (by rw [hbt2_addr]; exact hacc.w4Word ⟨.w4ZRaw, 3⟩ (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega))
    obtain ⟨s15, k15, pc15, m15, r15_12, r15⟩ := ex_addi (regions := regs4) (by unfold IDX_W4_BABAI_BITS_TRIM; omega) .x12 .x0 (by decide) 1
      (codeSlice_head t2) bt3 pcbt3
    have h15_20 : s15.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) :=
      (r15 .x20 (by decide)).trans ((rbt3 .x20).trans ((rbt2 .x20 (by decide)).trans ((rbt1 .x20 (by decide)).trans ((r14 .x20 (by decide)).trans ((r13 .x20 (by decide)).trans ((hpres12 .x20 (by decide)).trans h11_20))))))
    have h15_8 : s15.getReg .x8 = BitVec.ofNat 64 cnt :=
      (r15 .x8 (by decide)).trans ((rbt3 .x8).trans ((rbt2 .x8 (by decide)).trans ((rbt1 .x8 (by decide)).trans ((r14 .x8 (by decide)).trans ((r13 .x8 (by decide)).trans ((hpres12 .x8 (by decide)).trans h11_8))))))
    have h15_29 : s15.getReg .x29 = BitVec.ofNat 64 (bkzHeap p k a b) :=
      (r15 .x29 (by decide)).trans ((rbt3 .x29).trans ((rbt2 .x29 (by decide)).trans ((rbt1 .x29 (by decide)).trans h14_29)))
    have h15_30 : s15.getReg .x30 = BitVec.ofNat 64 k :=
      (r15 .x30 (by decide)).trans ((rbt3 .x30).trans ((rbt2 .x30 (by decide)).trans ((rbt1 .x30 (by decide)).trans ((r14 .x30 (by decide)).trans ((r13 .x30 (by decide)).trans ((hpres12 .x30 (by decide)).trans h11_30))))))
    -- Run `babai_trim_loop_at` + `TRIM_DONE` (`SD x20 x8 (-16)`)!
    obtain ⟨len', s16, st16, hlen'1, hlen'le, k16, hst16, pc16, m16, r16_8, hZ16, hTop16, r16⟩ :=
      babai_trim_loop_at hw3 hacc (cnt - 1) cnt s15 hcnt_le (by dsimp only [cnt]; omega) (by dsimp only [cnt]; omega) (by dsimp only [cnt]; omega)
        (by simpa only [IDX_W4_BABAI_BITS_TRIM, IDX_W4_BABAI_TRIM_LOOP] using pc15)
        h15_20 (by rw [r15_12, MachineState.getReg_x0]; decide) h15_8
    have h16_20 : s16.getReg .x20 = w0C.pointer w4 (bkzHeap p k a b) := (r16 .x20 (by decide)).trans h15_20
    have hlen16_addr : s16.getReg .x20 + signExtend12 (-16) = w0C.pointer w4 (bkzHeap p k a b) - 16 := by
      rw [h16_20, show signExtend12 (-16 : BitVec 12) = (-16 : BitVec 64) by decide]; exact (BitVec.sub_eq_add_neg _ 16).symm
    obtain ⟨s17, k17, pc17, m17_eq, m17_oth, r17⟩ := ex_store_mem (regions := regs4) (by unfold IDX_W4_BABAI_TRIM_DONE; omega)
      .x20 .x8 (-16) (codeSlice_head td0) s16 pc16 (by rw [hlen16_addr]; exact hacc.w4AnyCell_length w0C hw0P)
    -- Prove `s17` realizes `w4Work[0] = unpackZRaw * 2^{32*w}` and `w4ZRaw[3] = seedStart + e_i`!
    have hZ3_ne_w0 : ∀ u < w4.w4WorkCap + 2, (⟨.w4ZRaw, 3⟩ : W4Word).address w4 (bkzHeap p k a b) ≠ w0C.wordAddress w4 (bkzHeap p k a b) u := fun u hu =>
      (w0C.word_ne_w4Word w4 (bkzHeap p k a b) ⟨.w4ZRaw, 3⟩ hw0P (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega) hacc.space u hu).symm
    have h15_limb : ∀ d < cnt, s15.getMem (atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) =
        if d < w4.wMuDigits then 0#64
        else BitVec.ofNat 64 (∑ k ∈ Finset.range 32,
          if 32 * (d - w4.wMuDigits) + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * (d - w4.wMuDigits) + k) * 2 ^ k else 0) := by
      intro d hd
      rw [show s15.getMem _ = bt3.getMem _ from congrFun m15 _,
        mbt3_oth _ (by rw [hbt2_addr, w0C.word_digit]; exact (hZ3_ne_w0 (d + 2) (by omega)).symm),
        show bt2.getMem _ = s13.getMem _ from congrFun ((mbt2.trans mbt1).trans m14) _]
      by_cases hdw : d < w4.wMuDigits
      · rw [ite_eq_left hdw, hOth13 _ (fun u hu => w4Work_limb_ne 0 (by decide) hacc.space (by omega) (by omega) (by omega)),
          show s12.getMem _ = s11.getMem _ from congrFun hm12_11 _, hZ11 d (Nat.zero_le _) hd]
      · rw [ite_eq_right hdw, show d = w4.wMuDigits + (d - w4.wMuDigits) by omega]
        have h1 := hLimbs13 (d - w4.wMuDigits) (by dsimp only [cnt] at hd; omega)
        simpa only [Nat.add_sub_cancel_left] using h1
    have h17_limb : ∀ d < cnt, s17.getMem (atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) = s15.getMem (atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) := fun d hd => by
      have hne : atOffset (w0C.pointer w4 (bkzHeap p k a b)) d ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 := by
        rw [w0C.word_digit, ← w0C.length_address]
        have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space (d + 2) (by change d + 2 < w4.w4WorkCap + 2; omega)
        have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      rw [m17_oth _ (by rw [hlen16_addr]; exact hne), show s16.getMem _ = s15.getMem _ from congrFun m16 _]
    have h17_sgn : s17.getMem (w0C.pointer w4 (bkzHeap p k a b) - 8) = 0#64 := by
      have hne16 : w0C.pointer w4 (bkzHeap p k a b) - 8 ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 := by
        rw [← w0C.sign_address, ← w0C.length_address]
        have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 0 (by change 0 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      have hneD : ∀ d < cnt, w0C.pointer w4 (bkzHeap p k a b) - 8 ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) d := fun d hd => by
        rw [← w0C.sign_address, w0C.word_digit]
        have h1 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space 1 (by change 1 < w4.w4WorkCap + 2; omega)
        have h2 := w0C.word_nat w4 (bkzHeap p k a b) hw0P hacc.space (d + 2) (by change d + 2 < w4.w4WorkCap + 2; omega)
        intro h; have := congrArg BitVec.toNat h; rw [h1, h2] at this; omega
      rw [m17_oth _ (by rw [hlen16_addr]; exact hne16), show s16.getMem _ = bt3.getMem _ from congrFun (m16.trans m15) _,
        mbt3_oth _ (by rw [hbt2_addr, ← w0C.sign_address]; exact (hZ3_ne_w0 1 (by omega)).symm),
        show bt2.getMem _ = s13.getMem _ from congrFun ((mbt2.trans mbt1).trans m14) _,
        hOth13 _ (fun d hd => hneD (w4.wMuDigits + d) (by dsimp only [cnt]; omega)),
        show s12.getMem _ = s11.getMem _ from congrFun hm12_11 _,
        hOth11 _ (fun d _ hd => hneD d hd), show s10.getMem _ = s5.getMem _ from congrFun hm10_5 _,
        ← hsgn_addr, m5_eq, MachineState.getReg_x0]
    have h17_len : s17.getMem (w0C.pointer w4 (bkzHeap p k a b) - 16) = BitVec.ofNat 64 len' := by
      rw [← hlen16_addr, m17_eq, r16_8]
    have h17_ulen : Digit32Cell.usedLength s17 (w0C.pointer w4 (bkzHeap p k a b)) = len' := by
      unfold Digit32Cell.usedLength; rw [h17_len, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [cnt] at hlen'le; omega)]
    let fullWs : List Word := List.ofFn (fun d : Fin cnt =>
      if d.val < w4.wMuDigits then 0#64
      else BitVec.ofNat 64 (∑ k ∈ Finset.range 32,
        if 32 * (d.val - w4.wMuDigits) + k < eAlloc i then seedBit seed (seedStart eAlloc i.val + 32 * (d.val - w4.wMuDigits) + k) * 2 ^ k else 0))
    have ⟨hdigFull, hvalFull⟩ := unpack_limbs_value (w := w4.wMuDigits) (eBits := w4.eBits) eAlloc seed i (by omega)
    have hws17_eq : Digit32Cell.words s17 (w0C.pointer w4 (bkzHeap p k a b)) = fullWs.take len' := by
      unfold Digit32Cell.words; rw [h17_ulen]
      apply List.ext_getElem
      · rw [LimbMemory.readWords_length, List.length_take, List.length_ofFn]; omega
      · intro d hd1 hd2
        rw [LimbMemory.readWords_length] at hd1
        rw [readWords_getElem_eq _ _ _ d hd1, h17_limb d (by omega), h15_limb d (by omega), List.getElem_take]
        simp only [fullWs, List.getElem_ofFn]
    have hdrop0 : fullWs.drop len' = List.replicate (cnt - len') 0#64 := by
      apply List.ext_getElem
      · rw [List.length_drop, List.length_ofFn, List.length_replicate]
      · intro j hj1 hj2
        rw [List.length_drop, List.length_ofFn] at hj1
        rw [List.getElem_drop, List.getElem_replicate]
        have h1 := hZ16 (len' + j) (by omega) (by omega)
        rw [h15_limb (len' + j) (by omega)] at h1
        simpa only [fullWs, List.getElem_ofFn] using h1
    have hval17_nat : Digit32.value (Digit32Cell.words s17 (w0C.pointer w4 (bkzHeap p k a b))) =
        unpackZRaw eAlloc seed i * 2 ^ (32 * w4.wMuDigits) := by
      have hrep0 : ∀ n, Digit32.value (List.replicate n (0#64 : Word)) = 0 := fun n => by
        induction n with
        | zero => rfl
        | succ n ih => simp [List.replicate_succ, Digit32.value, ih]
      have hsp := (List.take_append_drop len' fullWs).symm
      rw [hws17_eq, ← hvalFull]
      change Digit32.value (fullWs.take len') = Digit32.value fullWs
      conv_rhs => rw [hsp, digit32_value_append, hdrop0, hrep0, Nat.zero_mul, Nat.add_zero]
    have hvalid17 : Digit32Cell.Valid s17 (w0C.pointer w4 (bkzHeap p k a b)) (w0C.capacity w4) := by
      refine
        { positive := by rw [h17_ulen]; omega
          fits := by rw [h17_ulen]; change len' ≤ w4.w4WorkCap; omega
          signBit := Or.inl (by simpa using h17_sgn)
          digits := fun x hx => hdigFull x (List.mem_of_mem_take (hws17_eq ▸ hx))
          canonical := ?_ }
      rcases hTop16 with hlen1 | htopne
      · have hlen_ws : (Digit32Cell.words s17 (w0C.pointer w4 (bkzHeap p k a b))).length = 1 := by
          rw [hws17_eq, List.length_take, List.length_ofFn]; omega
        rcases List.length_eq_one_iff.mp hlen_ws with ⟨x, hx⟩
        by_cases hx0 : x = 0#64
        · exact Or.inl (hx.trans (by rw [hx0]; rfl))
        · exact Or.inr ⟨by rw [hx]; simp, by rw [hx]; simpa using hx0⟩
      · right
        have hlen_ws : (Digit32Cell.words s17 (w0C.pointer w4 (bkzHeap p k a b))).length = len' := by
          rw [hws17_eq, List.length_take, List.length_ofFn]; omega
        refine ⟨by intro h; rw [h] at hlen_ws; simp at hlen_ws; omega, ?_⟩
        rw [List.getLast?_eq_getElem?, hlen_ws, List.getElem?_eq_getElem (by omega)]
        intro h; injection h with h0
        have hget : (Digit32Cell.words s17 (w0C.pointer w4 (bkzHeap p k a b)))[len' - 1]'(by omega) =
            s15.getMem (atOffset (w0C.pointer w4 (bkzHeap p k a b)) (len' - 1)) := by
          unfold Digit32Cell.words
          have heq := readWords_getElem_eq s17 (w0C.pointer w4 (bkzHeap p k a b)) (Digit32Cell.usedLength s17 (w0C.pointer w4 (bkzHeap p k a b))) (len' - 1) (by omega)
          exact heq.trans (h17_limb (len' - 1) (by omega))
        exact htopne (hget.symm.trans h0)
    have hival17 : Digit32Cell.value s17 (w0C.pointer w4 (bkzHeap p k a b)) =
        (unpackZRaw eAlloc seed i : Int) * (2 : Int) ^ (32 * w4.wMuDigits) := by
      unfold Digit32Cell.value Digit32Cell.signedValue
      have hs0 : Digit32Cell.sign s17 (w0C.pointer w4 (bkzHeap p k a b)) = false := by
        unfold Digit32Cell.sign; rw [h17_sgn]; decide
      rw [hs0]; simp only [Bool.false_eq_true, ↓reduceIte, hval17_nat]; push_cast; rfl
    -- Build `W4Realizes` in two clean steps via an intermediate state `sMid` that only modified `w4ZRaw[3]`!
    let sMid : State := s0.setMem ((⟨.w4ZRaw, 3⟩ : W4Word).address w4 (bkzHeap p k a b)) (BitVec.ofNat 64 (seedStart eAlloc i.val + eAlloc i))
    have hrealMid : W4Realizes w4 sMid (bkzHeap p k a b) live w3Live w4Live cells w3Cells w4Cells words w3Words
        (fun x => if x = ⟨.w4ZRaw, 3⟩ then BitVec.ofNat 64 (seedStart eAlloc i.val + eAlloc i) else w4Words x) :=
      core0.realizes.of_outside_w4Word hacc.space ⟨.w4ZRaw, 3⟩ (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
        (BitVec.ofNat 64 (seedStart eAlloc i.val + eAlloc i))
        (by simp [sMid, MachineState.getMem, MachineState.setMem])
        (fun addr had => by simp [sMid, MachineState.getMem, MachineState.setMem, had])
    have hfr17 : ∀ addr, (∀ d < w0C.capacity w4, addr ≠ atOffset (w0C.pointer w4 (bkzHeap p k a b)) d) →
        addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 16 → addr ≠ w0C.pointer w4 (bkzHeap p k a b) - 8 →
        s17.getMem addr = sMid.getMem addr := fun addr hd hl hs' => by
      by_cases haddrZ3 : addr = (⟨.w4ZRaw, 3⟩ : W4Word).address w4 (bkzHeap p k a b)
      · subst haddrZ3
        rw [m17_oth _ (by rw [hlen16_addr]; exact hl), show s16.getMem _ = bt3.getMem _ from congrFun (m16.trans m15) _]
        conv_lhs => rw [← hbt2_addr]
        rw [mbt3_eq, rbt2 .x9 (by decide), rbt1 .x9 (by decide), h14_9]
        simp [sMid, MachineState.getMem, MachineState.setMem]
      · rw [m17_oth addr (by rw [hlen16_addr]; exact hl), show s16.getMem addr = bt3.getMem addr from congrFun (m16.trans m15) _,
          mbt3_oth addr (by rw [hbt2_addr]; exact haddrZ3), show bt2.getMem addr = s13.getMem addr from congrFun ((mbt2.trans mbt1).trans m14) _,
          hOth13 addr (fun d hd' => hd (w4.wMuDigits + d) (by change w4.wMuDigits + d < w4.w4WorkCap; omega)),
          show s12.getMem addr = s11.getMem addr from congrFun hm12_11 _,
          hfr11_out addr (fun d hd' => hd d (by change d < w4.w4WorkCap; omega)) hs']
        simp [sMid, MachineState.getMem, MachineState.setMem, haddrZ3]
    have hreal17 := hrealMid.of_outside_w4AnyCell hacc.space w0C hw0P _ hvalid17 hival17 hfr17
    have hcf17 : ControlFrame s0 s17 (bkzHeap p k a b) := fun slot hslot =>
      (controlFrame_of_outside_w4AnyCell hacc.space w0C hw0P hfr17 slot hslot).trans
        (controlFrame_of_outside_w4Word hacc.space ⟨.w4ZRaw, 3⟩ (by change 3 < w4.bkzCfg.maxDim; have := pp.hmaxDim8; omega)
          (fun addr had => by simp [sMid, MachineState.getMem, MachineState.setMem, had]) slot hslot)
    have hcore17 := core0.of_w4_step ((r17 .x29).trans ((r16 .x29 (by decide)).trans h15_29))
      ((r17 .x30).trans ((r16 .x30 (by decide)).trans h15_30)) hcf17 hreal17
    have hcAll := ((((((((((((((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7).trans k8).trans k9).trans k10).trans k11).trans kbi1).trans kbi2).trans kbi3).trans k12).trans k13).trans k14).trans kbt1).trans kbt2).trans kbt3
    have hcAll2 := ((hcAll.trans k15).trans k16).trans k17
    refine ⟨s17, _, _, _, _, hcAll2, ?_, by simpa only [IDX_W4_BABAI_TRIM_DONE, IDX_W4_BABAI_ACC_INIT] using pc17,
      hcore17, fun w hw => by simp [hw], by simp, fun c hc => ⟨fun hl => Or.inr hl, by simp [updateW4Cells, w0C, W4AnyCell.ofW4, hc]⟩,
      Or.inl rfl, by simp [updateW4Cells, w0C, W4AnyCell.ofW4]⟩
    have hq_le : (eAlloc i + 31) / 32 ≤ 12 := by omega
    dsimp only [cnt] at hst11 hst16; omega

/-! ## Section 3: Babai Inner Dot-Product Loop (`babai_j_loop_at`) -/


end HermiteSVP.W4.ExecutionBabai
