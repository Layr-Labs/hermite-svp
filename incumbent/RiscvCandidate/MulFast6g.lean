import RiscvCandidate.MulFast6a
import RiscvCandidate.MulFast6f

/-!
Sixth fast path of `mul64` (image indices 2895..3054): the left operand has five or six limbs and
the right seven or eight. They are packed into three and four 64-bit words, the 448-bit product is
formed column by column from twelve `MUL`/`MULHU` pairs, and the fourteen 32-bit limbs and the
branch-free length 11..14 are stored. `run_tf` gives the `MulOut` contract in at most 232 cycles.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 500

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem run_tf (state s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (hl5 : 5 ≤ ld.length) (hl6 : ld.length ≤ 6) (hr7 : 7 ≤ rd.length) (hr8 : rd.length ≤ 8)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2895))
    (x10 : s.getReg .x10 = D) (x11 : s.getReg .x11 = X) (x12 : s.getReg .x12 = Y)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem : ∀ a, s.getMem a = state.getMem a)
    (keep : ∀ reg, ¬ MulScratch reg → s.getReg reg = state.getReg reg)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧ cycles ≤ 232 ∧
      MulOut state finish D ls rs ld rd := by
  have x1 : s.getReg .x1 = state.getReg .x1 := keep .x1 (by simp [MulScratch])
  obtain ⟨a0, a1, a2, a3, a4, a5, ha0, ha1, ha2, ha3, ha4, ha5, ma0, ma1, ma2, ma3, ma4, ma5, va, pa⟩ :=
    operand_words6 state X ls ld left hl5 hl6
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7, mb0, mb1, mb2, mb3, mb4,
    mb5, mb6, mb7, vb, pb⟩ := operand_words8 state Y rs rd right hr7 hr8
  have hl64 : ld.length < 2 ^ 64 := by omega
  have hr64 : rd.length < 2 ^ 64 := by omega
  have f1 := tfLoadEnd_fields s X Y ld.length rd.length a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 b6 b7 hl64 hr64
    ha0 ha1 ha2 ha3 ha4 ha5 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 pc x11 x12 x13 x14
    (by rw [mem, ma0]) (by rw [mem, ma1]) (by rw [mem, ma2]) (by rw [mem, ma3]) (by rw [mem, ma4])
    (fun h => by rw [mem, ma5 h])
    (by rw [mem, mb0]) (by rw [mem, mb1]) (by rw [mem, mb2]) (by rw [mem, mb3]) (by rw [mem, mb4])
    (by rw [mem, mb5]) (by rw [mem, mb6]) (fun h => by rw [mem, mb7 h])
  obtain ⟨pc1, g15, g3, g4, g5, g6, g7, g8, g9, gmem1, frame1⟩ := f1
  have run1 := run_tfLoad s X sX Y sY pc x11 x12
  let s1 := tfLoadEnd s
  set A := limbValue ld with hA
  set B := limbValue rd with hB
  set A0 := a1 * 2 ^ 32 + a0 with hA0
  set A1 := a3 * 2 ^ 32 + a2 with hA1
  set A2 := (if 6 ≤ ld.length then a5 else 0) * 2 ^ 32 + a4 with hA2
  set B0 := b1 * 2 ^ 32 + b0 with hB0
  set B1 := b3 * 2 ^ 32 + b2 with hB1
  set B2 := b5 * 2 ^ 32 + b4 with hB2
  set B3 := (if 8 ≤ rd.length then b7 else 0) * 2 ^ 32 + b6 with hB3
  have hA064 : A0 < 2 ^ 64 := word_lt a1 a0 ha1 ha0
  have hA164 : A1 < 2 ^ 64 := word_lt a3 a2 ha3 ha2
  have hA264 : A2 < 2 ^ 64 := cword_lt _ a5 a4 ha5 ha4
  have hB064 : B0 < 2 ^ 64 := word_lt b1 b0 hb1 hb0
  have hB164 : B1 < 2 ^ 64 := word_lt b3 b2 hb3 hb2
  have hB264 : B2 < 2 ^ 64 := word_lt b5 b4 hb5 hb4
  have hB364 : B3 < 2 ^ 64 := cword_lt _ b7 b6 hb7 hb6
  have eA : A = A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2 := va
  have eB : B = B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2 + 2 ^ 192 * B3 := vb
  have x10_1 : s1.getReg .x10 = D := by
    rw [frame1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x10]
  have f2 := tfQEnd_fields s1 D (state.getMem X ^^^ state.getMem Y) (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1)
    (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) x10_1
    (by rw [g15, mem, mem]) g3 g4 g5 g6 g7 g8
  obtain ⟨q12, q11, q15, qpc, qmem, qframe⟩ := f2
  have run2 := run_tfQ s1 D sD pc1 x10_1
  let s2 := tfQEnd s1
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2975) := by rw [qpc, pc1]; decide
  have q10 : s2.getReg .x10 = D := by
    rw [qframe .x10 (by decide) (by decide) (by decide) (by decide) (by decide), x10_1]
  have qr : ∀ reg, reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      s2.getReg reg = s1.getReg reg := qframe
  have f3 := tfREnd_fields s2 D (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2)
    (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) (BitVec.ofNat 64 B3)
    (tfC2 (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0)
      (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2))
    q10 q11 q15
    (by rw [qr .x3 (by decide) (by decide) (by decide) (by decide) (by decide), g3])
    (by rw [qr .x4 (by decide) (by decide) (by decide) (by decide) (by decide), g4])
    (by rw [qr .x5 (by decide) (by decide) (by decide) (by decide) (by decide), g5])
    (by rw [qr .x6 (by decide) (by decide) (by decide) (by decide) (by decide), g6])
    (by rw [qr .x7 (by decide) (by decide) (by decide) (by decide) (by decide), g7])
    (by rw [qr .x8 (by decide) (by decide) (by decide) (by decide) (by decide), g8])
    (by rw [qr .x9 (by decide) (by decide) (by decide) (by decide) (by decide), g9])
  obtain ⟨rpc, rmem, rframe⟩ := f3
  have run3 := run_tfR s2 D sD pc2 q10
  let s3 := tfREnd s2
  have eP : A * B = A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1 + A2 * B0) +
      2 ^ 192 * (A0 * B3 + A1 * B2 + A2 * B1) + 2 ^ 256 * (A1 * B3 + A2 * B2) + 2 ^ 320 * (A2 * B3) := by
    rw [eA, eB]; exact prod_expand34 A0 A1 A2 B0 B1 B2 B3
  have hAl : A < 2 ^ (32 * ld.length) := by
    rw [va]; exact long6_pow _ a0 a1 a2 a3 a4 a5 hl5 hl6 ha0 ha1 ha2 ha3 ha4 ha5
  have hBl : B < 2 ^ (32 * rd.length) := by
    rw [vb]; exact long8_pow _ b0 b1 b2 b3 b4 b5 b6 b7 hr7 hr8 hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7
  have hPlr : A * B < 2 ^ (32 * ld.length + 32 * rd.length) := prod_lt A B _ _ hAl hBl
  have hP : A * B < 2 ^ 448 :=
    lt_of_lt_of_le hPlr (Nat.pow_le_pow_right (by norm_num) (by omega))
  have big : 2 ^ 320 ≤ A * B := by
    have := prod_ge A B 128 192 pa pb; norm_num at this ⊢; exact this
  have q := tf_words (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0)
    (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) (BitVec.ofNat 64 B3)
    (tfC2 (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0)
      (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2))
    (A0 * B0) (A0 * B1) (A0 * B2) (A0 * B3) (A1 * B0) (A1 * B1) (A1 * B2) (A1 * B3)
    (A2 * B0) (A2 * B1) (A2 * B2) (A2 * B3) rfl
    (fmul_lo _ _ hA064 hB064) (fmul_hi _ _ hA064 hB064) (fmul_lo _ _ hA064 hB164) (fmul_hi _ _ hA064 hB164)
    (fmul_lo _ _ hA064 hB264) (fmul_hi _ _ hA064 hB264) (fmul_lo _ _ hA064 hB364) (fmul_hi _ _ hA064 hB364)
    (fmul_lo _ _ hA164 hB064) (fmul_hi _ _ hA164 hB064) (fmul_lo _ _ hA164 hB164) (fmul_hi _ _ hA164 hB164)
    (fmul_lo _ _ hA164 hB264) (fmul_hi _ _ hA164 hB264) (fmul_lo _ _ hA164 hB364) (fmul_hi _ _ hA164 hB364)
    (fmul_lo _ _ hA264 hB064) (fmul_hi _ _ hA264 hB064) (fmul_lo _ _ hA264 hB164) (fmul_hi _ _ hA264 hB164)
    (fmul_lo _ _ hA264 hB264) (fmul_hi _ _ hA264 hB264) (fmul_lo _ _ hA264 hB364) (fmul_hi _ _ hA264 hB364)
    (A * B) eP hP
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5, hw6⟩ := q
  have lenEq := tf_len _ _ (A * B / 2 ^ 320) (by omega) hw5
    (by rw [hw6, Nat.div_div_eq_div_mul]; norm_num)
  have mem3 : ∀ address, s3.getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (fastLength (A * B / 2 ^ 320) + 10)
      else if address = D + 120#64 then BitVec.ofNat 64 (A * B / 2 ^ 384 / 2 ^ 32)
      else if address = D + 112#64 then BitVec.ofNat 64 (A * B / 2 ^ 384 % 2 ^ 32)
      else if address = D + 104#64 then BitVec.ofNat 64 (A * B / 2 ^ 320 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 96#64 then BitVec.ofNat 64 (A * B / 2 ^ 320 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 88#64 then BitVec.ofNat 64 (A * B / 2 ^ 256 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 80#64 then BitVec.ofNat 64 (A * B / 2 ^ 256 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 72#64 then BitVec.ofNat 64 (A * B / 2 ^ 192 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 64#64 then BitVec.ofNat 64 (A * B / 2 ^ 192 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 56#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 48#64 then BitVec.ofNat 64 (A * B / 2 ^ 128 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 40#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 / 2 ^ 32)
      else if address = D + 32#64 then BitVec.ofNat 64 (A * B / 2 ^ 64 % 2 ^ 64 % 2 ^ 32)
      else if address = D + 24#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 / 2 ^ 32)
      else if address = D + 16#64 then BitVec.ofNat 64 (A * B % 2 ^ 64 % 2 ^ 32)
      else if address = D then state.getMem X ^^^ state.getMem Y else state.getMem address := by
    intro address
    rw [rmem, lenEq, hw3, hw4, hw5, hw6, qmem, hw0, hw1, hw2, gmem1, mem]
  have bounds := tf_bounds (A * B) big hP
  have lenLe : fastLength (A * B / 2 ^ 320) + 10 ≤ ld.length + rd.length :=
    len_le_of (A * B) _ _ (by omega) bounds.1 (by rw [mul_add]; exact hPlr)
  have value : signedLimbValue (xor ls rs) (limbsOf (A * B) (fastLength (A * B / 2 ^ 320) + 10)) =
      signedLimbValue ls ld * signedLimbValue rs rd := by
    unfold signedLimbValue
    rw [limbsOf_value _ _ bounds.2]
    cases ls <;> cases rs <;> simp [hA, hB] <;> push_cast <;> ring
  refine ⟨s3, _, _, (run1.thenDo run2).thenDo run3, by omega,
    ⟨xor ls rs, limbsOf (A * B) (fastLength (A * B / 2 ^ 320) + 10), ?_, value,
      by rw [limbsOf_length]; exact lenLe⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, limbsOf_valid _ _, fun h => absurd h (limbsOf_ne _ _ (by omega)),
      fun _ => limbsOf_last _ _ (by omega) bounds.1 bounds.2, ?_⟩
    · rw [mem3,
        if_neg (show D ≠ D + 8#64 from (waD_ne0 sD 8 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 120#64 from (waD_ne0 sD 120 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 112#64 from (waD_ne0 sD 112 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 104#64 from (waD_ne0 sD 104 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 96#64 from (waD_ne0 sD 96 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 88#64 from (waD_ne0 sD 88 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 80#64 from (waD_ne0 sD 80 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 72#64 from (waD_ne0 sD 72 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 64#64 from (waD_ne0 sD 64 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 56#64 from (waD_ne0 sD 56 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 48#64 from (waD_ne0 sD 48 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 40#64 from (waD_ne0 sD 40 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 32#64 from (waD_ne0 sD 32 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 24#64 from (waD_ne0 sD 24 (by omega) (by omega)).symm),
        if_neg (show D ≠ D + 16#64 from (waD_ne0 sD 16 (by omega) (by omega)).symm), if_pos rfl,
        left.1, right.1, sign_xor]
    · rw [mem3, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl), limbsOf_length]
    · rw [limbsOf_length]; unfold fastLength Program.limbCapacity; split_ifs <;> omega
    · intro ⟨i, hi⟩
      rw [limbsOf_length] at hi
      have hn : i < 14 := by unfold fastLength at hi; split_ifs at hi <;> omega
      rw [limbsOf_get _ _ i (by rw [limbsOf_length]; exact hi)]
      show s3.getMem (D + BitVec.ofNat 64 (16 + 8 * i)) = _
      have ne : ∀ p q : Nat, p ≤ 4096 → q ≤ 4096 → p ≠ q → D + BitVec.ofNat 64 p ≠ D + BitVec.ofNat 64 q :=
        fun p q hp hq h => waD_ne sD p q hp hq h
      interval_cases i
      · show s3.getMem (D + 16#64) = _
        rw [mem3,
          if_neg (ne 16 8 (by omega) (by omega) (by omega)),
          if_neg (ne 16 120 (by omega) (by omega) (by omega)),
          if_neg (ne 16 112 (by omega) (by omega) (by omega)),
          if_neg (ne 16 104 (by omega) (by omega) (by omega)),
          if_neg (ne 16 96 (by omega) (by omega) (by omega)),
          if_neg (ne 16 88 (by omega) (by omega) (by omega)),
          if_neg (ne 16 80 (by omega) (by omega) (by omega)),
          if_neg (ne 16 72 (by omega) (by omega) (by omega)),
          if_neg (ne 16 64 (by omega) (by omega) (by omega)),
          if_neg (ne 16 56 (by omega) (by omega) (by omega)),
          if_neg (ne 16 48 (by omega) (by omega) (by omega)),
          if_neg (ne 16 40 (by omega) (by omega) (by omega)),
          if_neg (ne 16 32 (by omega) (by omega) (by omega)),
          if_neg (ne 16 24 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 24#64) = _
        rw [mem3,
          if_neg (ne 24 8 (by omega) (by omega) (by omega)),
          if_neg (ne 24 120 (by omega) (by omega) (by omega)),
          if_neg (ne 24 112 (by omega) (by omega) (by omega)),
          if_neg (ne 24 104 (by omega) (by omega) (by omega)),
          if_neg (ne 24 96 (by omega) (by omega) (by omega)),
          if_neg (ne 24 88 (by omega) (by omega) (by omega)),
          if_neg (ne 24 80 (by omega) (by omega) (by omega)),
          if_neg (ne 24 72 (by omega) (by omega) (by omega)),
          if_neg (ne 24 64 (by omega) (by omega) (by omega)),
          if_neg (ne 24 56 (by omega) (by omega) (by omega)),
          if_neg (ne 24 48 (by omega) (by omega) (by omega)),
          if_neg (ne 24 40 (by omega) (by omega) (by omega)),
          if_neg (ne 24 32 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 32#64) = _
        rw [mem3,
          if_neg (ne 32 8 (by omega) (by omega) (by omega)),
          if_neg (ne 32 120 (by omega) (by omega) (by omega)),
          if_neg (ne 32 112 (by omega) (by omega) (by omega)),
          if_neg (ne 32 104 (by omega) (by omega) (by omega)),
          if_neg (ne 32 96 (by omega) (by omega) (by omega)),
          if_neg (ne 32 88 (by omega) (by omega) (by omega)),
          if_neg (ne 32 80 (by omega) (by omega) (by omega)),
          if_neg (ne 32 72 (by omega) (by omega) (by omega)),
          if_neg (ne 32 64 (by omega) (by omega) (by omega)),
          if_neg (ne 32 56 (by omega) (by omega) (by omega)),
          if_neg (ne 32 48 (by omega) (by omega) (by omega)),
          if_neg (ne 32 40 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 40#64) = _
        rw [mem3,
          if_neg (ne 40 8 (by omega) (by omega) (by omega)),
          if_neg (ne 40 120 (by omega) (by omega) (by omega)),
          if_neg (ne 40 112 (by omega) (by omega) (by omega)),
          if_neg (ne 40 104 (by omega) (by omega) (by omega)),
          if_neg (ne 40 96 (by omega) (by omega) (by omega)),
          if_neg (ne 40 88 (by omega) (by omega) (by omega)),
          if_neg (ne 40 80 (by omega) (by omega) (by omega)),
          if_neg (ne 40 72 (by omega) (by omega) (by omega)),
          if_neg (ne 40 64 (by omega) (by omega) (by omega)),
          if_neg (ne 40 56 (by omega) (by omega) (by omega)),
          if_neg (ne 40 48 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 48#64) = _
        rw [mem3,
          if_neg (ne 48 8 (by omega) (by omega) (by omega)),
          if_neg (ne 48 120 (by omega) (by omega) (by omega)),
          if_neg (ne 48 112 (by omega) (by omega) (by omega)),
          if_neg (ne 48 104 (by omega) (by omega) (by omega)),
          if_neg (ne 48 96 (by omega) (by omega) (by omega)),
          if_neg (ne 48 88 (by omega) (by omega) (by omega)),
          if_neg (ne 48 80 (by omega) (by omega) (by omega)),
          if_neg (ne 48 72 (by omega) (by omega) (by omega)),
          if_neg (ne 48 64 (by omega) (by omega) (by omega)),
          if_neg (ne 48 56 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 56#64) = _
        rw [mem3,
          if_neg (ne 56 8 (by omega) (by omega) (by omega)),
          if_neg (ne 56 120 (by omega) (by omega) (by omega)),
          if_neg (ne 56 112 (by omega) (by omega) (by omega)),
          if_neg (ne 56 104 (by omega) (by omega) (by omega)),
          if_neg (ne 56 96 (by omega) (by omega) (by omega)),
          if_neg (ne 56 88 (by omega) (by omega) (by omega)),
          if_neg (ne 56 80 (by omega) (by omega) (by omega)),
          if_neg (ne 56 72 (by omega) (by omega) (by omega)),
          if_neg (ne 56 64 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 64#64) = _
        rw [mem3,
          if_neg (ne 64 8 (by omega) (by omega) (by omega)),
          if_neg (ne 64 120 (by omega) (by omega) (by omega)),
          if_neg (ne 64 112 (by omega) (by omega) (by omega)),
          if_neg (ne 64 104 (by omega) (by omega) (by omega)),
          if_neg (ne 64 96 (by omega) (by omega) (by omega)),
          if_neg (ne 64 88 (by omega) (by omega) (by omega)),
          if_neg (ne 64 80 (by omega) (by omega) (by omega)),
          if_neg (ne 64 72 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 72#64) = _
        rw [mem3,
          if_neg (ne 72 8 (by omega) (by omega) (by omega)),
          if_neg (ne 72 120 (by omega) (by omega) (by omega)),
          if_neg (ne 72 112 (by omega) (by omega) (by omega)),
          if_neg (ne 72 104 (by omega) (by omega) (by omega)),
          if_neg (ne 72 96 (by omega) (by omega) (by omega)),
          if_neg (ne 72 88 (by omega) (by omega) (by omega)),
          if_neg (ne 72 80 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 80#64) = _
        rw [mem3,
          if_neg (ne 80 8 (by omega) (by omega) (by omega)),
          if_neg (ne 80 120 (by omega) (by omega) (by omega)),
          if_neg (ne 80 112 (by omega) (by omega) (by omega)),
          if_neg (ne 80 104 (by omega) (by omega) (by omega)),
          if_neg (ne 80 96 (by omega) (by omega) (by omega)),
          if_neg (ne 80 88 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 88#64) = _
        rw [mem3,
          if_neg (ne 88 8 (by omega) (by omega) (by omega)),
          if_neg (ne 88 120 (by omega) (by omega) (by omega)),
          if_neg (ne 88 112 (by omega) (by omega) (by omega)),
          if_neg (ne 88 104 (by omega) (by omega) (by omega)),
          if_neg (ne 88 96 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 96#64) = _
        rw [mem3,
          if_neg (ne 96 8 (by omega) (by omega) (by omega)),
          if_neg (ne 96 120 (by omega) (by omega) (by omega)),
          if_neg (ne 96 112 (by omega) (by omega) (by omega)),
          if_neg (ne 96 104 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 104#64) = _
        rw [mem3,
          if_neg (ne 104 8 (by omega) (by omega) (by omega)),
          if_neg (ne 104 120 (by omega) (by omega) (by omega)),
          if_neg (ne 104 112 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 112#64) = _
        rw [mem3,
          if_neg (ne 112 8 (by omega) (by omega) (by omega)),
          if_neg (ne 112 120 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 120#64) = _
        rw [mem3,
          if_neg (ne 120 8 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
  · rw [rpc, qframe .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
      frame1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide), x1]
  · intro reg h
    have h' := h
    simp only [MulScratch, not_or] at h'
    obtain ⟨n3, n4, n5, n6, n7, n8, n9, n11, n12, n13, n14, n15⟩ := h'
    rw [rframe reg n3 n4 n11 n12 n13 n14, qframe reg n11 n12 n13 n14 n15,
      frame1 reg n3 n4 n5 n6 n7 n8 n9 n11 n13 n15, keep reg h]
  · intro address o
    rw [mem3,
      if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
      if_neg (show address ≠ D + 120#64 from o 120 (by omega)),
      if_neg (show address ≠ D + 112#64 from o 112 (by omega)),
      if_neg (show address ≠ D + 104#64 from o 104 (by omega)),
      if_neg (show address ≠ D + 96#64 from o 96 (by omega)),
      if_neg (show address ≠ D + 88#64 from o 88 (by omega)),
      if_neg (show address ≠ D + 80#64 from o 80 (by omega)),
      if_neg (show address ≠ D + 72#64 from o 72 (by omega)),
      if_neg (show address ≠ D + 64#64 from o 64 (by omega)),
      if_neg (show address ≠ D + 56#64 from o 56 (by omega)),
      if_neg (show address ≠ D + 48#64 from o 48 (by omega)),
      if_neg (show address ≠ D + 40#64 from o 40 (by omega)),
      if_neg (show address ≠ D + 32#64 from o 32 (by omega)),
      if_neg (show address ≠ D + 24#64 from o 24 (by omega)),
      if_neg (show address ≠ D + 16#64 from o 16 (by omega)),
      if_neg (show address ≠ D by rw [← D_wa D]; exact o 0 (by omega))]

end HermiteSVP.RiscvCandidate.MulWide
