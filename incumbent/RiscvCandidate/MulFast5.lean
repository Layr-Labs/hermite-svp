import RiscvCandidate.MulFast5a
import RiscvCandidate.MulFast5b
import RiscvCandidate.MulFast5c
import RiscvCandidate.MulFast5d

/-!
Fifth fast path of `mul64` (image indices 2756..2884): both operands have five or six limbs.
Each is packed into three 64-bit words, the 384-bit product is formed column by column from
nine `MUL`/`MULHU` pairs, and the twelve 32-bit limbs and the branch-free length 9..12 are
stored. `run_tt` gives the `MulOut` contract in at most 183 cycles.
-/
namespace HermiteSVP.RiscvCandidate.MulWide

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 400

theorem digits6 (P w0 w1 w2 w3 w4 w5 : Nat) (h0 : w0 < 2 ^ 64) (h1 : w1 < 2 ^ 64) (h2 : w2 < 2 ^ 64)
    (h3 : w3 < 2 ^ 64) (h4 : w4 < 2 ^ 64)
    (e : P = w0 + 2 ^ 64 * w1 + 2 ^ 128 * w2 + 2 ^ 192 * w3 + 2 ^ 256 * w4 + 2 ^ 320 * w5) :
    w0 = P % 2 ^ 64 ∧ w1 = P / 2 ^ 64 % 2 ^ 64 ∧ w2 = P / 2 ^ 128 % 2 ^ 64 ∧ w3 = P / 2 ^ 192 % 2 ^ 64 ∧
      w4 = P / 2 ^ 256 % 2 ^ 64 ∧ w5 = P / 2 ^ 320 := by
  subst e; omega

/-- The six machine words are the base-`2^64` digits of the product. -/
theorem tt_words (a0 a1 a2 b0 b1 b2 : BitVec 64) (X00 X01 X02 X10 X11 X12 X20 X21 X22 : Nat)
    (l00 : (a0 * b0).toNat = X00 % 2 ^ 64) (h00 : (rv64_mulhu a0 b0).toNat = X00 / 2 ^ 64)
    (l01 : (a0 * b1).toNat = X01 % 2 ^ 64) (h01 : (rv64_mulhu a0 b1).toNat = X01 / 2 ^ 64)
    (l02 : (a0 * b2).toNat = X02 % 2 ^ 64) (h02 : (rv64_mulhu a0 b2).toNat = X02 / 2 ^ 64)
    (l10 : (a1 * b0).toNat = X10 % 2 ^ 64) (h10 : (rv64_mulhu a1 b0).toNat = X10 / 2 ^ 64)
    (l11 : (a1 * b1).toNat = X11 % 2 ^ 64) (h11 : (rv64_mulhu a1 b1).toNat = X11 / 2 ^ 64)
    (l12 : (a1 * b2).toNat = X12 % 2 ^ 64) (h12 : (rv64_mulhu a1 b2).toNat = X12 / 2 ^ 64)
    (l20 : (a2 * b0).toNat = X20 % 2 ^ 64) (h20 : (rv64_mulhu a2 b0).toNat = X20 / 2 ^ 64)
    (l21 : (a2 * b1).toNat = X21 % 2 ^ 64) (h21 : (rv64_mulhu a2 b1).toNat = X21 / 2 ^ 64)
    (l22 : (a2 * b2).toNat = X22 % 2 ^ 64) (h22 : (rv64_mulhu a2 b2).toNat = X22 / 2 ^ 64)
    (P : Nat) (eP : P = X00 + 2 ^ 64 * (X01 + X10) + 2 ^ 128 * (X02 + X11 + X20) + 2 ^ 192 * (X12 + X21) +
      2 ^ 256 * X22) (hP : P < 2 ^ 384) :
    (a0 * b0).toNat = P % 2 ^ 64 ∧
    (ttW1 a0 a1 b0 b1).toNat = P / 2 ^ 64 % 2 ^ 64 ∧
    (ttW2 a0 a1 a2 b0 b1 b2).toNat = P / 2 ^ 128 % 2 ^ 64 ∧
    (ttW3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = P / 2 ^ 192 % 2 ^ 64 ∧
    (ttW4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = P / 2 ^ 256 % 2 ^ 64 ∧
    (ttW5 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = P / 2 ^ 320 := by
  have c1 : (ttW1 a0 a1 b0 b1).toNat + 2 ^ 64 * (ttC1 a0 a1 b0 b1).toNat =
      (rv64_mulhu a0 b0).toNat + (a0 * b1).toNat + ([a1 * b0].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c2 : (ttW2 a0 a1 a2 b0 b1 b2).toNat + 2 ^ 64 * (ttC2 a0 a1 a2 b0 b1 b2).toNat =
      (rv64_mulhu a0 b1).toNat + (ttC1 a0 a1 b0 b1).toNat + ((ttT2 a0 a1 a2 b0 b1 b2).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [ttT2])
  have c3 : (ttW3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat +
      2 ^ 64 * (ttC3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat =
      (rv64_mulhu a0 b2).toNat + (ttC2 a0 a1 a2 b0 b1 b2).toNat +
        ((ttT3 a0 a1 a2 b0 b1 b2).map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp [ttT3])
  have c4 : (ttW4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat +
      2 ^ 64 * (ttC4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat =
      (rv64_mulhu a1 b2).toNat + (ttC3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat +
        ([rv64_mulhu a2 b1, a2 * b2].map BitVec.toNat).sum :=
    col_spec _ _ _ (by simp)
  have c5 : (ttW5 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat =
      ((rv64_mulhu a2 b2).toNat + (ttC4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat) % 2 ^ 64 := by
    unfold ttW5; rw [BitVec.toNat_add]
  simp only [ttT2, ttT3, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at c1 c2 c3 c4
  rw [h00, l01, l10] at c1
  rw [h01, h10, l02, l11, l20] at c2
  rw [h02, h11, h20, l12, l21] at c3
  rw [h12, h21, l22] at c4
  rw [h22] at c5
  generalize (ttC1 a0 a1 b0 b1).toNat = C1 at *
  generalize (ttC2 a0 a1 a2 b0 b1 b2).toNat = C2 at *
  generalize (ttC3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = C3 at *
  generalize (ttC4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = C4 at *
  have w0 := (a0 * b0).isLt
  have w1 := (ttW1 a0 a1 b0 b1).isLt
  have w2 := (ttW2 a0 a1 a2 b0 b1 b2).isLt
  have w3 := (ttW3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).isLt
  have w4 := (ttW4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).isLt
  generalize (ttW1 a0 a1 b0 b1).toNat = W1 at *
  generalize (ttW2 a0 a1 a2 b0 b1 b2).toNat = W2 at *
  generalize (ttW3 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = W3 at *
  generalize (ttW4 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = W4 at *
  generalize (ttW5 a0 a1 a2 b0 b1 b2 (ttC2 a0 a1 a2 b0 b1 b2)).toNat = W5 at *
  rw [l00]
  have e00 := Nat.div_add_mod X00 (2 ^ 64)
  have e01 := Nat.div_add_mod X01 (2 ^ 64)
  have e02 := Nat.div_add_mod X02 (2 ^ 64)
  have e10 := Nat.div_add_mod X10 (2 ^ 64)
  have e11 := Nat.div_add_mod X11 (2 ^ 64)
  have e12 := Nat.div_add_mod X12 (2 ^ 64)
  have e20 := Nat.div_add_mod X20 (2 ^ 64)
  have e21 := Nat.div_add_mod X21 (2 ^ 64)
  have e22 := Nat.div_add_mod X22 (2 ^ 64)
  generalize X00 / 2 ^ 64 = q00 at *
  generalize X01 / 2 ^ 64 = q01 at *
  generalize X02 / 2 ^ 64 = q02 at *
  generalize X10 / 2 ^ 64 = q10 at *
  generalize X11 / 2 ^ 64 = q11 at *
  generalize X12 / 2 ^ 64 = q12 at *
  generalize X20 / 2 ^ 64 = q20 at *
  generalize X21 / 2 ^ 64 = q21 at *
  generalize X22 / 2 ^ 64 = q22 at *
  have m00 := Nat.mod_lt X00 (show 0 < 2 ^ 64 by norm_num)
  generalize X00 % 2 ^ 64 = r00 at *
  generalize X01 % 2 ^ 64 = r01 at *
  generalize X02 % 2 ^ 64 = r02 at *
  generalize X10 % 2 ^ 64 = r10 at *
  generalize X11 % 2 ^ 64 = r11 at *
  generalize X12 % 2 ^ 64 = r12 at *
  generalize X20 % 2 ^ 64 = r20 at *
  generalize X21 % 2 ^ 64 = r21 at *
  generalize X22 % 2 ^ 64 = r22 at *
  subst e00 e01 e02 e10 e11 e12 e20 e21 e22
  have key : P = r00 + 2 ^ 64 * W1 + 2 ^ 128 * W2 + 2 ^ 192 * W3 + 2 ^ 256 * W4 + 2 ^ 320 * (q22 + C4) := by
    rw [eP]; omega
  have top : q22 + C4 < 2 ^ 64 := by
    by_contra hc
    have : 2 ^ 320 * 2 ^ 64 ≤ 2 ^ 320 * (q22 + C4) := Nat.mul_le_mul_left _ (by omega)
    omega
  rw [Nat.mod_eq_of_lt top] at c5
  rw [c5]
  exact digits6 P r00 W1 W2 W3 W4 (q22 + C4) m00 w1 w2 w3 w4 key

theorem flen_word9 (lo hi : BitVec 64) (Q : Nat) (hQ : Q < 2 ^ 128)
    (hlo : lo.toNat = Q % 2 ^ 64) (hhi : hi.toNat = Q / 2 ^ 64) :
    ((((if (0#64).ult (BitVec.ofNat 64 (lo.toNat / 2 ^ 32) ||| hi) = true then (1 : BitVec 64) else 0) +
        if (0#64).ult hi = true then (1 : BitVec 64) else 0) +
      if (0#64).ult (BitVec.ofNat 64 (hi.toNat / 2 ^ 32)) = true then (1 : BitVec 64) else 0) +
        signExtend12 9) =
      BitVec.ofNat 64 (fastLength Q + 8) := by
  have h := flen_word lo hi Q hQ hlo hhi
  rw [fshr32, fshr32] at h
  rw [show signExtend12 (9 : BitVec 12) = signExtend12 1 + 8#64 by decide, ← BitVec.add_assoc, h,
    BitVec.ofNat_add_ofNat]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 200000 in
theorem run_tt (state s : State) (D X Y : BitVec 64) (ls rs : Bool) (ld rd : List Nat)
    (sD : SlotSafe D) (sX : SlotSafe X) (sY : SlotSafe Y)
    (hl5 : 5 ≤ ld.length) (hl6 : ld.length ≤ 6) (hr5 : 5 ≤ rd.length) (hr6 : rd.length ≤ 6)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 2756))
    (x10 : s.getReg .x10 = D) (x11 : s.getReg .x11 = X) (x12 : s.getReg .x12 = Y)
    (x13 : s.getReg .x13 = BitVec.ofNat 64 ld.length) (x14 : s.getReg .x14 = BitVec.ofNat 64 rd.length)
    (mem : ∀ a, s.getMem a = state.getMem a)
    (keep : ∀ reg, ¬ MulScratch reg → s.getReg reg = state.getReg reg)
    (left : Stores state X ls ld) (right : Stores state Y rs rd) :
    ∃ finish steps cycles, Runs Program.image s finish steps cycles ∧ cycles ≤ 183 ∧
      MulOut state finish D ls rs ld rd := by
  have x1 : s.getReg .x1 = state.getReg .x1 := keep .x1 (by simp [MulScratch])
  obtain ⟨a0, a1, a2, a3, a4, a5, ha0, ha1, ha2, ha3, ha4, ha5, ma0, ma1, ma2, ma3, ma4, ma5, va, pa⟩ :=
    operand_words6 state X ls ld left hl5 hl6
  obtain ⟨b0, b1, b2, b3, b4, b5, hb0, hb1, hb2, hb3, hb4, hb5, mb0, mb1, mb2, mb3, mb4, mb5, vb, pb⟩ :=
    operand_words6 state Y rs rd right hr5 hr6
  have hl64 : ld.length < 2 ^ 64 := by omega
  have hr64 : rd.length < 2 ^ 64 := by omega
  have f1 := loadQEnd_fields s X Y ld.length rd.length a0 a1 a2 a3 a4 a5 b0 b1 b2 b3 b4 b5 hl64 hr64
    ha0 ha1 ha2 ha3 ha4 ha5 hb0 hb1 hb2 hb3 hb4 hb5 pc x11 x12 x13 x14
    (by rw [mem, ma0]) (by rw [mem, ma1]) (by rw [mem, ma2]) (by rw [mem, ma3]) (by rw [mem, ma4])
    (fun h => by rw [mem, ma5 h])
    (by rw [mem, mb0]) (by rw [mem, mb1]) (by rw [mem, mb2]) (by rw [mem, mb3]) (by rw [mem, mb4])
    (fun h => by rw [mem, mb5 h])
  obtain ⟨pc1, g15, g3, g4, g5, g6, g7, g8, gmem1, frame1⟩ := f1
  have run1 := run_loadQ s X Y sX sY pc x11 x12
  let s1 := loadQEnd s
  set A := limbValue ld with hA
  set B := limbValue rd with hB
  set A0 := a1 * 2 ^ 32 + a0 with hA0
  set A1 := a3 * 2 ^ 32 + a2 with hA1
  set A2 := (if 6 ≤ ld.length then a5 else 0) * 2 ^ 32 + a4 with hA2
  set B0 := b1 * 2 ^ 32 + b0 with hB0
  set B1 := b3 * 2 ^ 32 + b2 with hB1
  set B2 := (if 6 ≤ rd.length then b5 else 0) * 2 ^ 32 + b4 with hB2
  have hA064 : A0 < 2 ^ 64 := word_lt a1 a0 ha1 ha0
  have hA164 : A1 < 2 ^ 64 := word_lt a3 a2 ha3 ha2
  have hA264 : A2 < 2 ^ 64 := cword_lt _ a5 a4 ha5 ha4
  have hB064 : B0 < 2 ^ 64 := word_lt b1 b0 hb1 hb0
  have hB164 : B1 < 2 ^ 64 := word_lt b3 b2 hb3 hb2
  have hB264 : B2 < 2 ^ 64 := cword_lt _ b5 b4 hb5 hb4
  have eA : A = A0 + 2 ^ 64 * A1 + 2 ^ 128 * A2 := va
  have eB : B = B0 + 2 ^ 64 * B1 + 2 ^ 128 * B2 := vb
  have x10_1 : s1.getReg .x10 = D := by
    rw [frame1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x10]
  have f2 := ttQEnd_fields s1 D (state.getMem X ^^^ state.getMem Y) (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1)
    (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) x10_1
    (by rw [g15, mem, mem]) g3 g4 g5 g6 g7 g8
  obtain ⟨q9, q11, q15, qpc, qmem, qframe⟩ := f2
  have run2 := run_ttQ s1 D sD pc1 x10_1
  let s2 := ttQEnd s1
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 2832) := by rw [qpc, pc1]; decide
  have q10 : s2.getReg .x10 = D := by
    rw [qframe .x10 (by decide) (by decide) (by decide) (by decide) (by decide), x10_1]
  have qr : ∀ reg, reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x15 →
      s2.getReg reg = s1.getReg reg := qframe
  have f3 := ttREnd_fields s2 D (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2)
    (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) (ttC2 (BitVec.ofNat 64 A0)
    (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0) (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2))
    q10 q11 q15
    (by rw [qr .x3 (by decide) (by decide) (by decide) (by decide) (by decide), g3])
    (by rw [qr .x4 (by decide) (by decide) (by decide) (by decide) (by decide), g4])
    (by rw [qr .x5 (by decide) (by decide) (by decide) (by decide) (by decide), g5])
    (by rw [qr .x6 (by decide) (by decide) (by decide) (by decide) (by decide), g6])
    (by rw [qr .x7 (by decide) (by decide) (by decide) (by decide) (by decide), g7])
    (by rw [qr .x8 (by decide) (by decide) (by decide) (by decide) (by decide), g8])
  obtain ⟨rpc, rmem, rframe⟩ := f3
  have run3 := run_ttR s2 D sD pc2 q10
  let s3 := ttREnd s2
  have eP : A * B = A0 * B0 + 2 ^ 64 * (A0 * B1 + A1 * B0) + 2 ^ 128 * (A0 * B2 + A1 * B1 + A2 * B0) +
      2 ^ 192 * (A1 * B2 + A2 * B1) + 2 ^ 256 * (A2 * B2) := by
    rw [eA, eB]; exact prod_expand33 A0 A1 A2 B0 B1 B2
  have hP : A * B < 2 ^ 384 := by rw [eA, eB]; exact prod384 A0 A1 A2 B0 B1 B2 hA064 hA164 hA264 hB064 hB164 hB264
  have big : 2 ^ 256 ≤ A * B := big256 A B pa pb
  have q := tt_words (BitVec.ofNat 64 A0) (BitVec.ofNat 64 A1) (BitVec.ofNat 64 A2) (BitVec.ofNat 64 B0)
    (BitVec.ofNat 64 B1) (BitVec.ofNat 64 B2) (A0 * B0) (A0 * B1) (A0 * B2) (A1 * B0) (A1 * B1) (A1 * B2)
    (A2 * B0) (A2 * B1) (A2 * B2)
    (fmul_lo _ _ hA064 hB064) (fmul_hi _ _ hA064 hB064) (fmul_lo _ _ hA064 hB164) (fmul_hi _ _ hA064 hB164)
    (fmul_lo _ _ hA064 hB264) (fmul_hi _ _ hA064 hB264)
    (fmul_lo _ _ hA164 hB064) (fmul_hi _ _ hA164 hB064) (fmul_lo _ _ hA164 hB164) (fmul_hi _ _ hA164 hB164)
    (fmul_lo _ _ hA164 hB264) (fmul_hi _ _ hA164 hB264)
    (fmul_lo _ _ hA264 hB064) (fmul_hi _ _ hA264 hB064) (fmul_lo _ _ hA264 hB164) (fmul_hi _ _ hA264 hB164)
    (fmul_lo _ _ hA264 hB264) (fmul_hi _ _ hA264 hB264) (A * B) eP hP
  obtain ⟨hw0, hw1, hw2, hw3, hw4, hw5⟩ := q
  have lenEq := flen_word9 _ _ (A * B / 2 ^ 256) (by omega) (by rw [hw4])
    (by rw [hw5, Nat.div_div_eq_div_mul]; norm_num)
  have mem3 : ∀ address, s3.getMem address =
      if address = D + 8#64 then BitVec.ofNat 64 (fastLength (A * B / 2 ^ 256) + 8)
      else if address = D + 104#64 then BitVec.ofNat 64 (A * B / 2 ^ 320 / 2 ^ 32)
      else if address = D + 96#64 then BitVec.ofNat 64 (A * B / 2 ^ 320 % 2 ^ 32)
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
    rw [rmem, lenEq, hw3, hw4, hw5, qmem, hw0, hw1, hw2, gmem1, mem]
  have lenLe : fastLength (A * B / 2 ^ 256) + 8 ≤ ld.length + rd.length := by
    apply dodec_length_le A B _ _ hl5 hl6 hr5 hr6
    · rw [va]; exact long6_pow _ a0 a1 a2 a3 a4 a5 hl5 hl6 ha0 ha1 ha2 ha3 ha4 ha5
    · rw [vb]; exact long6_pow _ b0 b1 b2 b3 b4 b5 hr5 hr6 hb0 hb1 hb2 hb3 hb4 hb5
  have value : signedLimbValue (xor ls rs) (dodecDigits (A * B)) =
      signedLimbValue ls ld * signedLimbValue rs rd := by
    unfold signedLimbValue
    rw [dodecDigits_value _ hP]
    cases ls <;> cases rs <;> simp [hA, hB] <;> push_cast <;> ring
  refine ⟨s3, _, _, (run1.thenDo run2).thenDo run3, by omega,
    ⟨xor ls rs, dodecDigits (A * B), ?_, value, by rw [dodecDigits_length]; exact lenLe⟩, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_, dodecDigits_valid _, fun h => absurd h (dodecDigits_ne _),
      fun _ => dodecDigits_last _ hP big, ?_⟩
    · rw [mem3,
        if_neg (show D ≠ D + 8#64 from (waD_ne0 sD 8 (by omega) (by omega)).symm),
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
    · rw [mem3, if_pos (show (D + 8 : BitVec 64) = D + 8#64 from rfl), dodecDigits_length]
    · rw [dodecDigits_length]; unfold fastLength Program.limbCapacity; split_ifs <;> omega
    · intro ⟨i, hi⟩
      rw [dodecDigits_length] at hi
      have h12 : i < 12 := by unfold fastLength at hi; split_ifs at hi <;> omega
      rw [dodecDigits_get _ i (by rw [dodecDigits_length]; exact hi)]
      show s3.getMem (D + BitVec.ofNat 64 (16 + 8 * i)) = _
      have ne : ∀ p q : Nat, p ≤ 4096 → q ≤ 4096 → p ≠ q → D + BitVec.ofNat 64 p ≠ D + BitVec.ofNat 64 q :=
        fun p q hp hq h => waD_ne sD p q hp hq h
      interval_cases i
      · show s3.getMem (D + 16#64) = _
        rw [mem3,
          if_neg (ne 16 8 (by omega) (by omega) (by omega)),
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
          if_neg (ne 72 104 (by omega) (by omega) (by omega)),
          if_neg (ne 72 96 (by omega) (by omega) (by omega)),
          if_neg (ne 72 88 (by omega) (by omega) (by omega)),
          if_neg (ne 72 80 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 80#64) = _
        rw [mem3,
          if_neg (ne 80 8 (by omega) (by omega) (by omega)),
          if_neg (ne 80 104 (by omega) (by omega) (by omega)),
          if_neg (ne 80 96 (by omega) (by omega) (by omega)),
          if_neg (ne 80 88 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 88#64) = _
        rw [mem3,
          if_neg (ne 88 8 (by omega) (by omega) (by omega)),
          if_neg (ne 88 104 (by omega) (by omega) (by omega)),
          if_neg (ne 88 96 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 96#64) = _
        rw [mem3,
          if_neg (ne 96 8 (by omega) (by omega) (by omega)),
          if_neg (ne 96 104 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
      · show s3.getMem (D + 104#64) = _
        rw [mem3,
          if_neg (ne 104 8 (by omega) (by omega) (by omega)),
          if_pos rfl]
        all_goals (congr 1 <;> omega)
  · rw [rpc, qframe .x1 (by decide) (by decide) (by decide) (by decide) (by decide),
      frame1 .x1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide), x1]
  · intro reg h
    have h' := h
    simp only [MulScratch, not_or] at h'
    obtain ⟨n3, n4, n5, n6, n7, n8, n9, n11, n12, n13, n14, n15⟩ := h'
    rw [rframe reg n9 n11 n12 n13 n14, qframe reg n9 n11 n12 n13 n15,
      frame1 reg n3 n4 n5 n6 n7 n8 n9 n11 n15, keep reg h]
  · intro address o
    rw [mem3,
      if_neg (show address ≠ D + 8#64 from o 8 (by omega)),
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
