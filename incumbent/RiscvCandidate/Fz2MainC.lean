import RiscvCandidate.Fz2MainB

/-!
Mid fused later-row path, main part C: from the mid dispatch fall-through (word 3801) to the
return at 481.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A word of another slot is not a given literal word of slot 280. -/
theorem lit_ne (P : Nat) (hP : P < 288) (h280 : P ≠ 280) (k j : Nat) (hk : k < 4096) (hj : j < 4096)
    (x : BitVec 64) (hx : wordAddress (workSlot 280) j = x) : workSlot P + BitVec.ofNat 64 k ≠ x := by
  rw [← hx]; exact away_slot P 280 hP (by norm_num) h280 k hk j hj

/-- A word of slot 280 lies outside any other slot. -/
theorem w280_away (P : Nat) (hP : P < 288) (h280 : P ≠ 280) (j : Nat) (hj : j < 4096) (x : BitVec 64)
    (hx : wordAddress (workSlot 280) j = x) : ∀ off < 4096, x ≠ wordAddress (workSlot P) off := by
  intro off ho; rw [← hx]; exact away_slot 280 P (by norm_num) hP (Ne.symm h280) j hj off ho

theorem tw_away (x : BitVec 64) (h : ∀ off < 4096, x ≠ wordAddress (workSlot 280) off) : ¬ TempWord x := by
  unfold TempWord
  rintro (e | e | e | e)
  · exact h 144 (by norm_num) (e.trans (by decide))
  · exact h 152 (by norm_num) (e.trans (by decide))
  · exact h 160 (by norm_num) (e.trans (by decide))
  · exact h 168 (by norm_num) (e.trans (by decide))

set_option maxRecDepth 100000 in
theorem run_midCore (s0 : State) (pd pe pa pb : Nat) (hpd : pd < 288) (hpe : pe < 288) (hpa : pa < 288)
    (hpb : pb < 288) (hab : pa ≠ pb) (d280 : pd ≠ 280) (e280 : pe ≠ 280) (a280 : pa ≠ 280) (b280 : pb ≠ 280)
    (n1 n2 n3 n4 n5 : Bool) (L1 L2 L3 L4 L5 L6 : List Nat)
    (pc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 3801))
    (r25 : s0.getReg .x25 = workSlot pd) (r26 : s0.getReg .x26 = workSlot pe) (r13 : s0.getReg .x13 = workSlot 274)
    (r27 : s0.getReg .x27 = workSlot pa) (r28 : s0.getReg .x28 = workSlot pb) (r14 : s0.getReg .x14 = workSlot 273)
    (r3 : s0.getReg .x3 = BitVec.ofNat 64 L1.length) (r4 : s0.getReg .x4 = BitVec.ofNat 64 L2.length)
    (r5 : s0.getReg .x5 = BitVec.ofNat 64 L3.length) (r6 : s0.getReg .x6 = BitVec.ofNat 64 L4.length)
    (r7 : s0.getReg .x7 = BitVec.ofNat 64 L5.length) (r8 : s0.getReg .x8 = BitVec.ofNat 64 L6.length)
    (st1 : Stores s0 (workSlot pd) n1 L1) (st2 : Stores s0 (workSlot pe) n2 L2) (st3 : Stores s0 (workSlot 274) n3 L3)
    (st4 : Stores s0 (workSlot pa) n4 L4) (st5 : Stores s0 (workSlot pb) n5 L5) (st6 : Stores s0 (workSlot 273) false L6)
    (l1 : L1.length ≤ 4) (l2 : L2.length ≤ 4) (l3 : L3.length ≤ 2) (l4 : L4.length ≤ 4) (l5 : L5.length ≤ 4)
    (l6 : L6.length ≤ 2) (l6' : 1 ≤ L6.length) (hDpos : 0 < limbValue L6)
    (pdig : ExactDiv.PreparedDigits s0 273 L6)
    (div1 : (limbValue L6 : Int) ∣ signedLimbValue n1 L1 * signedLimbValue n4 L4 +
      signedLimbValue n3 L3 * signedLimbValue n5 L5)
    (div2 : (limbValue L6 : Int) ∣ signedLimbValue n2 L2 * signedLimbValue n5 L5 -
      signedLimbValue n3 L3 * signedLimbValue n4 L4) :
    ∃ fin steps cycles, Runs Program.image s0 fin steps cycles ∧ cycles ≤ 669 ∧
      ((((signedLimbValue n1 L1 * signedLimbValue n4 L4 + signedLimbValue n3 L3 * signedLimbValue n5 L5) /
          (limbValue L6 : Int)).natAbs < 2 ^ 128 ∧
        ((signedLimbValue n2 L2 * signedLimbValue n5 L5 - signedLimbValue n3 L3 * signedLimbValue n4 L4) /
          (limbValue L6 : Int)).natAbs < 2 ^ 128) → cycles ≤ 537) ∧
      fin.pc = BitVec.ofNat 64 (4096 + 4 * 481) ∧
      (∀ reg, MainRegister reg → fin.getReg reg = s0.getReg reg) ∧
      StoresInt fin (workSlot pb) ((signedLimbValue n1 L1 * signedLimbValue n4 L4 +
        signedLimbValue n3 L3 * signedLimbValue n5 L5) / (limbValue L6 : Int)) ∧
      StoresInt fin (workSlot pa) ((signedLimbValue n2 L2 * signedLimbValue n5 L5 -
        signedLimbValue n3 L3 * signedLimbValue n4 L4) / (limbValue L6 : Int)) ∧
      (∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot 280) off) →
        (∀ off < 4096, address ≠ wordAddress (workSlot pb) off) →
        (∀ off < 4096, address ≠ wordAddress (workSlot pa) off) → fin.getMem address = s0.getMem address) := by
  -- operand values
  obtain ⟨vd0, vd1, ltd⟩ := mload4_value s0 _ n1 L1 st1 l1
  obtain ⟨ve0, ve1, lte⟩ := mload4_value s0 _ n2 L2 st2 l2
  obtain ⟨va0, va1, lta⟩ := mload4_value s0 _ n4 L4 st4 l4
  obtain ⟨vb0, vb1, ltb⟩ := mload4_value s0 _ n5 L5 st5 l5
  obtain ⟨vB, ltB⟩ := mload_value s0 _ n3 L3 st3 l3
  obtain ⟨vD, ltD⟩ := dload_value s0 _ false L6 st6 l6' l6
  obtain ⟨a, t, ha, ht, _, cT, cA, hdvd, hinv⟩ := prep_small s0 L6 st6 pdig l6
  set D := limbValue L6
  set inv := s0.getMem ExactDiv.inv64Addr
  set Vd := limbValue L1
  set Ve := limbValue L2
  set VB := limbValue L3
  set Va := limbValue L4
  set Vb := limbValue L5
  -- segment L1
  have runL1 := run_mdL1 s0 pd hpd pa hpa pc r25 r27
  obtain ⟨pc1, x10_1, x9_1, mem1, regs1⟩ := mdL1End_fields s0 _ _ r25 r27
    (lit_ne pd hpd d280 32 0 (by norm_num) (by norm_num) _ wa0) (lit_ne pd hpd d280 40 0 (by norm_num) (by norm_num) _ wa0)
    (lit_ne pa hpa a280 16 0 (by norm_num) (by norm_num) _ wa0) (lit_ne pa hpa a280 24 0 (by norm_num) (by norm_num) _ wa0)
    (lit_ne pa hpa a280 32 0 (by norm_num) (by norm_num) _ wa0) (lit_ne pa hpa a280 40 0 (by norm_num) (by norm_num) _ wa0)
    (lit_ne pa hpa a280 16 8 (by norm_num) (by norm_num) _ wa8) (lit_ne pa hpa a280 24 8 (by norm_num) (by norm_num) _ wa8)
    (lit_ne pa hpa a280 32 8 (by norm_num) (by norm_num) _ wa8) (lit_ne pa hpa a280 40 8 (by norm_num) (by norm_num) _ wa8)
    (lit_ne pa hpa a280 32 16 (by norm_num) (by norm_num) _ wa16) (lit_ne pa hpa a280 40 16 (by norm_num) (by norm_num) _ wa16)
  set s1 := mdL1End s0
  have g1 : ∀ reg, reg ≠ .x1 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s1.getReg reg = s0.getReg reg := regs1
  rw [r3, vd0, vd1, r6, va0, va1] at mem1
  -- segment L2
  have pc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3847) := by rw [pc1, pc]; decide
  have q28 : s1.getReg .x28 = workSlot pb := by rw [g1 .x28 (by decide) (by decide) (by decide) (by decide) (by decide), r28]
  have q26 : s1.getReg .x26 = workSlot pe := by rw [g1 .x26 (by decide) (by decide) (by decide) (by decide) (by decide), r26]
  have runL2 := run_mdL2 s1 pb hpb pe hpe pc1' q28 q26 x10_1
  have x10l : s1.getReg .x10 = 2195456#64 := by rw [x10_1]; decide
  obtain ⟨pc2, mem2, regs2⟩ := mdL2End_fields s1 _ _ q28 q26 x10l
    (lit_ne pb hpb b280 32 48 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pb hpb b280 40 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 16 48 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 24 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 32 48 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 40 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 16 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 24 56 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 32 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 40 56 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 32 64 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 40 64 (by norm_num) (by norm_num) _ (by decide))
  set s2 := mdL2End s1
  have m1away : ∀ (P : Nat), P < 288 → P ≠ 280 → ∀ k, k < 4096 → s1.getMem (workSlot P + BitVec.ofNat 64 k) =
      s0.getMem (workSlot P + BitVec.ofNat 64 k) := by
    intro P hP hP' k hk
    rw [mem1, if_neg (lit_ne P hP hP' k 24 hk (by norm_num) _ wa24), if_neg (lit_ne P hP hP' k 16 hk (by norm_num) _ wa16),
      if_neg (lit_ne P hP hP' k 8 hk (by norm_num) _ wa8), if_neg (lit_ne P hP hP' k 0 hk (by norm_num) _ wa0)]
  rw [g1 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), r4,
    g1 .x7 (by decide) (by decide) (by decide) (by decide) (by decide), r7,
    m1away pb hpb b280 16 (by norm_num), m1away pb hpb b280 24 (by norm_num),
    m1away pb hpb b280 32 (by norm_num), m1away pb hpb b280 40 (by norm_num),
    m1away pe hpe e280 16 (by norm_num), m1away pe hpe e280 24 (by norm_num),
    m1away pe hpe e280 32 (by norm_num), m1away pe hpe e280 40 (by norm_num),
    ve0, ve1, vb0, vb1] at mem2
  have g2 : ∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → s2.getReg reg = s1.getReg reg := regs2
  -- segment B (B, the divisor and its cache words)
  have pc2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3891) := by rw [pc2, pc1']; decide
  have g21 : ∀ reg, reg ≠ .x1 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s2.getReg reg = s0.getReg reg :=
    fun reg a b c d e => by rw [g2 reg a d e, g1 reg a b c d e]
  have q13 : s2.getReg .x13 = workSlot 274 := by rw [g21 .x13 (by decide) (by decide) (by decide) (by decide) (by decide), r13]
  have q14 : s2.getReg .x14 = workSlot 273 := by rw [g21 .x14 (by decide) (by decide) (by decide) (by decide) (by decide), r14]
  have q9 : s2.getReg .x9 = workSlot 282 := by rw [g2 .x9 (by decide) (by decide) (by decide), x9_1]
  have q10 : s2.getReg .x10 = workSlot 280 := by rw [g2 .x10 (by decide) (by decide) (by decide), x10_1]
  have runB := run_mdB s2 pc2' q13 q14 q9 q10
  obtain ⟨pcB, x5B, memB, regsB⟩ := mdBEnd_fields s2 (by rw [q10]; decide) q9 q13 q14
  set s3 := mdBEnd s2
  -- memory of s2 on words outside the stash words 0..72
  have m20 : ∀ x : BitVec 64, x ≠ 2195528#64 → x ≠ 2195520#64 → x ≠ 2195512#64 → x ≠ 2195504#64 →
      x ≠ 2195480#64 → x ≠ 2195472#64 → x ≠ 2195464#64 → x ≠ 2195456#64 → s2.getMem x = s0.getMem x := by
    intro x h1 h2 h3 h4 h5 h6 h7 h8
    rw [mem2, if_neg h1, if_neg h2, if_neg h3, if_neg h4, mem1, if_neg h5, if_neg h6, if_neg h7, if_neg h8]
  have B0 : s2.getMem 2170896#64 = s0.getMem (workSlot 274 + 16#64) := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
  have B1 : s2.getMem 2170904#64 = s0.getMem (workSlot 274 + 24#64) := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
  have D0 : s2.getMem 2166800#64 = s0.getMem (workSlot 273 + 16#64) := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
  have D1 : s2.getMem 2166808#64 = s0.getMem (workSlot 273 + 24#64) := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; rfl
  have C0 : s2.getMem 2203640#64 = BitVec.ofNat 64 t := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← c4088, cT]
  have C1 : s2.getMem 2203632#64 = wordAddress (workSlot 273) (16 + 8 * a) := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← c4080, cA]
  have C2 : s2.getMem 2203608#64 = inv := by
    rw [m20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), ← c4056]
  have x5' : s2.getReg .x5 = BitVec.ofNat 64 L3.length := by
    rw [g21 .x5 (by decide) (by decide) (by decide) (by decide) (by decide), r5]
  have x8' : s2.getReg .x8 = BitVec.ofNat 64 L6.length := by
    rw [g21 .x8 (by decide) (by decide) (by decide) (by decide) (by decide), r8]
  have shv : BitVec.ofNat 64 t + (wordAddress (workSlot 273) (16 + 8 * a) - 2166784#64 + 0xFFFFFFFFFFFFFFF0#64) <<<
      (2 : BitVec 6).toNat = BitVec.ofNat 64 (32 * a + t) := by rw [← W273]; exact shift_word a t ha ht
  rw [x5', x8', B0, B1, D0, D1, C0, C1, C2, vB, vD, shv, xor63_word _ (by omega)] at memB
  have g3 : ∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = s2.getReg reg := regsB
  -- segment S (signs)
  have pcS : s3.pc = BitVec.ofNat 64 (4096 + 4 * 3922) := by rw [pcB, pc2']; decide
  have g30 : ∀ reg, reg ≠ .x1 → reg ≠ .x5 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 →
      s3.getReg reg = s0.getReg reg := fun reg a b c d e f g => by rw [g3 reg a b c f g, g21 reg a d e f g]
  have p25 : s3.getReg .x25 = workSlot pd := by
    rw [g30 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r25]
  have p26 : s3.getReg .x26 = workSlot pe := by
    rw [g30 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r26]
  have p13 : s3.getReg .x13 = workSlot 274 := by
    rw [g30 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r13]
  have p27 : s3.getReg .x27 = workSlot pa := by
    rw [g30 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r27]
  have p28 : s3.getReg .x28 = workSlot pb := by
    rw [g30 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r28]
  have p10 : s3.getReg .x10 = workSlot 280 := by
    rw [g3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide), q10]
  have runS := run_mdS s3 pd hpd pe hpe pa hpa pb hpb pcS p25 p26 p13 p27 p28 p10
  obtain ⟨pcS', x7S, x8S, x9S, x15S, memS, regsS⟩ := mdSEnd_fields s3 (by rw [p10]; decide)
  set s4 := mdSEnd s3
  have m3away : ∀ (P : Nat), P < 288 → P ≠ 280 → ∀ k, k < 4096 → s3.getMem (workSlot P + BitVec.ofNat 64 k) =
      s0.getMem (workSlot P + BitVec.ofNat 64 k) := by
    intro P hP hP' k hk
    rw [memB, if_neg (lit_ne P hP hP' k 112 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 104 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 120 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 96 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 40 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 32 hk (by norm_num) _ (by decide)), mem2,
      if_neg (lit_ne P hP hP' k 72 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 64 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 56 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 48 hk (by norm_num) _ (by decide)), m1away P hP hP' k hk]
  have sgn : ∀ (P : Nat) (hP : P < 288) (h : P ≠ 280) (n : Bool) (L : List Nat), Stores s0 (workSlot P) n L →
      s3.getMem (workSlot P) = signWordOf n := by
    intro P hP h n L st
    have := m3away P hP h 0 (by norm_num)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [this]; exact stores_sign s0 _ n L st
  have y7 : s4.getReg .x7 = signWordOf (n1 ^^ n4) := by
    rw [x7S, p25, p27, sgn pd hpd d280 n1 L1 st1, sgn pa hpa a280 n4 L4 st4, signWord_xor]
  have y8 : s4.getReg .x8 = signWordOf (n3 ^^ n5) := by
    rw [x8S, p13, p28, sgn 274 (by norm_num) (by norm_num) n3 L3 st3, sgn pb hpb b280 n5 L5 st5, signWord_xor]
  have x9' : s4.getReg .x9 = workSlot pb := by rw [x9S, p28]
  have m136 : s4.getMem 2195592#64 = signWordOf (n5 ^^ n2) := by
    rw [memS, if_pos rfl, p28, p26, sgn pb hpb b280 n5 L5 st5, sgn pe hpe e280 n2 L2 st2, signWord_xor]
  have m128 : s4.getMem 2195584#64 = signWordOf (!(n3 ^^ n4)) := by
    rw [memS, if_neg (by decide), if_pos rfl, p13, p27, sgn 274 (by norm_num) (by norm_num) n3 L3 st3,
      sgn pa hpa a280 n4 L4 st4, signWord_xor, signWord_not]
  have stash : ∀ x : BitVec 64, x ≠ 2195592#64 → x ≠ 2195584#64 → s4.getMem x = s3.getMem x := by
    intro x h1 h2; rw [memS, if_neg h1, if_neg h2]
  have hB64 : VB % 2 ^ 64 = VB := Nat.mod_eq_of_lt ltB
  have hB0 : VB / 2 ^ 64 = 0 := Nat.div_eq_of_lt ltB
  have M0 : s4.getMem 2195456#64 = BitVec.ofNat 64 (Vd % 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]; rw [mem1]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M8 : s4.getMem 2195464#64 = BitVec.ofNat 64 (Vd / 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]; rw [mem1]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M16 : s4.getMem 2195472#64 = BitVec.ofNat 64 (Va % 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]; rw [mem1]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M24 : s4.getMem 2195480#64 = BitVec.ofNat 64 (Va / 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]; rw [mem1]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M32 : s4.getMem 2195488#64 = BitVec.ofNat 64 (VB % 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB, hB64]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M40 : s4.getMem 2195496#64 = BitVec.ofNat 64 (VB / 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB, hB0]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M48 : s4.getMem 2195504#64 = BitVec.ofNat 64 (Vb % 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M56 : s4.getMem 2195512#64 = BitVec.ofNat 64 (Vb / 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M64 : s4.getMem 2195520#64 = BitVec.ofNat 64 (Ve % 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M72 : s4.getMem 2195528#64 = BitVec.ofNat 64 (Ve / 2 ^ 64) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
    rw [mem2]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M96 : s4.getMem 2195552#64 = BitVec.ofNat 64 D := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M104 : s4.getMem 2195560#64 = BitVec.ofNat 64 (32 * a + t) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M112 : s4.getMem 2195568#64 = BitVec.ofNat 64 (63 - (32 * a + t)) := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
  have M120 : s4.getMem 2195576#64 = inv := by
    rw [stash _ (by decide) (by decide), memB]; simp only [BitVec.reduceEq, ↓reduceIte]
  have reg40 : ∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x15 → s4.getReg reg = s0.getReg reg := by
    intro reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h15
    rw [regsS reg h3 h4 h5 h6 h7 h8 h9 h15, g30 reg h1 h5 h8 h9 h10 h11 h12]
  have x10_4 : s4.getReg .x10 = workSlot 280 := by rw [regsS .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), p10]
  -- first call
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 3936) := by rw [pcS', pcS]; decide
  set s5 := execInstrBr s4 (.JAL .x1 32)
  have runJ1 : Runs Program.image s4 s5 1 1 :=
    Runs.ordinary (fetch_fast Program.image s4 3936 (.base (.JAL .x1 32)) (by decide) pc4 (by rfl)) (by rfl)
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 3944) := by rw [jal1_pc, pc4]; decide
  have x1_5 : s5.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3937) := by rw [jal1_x1, pc4]; decide
  have g5 : ∀ reg, reg ≠ .x1 → s5.getReg reg = s4.getReg reg := fun reg h => jal1_reg s4 _ reg h
  have mem5 : ∀ x, s5.getMem x = s4.getMem x := fun x => jal1_mem s4 _ x
  have hD64 : D < 2 ^ 64 := ltD
  have ltB' : VB < 2 ^ 128 := by omega
  have N1eq : sv (n1 ^^ n4) (Vd * Va) + sv (n3 ^^ n5) (VB * Vb) =
      signedLimbValue n1 L1 * signedLimbValue n4 L4 + signedLimbValue n3 L3 * signedLimbValue n5 L5 := by
    rw [sv_mul, sv_mul, sv_signed, sv_signed, sv_signed, sv_signed]
  obtain ⟨fin1, k1, c1, run1, c1le, c1short, out1⟩ := run_routine4 s5 0 Vd Va VB Vb (by norm_num) (n1 ^^ n4)
    (n3 ^^ n5) ltd lta ltB' ltb pb D (32 * a + t) hpb inv
    hDpos hD64 (by omega) hdvd hinv (by rw [N1eq]; exact div1) pc5
    (by rw [g5 _ (by decide), x9'])
    (by rw [g5 _ (by decide), x10_4]; decide)
    (by rw [g5 _ (by decide), x15S])
    (by rw [g5 _ (by decide), y7])
    (by rw [g5 _ (by decide), y8])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 0 = 2195456#64 by decide, mem5, M0])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 8 = 2195464#64 by decide, mem5, M8])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 16 = 2195472#64 by decide, mem5, M16])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 24 = 2195480#64 by decide, mem5, M24])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 32 = 2195488#64 by decide, mem5, M32])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 40 = 2195496#64 by decide, mem5, M40])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 48 = 2195504#64 by decide, mem5, M48])
    (by rw [show wordAddress (workSlot 280) (16 * 0) + signExtend12 56 = 2195512#64 by decide, mem5, M56])
    (by rw [show workSlot 280 + signExtend12 96 = 2195552#64 by decide, mem5, M96])
    (by rw [show workSlot 280 + signExtend12 104 = 2195560#64 by decide, mem5, M104])
    (by rw [show workSlot 280 + signExtend12 112 = 2195568#64 by decide, mem5, M112])
    (by rw [show workSlot 280 + signExtend12 120 = 2195576#64 by decide, mem5, M120])
  rw [N1eq] at c1short out1
  -- segment E
  have g1 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
      reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → fin1.getReg reg = s5.getReg reg := out1.regs
  have pcE : fin1.pc = BitVec.ofNat 64 (4096 + 4 * 3937) := by rw [out1.pc, x1_5]; decide
  have x10_f1 : fin1.getReg .x10 = workSlot 280 := by
    rw [g1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g5 _ (by decide), x10_4]
  have runE := run_mdE fin1 pcE x10_f1
  obtain ⟨pcE', x7E, x8E, x10E, x9E, x15E, memE, regsE⟩ := mdEEnd_fields fin1 (by rw [x10_f1]; decide)
  set s6 := mdEEnd fin1
  have f1mem : ∀ (k : Nat) (x : BitVec 64), k < 4096 → wordAddress (workSlot 280) k = x → ¬ TempWord x →
      fin1.getMem x = s4.getMem x := by
    intro k x hk hx ht; rw [out1.mem _ (w280_away pb hpb b280 k hk x hx) ht, mem5]
  have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 3942) := by rw [pcE', pcE]; decide
  set s7 := execInstrBr s6 (.JAL .x1 8)
  have runJ2 : Runs Program.image s6 s7 1 1 :=
    Runs.ordinary (fetch_fast Program.image s6 3942 (.base (.JAL .x1 8)) (by decide) pc6 (by rfl)) (by rfl)
  have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 3944) := by rw [jal1_pc, pc6]; decide
  have x1_7 : s7.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3943) := by rw [jal1_x1, pc6]; decide
  have g7 : ∀ reg, reg ≠ .x1 → s7.getReg reg = s6.getReg reg := fun reg h => jal1_reg s6 _ reg h
  have mem7 : ∀ x, s7.getMem x = fin1.getMem x := fun x => by rw [jal1_mem, memE]
  have N2eq : sv (!(n3 ^^ n4)) (Va * VB) + sv (n5 ^^ n2) (Vb * Ve) =
      signedLimbValue n2 L2 * signedLimbValue n5 L5 - signedLimbValue n3 L3 * signedLimbValue n4 L4 := by
    rw [sv_not, Bool.xor_comm n3 n4, sv_mul, sv_mul, sv_signed, sv_signed, sv_signed, sv_signed]; ring
  have x7_7 : s7.getReg .x7 = signWordOf (!(n3 ^^ n4)) := by
    rw [g7 _ (by decide), x7E, f1mem 128 _ (by norm_num) (by decide) (by unfold TempWord; decide), m128]
  have x8_7 : s7.getReg .x8 = signWordOf (n5 ^^ n2) := by
    rw [g7 _ (by decide), x8E, f1mem 136 _ (by norm_num) (by decide) (by unfold TempWord; decide), m136]
  have rd : ∀ (k : Nat) (x : BitVec 64) (v : BitVec 64), k < 4096 → wordAddress (workSlot 280) k = x →
      ¬ TempWord x → s4.getMem x = v → s7.getMem x = v := by
    intro k x v hk hx ht hv; rw [mem7, f1mem k x hk hx ht, hv]
  obtain ⟨fin2, k2, c2, run2, c2le, c2short, out2⟩ := run_routine4 s7 1 Va VB Vb Ve (by norm_num)
    (!(n3 ^^ n4)) (n5 ^^ n2) lta ltB' ltb lte pa D (32 * a + t) hpa inv
    hDpos hD64 (by omega) hdvd hinv (by rw [N2eq]; exact div2) pc7
    (by rw [g7 _ (by decide), x9E, g1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), g5 _ (by decide), reg40 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r27])
    (by rw [g7 _ (by decide), x10E]; decide)
    (by rw [g7 _ (by decide), x15E])
    x7_7 x8_7
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 0 = 2195472#64 by decide]
        exact rd 16 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M16)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 8 = 2195480#64 by decide]
        exact rd 24 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M24)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 16 = 2195488#64 by decide]
        exact rd 32 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M32)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 24 = 2195496#64 by decide]
        exact rd 40 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M40)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 32 = 2195504#64 by decide]
        exact rd 48 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M48)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 40 = 2195512#64 by decide]
        exact rd 56 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M56)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 48 = 2195520#64 by decide]
        exact rd 64 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M64)
    (by rw [show wordAddress (workSlot 280) (16 * 1) + signExtend12 56 = 2195528#64 by decide]
        exact rd 72 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M72)
    (by rw [show workSlot 280 + signExtend12 96 = 2195552#64 by decide]
        exact rd 96 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M96)
    (by rw [show workSlot 280 + signExtend12 104 = 2195560#64 by decide]
        exact rd 104 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M104)
    (by rw [show workSlot 280 + signExtend12 112 = 2195568#64 by decide]
        exact rd 112 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M112)
    (by rw [show workSlot 280 + signExtend12 120 = 2195576#64 by decide]
        exact rd 120 _ _ (by norm_num) (by decide) (by unfold TempWord; decide) M120)
  rw [N2eq] at c2short out2
  -- return jump
  have pcF : fin2.pc = BitVec.ofNat 64 (4096 + 4 * 3943) := by rw [out2.pc, x1_7]; decide
  set fin := execInstrBr fin2 (.JAL .x0 (BitVec.ofInt 21 (-13848)))
  have runF : Runs Program.image fin2 fin 1 1 := AddSubWide.run_jal fin2 3943 _ pcF (by decide) rfl
  have pcFin : fin.pc = BitVec.ofNat 64 (4096 + 4 * 481) := by rw [AddSubWide.jal_pc, pcF]; decide
  have away4 : ∀ x, (∀ off < 4096, x ≠ wordAddress (workSlot 280) off) → s4.getMem x = s0.getMem x := by
    intro x h
    have hn : ∀ k, k < 4096 → ∀ y : BitVec 64, wordAddress (workSlot 280) k = y → x ≠ y :=
      fun k hk y hy e => h k hk (e.trans hy.symm)
    rw [stash x (hn 136 (by norm_num) _ (by decide)) (hn 128 (by norm_num) _ (by decide)), memB,
      if_neg (hn 112 (by norm_num) _ (by decide)), if_neg (hn 104 (by norm_num) _ (by decide)),
      if_neg (hn 120 (by norm_num) _ (by decide)), if_neg (hn 96 (by norm_num) _ (by decide)),
      if_neg (hn 40 (by norm_num) _ (by decide)), if_neg (hn 32 (by norm_num) _ (by decide)),
      m20 x (hn 72 (by norm_num) _ (by decide)) (hn 64 (by norm_num) _ (by decide))
        (hn 56 (by norm_num) _ (by decide)) (hn 48 (by norm_num) _ (by decide))
        (hn 24 (by norm_num) _ (by decide)) (hn 16 (by norm_num) _ (by decide))
        (hn 8 (by norm_num) _ (by decide)) (hn 0 (by norm_num) _ (by decide))]
  have runAll := (((((((((runL1.thenDo runL2).thenDo runB).thenDo runS).thenDo runJ1).thenDo run1).thenDo runE).thenDo
    runJ2).thenDo run2).thenDo runF)
  refine ⟨fin, _, _, runAll, by omega, fun h => by have := c1short h.1; have := c2short h.2; omega, pcFin, ?_, ?_,
    ?_, ?_⟩
  · intro reg h
    obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := main_ne reg h
    rw [AddSubWide.jal_regs, out2.regs reg h3 h4 h5 h6 h7 h8 h11 h12 h13 h14 h15, g7 reg h1,
      regsE reg h7 h8 h9 h10 h15, g1 reg h3 h4 h5 h6 h7 h8 h11 h12 h13 h14 h15, g5 reg h1,
      reg40 reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h15]
  · refine out1.stored.frame (fun off ho => ?_)
    rw [AddSubWide.jal_mem, out2.mem _ (away_slot pb pa hpb hpa (Ne.symm hab) off ho)
      (tw_away _ (fun o2 h2 => away_slot pb 280 hpb (by norm_num) b280 off ho o2 h2)), mem7]
  · exact out2.stored.frame (fun off ho => AddSubWide.jal_mem fin2 _ _)
  · intro x a280' apb apa
    rw [AddSubWide.jal_mem, out2.mem _ apa (tw_away x a280'), mem7, out1.mem _ apb (tw_away x a280'), mem5,
      away4 x a280']

end HermiteSVP.RiscvCandidate.Fz
