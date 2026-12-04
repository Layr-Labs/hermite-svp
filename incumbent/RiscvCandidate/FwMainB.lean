import RiscvCandidate.FwMainA

/-!
Wide fused later-row path, main part B: operand loads into the stash (words 4747..4942), sign packs.
-/
namespace HermiteSVP.RiscvCandidate.Fw

open Fz Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

set_option maxRecDepth 200000 in
theorem wideLoads (s0 : State) (pd pe pa pb : Nat) (hpd : pd < 288) (hpe : pe < 288) (hpa : pa < 288)
    (hpb : pb < 288) (d280 : pd ≠ 280) (e280 : pe ≠ 280) (a280 : pa ≠ 280) (b280 : pb ≠ 280)
    (n1 n2 n3 n4 n5 : Bool) (L1 L2 L3 L4 L5 L6 : List Nat)
    (pc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 4747))
    (r25 : s0.getReg .x25 = workSlot pd) (r26 : s0.getReg .x26 = workSlot pe) (r13 : s0.getReg .x13 = workSlot 274)
    (r27 : s0.getReg .x27 = workSlot pa) (r28 : s0.getReg .x28 = workSlot pb) (r14 : s0.getReg .x14 = workSlot 273)
    (r3 : s0.getReg .x3 = BitVec.ofNat 64 L1.length) (r4 : s0.getReg .x4 = BitVec.ofNat 64 L2.length)
    (r5 : s0.getReg .x5 = BitVec.ofNat 64 L3.length) (r6 : s0.getReg .x6 = BitVec.ofNat 64 L4.length)
    (r7 : s0.getReg .x7 = BitVec.ofNat 64 L5.length) (r8 : s0.getReg .x8 = BitVec.ofNat 64 L6.length)
    (std : Stores s0 (workSlot pd) n1 L1) (ste : Stores s0 (workSlot pe) n2 L2) (stB : Stores s0 (workSlot 274) n3 L3)
    (sta : Stores s0 (workSlot pa) n4 L4) (stb : Stores s0 (workSlot pb) n5 L5) (stD : Stores s0 (workSlot 273) false L6)
    (l1 : L1.length ≤ 6) (l2 : L2.length ≤ 6) (l3 : L3.length ≤ 4) (l4 : L4.length ≤ 6) (l5 : L5.length ≤ 6)
    (l6 : L6.length ≤ 4) :
    ∃ s4, Runs Program.image s0 s4 196 196 ∧ s4.pc = BitVec.ofNat 64 (4096 + 4 * 4943) ∧
      w3v (s4.getMem 2195456#64) (s4.getMem 2195464#64) (s4.getMem 2195472#64) = limbValue L1 ∧
      w3v (s4.getMem 2195480#64) (s4.getMem 2195488#64) (s4.getMem 2195496#64) = limbValue L4 ∧
      w3v (s4.getMem 2195504#64) (s4.getMem 2195512#64) (s4.getMem 2195520#64) = limbValue L5 ∧
      w3v (s4.getMem 2195528#64) (s4.getMem 2195536#64) (s4.getMem 2195544#64) = limbValue L2 ∧
      w2v (s4.getMem 2195552#64) (s4.getMem 2195560#64) = limbValue L3 ∧
      s4.getMem 2195568#64 = BitVec.ofNat 64 (L6.getD 0 0 + L6.getD 1 0 * 2 ^ 32) ∧
      s4.getMem 2195576#64 = BitVec.ofNat 64 (L6.getD 2 0 + L6.getD 3 0 * 2 ^ 32) ∧
      s4.getMem 2195584#64 = 0#64 ∧
      (s4.getMem 2195760#64 &&& signExtend12 2 = if ((n1 ^^ n4) != (n3 ^^ n5)) then 2#64 else 0#64) ∧
      (s4.getMem 2195760#64 &&& signExtend12 1 = signWordOf (n1 ^^ n4)) ∧
      (s4.getMem 2195768#64 &&& signExtend12 2 = if ((n2 ^^ n5) != !(n3 ^^ n4)) then 2#64 else 0#64) ∧
      (s4.getMem 2195768#64 &&& signExtend12 1 = signWordOf (n2 ^^ n5)) ∧
      s4.getReg .x10 = 2195456#64 ∧
      (∀ a, (∀ k < 17, a ≠ BitVec.ofNat 64 (2195456 + 8 * k)) → a ≠ 2195760#64 → a ≠ 2195768#64 →
        s4.getMem a = s0.getMem a) ∧
      (∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x10 →
        reg ≠ .x11 → reg ≠ .x12 → s4.getReg reg = s0.getReg reg) := by
  -- L1: d and a
  have runL1 := run_w3L1 s0 pd hpd pa hpa pc r25 r27
  obtain ⟨pc1, -, x10_1, -, -, memL1, regs1⟩ := w3L1_fields s0 (workSlot pd) (workSlot pa) r25 r27
    (lit_ne pd hpd d280 32 0 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pd hpd d280 40 0 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pd hpd d280 48 8 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pd hpd d280 48 0 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pd hpd d280 56 8 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pd hpd d280 56 0 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 16 16 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 16 8 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 16 0 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 24 16 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 24 8 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 24 0 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 32 24 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 32 16 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 32 8 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 32 0 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 40 24 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 40 16 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 40 8 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 40 0 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 48 32 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 48 24 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 48 16 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 48 8 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 48 0 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 56 32 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 56 24 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 56 16 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pa hpa a280 56 8 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pa hpa a280 56 0 (by norm_num) (by norm_num) _ (by decide))

  set s1 := w3L1End s0
  have g1 : ∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s1.getReg reg = s0.getReg reg := regs1
  have aways1 : ∀ (P : Nat), P < 288 → P ≠ 280 → ∀ k, k < 4096 → s1.getMem (workSlot P + BitVec.ofNat 64 k) =
      s0.getMem (workSlot P + BitVec.ofNat 64 k) := by
    intro P hP hP' k hk
    rw [memL1, if_neg (lit_ne P hP hP' k 40 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 32 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 24 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 16 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 8 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 0 hk (by norm_num) _ (by decide))]
  have pc1' : s1.pc = BitVec.ofNat 64 (4096 + 4 * 4814) := by rw [pc1, pc]; decide
  have x10l : s1.getReg .x10 = 2195456#64 := x10_1
  have q28 : s1.getReg .x28 = workSlot pb := by rw [g1 .x28 (by decide) (by decide) (by decide) (by decide), r28]
  have q26 : s1.getReg .x26 = workSlot pe := by rw [g1 .x26 (by decide) (by decide) (by decide) (by decide), r26]
  have x7_s1 : s1.getReg .x7 = s0.getReg .x7 := g1 .x7 (by decide) (by decide) (by decide) (by decide)
  have x4_s1 : s1.getReg .x4 = s0.getReg .x4 := g1 .x4 (by decide) (by decide) (by decide) (by decide)
  -- L2: b and e
  have runL2 := run_w3L2 s1 pb hpb pe hpe pc1' q28 q26 (by rw [x10l, ST_lit])
  obtain ⟨pc2, -, -, -, memL2, regs2⟩ := w3L2_fields s1 (workSlot pb) (workSlot pe) q28 q26 x10l
    (lit_ne pb hpb b280 32 48 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pb hpb b280 40 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pb hpb b280 48 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pb hpb b280 48 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pb hpb b280 56 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pb hpb b280 56 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 16 64 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 16 56 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 16 48 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 24 64 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 24 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 24 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 32 72 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 32 64 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 32 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 32 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 40 72 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 40 64 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 40 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 40 48 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 48 80 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 48 72 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 48 64 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 48 56 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 48 48 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 56 80 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 56 72 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 56 64 (by norm_num) (by norm_num) _ (by decide))
    (lit_ne pe hpe e280 56 56 (by norm_num) (by norm_num) _ (by decide)) (lit_ne pe hpe e280 56 48 (by norm_num) (by norm_num) _ (by decide))

  set s2 := w3L2End s1
  have g2 : ∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → s2.getReg reg = s1.getReg reg := regs2
  have aways2 : ∀ (P : Nat), P < 288 → P ≠ 280 → ∀ k, k < 4096 → s2.getMem (workSlot P + BitVec.ofNat 64 k) =
      s0.getMem (workSlot P + BitVec.ofNat 64 k) := by
    intro P hP hP' k hk
    rw [memL2, if_neg (lit_ne P hP hP' k 88 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 80 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 72 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 64 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 56 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 48 hk (by norm_num) _ (by decide)),
      aways1 P hP hP' k hk]
  have pc2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 4880) := by rw [pc2, pc1']; decide
  have g21 : ∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s2.getReg reg = s0.getReg reg :=
    fun reg a b c d => by rw [g2 reg a c d, g1 reg a b c d]
  have q13 : s2.getReg .x13 = 2170880#64 := by rw [g21 .x13 (by decide) (by decide) (by decide) (by decide), r13]; decide
  have q14 : s2.getReg .x14 = 2166784#64 := by rw [g21 .x14 (by decide) (by decide) (by decide) (by decide), r14]; decide
  have q10 : s2.getReg .x10 = 2195456#64 := by rw [g2 .x10 (by decide) (by decide) (by decide), x10l]
  have x5_s2 : s2.getReg .x5 = s0.getReg .x5 := g21 .x5 (by decide) (by decide) (by decide) (by decide)
  have x8_s2 : s2.getReg .x8 = s0.getReg .x8 := g21 .x8 (by decide) (by decide) (by decide) (by decide)
  -- L3: B and the divisor
  have runL3 := run_w3L3 s2 pc2' (by rw [q13, W274]) (by rw [q14, W273]) (by rw [q10, ST_lit])
  obtain ⟨pc3, -, -, -, memL3, regs3⟩ := w3L3_fields s2 q13 q14 q10
  set s3 := w3L3End s2
  have g3 : ∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = s2.getReg reg := regs3
  have aways3 : ∀ (P : Nat), P < 288 → P ≠ 280 → ∀ k, k < 4096 → s3.getMem (workSlot P + BitVec.ofNat 64 k) =
      s0.getMem (workSlot P + BitVec.ofNat 64 k) := by
    intro P hP hP' k hk
    rw [memL3, if_neg (lit_ne P hP hP' k 120 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 112 hk (by norm_num) _ (by decide)),
      if_neg (lit_ne P hP hP' k 104 hk (by norm_num) _ (by decide)), if_neg (lit_ne P hP hP' k 96 hk (by norm_num) _ (by decide)),
      aways2 P hP hP' k hk]
  have pc3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4924) := by rw [pc3, pc2']; decide
  have g30 : ∀ reg, reg ≠ .x1 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = s0.getReg reg :=
    fun reg a b c d => by rw [g3 reg a c d, g21 reg a b c d]
  have p25 : s3.getReg .x25 = workSlot pd := by rw [g30 .x25 (by decide) (by decide) (by decide) (by decide), r25]
  have p26 : s3.getReg .x26 = workSlot pe := by rw [g30 .x26 (by decide) (by decide) (by decide) (by decide), r26]
  have p27 : s3.getReg .x27 = workSlot pa := by rw [g30 .x27 (by decide) (by decide) (by decide) (by decide), r27]
  have p28 : s3.getReg .x28 = workSlot pb := by rw [g30 .x28 (by decide) (by decide) (by decide) (by decide), r28]
  have p13 : s3.getReg .x13 = 2170880#64 := by rw [g3 .x13 (by decide) (by decide) (by decide), q13]
  have p10 : s3.getReg .x10 = 2195456#64 := by rw [g3 .x10 (by decide) (by decide) (by decide), q10]
  -- G: zero word and sign packs
  have runG := run_w3G s3 pd hpd pe hpe pa hpa pb hpb pc3' p25 p26 (by rw [p13, W274]) p27 p28 (by rw [p10, ST_lit])
  obtain ⟨pcG, -, -, -, -, -, -, -, -, memG, regsG⟩ := w3G_fields s3 (workSlot pd) (workSlot pe) (workSlot pa) (workSlot pb)
    p25 p26 p13 p27 p28 p10
    (lit_ne0 pd hpd d280 128 (by norm_num) _ (by decide)) (lit_ne0 pe hpe e280 128 (by norm_num) _ (by decide))
    (lit_ne0 pa hpa a280 128 (by norm_num) _ (by decide)) (lit_ne0 pb hpb b280 128 (by norm_num) _ (by decide))

  set s4 := w3GEnd s3
  have sgn : ∀ (P : Nat) (hP : P < 288) (h : P ≠ 280) (n : Bool) (L : List Nat), Stores s0 (workSlot P) n L →
      s3.getMem (workSlot P) = (if n then (1 : BitVec 64) else 0) := by
    intro P hP h n L st
    have := aways3 P hP h 0 (by norm_num)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    rw [this]; exact st.1
  have sB : s3.getMem 2170880#64 = (if n3 then (1 : BitVec 64) else 0) := by
    rw [← W274]; exact sgn 274 (by norm_num) (by norm_num) n3 L3 stB
  obtain ⟨pk1a, pk1b⟩ := pack1_bits n1 n4 n3 n5
  obtain ⟨pk2a, pk2b⟩ := pack2_bits n2 n5 n3 n4
  have P1 : s4.getMem 2195760#64 = (((if n1 then (1 : BitVec 64) else 0) ^^^ (if n4 then (1 : BitVec 64) else 0)) |||
      ((((if n3 then (1 : BitVec 64) else 0) ^^^ (if n5 then (1 : BitVec 64) else 0)) ^^^
        ((if n1 then (1 : BitVec 64) else 0) ^^^ (if n4 then (1 : BitVec 64) else 0))) <<< (1 : BitVec 6).toNat)) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [sgn pd hpd d280 n1 L1 std, sgn pa hpa a280 n4 L4 sta, sB, sgn pb hpb b280 n5 L5 stb]
  have P2 : s4.getMem 2195768#64 = (((if n2 then (1 : BitVec 64) else 0) ^^^ (if n5 then (1 : BitVec 64) else 0)) |||
      (((((if n3 then (1 : BitVec 64) else 0) ^^^ (if n4 then (1 : BitVec 64) else 0)) ^^^ signExtend12 1) ^^^
        ((if n2 then (1 : BitVec 64) else 0) ^^^ (if n5 then (1 : BitVec 64) else 0))) <<< (1 : BitVec 6).toNat)) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [sgn pe hpe e280 n2 L2 ste, sgn pb hpb b280 n5 L5 stb, sB, sgn pa hpa a280 n4 L4 sta]
  -- the stash words
  have x3_s0 : s0.getReg .x3 = BitVec.ofNat 64 L1.length := r3
  have x7_s1' : s1.getReg .x7 = BitVec.ofNat 64 L5.length := by rw [x7_s1, r7]
  have x4_s1' : s1.getReg .x4 = BitVec.ofNat 64 L2.length := by rw [x4_s1, r4]
  have x5_s2' : s2.getReg .x5 = BitVec.ofNat 64 L3.length := by rw [x5_s2, r5]
  have x8_s2' : s2.getReg .x8 = BitVec.ofNat 64 L6.length := by rw [x8_s2, r8]
  have M0 : s4.getMem 2195456#64 = BitVec.ofNat 64 (L1.getD 0 0 + L1.getD 1 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL1]; simp only [↓reduceIte, BitVec.reduceEq]
    exact mw0 s0 _ n1 L1 std _ r3 2 (by decide) _ _ rfl rfl
  have M8 : s4.getMem 2195464#64 = BitVec.ofNat 64 (L1.getD 2 0 + L1.getD 3 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL1]; simp only [↓reduceIte, BitVec.reduceEq]
    exact mw s0 _ n1 L1 std _ r3 1 (by norm_num) 3 4 (by decide) (by decide) _ _ rfl rfl
  have M16 : s4.getMem 2195472#64 = BitVec.ofNat 64 (L1.getD 4 0 + L1.getD 5 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL1]; simp only [↓reduceIte, BitVec.reduceEq]
    exact mw s0 _ n1 L1 std _ r3 2 (by norm_num) 5 6 (by decide) (by decide) _ _ rfl rfl
  have M24 : s4.getMem 2195480#64 = BitVec.ofNat 64 (L4.getD 0 0 + L4.getD 1 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL1]; simp only [↓reduceIte, BitVec.reduceEq]
    exact mw0 s0 _ n4 L4 sta _ r6 2 (by decide) _ _ rfl rfl
  have M32 : s4.getMem 2195488#64 = BitVec.ofNat 64 (L4.getD 2 0 + L4.getD 3 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL1]; simp only [↓reduceIte, BitVec.reduceEq]
    exact mw s0 _ n4 L4 sta _ r6 1 (by norm_num) 3 4 (by decide) (by decide) _ _ rfl rfl
  have M40 : s4.getMem 2195496#64 = BitVec.ofNat 64 (L4.getD 4 0 + L4.getD 5 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL1]; simp only [↓reduceIte, BitVec.reduceEq]
    exact mw s0 _ n4 L4 sta _ r6 2 (by norm_num) 5 6 (by decide) (by decide) _ _ rfl rfl
  have M48 : s4.getMem 2195504#64 = BitVec.ofNat 64 (L5.getD 0 0 + L5.getD 1 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [aways1 pb hpb b280 16 (by norm_num), aways1 pb hpb b280 24 (by norm_num), x7_s1]
    exact mw0 s0 _ n5 L5 stb _ r7 2 (by decide) _ _ rfl rfl
  have M56 : s4.getMem 2195512#64 = BitVec.ofNat 64 (L5.getD 2 0 + L5.getD 3 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [aways1 pb hpb b280 32 (by norm_num), aways1 pb hpb b280 40 (by norm_num), x7_s1]
    exact mw s0 _ n5 L5 stb _ r7 1 (by norm_num) 3 4 (by decide) (by decide) _ _ rfl rfl
  have M64 : s4.getMem 2195520#64 = BitVec.ofNat 64 (L5.getD 4 0 + L5.getD 5 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [aways1 pb hpb b280 48 (by norm_num), aways1 pb hpb b280 56 (by norm_num), x7_s1]
    exact mw s0 _ n5 L5 stb _ r7 2 (by norm_num) 5 6 (by decide) (by decide) _ _ rfl rfl
  have M72 : s4.getMem 2195528#64 = BitVec.ofNat 64 (L2.getD 0 0 + L2.getD 1 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [aways1 pe hpe e280 16 (by norm_num), aways1 pe hpe e280 24 (by norm_num), x4_s1]
    exact mw0 s0 _ n2 L2 ste _ r4 2 (by decide) _ _ rfl rfl
  have M80 : s4.getMem 2195536#64 = BitVec.ofNat 64 (L2.getD 2 0 + L2.getD 3 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [aways1 pe hpe e280 32 (by norm_num), aways1 pe hpe e280 40 (by norm_num), x4_s1]
    exact mw s0 _ n2 L2 ste _ r4 1 (by norm_num) 3 4 (by decide) (by decide) _ _ rfl rfl
  have M88 : s4.getMem 2195544#64 = BitVec.ofNat 64 (L2.getD 4 0 + L2.getD 5 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL2]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [aways1 pe hpe e280 48 (by norm_num), aways1 pe hpe e280 56 (by norm_num), x4_s1]
    exact mw s0 _ n2 L2 ste _ r4 2 (by norm_num) 5 6 (by decide) (by decide) _ _ rfl rfl
  have M96 : s4.getMem 2195552#64 = BitVec.ofNat 64 (L3.getD 0 0 + L3.getD 1 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [show (2170896#64 : BitVec 64) = workSlot 274 + 16#64 by decide, show (2170904#64 : BitVec 64) = workSlot 274 + 24#64 by decide]
    rw [aways2 274 (by norm_num) (by norm_num) 16 (by norm_num), aways2 274 (by norm_num) (by norm_num) 24 (by norm_num), x5_s2]
    exact mw0 s0 _ n3 L3 stB _ r5 2 (by decide) _ _ rfl rfl
  have M104 : s4.getMem 2195560#64 = BitVec.ofNat 64 (L3.getD 2 0 + L3.getD 3 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [show (2170912#64 : BitVec 64) = workSlot 274 + 32#64 by decide, show (2170920#64 : BitVec 64) = workSlot 274 + 40#64 by decide]
    rw [aways2 274 (by norm_num) (by norm_num) 32 (by norm_num), aways2 274 (by norm_num) (by norm_num) 40 (by norm_num), x5_s2]
    exact mw s0 _ n3 L3 stB _ r5 1 (by norm_num) 3 4 (by decide) (by decide) _ _ rfl rfl
  have M112 : s4.getMem 2195568#64 = BitVec.ofNat 64 (L6.getD 0 0 + L6.getD 1 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [show (2166800#64 : BitVec 64) = workSlot 273 + 16#64 by decide, show (2166808#64 : BitVec 64) = workSlot 273 + 24#64 by decide]
    rw [aways2 273 (by norm_num) (by norm_num) 16 (by norm_num), aways2 273 (by norm_num) (by norm_num) 24 (by norm_num), x8_s2]
    exact mw0 s0 _ false L6 stD _ r8 2 (by decide) _ _ rfl rfl
  have M120 : s4.getMem 2195576#64 = BitVec.ofNat 64 (L6.getD 2 0 + L6.getD 3 0 * 2 ^ 32) := by
    rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [memL3]; simp only [↓reduceIte, BitVec.reduceEq]
    rw [show (2166816#64 : BitVec 64) = workSlot 273 + 32#64 by decide, show (2166824#64 : BitVec 64) = workSlot 273 + 40#64 by decide]
    rw [aways2 273 (by norm_num) (by norm_num) 32 (by norm_num), aways2 273 (by norm_num) (by norm_num) 40 (by norm_num), x8_s2]
    exact mw s0 _ false L6 stD _ r8 1 (by norm_num) 3 4 (by decide) (by decide) _ _ rfl rfl

  refine ⟨s4, ((runL1.thenDo runL2).thenDo runL3).thenDo runG, ?_,
    w3v_of s0 _ n1 L1 std l1 _ _ _ M0 M8 M16, w3v_of s0 _ n4 L4 sta l4 _ _ _ M24 M32 M40,
    w3v_of s0 _ n5 L5 stb l5 _ _ _ M48 M56 M64, w3v_of s0 _ n2 L2 ste l2 _ _ _ M72 M80 M88,
    w2v_of s0 _ n3 L3 stB l3 _ _ M96 M104, M112, M120, ?_,
    by rw [P1]; exact pk1a, by rw [P1]; exact pk1b, by rw [P2]; exact pk2a, by rw [P2]; exact pk2b,
    by rw [regsG .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), p10], ?_, ?_⟩
  · rw [pcG, pc3']; decide
  · rw [memG]; simp only [↓reduceIte, BitVec.reduceEq]
  · intro a ha h760 h768
    rw [memG, if_neg h768, if_neg h760, if_neg (ha 16 (by norm_num)), memL3, if_neg (ha 15 (by norm_num)),
      if_neg (ha 14 (by norm_num)), if_neg (ha 13 (by norm_num)), if_neg (ha 12 (by norm_num)), memL2,
      if_neg (ha 11 (by norm_num)), if_neg (ha 10 (by norm_num)), if_neg (ha 9 (by norm_num)), if_neg (ha 8 (by norm_num)),
      if_neg (ha 7 (by norm_num)), if_neg (ha 6 (by norm_num)), memL1, if_neg (ha 5 (by norm_num)),
      if_neg (ha 4 (by norm_num)), if_neg (ha 3 (by norm_num)), if_neg (ha 2 (by norm_num)), if_neg (ha 1 (by norm_num)),
      if_neg (ha 0 (by norm_num))]
  · intro reg h1 h3 h4 h5 h6 h7 h8 h10 h11 h12
    rw [regsG reg h3 h4 h5 h6 h7 h8 h11 h12, g30 reg h1 h10 h11 h12]

end HermiteSVP.RiscvCandidate.Fw
