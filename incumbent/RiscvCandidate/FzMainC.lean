import RiscvCandidate.FzMainB
import RiscvCandidate.SwapFast
import RiscvCandidate.AddSubWideCode

/-!
Fused later-row path, main part C: from the dispatch fall-through (word 3585) to the return at 481.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem jal1_reg (s : State) (off : BitVec 21) (r : Reg) (h : r ≠ .x1) :
    (execInstrBr s (.JAL .x1 off)).getReg r = s.getReg r := by
  cases r <;> simp_all [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
theorem jal1_x1 (s : State) (off : BitVec 21) :
    (execInstrBr s (.JAL .x1 off)).getReg .x1 = s.pc + 4 := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
theorem jal1_pc (s : State) (off : BitVec 21) :
    (execInstrBr s (.JAL .x1 off)).pc = s.pc + signExtend21 off := by
  simp [execInstrBr, MachineState.setPC, MachineState.setReg]
theorem jal1_mem (s : State) (off : BitVec 21) (a : BitVec 64) :
    (execInstrBr s (.JAL .x1 off)).getMem a = s.getMem a := rfl

theorem main_ne (reg : Reg) (h : MainRegister reg) :
    reg ≠ .x1 ∧ reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧
      reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
  unfold MainRegister at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide

theorem away_slot (S T : Nat) (hS : S < 288) (hT : T < 288) (h : S ≠ T) (p : Nat) (hp : p < 4096) :
    ∀ off < 4096, wordAddress (workSlot S) p ≠ wordAddress (workSlot T) off :=
  fun off ho => SwapFast.slot_word_ne S T p off hS hT hp ho (Or.inl h)

set_option maxRecDepth 100000 in
theorem run_fastCore (s0 : State) (pd pe pa pb : Nat) (hpd : pd < 288) (hpe : pe < 288) (hpa : pa < 288)
    (hpb : pb < 288) (hab : pa ≠ pb) (d280 : pd ≠ 280) (e280 : pe ≠ 280) (a280 : pa ≠ 280) (b280 : pb ≠ 280)
    (n1 n2 n3 n4 n5 : Bool) (L1 L2 L3 L4 L5 L6 : List Nat)
    (pc : s0.pc = BitVec.ofNat 64 (4096 + 4 * 3585))
    (r25 : s0.getReg .x25 = workSlot pd) (r26 : s0.getReg .x26 = workSlot pe) (r13 : s0.getReg .x13 = workSlot 274)
    (r27 : s0.getReg .x27 = workSlot pa) (r28 : s0.getReg .x28 = workSlot pb) (r14 : s0.getReg .x14 = workSlot 273)
    (r3 : s0.getReg .x3 = BitVec.ofNat 64 L1.length) (r4 : s0.getReg .x4 = BitVec.ofNat 64 L2.length)
    (r5 : s0.getReg .x5 = BitVec.ofNat 64 L3.length) (r6 : s0.getReg .x6 = BitVec.ofNat 64 L4.length)
    (r7 : s0.getReg .x7 = BitVec.ofNat 64 L5.length) (r8 : s0.getReg .x8 = BitVec.ofNat 64 L6.length)
    (st1 : Stores s0 (workSlot pd) n1 L1) (st2 : Stores s0 (workSlot pe) n2 L2) (st3 : Stores s0 (workSlot 274) n3 L3)
    (st4 : Stores s0 (workSlot pa) n4 L4) (st5 : Stores s0 (workSlot pb) n5 L5) (st6 : Stores s0 (workSlot 273) false L6)
    (l1 : L1.length ≤ 2) (l2 : L2.length ≤ 2) (l3 : L3.length ≤ 2) (l4 : L4.length ≤ 2) (l5 : L5.length ≤ 2)
    (l6 : L6.length ≤ 2) (l6' : 1 ≤ L6.length) (hDpos : 0 < limbValue L6)
    (pdig : ExactDiv.PreparedDigits s0 273 L6)
    (div1 : (limbValue L6 : Int) ∣ signedLimbValue n1 L1 * signedLimbValue n4 L4 +
      signedLimbValue n3 L3 * signedLimbValue n5 L5)
    (div2 : (limbValue L6 : Int) ∣ signedLimbValue n2 L2 * signedLimbValue n5 L5 -
      signedLimbValue n3 L3 * signedLimbValue n4 L4) :
    ∃ fin steps cycles, Runs Program.image s0 fin steps cycles ∧ cycles ≤ 304 ∧
      ((((signedLimbValue n1 L1 * signedLimbValue n4 L4 + signedLimbValue n3 L3 * signedLimbValue n5 L5) /
          (limbValue L6 : Int)).natAbs < 2 ^ 64 ∧
        ((signedLimbValue n2 L2 * signedLimbValue n5 L5 - signedLimbValue n3 L3 * signedLimbValue n4 L4) /
          (limbValue L6 : Int)).natAbs < 2 ^ 64) → cycles ≤ 220) ∧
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
  obtain ⟨v1, lt1⟩ := mload_value s0 _ n1 L1 st1 l1
  obtain ⟨v2, lt2⟩ := mload_value s0 _ n2 L2 st2 l2
  obtain ⟨v3, lt3⟩ := mload_value s0 _ n3 L3 st3 l3
  obtain ⟨v4, lt4⟩ := mload_value s0 _ n4 L4 st4 l4
  obtain ⟨v5, lt5⟩ := mload_value s0 _ n5 L5 st5 l5
  obtain ⟨v6, lt6⟩ := dload_value s0 _ false L6 st6 l6' l6
  obtain ⟨a, t, ha, ht, _, cT, cA, hdvd, hinv⟩ := prep_small s0 L6 st6 pdig l6
  set D := limbValue L6
  set inv := s0.getMem ExactDiv.inv64Addr
  -- segment A
  have runA := run_fzA s0 pd hpd pe hpe pc r25 r26 r13
  obtain ⟨pcA, x10A, x9A, x15A, x3A, x4A, x5A, memA, regsA⟩ := fzAEnd_fields s0
  set s1 := fzAEnd s0
  have x3' : s1.getReg .x3 = BitVec.ofNat 64 (limbValue L1) := by rw [x3A, r3, r25]; exact v1
  have x4' : s1.getReg .x4 = BitVec.ofNat 64 (limbValue L2) := by rw [x4A, r4, r26]; exact v2
  have x5' : s1.getReg .x5 = BitVec.ofNat 64 (limbValue L3) := by rw [x5A, r5, r13]; exact v3
  have rA : ∀ reg, MainRegister reg → s1.getReg reg = s0.getReg reg := by
    intro reg h; obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := main_ne reg h
    exact regsA reg h1 h3 h4 h5 h9 h10 h11 h12 h15
  -- segment B
  have pcB : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3618) := by rw [pcA, pc]; decide
  have runB := run_fzB s1 pa hpa pb hpb pcB
    (by rw [regsA .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r27])
    (by rw [regsA .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r28])
    (by rw [regsA .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r14])
  obtain ⟨pcB', x6B, x7B, x8B, memB, regsB⟩ := fzBEnd_fields s1
  set s2 := fzBEnd s1
  have rA' : ∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 →
      reg ≠ .x12 → reg ≠ .x15 → s1.getReg reg = s0.getReg reg := regsA
  have x6' : s2.getReg .x6 = BitVec.ofNat 64 (limbValue L4) := by
    rw [x6B, rA' .x6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r6, rA' .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r27, memA, memA]; exact v4
  have x7' : s2.getReg .x7 = BitVec.ofNat 64 (limbValue L5) := by
    rw [x7B, rA' .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r7, rA' .x28 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r28, memA, memA]; exact v5
  have x8' : s2.getReg .x8 = BitVec.ofNat 64 D := by
    rw [x8B, rA' .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), r8, rA' .x14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r14, memA, memA]; exact v6
  have g2 : ∀ reg, reg ≠ .x1 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
      s2.getReg reg = s1.getReg reg := regsB
  -- segment C (stash)
  have pcC : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3645) := by rw [pcB', pcB]; decide
  have x10_2 : s2.getReg .x10 = workSlot 280 := by
    rw [g2 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10A]
  have x9_2 : s2.getReg .x9 = workSlot 282 := by
    rw [g2 .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x9A]
  have x14_2 : s2.getReg .x14 = workSlot 273 := by
    rw [g2 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      rA' .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), r14]
  have runC := run_fzC s2 pcC x10_2 x9_2
  obtain ⟨pcC', memC, regsC⟩ := fzCEnd_fields s2 x9_2 x10_2 x14_2
  set s3 := fzCEnd s2
  have mem20 : ∀ a, s2.getMem a = s0.getMem a := fun a => by rw [memB, memA]
  have sh72 : s2.getMem (ExactDiv.cAddr 4088) + (s2.getMem (ExactDiv.cAddr 4080) - workSlot 273 +
      0xFFFFFFFFFFFFFFF0#64) <<< (2 : BitVec 6).toNat = BitVec.ofNat 64 (32 * a + t) := by
    rw [mem20, mem20, cT, cA]; exact shift_word a t ha ht
  have away3 : ∀ x, (∀ off < 4096, x ≠ wordAddress (workSlot 280) off) → s3.getMem x = s0.getMem x := by
    intro x h
    rw [memC, if_neg (h 80 (by norm_num)), if_neg (h 72 (by norm_num)), if_neg (h 88 (by norm_num)),
      if_neg (h 64 (by norm_num)), if_neg (h 32 (by norm_num)), if_neg (h 24 (by norm_num)),
      if_neg (h 16 (by norm_num)), if_neg (h 8 (by norm_num)), if_neg (h 0 (by norm_num)), mem20]
  have g3 : ∀ reg, reg ≠ .x1 → reg ≠ .x11 → reg ≠ .x12 → s3.getReg reg = s2.getReg reg := regsC
  -- segment S (signs)
  have pcS : s3.pc = BitVec.ofNat 64 (4096 + 4 * 3662) := by rw [pcC', pcC]; decide
  have reg30 : ∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x15 → s3.getReg reg = s0.getReg reg := by
    intro reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h15
    rw [g3 reg h1 h11 h12, g2 reg h1 h6 h7 h8 h11 h12, rA' reg h1 h3 h4 h5 h9 h10 h11 h12 h15]
  have q25 : s3.getReg .x25 = workSlot pd := by
    rw [reg30 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r25]
  have q26 : s3.getReg .x26 = workSlot pe := by
    rw [reg30 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r26]
  have q13 : s3.getReg .x13 = workSlot 274 := by
    rw [reg30 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r13]
  have q27 : s3.getReg .x27 = workSlot pa := by
    rw [reg30 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r27]
  have q28 : s3.getReg .x28 = workSlot pb := by
    rw [reg30 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r28]
  have q10 : s3.getReg .x10 = workSlot 280 := by rw [g3 .x10 (by decide) (by decide) (by decide), x10_2]
  have runS := run_fzS s3 pd hpd pe hpe pa hpa pb hpb pcS q25 q26 q13 q27 q28 q10
  obtain ⟨pcS', x7S, x8S, x9S, memS, regsS⟩ := fzSEnd_fields s3
  set s4 := fzSEnd s3
  have sgn : ∀ (P : Nat) (hP : P < 288) (h : P ≠ 280) (n : Bool) (L : List Nat), Stores s0 (workSlot P) n L →
      s3.getMem (workSlot P) = signWordOf n := by
    intro P hP h n L st
    have aw : ∀ off < 4096, workSlot P ≠ wordAddress (workSlot 280) off := by
      intro off ho; rw [← ExactDiv.wordAddress_zero (workSlot P)]
      exact away_slot P 280 hP (by norm_num) h 0 (by norm_num) off ho
    rw [away3 _ aw]
    exact stores_sign s0 _ n L st
  have y7 : s4.getReg .x7 = signWordOf (n1 ^^ n4) := by
    rw [x7S, q25, q27, sgn pd hpd d280 n1 L1 st1, sgn pa hpa a280 n4 L4 st4, signWord_xor]
  have y8 : s4.getReg .x8 = signWordOf (n3 ^^ n5) := by
    rw [x8S, q13, q28, sgn 274 (by norm_num) (by norm_num) n3 L3 st3, sgn pb hpb b280 n5 L5 st5, signWord_xor]
  have x9' : s4.getReg .x9 = workSlot pb := by rw [x9S, q28]
  have m48 : s4.getMem 2195504#64 = signWordOf (n5 ^^ n2) := by
    rw [memS, q10, W280, if_pos (by decide), q28, q26, sgn pb hpb b280 n5 L5 st5, sgn pe hpe e280 n2 L2 st2,
      signWord_xor]
  have m40 : s4.getMem 2195496#64 = signWordOf (!(n3 ^^ n4)) := by
    rw [memS, q10, W280, if_neg (by decide), if_pos (by decide), q13, q27, sgn 274 (by norm_num) (by norm_num) n3 L3 st3,
      sgn pa hpa a280 n4 L4 st4, signWord_xor, signWord_not]
  have stash : ∀ x : BitVec 64, x ≠ 2195504#64 → x ≠ 2195496#64 → s4.getMem x = s3.getMem x := by
    intro x h1 h2; rw [memS, q10, W280, if_neg (by simpa using h1), if_neg (by simpa using h2)]
  have m0 : s4.getMem 2195456#64 = BitVec.ofNat 64 (limbValue L1) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0,
      BitVec.reduceEq, ↓reduceIte]
    rw [g2 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x3']
  have m8 : s4.getMem 2195464#64 = BitVec.ofNat 64 (limbValue L4) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    exact x6'
  have m16 : s4.getMem 2195472#64 = BitVec.ofNat 64 (limbValue L3) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    rw [g2 .x5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x5']
  have m24 : s4.getMem 2195480#64 = BitVec.ofNat 64 (limbValue L5) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    exact x7'
  have m32 : s4.getMem 2195488#64 = BitVec.ofNat 64 (limbValue L2) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    rw [g2 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x4']
  have m64 : s4.getMem 2195520#64 = BitVec.ofNat 64 D := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    exact x8'
  have m72 : s4.getMem 2195528#64 = BitVec.ofNat 64 (32 * a + t) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    exact sh72
  have m80 : s4.getMem 2195536#64 = BitVec.ofNat 64 (63 - (32 * a + t)) := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    rw [sh72, xor63_word _ (by omega)]
  have m88 : s4.getMem 2195544#64 = inv := by
    rw [stash _ (by decide) (by decide), memC]; simp only [wa80, wa72, wa88, wa64, wa32, wa24, wa16, wa8, wa0, BitVec.reduceEq, ↓reduceIte]
    exact mem20 _
  have reg40 : ∀ reg, reg ≠ .x1 → reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 →
      reg ≠ .x9 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x15 → s4.getReg reg = s0.getReg reg := by
    intro reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h15
    rw [regsS reg h3 h4 h5 h6 h7 h8 h9, reg30 reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h15]
  have x10_4 : s4.getReg .x10 = workSlot 280 := by
    rw [regsS .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), q10]
  have x15_4 : s4.getReg .x15 = workSlot 280 := by
    rw [regsS .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      g3 .x15 (by decide) (by decide) (by decide), g2 .x15 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x15A]
  -- first call
  have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 3675) := by rw [pcS', pcS]; decide
  set s5 := execInstrBr s4 (.JAL .x1 52)
  have runJ1 : Runs Program.image s4 s5 1 1 :=
    Runs.ordinary (fetch_fast Program.image s4 3675 (.base (.JAL .x1 52)) (by decide) pc4 (by rfl)) (by rfl)
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 3688) := by rw [jal1_pc, pc4]; decide
  have x1_5 : s5.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3676) := by rw [jal1_x1, pc4]; decide
  have g5 : ∀ reg, reg ≠ .x1 → s5.getReg reg = s4.getReg reg := fun reg h => jal1_reg s4 _ reg h
  have mem5 : ∀ x, s5.getMem x = s4.getMem x := fun x => jal1_mem s4 _ x
  have hD64 : D < 2 ^ 64 := lt6
  have N1eq : sv (n1 ^^ n4) (limbValue L1 * limbValue L4) + sv (n3 ^^ n5) (limbValue L3 * limbValue L5) =
      signedLimbValue n1 L1 * signedLimbValue n4 L4 + signedLimbValue n3 L3 * signedLimbValue n5 L5 := by
    rw [sv_mul, sv_mul, sv_signed, sv_signed, sv_signed, sv_signed]
  obtain ⟨fin1, k1, c1, run1, c1le, c1short, out1⟩ := run_routine s5 0 (limbValue L1) (limbValue L4)
    (limbValue L3) (limbValue L5) (by norm_num) (n1 ^^ n4) (n3 ^^ n5) lt1 lt4 lt3 lt5 pb D (32 * a + t) hpb inv
    hDpos hD64 (by omega) hdvd hinv (by rw [N1eq]; exact div1) pc5
    (by rw [g5 _ (by decide), x9'])
    (by rw [g5 _ (by decide), x10_4]; decide)
    (by rw [g5 _ (by decide), x15_4])
    (by rw [g5 _ (by decide), y7])
    (by rw [g5 _ (by decide), y8])
    (by rw [show wordAddress (workSlot 280) (8 * 0) + signExtend12 0 = 2195456#64 by decide, mem5, m0])
    (by rw [show wordAddress (workSlot 280) (8 * 0) + signExtend12 8 = 2195464#64 by decide, mem5, m8])
    (by rw [show wordAddress (workSlot 280) (8 * 0) + signExtend12 16 = 2195472#64 by decide, mem5, m16])
    (by rw [show wordAddress (workSlot 280) (8 * 0) + signExtend12 24 = 2195480#64 by decide, mem5, m24])
    (by rw [show workSlot 280 + signExtend12 64 = 2195520#64 by decide, mem5, m64])
    (by rw [show workSlot 280 + signExtend12 72 = 2195528#64 by decide, mem5, m72])
    (by rw [show workSlot 280 + signExtend12 80 = 2195536#64 by decide, mem5, m80])
    (by rw [show workSlot 280 + signExtend12 88 = 2195544#64 by decide, mem5, m88])
  rw [N1eq] at c1short out1
  -- segment E
  have g1 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → fin1.getReg reg = s5.getReg reg := out1.regs
  have pcE : fin1.pc = BitVec.ofNat 64 (4096 + 4 * 3676) := by rw [out1.pc, x1_5]; decide
  have x10_f1 : fin1.getReg .x10 = workSlot 280 := by
    rw [g1 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), g5 _ (by decide), x10_4]
  have runE := run_fzE fin1 pcE x10_f1
  obtain ⟨pcE', x7E, x8E, x10E, x9E, x15E, memE, regsE⟩ := fzEEnd_fields fin1
  set s6 := fzEEnd fin1
  have awpb : ∀ k, k < 4096 → ∀ off < 4096, wordAddress (workSlot 280) k ≠ wordAddress (workSlot pb) off :=
    fun k hk => away_slot 280 pb (by norm_num) hpb (Ne.symm b280) k hk
  have f1mem : ∀ (k : Nat) (x : BitVec 64), k < 4096 → wordAddress (workSlot 280) k = x →
      fin1.getMem x = s4.getMem x := by
    intro k x hk hx; rw [← hx, out1.mem _ (awpb k hk), mem5]
  have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 3681) := by rw [pcE', pcE]; decide
  set s7 := execInstrBr s6 (.JAL .x1 28)
  have runJ2 : Runs Program.image s6 s7 1 1 :=
    Runs.ordinary (fetch_fast Program.image s6 3681 (.base (.JAL .x1 28)) (by decide) pc6 (by rfl)) (by rfl)
  have pc7 : s7.pc = BitVec.ofNat 64 (4096 + 4 * 3688) := by rw [jal1_pc, pc6]; decide
  have x1_7 : s7.getReg .x1 = BitVec.ofNat 64 (4096 + 4 * 3682) := by rw [jal1_x1, pc6]; decide
  have g7 : ∀ reg, reg ≠ .x1 → s7.getReg reg = s6.getReg reg := fun reg h => jal1_reg s6 _ reg h
  have mem7 : ∀ x, s7.getMem x = fin1.getMem x := fun x => by rw [jal1_mem, memE]
  have N2eq : sv (!(n3 ^^ n4)) (limbValue L4 * limbValue L3) + sv (n5 ^^ n2) (limbValue L5 * limbValue L2) =
      signedLimbValue n2 L2 * signedLimbValue n5 L5 - signedLimbValue n3 L3 * signedLimbValue n4 L4 := by
    rw [sv_not, Bool.xor_comm n3 n4, sv_mul, sv_mul, sv_signed, sv_signed, sv_signed, sv_signed]; ring
  have x7_7 : s7.getReg .x7 = signWordOf (!(n3 ^^ n4)) := by
    rw [g7 _ (by decide), x7E, x10_f1, show workSlot 280 + 40#64 = 2195496#64 by decide,
      f1mem 40 _ (by norm_num) (by decide), m40]
  have x8_7 : s7.getReg .x8 = signWordOf (n5 ^^ n2) := by
    rw [g7 _ (by decide), x8E, x10_f1, show workSlot 280 + 48#64 = 2195504#64 by decide,
      f1mem 48 _ (by norm_num) (by decide), m48]
  have rd : ∀ (k : Nat) (x : BitVec 64) (v : BitVec 64), k < 4096 → wordAddress (workSlot 280) k = x →
      s4.getMem x = v → s7.getMem x = v := by
    intro k x v hk hx hv; rw [mem7, f1mem k x hk hx, hv]
  obtain ⟨fin2, k2, c2, run2, c2le, c2short, out2⟩ := run_routine s7 1 (limbValue L4) (limbValue L3)
    (limbValue L5) (limbValue L2) (by norm_num) (!(n3 ^^ n4)) (n5 ^^ n2) lt4 lt3 lt5 lt2 pa D (32 * a + t) hpa inv
    hDpos hD64 (by omega) hdvd hinv (by rw [N2eq]; exact div2) pc7
    (by rw [g7 _ (by decide), x9E, g1 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), g5 _ (by decide),
      reg40 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), r27])
    (by rw [g7 _ (by decide), x10E, x10_f1]; decide)
    (by rw [g7 _ (by decide), x15E])
    x7_7 x8_7
    (by rw [show wordAddress (workSlot 280) (8 * 1) + signExtend12 0 = 2195464#64 by decide]
        exact rd 8 _ _ (by norm_num) (by decide) m8)
    (by rw [show wordAddress (workSlot 280) (8 * 1) + signExtend12 8 = 2195472#64 by decide]
        exact rd 16 _ _ (by norm_num) (by decide) m16)
    (by rw [show wordAddress (workSlot 280) (8 * 1) + signExtend12 16 = 2195480#64 by decide]
        exact rd 24 _ _ (by norm_num) (by decide) m24)
    (by rw [show wordAddress (workSlot 280) (8 * 1) + signExtend12 24 = 2195488#64 by decide]
        exact rd 32 _ _ (by norm_num) (by decide) m32)
    (by rw [show workSlot 280 + signExtend12 64 = 2195520#64 by decide]; exact rd 64 _ _ (by norm_num) (by decide) m64)
    (by rw [show workSlot 280 + signExtend12 72 = 2195528#64 by decide]; exact rd 72 _ _ (by norm_num) (by decide) m72)
    (by rw [show workSlot 280 + signExtend12 80 = 2195536#64 by decide]; exact rd 80 _ _ (by norm_num) (by decide) m80)
    (by rw [show workSlot 280 + signExtend12 88 = 2195544#64 by decide]; exact rd 88 _ _ (by norm_num) (by decide) m88)
  rw [N2eq] at c2short out2
  -- return jump
  have pcF : fin2.pc = BitVec.ofNat 64 (4096 + 4 * 3682) := by rw [out2.pc, x1_7]; decide
  set fin := execInstrBr fin2 (.JAL .x0 (BitVec.ofInt 21 (-12804)))
  have runF : Runs Program.image fin2 fin 1 1 := AddSubWide.run_jal fin2 3682 _ pcF (by decide) rfl
  have pcFin : fin.pc = BitVec.ofNat 64 (4096 + 4 * 481) := by rw [AddSubWide.jal_pc, pcF]; decide
  have runAll := ((((((((runA.thenDo runB).thenDo runC).thenDo runS).thenDo runJ1).thenDo run1).thenDo runE).thenDo
    runJ2).thenDo run2).thenDo runF
  refine ⟨fin, _, _, runAll, by omega, fun h => by have := c1short h.1; have := c2short h.2; omega, pcFin, ?_, ?_,
    ?_, ?_⟩
  · intro reg h
    obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := main_ne reg h
    rw [AddSubWide.jal_regs, out2.regs reg h3 h4 h5 h6 h7 h11 h12 h13 h14 h15, g7 reg h1,
      regsE reg h7 h8 h9 h10 h15, g1 reg h3 h4 h5 h6 h7 h11 h12 h13 h14 h15, g5 reg h1,
      reg40 reg h1 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h15]
  · refine out1.stored.frame (fun off ho => ?_)
    rw [AddSubWide.jal_mem, out2.mem _ (away_slot pb pa hpb hpa (Ne.symm hab) off ho), mem7]
  · exact out2.stored.frame (fun off ho => AddSubWide.jal_mem fin2 _ _)
  · intro x a280' apb apa
    rw [AddSubWide.jal_mem, out2.mem _ apa, mem7, out1.mem _ apb, mem5, memS, if_neg, if_neg, away3 _ a280']
    · rw [q10, ← show wordAddress (workSlot 280) 40 = workSlot 280 + 40#64 from rfl]; exact a280' 40 (by norm_num)
    · rw [q10, ← show wordAddress (workSlot 280) 48 = workSlot 280 + 48#64 from rfl]; exact a280' 48 (by norm_num)

end HermiteSVP.RiscvCandidate.Fz
