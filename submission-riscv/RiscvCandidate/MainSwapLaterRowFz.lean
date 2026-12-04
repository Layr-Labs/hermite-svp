import RiscvCandidate.MainSwapLaterRow
import RiscvCandidate.FzMainC
import RiscvCandidate.Fz2MainC

/-!
Later-row update entry (word 447): the fused two-limb path when every operand has at most two
limbs, otherwise the general product/division path at word 3683.
-/
namespace HermiteSVP.RiscvCandidate.MainSwapLater

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout MainExecution MulWide
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000 in
theorem fzP0_fields (s : State) :
    (Fz.fzP0End s).pc = s.pc + 8#64 ∧ (Fz.fzP0End s).getReg .x13 = workSlot 274 ∧
    (Fz.fzP0End s).getReg .x14 = workSlot 273 ∧ (∀ a, (Fz.fzP0End s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x13 → reg ≠ .x14 → (Fz.fzP0End s).getReg reg = s.getReg reg) := by
  simp only [Fz.fzP0End, Fz.fzP0Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte]
  refine ⟨by bv_omega, by decide, by decide, fun _ => by first | trivial | rfl, ?_⟩
  intro reg h13 h14
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h13, h14, ↓reduceIte]

theorem and6_ne_zero' (a b c d e f : Prop) [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    [Decidable e] [Decidable f] :
    ((if a then 1#64 else 0#64) &&& (if b then 1#64 else 0#64) &&& (if c then 1#64 else 0#64) &&&
      (if d then 1#64 else 0#64) &&& (if e then 1#64 else 0#64) &&& (if f then 1#64 else 0#64) ≠ 0#64) ↔
      (a ∧ b ∧ c ∧ d ∧ e ∧ f) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> by_cases he : e <;>
    by_cases hf : f <;> simp only [ha, hb, hc, hd, he, hf, if_true, if_false] <;> decide

theorem stores_mem {s t : State} {P : BitVec 64} {n : Bool} {L : List Nat}
    (h : ∀ a, t.getMem a = s.getMem a) (st : Stores s P n L) : Stores t P n L :=
  ExactDiv.stores_frame st (fun _ _ => h _)

theorem storesInt_mem {s t : State} {P : BitVec 64} {v : Int}
    (h : ∀ a, t.getMem a = s.getMem a) (st : StoresInt s P v) : StoresInt t P v :=
  st.frame (fun _ _ => h _)

theorem len_mid {s : State} {P : BitVec 64} {n : Bool} {L : List Nat} (st : Stores s P n L) (bits : Nat)
    (hb : bits < 128) (bound : (signedLimbValue n L).natAbs ≤ 2 ^ bits) : L.length < 5 := by
  have := LimbCapacity.stored_length_le s P n L 127 st
    (bound.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  omega

theorem len_small {s : State} {P : BitVec 64} {n : Bool} {L : List Nat} (st : Stores s P n L) (bits : Nat)
    (hb : bits < 64) (bound : (signedLimbValue n L).natAbs ≤ 2 ^ bits) : L.length < 3 := by
  have := LimbCapacity.stored_length_le s P n L 63 st
    (bound.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  omega

set_option maxRecDepth 100000 in
/-- One complete later-row formula update from word 447. -/
theorem run_row (state : State) (n k i : Nat) (previous next B a b den : Int) (denBits : Nat)
    (denBitsCap : denBits ≤ gramDetBits k)
    (positiveIndex : 0<k) (hk : k<8) (hi : i<8)
    (pc : state.pc=BitVec.ofNat 64 (4096+4*447))
    (control : MainSwapRows.Control state n k i) (ptr : Pointers state k i)
    (previousStored : StoresInt state (workSlot (192+(k-1))) previous)
    (nextStored : StoresInt state (workSlot (192+(k+1))) next)
    (BStored : StoresInt state (workSlot 274) B)
    (aStored : StoresInt state (workSlot (64+8*i+k)) a)
    (bStored : StoresInt state (workSlot (64+8*i+(k-1))) b)
    (denStored : StoresInt state (workSlot 273) den)
    (prepared : ExactDiv.Prepared state 273 den)
    (oneStored : StoresInt state (workSlot 282) 1)
    (pB nB : Nat) (pBcap : pB ≤ gramDetBits (k - 1)) (nBcap : nB ≤ gramDetBits (k + 1)) (pairCap : pB + nB ≤ 2*denBits+1)
    (previousBound : previous.natAbs ≤ 2 ^ pB) (nextBound : next.natAbs ≤ 2 ^ nB)
    (BBound : B.natAbs ≤ 2 ^ (denBits-1)) (aBound : a.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB k)
    (bBound : b.natAbs ≤ 2 ^ swapCoefficientBits k denBits pB nB (k- 1))
    (denBound : den.natAbs ≤ 2 ^ denBits) (positive : 0<den)
    (previousQuotientBound : ((previous*a+B*b)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB (k-1))
    (currentQuotientBound : ((next*b-B*a)/den).natAbs ≤ 2^swapCoefficientBits k denBits pB nB k)
    (previousDivisible : den ∣ previous*a+B*b) (currentDivisible : den ∣ next*b-B*a) :
    ∃ finish steps cycles,Runs Program.image state finish steps cycles ∧
      cycles + 5 ≤ swapLaterIterationBudget k denBits pB nB ∧
      finish.pc=BitVec.ofNat 64 (4096+4*481) ∧ MainSwapRows.Control finish n k i ∧ Pointers finish k i ∧
      StoresInt finish (workSlot (64+8*i+(k-1))) ((previous*a+B*b)/den) ∧
      StoresInt finish (workSlot (64+8*i+k)) ((next*b-B*a)/den) ∧
      WorkEffect state finish (rowWritten k i) := by
  -- jump to the dispatch
  set s1 := execInstrBr state (.JAL .x0 12472)
  have run1 : Runs Program.image state s1 1 1 := AddSubWide.run_jal state 447 _ pc (by decide) rfl
  have pc1 : s1.pc = BitVec.ofNat 64 (4096 + 4 * 3565) := by rw [AddSubWide.jal_pc, pc]; decide
  have run2 := Fz.run_fzP0 s1 pc1
  obtain ⟨pc2, x13_2, x14_2, mem2, regs2⟩ := fzP0_fields s1
  set s2 := Fz.fzP0End s1
  have rg2 : ∀ reg, reg ≠ .x13 → reg ≠ .x14 → s2.getReg reg = state.getReg reg := fun reg h13 h14 => by
    rw [regs2 reg h13 h14, AddSubWide.jal_regs]
  have mm2 : ∀ x, s2.getMem x = state.getMem x := fun x => by rw [mem2, AddSubWide.jal_mem]
  have pc2' : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3567) := by rw [pc2, pc1]; decide
  have p25 : s2.getReg .x25 = workSlot (192+(k-1)) := by rw [rg2 _ (by decide) (by decide), ptr.previous]
  have p26 : s2.getReg .x26 = workSlot (192+(k+1)) := by rw [rg2 _ (by decide) (by decide), ptr.next]
  have p27 : s2.getReg .x27 = workSlot (64+8*i+k) := by rw [rg2 _ (by decide) (by decide), ptr.current]
  have p28 : s2.getReg .x28 = workSlot (64+8*i+(k-1)) := by rw [rg2 _ (by decide) (by decide), ptr.low]
  have run3 := Fz.run_fzP1 s2 _ (by omega) _ (by omega) _ (by omega) _ (by omega) pc2' p25 p26 x13_2 p27 p28 x14_2
  obtain ⟨pc3, x11_3, x3_3, x4_3, x5_3, x6_3, x7_3, x8_3, mem3, regs3⟩ := Fz.fzP1End_fields s2
  set s3 := Fz.fzP1End s2
  have pc3' : s3.pc = BitVec.ofNat 64 (4096 + 4 * 3584) := by rw [pc3, pc2']; decide
  have mm3 : ∀ x, s3.getMem x = state.getMem x := fun x => by rw [mem3, mm2]
  have rg3 : ∀ reg, MainRegister reg → s3.getReg reg = state.getReg reg := by
    intro reg h
    obtain ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := Fz.main_ne reg h
    rw [regs3 reg h3 h4 h5 h6 h7 h8 h11 h12, rg2 reg h13 h14]
  -- the stored operands
  obtain ⟨nP, LP, stP, vP⟩ := previousStored
  obtain ⟨nN, LN, stN, vN⟩ := nextStored
  obtain ⟨nB', LB, stB, vB⟩ := BStored
  obtain ⟨nA, LA, stA, vA⟩ := aStored
  obtain ⟨nb, Lb, stb, vb⟩ := bStored
  obtain ⟨dd, stD, vD, pdig⟩ := prepared
  have lenW : ∀ (P : BitVec 64) (n' : Bool) (L : List Nat), Stores state P n' L →
      Fz.okBit (s2.getMem (P + 8#64)) = if L.length < 3 then 1#64 else 0#64 := by
    intro P n' L st
    rw [mm2, Fz.stores_len state P n' L st, Fz.okBit_val _ (by have := st.2.2.1; unfold Program.limbCapacity at this; omega)]
  have x11v : s3.getReg .x11 = (if LP.length < 3 then 1#64 else 0#64) &&& (if LN.length < 3 then 1#64 else 0#64) &&&
      (if LB.length < 3 then 1#64 else 0#64) &&& (if LA.length < 3 then 1#64 else 0#64) &&&
      (if Lb.length < 3 then 1#64 else 0#64) &&& (if dd.length < 3 then 1#64 else 0#64) := by
    rw [x11_3, p25, p26, x13_2, p27, p28, x14_2, lenW _ _ _ stP, lenW _ _ _ stN, lenW _ _ _ stB, lenW _ _ _ stA,
      lenW _ _ _ stb, lenW _ _ _ stD]
  have slow_ge := swapLaterSlow_ge k denBits pB nB
  by_cases hall : LP.length < 3 ∧ LN.length < 3 ∧ LB.length < 3 ∧ LA.length < 3 ∧ Lb.length < 3 ∧ dd.length < 3
  · -- fused path
    have ne : s3.getReg .x11 ≠ s3.getReg .x0 := by
      rw [x11v, reg_zero]; exact (and6_ne_zero' _ _ _ _ _ _).mpr hall
    have run4 := ExactDiv.run_beq_fall s3 3584 .x11 .x0 820 pc3' (by decide) rfl ne
    set s4 := s3.setPC (BitVec.ofNat 64 (4096 + 4 * (3584 + 1)))
    have mm4 : ∀ x, s4.getMem x = state.getMem x := fun x => by rw [mem_pc, mm3]
    have rr : ∀ reg, s4.getReg reg = s3.getReg reg := fun reg => reg_pc _ _ _
    have dpos : 0 < limbValue dd := by
      have : ((limbValue dd : Nat) : Int) > 0 := by rw [vD]; exact positive
      exact_mod_cast this
    have dne : 1 ≤ dd.length := by
      rcases dd with _ | ⟨x, xs⟩
      · simp [limbValue] at dpos
      · simp
    have hp : 192+(k-1) ≠ 280 := by omega
    obtain ⟨fin, k5, c5, run5, c5le, c5short, pc5, main5, stb5, sta5, mem5⟩ := Fz.run_fastCore s4
      (192+(k-1)) (192+(k+1)) (64+8*i+k) (64+8*i+(k-1)) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) nP nN nB' nA nb LP LN LB LA Lb dd rfl
      (by rw [rr, regs3 .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), p25])
      (by rw [rr, regs3 .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), p26])
      (by rw [rr, regs3 .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x13_2])
      (by rw [rr, regs3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), p27])
      (by rw [rr, regs3 .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), p28])
      (by rw [rr, regs3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide), x14_2])
      (by rw [rr, x3_3, p25, mm2]; exact stP.2.1) (by rw [rr, x4_3, p26, mm2]; exact stN.2.1)
      (by rw [rr, x5_3, x13_2, mm2]; exact stB.2.1) (by rw [rr, x6_3, p27, mm2]; exact stA.2.1)
      (by rw [rr, x7_3, p28, mm2]; exact stb.2.1) (by rw [rr, x8_3, x14_2, mm2]; exact stD.2.1)
      (stores_mem mm4 stP) (stores_mem mm4 stN) (stores_mem mm4 stB) (stores_mem mm4 stA) (stores_mem mm4 stb)
      (stores_mem mm4 stD) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) dne dpos
      (pdig.frame stD.2.2.1 (fun _ _ => mm4 _))
      (by rw [vP, vA, vB, vb, vD]; exact previousDivisible)
      (by rw [vN, vb, vB, vA, vD]; exact currentDivisible)
    simp only [vP, vA, vB, vb, vD, vN] at c5short stb5 sta5
    have main : MainPreserved state fin := fun reg h => by rw [main5 reg h, rr, rg3 reg h]
    refine ⟨fin, _, _, (((run1.thenDo run2).thenDo run3).thenDo run4).thenDo run5, ?_, pc5,
      control.after main, ptr.after main, stb5, sta5, main, ?_⟩
    · unfold swapLaterIterationBudget
      split_ifs with small mid
      · obtain ⟨_, _, _, c1, c0⟩ := small
        have q1 : ((previous*a+B*b)/den).natAbs < 2 ^ 64 :=
          lt_of_le_of_lt previousQuotientBound (Nat.pow_lt_pow_right (by norm_num) c0)
        have q2 : ((next*b-B*a)/den).natAbs < 2 ^ 64 :=
          lt_of_le_of_lt currentQuotientBound (Nat.pow_lt_pow_right (by norm_num) c1)
        have := c5short ⟨q1, q2⟩
        omega
      · omega
      · omega
    · intro idx hidx out off ho
      simp only [rowWritten, List.mem_cons, List.not_mem_nil, or_false] at out
      rw [mem5 _ (Fz.away_slot idx 280 hidx (by norm_num) (by omega) off ho)
        (Fz.away_slot idx _ hidx (by omega) (by omega) off ho) (Fz.away_slot idx _ hidx (by omega) (by omega) off ho),
        mm4]
  · -- not every operand has two limbs: the mid dispatch at 3789
    have same : s3.getReg .x11 = s3.getReg .x0 := by
      rw [reg_zero, x11v]
      by_contra h; exact hall ((and6_ne_zero' _ _ _ _ _ _).mp h)
    have run4 := ExactDiv.run_beq_taken s3 3584 .x11 .x0 820 pc3' (by decide) rfl same
    set s4 := s3.setPC (s3.pc + signExtend13 820)
    have pc4 : s4.pc = BitVec.ofNat 64 (4096 + 4 * 3789) := by
      show s3.pc + signExtend13 820 = _; rw [pc3']; decide
    have rr4 : ∀ reg, s4.getReg reg = s3.getReg reg := fun reg => reg_pc _ _ _
    have runC := Fz.run_mdC s4 pc4
    obtain ⟨pcC, x11C, memC, regsC⟩ := Fz.mdCEnd_fields s4
    set s5 := Fz.mdCEnd s4
    have mm5 : ∀ x, s5.getMem x = state.getMem x := fun x => by rw [memC, mem_pc, mm3]
    have rr5 : ∀ reg, reg ≠ .x11 → reg ≠ .x12 → s5.getReg reg = s3.getReg reg := fun reg a b => by
      rw [regsC reg a b, rr4]
    have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 3800) := by rw [pcC, pc4]; decide
    have lenW4 : ∀ (P : BitVec 64) (n' : Bool) (L : List Nat), Stores state P n' L →
        Fz.okBit4 (s2.getMem (P + 8#64)) = if L.length < 5 then 1#64 else 0#64 := by
      intro P n' L st
      rw [mm2, Fz.stores_len state P n' L st,
        Fz.okBit4_val _ (by have := st.2.2.1; unfold Program.limbCapacity at this; omega)]
    have x11m : s5.getReg .x11 = (if LP.length < 5 then 1#64 else 0#64) &&& (if LN.length < 5 then 1#64 else 0#64) &&&
        (if LA.length < 5 then 1#64 else 0#64) &&& (if Lb.length < 5 then 1#64 else 0#64) &&&
        (if LB.length < 3 then 1#64 else 0#64) &&& (if dd.length < 3 then 1#64 else 0#64) := by
      simp only [x11C, rr4]
      rw [x3_3, x4_3, x6_3, x7_3, x5_3, x8_3, p25, p26, p27, p28, x13_2, x14_2,
        lenW4 _ _ _ stP, lenW4 _ _ _ stN, lenW4 _ _ _ stA, lenW4 _ _ _ stb, lenW _ _ _ stB, lenW _ _ _ stD]
    have dpos : 0 < limbValue dd := by
      have : ((limbValue dd : Nat) : Int) > 0 := by rw [vD]; exact positive
      exact_mod_cast this
    have dne : 1 ≤ dd.length := by
      rcases dd with _ | ⟨x, xs⟩
      · simp [limbValue] at dpos
      · simp
    have notSmall : ¬ swapSmall k denBits pB nB := by
      rintro ⟨hP, hN, hD, c1, c0⟩
      apply hall
      refine ⟨len_small stP pB hP (by rw [vP]; exact previousBound), len_small stN nB hN (by rw [vN]; exact nextBound),
        len_small stB (denBits-1) (by omega) (by rw [vB]; exact BBound), len_small stA _ c1 (by rw [vA]; exact aBound),
        len_small stb _ c0 (by rw [vb]; exact bBound), len_small stD denBits hD ?_⟩
      show (signedLimbValue false dd).natAbs ≤ _
      have e : signedLimbValue false dd = den := by unfold signedLimbValue; simp [vD]
      rw [e]; exact denBound
    by_cases hmid : LP.length < 5 ∧ LN.length < 5 ∧ LA.length < 5 ∧ Lb.length < 5 ∧ LB.length < 3 ∧ dd.length < 3
    · -- mid fused path
      have ne : s5.getReg .x11 ≠ s5.getReg .x0 := by
        rw [x11m, reg_zero]; exact (and6_ne_zero' _ _ _ _ _ _).mpr hmid
      have run6 := ExactDiv.run_beq_fall s5 3800 .x11 .x0 7724 pc5 (by decide) rfl ne
      set s6 := s5.setPC (BitVec.ofNat 64 (4096 + 4 * (3800 + 1)))
      have mm6 : ∀ x, s6.getMem x = state.getMem x := fun x => by rw [mem_pc, mm5]
      have rr6 : ∀ reg, reg ≠ .x11 → reg ≠ .x12 → s6.getReg reg = s3.getReg reg := fun reg a b => by
        rw [reg_pc, rr5 reg a b]
      obtain ⟨fin, k7, c7, run7, c7le, c7short, pc7, main7, stb7, sta7, mem7⟩ := Fz.run_midCore s6
        (192+(k-1)) (192+(k+1)) (64+8*i+k) (64+8*i+(k-1)) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) nP nN nB' nA nb LP LN LB LA Lb dd rfl
        (by rw [rr6 _ (by decide) (by decide), regs3 .x25 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), p25])
        (by rw [rr6 _ (by decide) (by decide), regs3 .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), p26])
        (by rw [rr6 _ (by decide) (by decide), regs3 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), x13_2])
        (by rw [rr6 _ (by decide) (by decide), regs3 .x27 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), p27])
        (by rw [rr6 _ (by decide) (by decide), regs3 .x28 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), p28])
        (by rw [rr6 _ (by decide) (by decide), regs3 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide), x14_2])
        (by rw [rr6 _ (by decide) (by decide), x3_3, p25, mm2]; exact stP.2.1)
        (by rw [rr6 _ (by decide) (by decide), x4_3, p26, mm2]; exact stN.2.1)
        (by rw [rr6 _ (by decide) (by decide), x5_3, x13_2, mm2]; exact stB.2.1)
        (by rw [rr6 _ (by decide) (by decide), x6_3, p27, mm2]; exact stA.2.1)
        (by rw [rr6 _ (by decide) (by decide), x7_3, p28, mm2]; exact stb.2.1)
        (by rw [rr6 _ (by decide) (by decide), x8_3, x14_2, mm2]; exact stD.2.1)
        (stores_mem mm6 stP) (stores_mem mm6 stN) (stores_mem mm6 stB) (stores_mem mm6 stA) (stores_mem mm6 stb)
        (stores_mem mm6 stD) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) dne dpos
        (pdig.frame stD.2.2.1 (fun _ _ => mm6 _))
        (by rw [vP, vA, vB, vb, vD]; exact previousDivisible)
        (by rw [vN, vb, vB, vA, vD]; exact currentDivisible)
      simp only [vP, vA, vB, vb, vD, vN] at c7short stb7 sta7
      have main : MainPreserved state fin := fun reg h => by
        obtain ⟨_, _, _, _, _, _, _, _, _, h11, h12, _⟩ := Fz.main_ne reg h
        rw [main7 reg h, rr6 reg h11 h12, rg3 reg h]
      refine ⟨fin, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo runC).thenDo run6).thenDo run7, ?_,
        pc7, control.after main, ptr.after main, stb7, sta7, main, ?_⟩
      · unfold swapLaterIterationBudget
        rw [if_neg notSmall]
        split_ifs with mid
        · obtain ⟨_, _, _, c1, c0⟩ := mid
          have q1 : ((previous*a+B*b)/den).natAbs < 2 ^ 128 :=
            lt_of_le_of_lt previousQuotientBound (Nat.pow_lt_pow_right (by norm_num) c0)
          have q2 : ((next*b-B*a)/den).natAbs < 2 ^ 128 :=
            lt_of_le_of_lt currentQuotientBound (Nat.pow_lt_pow_right (by norm_num) c1)
          have := c7short ⟨q1, q2⟩
          omega
        · omega
      · intro idx hidx out off ho
        simp only [rowWritten, List.mem_cons, List.not_mem_nil, or_false] at out
        rw [mem7 _ (Fz.away_slot idx 280 hidx (by norm_num) (by omega) off ho)
          (Fz.away_slot idx _ hidx (by omega) (by omega) off ho) (Fz.away_slot idx _ hidx (by omega) (by omega) off ho),
          mm6]
    · -- general path
      have same' : s5.getReg .x11 = s5.getReg .x0 := by
        rw [reg_zero, x11m]
        by_contra h; exact hmid ((and6_ne_zero' _ _ _ _ _ _).mp h)
      have run6 := ExactDiv.run_beq_taken s5 3800 .x11 .x0 7724 pc5 (by decide) rfl same'
      set s6 := s5.setPC (s5.pc + signExtend13 7724)
      have pc6 : s6.pc = BitVec.ofNat 64 (4096 + 4 * 3683) := by
        show s5.pc + signExtend13 7724 = _; rw [pc5]; decide
      have mm6 : ∀ x, s6.getMem x = state.getMem x := fun x => by rw [mem_pc, mm5]
      have main6 : MainPreserved state s6 := fun reg h => by
        obtain ⟨_, _, _, _, _, _, _, _, _, h11, h12, _⟩ := Fz.main_ne reg h
        rw [reg_pc, rr5 reg h11 h12, rg3 reg h]
      have notMid : ¬ swapMid k denBits pB nB := by
        rintro ⟨hP, hN, hD, c1, c0⟩
        apply hmid
        refine ⟨len_mid stP pB hP (by rw [vP]; exact previousBound), len_mid stN nB hN (by rw [vN]; exact nextBound),
          len_mid stA _ c1 (by rw [vA]; exact aBound), len_mid stb _ c0 (by rw [vb]; exact bBound),
          len_small stB (denBits-1) (by omega) (by rw [vB]; exact BBound), len_small stD denBits hD ?_⟩
        show (signedLimbValue false dd).natAbs ≤ _
        have e : signedLimbValue false dd = den := by unfold signedLimbValue; simp [vD]
        rw [e]; exact denBound
      obtain ⟨fin, t7, c7, run7, c7le, pc7, control7, ptr7, prev7, curr7, effect7⟩ :=
        run_rowSlow s6 n k i previous next B a b den denBits denBitsCap positiveIndex hk hi pc6
          (control.after main6) (ptr.after main6)
          (storesInt_mem mm6 ⟨_, _, stP, vP⟩) (storesInt_mem mm6 ⟨_, _, stN, vN⟩) (storesInt_mem mm6 ⟨_, _, stB, vB⟩)
          (storesInt_mem mm6 ⟨_, _, stA, vA⟩) (storesInt_mem mm6 ⟨_, _, stb, vb⟩) (storesInt_mem mm6 denStored)
          (ExactDiv.Prepared.frame ⟨dd, stD, vD, pdig⟩ (fun _ _ => mm6 _) (fun _ _ => mm6 _))
          (storesInt_mem mm6 oneStored) pB nB pBcap nBcap pairCap previousBound nextBound BBound aBound bBound
          denBound positive previousQuotientBound currentQuotientBound previousDivisible currentDivisible
      have effect : WorkEffect state fin (rowWritten k i) := by
        have := (WorkEffect.of_memory main6 mm6).trans effect7
        simpa using this
      refine ⟨fin, _, _, (((((run1.thenDo run2).thenDo run3).thenDo run4).thenDo runC).thenDo run6).thenDo run7, ?_,
        pc7, control7, ptr7, prev7, curr7, effect⟩
      unfold swapLaterIterationBudget
      rw [if_neg notSmall, if_neg notMid]; omega

end HermiteSVP.RiscvCandidate.MainSwapLater
