import RiscvCandidate.NQDRun
import RiscvCandidate.MainLovaszBlocks

/-!
The probe (2194..2209) and the whole probe-free nearest-quotient block. The probe computes the
coefficient and determinant slot addresses, loads both lengths, zeroes the two words above the
coefficient's length and jumps to the length test at 4641.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-! ### Probe, part 1: addresses and lengths (2194..2203) -/

def pdAInstructions : List Instr :=
  [.SLLI .x10 .x19 3, .ADD .x10 .x10 .x20, .SLLI .x10 .x10 12, .LUI .x15 320, .ADD .x10 .x10 .x15,
   .SLLI .x11 .x24 12, .LUI .x15 448, .ADD .x11 .x11 .x15, .LD .x3 .x10 8, .LD .x4 .x11 8]
def pdAEnd (state : State) : State := pdAInstructions.foldl execInstrBr state

set_option maxRecDepth 100000 in
theorem pdAEnd_fields (state : State) (k j : Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2194))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 (j + 1)) :
    (pdAEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 2204) ∧
    (pdAEnd state).getReg .x10 = workSlot (64 + 8 * k + j) ∧
    (pdAEnd state).getReg .x11 = workSlot (192 + (j + 1)) ∧
    (pdAEnd state).getReg .x3 = state.getMem (workSlot (64 + 8 * k + j) + 8#64) ∧
    (pdAEnd state).getReg .x4 = state.getMem (workSlot (192 + (j + 1)) + 8#64) ∧
    (∀ address, (pdAEnd state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x10 → reg ≠ .x11 → reg ≠ .x15 →
      (pdAEnd state).getReg reg = state.getReg reg) := by
  have cslot : (((BitVec.ofNat 64 k <<< (3 : BitVec 6).toNat) + BitVec.ofNat 64 j) <<< (12 : BitVec 6).toNat) +
      1310720#64 = workSlot (64 + 8 * k + j) := MainLovasz.coefficient_calc k j
  have dslot : (BitVec.ofNat 64 (j + 1) <<< (12 : BitVec 6).toNat) + 1835008#64 = workSlot (192 + (j + 1)) :=
    MainLovasz.determinant_calc (j + 1)
  simp only [pdAEnd, pdAInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte,
    pc, r19, r20, r24, ext8, Axpy.lui320, Axpy.lui448, cslot, dslot]
  refine ⟨?_, ?_, ?_, ?_, ?_, fun _ => ?_, ?_⟩
  all_goals try (first | rfl | trivial)
  intro reg h3 h4 h10 h11 h15; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_pdA (state : State) (k j : Nat) (hT : 64 + 8 * k + j < 288) (hj : 192 + (j + 1) < 288)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2194))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 (j + 1)) :
    Runs Program.image state (pdAEnd state) 10 10 := by
  have cslot : (((BitVec.ofNat 64 k <<< (3 : BitVec 6).toNat) + BitVec.ofNat 64 j) <<< (12 : BitVec 6).toNat) +
      1310720#64 = workSlot (64 + 8 * k + j) := MainLovasz.coefficient_calc k j
  have dslot : (BitVec.ofNat 64 (j + 1) <<< (12 : BitVec 6).toNat) + 1835008#64 = workSlot (192 + (j + 1)) :=
    MainLovasz.determinant_calc (j + 1)
  have h := run_pathPriced pdAInstructions [2194,2195,2196,2197,2198,2199,2200,2201,2202,2203] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [pdAInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro i; fin_cases i
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · refine load_valid _ _ _ _ (64 + 8 * k + j) 8 hT (by omega) (by omega) ?_
        simp only [pdAInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, r19, r20, r24, Axpy.lui320, Axpy.lui448, cslot, ext8, ext8',
          wordAddress]
      · refine load_valid _ _ _ _ (192 + (j + 1)) 8 hj (by omega) (by omega) ?_
        simp only [pdAInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, r19, r20, r24, Axpy.lui320, Axpy.lui448, cslot, dslot, ext8,
          ext8', wordAddress])
  exact h

/-! ### Probe, part 2: zero the two words above the length, jump (2204..2209) -/

def pdBInstructions : List Instr :=
  [.SLLI .x5 .x3 3, .ADD .x5 .x5 .x10, .SD .x5 .x0 16, .SD .x5 .x0 24, .ADDI .x3 .x3 1,
   .JAL .x0 (BitVec.ofInt 21 9728)]
def pdBEnd (state : State) : State := pdBInstructions.foldl execInstrBr state

theorem ext24' : signExtend12 (24 : BitVec 12) = 24#64 := by decide

theorem pd_addr (T La : Nat) (off : Nat) (hoff : off < 64) (hLa : La ≤ 254) :
    BitVec.ofNat 64 La <<< (3 : BitVec 6).toNat + workSlot T + BitVec.ofNat 64 off =
      wordAddress (workSlot T) (off + 8 * La) := by
  rw [shl3]; unfold wordAddress
  generalize workSlot T = X
  bv_omega

set_option maxRecDepth 100000 in
theorem pdBEnd_fields (state : State) (T La : Nat) (hLa : La ≤ 254)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2204))
    (r3 : state.getReg .x3 = BitVec.ofNat 64 La) (r10 : state.getReg .x10 = workSlot T) :
    (pdBEnd state).pc = BitVec.ofNat 64 (4096 + 4 * 4641) ∧
    (pdBEnd state).getReg .x3 = BitVec.ofNat 64 (La + 1) ∧
    (∀ address, (pdBEnd state).getMem address =
      if address = wordAddress (workSlot T) (24 + 8 * La) then 0#64
      else if address = wordAddress (workSlot T) (16 + 8 * La) then 0#64 else state.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → (pdBEnd state).getReg reg = state.getReg reg) := by
  have a16 := pd_addr T La 16 (by norm_num) hLa
  have a24 := pd_addr T La 24 (by norm_num) hLa
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have e24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
  simp only [pdBEnd, pdBInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, pc_setMem, mem_set, reduceCtorEq, ↓reduceIte,
    pc, r3, r10, ext16, ext24', e16, e24, a16, a24, reg_zero, add1_ofNat]
  refine ⟨?_, ?_, fun _ => ?_, ?_⟩
  · decide
  · first | trivial | rfl
  · first | trivial | rfl
  · intro reg h3 h5; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem run_pdB (state : State) (T La : Nat) (hT : T < 288) (hLa : La ≤ 254)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2204))
    (r3 : state.getReg .x3 = BitVec.ofNat 64 La) (r10 : state.getReg .x10 = workSlot T) :
    Runs Program.image state (pdBEnd state) 6 6 := by
  have a16 := pd_addr T La 16 (by norm_num) hLa
  have a24 := pd_addr T La 24 (by norm_num) hLa
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have e24 : (24#64 : BitVec 64) = BitVec.ofNat 64 24 := rfl
  have h := run_pathPriced pdBInstructions [2204,2205,2206,2207,2208,2209] state rfl
    (by intro i; fin_cases i <;> rfl)
    (by intro i; fin_cases i <;>
      simp [pdBInstructions, execInstrBr, MachineState.setPC, MachineState.setReg, pc] <;> bv_omega)
    (by intro i; fin_cases i <;> decide)
    (by
      intro i; fin_cases i
      · rfl
      · rfl
      · refine store_valid _ _ _ _ T (16 + 8 * La) hT (by omega) (by omega) ?_
        simp only [pdBInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reduceCtorEq, ↓reduceIte, r3, r10, ext16, e16, a16]
      · refine store_valid _ _ _ _ T (24 + 8 * La) hT (by omega) (by omega) ?_
        simp only [pdBInstructions, List.take, List.foldl_cons, List.foldl_nil, execInstrBr, reg_pc,
          reg_set, reg_setMem, reduceCtorEq, ↓reduceIte, r3, r10, ext24', e24, a24]
      · rfl
      · rfl)
  exact h


/-! ### The whole block, from the probe at 2194 to the quotient test at 213 -/

open ExactDivMath in
set_option maxRecDepth 100000 in
theorem run_nqdBlock (state : State) (k j : Nat) (neg : Bool) (ad dd : List Nat) (hk : k < 8) (hj : j < 8)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 2194))
    (r19 : state.getReg .x19 = BitVec.ofNat 64 k) (r20 : state.getReg .x20 = BitVec.ofNat 64 j)
    (r24 : state.getReg .x24 = BitVec.ofNat 64 (j + 1))
    (sA : Stores state (workSlot (64 + 8 * k + j)) neg ad) (sD : Stores state (workSlot (192 + (j + 1))) false dd)
    (hdd : dd ≠ []) (hlen : dd.length ≤ 9) (hLa : ad.length ≤ 254)
    (hQ : (2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd ≤ 2 ^ 29) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧ cycles ≤ 88 + 13 * dd.length ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 213) ∧
      finish.getReg .x12 =
        BitVec.ofNat 64 (((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2) ∧
      (0 < ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 → Stores finish (workSlot 272)
        (neg && decide (0 < ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2))
        (if 0 < ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 then
          [((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2] else [])) ∧
      (0 < ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 →
        finish.getReg .x7 = BitVec.ofNat 64 ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) ∧
        finish.getReg .x1 = BitVec.ofNat 64 (2 ^ 32 - 1) ∧
        finish.getReg .x4 = BitVec.ofNat 64 dd.length ∧ finish.getReg .x11 = workSlot (192 + (j + 1))) ∧
      (∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot 272) off) →
        (∀ off < 4096, address ≠ wordAddress (workSlot (64 + 8 * k + j)) off) →
        finish.getMem address = state.getMem address) ∧
      (∀ off, off < 16 + 8 * ad.length → finish.getMem (wordAddress (workSlot (64 + 8 * k + j)) off) =
        state.getMem (wordAddress (workSlot (64 + 8 * k + j)) off)) ∧
      MainPreserved state finish := by
  set T := 64 + 8 * k + j with hTdef
  set La := ad.length with hLadef
  set Ld := dd.length with hLddef
  have hT : T < 288 := by omega
  have hT272 : T ≠ 272 := by omega
  have hTD : T ≠ 192 + (j + 1) := by omega
  have hBpos : 0 < B := B_pos
  have sA' := sA
  have sD' := sD
  obtain ⟨sa0, sa8, _, saValid, saEmpty, saLast, _⟩ := sA'
  obtain ⟨_, sd8, _, sdValid, _, sdLast, _⟩ := sD'
  have hDlo : B ^ (Ld - 1) ≤ limbValue dd := limbValue_last_lower' dd hdd (sdLast hdd)
  have hDhi : limbValue dd < B ^ Ld := limbValue_lt_pow dd sdValid
  have hAhi : limbValue ad < B ^ La := limbValue_lt_pow ad saValid
  have hD : 0 < limbValue dd := lt_of_lt_of_le (pow_pos hBpos _) hDlo
  have hL : 1 ≤ Ld := by
    rcases dd with _ | ⟨x, xs⟩
    · exact absurd rfl hdd
    · simp [hLddef]
  have hn : (if neg then 1 else 0) ≤ 1 := by split <;> omega
  have hnA : (if neg then 1 else 0) ≤ 2 * limbValue ad := by
    cases neg
    · simp
    · have ne : ad ≠ [] := fun e => by have := saEmpty e; simp at this
      have := limbValue_last_lower' ad ne (saLast ne)
      have : 0 < B ^ (ad.length - 1) := pow_pos hBpos _
      simp; omega
  -- probe, part 1
  obtain ⟨pA, aX10, aX11, aX3, aX4, aMem, aRegs⟩ := pdAEnd_fields state k j pc r19 r20 r24
  have runA := run_pdA state k j hT (by omega) pc r19 r20 r24
  set s1 := pdAEnd state
  have s1x3 : s1.getReg .x3 = BitVec.ofNat 64 La := by rw [aX3]; exact sa8
  have s1x4 : s1.getReg .x4 = BitVec.ofNat 64 Ld := by rw [aX4]; exact sd8
  -- probe, part 2
  obtain ⟨pB, bX3, bMem, bRegs⟩ := pdBEnd_fields s1 T La hLa pA s1x3 aX10
  have runB := run_pdB s1 T La hT hLa pA s1x3 aX10
  set s2 := pdBEnd s1
  set W16 := wordAddress (workSlot T) (16 + 8 * La)
  set W24 := wordAddress (workSlot T) (24 + 8 * La)
  have mem2 : ∀ a, a ≠ W16 → a ≠ W24 → s2.getMem a = state.getMem a := by
    intro a h16 h24; rw [bMem, if_neg h24, if_neg h16, aMem]
  have keepT : ∀ off, off < 16 + 8 * La → s2.getMem (wordAddress (workSlot T) off) =
      state.getMem (wordAddress (workSlot T) off) := by
    intro off ho
    exact mem2 _ (wordAddress_ne T _ _ hT (by omega) (by omega) (by omega))
      (wordAddress_ne T _ _ hT (by omega) (by omega) (by omega))
  have outT : ∀ a, (∀ off < 4096, a ≠ wordAddress (workSlot T) off) → s2.getMem a = state.getMem a := by
    intro a h
    exact mem2 a (h _ (by omega)) (h _ (by omega))
  have s2x3 : s2.getReg .x3 = BitVec.ofNat 64 (La + 1) := bX3
  have s2x4 : s2.getReg .x4 = BitVec.ofNat 64 Ld := by rw [bRegs .x4 (by decide) (by decide), s1x4]
  have s2x10 : s2.getReg .x10 = workSlot T := by rw [bRegs .x10 (by decide) (by decide), aX10]
  have s2x11 : s2.getReg .x11 = workSlot (192 + (j + 1)) := by rw [bRegs .x11 (by decide) (by decide), aX11]
  have main2 : ∀ reg, MainRegister reg → s2.getReg reg = state.getReg reg := by
    intro reg h
    obtain ⟨_, n3, n4, n5, _, _, _, _, n10, n11, _, _, _, n15⟩ := main_ne reg h
    rw [bRegs reg n3 n5, aRegs reg n3 n4 n10 n11 n15]
  by_cases hlt : La + 1 < Ld
  · -- zero path
    have ult : BitVec.ult (s2.getReg .x3) (s2.getReg .x4) = true := by
      rw [s2x3, s2x4, ult_ofNat64 _ _ (by omega) (by omega)]; simp [hlt]
    have run2 := MulWide.run_bltu_taken s2 4641 .x3 .x4 316 pB (by decide) rfl ult
    set s3 := s2.setPC (s2.pc + signExtend13 316)
    have pc3 : s3.pc = BitVec.ofNat 64 (4096 + 4 * 4720) := by
      show s2.pc + signExtend13 316 = _
      rw [pB]; decide
    obtain ⟨zpc, z12, zmem, zregs⟩ := nqdZeroEnd_fields s3 pc3
    have run3 := run_nqdZero s3 pc3
    have small : 2 * limbValue ad < limbValue dd := by
      have h1 : B ^ (La + 1) ≤ B ^ (Ld - 1) := Nat.pow_le_pow_right hBpos (by omega)
      have h2 : B ^ (La + 1) = B ^ La * B := pow_succ _ _
      have h3 : 2 * B ^ La ≤ B ^ La * B := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by rw [B_eq]; norm_num)
      omega
    have q0 : (2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd = 0 := Nat.div_eq_of_lt (by omega)
    rw [q0]
    refine ⟨_, _, _, ((runA.thenDo runB).thenDo run2).thenDo run3, by omega, zpc, z12,
      fun h => absurd h (by decide), fun h => absurd h (by decide), ?_, ?_, ?_⟩
    · intro address _ hT'
      rw [zmem address, mem_pc]
      exact outT address hT'
    · intro off ho
      rw [zmem, mem_pc]
      exact keepT off ho
    · intro r h
      rw [zregs r (main_ne r h).2.2.2.2.2.2.2.2.2.2.1, reg_pc, main2 r h]
  · -- main path
    have ult : BitVec.ult (s2.getReg .x3) (s2.getReg .x4) = false := by
      rw [s2x3, s2x4, ult_ofNat64 _ _ (by omega) (by omega)]; simp [hlt]
    have run2 := MulWide.run_bltu_fall s2 4641 .x3 .x4 316 pB (by decide) rfl ult
    set s3 := s2.setPC (BitVec.ofNat 64 (4096 + 4 * (4641 + 1)))
    have regs3 : ∀ r, s3.getReg r = s2.getReg r := fun r => reg_pc s2 _ r
    have mem3 : ∀ a, s3.getMem a = s2.getMem a := fun a => mem_pc s2 _ a
    have memD : ∀ i < Ld, s3.getMem (wordAddress (workSlot (192 + (j + 1))) (16 + 8 * i)) =
        BitVec.ofNat 64 (limbValue dd / B ^ i % B) := by
      intro i hi
      rw [mem3, mem2 _ (slots_ne _ T _ _ (by omega) hT (by omega) (by omega) (by omega))
        (slots_ne _ T _ _ (by omega) hT (by omega) (by omega) (by omega))]
      exact stores_digit sD i hi
    have memV : ∀ i ≤ Ld, s3.getMem (wordAddress (workSlot T) (16 + 8 * i)) =
        BitVec.ofNat 64 (limbValue ad / B ^ i % B) := by
      intro i hi
      rw [mem3]
      by_cases hiA : i < La
      · rw [keepT _ (by omega)]; exact stores_digit sA i hiA
      · have z : limbValue ad / B ^ i = 0 :=
          Nat.div_eq_of_lt (lt_of_lt_of_le hAhi (Nat.pow_le_pow_right hBpos (by omega)))
        rw [z, Nat.zero_mod, bMem]
        by_cases e : i = La
        · subst e
          have ne : wordAddress (workSlot T) (16 + 8 * La) ≠ W24 :=
            wordAddress_ne T _ _ hT (by omega) (by omega) (by omega)
          rw [if_neg ne, if_pos rfl]
        · have e1 : i = La + 1 := by omega
          subst e1
          rw [if_pos (by show _ = wordAddress (workSlot T) (24 + 8 * La); congr 1; ring)]
    have mn : s3.getMem (workSlot T) = BitVec.ofNat 64 (if neg then 1 else 0) := by
      have e0 : workSlot T = wordAddress (workSlot T) 0 := (wordAddress_zero _).symm
      rw [mem3, e0, keepT 0 (by omega), ← e0, sa0]; cases neg <;> rfl
    obtain ⟨fin, steps, run3, pcF, x12F, x7F, x1F, x4F, x11F, w0, w8, w16, memF, regsF⟩ :=
      run_nqdMain s3 T (j + 1) Ld (limbValue ad) (limbValue dd) (if neg then 1 else 0) hT (by omega) hL hlen
        hn hnA hDlo hDhi hQ rfl (by rw [regs3, s2x4]) (by rw [regs3, s2x10]) (by rw [regs3, s2x11])
        memD memV mn
    have mlt : ((2 * limbValue ad - (if neg then 1 else 0)) / limbValue dd + 1) / 2 < 2 ^ 32 := by omega
    have not272 : ∀ a, (∀ off < 4096, a ≠ wordAddress (workSlot 272) off) → fin.getMem a = s3.getMem a := by
      intro address out
      exact memF address
        (by rw [show (0x210000#64 + 0#64 : BitVec 64) = wordAddress (workSlot 272) 0 by decide]; exact out 0 (by decide))
        (by rw [show (0x210000#64 + 8#64 : BitVec 64) = wordAddress (workSlot 272) 8 by decide]; exact out 8 (by decide))
        (by rw [show (0x210000#64 + 16#64 : BitVec 64) = wordAddress (workSlot 272) 16 by decide]; exact out 16 (by decide))
    refine ⟨fin, _, _, ((runA.thenDo runB).thenDo run2).thenDo run3, by omega, pcF, x12F,
      fun _ => stores_result fin neg _ mlt w0 w8 w16, fun _ => ⟨x7F, x1F, x4F, x11F⟩, ?_, ?_, ?_⟩
    · intro address out outT'
      rw [not272 address out, mem3]
      exact outT address outT'
    · intro off ho
      rw [not272 _ (fun off' ho' => slots_ne T 272 _ _ hT (by decide) (by omega) ho' hT272), mem3]
      exact keepT off ho
    · intro r h
      rw [regsF r h, regs3, main2 r h]

end HermiteSVP.RiscvCandidate.ExactDiv
