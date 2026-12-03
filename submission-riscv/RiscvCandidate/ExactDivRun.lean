import RiscvCandidate.ExactDivTheory
import RiscvCandidate.ExactDivCache
import RiscvCandidate.H64Run

/-!
The complete exact division call: correctness of the stored quotient, the
workspace effect, and the cycle bound.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Cycle bound of one exact division with divisor length `D` and quotient window `Q`. -/
def exactDivCycles (D Q : Nat) : Nat := 174 + 14 * D + 12 * ((D + 1) / 2) + 10 * Q + hCycles D Q

/-- Registers kept by every segment of the routine. -/
def Keep (a b : State) : Prop :=
  ∀ reg, (MainRegister reg ∨ reg = .x1 ∨ reg = .x10) → b.getReg reg = a.getReg reg

theorem Keep.refl (a : State) : Keep a a := fun _ _ => rfl
theorem Keep.trans {a b c : State} (ab : Keep a b) (bc : Keep b c) : Keep a c :=
  fun reg h => (bc reg h).trans (ab reg h)


theorem wordAddress_zero (base : BitVec 64) : wordAddress base 0 = base := by
  unfold wordAddress; simp

theorem ws_ne (first second p q : Nat) (hf : first < 288) (hs : second < 288) (hp : p < 4096) (hq : q < 4096)
    (different : first ≠ second) :
    wordAddress (workSlot first) p ≠ wordAddress (workSlot second) q :=
  slots_ne first second p q hf hs hp hq different

/-- The zero-numerator path. -/
theorem run_exactDiv_zero (state : State) (dest num : Nat) (negative : Bool) (nd : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1377))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (numStored : Stores state (workSlot num) negative nd) (hd : dest < 280) (hn : num < 280)
    (empty : nd = []) :
    ∃ finish steps, Runs Program.image state finish steps 5 ∧
      Stores finish (workSlot dest) false [] ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ Keep state finish ∧
      MemFrame state finish [dest, 280, 281] := by
  subst empty
  have length : state.getMem (workSlot num + 8#64) = BitVec.ofNat 64 0 := numStored.2.1
  have f1 := entryLoad_fields state pc
  have run1 := run_entryLoad state num (by omega) pc r11
  let s1 := entryLoad state
  have x13 : s1.getReg .x13 = s1.getReg .x0 := by rw [f1.2.1, r11, length]; rfl
  have run2 := run_beq_taken s1 1378 .x13 .x0 472 f1.1 (by decide) rfl x13
  let s2 := s1.setPC (s1.pc + signExtend13 472)
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1496) := by
    show s1.pc + signExtend13 472 = _; rw [f1.1]; decide
  have x10 : s2.getReg .x10 = workSlot dest := by
    rw [reg_pc, f1.2.2.2 .x10 (by decide), r10]
  have run3 := run_zeroPath s2 dest (by omega) pc2 x10
  have f3 := zeroPath_fields s2
  refine ⟨zeroPath s2, _, (run1.thenDo run2).thenDo run3, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, by simp [Program.limbCapacity], by simp [ValidLimbs], fun _ => rfl, by simp, ?_⟩
    · rw [f3.2.1, x10]
      have : workSlot dest ≠ workSlot dest + 8#64 := by
        have := wordAddress_ne dest 0 8 (by omega) (by decide) (by decide) (by decide)
        rwa [wordAddress_zero] at this
      simp [this]
    · rw [f3.2.1, x10]; simp
    · intro i; exact absurd i.isLt (by simp)
  · rw [f3.1, reg_pc, f1.2.2.2 .x1 (by decide)]
  · intro reg _
    rw [f3.2.2, reg_pc, f1.2.2.2 reg (by rintro rfl; rcases ‹_› with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h|h <;> cases h)]
  · intro address outside
    rw [f3.2.1, x10]
    have h8 := outside dest (by simp) 8 (by decide)
    have h0 := outside dest (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    unfold wordAddress at h8
    rw [if_neg h8, if_neg h0, mem_pc, f1.2.2.1]

/-- The first nonzero limb of a nonempty canonical divisor. -/
theorem first_nonzero (dd : List Nat) (nonempty : dd ≠ []) (top : dd.getLast! ≠ 0) :
    ∃ a, a < dd.length ∧ (∀ k < a, dd.getD k 0 = 0) ∧ dd.getD a 0 ≠ 0 := by
  classical
  have ex : ∃ k, dd.getD k 0 ≠ 0 := by
    refine ⟨dd.length - 1, ?_⟩
    rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?] at top
    rw [List.getD_eq_getElem?_getD]
    exact top
  refine ⟨Nat.find ex, ?_, fun k hk => ?_, Nat.find_spec ex⟩
  · by_contra h
    exact Nat.find_spec ex (List.getD_eq_default _ _ (by omega))
  · have := Nat.find_min ex hk
    simpa using this

/-- Registers outside `x1`, `x2`, `x10`, `x16..x31`. -/
def Scratch (reg : Reg) : Prop :=
  reg = .x3 ∨ reg = .x4 ∨ reg = .x5 ∨ reg = .x6 ∨ reg = .x7 ∨ reg = .x8 ∨ reg = .x9 ∨ reg = .x11 ∨
    reg = .x12 ∨ reg = .x13 ∨ reg = .x14 ∨ reg = .x15

theorem keep_scratch {a b : State} (frame : ∀ reg, ¬ Scratch reg → b.getReg reg = a.getReg reg) : Keep a b := by
  intro reg saved
  apply frame
  unfold Scratch
  rcases saved with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h|h <;> subst h <;> decide

theorem notScratch {reg : Reg} (h : ¬ Scratch reg) :
    reg ≠ .x3 ∧ reg ≠ .x4 ∧ reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x7 ∧ reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x11 ∧
      reg ≠ .x12 ∧ reg ≠ .x13 ∧ reg ≠ .x14 ∧ reg ≠ .x15 := by
  unfold Scratch at h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> exact h (by simp [e])

theorem ofNat_ne_zero_of_lt (n : Nat) (h0 : n ≠ 0) (h : n < 2 ^ 64) : BitVec.ofNat 64 n ≠ 0#64 := by
  intro e
  have := congrArg BitVec.toNat e
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this
  exact h0 this

theorem stores_digits {state : State} {address : BitVec 64} {negative : Bool} {digits : List Nat}
    (stored : Stores state address negative digits) :
    ∀ k < digits.length, state.getMem (wordAddress address (16 + 8 * k)) = BitVec.ofNat 64 (digits.getD k 0) := by
  intro k hk
  rw [List.getD_eq_getElem _ _ hk]
  exact stored.2.2.2.2.2.2 ⟨k, hk⟩

theorem shift_quotient (V Dv s : ℕ) (dvd : Dv ∣ V) (sdvd : 2 ^ s ∣ Dv) (pos : 0 < Dv) :
    V / 2 ^ s = V / Dv * (Dv / 2 ^ s) := by
  obtain ⟨c, rfl⟩ := dvd
  obtain ⟨e, rfl⟩ := sdvd
  have hs : 0 < 2 ^ s := by positivity
  rw [Nat.mul_div_cancel_left _ pos, Nat.mul_div_cancel_left _ hs, mul_assoc,
    Nat.mul_div_cancel_left _ hs, mul_comm]

/-- An exact quotient of an `N`-limb numerator by a `D`-limb divisor has at least `N - D` limbs,
so the trim loop removes at most one zero digit of the `N - D + 1`-digit window. -/
theorem quot_len_low (V Dv N D len : ℕ) (hVge : B ^ (N - 1) ≤ V) (hDlt : Dv < B ^ D) (hD0 : 0 < Dv)
    (hDN : D ≤ N) (qlt : V / Dv < B ^ len) : N - D ≤ len := by
  by_contra h
  have h1 := (Nat.div_lt_iff_lt_mul hD0).mp qlt
  have h2 : B ^ len * Dv ≤ B ^ len * B ^ D := Nat.mul_le_mul_left _ hDlt.le
  have h3 : B ^ len * B ^ D ≤ B ^ (N - 1) := by
    rw [← pow_add]; exact Nat.pow_le_pow_right B_pos (by omega)
  omega

/-- The nonzero-numerator path. -/
theorem run_exactDiv_main (state : State) (dest num den : Nat) (negative : Bool) (nd dd : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 1377))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (r12 : state.getReg .x12 = workSlot den)
    (numStored : Stores state (workSlot num) negative nd) (denStored : Stores state (workSlot den) false dd)
    (hd : dest < 280) (hn : num < 280) (hv : den < 280) (dn : dest ≠ num) (dv : dest ≠ den)
    (nonzero : nd ≠ []) (nonempty : dd ≠ []) (dvd : limbValue dd ∣ limbValue nd) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ exactDivCycles dd.length (nd.length - dd.length + 1) ∧
      ∃ digits, Stores finish (workSlot dest) negative digits ∧ limbValue digits = limbValue nd / limbValue dd ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ Keep state finish ∧
      MemFrame state finish [dest, 280, 281] ∧ PreparedDigits finish den dd := by
  set N := nd.length with hNdef
  set D := dd.length with hDdef
  set Q := N - D + 1 with hQdef
  set V := limbValue nd
  set Dv := limbValue dd
  have nmem := stores_digits numStored
  have dmem := stores_digits denStored
  have nvalid := numStored.2.2.2.1
  have dvalid := denStored.2.2.2.1
  have hNcap : N ≤ 256 := numStored.2.2.1
  have hDcap : D ≤ 256 := denStored.2.2.1
  have hNpos : 0 < N := List.length_pos_of_ne_nil nonzero
  have hDpos : 0 < D := List.length_pos_of_ne_nil nonempty
  have hVlt : V < B ^ N := limbValue_lt_pow nd nvalid
  have hVge : B ^ (N - 1) ≤ V := limbValue_last_lower' nd nonzero (numStored.2.2.2.2.2.1 nonzero)
  have hDge : B ^ (D - 1) ≤ Dv := limbValue_last_lower' dd nonempty (denStored.2.2.2.2.2.1 nonempty)
  have hV0 : V ≠ 0 := by have := pow_pos B_pos (N - 1); omega
  obtain ⟨hDN, hqQ, hqpos⟩ := quotient_lengths V Dv N D hVlt hDge hDpos dvd hV0
  have hQpos : 0 < Q := by omega
  have hQN : Q ≤ N := by omega
  -- the first nonzero divisor limb and its trailing zeros
  obtain ⟨a, haD, hlow, hwne⟩ := first_nonzero dd nonempty (denStored.2.2.2.2.2.1 nonempty)
  set w := dd.getD a 0 with hwdef
  have hwB : w < 2 ^ 32 := by rw [hwdef, ← limbValue_digit dd dvalid a]; exact Nat.mod_lt _ B_pos
  have hw0 : 0 < w := Nat.pos_of_ne_zero hwne
  obtain ⟨ht, _, _, _⟩ := ctzAll_spec w hw0 hwB
  set t := (ctzAll w).2 with htdef
  have haQ : a + Q ≤ N := by omega
  -- step 1: load the numerator length and branch
  have f1 := entryLoad_fields state pc
  have run1 := run_entryLoad state num (by omega) pc r11
  let s1 := entryLoad state
  have x13 : s1.getReg .x13 = BitVec.ofNat 64 N := by rw [f1.2.1, r11]; exact numStored.2.1
  have run2 := run_beq_fall s1 1378 .x13 .x0 472 f1.1 (by decide) rfl (by
    rw [x13, reg_zero]; exact ofNat_ne_zero_of_lt N (by omega) (by omega))
  let s2 := s1.setPC (BitVec.ofNat 64 (4096 + 4 * (1378 + 1)))
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 1379) := rfl
  have regs2 : ∀ reg, reg ≠ .x13 → s2.getReg reg = state.getReg reg := by
    intro reg h; rw [reg_pc, f1.2.2.2 reg h]
  have mem2 : ∀ address, s2.getMem address = state.getMem address := by
    intro address; rw [mem_pc, f1.2.2.1]
  -- step 2: sign, mask, lengths
  have apart : s2.getReg .x12 + 8#64 ≠ s2.getReg .x10 := by
    rw [regs2 .x12 (by decide), regs2 .x10 (by decide), r12, r10]
    have := ws_ne den dest 8 0 (by omega) (by omega) (by decide) (by decide) (Ne.symm dv)
    rwa [wordAddress_zero] at this
  have f3 := entryEnd_fields s2 pc2 apart
  have run3 := run_entryEnd s2 dest num den (by omega) (by omega) (by omega) pc2
    (by rw [regs2 .x10 (by decide), r10]) (by rw [regs2 .x11 (by decide), r11]) (by rw [regs2 .x12 (by decide), r12])
  let s3 := entryEnd s2
  have mem3 : ∀ address, address ≠ workSlot dest → s3.getMem address = state.getMem address := by
    intro address h
    rw [f3.2.2.2.2.2.2.1, regs2 .x10 (by decide), r10, if_neg h, mem2]
  have sign3 : s3.getMem (workSlot dest) = if negative then 1 else 0 := by
    rw [f3.2.2.2.2.2.2.1, regs2 .x10 (by decide), r10, if_pos rfl, regs2 .x11 (by decide), r11, mem2]
    exact numStored.1
  have destNe : ∀ index off, index < 288 → index ≠ dest → off < 4096 →
      wordAddress (workSlot index) off ≠ workSlot dest := by
    intro index off hi hne hoff
    have := ws_ne index dest off 0 hi (by omega) hoff (by decide) hne
    rwa [wordAddress_zero] at this
  have nmem3 : ∀ k < N, s3.getMem (wordAddress (workSlot num) (16 + 8 * k)) = BitVec.ofNat 64 (nd.getD k 0) := by
    intro k hk; rw [mem3 _ (destNe num _ (by omega) (Ne.symm dn) (by omega)), nmem k hk]
  have dmem3 : ∀ k < D, s3.getMem (wordAddress (workSlot den) (16 + 8 * k)) = BitVec.ofNat 64 (dd.getD k 0) := by
    intro k hk; rw [mem3 _ (destNe den _ (by omega) (Ne.symm dv) (by omega)), dmem k hk]
  have regs3 : ∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      s3.getReg reg = state.getReg reg := by
    intro reg h3 h5 h6 h13 h14 h15
    rw [f3.2.2.2.2.2.2.2 reg h3 h5 h6 h14 h15, regs2 reg h13]
  have x13' : s3.getReg .x13 = BitVec.ofNat 64 N := by rw [f3.2.2.1, reg_pc, x13]
  have dlen : state.getMem (workSlot den + 8#64) = BitVec.ofNat 64 D := denStored.2.1
  have x14' : s3.getReg .x14 = BitVec.ofNat 64 D := by
    rw [f3.2.2.2.1, regs2 .x12 (by decide), r12, mem2, dlen]
  have x15' : s3.getReg .x15 = BitVec.ofNat 64 N - BitVec.ofNat 64 D + 1#64 := by
    rw [f3.2.2.2.2.1, reg_pc, x13, regs2 .x12 (by decide), r12, mem2, dlen]
  -- step 3: scan
  obtain ⟨s4, run4, pc4, x6_4, x7_4, mem4, regs4⟩ := run_scan den (by omega) a 0 s3 (by omega) f3.1
    (by rw [f3.2.2.2.2.2.1, regs2 .x12 (by decide), r12]; rfl)
    (by intro i hi; rw [zero_add, dmem3 i (by omega), hlow i hi])
    (by rw [zero_add, dmem3 a haD]; exact ofNat_ne_zero_of_lt w hwne (by omega))
  rw [zero_add] at x6_4
  have x7w : s4.getReg .x7 = BitVec.ofNat 64 w := by rw [x7_4, zero_add, dmem3 a haD]
  -- step 4: trailing zeros
  obtain ⟨s5, run5, pc5, x4_5, mem5, regs5⟩ := run_ctz s4 w hw0 hwB pc4 x7w
  -- registers through the scan and the count
  have regs45 : ∀ reg, reg ≠ .x4 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → s5.getReg reg = s3.getReg reg := by
    intro reg h4 h6 h7 h9; rw [regs5 reg h4 h7 h9, regs4 reg h6 h7]
  have mem45 : ∀ address, s5.getMem address = s3.getMem address := by
    intro address; rw [mem5, mem4]
  -- step 5: pointers
  have f6 := pointerEnd_fields s5 dest num den N D a (by omega) hDN pc5
    (by rw [regs45 .x10 (by decide) (by decide) (by decide) (by decide),
      regs3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10])
    (by rw [regs5 .x6 (by decide) (by decide) (by decide), x6_4])
    (by rw [regs45 .x11 (by decide) (by decide) (by decide) (by decide),
      regs3 .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r11])
    (by rw [regs45 .x12 (by decide) (by decide) (by decide) (by decide),
      regs3 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r12])
    (by rw [regs45 .x13 (by decide) (by decide) (by decide) (by decide), x13'])
    (by rw [regs45 .x14 (by decide) (by decide) (by decide) (by decide), x14'])
    (by rw [regs45 .x15 (by decide) (by decide) (by decide) (by decide), x15'])
  have run6 := run_pointer s5 pc5
  let s6 := pointerEnd s5
  obtain ⟨pc6, x5_6, x6_6, x7_6, x9_6, x11_6, x12_6, x14_6, mem6, regs6⟩ := f6
  have x3_6 : s6.getReg .x3 = mask32 := by
    rw [regs6 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), regs45 .x3 (by decide) (by decide) (by decide) (by decide), f3.2.1]
  have x4_6 : s6.getReg .x4 = BitVec.ofNat 64 t := by
    rw [regs6 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), x4_5]
  -- step 6: extract the numerator window into slot 280
  obtain ⟨s7, run7, pc7, written7, frame7, regs7⟩ :=
    run_extractFast num dest N a t Q (fun k => nd.getD k 0) (by omega) (by omega) (Ne.symm dn) (by omega)
      haQ (by omega) (by omega) ht
      (fun k hk => by rw [← limbValue_digit nd nvalid k]; exact Nat.mod_lt _ B_pos)
      hQpos s6 pc6
      (by intro k hk; rw [mem6, mem45, nmem3 k hk]) x3_6 x4_6 (by rw [x6_6, Nat.add_zero]) x7_6
      (by rw [x9_6]) x11_6
  have pc7' : s7.pc = BitVec.ofNat 64 (4096 + 4 * 1431) := by rw [pc7, x5_6]; decide
  have regs67 : ∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      s7.getReg reg = s6.getReg reg := regs7
  -- step 7: jump to `hb`
  have runJ1 := run_jal0 s7 1431 1604 pc7' (by decide) rfl
  let s7b := execInstrBr s7 (.JAL .x0 1604)
  have pc7b : s7b.pc = BitVec.ofNat 64 (4096 + 4 * 1832) := by rw [jal0_pc, pc7']; decide
  set E := D - a with hEdef
  have f8 := hbEnd_fields s7b den a D (by omega) hDcap pc7b
    (by rw [jal0_regs, regs67 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), x12_6])
    (by rw [jal0_regs, regs67 .x14 (by decide) (by decide) (by decide) (by decide) (by decide), x14_6])
  have run8 := run_hb s7b pc7b
  let s8 := hbEnd s7b
  obtain ⟨pc8, x5_8, x6_8, x7_8, x9_8, x11_8, x14_8, mem8', regs8'⟩ := f8
  have mem8 : ∀ address, s8.getMem address = s7.getMem address := by
    intro address; rw [mem8', jal0_mem]
  have regs8 : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x9 → reg ≠ .x11 → reg ≠ .x13 →
      reg ≠ .x14 → s8.getReg reg = s7.getReg reg := by
    intro reg h5 h6 h7 h9 h11 h13 h14; rw [regs8' reg h5 h6 h7 h9 h11 h13 h14, jal0_regs]
  -- step 8: extract the `E` effective divisor limbs into slot 281
  obtain ⟨s9, run9, pc9, written9, frame9, regs9⟩ :=
    run_extractFast den 281 D a t E (fun k => dd.getD k 0) (by omega) (by decide) (by omega) (by omega)
      (by omega) (by omega) (by omega) ht
      (fun k hk => by rw [← limbValue_digit dd dvalid k]; exact Nat.mod_lt _ B_pos)
      (by omega) s8 pc8
      (by
        intro k hk
        rw [mem8, frame7 _ (fun i _ _ => ws_ne den dest _ _ (by omega) (by omega) (by omega) (by omega) (Ne.symm dv)),
          mem6, mem45, dmem3 k hk])
      (by rw [regs8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs67 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), x3_6])
      (by rw [regs8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs67 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), x4_6])
      (by rw [x6_8, jal0_regs, regs67 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), x12_6,
        Nat.add_zero])
      (by rw [x7_8, jal0_regs, regs67 .x14 (by decide) (by decide) (by decide) (by decide) (by decide), x14_6])
      (by rw [x9_8]) x11_8
  have pc9' : s9.pc = BitVec.ofNat 64 (4096 + 4 * 1840) := by rw [pc9, x5_8]; decide
  have runJ2 := run_jal0 s9 1840 (BitVec.ofInt 21 (-1608)) pc9' (by decide) rfl
  let s9b := execInstrBr s9 (.JAL .x0 (BitVec.ofInt 21 (-1608)))
  have pc9b : s9b.pc = BitVec.ofNat 64 (4096 + 4 * 1438) := by rw [jal0_pc, pc9']; decide
  -- step 9: the inverse
  have f10 := inverseEnd_fields s9b pc9b
  have run10 := run_inverse s9b pc9b
  let s10 := inverseEnd s9b
  obtain ⟨pc10, x7_10, mem10, regs10⟩ := f10
  have runJ3a := run_jal0 s10 1457 3600 pc10 (by decide) rfl
  let s10a := execInstrBr s10 (.JAL .x0 3600)
  have pc10a : s10a.pc = BitVec.ofNat 64 (4096 + 4 * 2357) := by rw [jal0_pc, pc10]; decide
  obtain ⟨pc10b, x13C, memC, regsC⟩ := cacheEnd_fields s10a pc10a
  have runJ3 := runJ3a.thenDo (run_cache s10a pc10a)
  let s10b := cacheEnd s10a
  have regs10a : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      s10a.getReg reg = s8.getReg reg := by
    intro reg h6 h7 h8 h9 h13 h15
    rw [jal0_regs, regs10 reg h6 h7 h8 h9, jal0_regs, regs9 reg h6 h8 h9 h13 h15]
  have regs9b : ∀ reg, reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x13 → reg ≠ .x15 →
      s10b.getReg reg = s8.getReg reg := by
    intro reg h6 h7 h8 h9 h13 h15
    rw [regsC reg h13, regs10a reg h6 h7 h8 h9 h13 h15]
  have mem9b : ∀ address, (∀ off, 4064 ≤ off → off < 4096 → address ≠ wordAddress (workSlot 281) off) →
      s10b.getMem address = s9.getMem address := by
    intro address free
    rw [memC, if_neg (show address ≠ cAddr 4064 from free 4064 (by norm_num) (by norm_num)),
      if_neg (show address ≠ cAddr 4072 from free 4072 (by norm_num) (by norm_num)),
      if_neg (show address ≠ cAddr 4080 from free 4080 (by norm_num) (by norm_num)),
      if_neg (show address ≠ cAddr 4088 from free 4088 (by norm_num) (by norm_num)), jal0_mem, mem10, jal0_mem]
  have free281 : ∀ p, p + 8 ≤ 4064 → ∀ off, 4064 ≤ off → off < 4096 →
      wordAddress (workSlot 281) p ≠ wordAddress (workSlot 281) off :=
    fun p hp off h1 h2 => wordAddress_ne 281 p off (by decide) (by omega) (by omega) (by omega)
  have x10_8 : s8.getReg .x10 = workSlot dest := by
    rw [regs8 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs67 .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs6 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), regs45 .x10 (by decide) (by decide) (by decide) (by decide),
      regs3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r10]
  -- arithmetic of the two windows
  set Df := shiftedDigit (fun k => dd.getD k 0) D a t with hDfdef
  set Rf := shiftedDigit (fun k => nd.getD k 0) N a t with hRfdef
  have hDf : ∀ j, Df j < B := fun j => Nat.mod_lt _ (by decide)
  have hRf : ∀ j, Rf j < B := fun j => Nat.mod_lt _ (by decide)
  have hDE : ∀ i, E ≤ i → Df i = 0 := by
    intro i hi
    simp only [hDfdef, shiftedDigit, fz]
    rw [if_neg (by omega), if_neg (by omega)]
    simp
  obtain ⟨sdvd, sodd⟩ := divisor_odd_part dd dvalid a hlow w hwdef.symm hw0
  set d' := Dv / 2 ^ (32 * a + t) with hd'
  set q := V / Dv with hqdef
  have Df0 : Df 0 = d' % B := by
    rw [hDfdef, shiftedDigit_eq dd dvalid a t 0 ht, pow_zero, Nat.div_one]
  have Df0odd : Df 0 % 2 = 1 := by
    rw [Df0, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ B)]; exact sodd
  have Df0lt : Df 0 < 2 ^ 32 := hDf 0
  have hE1 : 1 ≤ E := by omega
  have x7_10b : s10b.getReg .x7 = newton (BitVec.ofNat 64 (Df 0)) := by
    rw [regsC .x7 (by decide), jal0_regs, x7_10, jal0_mem,
      show wordAddress (workSlot 281) 16 = wordAddress (workSlot 281) (16 + 8 * 0) from rfl,
      written9 0 (le_refl _) (by omega)]
  have hinv0 : Df 0 * (newton (BitVec.ofNat 64 (Df 0))).toNat % B = 1 := newton_inverse (Df 0) Df0lt Df0odd
  have memD10b : ∀ x < E, s10b.getMem (dAddr x) = BitVec.ofNat 64 (Df x) := by
    intro x hx; rw [mem9b (dAddr x) (free281 (16 + 8 * x) (by omega))]; exact written9 x (Nat.zero_le _) hx
  -- step 9b: pack the divisor and cache the 64-bit inverse
  obtain ⟨s10c, steps10c, run10c, pc10c, memP10c, inv64_10c, pend10c, frame10c, regs10c⟩ :=
    run_cpk Df E _ hE1 (by omega) hDf hDE hinv0 s10b pc10b x13C
      (by rw [regs9b .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x11_8]; rfl)
      x7_10b memD10b
  have regs9c : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 → reg ≠ .x12 → reg ≠ .x13 →
      reg ≠ .x15 → s10c.getReg reg = s8.getReg reg := by
    intro reg h5 h6 h7 h8 h9 h12 h13 h15
    rw [regs10c reg h5 h8 h9 h12 h13 h15, regs9b reg h6 h7 h8 h9 h13 h15]
  have x7_10c : s10c.getReg .x7 = s10b.getReg .x7 :=
    regs10c .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have mem10c : ∀ address, (∀ off, 2064 ≤ off → off < 4096 → address ≠ wordAddress (workSlot 281) off) →
      s10c.getMem address = s10b.getMem address := by
    intro address free
    exact frame10c address (fun j hj => free (2064 + 8 * j) (by omega) (by omega)) (free 4056 (by omega) (by omega))
      (free 4048 (by omega) (by omega))
  have mem9c : ∀ address, (∀ off, 2064 ≤ off → off < 4096 → address ≠ wordAddress (workSlot 281) off) →
      s10c.getMem address = s9.getMem address := by
    intro address free
    rw [mem10c address free, mem9b address (fun off h1 h2 => free off (by omega) h2)]
  have free281c : ∀ p, p + 8 ≤ 2064 → ∀ off, 2064 ≤ off → off < 4096 →
      wordAddress (workSlot 281) p ≠ wordAddress (workSlot 281) off :=
    fun p hp off h1 h2 => wordAddress_ne 281 p off (by decide) (by omega) (by omega) (by omega)
  -- step 10: column setup
  have f11 := hsEnd_fields s10c dest Q E (by omega) pc10c
    (by rw [regs9c .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x10_8])
    (by rw [regs9c .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x11_8]; rfl)
    (by rw [regs9c .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x14_8,
      jal0_regs, regs67 .x11 (by decide) (by decide) (by decide) (by decide) (by decide), x11_6]; rfl)
  have run11 := run_hs s10c pc10c
  let s11 := hsEnd s10c
  obtain ⟨pc11, x9_11, x11_11, x12_11, x14_11, x1_11, mem11, regs11⟩ := f11
  have memD9 : ∀ x < E, s11.getMem (dAddr x) = BitVec.ofNat 64 (Df x) := by
    intro x hx
    rw [mem11, if_neg (ws_ne 281 280 (16 + 8 * x) 0 (by decide) (by decide) (by omega) (by decide) (by decide) |>
      fun h => by rwa [wordAddress_zero] at h), mem9c (dAddr x) (free281c (16 + 8 * x) (by omega))]
    exact written9 x (Nat.zero_le _) hx
  set inv := s11.getReg .x7 with hinvdef
  have invEq : inv = newton (BitVec.ofNat 64 (Df 0)) := by
    rw [hinvdef, regs11 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      x7_10c, x7_10b]
  have hinv : Df 0 * inv.toNat % B = 1 := by
    rw [invEq]; exact newton_inverse (Df 0) Df0lt Df0odd
  have hVq : V / 2 ^ (32 * a + t) = q * d' :=
    shift_quotient V Dv (32 * a + t) dvd sdvd (lt_of_lt_of_le (pow_pos B_pos _) hDge)
  -- step 11: the column loop
  have x3_11 : s11.getReg .x3 = mask32 := by
    rw [regs11 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs9c .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs8 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs67 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), x3_6]
  have x10_11 : s11.getReg .x10 = workSlot dest := by
    rw [regs11 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs9c .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide), x10_8]
  have memR11 : ∀ x, 0 ≤ x → x < Q → s11.getMem (qAddr dest x) = BitVec.ofNat 64 (Rf x) := by
    intro x _ hx
    have n280 : qAddr dest x ≠ workSlot 280 := by
      have := ws_ne dest 280 (16 + 8 * x) 0 (by omega) (by decide) (by omega) (by decide) (by omega)
      rwa [wordAddress_zero] at this
    rw [mem11, if_neg n280,
      mem9c (qAddr dest x) (fun off _ h2 => ws_ne dest 281 (16 + 8 * x) off (by omega) (by decide) (by omega) h2
        (by omega)),
      frame9 (qAddr dest x) (fun i _ hi => ws_ne dest 281 _ _ (by omega) (by decide) (by omega)
      (by omega) (by omega)), mem8]
    exact written7 x (Nat.zero_le _) hx
  have n280 : ∀ a', a' ≠ workSlot 280 → s11.getMem a' = s10c.getMem a' := fun a' h => by rw [mem11, if_neg h]
  have p280 : ∀ k, k ≤ 128 → pAddr k ≠ workSlot 280 := fun k hk => by
    have := pAddr_ne_slot280 k 0 hk (by decide); rwa [wordAddress_zero] at this
  have inv280 : inv64Addr ≠ workSlot 280 := by
    have := ws_ne 281 280 4056 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [wordAddress_zero] at this
  have pend280 : pendAddr ≠ workSlot 280 := by
    have := ws_ne 281 280 4048 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [wordAddress_zero] at this
  obtain ⟨s12, steps12, cycles12, run12, cost12, pc12, x14_12, x1_12, qd12, frame12, regs12⟩ :=
    run_quot Df Rf E Q dest inv d' q hd (by omega) hQpos hE1 (by omega) hDf hRf hDE hinv sodd
      (fun k => shifted_arrVal dd dvalid a t k ht)
      (by rw [hRfdef, shifted_arrVal nd nvalid a t Q ht, hVq]) hqQ s11
      pc11 x3_11 rfl (by rw [x11_11, dAddr, mem9c _ (free281c _ (by omega))]; exact written9 0 (le_refl _) (by omega))
      x12_11 x9_11 x14_11 x1_11
      (fun x hx => memR11 x (Nat.zero_le _) hx) memD9
      (fun k hk => by rw [n280 _ (p280 k (by omega))]; exact memP10c k hk)
      (by rw [n280 _ inv280]; exact inv64_10c) (by rw [n280 _ pend280]; exact pend10c)
  set out1 : ℕ → ℕ := fun x => q / B ^ x % B with hout1
  have outDigits : ∀ x, out1 x < B := fun x => Nat.mod_lt _ B_pos
  have qdig12 : ∀ x, 0 ≤ x → x < Q →
      s12.getMem (wordAddress (workSlot dest) (16 + 8 * x)) = BitVec.ofNat 64 (out1 x) :=
    fun x _ hx => qd12 x hx
  -- digits of the quotient
  have outDigit : ∀ x < Q, out1 x = q / B ^ x % B := fun x _ => rfl
  obtain ⟨len, lenPos, lenQ, qlt, qge⟩ := digit_count q Q hqpos hqQ
  have highZero : ∀ x, len ≤ x → x < Q → out1 x = 0 := by
    intro x h1 h2
    rw [outDigit x h2, Nat.div_eq_of_lt (lt_of_lt_of_le qlt (Nat.pow_le_pow_right B_pos h1))]; rfl
  have topNonzero : out1 (len - 1) ≠ 0 := by
    rw [outDigit _ (by omega)]
    have lo : 1 ≤ q / B ^ (len - 1) := (Nat.one_le_div_iff (pow_pos B_pos _)).mpr qge
    have hi : q / B ^ (len - 1) < B := by
      rw [Nat.div_lt_iff_lt_mul (pow_pos B_pos _), mul_comm, ← pow_succ, show len - 1 + 1 = len by omega]
      exact qlt
    rw [Nat.mod_eq_of_lt hi]; omega
  -- step 12: trim
  have qAddrEq : ∀ x, qAddr dest x = wordAddress (workSlot dest) (16 + 8 * x) := fun _ => rfl
  obtain ⟨s13, run13, pc13, x14_13, mem13, regs13⟩ := run_trim dest (by omega) (Q - len) Q s12 (by omega)
    (by omega) pc12 x14_12
    (by
      intro z hz
      rw [qAddrEq, qdig12 _ (Nat.zero_le _) (by omega), highZero _ (by omega) (by omega)])
    (by
      rw [qAddrEq, qdig12 _ (Nat.zero_le _) (by omega), show Q - 1 - (Q - len) = len - 1 by omega]
      exact ofNat_ne_zero_of_lt _ topNonzero (lt_of_lt_of_le (outDigits _) (by decide)))
  rw [show Q - (Q - len) = len by omega] at x14_13
  -- step 13: store the length and return
  have x10_12 : s12.getReg .x10 = workSlot dest := by
    rw [regs12 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x10_11]
  have x10_13 : s13.getReg .x10 = workSlot dest := by
    rw [regs13 .x10 (by decide) (by decide), x10_12]
  have f14 := lengthEnd_fields s13 dest len (by omega) (by omega) pc13 x10_13 x14_13
  have run14 := run_length s13 dest (by omega) pc13 x10_13
  let s14 := lengthEnd s13
  obtain ⟨pc14, mem14, regs14⟩ := f14
  -- register frame
  have k2 : Keep state s2 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h; exact regs2 reg h13)
  have k3 : Keep s2 s3 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact f3.2.2.2.2.2.2.2 reg h3 h5 h6 h14 h15)
  have k4 : Keep s3 s4 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h; exact regs4 reg h6 h7)
  have k5 : Keep s4 s5 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h; exact regs5 reg h4 h7 h9)
  have k6 : Keep s5 s6 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs6 reg h5 h6 h7 h8 h9 h11 h12 h13 h14 h15)
  have k7 : Keep s6 s7 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs7 reg h6 h8 h9 h13 h15)
  have k8 : Keep s7 s8 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs8 reg h5 h6 h7 h9 h11 h13 h14)
  have k9 : Keep s8 s9 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs9 reg h6 h8 h9 h13 h15)
  have k10 : Keep s9 s10b := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact (regsC reg h13).trans ((jal0_regs _ _ _).trans ((regs10 reg h6 h7 h8 h9).trans (jal0_regs _ _ _))))
  have k10c : Keep s10b s10c := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs10c reg h5 h8 h9 h12 h13 h15)
  have k12 : Keep s10c s12 := by
    intro reg h
    by_cases h1 : reg = .x1
    · subst h1
      rw [x1_12, mem11, if_pos rfl]
    · have ns : ¬ Scratch reg := by
        unfold Scratch
        rcases h with (h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h)|h|h <;> subst h <;> first | decide | exact absurd rfl h1
      obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch ns
      rw [regs12 reg h1 h3 h4 h5 h6 h7 h8 h9 h11 h12 h13 h14 h15, regs11 reg h1 h6 h9 h11 h12 h14]
  have k13 : Keep s12 s13 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs13 reg h13 h14)
  have k14 : Keep s13 s14 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs14 reg h13)
  have keep : Keep state s14 :=
    k2.trans <| k3.trans <| k4.trans <| k5.trans <| k6.trans <| k7.trans <| k8.trans <| k9.trans <|
      k10.trans <| k10c.trans <| k12.trans <| k13.trans k14
  -- memory frame
  have m3 : MemFrame s2 s3 [dest, 280, 281] := by
    intro address outside
    have h0 := outside dest (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    rw [f3.2.2.2.2.2.2.1, regs2 .x10 (by decide), r10, if_neg h0]
  have m7 : MemFrame s6 s7 [dest, 280, 281] := fun address outside =>
    frame7 address (fun i _ _ => outside dest (by simp) _ (by omega))
  have m9 : MemFrame s8 s9 [dest, 280, 281] := fun address outside =>
    frame9 address (fun i _ _ => outside 281 (by simp) _ (by omega))
  have m11 : MemFrame s10c s11 [dest, 280, 281] := by
    intro address outside
    have h0 := outside 280 (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    rw [mem11, if_neg h0]
  have m12 : MemFrame s11 s12 [dest, 280, 281] := fun address outside =>
    frame12 address (fun x _ => outside dest (by simp) _ (by omega))
      (fun off _ h2 => outside 280 (by simp) off h2)
  have m14 : MemFrame s13 s14 [dest, 280, 281] := by
    intro address outside
    have h8 := outside dest (by simp) 8 (by decide)
    unfold wordAddress at h8
    rw [mem14, if_neg h8]
  have memFrame : MemFrame state s14 [dest, 280, 281] :=
    (MemFrame.of_eq mem2).trans <| m3.trans <| (MemFrame.of_eq mem4).trans <| (MemFrame.of_eq mem5).trans <|
      (MemFrame.of_eq mem6).trans <| m7.trans <| (MemFrame.of_eq mem8).trans <| m9.trans <|
      (show MemFrame s9 s10b [dest, 280, 281] from fun address outside =>
        mem9b address (fun off _ h2 => outside 281 (by simp) off h2)).trans <|
      (show MemFrame s10b s10c [dest, 280, 281] from fun address outside =>
        mem10c address (fun off _ h2 => outside 281 (by simp) off h2)).trans <| m11.trans <| m12.trans <|
      (MemFrame.of_eq mem13).trans m14
  -- the stored quotient
  have destNe8 : ∀ off, off < 4096 → off ≠ 8 → wordAddress (workSlot dest) off ≠ workSlot dest + 8#64 := by
    intro off hoff hne
    have := wordAddress_ne dest off 8 (by omega) (by omega) (by decide) hne
    unfold wordAddress at this ⊢; exact this
  have destNe0 : ∀ index off, index < 288 → off < 4096 → (index ≠ dest ∨ off ≠ 0) →
      workSlot dest ≠ wordAddress (workSlot index) off := by
    intro index off hi hoff h
    by_cases hid : index = dest
    · subst hid
      rcases h with h | h
      · exact absurd rfl h
      · have := wordAddress_ne index 0 off (by omega) (by decide) (by omega) (Ne.symm h)
        rwa [wordAddress_zero] at this
    · have := ws_ne dest index 0 off (by omega) hi (by decide) hoff (Ne.symm hid)
      rwa [wordAddress_zero] at this
  have sign14 : s14.getMem (workSlot dest) = if negative then 1 else 0 := by
    have ne8 := destNe8 0 (by decide) (by decide)
    rw [wordAddress_zero] at ne8
    rw [mem14, if_neg ne8, mem13,
      frame12 (workSlot dest) (fun x _ => destNe0 dest _ (by omega) (by omega) (Or.inr (by omega)))
        (fun off _ h2 => destNe0 280 off (by decide) h2 (Or.inl (by omega))),
      mem11, if_neg (by have := destNe0 280 0 (by decide) (by decide) (Or.inl (by omega))
                        rwa [wordAddress_zero] at this),
      mem10c _ (fun off _ h2 => destNe0 281 off (by decide) h2 (Or.inl (by omega))),
      mem9b _ (fun off _ h2 => destNe0 281 off (by decide) h2 (Or.inl (by omega))),
      frame9 (workSlot dest) (fun i _ _ => destNe0 281 _ (by decide) (by omega) (Or.inl (by omega))), mem8,
      frame7 (workSlot dest) (fun i _ _ => destNe0 dest _ (by omega) (by omega) (Or.inr (by omega))), mem6, mem45]
    exact sign3
  have len14 : s14.getMem (workSlot dest + 8#64) = BitVec.ofNat 64 len := by rw [mem14, if_pos rfl]
  have dlenEq : (digitList out1 0 len).length = len := digitList_length _ _ _
  have stored : Stores s14 (workSlot dest) negative (digitList out1 0 len) := by
    refine ⟨sign14, ?_, ?_, digitList_valid out1 outDigits 0 len, ?_, ?_, ?_⟩
    · rw [dlenEq]; exact len14
    · rw [dlenEq]; show len ≤ 256; omega
    · intro h; have := dlenEq; rw [h] at this; simp at this; omega
    · intro _
      rw [List.getLast!_eq_getLast?_getD, List.getLast?_eq_getElem?,
        List.getElem?_eq_getElem (by rw [dlenEq]; omega), Option.getD_some, digitList_getElem, dlenEq, zero_add]
      exact topNonzero
    · intro i
      have hi : i.val < len := lt_of_lt_of_eq i.isLt dlenEq
      show s14.getMem (wordAddress (workSlot dest) (16 + 8 * i.val)) = BitVec.ofNat 64 (digitList out1 0 len)[i.val]
      rw [digitList_getElem, zero_add]
      rw [mem14, if_neg (destNe8 _ (by omega) (by omega)), mem13, qdig12 _ (Nat.zero_le _) (by omega)]
  have value : limbValue (digitList out1 0 len) = V / Dv := by
    rw [digitList_value, winVal_zero_start,
      arrVal_congr out1 (fun i => q / B ^ i % B) len (fun j hj => outDigit j (by omega)), arrVal_digits,
      Nat.mod_eq_of_lt qlt]
  have run := run1.thenDo <| run2.thenDo <| run3.thenDo <| run4.thenDo <| run5.thenDo <| run6.thenDo <|
    run7.thenDo <| runJ1.thenDo <| run8.thenDo <| run9.thenDo <| runJ2.thenDo <| run10.thenDo <|
    runJ3.thenDo <| run10c.thenDo <| run11.thenDo <| run12.thenDo <|
    run13.thenDo run14
  refine ⟨s14, _, _, run, ?_, digitList out1 0 len, stored, value, ?_, keep, memFrame, ?_⟩
  · have lenLow : N - D ≤ len := quot_len_low V Dv N D len hVge (limbValue_lt_pow dd dvalid)
      (lt_of_lt_of_le (pow_pos B_pos _) hDge) hDN qlt
    unfold exactDivCycles
    have : a < D := haD
    have := hCycles_monoE (show E ≤ D by omega) Q
    omega
  · rw [pc14, ← regs14 .x1 (by decide), keep .x1 (Or.inr (Or.inl rfl))]
  · have h281 : ∀ off, off + 8 ≤ 4096 →
        s14.getMem (wordAddress (workSlot 281) off) = s10c.getMem (wordAddress (workSlot 281) off) := by
      intro off hoff
      have n8 := ws_ne 281 dest off 8 (by decide) (by omega) (by omega) (by decide) (by omega)
      have n280 := ws_ne 281 280 off 0 (by decide) (by decide) (by omega) (by decide) (by decide)
      rw [wordAddress_zero] at n280
      rw [mem14, if_neg (fun h => n8 (by rw [h]; rfl)), mem13,
        frame12 _ (fun x hx => ws_ne 281 dest off (16 + 8 * x) (by decide) (by omega) (by omega) (by omega)
          (by omega)) (fun off' _ h2 => ws_ne 281 280 off off' (by decide) (by decide) (by omega) h2 (by decide)), mem11, if_neg n280]
    have cne : ∀ p q, p ≠ q → p ≤ 4096 → q ≤ 4096 → wordAddress (workSlot 281) p ≠ cAddr q :=
      fun p q h hp hq => wordAddress_ne 281 p q (by decide) hp hq h
    have c10 : ∀ off, 4064 ≤ off → off < 4096 →
        s10c.getMem (wordAddress (workSlot 281) off) = s10b.getMem (wordAddress (workSlot 281) off) :=
      fun off h1 h2 => frame10c _
        (fun j hj => wordAddress_ne 281 _ _ (by decide) (by omega) (by omega) (by omega))
        (wordAddress_ne 281 _ _ (by decide) (by omega) (by decide) (by omega))
        (wordAddress_ne 281 _ _ (by decide) (by omega) (by decide) (by omega))
    refine ⟨a, haD, hlow, hwne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx
      rw [h281 _ (by omega), mem9c _ (free281c _ (by omega))]
      exact written9 x (Nat.zero_le _) hx
    · show s14.getMem (wordAddress (workSlot 281) 4088) = _
      have self : wordAddress (workSlot 281) 4088 = cAddr 4088 := rfl
      rw [h281 _ (by norm_num), c10 _ (by norm_num) (by norm_num), memC, if_neg (cne 4088 4064 (by decide) (by decide) (by decide)),
        if_neg (cne 4088 4072 (by decide) (by decide) (by decide)),
        if_neg (cne 4088 4080 (by decide) (by decide) (by decide)), if_pos self,
        regs10a .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs8 .x4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs67 .x4 (by decide) (by decide) (by decide) (by decide) (by decide), x4_6]
    · show s14.getMem (wordAddress (workSlot 281) 4080) = _
      have self : wordAddress (workSlot 281) 4080 = cAddr 4080 := rfl
      rw [h281 _ (by norm_num), c10 _ (by norm_num) (by norm_num), memC, if_neg (cne 4080 4064 (by decide) (by decide) (by decide)),
        if_neg (cne 4080 4072 (by decide) (by decide) (by decide)), if_pos self,
        regs10a .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs8 .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
        regs67 .x12 (by decide) (by decide) (by decide) (by decide) (by decide), x12_6]
    · show s14.getMem (wordAddress (workSlot 281) 4072) = _
      have self : wordAddress (workSlot 281) 4072 = cAddr 4072 := rfl
      rw [h281 _ (by norm_num), c10 _ (by norm_num) (by norm_num), memC, if_neg (cne 4072 4064 (by decide) (by decide) (by decide)), if_pos self,
        jal0_regs, x7_10, jal0_mem,
        show wordAddress (workSlot 281) 16 = wordAddress (workSlot 281) (16 + 8 * 0) from rfl,
        written9 0 (le_refl _) (by omega)]
    · show s14.getMem (wordAddress (workSlot 281) 4064) = _
      have self : wordAddress (workSlot 281) 4064 = cAddr 4064 := rfl
      rw [h281 _ (by norm_num), c10 _ (by norm_num) (by norm_num), memC, if_pos self,
        regs10a .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), x11_8]
    · intro k hk
      exact (h281 (2064 + 8 * k) (by omega)).trans (memP10c k hk)
    · show _ * (s14.getMem (wordAddress (workSlot 281) 4056)).toNat % _ = 1
      rw [h281 _ (by norm_num)]; exact inv64_10c
    · show s14.getMem (wordAddress (workSlot 281) 4048) = _
      rw [h281 _ (by norm_num)]; exact pend10c

end HermiteSVP.RiscvCandidate.ExactDiv
