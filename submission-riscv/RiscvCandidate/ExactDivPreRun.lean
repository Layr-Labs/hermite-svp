import RiscvCandidate.ExactDivPreCode
import RiscvCandidate.ExactDivQf

/-!
The prepared exact-division entry at image index 2363: correctness of the stored
quotient, the workspace effect and the cycle bound, given the cached divisor data
(`PreparedDigits`) of an earlier full division by the same divisor.
-/
namespace HermiteSVP.RiscvCandidate.ExactDiv

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MainExecution ExactDivMath
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Cycle bound of one prepared exact division with divisor length `D` and quotient window `Q`. -/
def exactDivPreCycles (D Q : Nat) : Nat := if Q ≤ 2 then 57 else 71 + 10 * Q + hCycles D Q

theorem run_exactDivPre_main (state : State) (dest num den : Nat) (negative : Bool) (nd dd : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 3291))
    (r10 : state.getReg .x10 = workSlot dest) (r11 : state.getReg .x11 = workSlot num)
    (r12 : state.getReg .x12 = workSlot den)
    (numStored : Stores state (workSlot num) negative nd) (denStored : Stores state (workSlot den) false dd)
    (prepared : PreparedDigits state den dd)
    (hd : dest < 280) (hn : num < 280) (hv : den < 280) (dn : dest ≠ num) (dv : dest ≠ den)
    (nonzero : nd ≠ []) (nonempty : dd ≠ []) (dvd : limbValue dd ∣ limbValue nd) :
    ∃ finish steps cycles, Runs Program.image state finish steps cycles ∧
      cycles ≤ exactDivPreCycles dd.length (preWindow nd dd) ∧
      ∃ digits, Stores finish (workSlot dest) negative digits ∧ limbValue digits = limbValue nd / limbValue dd ∧
      finish.pc = state.getReg .x1 &&& ~~~(1#64) ∧ Keep state finish ∧
      MemFrame state finish [dest, 280] := by
  set N := nd.length with hNdef
  set D := dd.length with hDdef
  set Q := preWindow nd dd with hQdef
  set V := limbValue nd
  set Dv := limbValue dd
  have nmem := stores_digits numStored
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
  obtain ⟨hDN, _, hqpos⟩ := quotient_lengths V Dv N D hVlt hDge hDpos dvd hV0
  obtain ⟨hQpos, hQle, hqQ, _⟩ := preWindow_spec nd dd nvalid dvalid nonzero nonempty
    (denStored.2.2.2.2.2.1 nonempty) (numStored.2.2.2.2.2.1 nonzero) dvd
  have hQN : Q ≤ N := by omega
  obtain ⟨a, haD, hlow, hwne, pdig, c1, c2, c3, c4, c5, c6, c7⟩ := prepared
  set w := dd.getD a 0 with hwdef
  have hwB : w < 2 ^ 32 := by rw [hwdef, ← limbValue_digit dd dvalid a]; exact Nat.mod_lt _ B_pos
  have hw0 : 0 < w := Nat.pos_of_ne_zero hwne
  obtain ⟨ht, _, _, _⟩ := ctzAll_spec w hw0 hwB
  set t := (ctzAll w).2 with htdef
  have haQ : a + Q ≤ N := by omega
  set E := D - a with hEdef
  -- step 1: load the numerator length and branch
  have f1 := preLoad_fields state pc
  have run1 := run_preLoad state num (by omega) pc r11
  let s1 := entryLoad state
  have x13 : s1.getReg .x13 = BitVec.ofNat 64 N := by rw [f1.2.1, r11]; exact numStored.2.1
  have run2 := run_bne_taken s1 3292 .x13 .x0 (BitVec.ofInt 13 8) f1.1 (by decide) rfl (by
    rw [x13, reg_zero]; exact ofNat_ne_zero_of_lt N (by omega) (by omega))
  let s2 := s1.setPC (s1.pc + signExtend13 (BitVec.ofInt 13 8))
  have pc2 : s2.pc = BitVec.ofNat 64 (4096 + 4 * 3294) := by
    show s1.pc + signExtend13 (BitVec.ofInt 13 8) = _; rw [f1.1]; decide
  have regs2 : ∀ reg, reg ≠ .x13 → s2.getReg reg = state.getReg reg := by
    intro reg h; rw [reg_pc, f1.2.2.2 reg h]
  have mem2 : ∀ address, s2.getMem address = state.getMem address := by
    intro address; rw [mem_pc, f1.2.2.1]
  -- step 2: sign, lengths, cached shift and limb address, pointers, extraction call
  have destNe : ∀ index off, index < 288 → index ≠ dest → off < 4096 →
      wordAddress (workSlot index) off ≠ workSlot dest := by
    intro index off hi hne hoff
    have := ws_ne index dest off 0 hi (by omega) hoff (by decide) hne
    rwa [wordAddress_zero] at this
  have f3a := preA1End_fields s2 dest num den N D (by omega) hDN pc2
    (by rw [regs2 .x10 (by decide), r10]) (by rw [regs2 .x11 (by decide), r11])
    (by rw [regs2 .x12 (by decide), r12]) (by rw [reg_pc, x13])
    (by rw [mem2]; exact denStored.2.1)
    (fun h => destNe den 8 (by omega) (Ne.symm dv) (by decide) h)
    (fun h => destNe 281 4088 (by decide) (by omega) (by decide) h)
    (fun h => destNe 281 4080 (by decide) (by omega) (by decide) h)
  have run3a := run_preA1 s2 dest num den (by omega) (by omega) (by omega) pc2
    (by rw [regs2 .x10 (by decide), r10]) (by rw [regs2 .x11 (by decide), r11])
    (by rw [regs2 .x12 (by decide), r12])
  let s3a := preA1End s2
  obtain ⟨pc3a, x3_3a, x4_3a, x6_3a, x7_3a, x13_3a, x14_3a, x15_3a, mem3a, regs3a⟩ := f3a
  have dmem := stores_digits denStored
  have ntopMem : s3a.getMem (wordAddress (workSlot num) (16 + 8 * (N - 1))) = BitVec.ofNat 64 (topLimb nd) := by
    rw [mem3a, if_neg (destNe num _ (by omega) (Ne.symm dn) (by omega)), mem2]
    exact nmem (N - 1) (by omega)
  have dtopMem : s3a.getMem (wordAddress (workSlot den) (16 + 8 * (D - 1))) = BitVec.ofNat 64 (topLimb dd) := by
    rw [mem3a, if_neg (destNe den _ (by omega) (Ne.symm dv) (by omega)), mem2]
    exact dmem (D - 1) (by omega)
  have topN : topLimb nd < 2 ^ 32 := by
    unfold topLimb; rw [← limbValue_digit nd nvalid]; exact Nat.mod_lt _ B_pos
  have topD : topLimb dd < 2 ^ 32 := by
    unfold topLimb; rw [← limbValue_digit dd dvalid]; exact Nat.mod_lt _ B_pos
  have x10_3a : s3a.getReg .x10 = workSlot dest := by
    rw [regs3a .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), regs2 .x10 (by decide), r10]
  have x12_3a : s3a.getReg .x12 = workSlot den := by
    rw [regs3a .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), regs2 .x12 (by decide), r12]
  have f3b := preA2End_fields s3a dest num den N D (topLimb nd) (topLimb dd) (by omega) (by omega) (by omega)
    (by omega) hDN hNcap topN topD pc3a x12_3a x13_3a x14_3a x15_3a ntopMem dtopMem
  have run3b := run_preA2 s3a num den N D (by omega) (by omega) (by omega) hDN hNcap pc3a x12_3a x13_3a x14_3a
  let s3b := preA2End s3a
  obtain ⟨pc3b, x15_3b, x8_3b, mem3b, regs3b⟩ := f3b
  have x15Q : s3b.getReg .x15 = BitVec.ofNat 64 (8 * Q) := x15_3b
  have x8Q : s3b.getReg .x8 = if Q ≤ 2 then 1#64 else 0#64 := x8_3b
  have mem3ab : ∀ address, s3b.getMem address =
      if address = workSlot dest then s2.getMem (workSlot num) else s2.getMem address := by
    intro address; rw [mem3b, mem3a]
  have regs3ab : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s3b.getReg reg = s2.getReg reg := by
    intro reg h3 h4 h5 h6 h7 h8 h9 h11 h13 h14 h15
    rw [regs3b reg h8 h9 h15, regs3a reg h3 h4 h5 h6 h7 h8 h13 h14 h15]
  have x10_3b : s3b.getReg .x10 = workSlot dest := by
    rw [regs3b .x10 (by decide) (by decide) (by decide), x10_3a]
  have k2 : Keep state s2 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h; exact regs2 reg h13)
  by_cases small : Q ≤ 2
  · -- the one-word fast path
    have x3_3b : s3b.getReg .x3 = mask32 := by
      rw [regs3b .x3 (by decide) (by decide) (by decide), x3_3a]
    have x4_3b : s3b.getReg .x4 = BitVec.ofNat 64 t := by
      rw [regs3b .x4 (by decide) (by decide) (by decide), x4_3a, mem2]; exact c1
    have x6_3b : s3b.getReg .x6 = wordAddress (workSlot num) (16 + 8 * a) := by
      rw [regs3b .x6 (by decide) (by decide) (by decide), x6_3a, mem2, c2]; unfold wordAddress
      rw [relocate]
    have x7_3b : s3b.getReg .x7 = wordAddress (workSlot num) (16 + 8 * N) := by
      rw [regs3b .x7 (by decide) (by decide) (by decide), x7_3a]
    have memOut : ∀ address, address ≠ workSlot dest → s3b.getMem address = state.getMem address := by
      intro address h; rw [mem3ab, if_neg h, mem2]
    have nmemF : ∀ k < N, s3b.getMem (wordAddress (workSlot num) (16 + 8 * k)) =
        BitVec.ofNat 64 (nd.getD k 0) := by
      intro k hk; rw [memOut _ (destNe num _ (by omega) (Ne.symm dn) (by omega)), nmem k hk]
    have signF : s3b.getMem (workSlot dest) = if negative then 1 else 0 := by
      rw [mem3ab, if_pos rfl, mem2]; exact numStored.1
    obtain ⟨sdvd, sodd⟩ := divisor_odd_part dd dvalid a hlow w hwdef.symm hw0
    have hVq : V / 2 ^ (32 * a + t) = V / Dv * (Dv / 2 ^ (32 * a + t)) :=
      shift_quotient V Dv (32 * a + t) dvd sdvd (lt_of_lt_of_le (pow_pos B_pos _) hDge)
    have pair0 : pairF (shiftedDigit (fun k => dd.getD k 0) D a t) 0 = Dv / 2 ^ (32 * a + t) % 2 ^ 64 := by
      have := shifted_arrVal dd dvalid a t 2 ht
      simp only [arrVal, pow_zero, pow_one, mul_one, zero_add] at this
      unfold pairF; rw [show 2 * 0 = 0 from rfl, show 2 * 0 + 1 = 1 from rfl, this, B_val]; norm_num; rfl
    have hinvF : Dv / 2 ^ (32 * a + t) * (s3b.getMem (cAddr 4056)).toNat % 2 ^ 64 = 1 := by
      unfold cAddr
      rw [memOut _ (destNe 281 4056 (by decide) (by omega) (by decide)), ← Nat.mod_mul_mod, ← pair0]
      exact c6
    have hWF := qf_window nd nvalid a t ht
    rw [hVq] at hWF
    have hqB : V / Dv < 2 ^ 64 := by
      have := Nat.pow_le_pow_right B_pos small
      rw [show B ^ 2 = 2 ^ 64 by rw [B_val]; norm_num] at this
      exact lt_of_lt_of_le hqQ this
    obtain ⟨fin, runF, digits, storedF, valueF, pcF, keepF, frameF⟩ :=
      run_preFast s3b dest num N a t (V / Dv) (Dv / 2 ^ (32 * a + t)) negative (fun k => nd.getD k 0)
        hd hn dn (by omega) hNcap ht pc3b (by rw [x8Q, if_pos small]) x3_3b x4_3b x6_3b x7_3b x10_3b
        nmemF (fun k hk => by rw [← limbValue_digit nd nvalid k]; exact Nat.mod_lt _ B_pos)
        signF hinvF hWF hqpos hqB
    have k3 : Keep s2 s3b := keep_scratch (fun reg h => by
      obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
      exact regs3ab reg h3 h4 h5 h6 h7 h8 h9 h11 h13 h14 h15)
    have keep := k2.trans (k3.trans keepF)
    have m3 : MemFrame state s3b [dest, 280] := by
      intro address outside
      have h0 := outside dest (by simp) 0 (by decide)
      rw [wordAddress_zero] at h0
      exact memOut address h0
    refine ⟨fin, _, _, run1.thenDo (run2.thenDo ((run3a.thenDo run3b).thenDo runF)), ?_, digits, storedF,
      valueF, ?_, keep, m3.trans frameF⟩
    · unfold exactDivPreCycles; rw [if_pos small]
    · rw [pcF, (k2.trans k3) .x1 (Or.inr (Or.inl rfl))]
  -- the general path: jump to the extraction setup at 3557
  have run4 := run_bne_fall s3b 3317 .x8 .x0 (BitVec.ofInt 13 848) pc3b (by decide) rfl
    (by rw [x8Q, if_neg small, reg_zero])
  let s4 := s3b.setPC (BitVec.ofNat 64 (4096 + 4 * (3317 + 1)))
  have run5 := AddSubWide.run_jal s4 3318 (BitVec.ofInt 21 956) rfl (by decide) rfl
  let s5 := execInstrBr s4 (.JAL .x0 (BitVec.ofInt 21 956))
  have pc5 : s5.pc = BitVec.ofNat 64 (4096 + 4 * 3557) := by
    simp [s5, s4, execInstrBr, MachineState.setPC, signExtend21]
  have regs5 : ∀ reg, s5.getReg reg = s3b.getReg reg := by
    intro reg; cases reg <;> simp [s5, s4, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg]
  have mem5 : ∀ address, s5.getMem address = s3b.getMem address := by
    intro address
    simp [s5, s4, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getMem]
  have f3 := preA3End_fields s5 dest Q (by omega) (by omega) pc5 (by rw [regs5, x10_3b])
    (by rw [regs5, x15Q])
  have run6 := run_preA3 s5 pc5
  have run3 := run3a.thenDo (run3b.thenDo (run4.thenDo (run5.thenDo run6)))
  let s3 := preA3End s5
  obtain ⟨pc3, x5_3, x9_3, x11_3, mem3c, regs3c⟩ := f3
  have regs3 : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x9 →
      reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → s3.getReg reg = s2.getReg reg := by
    intro reg h3 h4 h5 h6 h7 h8 h9 h11 h13 h14 h15
    rw [regs3c reg h5 h9 h11, regs5, regs3ab reg h3 h4 h5 h6 h7 h8 h9 h11 h13 h14 h15]
  have mem3 : ∀ address, s3.getMem address =
      if address = workSlot dest then s2.getMem (workSlot num) else s2.getMem address := by
    intro address; rw [mem3c, mem5, mem3ab]
  have x3_3 : s3.getReg .x3 = mask32 := by
    rw [regs3c .x3 (by decide) (by decide) (by decide), regs5, regs3b .x3 (by decide) (by decide) (by decide),
      x3_3a]
  have x4_3 : s3.getReg .x4 = s2.getMem (cAddr 4088) := by
    rw [regs3c .x4 (by decide) (by decide) (by decide), regs5, regs3b .x4 (by decide) (by decide) (by decide),
      x4_3a]
  have x6_3 : s3.getReg .x6 = s2.getMem (cAddr 4080) - workSlot den + workSlot num := by
    rw [regs3c .x6 (by decide) (by decide) (by decide), regs5, regs3b .x6 (by decide) (by decide) (by decide),
      x6_3a]
  have x7_3 : s3.getReg .x7 = wordAddress (workSlot num) (16 + 8 * N) := by
    rw [regs3c .x7 (by decide) (by decide) (by decide), regs5, regs3b .x7 (by decide) (by decide) (by decide),
      x7_3a]
  have mem3' : ∀ address, address ≠ workSlot dest → s3.getMem address = state.getMem address := by
    intro address h; rw [mem3, if_neg h, mem2]
  have sign3 : s3.getMem (workSlot dest) = if negative then 1 else 0 := by
    rw [mem3, if_pos rfl, mem2]; exact numStored.1
  have nmem3 : ∀ k < N, s3.getMem (wordAddress (workSlot num) (16 + 8 * k)) =
      BitVec.ofNat 64 (nd.getD k 0) := by
    intro k hk; rw [mem3' _ (destNe num _ (by omega) (Ne.symm dn) (by omega)), nmem k hk]
  have x4t : s3.getReg .x4 = BitVec.ofNat 64 t := by rw [x4_3, mem2]; exact c1
  have x6a : s3.getReg .x6 = wordAddress (workSlot num) (16 + 8 * (a + 0)) := by
    rw [x6_3, mem2, c2]; unfold wordAddress; rw [relocate]; rfl
  -- step 3: extract the numerator window into slot 280
  obtain ⟨s7, run7, pc7, written7, frame7, regs7⟩ :=
    run_extractFast num dest N a t Q (fun k => nd.getD k 0) (by omega) (by omega) (Ne.symm dn) (by omega)
      haQ (by omega) (by omega) ht
      (fun k hk => by rw [← limbValue_digit nd nvalid k]; exact Nat.mod_lt _ B_pos)
      hQpos s3 pc3 nmem3 x3_3 x4t x6a x7_3 (by rw [x9_3]) x11_3
  have pc7' : s7.pc = BitVec.ofNat 64 (4096 + 4 * 3560) := by rw [pc7, x5_3]; decide
  have cacheMem : ∀ off, off < 4096 →
      s7.getMem (wordAddress (workSlot 281) off) = state.getMem (wordAddress (workSlot 281) off) := by
    intro off hoff
    rw [frame7 _ (fun i _ hi => ws_ne 281 dest off (16 + 8 * i) (by decide) (by omega) hoff (by omega)
      (by omega)), mem3' _ (destNe 281 off (by decide) (by omega) hoff)]
  -- step 4: cached inverse and divisor end, jump to the column setup
  obtain ⟨pc10b, x14_10, x7_10, x11_10, mem10, regs10⟩ := preBEnd_fields s7 pc7'
  have run10 := run_preB s7 pc7'
  let s10b := preBEnd s7
  have x10_7 : s7.getReg .x10 = workSlot dest := by
    rw [regs7 .x10 (by decide) (by decide) (by decide) (by decide) (by decide),
      regs3 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide), regs2 .x10 (by decide), r10]
  -- step 5: column setup
  have f11 := hsEnd_fields s10b dest Q E (by omega) pc10b
    (by rw [regs10 .x10 (by decide) (by decide) (by decide) (by decide), x10_7])
    (x11_10.trans ((cacheMem 4064 (by norm_num)).trans c4))
    (by rw [x14_10, regs7 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)]; exact x11_3)
  have run11 := run_hs s10b pc10b
  let s11 := hsEnd s10b
  obtain ⟨pc11, x9_11, x11_11, x12_11, x14_11, x1_11, mem11, regs11⟩ := f11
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
  have memD9 : ∀ x < E, s11.getMem (dAddr x) = BitVec.ofNat 64 (Df x) := by
    intro x hx
    rw [mem11, if_neg (ws_ne 281 280 (16 + 8 * x) 0 (by decide) (by decide) (by omega) (by decide) (by decide) |>
      fun h => by rwa [wordAddress_zero] at h), mem10, dAddr, cacheMem _ (by omega)]
    exact pdig x (by omega)
  set inv := s11.getReg .x7 with hinvdef
  have invEq : inv = newton (BitVec.ofNat 64 (Df 0)) := by
    rw [hinvdef, regs11 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      x7_10]
    exact (cacheMem 4072 (by norm_num)).trans c3
  have hinv : Df 0 * inv.toNat % B = 1 := by
    rw [invEq]; exact newton_inverse (Df 0) Df0lt Df0odd
  have hVq : V / 2 ^ (32 * a + t) = q * d' :=
    shift_quotient V Dv (32 * a + t) dvd sdvd (lt_of_lt_of_le (pow_pos B_pos _) hDge)
  have x3_11 : s11.getReg .x3 = mask32 := by
    rw [regs11 .x3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs10 .x3 (by decide) (by decide) (by decide) (by decide),
      regs7 .x3 (by decide) (by decide) (by decide) (by decide) (by decide), x3_3]
  have x10_11 : s11.getReg .x10 = workSlot dest := by
    rw [regs11 .x10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      regs10 .x10 (by decide) (by decide) (by decide) (by decide), x10_7]
  have memR11 : ∀ x, 0 ≤ x → x < Q → s11.getMem (qAddr dest x) = BitVec.ofNat 64 (Rf x) := by
    intro x _ hx
    have n280 : qAddr dest x ≠ workSlot 280 := by
      have := ws_ne dest 280 (16 + 8 * x) 0 (by omega) (by decide) (by omega) (by decide) (by omega)
      rwa [wordAddress_zero] at this
    rw [mem11, if_neg n280, mem10]
    exact written7 x (Nat.zero_le _) hx
  have p280 : ∀ k, k ≤ 128 → pAddr k ≠ workSlot 280 := fun k hk => by
    have := pAddr_ne_slot280 k 0 hk (by decide); rwa [wordAddress_zero] at this
  have inv280 : inv64Addr ≠ workSlot 280 := by
    have := ws_ne 281 280 4056 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [wordAddress_zero] at this
  have pend280 : pendAddr ≠ workSlot 280 := by
    have := ws_ne 281 280 4048 0 (by decide) (by decide) (by decide) (by decide) (by decide)
    rwa [wordAddress_zero] at this
  have c6' : pairF Df 0 * (s7.getMem (wordAddress (workSlot 281) 4056)).toNat % 2 ^ 64 = 1 := by
    rw [cacheMem 4056 (by norm_num)]; exact c6
  obtain ⟨s12, steps12, cycles12, run12, cost12, pc12, x14_12, x1_12, qd12, frame12, regs12⟩ :=
    run_quot Df Rf E Q dest inv d' q hd (by omega) hQpos hE1 (by omega) hDf hRf hDE hinv sodd
      (fun k => shifted_arrVal dd dvalid a t k ht)
      (by rw [hRfdef, shifted_arrVal nd nvalid a t Q ht, hVq]) hqQ s11
      pc11 x3_11 rfl (by rw [x11_11, mem10, dAddr, cacheMem _ (by norm_num)]; exact pdig 0 (by omega))
      x12_11 x9_11 x14_11 x1_11
      (fun x hx => memR11 x (Nat.zero_le _) hx) memD9
      (fun k hk => by
        rw [mem11, if_neg (p280 k (by omega)), mem10]
        exact (cacheMem (2064 + 8 * k) (by omega)).trans (c5 k (by omega)))
      (by rw [mem11, if_neg inv280, mem10]; exact c6')
      (by rw [mem11, if_neg pend280, mem10]; exact (cacheMem 4048 (by norm_num)).trans c7)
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
  have k3 : Keep s2 s3 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs3 reg h3 h4 h5 h6 h7 h8 h9 h11 h13 h14 h15)
  have k7 : Keep s3 s7 := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs7 reg h6 h8 h9 h13 h15)
  have k10 : Keep s7 s10b := keep_scratch (fun reg h => by
    obtain ⟨h3, h4, h5, h6, h7, h8, h9, h11, h12, h13, h14, h15⟩ := notScratch h
    exact regs10 reg h7 h8 h11 h14)
  have k12 : Keep s10b s12 := by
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
    k2.trans <| k3.trans <| k7.trans <| k10.trans <| k12.trans <| k13.trans k14
  -- memory frame
  have m3 : MemFrame state s3 [dest, 280] := by
    intro address outside
    have h0 := outside dest (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    exact mem3' address h0
  have m7 : MemFrame s3 s7 [dest, 280] := fun address outside =>
    frame7 address (fun i _ _ => outside dest (by simp) _ (by omega))
  have m11 : MemFrame s10b s11 [dest, 280] := by
    intro address outside
    have h0 := outside 280 (by simp) 0 (by decide)
    rw [wordAddress_zero] at h0
    rw [mem11, if_neg h0]
  have m12 : MemFrame s11 s12 [dest, 280] := fun address outside =>
    frame12 address (fun x _ => outside dest (by simp) _ (by omega))
      (fun off _ h2 => outside 280 (by simp) off h2)
  have m14 : MemFrame s13 s14 [dest, 280] := by
    intro address outside
    have h8 := outside dest (by simp) 8 (by decide)
    unfold wordAddress at h8
    rw [mem14, if_neg h8]
  have memFrame : MemFrame state s14 [dest, 280] :=
    m3.trans <| m7.trans <| (MemFrame.of_eq mem10).trans <| m11.trans <| m12.trans <|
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
                        rwa [wordAddress_zero] at this), mem10,
      frame7 (workSlot dest) (fun i _ _ => destNe0 dest _ (by omega) (by omega) (Or.inr (by omega)))]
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
  have run := run1.thenDo <| run2.thenDo <| run3.thenDo <| run7.thenDo <| run10.thenDo <| run11.thenDo <|
    run12.thenDo <| run13.thenDo run14
  refine ⟨s14, _, _, run, ?_, digitList out1 0 len, stored, value, ?_, keep, memFrame⟩
  · have lenLow : N - D ≤ len := quot_len_low V Dv N D len hVge (limbValue_lt_pow dd dvalid)
      (lt_of_lt_of_le (pow_pos B_pos _) hDge) hDN qlt
    unfold exactDivPreCycles
    rw [if_neg small]
    have : a < D := haD
    have := hCycles_monoE (show E ≤ D by omega) Q
    omega
  · rw [pc14, ← regs14 .x1 (by decide), keep .x1 (Or.inr (Or.inl rfl))]

end HermiteSVP.RiscvCandidate.ExactDiv
