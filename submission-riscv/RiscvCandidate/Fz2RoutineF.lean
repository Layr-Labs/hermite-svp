import RiscvCandidate.Fz2RoutineE

/-!
Mid fused later-row routine, part F: the whole routine `R4` (image words 3944..4176):
`(σ₁·X·Y + σ₂·U·V) / D` for `X, Y, U, V < 2^128` and a one-word divisor, stored at `dst`.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem run_bgeu_taken (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.BGEU rs1 rs2 offset)))
    (notLess : BitVec.ult (state.getReg rs1) (state.getReg rs2) = false) :
    Runs Program.image state (state.setPC (state.pc + signExtend13 offset)) 1 1 := by
  have h := Runs.ordinary (fetch_fast _ state index _ bounded pc decoded)
    (next := state.setPC (state.pc + signExtend13 offset)) (by
      simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, notLess])
  simpa [instructionCycles] using h

theorem run_bgeu_fall (state : State) (index : Nat) (rs1 rs2 : Reg) (offset : BitVec 13)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * index)) (bounded : index < 2 ^ 40)
    (decoded : (fastCode (index)).bind decodeInstruction = some (.base (.BGEU rs1 rs2 offset)))
    (less : BitVec.ult (state.getReg rs1) (state.getReg rs2) = true) :
    Runs Program.image state (state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) 1 1 := by
  have h := Runs.ordinary (fetch_fast _ state index _ bounded pc decoded)
    (next := state.setPC (BitVec.ofNat 64 (4096 + 4 * (index + 1)))) (by
      simp only [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, less,
        not_true_eq_false, ↓reduceIte, pc]
      congr 2
      rw [show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, BitVec.ofNat_add_ofNat]; congr 1)
  simpa [instructionCycles] using h

/-- Routine contract of `R4`: like `RoutineOut`, but the product scratch words of slot 280 and `x8`
are also clobbered. -/
structure RoutineOut4 (s f : State) (dst : Nat) (value : Int) : Prop where
  pc : f.pc = s.getReg .x1 &&& ~~~(1#64)
  stored : StoresInt f (workSlot dst) value
  mem : ∀ address, (∀ off < 4096, address ≠ wordAddress (workSlot dst) off) → ¬ TempWord address →
    f.getMem address = s.getMem address
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x8 → reg ≠ .x11 →
    reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → f.getReg reg = s.getReg reg

/-- Word `i` of a shifted five-word value. -/
theorem shifted_word (lo hi rest t : Nat) (hlo : lo < 2 ^ 64) (hhi : hi < 2 ^ 64) (ht : t < 64) (M : Nat)
    (hM : M = lo + hi * 2 ^ 64 + rest * 2 ^ 128) :
    (BitVec.ofNat 64 lo >>> ((BitVec.ofNat 64 t).toNat % 64) +
      ((BitVec.ofNat 64 hi <<< (1 : BitVec 6).toNat) <<< ((BitVec.ofNat 64 (63 - t)).toNat % 64))) =
    BitVec.ofNat 64 (M / 2 ^ t % 2 ^ 64) := by
  rw [window2 lo hi t hlo hhi ht, window_hi lo hi rest t hlo ht, hM]

theorem tw_ne (k : BitVec 12) (hk : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120) : ¬ TempWord (workSlot 280 + signExtend12 k) := by
  unfold TempWord; rcases hk with rfl | rfl | rfl | rfl <;> decide

set_option maxRecDepth 100000 in
theorem run_routine4 (s : State) (c X Y U V : Nat) (hc : c ≤ 1) (s1 s2 : Bool)
    (hX : X < 2 ^ 128) (hY : Y < 2 ^ 128) (hU : U < 2 ^ 128) (hV : V < 2 ^ 128) (dst D t : Nat) (hd : dst < 288)
    (inv : BitVec 64)
    (hD : 0 < D) (hD64 : D < 2 ^ 64) (ht : t < 64) (hdvd : 2 ^ t ∣ D)
    (hinv : D / 2 ^ t * inv.toNat % 2 ^ 64 = 1) (hN : (D : Int) ∣ sv s1 (X * Y) + sv s2 (U * V))
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3944))
    (r9 : s.getReg .x9 = workSlot dst)
    (r10 : s.getReg .x10 = wordAddress (workSlot 280) (16 * c))
    (r15 : s.getReg .x15 = workSlot 280)
    (r7 : s.getReg .x7 = signWordOf s1) (r8 : s.getReg .x8 = signWordOf s2)
    (mX0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 0) = BitVec.ofNat 64 (X % 2 ^ 64))
    (mX1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 8) = BitVec.ofNat 64 (X / 2 ^ 64))
    (mY0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 16) = BitVec.ofNat 64 (Y % 2 ^ 64))
    (mY1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 24) = BitVec.ofNat 64 (Y / 2 ^ 64))
    (mU0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 32) = BitVec.ofNat 64 (U % 2 ^ 64))
    (mU1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 40) = BitVec.ofNat 64 (U / 2 ^ 64))
    (mV0 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 48) = BitVec.ofNat 64 (V % 2 ^ 64))
    (mV1 : s.getMem (wordAddress (workSlot 280) (16 * c) + signExtend12 56) = BitVec.ofNat 64 (V / 2 ^ 64))
    (d0 : s.getMem (workSlot 280 + signExtend12 96) = BitVec.ofNat 64 D)
    (d1 : s.getMem (workSlot 280 + signExtend12 104) = BitVec.ofNat 64 t)
    (d2 : s.getMem (workSlot 280 + signExtend12 112) = BitVec.ofNat 64 (63 - t))
    (d3 : s.getMem (workSlot 280 + signExtend12 120) = inv) :
    ∃ fin steps cycles, Runs Program.image s fin steps cycles ∧ cycles ≤ 263 ∧
      (((sv s1 (X * Y) + sv s2 (U * V)) / D).natAbs < 2 ^ 128 → cycles ≤ 197) ∧
      RoutineOut4 s fin dst ((sv s1 (X * Y) + sv s2 (U * V)) / D) := by
  obtain ⟨f0, k0, c0, run0, c0le, num⟩ :=
    run_num4 s c X Y U V hc s1 s2 hX hY hU hV pc r10 r15 r7 r8 mX0 mX1 mY0 mY1 mU0 mU1 mV0 mV1
  set N := sv s1 (X * Y) + sv s2 (U * V)
  obtain ⟨S, x7S, valS⟩ := num.sign
  have keep0 : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → f0.getReg r = s.getReg r := num.regs
  -- the numerator and quotient
  set M := num5 f0
  set w0 := (f0.getReg .x3).toNat
  set w1 := (f0.getReg .x5).toNat
  set w2 := (f0.getReg .x6).toNat
  set w3 := (f0.getReg .x13).toNat
  set w4 := (f0.getReg .x8).toNat
  have hw0 : w0 < 2 ^ 64 := (f0.getReg .x3).isLt
  have hw1 : w1 < 2 ^ 64 := (f0.getReg .x5).isLt
  have hw2 : w2 < 2 ^ 64 := (f0.getReg .x6).isLt
  have hw3 : w3 < 2 ^ 64 := (f0.getReg .x13).isLt
  have hw4 : w4 ≤ 1 := num.top
  have Mdef : M = w0 + w1 * 2 ^ 64 + w2 * 2 ^ 128 + w3 * 2 ^ 192 + w4 * 2 ^ 256 := rfl
  have dvdM : D ∣ M := by
    have := Int.natAbs_dvd_natAbs.mpr hN; rw [← valS, natAbs_sv] at this; simpa using this
  obtain ⟨q, hq⟩ := dvdM
  have hqD : M = q * D := by rw [hq]; ring
  have Mlt : M < 2 ^ 257 := by omega
  have qle : q ≤ M := by rw [hqD]; exact Nat.le_mul_of_pos_right q hD
  obtain ⟨o, ho⟩ := hdvd
  have hpos : 0 < 2 ^ t := by positivity
  have hodd : D / 2 ^ t = o := by rw [ho]; exact Nat.mul_div_cancel_left o hpos
  have olt : o < 2 ^ 64 := by rw [← hodd]; exact lt_of_le_of_lt (Nat.div_le_self _ _) hD64
  have opos : 0 < o := by rcases Nat.eq_zero_or_pos o with h | h
                          · rw [h, mul_zero] at ho; omega
                          · exact h
  have hinv' : o * inv.toNat % 2 ^ 64 = 1 := by rw [← hodd]; exact hinv
  have hA : M / 2 ^ t = q * o := by
    rw [hqD, ho, show q * (2 ^ t * o) = q * o * 2 ^ t by ring, Nat.mul_div_cancel _ hpos]
  have Alt : q * o < 2 ^ 257 := by rw [← hA]; exact lt_of_le_of_lt (Nat.div_le_self _ _) Mlt
  -- the window step
  have tw : ∀ k : BitVec 12, (k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120) →
      f0.getMem (workSlot 280 + signExtend12 k) = s.getMem (workSlot 280 + signExtend12 k) :=
    fun k hk => num.mem _ (tw_ne k hk)
  obtain ⟨pcW, x3W, x5W, x6W, x13W, x8W, x12W, x4W, x15W, memW, regsW⟩ :=
    rWEnd_fields f0 _ _ _ _ _ _ _ _ _ (ofT _) (ofT _) (ofT _) (ofT _) (ofT _)
      (by rw [tw 96 (by simp), d0]) (by rw [tw 104 (by simp), d1]) (by rw [tw 112 (by simp), d2])
      (by rw [tw 120 (by simp), d3])
  have runW := run_rW f0 num.pc
  set f1 := rWEnd f0
  have shT : (BitVec.ofNat 64 t).toNat % 64 = t := by rw [BitVec.toNat_ofNat]; omega
  have W0 : f1.getReg .x3 = BitVec.ofNat 64 (q * o % 2 ^ 64) := by
    rw [x3W, shifted_word w0 w1 (w2 + w3 * 2 ^ 64 + w4 * 2 ^ 128) t hw0 hw1 ht M (by rw [Mdef]; ring), hA]
  have W1 : f1.getReg .x5 = BitVec.ofNat 64 (q * o / 2 ^ 64 % 2 ^ 64) := by
    rw [x5W, shifted_word w1 w2 (w3 + w4 * 2 ^ 64) t hw1 hw2 ht (M / 2 ^ 64) (by rw [Mdef]; omega),
      Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul, hA]
  have W2 : f1.getReg .x6 = BitVec.ofNat 64 (q * o / 2 ^ 128 % 2 ^ 64) := by
    rw [x6W, shifted_word w2 w3 w4 t hw2 hw3 ht (M / 2 ^ 128) (by rw [Mdef]; omega),
      Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul, hA]
  have W3 : f1.getReg .x13 = BitVec.ofNat 64 (q * o / 2 ^ 192 % 2 ^ 64) := by
    rw [x13W, shifted_word w3 w4 0 t hw3 (by omega) ht (M / 2 ^ 192) (by rw [Mdef]; omega),
      Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul, hA]
  have W4 : f1.getReg .x8 = BitVec.ofNat 64 (q * o / 2 ^ 256) := by
    rw [x8W]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, shT, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w4 < 2 ^ 64),
      Nat.shiftRight_eq_div_pow, ← hA, Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul,
      show M / 2 ^ 256 = w4 by rw [Mdef]; omega, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (by omega))]
  have Wo : f1.getReg .x12 = BitVec.ofNat 64 o := by
    rw [x12W]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, shT, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hD64,
      Nat.shiftRight_eq_div_pow, hodd, Nat.mod_eq_of_lt olt]
  have pcW' : f1.pc = BitVec.ofNat 64 (4096 + 4 * 4073) := by rw [pcW, num.pc]; decide
  have keepW : ∀ r, r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x8 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x13 → r ≠ .x14 → r ≠ .x15 → f1.getReg r = s.getReg r := by
    intro r a b c d e f g h i j k
    rw [regsW r a b c d f g h i j k, keep0 r a b c d e f g h i j k]
  have x7W : f1.getReg .x7 = signWordOf S := by
    rw [regsW .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide), x7S]
  have x9W : f1.getReg .x9 = workSlot dst := by
    rw [keepW .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide), r9]
  have x1W : f1.getReg .x1 = s.getReg .x1 := keepW .x1 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- the value
  have value : N / D = sv S q := by rw [← valS, hqD, sv_div S q D hD]
  have natAbsQ : (N / D).natAbs = q := by rw [value, natAbs_sv]
  have lift : ∀ (g fin : State), (∀ r, g.getReg r = f1.getReg r) → (∀ a, g.getMem a = f1.getMem a) →
      TailOut g fin dst (sv S q) → RoutineOut4 s fin dst (N / D) := by
    intro g fin hr hm h
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h.pc, hr, x1W]
    · rw [value]; exact h.stored
    · intro a o nt; rw [h.mem a o, hm, memW, num.mem a nt]
    · intro reg a b c d e f g' h' i j k; rw [h.regs reg a b c d e f g' h' i j k, hr, keepW reg a b c d e f g' h' i j k]
  by_cases small : q < 2 ^ 128
  · -- short path
    have qoLt : q * o < o * 2 ^ 128 := by rw [mul_comm q o]; exact Nat.mul_lt_mul_of_pos_left small opos
    have z3 : q * o / 2 ^ 192 % 2 ^ 64 = 0 := by
      have : q * o < 2 ^ 192 := lt_of_lt_of_le qoLt (by
        calc o * 2 ^ 128 ≤ 2 ^ 64 * 2 ^ 128 := Nat.mul_le_mul_right _ olt.le
          _ = 2 ^ 192 := by norm_num)
      rw [Nat.div_eq_of_lt this, Nat.zero_mod]
    have z4 : q * o / 2 ^ 256 = 0 := Nat.div_eq_of_lt (by omega)
    have x15z : f1.getReg .x15 = 0#64 := by rw [x15W, W3, W4, z3, z4]; rfl
    have runB := ExactDiv.run_bne_fall f1 4073 .x15 .x0 116 pcW' (by decide) rfl (by rw [x15z, reg_zero])
    set f2 := f1.setPC (BitVec.ofNat 64 (4096 + 4 * (4073 + 1)))
    have lessO : q * o / 2 ^ 128 % 2 ^ 64 < o := by
      have : q * o / 2 ^ 128 < o := by
        apply Nat.div_lt_of_lt_mul; rw [mul_comm (2 ^ 128) o]; exact qoLt
      omega
    have ult : BitVec.ult (f2.getReg .x6) (f2.getReg .x12) = true := by
      rw [reg_pc, reg_pc, W2, Wo]
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt olt, decide_eq_true_eq]; exact lessO
    have runC := run_bgeu_fall f2 4074 .x6 .x12 112 rfl (by decide) rfl ult
    set f3 := f2.setPC (BitVec.ofNat 64 (4096 + 4 * (4074 + 1)))
    have e3 : ∀ r, f3.getReg r = f1.getReg r := fun r => by rw [reg_pc, reg_pc]
    obtain ⟨fin, runT, out⟩ := short4_tail f3 dst hd q o inv S small olt hinv' rfl
      (by rw [e3, W0]) (by rw [e3, W1]) (by rw [e3, Wo]) (by rw [e3, x4W]) (by rw [e3, x7W]) (by rw [e3, x9W])
    refine ⟨fin, _, _, (run0.thenDo runW).thenDo ((runB.thenDo runC).thenDo runT), by omega, fun _ => by omega,
      lift f3 fin e3 (fun a => by rw [mem_pc, mem_pc]) out⟩
  · -- long path
    have reach : ∃ f3 k3 c3, Runs Program.image f1 f3 k3 c3 ∧ c3 ≤ 2 ∧ f3.pc = BitVec.ofNat 64 (4096 + 4 * 4102) ∧
        (∀ reg, f3.getReg reg = f1.getReg reg) ∧ (∀ a, f3.getMem a = f1.getMem a) := by
      by_cases z : f1.getReg .x15 = 0#64
      · have runB := ExactDiv.run_bne_fall f1 4073 .x15 .x0 116 pcW' (by decide) rfl (by rw [z, reg_zero])
        set f2 := f1.setPC (BitVec.ofNat 64 (4096 + 4 * (4073 + 1)))
        have notLess : BitVec.ult (f2.getReg .x6) (f2.getReg .x12) = false := by
          rw [reg_pc, reg_pc, W2, Wo]
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt olt, decide_eq_false_iff_not, not_lt]
          rw [x15W, W3, W4] at z
          have z' : q * o / 2 ^ 192 % 2 ^ 64 % 2 ^ 64 = 0 ∧ q * o / 2 ^ 256 % 2 ^ 64 = 0 := by
            have := congrArg BitVec.toNat z
            rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
            exact Nat.or_eq_zero_iff.mp this
          by_contra hlt; push Not at hlt
          apply small
          have h192 : q * o < 2 ^ 192 := by
            have := z'.1; have := z'.2
            rw [Nat.mod_mod] at *
            omega
          have : q * o < o * 2 ^ 128 := by
            have : q * o / 2 ^ 128 < o := by omega
            have := Nat.lt_mul_of_div_lt this (by positivity : 0 < 2 ^ 128)
            linarith
          by_contra hq; push Not at hq
          have : o * 2 ^ 128 ≤ o * q := Nat.mul_le_mul_left o hq
          linarith [mul_comm q o]
        have runC := run_bgeu_taken f2 4074 .x6 .x12 112 rfl (by decide) rfl notLess
        refine ⟨_, _, _, runB.thenDo runC, le_refl _, ?_, fun reg => by rw [reg_pc, reg_pc], fun a => by rw [mem_pc, mem_pc]⟩
        show f2.pc + signExtend13 112 = _
        rw [show f2.pc = BitVec.ofNat 64 (4096 + 4 * (4073 + 1)) from rfl]; decide
      · have runB := ExactDiv.run_bne_taken f1 4073 .x15 .x0 116 pcW' (by decide) rfl (by rw [reg_zero]; exact z)
        refine ⟨_, _, _, runB, by norm_num, ?_, fun reg => by rw [reg_pc], fun a => by rw [mem_pc]⟩
        show f1.pc + signExtend13 116 = _; rw [pcW']; decide
    obtain ⟨f3, k3, c3, run3, c3le, pc3, regs3, mem3⟩ := reach
    obtain ⟨fin, runT, out⟩ := long4_tail f3 dst hd q o inv S (by omega) (by omega) olt hinv' pc3
      (by rw [regs3, W0]) (by rw [regs3, W1]) (by rw [regs3, W2]) (by rw [regs3, W3]) (by rw [regs3, W4])
      (by rw [regs3, Wo]) (by rw [regs3, x4W]) (by rw [regs3, x7W]) (by rw [regs3, x9W])
    refine ⟨fin, _, _, (run0.thenDo runW).thenDo (run3.thenDo runT), by omega, fun h => absurd ?_ small,
      lift f3 fin regs3 mem3 out⟩
    rw [natAbsQ] at h; exact h

end HermiteSVP.RiscvCandidate.Fz
