import RiscvCandidate.FzRoutineA
import RiscvCandidate.AddSubWideCode

/-!
Fused later-row routine, part B: from the routine entry (word 3688) to the quotient test
(word 3723). The numerator `σ₁·X·Y + σ₂·U·V` is left as a sign word in `x7` and a magnitude
`x11 + 2^64·x3 + 2^128·x5`; the divisor data is loaded into `x12..x15`.
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- A signed value from a sign flag and a magnitude. -/
def sv (negative : Bool) (m : Nat) : Int := if negative then -(m : Int) else m

def signWordOf (negative : Bool) : BitVec 64 := if negative then 1#64 else 0#64

/-- The magnitude held in `(x5, x3, x11)`. -/
def numMag (s : State) : Nat :=
  (s.getReg .x11).toNat + (s.getReg .x3).toNat * 2 ^ 64 + (s.getReg .x5).toNat * 2 ^ 128

theorem signWord_eq_iff (a b : Bool) : signWordOf a = signWordOf b ↔ a = b := by
  cases a <;> cases b <;> decide

theorem split128 (P : Nat) (hP : P < 2 ^ 128) :
    (BitVec.ofNat 64 (P % 2 ^ 64)).toNat + (BitVec.ofNat 64 (P / 2 ^ 64)).toNat * 2 ^ 64 = P := by
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_mod, Nat.mod_eq_of_lt (a := P / 2 ^ 64) (by omega)]
  omega

structure NumOut (s f : State) (N : Int) (den sh sh' inv : BitVec 64) : Prop where
  pc : f.pc = BitVec.ofNat 64 (4096 + 4 * 3723)
  sign : ∃ S : Bool, f.getReg .x7 = signWordOf S ∧ sv S (numMag f) = N
  top : (f.getReg .x5).toNat ≤ 1
  den : f.getReg .x12 = den
  sh : f.getReg .x13 = sh
  sh' : f.getReg .x14 = sh'
  inv : f.getReg .x15 = inv
  mem : ∀ address, f.getMem address = s.getMem address
  regs : ∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 →
    reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → f.getReg reg = s.getReg reg

set_option maxRecDepth 100000 in
theorem run_num (s : State) (c X Y U V : Nat) (hc : c ≤ 1) (s1 s2 : Bool)
    (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) (hU : U < 2 ^ 64) (hV : V < 2 ^ 64) (den sh sh' inv : BitVec 64)
    (pc : s.pc = BitVec.ofNat 64 (4096 + 4 * 3688))
    (r10 : s.getReg .x10 = wordAddress (workSlot 280) (8 * c))
    (r15 : s.getReg .x15 = workSlot 280)
    (r7 : s.getReg .x7 = signWordOf s1) (r8 : s.getReg .x8 = signWordOf s2)
    (m0 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 0) = BitVec.ofNat 64 X)
    (m1 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 8) = BitVec.ofNat 64 Y)
    (m2 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 16) = BitVec.ofNat 64 U)
    (m3 : s.getMem (wordAddress (workSlot 280) (8 * c) + signExtend12 24) = BitVec.ofNat 64 V)
    (d0 : s.getMem (workSlot 280 + signExtend12 64) = den)
    (d1 : s.getMem (workSlot 280 + signExtend12 72) = sh)
    (d2 : s.getMem (workSlot 280 + signExtend12 80) = sh')
    (d3 : s.getMem (workSlot 280 + signExtend12 88) = inv) :
    ∃ f steps cycles, Runs Program.image s f steps cycles ∧ cycles ≤ 39 ∧
      NumOut s f (sv s1 (X * Y) + sv s2 (U * V)) den sh sh' inv := by
  have hP1 : X * Y < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hX hY; rw [← pow_add] at this; exact this
  have hP2 : U * V < 2 ^ 128 := by
    have := Nat.mul_lt_mul'' hU hV; rw [← pow_add] at this; exact this
  -- products
  obtain ⟨pc0, x11_0, x3_0, x12_0, x5_0, mem0, regs0⟩ :=
    rz0End_fields s _ X Y U V hX hY hU hV r10 m0 m1 m2 m3
  have run0 := run_rz0 s c hc pc r10
  set s0 := rz0End s
  have pc0' : s0.pc = BitVec.ofNat 64 (4096 + 4 * 3696) := by rw [pc0, pc]; decide
  have x7_0 : s0.getReg .x7 = signWordOf s1 := by
    rw [regs0 .x7 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r7]
  have x8_0 : s0.getReg .x8 = signWordOf s2 := by
    rw [regs0 .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r8]
  have x15_0 : s0.getReg .x15 = workSlot 280 := by
    rw [regs0 .x15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), r15]
  -- the divisor loads, shared by every branch
  have tail : ∀ (t : State) (st ct : Nat) (S : Bool), Runs Program.image s t st ct → ct ≤ 35 →
      t.pc = BitVec.ofNat 64 (4096 + 4 * 3719) → t.getReg .x7 = signWordOf S →
      sv S (numMag t) = sv s1 (X * Y) + sv s2 (U * V) → (t.getReg .x5).toNat ≤ 1 →
      t.getReg .x15 = workSlot 280 → (∀ address, t.getMem address = s.getMem address) →
      (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 →
        reg ≠ .x13 → t.getReg reg = s.getReg reg) →
      ∃ f steps cycles, Runs Program.image s f steps cycles ∧ cycles ≤ 39 ∧
        NumOut s f (sv s1 (X * Y) + sv s2 (U * V)) den sh sh' inv := by
    intro t st ct S runT ctB pcT x7T valT topT x15T memT regsT
    obtain ⟨pcM, x12M, x13M, x14M, x15M, memM, regsM⟩ := rzMEnd_fields t den sh sh' inv x15T
      (by rw [memT, d0]) (by rw [memT, d1]) (by rw [memT, d2]) (by rw [memT, d3])
    have runM := run_rzM t pcT x15T
    refine ⟨rzMEnd t, st + 4, ct + 4, runT.thenDo runM, by omega, ⟨?_, ?_, ?_, x12M, x13M, x14M, x15M, ?_, ?_⟩⟩
    · rw [pcM, pcT]; decide
    · refine ⟨S, ?_, ?_⟩
      · rw [regsM .x7 (by decide) (by decide) (by decide) (by decide), x7T]
      · unfold numMag
        rw [regsM .x11 (by decide) (by decide) (by decide) (by decide),
          regsM .x3 (by decide) (by decide) (by decide) (by decide),
          regsM .x5 (by decide) (by decide) (by decide) (by decide)]
        exact valT
    · rw [regsM .x5 (by decide) (by decide) (by decide) (by decide)]; exact topT
    · intro address; rw [memM, memT]
    · intro reg h3 h4 h5 h6 h7 h11 h12 h13 h14 h15
      rw [regsM reg h12 h13 h14 h15, regsT reg h3 h4 h5 h6 h7 h11 h12 h13]
  by_cases same : s1 = s2
  · -- equal signs: add
    subst same
    have runB := ExactDiv.run_bne_fall s0 3696 .x7 .x8 36 pc0' (by decide) rfl (by rw [x7_0, x8_0])
    set s1' := s0.setPC (BitVec.ofNat 64 (4096 + 4 * (3696 + 1)))
    have pc1 : s1'.pc = BitVec.ofNat 64 (4096 + 4 * 3697) := rfl
    obtain ⟨pcS, valS, memS, regsS⟩ := rzSEnd_fields s1' _ _ _ _
      (by rw [reg_pc, x11_0]) (by rw [reg_pc, x3_0]) (by rw [reg_pc, x12_0]) (by rw [reg_pc, x5_0])
    have runS := run_rzS s1' pc1
    set s2' := rzSEnd s1'
    have pc2 : s2'.pc = BitVec.ofNat 64 (4096 + 4 * 3704) := by rw [pcS, pc1]; decide
    have runJ := AddSubWide.run_jal s2' 3704 60 pc2 (by decide) rfl
    set s3' := execInstrBr s2' (.JAL .x0 60)
    have regs3 : ∀ reg, s3'.getReg reg = s2'.getReg reg := AddSubWide.jal_regs s2' 60
    refine tail s3' _ _ s1 ((run0.thenDo runB).thenDo (runS.thenDo runJ)) (by norm_num [rzSCycles])
      (by rw [AddSubWide.jal_pc, pc2]; decide) ?_ ?_ ?_ ?_ ?_ ?_
    · rw [regs3, regsS .x7 (by decide) (by decide) (by decide) (by decide), reg_pc, x7_0]
    · unfold numMag; rw [regs3, regs3, regs3]
      rw [split128 _ hP1, split128 _ hP2] at valS
      unfold sv; cases s1 <;> simp only [if_true, if_false, Bool.false_eq_true] <;> push_cast <;> omega
    · rw [regs3]
      have : ((s2'.getReg .x11).toNat + (s2'.getReg .x3).toNat * 2 ^ 64 + (s2'.getReg .x5).toNat * 2 ^ 128) < 2 ^ 129 := by
        rw [valS, split128 _ hP1, split128 _ hP2]; omega
      omega
    · rw [regs3, regsS .x15 (by decide) (by decide) (by decide) (by decide), reg_pc, x15_0]
    · intro address; rw [AddSubWide.jal_mem, memS, mem_pc, mem0]
    · intro reg h3 h4 h5 h6 h7 h11 h12 h13
      rw [regs3, regsS reg h3 h5 h11 h12, reg_pc, regs0 reg h3 h4 h5 h6 h11 h12]
  · -- different signs: subtract
    have runB := ExactDiv.run_bne_taken s0 3696 .x7 .x8 36 pc0' (by decide) rfl (by
      rw [x7_0, x8_0]; exact fun h => same ((signWord_eq_iff _ _).mp h))
    set s1' := s0.setPC (s0.pc + signExtend13 36)
    have pc1 : s1'.pc = BitVec.ofNat 64 (4096 + 4 * 3705) := by
      show s0.pc + signExtend13 36 = _; rw [pc0']; decide
    obtain ⟨pcD, valD, topD, memD, regsD⟩ := rzDEnd_fields s1' _ _ _ _
      (by rw [reg_pc, x11_0]) (by rw [reg_pc, x3_0]) (by rw [reg_pc, x12_0]) (by rw [reg_pc, x5_0])
    have e1 := split128 _ hP1; have e2 := split128 _ hP2
    have runD := run_rzD s1' pc1
    set s2' := rzDEnd s1'
    have pc2 : s2'.pc = BitVec.ofNat 64 (4096 + 4 * 3712) := by rw [pcD, pc1]; decide
    have x7_2 : s2'.getReg .x7 = signWordOf s1 := by
      rw [regsD .x7 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x7_0]
    have x8_2 : s2'.getReg .x8 = signWordOf s2 := by
      rw [regsD .x8 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x8_0]
    have x15_2 : s2'.getReg .x15 = workSlot 280 := by
      rw [regsD .x15 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x15_0]
    have opp : s2 = !s1 := by cases s1 <;> cases s2 <;> simp_all
    by_cases borrow : (s2'.getReg .x5).toNat = 0
    · -- no borrow: the magnitude is the difference
      have z : s2'.getReg .x5 = 0#64 := BitVec.eq_of_toNat_eq (by rw [borrow]; rfl)
      have runQ := ExactDiv.run_beq_taken s2' 3712 .x5 .x0 28 pc2 (by decide) rfl (by rw [z, reg_zero])
      set s3' := s2'.setPC (s2'.pc + signExtend13 28)
      refine tail s3' _ _ s1 ((run0.thenDo runB).thenDo (runD.thenDo runQ)) (by norm_num [rzDCycles])
        (by show s2'.pc + signExtend13 28 = _; rw [pc2]; decide) (by rw [reg_pc, x7_2]) ?_
        (by rw [reg_pc, borrow]; omega) (by rw [reg_pc, x15_2]) ?_ ?_
      · unfold numMag; rw [reg_pc, reg_pc, reg_pc, borrow]
        rw [borrow] at valD
        subst opp; unfold sv; cases s1 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true,
          Bool.not_false] <;> push_cast <;> omega
      · intro address; rw [mem_pc, memD, mem_pc, mem0]
      · intro reg h3 h4 h5 h6 h7 h11 h12 h13
        rw [reg_pc, regsD reg h3 h5 h11 h12 h13, reg_pc, regs0 reg h3 h4 h5 h6 h11 h12]
    · -- borrow: negate, and the sign is the second one
      have one : (s2'.getReg .x5).toNat = 1 := by omega
      have nz : s2'.getReg .x5 ≠ s2'.getReg .x0 := by
        rw [reg_zero]; intro h; rw [h] at one; exact absurd one (by decide)
      have runQ := ExactDiv.run_beq_fall s2' 3712 .x5 .x0 28 pc2 (by decide) rfl nz
      set s3' := s2'.setPC (BitVec.ofNat 64 (4096 + 4 * (3712 + 1)))
      have pc3 : s3'.pc = BitVec.ofNat 64 (4096 + 4 * 3713) := rfl
      obtain ⟨pcN, valN, x7N, x5N, memN, regsN⟩ := rzNEnd_fields s3' (s2'.getReg .x11) (s2'.getReg .x3)
        (by rw [reg_pc]) (by rw [reg_pc])
      have runN := run_rzN s3' pc3
      refine tail (rzNEnd s3') _ _ s2 ((run0.thenDo runB).thenDo ((runD.thenDo runQ).thenDo runN))
        (by norm_num [rzDCycles, rzNCycles]) (by rw [pcN, pc3]; decide) (by rw [x7N, reg_pc, x8_2]) ?_
        (by rw [x5N]; decide) (by
          rw [regsN .x15 (by decide) (by decide) (by decide) (by decide) (by decide), reg_pc, x15_2]) ?_ ?_
      · unfold numMag; rw [x5N]
        rw [one] at valD
        have lt : (s2'.getReg .x11).toNat + (s2'.getReg .x3).toNat * 2 ^ 64 < 2 ^ 128 := by
          have := (s2'.getReg .x11).isLt; have := (s2'.getReg .x3).isLt; omega
        have lt' : ((rzNEnd s3').getReg .x11).toNat + ((rzNEnd s3').getReg .x3).toNat * 2 ^ 64 < 2 ^ 128 := by
          have := ((rzNEnd s3').getReg .x11).isLt; have := ((rzNEnd s3').getReg .x3).isLt; omega
        have pos : 0 < (s2'.getReg .x11).toNat + (s2'.getReg .x3).toNat * 2 ^ 64 := by omega
        have neg : ((rzNEnd s3').getReg .x11).toNat + ((rzNEnd s3').getReg .x3).toNat * 2 ^ 64 =
            2 ^ 128 - ((s2'.getReg .x11).toNat + (s2'.getReg .x3).toNat * 2 ^ 64) := by omega
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, zero_mul, add_zero]
        rw [neg]
        subst opp; unfold sv; cases s1 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true,
          Bool.not_false] <;> push_cast <;> omega
      · intro address; rw [memN, mem_pc, memD, mem_pc, mem0]
      · intro reg h3 h4 h5 h6 h7 h11 h12 h13
        rw [regsN reg h3 h5 h7 h11 h12, reg_pc, regsD reg h3 h5 h11 h12 h13, reg_pc,
          regs0 reg h3 h4 h5 h6 h11 h12]

end HermiteSVP.RiscvCandidate.Fz
