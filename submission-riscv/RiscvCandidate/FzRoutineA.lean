import RiscvCandidate.FzCode
import RiscvCandidate.H64Arith

/-!
Fused later-row routine, part A: the two products and the signed combination into a
sign/magnitude numerator `(x7; x5, x3, x11)` (top, high and low words).
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem ofNat_mul64 (a b : Nat) : BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, Nat.mul_mod]

set_option maxRecDepth 100000 in
theorem rz0End_fields (s : State) (A : BitVec 64) (X Y U V : Nat)
    (hX : X < 2 ^ 64) (hY : Y < 2 ^ 64) (hU : U < 2 ^ 64) (hV : V < 2 ^ 64)
    (r10 : s.getReg .x10 = A)
    (m0 : s.getMem (A + signExtend12 0) = BitVec.ofNat 64 X)
    (m1 : s.getMem (A + signExtend12 8) = BitVec.ofNat 64 Y)
    (m2 : s.getMem (A + signExtend12 16) = BitVec.ofNat 64 U)
    (m3 : s.getMem (A + signExtend12 24) = BitVec.ofNat 64 V) :
    (rz0End s).pc = s.pc + 32#64 ∧
    (rz0End s).getReg .x11 = BitVec.ofNat 64 (X * Y % 2 ^ 64) ∧
    (rz0End s).getReg .x3 = BitVec.ofNat 64 (X * Y / 2 ^ 64) ∧
    (rz0End s).getReg .x12 = BitVec.ofNat 64 (U * V % 2 ^ 64) ∧
    (rz0End s).getReg .x5 = BitVec.ofNat 64 (U * V / 2 ^ 64) ∧
    (∀ address, (rz0End s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x12 →
      (rz0End s).getReg reg = s.getReg reg) := by
  simp only [rz0End, rz0Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r10, m0, m1, m2, m3]
  refine ⟨by bv_omega, ?_, ?_, ?_, ?_, fun _ => by first | trivial | rfl, ?_⟩
  · rw [ofNat_mul64]; apply BitVec.eq_of_toNat_eq; simp
  · exact ExactDiv.mulhu_ofNat X Y hX hY
  · rw [ofNat_mul64]; apply BitVec.eq_of_toNat_eq; simp
  · exact ExactDiv.mulhu_ofNat U V hU hV
  · intro reg h3 h4 h5 h6 h11 h12; cases reg <;> simp_all [reg_zero]

/-- Same signs: the 129-bit sum of the two products. -/
theorem add128 (l1 h1 l2 h2 : BitVec 64) :
    let lo := l1 + l2
    let c := (if BitVec.ult lo l2 then (1 : BitVec 64) else 0)
    let hs := h1 + h2
    let c2 := (if BitVec.ult hs h2 then (1 : BitVec 64) else 0)
    let hi := hs + c
    let c3 := (if BitVec.ult hi c then (1 : BitVec 64) else 0)
    lo.toNat + hi.toNat * 2 ^ 64 + (c2 ||| c3).toNat * 2 ^ 128 =
      l1.toNat + h1.toNat * 2 ^ 64 + (l2.toNat + h2.toNat * 2 ^ 64) := by
  intro lo c hs c2 hi c3
  have hl : lo.toNat + (if BitVec.ult lo l2 then 1 else 0) * 2 ^ 64 = l1.toNat + l2.toNat := by
    simp only [lo, BitVec.ult, BitVec.toNat_add]; split <;> simp_all <;> omega
  have hh : hs.toNat + (if BitVec.ult hs h2 then 1 else 0) * 2 ^ 64 = h1.toNat + h2.toNat := by
    simp only [hs, BitVec.ult, BitVec.toNat_add]; split <;> simp_all <;> omega
  have cv : c.toNat = (if BitVec.ult lo l2 then 1 else 0) := by simp only [c]; split <;> rfl
  have c2v : c2.toNat = (if BitVec.ult hs h2 then 1 else 0) := by simp only [c2]; split <;> rfl
  have hc : hi.toNat + (if BitVec.ult hi c then 1 else 0) * 2 ^ 64 = hs.toNat + c.toNat := by
    simp only [hi, BitVec.ult, BitVec.toNat_add]; split <;> simp_all <;> omega
  have c3v : c3.toNat = (if BitVec.ult hi c then 1 else 0) := by simp only [c3]; split <;> rfl
  have orv : (c2 ||| c3).toNat = c2.toNat + c3.toNat := by
    have : c2.toNat ≤ 1 := by rw [c2v]; split <;> omega
    have : c3.toNat ≤ 1 := by rw [c3v]; split <;> omega
    have both : ¬ (c2.toNat = 1 ∧ c3.toNat = 1) := by
      rintro ⟨a, b⟩
      have : hs.toNat + 2 ^ 64 = h1.toNat + h2.toNat := by rw [← hh, ← c2v, a]; ring
      have : hi.toNat + 2 ^ 64 = hs.toNat + c.toNat := by rw [← hc, ← c3v, b]; ring
      have : c.toNat ≤ 1 := by rw [cv]; split <;> omega
      have := h1.isLt; have := h2.isLt; have := hi.isLt
      omega
    rw [BitVec.toNat_or]
    rcases Nat.lt_or_ge c2.toNat 1 with x | x <;> rcases Nat.lt_or_ge c3.toNat 1 with y | y
    · rw [show c2.toNat = 0 by omega, show c3.toNat = 0 by omega]; rfl
    · rw [show c2.toNat = 0 by omega, show c3.toNat = 1 by omega]; rfl
    · rw [show c2.toNat = 1 by omega, show c3.toNat = 0 by omega]; rfl
    · omega
  rw [orv]
  have := hl; have := hh; have := hc
  rw [cv] at hc; rw [c2v, c3v]
  omega

/-- Different signs: the 128-bit difference and its borrow. -/
theorem sub128 (l1 h1 l2 h2 : BitVec 64) :
    let b := (if BitVec.ult l1 l2 then (1 : BitVec 64) else 0)
    let lo := l1 - l2
    let b2 := (if BitVec.ult h1 h2 then (1 : BitVec 64) else 0)
    let t := h1 - h2
    let b3 := (if BitVec.ult t b then (1 : BitVec 64) else 0)
    let hi := t - b
    lo.toNat + hi.toNat * 2 ^ 64 + l2.toNat + h2.toNat * 2 ^ 64 =
      l1.toNat + h1.toNat * 2 ^ 64 + (b2 ||| b3).toNat * 2 ^ 128 ∧ (b2 ||| b3).toNat ≤ 1 := by
  intro b lo b2 t b3 hi
  have bv : b.toNat = (if l1.toNat < l2.toNat then 1 else 0) := by
    simp only [b, BitVec.ult]; split <;> simp_all
  have b2v : b2.toNat = (if h1.toNat < h2.toNat then 1 else 0) := by
    simp only [b2, BitVec.ult]; split <;> simp_all
  have b3v : b3.toNat = (if t.toNat < b.toNat then 1 else 0) := by
    simp only [b3, BitVec.ult]; split <;> simp_all
  have lov : lo.toNat = (l1.toNat + (2 ^ 64 - l2.toNat)) % 2 ^ 64 := by
    simp only [lo, BitVec.toNat_sub]; omega
  have tv : t.toNat = (h1.toNat + (2 ^ 64 - h2.toNat)) % 2 ^ 64 := by
    simp only [t, BitVec.toNat_sub]; omega
  have hiv : hi.toNat = (t.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
    simp only [hi, BitVec.toNat_sub]; omega
  have := l1.isLt; have := l2.isLt; have := h1.isLt; have := h2.isLt
  have orv : (b2 ||| b3).toNat = (if h1.toNat < h2.toNat then 1 else 0) + (if t.toNat < b.toNat then 1 else 0) := by
    rw [BitVec.toNat_or, b2v, b3v]
    by_cases x : h1.toNat < h2.toNat <;> by_cases y : t.toNat < b.toNat <;> simp only [x, y, if_true, if_false]
    · exfalso; rw [tv, bv] at y; split at y <;> omega
    all_goals rfl
  rw [orv]
  constructor
  · rw [lov, hiv, tv, bv] at *
    split <;> split <;> split <;> simp_all <;> omega
  · rw [tv, bv]; split <;> split <;> split <;> omega

/-- Two's-complement negation of a 128-bit value. -/
theorem neg128 (lo hi : BitVec 64) :
    let lo' := 0 - lo
    let z := (if BitVec.ult lo' (signExtend12 1) then (1 : BitVec 64) else 0)
    let hi' := (hi ^^^ signExtend12 (BitVec.ofInt 12 (-1))) + z
    (lo'.toNat + hi'.toNat * 2 ^ 64 + (lo.toNat + hi.toNat * 2 ^ 64)) % 2 ^ 128 = 0 := by
  intro lo' z hi'
  have e1 : signExtend12 1 = 1#64 := by decide
  have em : signExtend12 (BitVec.ofInt 12 (-1)) = BitVec.allOnes 64 := by decide
  have lov : lo'.toNat = (2 ^ 64 - lo.toNat) % 2 ^ 64 := by simp only [lo', BitVec.toNat_sub]; simp
  have zv : z.toNat = (if lo'.toNat < 1 then 1 else 0) := by
    simp only [z, BitVec.ult, e1]; split <;> simp_all
  have xv : (hi ^^^ BitVec.allOnes 64).toNat = 2 ^ 64 - 1 - hi.toNat := by
    rw [BitVec.xor_allOnes, BitVec.toNat_not]
  have hv : hi'.toNat = (2 ^ 64 - 1 - hi.toNat + z.toNat) % 2 ^ 64 := by
    simp only [hi', em, BitVec.toNat_add, xv]
  have := lo.isLt; have := hi.isLt
  rw [hv, zv, lov]
  split <;> omega

set_option maxRecDepth 100000 in
theorem rzSEnd_fields (s : State) (l1 h1 l2 h2 : BitVec 64)
    (r11 : s.getReg .x11 = l1) (r3 : s.getReg .x3 = h1) (r12 : s.getReg .x12 = l2) (r5 : s.getReg .x5 = h2) :
    (rzSEnd s).pc = s.pc + 28#64 ∧
    ((rzSEnd s).getReg .x11).toNat + ((rzSEnd s).getReg .x3).toNat * 2 ^ 64 +
      ((rzSEnd s).getReg .x5).toNat * 2 ^ 128 = l1.toNat + h1.toNat * 2 ^ 64 + (l2.toNat + h2.toNat * 2 ^ 64) ∧
    (∀ address, (rzSEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → (rzSEnd s).getReg reg = s.getReg reg) := by
  simp only [rzSEnd, rzSInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r11, r3, r12, r5]
  refine ⟨by bv_omega, ?_, fun _ => by first | trivial | rfl, ?_⟩
  · exact add128 l1 h1 l2 h2
  · intro reg h3 h5 h11 h12; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem rzDEnd_fields (s : State) (l1 h1 l2 h2 : BitVec 64)
    (r11 : s.getReg .x11 = l1) (r3 : s.getReg .x3 = h1) (r12 : s.getReg .x12 = l2) (r5 : s.getReg .x5 = h2) :
    (rzDEnd s).pc = s.pc + 28#64 ∧
    ((rzDEnd s).getReg .x11).toNat + ((rzDEnd s).getReg .x3).toNat * 2 ^ 64 + l2.toNat + h2.toNat * 2 ^ 64 =
      l1.toNat + h1.toNat * 2 ^ 64 + ((rzDEnd s).getReg .x5).toNat * 2 ^ 128 ∧
    ((rzDEnd s).getReg .x5).toNat ≤ 1 ∧
    (∀ address, (rzDEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
      (rzDEnd s).getReg reg = s.getReg reg) := by
  simp only [rzDEnd, rzDInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r11, r3, r12, r5]
  refine ⟨by bv_omega, ?_, ?_, fun _ => by first | trivial | rfl, ?_⟩
  · have h := (sub128 l1 h1 l2 h2).1; rw [BitVec.or_comm]; exact h
  · have h := (sub128 l1 h1 l2 h2).2; rw [BitVec.or_comm]; exact h
  · intro reg h3 h5 h11 h12 h13; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem rzNEnd_fields (s : State) (lo hi : BitVec 64)
    (r11 : s.getReg .x11 = lo) (r3 : s.getReg .x3 = hi) :
    (rzNEnd s).pc = s.pc + 24#64 ∧
    (((rzNEnd s).getReg .x11).toNat + ((rzNEnd s).getReg .x3).toNat * 2 ^ 64 +
      (lo.toNat + hi.toNat * 2 ^ 64)) % 2 ^ 128 = 0 ∧
    (rzNEnd s).getReg .x7 = s.getReg .x8 ∧ (rzNEnd s).getReg .x5 = 0#64 ∧
    (∀ address, (rzNEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 →
      (rzNEnd s).getReg reg = s.getReg reg) := by
  simp only [rzNEnd, rzNInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r11, r3]
  refine ⟨by bv_omega, neg128 lo hi, ?_, ?_, fun _ => by first | trivial | rfl, ?_⟩
  · rw [show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp
  · rw [show signExtend12 (0 : BitVec 12) = 0#64 by decide]; simp [reg_zero]
  · intro reg h3 h5 h7 h11 h12; cases reg <;> simp_all [reg_zero]

set_option maxRecDepth 100000 in
theorem rzMEnd_fields (s : State) (den sh sh' inv : BitVec 64)
    (r15 : s.getReg .x15 = workSlot 280)
    (m0 : s.getMem (workSlot 280 + signExtend12 64) = den)
    (m1 : s.getMem (workSlot 280 + signExtend12 72) = sh)
    (m2 : s.getMem (workSlot 280 + signExtend12 80) = sh')
    (m3 : s.getMem (workSlot 280 + signExtend12 88) = inv) :
    (rzMEnd s).pc = s.pc + 16#64 ∧
    (rzMEnd s).getReg .x12 = den ∧ (rzMEnd s).getReg .x13 = sh ∧ (rzMEnd s).getReg .x14 = sh' ∧
    (rzMEnd s).getReg .x15 = inv ∧
    (∀ address, (rzMEnd s).getMem address = s.getMem address) ∧
    (∀ reg, reg ≠ .x12 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (rzMEnd s).getReg reg = s.getReg reg) := by
  simp only [rzMEnd, rzMInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r15, m0, m1, m2, m3]
  refine ⟨by bv_omega, trivial, trivial, trivial, trivial, fun _ => by first | trivial | rfl, ?_⟩
  · intro reg h12 h13 h14 h15; cases reg <;> simp_all [reg_zero]

end HermiteSVP.RiscvCandidate.Fz
