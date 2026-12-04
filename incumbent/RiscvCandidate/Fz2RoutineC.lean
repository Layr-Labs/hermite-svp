import RiscvCandidate.Fz2RoutineB

/-!
Mid fused later-row routine, part C: the window step, the Hensel steps, and the quotient stores
(short: four limbs; long: nine limbs).
-/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize ExactDivMath MulWide MainExecution
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

set_option maxRecDepth 100000 in
theorem rWEnd_fields (s : State) (w0 w1 w2 w3 w4 den t t' inv : BitVec 64)
    (r3 : s.getReg .x3 = w0) (r5 : s.getReg .x5 = w1) (r6 : s.getReg .x6 = w2) (r13 : s.getReg .x13 = w3)
    (r8 : s.getReg .x8 = w4)
    (m0 : s.getMem (workSlot 280 + signExtend12 96) = den) (m1 : s.getMem (workSlot 280 + signExtend12 104) = t)
    (m2 : s.getMem (workSlot 280 + signExtend12 112) = t') (m3 : s.getMem (workSlot 280 + signExtend12 120) = inv) :
    (rWEnd s).pc = s.pc + 96#64 ∧
    (rWEnd s).getReg .x3 = w0 >>> (t.toNat % 64) + w1 <<< (1 : BitVec 6).toNat <<< (t'.toNat % 64) ∧
    (rWEnd s).getReg .x5 = w1 >>> (t.toNat % 64) + w2 <<< (1 : BitVec 6).toNat <<< (t'.toNat % 64) ∧
    (rWEnd s).getReg .x6 = w2 >>> (t.toNat % 64) + w3 <<< (1 : BitVec 6).toNat <<< (t'.toNat % 64) ∧
    (rWEnd s).getReg .x13 = w3 >>> (t.toNat % 64) + w4 <<< (1 : BitVec 6).toNat <<< (t'.toNat % 64) ∧
    (rWEnd s).getReg .x8 = w4 >>> (t.toNat % 64) ∧
    (rWEnd s).getReg .x12 = den >>> (t.toNat % 64) ∧
    (rWEnd s).getReg .x4 = inv ∧
    (rWEnd s).getReg .x15 = (rWEnd s).getReg .x13 ||| (rWEnd s).getReg .x8 ∧
    (∀ a, (rWEnd s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x4 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x12 →
      reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 → (rWEnd s).getReg reg = s.getReg reg) := by
  have l15 : (execInstrBr s (.LUI .x15 536)).getReg .x15 = workSlot 280 := lui536 s .x15 (by decide)
  simp only [rWEnd, rWInstructions, List.foldl_cons, List.foldl_nil] 
  generalize hs1 : execInstrBr s (.LUI .x15 536) = s1 at l15
  have m0' : s1.getMem (workSlot 280 + signExtend12 96) = den := by rw [← hs1]; exact m0
  have m1' : s1.getMem (workSlot 280 + signExtend12 104) = t := by rw [← hs1]; exact m1
  have m2' : s1.getMem (workSlot 280 + signExtend12 112) = t' := by rw [← hs1]; exact m2
  have m3' : s1.getMem (workSlot 280 + signExtend12 120) = inv := by rw [← hs1]; exact m3
  have pc1 : s1.pc = s.pc + 4#64 := by rw [← hs1]; simp [execInstrBr, pc_set, reg_pc]
  have rr : ∀ r, r ≠ .x15 → s1.getReg r = s.getReg r := by
    intro r hr; rw [← hs1]; by_cases h0 : r = .x0
    · subst h0; rfl
    · simp [execInstrBr, reg_set, h0, hr]
  have mm : ∀ a, s1.getMem a = s.getMem a := by intro a; rw [← hs1]; simp [execInstrBr, mem_pc, MachineState.getMem_setReg]
  have r3' := rr .x3 (by decide); have r5' := rr .x5 (by decide); have r6' := rr .x6 (by decide)
  have r13' := rr .x13 (by decide); have r8' := rr .x8 (by decide)
  rw [r3] at r3'; rw [r5] at r5'; rw [r6] at r6'; rw [r13] at r13'; rw [r8] at r8'
  simp only [execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, l15, m0', m1', m2', m3', r3', r5', r6', r13', r8']
  refine ⟨by rw [pc1]; bv_omega, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, fun a => mm a, ?_⟩
  intro reg h3 h4 h5 h6 h8 h11 h12 h13 h14 h15
  by_cases h0 : reg = .x0
  · subst h0; rfl
  · simp only [h0, h3, h4, h5, h6, h8, h11, h12, h13, h14, h15, ↓reduceIte]; exact rr reg h15
theorem lastsub (a b : BitVec 64) : (a - b).toNat = (a.toNat + (2 ^ 64 - b.toNat)) % 2 ^ 64 := by
  rw [BitVec.toNat_sub]; omega

set_option maxRecDepth 100000 in
theorem rH0End_fields (s : State) (a0 a1 a2 a3 a4 o inv : BitVec 64)
    (r3 : s.getReg .x3 = a0) (r5 : s.getReg .x5 = a1) (r6 : s.getReg .x6 = a2) (r13 : s.getReg .x13 = a3)
    (r8 : s.getReg .x8 = a4) (r12 : s.getReg .x12 = o) (r4 : s.getReg .x4 = inv) :
    (rH0End s).pc = s.pc + 36#64 ∧
    (rH0End s).getReg .x3 = a0 * inv ∧
    val4 ((rH0End s).getReg .x5) ((rH0End s).getReg .x6) ((rH0End s).getReg .x13) ((rH0End s).getReg .x8) =
      (val4 a1 a2 a3 a4 + (2 ^ 256 - (rv64_mulhu (a0 * inv) o).toNat)) % 2 ^ 256 ∧
    (∀ a, (rH0End s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → (rH0End s).getReg reg = s.getReg reg) := by
  simp only [rH0End, rH0Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r3, r5, r6, r13, r8, r12, r4]
  refine ⟨by bv_omega, trivial, ?_, fun a => by first | trivial | rfl, ?_⟩
  · unfold val4
    generalize rv64_mulhu (a0 * inv) o = h
    obtain ⟨e1, k1⟩ := subb a1 h
    generalize (if BitVec.ult a1 h then (1 : BitVec 64) else 0) = b1 at *
    obtain ⟨e2, k2⟩ := subb a2 b1
    generalize (if BitVec.ult a2 b1 then (1 : BitVec 64) else 0) = b2 at *
    obtain ⟨e3, k3⟩ := subb a3 b2
    generalize (if BitVec.ult a3 b2 then (1 : BitVec 64) else 0) = b3 at *
    rw [lastsub a4 b3]
    have := a1.isLt; have := a2.isLt; have := a3.isLt; have := a4.isLt; have := h.isLt
    have := (a1 - h).isLt; have := (a2 - b1).isLt; have := (a3 - b2).isLt
    omega
  · intro reg h3 h5 h6 h8 h11 h13 h14 h15
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h5, h6, h8, h11, h13, h14, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rH1End_fields (s : State) (a1 a2 a3 a4 o inv : BitVec 64)
    (r5 : s.getReg .x5 = a1) (r6 : s.getReg .x6 = a2) (r13 : s.getReg .x13 = a3)
    (r8 : s.getReg .x8 = a4) (r12 : s.getReg .x12 = o) (r4 : s.getReg .x4 = inv) :
    (rH1End s).pc = s.pc + 28#64 ∧
    (rH1End s).getReg .x5 = a1 * inv ∧
    ((rH1End s).getReg .x6).toNat + ((rH1End s).getReg .x13).toNat * 2 ^ 64 + ((rH1End s).getReg .x8).toNat * 2 ^ 128 =
      (a2.toNat + a3.toNat * 2 ^ 64 + a4.toNat * 2 ^ 128 + (2 ^ 192 - (rv64_mulhu (a1 * inv) o).toNat)) % 2 ^ 192 ∧
    (∀ a, (rH1End s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
      reg ≠ .x15 → (rH1End s).getReg reg = s.getReg reg) := by
  simp only [rH1End, rH1Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r5, r6, r13, r8, r12, r4]
  refine ⟨by bv_omega, trivial, ?_, fun a => by first | trivial | rfl, ?_⟩
  · generalize rv64_mulhu (a1 * inv) o = h
    obtain ⟨e1, k1⟩ := subb a2 h
    generalize (if BitVec.ult a2 h then (1 : BitVec 64) else 0) = b1 at *
    obtain ⟨e2, k2⟩ := subb a3 b1
    generalize (if BitVec.ult a3 b1 then (1 : BitVec 64) else 0) = b2 at *
    rw [lastsub a4 b2]
    have := a2.isLt; have := a3.isLt; have := a4.isLt; have := h.isLt
    have := (a2 - h).isLt; have := (a3 - b1).isLt
    omega
  · intro reg h5 h6 h8 h11 h13 h14 h15
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h5, h6, h8, h11, h13, h14, h15, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rH2End_fields (s : State) (a2 a3 a4 o inv : BitVec 64)
    (r6 : s.getReg .x6 = a2) (r13 : s.getReg .x13 = a3)
    (r8 : s.getReg .x8 = a4) (r12 : s.getReg .x12 = o) (r4 : s.getReg .x4 = inv) :
    (rH2End s).pc = s.pc + 20#64 ∧
    (rH2End s).getReg .x6 = a2 * inv ∧
    ((rH2End s).getReg .x13).toNat + ((rH2End s).getReg .x8).toNat * 2 ^ 64 =
      (a3.toNat + a4.toNat * 2 ^ 64 + (2 ^ 128 - (rv64_mulhu (a2 * inv) o).toNat)) % 2 ^ 128 ∧
    (∀ a, (rH2End s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x6 → reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → reg ≠ .x14 →
      (rH2End s).getReg reg = s.getReg reg) := by
  simp only [rH2End, rH2Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r6, r13, r8, r12, r4]
  refine ⟨by bv_omega, trivial, ?_, fun a => by first | trivial | rfl, ?_⟩
  · generalize rv64_mulhu (a2 * inv) o = h
    obtain ⟨e1, k1⟩ := subb a3 h
    generalize (if BitVec.ult a3 h then (1 : BitVec 64) else 0) = b1 at *
    rw [lastsub a4 b1]
    have := a3.isLt; have := a4.isLt; have := h.isLt; have := (a3 - h).isLt
    omega
  · intro reg h6 h8 h11 h13 h14
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h6, h8, h11, h13, h14, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rH3End_fields (s : State) (a3 a4 o inv : BitVec 64)
    (r13 : s.getReg .x13 = a3) (r8 : s.getReg .x8 = a4) (r12 : s.getReg .x12 = o) (r4 : s.getReg .x4 = inv) :
    (rH3End s).pc = s.pc + 16#64 ∧
    (rH3End s).getReg .x13 = a3 * inv ∧
    (rH3End s).getReg .x8 = (a4 - rv64_mulhu (a3 * inv) o) * inv ∧
    (∀ a, (rH3End s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x8 → reg ≠ .x11 → reg ≠ .x13 → (rH3End s).getReg reg = s.getReg reg) := by
  simp only [rH3End, rH3Instructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r13, r8, r12, r4]
  refine ⟨by bv_omega, trivial, trivial, fun a => by first | trivial | rfl, ?_⟩
  · intro reg h8 h11 h13
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h8, h11, h13, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rSHEnd_fields (s : State) (a0 a1 o inv : BitVec 64)
    (r3 : s.getReg .x3 = a0) (r5 : s.getReg .x5 = a1) (r12 : s.getReg .x12 = o) (r4 : s.getReg .x4 = inv) :
    (rSHEnd s).pc = s.pc + 16#64 ∧
    (rSHEnd s).getReg .x3 = a0 * inv ∧
    (rSHEnd s).getReg .x5 = (a1 - rv64_mulhu (a0 * inv) o) * inv ∧
    (∀ a, (rSHEnd s).getMem a = s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x11 → (rSHEnd s).getReg reg = s.getReg reg) := by
  simp only [rSHEnd, rSHInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reduceCtorEq, ↓reduceIte, r3, r5, r12, r4]
  refine ⟨by bv_omega, trivial, trivial, fun a => by first | trivial | rfl, ?_⟩
  · intro reg h3 h5 h11
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h5, h11, ↓reduceIte]

set_option maxRecDepth 100000 in
theorem rSSEnd_fields (s : State) (Q0 Q1 Dd sw : BitVec 64)
    (r3 : s.getReg .x3 = Q0) (r5 : s.getReg .x5 = Q1) (r7 : s.getReg .x7 = sw) (r9 : s.getReg .x9 = Dd) :
    (rSSEnd s).pc = s.getReg .x1 &&& ~~~(1#64) ∧
    (∀ a, (rSSEnd s).getMem a =
      if a = Dd + signExtend12 32 then Q1 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 16 then Q0 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 40 then Q1 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 24 then Q0 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 8 then
        ltBit (Q1 >>> (32 : BitVec 6).toNat) + ltBit Q1 + ltBit (Q1 ||| Q0 >>> (32 : BitVec 6).toNat) +
          ltBit (ltBit (Q1 ||| Q0 >>> (32 : BitVec 6).toNat) ||| Q0)
      else if a = Dd + signExtend12 0 then sw &&& ltBit (ltBit (Q1 ||| Q0 >>> (32 : BitVec 6).toNat) ||| Q0)
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x13 → reg ≠ .x14 → reg ≠ .x15 →
      (rSSEnd s).getReg reg = s.getReg reg) := by
  simp only [rSSEnd, rSSInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, reg_zero, r3, r5, r7, r9]
  refine ⟨?_, fun a => ?_, ?_⟩
  · rw [ExactDiv.ext0, BitVec.add_zero]
  · rfl
  · intro reg h3 h5 h6 h7 h13 h14 h15
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h5, h6, h7, h13, h14, h15, ↓reduceIte]

/-- The OR chain of the long path's length computation, from the top limb down. -/
def zc (Q0 Q1 Q2 Q3 Q4 : BitVec 64) : List (BitVec 64) :=
  let z7 := Q4 ||| Q3 >>> (32 : BitVec 6).toNat
  let z6 := z7 ||| Q3
  let z5 := z6 ||| Q2 >>> (32 : BitVec 6).toNat
  let z4 := z5 ||| Q2
  let z3 := z4 ||| Q1 >>> (32 : BitVec 6).toNat
  let z2 := z3 ||| Q1
  let z1 := z2 ||| Q0 >>> (32 : BitVec 6).toNat
  [Q4, z7, z6, z5, z4, z3, z2, z1, z1 ||| Q0]

def lenW9 (Q0 Q1 Q2 Q3 Q4 : BitVec 64) : BitVec 64 :=
  let z := zc Q0 Q1 Q2 Q3 Q4
  ltBit (z.getD 0 0) + ltBit (z.getD 1 0) + ltBit (z.getD 2 0) + ltBit (z.getD 3 0) + ltBit (z.getD 4 0) +
    ltBit (z.getD 5 0) + ltBit (z.getD 6 0) + ltBit (z.getD 7 0) + ltBit (z.getD 8 0)

set_option maxRecDepth 100000 in
theorem rLSEnd_fields (s : State) (Q0 Q1 Q2 Q3 Q4 Dd sw : BitVec 64)
    (r3 : s.getReg .x3 = Q0) (r5 : s.getReg .x5 = Q1) (r6 : s.getReg .x6 = Q2) (r13 : s.getReg .x13 = Q3)
    (r8 : s.getReg .x8 = Q4) (r7 : s.getReg .x7 = sw) (r9 : s.getReg .x9 = Dd) :
    (rLSEnd s).pc = s.getReg .x1 &&& ~~~(1#64) ∧
    (∀ a, (rLSEnd s).getMem a =
      if a = Dd + signExtend12 64 then Q3 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 48 then Q2 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 32 then Q1 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 16 then Q0 <<< (32 : BitVec 6).toNat >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 8 then lenW9 Q0 Q1 Q2 Q3 Q4
      else if a = Dd + signExtend12 0 then sw &&& ltBit ((zc Q0 Q1 Q2 Q3 Q4).getD 8 0)
      else if a = Dd + signExtend12 24 then Q0 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 40 then Q1 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 56 then Q2 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 72 then Q3 >>> (32 : BitVec 6).toNat
      else if a = Dd + signExtend12 80 then Q4
      else s.getMem a) ∧
    (∀ reg, reg ≠ .x3 → reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x7 → reg ≠ .x11 → reg ≠ .x12 → reg ≠ .x13 →
      reg ≠ .x14 → reg ≠ .x15 → (rLSEnd s).getReg reg = s.getReg reg) := by
  simp only [rLSEnd, rLSInstructions, List.foldl_cons, List.foldl_nil, execInstrBr, pc_set, reg_pc,
    reg_set, mem_pc, MachineState.getMem_setReg, reg_setMem, mem_set,
    reduceCtorEq, ↓reduceIte, reg_zero, r3, r5, r6, r13, r8, r7, r9]
  refine ⟨?_, fun a => ?_, ?_⟩
  · rw [ExactDiv.ext0, BitVec.add_zero]
  · rfl
  · intro reg h3 h5 h6 h7 h11 h12 h13 h14 h15
    by_cases h0 : reg = .x0
    · subst h0; rfl
    · simp only [h0, h3, h5, h6, h7, h11, h12, h13, h14, h15, ↓reduceIte]

end HermiteSVP.RiscvCandidate.Fz
