import Submission.StepLib

/-!
# The branchless determinant-balance image at cutoff two

Twenty-six instructions, fully straight line. The image loads the four basis
slots, forms `d = B₀₀·B₁₁ − B₀₁·B₁₀` with two 64-bit `MUL`s, decides
`−185363 < d < 185363` with two `SLT`s, gates that flag with `k − 1` so the
`k = 1` layout always keeps the basis column, and blends the two candidate
outputs arithmetically. No branch, no division, no scratch traffic beyond the
output slots.

Twenty single-cycle instructions and six `MUL`s at two cycles each give exactly
`20 + 12 = 32` modeled cycles, of which the final `ECALL` is one.

The execution proof is a single `StepLib.Running` chain: every intermediate is
carried as an **integer snapshot** of the register file, so no `execInstrBr`
nest is ever forced open.
-/

namespace HermiteSVP.Machine

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

set_option maxRecDepth 8000

def image : Image := ⟨[
  0x00853883, -- 0  ld   x17, 8(x10)      p  := B₀₀
  0x01853383, -- 1  ld   x7,  24(x10)     q  := B₁₀
  0x01053303, -- 2  ld   x6,  16(x10)     r  := B₀₁
  0x02053e03, -- 3  ld   x28, 32(x10)     s  := B₁₁
  0x03c88eb3, -- 4  mul  x29, x17, x28    p·s
  0x02730f33, -- 5  mul  x30, x6, x7      r·q
  0x41ee8fb3, -- 6  sub  x31, x29, x30    d  = det B
  0x0002d937, -- 7  lui  x18, 45          184320
  0x41390913, -- 8  addi x18, x18, 1043   T  = 185363
  0x412009b3, -- 9  sub  x19, x0, x18     −T
  0x012faa33, -- 10 slt  x20, x31, x18    h₁ = [d < T]
  0x01f9aab3, -- 11 slt  x21, x19, x31    h₂ = [−T < d]
  0x035a0b33, -- 12 mul  x22, x20, x21    h₁·h₂
  0xfff60b93, -- 13 addi x23, x12, -1     k − 1
  0x037b0c33, -- 14 mul  x24, x22, x23    flag
  0x00100193, -- 15 addi x3, x0, 1        1
  0x41818cb3, -- 16 sub  x25, x3, x24     1 − flag
  0x03938433, -- 17 mul  x8, x7, x25      out₁ = q·(1 − flag)
  0x411f84b3, -- 18 sub  x9, x31, x17     d − p
  0x029c04b3, -- 19 mul  x9, x24, x9      flag·(d − p)
  0x009884b3, -- 20 add  x9, x17, x9      out₀ = p + flag·(d − p)
  0x0095b023, -- 21 sd   x9, 0(x11)
  0x0085b423, -- 22 sd   x8, 8(x11)
  0x00100293, -- 23 addi x5, x0, 1
  0x00000513, -- 24 addi x10, x0, 0
  0x00000073  -- 25 ecall
], []⟩

/-- The integer blend flag the image materialises. -/
def flagOf (D kk : Int) : Int :=
  (if D < 185363 then (1 : Int) else 0) * (if -185363 < D then (1 : Int) else 0) * (kk - 1)

/-- `2^63` bound for every intermediate: the determinant of a 17-bit matrix has
magnitude at most `2·131071² = 34359214082 < 2³⁵`. -/
theorem det_bound {P Q R Sv : Int} (hPb : |P| ≤ 131071) (hQb : |Q| ≤ 131071)
    (hRb : |R| ≤ 131071) (hSb : |Sv| ≤ 131071) :
    |P * Sv - R * Q| ≤ 34359214082 := by
  have h := bnd_sub (bnd_mul hPb hSb) (bnd_mul hRb hQb)
  calc |P * Sv - R * Q| ≤ 131071 * 131071 + 131071 * 131071 := h
    _ = 34359214082 := by norm_num

/-- The blend flag is `0` or `1` whenever `k ∈ {1, 2}`. -/
theorem flagOf_cases (D kk : Int) (hkk : kk = 1 ∨ kk = 2) :
    flagOf D kk = 0 ∨ flagOf D kk = 1 := by
  unfold flagOf
  rcases hkk with rfl | rfl
  · left; ring
  · by_cases h1 : D < 185363
    · by_cases h2 : -185363 < D
      · right; rw [if_pos h1, if_pos h2]; ring
      · left; rw [if_pos h1, if_neg h2]; ring
    · left; rw [if_neg h1]; ring

/-- The blended first coordinate stays inside the signed 64-bit range. -/
theorem blend_bound {P Q R Sv kk : Int} (hPb : |P| ≤ 131071) (hQb : |Q| ≤ 131071)
    (hRb : |R| ≤ 131071) (hSb : |Sv| ≤ 131071) (hkk : kk = 1 ∨ kk = 2) :
    |P + flagOf (P * Sv - R * Q) kk * ((P * Sv - R * Q) - P)| ≤ 34359214082 := by
  rcases flagOf_cases (P * Sv - R * Q) kk hkk with h | h
  · rw [h]
    calc |P + 0 * ((P * Sv - R * Q) - P)| = |P| := by ring_nf
      _ ≤ 131071 := hPb
      _ ≤ 34359214082 := by norm_num
  · rw [h]
    calc |P + 1 * ((P * Sv - R * Q) - P)| = |P * Sv - R * Q| := by ring_nf
      _ ≤ 34359214082 := det_bound hPb hQb hRb hSb

/-- The second blended coordinate stays inside the signed 64-bit range. -/
theorem blend_bound' {Q D kk : Int} (hQb : |Q| ≤ 131071) (hkk : kk = 1 ∨ kk = 2) :
    |Q * (1 - flagOf D kk)| ≤ 131071 := by
  rcases flagOf_cases D kk hkk with h | h
  · rw [h]; calc |Q * (1 - 0)| = |Q| := by ring_nf
                _ ≤ 131071 := hQb
  · rw [h]
    rw [show (1 : Int) - 1 = 0 by ring, mul_zero, abs_zero]
    norm_num

/-- **The machine-level run.** Twenty-six checked instructions, thirty-two
modeled cycles, and the two committed output words in integer form. -/
theorem run_core {regions : MemoryRegions} {s : State} {W : Nat}
    (outBase : Nat) (P Q R Sv kk : Int)
    (hpc : s.pc = pcAt 0)
    (hx0 : snapOf s .x0 = 0)
    (hx10 : snapOf s .x10 = 2097152)
    (hx11 : snapOf s .x11 = (outBase : Int))
    (hx12 : snapOf s .x12 = kk)
    (hP : s.getMem (BitVec.ofNat 64 2097160) = iw P)
    (hQ : s.getMem (BitVec.ofNat 64 2097176) = iw Q)
    (hR : s.getMem (BitVec.ofNat 64 2097168) = iw R)
    (hS : s.getMem (BitVec.ofNat 64 2097184) = iw Sv)
    (pL0 : regions.permits image 2097160 8 false = true)
    (pL1 : regions.permits image 2097176 8 false = true)
    (pL2 : regions.permits image 2097168 8 false = true)
    (pL3 : regions.permits image 2097184 8 false = true)
    (pS0 : regions.permits image outBase 8 true = true)
    (pS1 : regions.permits image (outBase + 8) 8 true = true)
    (hfit : outBase + 16 ≤ MEMORY_BYTES)
    (halign : outBase % 8 = 0)
    (hPb : |P| ≤ 131071) (hQb : |Q| ≤ 131071) (hRb : |R| ≤ 131071) (hSb : |Sv| ≤ 131071)
    (hkk : kk = 1 ∨ kk = 2)
    (hW : 32 ≤ W) :
    let result := execute image W s (some regions)
    result.exit = .success ∧ result.cycles ≤ 32 ∧
      result.state.getMem (BitVec.ofNat 64 outBase)
        = iw (P + flagOf (P * Sv - R * Q) kk * ((P * Sv - R * Q) - P)) ∧
      result.state.getMem (BitVec.ofNat 64 (outBase + 8))
        = iw (Q * (1 - flagOf (P * Sv - R * Q) kk)) := by
  obtain ⟨hDlo, hDhi⟩ := range_of_bnd (det_bound hPb hQb hRb hSb) (by norm_num)
  -- entry
  have h0 : Running regions image s 0 0 0 s (snapOf s) s.getMem := Running.enter hpc
  -- 0..3: the four loads
  have h1 := h0.ld (rd := .x17) (rs1 := .x10) (off := 8) (addr := 2097160) (v := P)
    (haddr := by rw [h0.regs .x10, hx10]; decide) (hperm := pL0)
    (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hP)
  have h2 := h1.ld (rd := .x7) (rs1 := .x10) (off := 24) (addr := 2097176) (v := Q)
    (haddr := by rw [h1.regs .x10]; simp only [upd]; norm_num; rw [hx10]; decide)
    (hperm := pL1) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hQ)
  have h3 := h2.ld (rd := .x6) (rs1 := .x10) (off := 16) (addr := 2097168) (v := R)
    (haddr := by rw [h2.regs .x10]; simp only [upd]; norm_num; rw [hx10]; decide)
    (hperm := pL2) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hR)
  have h4 := h3.ld (rd := .x28) (rs1 := .x10) (off := 32) (addr := 2097184) (v := Sv)
    (haddr := by rw [h3.regs .x10]; simp only [upd]; norm_num; rw [hx10]; decide)
    (hperm := pL3) (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hS)
  -- 4..6: the determinant
  have h5 := h4.mul (rd := .x29) (rs1 := .x17) (rs2 := .x28)
  have h6 := h5.mul (rd := .x30) (rs1 := .x6) (rs2 := .x7)
  have h7 := h6.sub (rd := .x31) (rs1 := .x29) (rs2 := .x30)
  -- 7..9: the threshold and its negation
  have h8 := h7.lui (rd := .x18) (imm := 45) (c := 184320)
  have h9 := h8.addi (rd := .x18) (rs1 := .x18) (imm := 1043) (c := 1043)
  have h10 := h9.sub (rd := .x19) (rs1 := .x0) (rs2 := .x18)
  -- 10..11: the two-sided comparison
  have h11 := h10.slt (rd := .x20) (rs1 := .x31) (rs2 := .x18)
    (lo1 := by simpa [upd] using hDlo) (hi1 := by simpa [upd] using hDhi)
    (lo2 := by norm_num [upd]) (hi2 := by norm_num [upd])
  have h12 := h11.slt (rd := .x21) (rs1 := .x19) (rs2 := .x31)
    (lo1 := by norm_num [upd, hx0]) (hi1 := by norm_num [upd, hx0])
    (lo2 := by simpa [upd] using hDlo) (hi2 := by simpa [upd] using hDhi)
  -- 12..14: gate with `k − 1`
  have h13 := h12.mul (rd := .x22) (rs1 := .x20) (rs2 := .x21)
  have h14 := h13.addi (rd := .x23) (rs1 := .x12) (imm := -1) (c := -1)
  have h15 := h14.mul (rd := .x24) (rs1 := .x22) (rs2 := .x23)
  -- 15..17: the second output coordinate
  have h16 := h15.addi (rd := .x3) (rs1 := .x0) (imm := 1) (c := 1)
  have h17 := h16.sub (rd := .x25) (rs1 := .x3) (rs2 := .x24)
  have h18 := h17.mul (rd := .x8) (rs1 := .x7) (rs2 := .x25)
  -- 18..20: the first output coordinate
  have h19 := h18.sub (rd := .x9) (rs1 := .x31) (rs2 := .x17)
  have h20 := h19.mul (rd := .x9) (rs1 := .x24) (rs2 := .x9)
  have h21 := h20.add (rd := .x9) (rs1 := .x17) (rs2 := .x9)
  -- 21..22: commit
  have h22 := h21.sd (rs1 := .x11) (rs2 := .x9) (off := 0) (addr := outBase)
    (haddr := by
      rw [h21.regs .x11]; simp only [upd]; norm_num
      rw [hx11]
      simp [iw, BitVec.ofInt_natCast])
    (hperm := pS0) (hfit := by omega) (halign := halign)
  have h23 := h22.sd (rs1 := .x11) (rs2 := .x8) (off := 8) (addr := outBase + 8)
    (haddr := by
      rw [h22.regs .x11]; simp only [upd]; norm_num
      rw [hx11]
      show BitVec.ofInt 64 (outBase : Int) + (8 : Word) = BitVec.ofNat 64 (outBase + 8)
      rw [BitVec.ofInt_natCast, show (8 : Word) = BitVec.ofNat 64 8 from rfl, word_add])
    (hperm := pS1) (hfit := by omega) (halign := by omega)
  -- 23..24: arm the HALT
  have h24 := h23.addi (rd := .x5) (rs1 := .x0) (imm := 1) (c := 1)
  have h25 := h24.addi (rd := .x10) (rs1 := .x0) (imm := 0) (c := 0)
  -- 25: ECALL
  obtain ⟨hexit, hstate, hcycles⟩ := h25.finish
    (selector := by norm_num [upd, hx0]) (status := by norm_num [upd, hx0])
    (fetched := h25.fetchEcall) (fuel := by omega)
  have hne : (BitVec.ofNat 64 outBase : Word) ≠ BitVec.ofNat 64 (outBase + 8) := by
    refine word_ne ?_ ?_ (by omega) <;> (unfold MEMORY_BYTES at hfit; omega)
  refine ⟨hexit, by omega, ?_, ?_⟩
  · rw [hstate, h25.mems (BitVec.ofNat 64 outBase)]
    simp only [if_neg hne, if_pos rfl]
    congr 1
    simp only [upd, flagOf, hx0, hx12]
    norm_num
    ring_nf
  · rw [hstate, h25.mems (BitVec.ofNat 64 (outBase + 8))]
    simp only [if_pos rfl]
    congr 1
    simp only [upd, flagOf, hx0, hx12]
    norm_num
    ring_nf

end HermiteSVP.Machine
