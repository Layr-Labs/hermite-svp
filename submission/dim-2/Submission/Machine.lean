import Submission.StepLib2
import Submission.Spec

/-!
# The 43-instruction centred-mod image at cutoff two

Forty-three instructions, fully straight line, fifty-seven modeled cycles.

The image loads the four basis slots, forms `d = B₀₀·B₁₁ − B₀₁·B₁₀` with two
64-bit `MUL`s, materialises `a = |d|` branchlessly (`slt` + `add` + `mul` + `sub`),
reduces the first basis column coordinatewise modulo `d` with two `REM`s, centres
each remainder into `(−a/2, a/2]` with two `slt`s and a `mul`, rescues the
degenerate all-zero remainder with an `or`/`sltiu` is-zero test, and finally
falls back to the untouched basis column once `|d|` exceeds `T = 2¹⁸`.

No branch, no `0x3b` RV64 W-op, no scratch traffic beyond the output slots.

Cycle accounting: `33` single-cycle instructions, `8` `MUL`s at two cycles and
`2` `REM`s at four cycles give `33 + 16 + 8 = 57`, of which the final `ECALL`
is one.

The execution proof is a single `StepLib.Running` chain: every intermediate is
carried as an **integer snapshot** of the register file, so no `execInstrBr`
nest is ever forced open, and the chain lands exactly on `Spec.prog`.
-/

namespace HermiteSVP.Machine

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter Hoare StepLib

set_option maxRecDepth 100000

def image : Image := ⟨[
  0x00853303, -- 0  ld    x6,  8(x10)       b₀₀
  0x01053383, -- 1  ld    x7,  16(x10)      b₀₁
  0x01853e03, -- 2  ld    x28, 24(x10)      b₁₀
  0x02053e83, -- 3  ld    x29, 32(x10)      b₁₁
  0x03d30f33, -- 4  mul   x30, x6, x29      b₀₀·b₁₁
  0x03c38fb3, -- 5  mul   x31, x7, x28      b₀₁·b₁₀
  0x41ff0f33, -- 6  sub   x30, x30, x31     d = det B
  0x000f2fb3, -- 7  slt   x31, x30, x0      s = [d < 0]
  0x01ff8fb3, -- 8  add   x31, x31, x31     s + s
  0x03ff0fb3, -- 9  mul   x31, x30, x31     d·(s + s)
  0x41ff0633, -- 10 sub   x12, x30, x31     a = |d|
  0x40c006b3, -- 11 sub   x13, x0, x12      na = −a
  0x03e36733, -- 12 rem   x14, x6, x30      r₀ = tmod b₀₀ d
  0x00e70833, -- 13 add   x16, x14, x14     t₀ = r₀ + r₀
  0x010628b3, -- 14 slt   x17, x12, x16     [a < t₀]
  0x00d82933, -- 15 slt   x18, x16, x13     [t₀ < na]
  0x412888b3, -- 16 sub   x17, x17, x18     net selector
  0x031608b3, -- 17 mul   x17, x12, x17     g₀
  0x41170733, -- 18 sub   x14, x14, x17     w₀
  0x03ee67b3, -- 19 rem   x15, x28, x30     r₁ = tmod b₁₀ d
  0x00f78833, -- 20 add   x16, x15, x15     t₁ = r₁ + r₁
  0x010628b3, -- 21 slt   x17, x12, x16     [a < t₁]
  0x00d82933, -- 22 slt   x18, x16, x13     [t₁ < na]
  0x412888b3, -- 23 sub   x17, x17, x18     net selector
  0x031608b3, -- 24 mul   x17, x12, x17     g₁
  0x411787b3, -- 25 sub   x15, x15, x17     w₁
  0x00f76833, -- 26 or    x16, x14, x15     w₀ ||| w₁
  0x00183893, -- 27 sltiu x17, x16, 1       z = [w₀ = 0 ∧ w₁ = 0]
  0x031608b3, -- 28 mul   x17, x12, x17     a·z
  0x01170733, -- 29 add   x14, x14, x17     v₀ = w₀ + a·z
  0x000409b7, -- 30 lui   x19, 64           T = 262144
  0x00c9a9b3, -- 31 slt   x19, x19, x12     c = [T < a]
  0x40e30a33, -- 32 sub   x20, x6, x14      b₀₀ − v₀
  0x033a0a33, -- 33 mul   x20, x20, x19     (b₀₀ − v₀)·c
  0x01470a33, -- 34 add   x20, x14, x20     out₀
  0x40fe0ab3, -- 35 sub   x21, x28, x15     b₁₀ − w₁
  0x033a8ab3, -- 36 mul   x21, x21, x19     (b₁₀ − w₁)·c
  0x01578ab3, -- 37 add   x21, x15, x21     out₁
  0x0145b023, -- 38 sd    x20, 0(x11)
  0x0155b423, -- 39 sd    x21, 8(x11)
  0x00100293, -- 40 addi  x5,  x0, 1
  0x00000513, -- 41 addi  x10, x0, 0
  0x00000073  -- 42 ecall
], []⟩

/-! ## Magnitude bookkeeping

Every intermediate of the run stays well below `2^63`; the proofs below are the
crude additive bounds, which is all the bounded rewrites need. -/

/-- The determinant of a 17-bit matrix has magnitude at most `2·131071² < 2³⁵`. -/
theorem det_bnd {P Q R Sv : Int} (hP : |P| ≤ 131071) (hQ : |Q| ≤ 131071)
    (hR : |R| ≤ 131071) (hS : |Sv| ≤ 131071) :
    |P * Sv - R * Q| ≤ 34359214082 := by
  have h := bnd_sub (bnd_mul hP hS) (bnd_mul hR hQ)
  calc |P * Sv - R * Q| ≤ 131071 * 131071 + 131071 * 131071 := h
    _ = 34359214082 := by norm_num

/-- `Int.tmod` never grows its dividend: `|a % b| = |a| % |b| ≤ |a|`, uniformly
in `b` — including `b = 0`, where `Int.tmod a 0 = a`. -/
theorem abs_tmod_le (a b : Int) : |Int.tmod a b| ≤ |a| := by
  rw [← Int.natCast_natAbs, ← Int.natCast_natAbs a, Int.natAbs_tmod]
  exact_mod_cast Nat.mod_le a.natAbs b.natAbs

/-- A 0/1 indicator has magnitude at most one. -/
theorem flag_bnd (c : Prop) [Decidable c] : |(if c then (1 : Int) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

/-- The difference of two 0/1 indicators — the net `slt` selector — lies in
`{−1, 0, 1}`. -/
theorem sel_bnd (c₁ c₂ : Prop) [Decidable c₁] [Decidable c₂] :
    |(if c₁ then (1 : Int) else 0) - (if c₂ then (1 : Int) else 0)| ≤ 1 := by
  split_ifs <;> norm_num

/-- `a = |d|` really is the absolute value, so it is bounded by any bound on `d`. -/
theorem abs_form_bnd {D A : Int} (hD : |D| ≤ A) :
    |D - D * ((if D < 0 then (1 : Int) else 0) + (if D < 0 then (1 : Int) else 0))| ≤ A := by
  rw [Spec.abs_spec, abs_abs]
  exact hD

/-- `na = 0 − a` is bounded by any bound on `a`. -/
theorem neg_bnd {a A : Int} (ha : |a| ≤ A) : |0 - a| ≤ A := by
  rw [zero_sub, abs_neg]; exact ha

/-! ### Output range

The two committed words must round-trip through `BitVec.toInt`, so they need a
`2^63` bound. Both selectors are abstract here, which is what lets the bound be
applied to the emitted expression without naming its `if` conditions. -/

/-- Crude range bound for the first committed word, `v₀ + (b₀₀ − v₀)·c`. -/
theorem body_bnd {r a b σ z c : Int} (hr : |r| ≤ 131071) (hb : |b| ≤ 131071)
    (ha : |a| ≤ 34359214082) (hσ : |σ| ≤ 1) (hz : |z| ≤ 1) (hc : |c| ≤ 1) :
    |(r - a * σ + a * z) + (b - (r - a * σ + a * z)) * c| ≤ 137437249541 := by
  have h2 : |r - a * σ + a * z| ≤ 131071 + 34359214082 * 1 + 34359214082 * 1 :=
    bnd_add (bnd_sub hr (bnd_mul ha hσ)) (bnd_mul ha hz)
  exact bnd_mono (bnd_add h2 (bnd_mul (bnd_sub hb h2) hc)) (by norm_num)

/-- Crude range bound for the second committed word, `w₁ + (b₁₀ − w₁)·c`. -/
theorem body_bnd2 {r a b σ c : Int} (hr : |r| ≤ 131071) (hb : |b| ≤ 131071)
    (ha : |a| ≤ 34359214082) (hσ : |σ| ≤ 1) (hc : |c| ≤ 1) :
    |(r - a * σ) + (b - (r - a * σ)) * c| ≤ 137437249541 := by
  have h2 : |r - a * σ| ≤ 131071 + 34359214082 * 1 := bnd_sub hr (bnd_mul ha hσ)
  exact bnd_mono (bnd_add h2 (bnd_mul (bnd_sub hb h2) hc)) (by norm_num)

/-- Both emitted coordinates stay inside the signed 64-bit range. -/
theorem prog_fst_bnd {P Q R Sv : Int} (hP : |P| ≤ 131071) (hQ : |Q| ≤ 131071)
    (hR : |R| ≤ 131071) (hS : |Sv| ≤ 131071) :
    |(Spec.prog P R Q Sv).1| ≤ 137437249541 := by
  have hA := abs_form_bnd (det_bnd hP hQ hR hS)
  have hR0 : |Int.tmod P (P * Sv - R * Q)| ≤ 131071 := (abs_tmod_le _ _).trans hP
  simp only [Spec.prog]
  exact body_bnd hR0 hP hA (sel_bnd _ _) (flag_bnd _) (flag_bnd _)

theorem prog_snd_bnd {P Q R Sv : Int} (hP : |P| ≤ 131071) (hQ : |Q| ≤ 131071)
    (hR : |R| ≤ 131071) (hS : |Sv| ≤ 131071) :
    |(Spec.prog P R Q Sv).2| ≤ 137437249541 := by
  have hA := abs_form_bnd (det_bnd hP hQ hR hS)
  have hR1 : |Int.tmod Q (P * Sv - R * Q)| ≤ 131071 := (abs_tmod_le _ _).trans hQ
  simp only [Spec.prog]
  exact body_bnd2 hR1 hQ hA (sel_bnd _ _) (flag_bnd _)

/-! ## The machine-level run -/

set_option maxHeartbeats 4000000 in
/-- **The machine-level run.** Forty-three checked instructions, fifty-seven
modeled cycles, and the two committed output words in integer form — which are
exactly `Spec.prog`'s two coordinates. -/
theorem run_core {regions : MemoryRegions} {s : State} {W : Nat}
    (outBase : Nat) (P Q R Sv : Int)
    (hpc : s.pc = pcAt 0)
    (hx0 : snapOf s .x0 = 0)
    (hx10 : snapOf s .x10 = 2097152)
    (hx11 : snapOf s .x11 = (outBase : Int))
    (hP : s.getMem (BitVec.ofNat 64 2097160) = iw P)
    (hR : s.getMem (BitVec.ofNat 64 2097168) = iw R)
    (hQ : s.getMem (BitVec.ofNat 64 2097176) = iw Q)
    (hS : s.getMem (BitVec.ofNat 64 2097184) = iw Sv)
    (pL0 : regions.permits image 2097160 8 false = true)
    (pL1 : regions.permits image 2097168 8 false = true)
    (pL2 : regions.permits image 2097176 8 false = true)
    (pL3 : regions.permits image 2097184 8 false = true)
    (pS0 : regions.permits image outBase 8 true = true)
    (pS1 : regions.permits image (outBase + 8) 8 true = true)
    (hfit : outBase + 16 ≤ MEMORY_BYTES)
    (halign : outBase % 8 = 0)
    (hPb : |P| ≤ 131071) (hQb : |Q| ≤ 131071) (hRb : |R| ≤ 131071) (hSb : |Sv| ≤ 131071)
    (hW : 57 ≤ W) :
    let result := execute image W s (some regions)
    result.exit = .success ∧ result.cycles ≤ 57 ∧
      result.state.getMem (BitVec.ofNat 64 outBase) = iw (Spec.prog P R Q Sv).1 ∧
      result.state.getMem (BitVec.ofNat 64 (outBase + 8)) = iw (Spec.prog P R Q Sv).2 := by
  -- magnitude bookkeeping, shared by every bounded step
  have hDb := det_bnd hPb hQb hRb hSb
  have hAb := abs_form_bnd hDb
  have hR0b : |Int.tmod P (P * Sv - R * Q)| ≤ 131071 := (abs_tmod_le _ _).trans hPb
  have hR1b : |Int.tmod Q (P * Sv - R * Q)| ≤ 131071 := (abs_tmod_le _ _).trans hQb
  obtain ⟨hDlo, hDhi⟩ := range_of_bnd hDb (by norm_num)
  obtain ⟨hPlo, hPhi⟩ := range_of_bnd hPb (by norm_num)
  obtain ⟨hQlo, hQhi⟩ := range_of_bnd hQb (by norm_num)
  obtain ⟨hAlo, hAhi⟩ := range_of_bnd hAb (by norm_num)
  obtain ⟨hNAlo, hNAhi⟩ := range_of_bnd (neg_bnd hAb) (by norm_num)
  obtain ⟨hT0lo, hT0hi⟩ := range_of_bnd (bnd_add hR0b hR0b) (by norm_num)
  obtain ⟨hT1lo, hT1hi⟩ := range_of_bnd (bnd_add hR1b hR1b) (by norm_num)
  -- entry
  have h0 : Running regions image s 0 0 0 s (snapOf s) s.getMem := Running.enter hpc
  -- 0..3: the four basis slots
  have h1 := h0.ld (rd := .x6) (rs1 := .x10) (off := 8) (addr := 2097160) (v := P)
    (haddr := by rw [h0.regs .x10, hx10]; decide) (hperm := pL0)
    (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hP)
  have h2 := h1.ld (rd := .x7) (rs1 := .x10) (off := 16) (addr := 2097168) (v := R)
    (haddr := by rw [h1.regs .x10]; simp only [upd]; norm_num; rw [hx10]; decide) (hperm := pL1)
    (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hR)
  have h3 := h2.ld (rd := .x28) (rs1 := .x10) (off := 24) (addr := 2097176) (v := Q)
    (haddr := by rw [h2.regs .x10]; simp only [upd]; norm_num; rw [hx10]; decide) (hperm := pL2)
    (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hQ)
  have h4 := h3.ld (rd := .x29) (rs1 := .x10) (off := 32) (addr := 2097184) (v := Sv)
    (haddr := by rw [h3.regs .x10]; simp only [upd]; norm_num; rw [hx10]; decide) (hperm := pL3)
    (hfit := by unfold MEMORY_BYTES; omega) (halign := by omega) (hv := hS)
  -- 4..6: the determinant
  have h5 := h4.mul (rd := .x30) (rs1 := .x6) (rs2 := .x29)
  have h6 := h5.mul (rd := .x31) (rs1 := .x7) (rs2 := .x28)
  have h7 := h6.sub (rd := .x30) (rs1 := .x30) (rs2 := .x31)
  -- 7..10: the branchless absolute value
  have h8 := h7.slt (rd := .x31) (rs1 := .x30) (rs2 := .x0)
    (lo1 := by simp only [upd, hx0]; exact hDlo) (hi1 := by simp only [upd, hx0]; exact hDhi)
    (lo2 := by norm_num [upd, hx0]) (hi2 := by norm_num [upd, hx0])
  have h9 := h8.add (rd := .x31) (rs1 := .x31) (rs2 := .x31)
  have h10 := h9.mul (rd := .x31) (rs1 := .x30) (rs2 := .x31)
  have h11 := h10.sub (rd := .x12) (rs1 := .x30) (rs2 := .x31)
  have h12 := h11.sub (rd := .x13) (rs1 := .x0) (rs2 := .x12)
  -- 12..18: centre the first coordinate
  have h13 := h12.rem (rd := .x14) (rs1 := .x6) (rs2 := .x30)
    (lo1 := by simp only [upd, hx0]; exact hPlo) (hi1 := by simp only [upd, hx0]; exact hPhi)
    (lo2 := by simp only [upd, hx0]; exact hDlo) (hi2 := by simp only [upd, hx0]; exact hDhi)
  have h14 := h13.add (rd := .x16) (rs1 := .x14) (rs2 := .x14)
  have h15 := h14.slt (rd := .x17) (rs1 := .x12) (rs2 := .x16)
    (lo1 := by simp only [upd, hx0]; exact hAlo) (hi1 := by simp only [upd, hx0]; exact hAhi)
    (lo2 := by simp only [upd, hx0]; exact hT0lo) (hi2 := by simp only [upd, hx0]; exact hT0hi)
  have h16 := h15.slt (rd := .x18) (rs1 := .x16) (rs2 := .x13)
    (lo1 := by simp only [upd, hx0]; exact hT0lo) (hi1 := by simp only [upd, hx0]; exact hT0hi)
    (lo2 := by simp only [upd, hx0]; exact hNAlo) (hi2 := by simp only [upd, hx0]; exact hNAhi)
  have h17 := h16.sub (rd := .x17) (rs1 := .x17) (rs2 := .x18)
  have h18 := h17.mul (rd := .x17) (rs1 := .x12) (rs2 := .x17)
  have h19 := h18.sub (rd := .x14) (rs1 := .x14) (rs2 := .x17)
  -- 19..25: centre the second coordinate
  have h20 := h19.rem (rd := .x15) (rs1 := .x28) (rs2 := .x30)
    (lo1 := by simp only [upd, hx0]; exact hQlo) (hi1 := by simp only [upd, hx0]; exact hQhi)
    (lo2 := by simp only [upd, hx0]; exact hDlo) (hi2 := by simp only [upd, hx0]; exact hDhi)
  have h21 := h20.add (rd := .x16) (rs1 := .x15) (rs2 := .x15)
  have h22 := h21.slt (rd := .x17) (rs1 := .x12) (rs2 := .x16)
    (lo1 := by simp only [upd, hx0]; exact hAlo) (hi1 := by simp only [upd, hx0]; exact hAhi)
    (lo2 := by simp only [upd, hx0]; exact hT1lo) (hi2 := by simp only [upd, hx0]; exact hT1hi)
  have h23 := h22.slt (rd := .x18) (rs1 := .x16) (rs2 := .x13)
    (lo1 := by simp only [upd, hx0]; exact hT1lo) (hi1 := by simp only [upd, hx0]; exact hT1hi)
    (lo2 := by simp only [upd, hx0]; exact hNAlo) (hi2 := by simp only [upd, hx0]; exact hNAhi)
  have h24 := h23.sub (rd := .x17) (rs1 := .x17) (rs2 := .x18)
  have h25 := h24.mul (rd := .x17) (rs1 := .x12) (rs2 := .x17)
  have h26 := h25.sub (rd := .x15) (rs1 := .x15) (rs2 := .x17)
  -- 26..29: the degenerate rescue, `or` + `sltiu` fused
  have h27 := h26.orIsZero (rt := .x16) (rd := .x17) (rs1 := .x14) (rs2 := .x15)
    (imm := 1)
    (lo1 := by
      simp only [upd, hx0]
      exact (range_of_bnd (bnd_sub hR0b (bnd_mul hAb (sel_bnd _ _))) (by norm_num)).1)
    (hi1 := by
      simp only [upd, hx0]
      exact (range_of_bnd (bnd_sub hR0b (bnd_mul hAb (sel_bnd _ _))) (by norm_num)).2)
    (lo2 := by
      simp only [upd, hx0]
      exact (range_of_bnd (bnd_sub hR1b (bnd_mul hAb (sel_bnd _ _))) (by norm_num)).1)
    (hi2 := by
      simp only [upd, hx0]
      exact (range_of_bnd (bnd_sub hR1b (bnd_mul hAb (sel_bnd _ _))) (by norm_num)).2)
  have h28 := h27.mul (rd := .x17) (rs1 := .x12) (rs2 := .x17)
  have h29 := h28.add (rd := .x14) (rs1 := .x14) (rs2 := .x17)
  -- 30..31: the fallback threshold `T = 2^18`
  have h30 := h29.lui (rd := .x19) (imm := 64) (c := 262144)
  have h31 := h30.slt (rd := .x19) (rs1 := .x19) (rs2 := .x12)
    (lo1 := by norm_num [upd, hx0]) (hi1 := by norm_num [upd, hx0])
    (lo2 := by simp only [upd, hx0]; exact hAlo) (hi2 := by simp only [upd, hx0]; exact hAhi)
  -- 32..37: the two blended outputs
  have h32 := h31.sub (rd := .x20) (rs1 := .x6) (rs2 := .x14)
  have h33 := h32.mul (rd := .x20) (rs1 := .x20) (rs2 := .x19)
  have h34 := h33.add (rd := .x20) (rs1 := .x14) (rs2 := .x20)
  have h35 := h34.sub (rd := .x21) (rs1 := .x28) (rs2 := .x15)
  have h36 := h35.mul (rd := .x21) (rs1 := .x21) (rs2 := .x19)
  have h37 := h36.add (rd := .x21) (rs1 := .x15) (rs2 := .x21)
  -- 38..39: commit
  have h38 := h37.sd (rs1 := .x11) (rs2 := .x20) (off := 0) (addr := outBase)
    (haddr := by
      rw [h37.regs .x11]; simp only [upd]; norm_num
      rw [hx11]
      simp [iw, BitVec.ofInt_natCast])
    (hperm := pS0) (hfit := by omega) (halign := halign)
  have h39 := h38.sd (rs1 := .x11) (rs2 := .x21) (off := 8) (addr := outBase + 8)
    (haddr := by
      rw [h38.regs .x11]; simp only [upd]; norm_num
      rw [hx11]
      show BitVec.ofInt 64 (outBase : Int) + (8 : Word) = BitVec.ofNat 64 (outBase + 8)
      rw [BitVec.ofInt_natCast, show (8 : Word) = BitVec.ofNat 64 8 from rfl, word_add])
    (hperm := pS1) (hfit := by omega) (halign := by omega)
  -- 40..41: arm the HALT
  have h40 := h39.addi (rd := .x5) (rs1 := .x0) (imm := 1) (c := 1)
  have h41 := h40.addi (rd := .x10) (rs1 := .x0) (imm := 0) (c := 0)
  -- 42: ECALL
  obtain ⟨hexit, hstate, hcycles⟩ := h41.finish
    (selector := by norm_num [upd, hx0]) (status := by norm_num [upd, hx0])
    (fetched := h41.fetchEcall) (fuel := by omega)
  have hne : (BitVec.ofNat 64 outBase : Word) ≠ BitVec.ofNat 64 (outBase + 8) := by
    refine word_ne ?_ ?_ (by omega) <;> (unfold MEMORY_BYTES at hfit; omega)
  refine ⟨hexit, by omega, ?_, ?_⟩
  · rw [hstate, h41.mems (BitVec.ofNat 64 outBase)]
    simp only [if_neg hne, if_pos rfl]
    congr 1
  · rw [hstate, h41.mems (BitVec.ofNat 64 (outBase + 8))]
    simp only [if_pos rfl]
    congr 1

end HermiteSVP.Machine
