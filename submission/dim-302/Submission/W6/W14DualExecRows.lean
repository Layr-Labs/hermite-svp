import Submission.W6.W14DualExecLeaves

/-!
# Wave-14 Block-Row Unpack & Pack Execution Proofs (`W14DualExecRows`)

Certifies the two `IsFullCalleeSaved` block-row adapter loops in `W14DualProgram.lean`
(`0` stack, `0` `DIV`/`REM`):
1. **`w14UnpackBlockRows_spec` (`44` instrs):**
   Unpacks host `CellLayout64.basis[a..a+q-1, 0..n-1]` (stride `1024 × 168`) into contiguous
   `bBlockPtr` (`q * n * L_B` signed 64-bit two's-complement limbs), touching ONLY `bBlockPtr`
   and `regSave[0..8]` and preserving ALL `IsFullCalleeSaved` registers!
2. **`w14PackBlockRows_spec` (`45` instrs):**
   Packs contiguous `bBlockPtr` (`q * n * L_B` limbs, with `|entry| < 2^{608} = 2^{32*19}`)
   back into canonical `CellLayout64.basis[a..a+q-1, 0..n-1]` (`cap = 19`), touching ONLY
   those basis cells and `regSave[0..8]`, preserving ALL `IsFullCalleeSaved` registers,
   and directly discharging `CellHeap64.Realizes` via `realizes_of_pack_basis_rows`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W14.DualExecRows

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram
open HermiteSVP.W14.DualExecLeaves
open Compressor.Common Compressor.Adapters

private theorem row_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem row_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem row_bv64_shl3 {x : Nat} (hx : x < 2 ^ 61) :
    BitVec.ofNat 64 x <<< (3#6).toNat = BitVec.ofNat 64 (8 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 3) % 2 ^ 64 = 8 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem row_bv64_shl10 {x : Nat} (hx : x < 2 ^ 54) :
    BitVec.ofNat 64 x <<< (10#6).toNat = BitVec.ofNat 64 (1024 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
  change (x <<< 10) % 2 ^ 64 = 1024 * x
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega

private theorem row_bv64_mul (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

private theorem row_readWords_of_mem_eq {s1 s2 : State} (hm : s1.mem = s2.mem) :
    ∀ (m : Nat) (p : Word), s1.readWords p m = s2.readWords p m := by
  intro m; induction m with
  | zero => intro _; rfl
  | succ m ih => intro p; simp only [MachineState.readWords, MachineState.getMem, hm, ih]

private theorem row_readWords_of_rdW_eq {s1 s2 : State} :
    ∀ (m ptr : Nat), (∀ i < m, rdW s1 (ptr + 8 * i) = rdW s2 (ptr + 8 * i)) →
      s1.readWords (BitVec.ofNat 64 ptr) m = s2.readWords (BitVec.ofNat 64 ptr) m := by
  intro m; induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro ptr h
    simp only [MachineState.readWords]
    have h0 : s1.getMem (BitVec.ofNat 64 ptr) = s2.getMem (BitVec.ofNat 64 ptr) := by
      simpa only [rdW, Nat.mul_zero, Nat.add_zero] using h 0 (Nat.zero_lt_succ m)
    have htl : s1.readWords (BitVec.ofNat 64 ptr + 8) m = s2.readWords (BitVec.ofNat 64 ptr + 8) m := by
      rw [show BitVec.ofNat 64 ptr + 8 = BitVec.ofNat 64 (ptr + 8) from bv64_add ptr 8]
      exact ih (ptr + 8) fun i hi => by
        have := h (i + 1) (by omega)
        rwa [show ptr + 8 * (i + 1) = ptr + 8 + 8 * i by omega] at this
    rw [h0, htl]

private theorem row_digit32CellValid_of_mem_eq {s1 s2 : State} {ptr cap : Nat}
    (hm : s1.mem = s2.mem) (hv : Digit32CellValid s2 ptr cap) : Digit32CellValid s1 ptr cap := by
  rcases hv with ⟨h1, h2, h3, h4, h5⟩
  exact ⟨h1, by unfold cellUsedLen rdW MachineState.getMem at *; rw [hm]; exact h2,
    by unfold cellUsedLen rdW MachineState.getMem at *; rw [hm]; exact h3,
    fun i hi => by unfold cellUsedLen rdW MachineState.getMem at *; rw [hm] at hi ⊢; exact h4 i hi,
    by unfold rdW MachineState.getMem at *; rw [hm]; exact h5⟩

private theorem row_cellValid_of_mem_eq {s1 s2 : State} {p : Word} {cap : Nat}
    (hm : s1.mem = s2.mem) (hv : Digit32Cell.Valid s2 p cap) : Digit32Cell.Valid s1 p cap := by
  have hu : Digit32Cell.usedLength s1 p = Digit32Cell.usedLength s2 p := by
    unfold Digit32Cell.usedLength MachineState.getMem; rw [hm]
  have hw : Digit32Cell.words s1 p = Digit32Cell.words s2 p := by
    unfold Digit32Cell.words; rw [hu]; exact row_readWords_of_mem_eq hm _ _
  exact ⟨hu ▸ hv.positive, hu ▸ hv.fits, hw ▸ hv.digits, hw ▸ hv.canonical,
    by unfold MachineState.getMem at *; rw [hm]; exact hv.signBit⟩

private theorem row_cellValue_of_mem_eq {s1 s2 : State} {p : Word} (hm : s1.mem = s2.mem) :
    Digit32Cell.value s1 p = Digit32Cell.value s2 p := by
  unfold Digit32Cell.value Digit32Cell.sign Digit32Cell.words Digit32Cell.usedLength
  simp only [MachineState.getMem, hm, row_readWords_of_mem_eq hm]

/-- Helper: cell payload pointer at `(row, col)` relative to `basisBase = heap + Kind.basis.base + 16`. -/
def basisEntryPtr (basisBase row col : Nat) : Nat :=
  basisBase + (1024 * row + col) * 168

theorem basisEntryPtr_eq_basisCellPtr (heap row col : Nat) :
    basisEntryPtr (heap + Kind.basis.base + 16) row col = basisCellPtr heap row col := by
  unfold basisEntryPtr basisCellPtr
  have hs : Kind.basis.stride = 168 := by decide
  rw [hs]

/-- Exact address set modified by `w14UnpackBlockRowsCode`: `bBlockPtr[0..q*n*L_B)` and `regSave[0..9)`. -/
def UnpackRowsMod (bBlockPtr regSave q n L_B addr : Nat) : Prop :=
  InRange addr bBlockPtr (bBlockPtr + 8 * (q * n * L_B)) ∨
  InRange addr regSave (regSave + 72)

/-- Exact address set modified by `w14PackBlockRowsCode`: `basis[a..a+q-1, 0..n-1]` cells and `regSave[0..9)`. -/
def PackRowsMod (basisBase regSave a q n addr : Nat) : Prop :=
  (∃ r < q, ∃ c < n, InRange addr (basisEntryPtr basisBase (a + r) c - 16)
      (basisEntryPtr basisBase (a + r) c + 8 * 19)) ∨
  InRange addr regSave (regSave + 72)

private theorem unpack_save9_spec {regions : MemoryRegions} {image : Image}
    {base regSave : Nat} {s : State} {code : List Instruction}
    (hslice : SliceAt image base code)
    (hc0 : code[0]? = some (.base (.SD .x16 .x1 (0 : BitVec 12))))
    (hc1 : code[1]? = some (.base (.SD .x16 .x8 (8 : BitVec 12))))
    (hc2 : code[2]? = some (.base (.SD .x16 .x9 (16 : BitVec 12))))
    (hc3 : code[3]? = some (.base (.SD .x16 .x18 (24 : BitVec 12))))
    (hc4 : code[4]? = some (.base (.SD .x16 .x19 (32 : BitVec 12))))
    (hc5 : code[5]? = some (.base (.SD .x16 .x20 (40 : BitVec 12))))
    (hc6 : code[6]? = some (.base (.SD .x16 .x21 (48 : BitVec 12))))
    (hc7 : code[7]? = some (.base (.SD .x16 .x22 (56 : BitVec 12))))
    (hc8 : code[8]? = some (.base (.SD .x16 .x23 (64 : BitVec 12))))
    (hsave : BufOk regions image regSave 9 true)
    (hpc : s.pc = pcAt base) (hx16 : s.getReg .x16 = BitVec.ofNat 64 regSave) :
    ∃ s1 : State, GuardedRuns regions image s s1 9 9 ∧
      s1.pc = pcAt (base + 9) ∧
      (∀ r, s1.getReg r = s.getReg r) ∧
      MemOnlyIn s s1 regSave (regSave + 72) ∧
      rdW s1 (regSave + 0)  = s.getReg .x1  ∧ rdW s1 (regSave + 8)  = s.getReg .x8  ∧
      rdW s1 (regSave + 16) = s.getReg .x9  ∧ rdW s1 (regSave + 24) = s.getReg .x18 ∧
      rdW s1 (regSave + 32) = s.getReg .x19 ∧ rdW s1 (regSave + 40) = s.getReg .x20 ∧
      rdW s1 (regSave + 48) = s.getReg .x21 ∧ rdW s1 (regSave + 56) = s.getReg .x22 ∧
      rdW s1 (regSave + 64) = s.getReg .x23 := by
  have hlt : regSave + 72 ≤ 2 ^ 64 := by have := hsave.lt_pow64; omega
  have hf : ∀ k instr, code[k]? = some instr → ∀ (st : State), st.pc = pcAt (base + k) → fetch image st = some instr :=
    fun k instr hk st hp => by
      have hlen : k < code.length := by
        cases h : code[k]? with
        | none => rw [h] at hk; cases hk
        | some _ => exact (List.getElem?_eq_some_iff.mp hk).1
      have hget : code[k]'hlen = instr := by
        have := List.getElem?_eq_getElem hlen; rw [hk] at this; exact Option.some.inj this.symm
      rw [← hget]; exact fetch_of_slice hslice hlen hp
  obtain ⟨a1, r1, p1, w0, f0, g1⟩ := step_sd_buf_ex (regions := regions) (hf 0 _ hc0 s hpc) hpc hsave (i := 0) (by decide) (by rw [hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a2, r2, p2, w1, f1, g2⟩ := step_sd_buf_ex (regions := regions) (hf 1 _ hc1 a1 p1) p1 hsave (i := 1) (by decide) (by rw [g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a3, r3, p3, w2, f2, g3⟩ := step_sd_buf_ex (regions := regions) (hf 2 _ hc2 a2 p2) p2 hsave (i := 2) (by decide) (by rw [g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a4, r4, p4, w3, f3, g4⟩ := step_sd_buf_ex (regions := regions) (hf 3 _ hc3 a3 p3) p3 hsave (i := 3) (by decide) (by rw [g3 .x16, g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a5, r5, p5, w4, f4, g5⟩ := step_sd_buf_ex (regions := regions) (hf 4 _ hc4 a4 p4) p4 hsave (i := 4) (by decide) (by rw [g4 .x16, g3 .x16, g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a6, r6, p6, w5, f5, g6⟩ := step_sd_buf_ex (regions := regions) (hf 5 _ hc5 a5 p5) p5 hsave (i := 5) (by decide) (by rw [g5 .x16, g4 .x16, g3 .x16, g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a7, r7, p7, w6, f6, g7⟩ := step_sd_buf_ex (regions := regions) (hf 6 _ hc6 a6 p6) p6 hsave (i := 6) (by decide) (by rw [g6 .x16, g5 .x16, g4 .x16, g3 .x16, g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a8, r8, p8, w7, f7, g8⟩ := step_sd_buf_ex (regions := regions) (hf 7 _ hc7 a7 p7) p7 hsave (i := 7) (by decide) (by rw [g7 .x16, g6 .x16, g5 .x16, g4 .x16, g3 .x16, g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a9, r9, p9, w8, f8, g9⟩ := step_sd_buf_ex (regions := regions) (hf 8 _ hc8 a8 p8) p8 hsave (i := 8) (by decide) (by rw [g8 .x16, g7 .x16, g6 .x16, g5 .x16, g4 .x16, g3 .x16, g2 .x16, g1 .x16, hx16]; exact bv64_add_sext12_nat (by decide))
  have hm : MemOnlyIn s a9 regSave (regSave + 72) := fun addr ha hdisj => by
    rw [f8 addr ha (by omega), f7 addr ha (by omega), f6 addr ha (by omega), f5 addr ha (by omega),
        f4 addr ha (by omega), f3 addr ha (by omega), f2 addr ha (by omega), f1 addr ha (by omega),
        f0 addr ha (by omega)]
  have hg : ∀ r, a9.getReg r = s.getReg r := fun r =>
    (g9 r).trans ((g8 r).trans ((g7 r).trans ((g6 r).trans ((g5 r).trans ((g4 r).trans ((g3 r).trans ((g2 r).trans (g1 r))))))))
  refine ⟨a9, (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9, p9, hg, hm,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega),
        f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), f1 _ (by omega) (by omega), w0]
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega),
        f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), f2 _ (by omega) (by omega), w1, g1]
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega),
        f4 _ (by omega) (by omega), f3 _ (by omega) (by omega), w2, g2, g1]
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega),
        f4 _ (by omega) (by omega), w3, g3, g2, g1]
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), f5 _ (by omega) (by omega),
        w4, g4, g3, g2, g1]
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), f6 _ (by omega) (by omega), w5, g5, g4, g3, g2, g1]
  · rw [f8 _ (by omega) (by omega), f7 _ (by omega) (by omega), w6, g6, g5, g4, g3, g2, g1]
  · rw [f8 _ (by omega) (by omega), w7, g7, g6, g5, g4, g3, g2, g1]
  · rw [w8, g8, g7, g6, g5, g4, g3, g2, g1]

private theorem unpack_restore9_ret_spec {regions : MemoryRegions} {image : Image}
    {base off regSave : Nat} {s s0 : State} {code : List Instruction} {retPC : BitVec 64}
    (hslice : SliceAt image base code)
    (hc0 : code[off + 0]?  = some (.base (.ADDI .x16 .x8 (0 : BitVec 12))))
    (hc1 : code[off + 1]?  = some (.base (.LD .x1  .x16 (0  : BitVec 12))))
    (hc2 : code[off + 2]?  = some (.base (.LD .x8  .x16 (8  : BitVec 12))))
    (hc3 : code[off + 3]?  = some (.base (.LD .x9  .x16 (16 : BitVec 12))))
    (hc4 : code[off + 4]?  = some (.base (.LD .x18 .x16 (24 : BitVec 12))))
    (hc5 : code[off + 5]?  = some (.base (.LD .x19 .x16 (32 : BitVec 12))))
    (hc6 : code[off + 6]?  = some (.base (.LD .x20 .x16 (40 : BitVec 12))))
    (hc7 : code[off + 7]?  = some (.base (.LD .x21 .x16 (48 : BitVec 12))))
    (hc8 : code[off + 8]?  = some (.base (.LD .x22 .x16 (56 : BitVec 12))))
    (hc9 : code[off + 9]?  = some (.base (.LD .x23 .x16 (64 : BitVec 12))))
    (hc10 : code[off + 10]? = some (.base (.JALR .x0 .x1 (0 : BitVec 12))))
    (hsave : BufOk regions image regSave 9 false)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt (base + off)) (hx8 : s.getReg .x8 = BitVec.ofNat 64 regSave)
    (hcs_other : ∀ r, (r = .x2 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27) → s.getReg r = s0.getReg r)
    (hra0 : s0.getReg .x1 = retPC)
    (hs0 : rdW s (regSave + 0)  = s0.getReg .x1  ∧ rdW s (regSave + 8)  = s0.getReg .x8  ∧
           rdW s (regSave + 16) = s0.getReg .x9  ∧ rdW s (regSave + 24) = s0.getReg .x18 ∧
           rdW s (regSave + 32) = s0.getReg .x19 ∧ rdW s (regSave + 40) = s0.getReg .x20 ∧
           rdW s (regSave + 48) = s0.getReg .x21 ∧ rdW s (regSave + 56) = s0.getReg .x22 ∧
           rdW s (regSave + 64) = s0.getReg .x23) :
    ∃ sf : State, GuardedRuns regions image s sf 11 11 ∧
      sf.pc = retPC ∧ sf.mem = s.mem ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hf : ∀ k instr, code[off + k]? = some instr → ∀ (st : State), st.pc = pcAt (base + (off + k)) → fetch image st = some instr :=
    fun k instr hk st hp => by
      have hlen : off + k < code.length := by
        cases h : code[off + k]? with
        | none => rw [h] at hk; cases hk
        | some _ => exact (List.getElem?_eq_some_iff.mp hk).1
      have hget : code[off + k]'hlen = instr := by
        have := List.getElem?_eq_getElem hlen; rw [hk] at this; exact Option.some.inj this.symm
      rw [← hget]; exact fetch_of_slice hslice hlen hp
  obtain ⟨a0, r0, p0, m0, x16_0, g0⟩ := step_mv_ex (regions := regions) (hf 0 _ hc0 s hpc) hpc (by decide)
  obtain ⟨a1, r1, p1, m1, x1_1, g1⟩ := step_ld_buf_ex (regions := regions) (hf 1 _ hc1 a0 p0) p0 hsave (i := 0) (by decide) (by rw [x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a2, r2, p2, m2, x8_2, g2⟩ := step_ld_buf_ex (regions := regions) (hf 2 _ hc2 a1 p1) p1 hsave (i := 1) (by decide) (by rw [g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a3, r3, p3, m3, x9_3, g3⟩ := step_ld_buf_ex (regions := regions) (hf 3 _ hc3 a2 p2) p2 hsave (i := 2) (by decide) (by rw [g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a4, r4, p4, m4, x18_4, g4⟩ := step_ld_buf_ex (regions := regions) (hf 4 _ hc4 a3 p3) p3 hsave (i := 3) (by decide) (by rw [g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a5, r5, p5, m5, x19_5, g5⟩ := step_ld_buf_ex (regions := regions) (hf 5 _ hc5 a4 p4) p4 hsave (i := 4) (by decide) (by rw [g4 .x16 (by decide), g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a6, r6, p6, m6, x20_6, g6⟩ := step_ld_buf_ex (regions := regions) (hf 6 _ hc6 a5 p5) p5 hsave (i := 5) (by decide) (by rw [g5 .x16 (by decide), g4 .x16 (by decide), g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a7, r7, p7, m7, x21_7, g7⟩ := step_ld_buf_ex (regions := regions) (hf 7 _ hc7 a6 p6) p6 hsave (i := 6) (by decide) (by rw [g6 .x16 (by decide), g5 .x16 (by decide), g4 .x16 (by decide), g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a8, r8, p8, m8, x22_8, g8⟩ := step_ld_buf_ex (regions := regions) (hf 8 _ hc8 a7 p7) p7 hsave (i := 7) (by decide) (by rw [g7 .x16 (by decide), g6 .x16 (by decide), g5 .x16 (by decide), g4 .x16 (by decide), g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a9, r9, p9, m9, x23_9, g9⟩ := step_ld_buf_ex (regions := regions) (hf 9 _ hc9 a8 p8) p8 hsave (i := 8) (by decide) (by rw [g8 .x16 (by decide), g7 .x16 (by decide), g6 .x16 (by decide), g5 .x16 (by decide), g4 .x16 (by decide), g3 .x16 (by decide), g2 .x16 (by decide), g1 .x16 (by decide), x16_0, hx8]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hm9 : a9.mem = s.mem := m9.trans (m8.trans (m7.trans (m6.trans (m5.trans (m4.trans (m3.trans (m2.trans (m1.trans m0))))))))
  have hx1_9 : a9.getReg .x1 = retPC := by
    rw [g9 .x1 (by decide), g8 .x1 (by decide), g7 .x1 (by decide), g6 .x1 (by decide), g5 .x1 (by decide),
        g4 .x1 (by decide), g3 .x1 (by decide), g2 .x1 (by decide), x1_1]
    rw [show rdW a0 (regSave + 8 * 0) = rdW s (regSave + 0) by unfold rdW MachineState.getMem; rw [m0]]
    exact hs0.1.trans hra0
  obtain ⟨sf, rf, pf, mf, gf⟩ := step_ret_pc_ex (regions := regions) (hf 10 _ hc10 a9 p9) p9 hx1_9 halign
  refine ⟨sf, (((((((((r0.thenDo r1).thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo rf,
    pf, mf.trans hm9, fun r hr => ?_⟩
  rcases hr with rfl | hcs'
  · rw [gf .x2, g9 .x2 (by decide), g8 .x2 (by decide), g7 .x2 (by decide), g6 .x2 (by decide),
        g5 .x2 (by decide), g4 .x2 (by decide), g3 .x2 (by decide), g2 .x2 (by decide),
        g1 .x2 (by decide), g0 .x2 (by decide)]; exact hcs_other .x2 (Or.inl rfl)
  · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [gf .x1, hx1_9, hra0]
    · rw [gf .x8, g9 .x8 (by decide), g8 .x8 (by decide), g7 .x8 (by decide), g6 .x8 (by decide), g5 .x8 (by decide), g4 .x8 (by decide), g3 .x8 (by decide), x8_2]
      rw [show rdW a1 (regSave + 8 * 1) = rdW s (regSave + 8) by unfold rdW MachineState.getMem; rw [m1, m0]]; exact hs0.2.1
    · rw [gf .x9, g9 .x9 (by decide), g8 .x9 (by decide), g7 .x9 (by decide), g6 .x9 (by decide), g5 .x9 (by decide), g4 .x9 (by decide), x9_3]
      rw [show rdW a2 (regSave + 8 * 2) = rdW s (regSave + 16) by unfold rdW MachineState.getMem; rw [m2, m1, m0]]; exact hs0.2.2.1
    · rw [gf .x18, g9 .x18 (by decide), g8 .x18 (by decide), g7 .x18 (by decide), g6 .x18 (by decide), g5 .x18 (by decide), x18_4]
      rw [show rdW a3 (regSave + 8 * 3) = rdW s (regSave + 24) by unfold rdW MachineState.getMem; rw [m3, m2, m1, m0]]; exact hs0.2.2.2.1
    · rw [gf .x19, g9 .x19 (by decide), g8 .x19 (by decide), g7 .x19 (by decide), g6 .x19 (by decide), x19_5]
      rw [show rdW a4 (regSave + 8 * 4) = rdW s (regSave + 32) by unfold rdW MachineState.getMem; rw [m4, m3, m2, m1, m0]]; exact hs0.2.2.2.2.1
    · rw [gf .x20, g9 .x20 (by decide), g8 .x20 (by decide), g7 .x20 (by decide), x20_6]
      rw [show rdW a5 (regSave + 8 * 5) = rdW s (regSave + 40) by unfold rdW MachineState.getMem; rw [m5, m4, m3, m2, m1, m0]]; exact hs0.2.2.2.2.2.1
    · rw [gf .x21, g9 .x21 (by decide), g8 .x21 (by decide), x21_7]
      rw [show rdW a6 (regSave + 8 * 6) = rdW s (regSave + 48) by unfold rdW MachineState.getMem; rw [m6, m5, m4, m3, m2, m1, m0]]; exact hs0.2.2.2.2.2.2.1
    · rw [gf .x22, g9 .x22 (by decide), x22_8]
      rw [show rdW a7 (regSave + 8 * 7) = rdW s (regSave + 56) by unfold rdW MachineState.getMem; rw [m7, m6, m5, m4, m3, m2, m1, m0]]; exact hs0.2.2.2.2.2.2.2.1
    · rw [gf .x23, x23_9]
      rw [show rdW a8 (regSave + 8 * 8) = rdW s (regSave + 64) by unfold rdW MachineState.getMem; rw [m8, m7, m6, m5, m4, m3, m2, m1, m0]]; exact hs0.2.2.2.2.2.2.2.2
    · rw [gf .x24, g9 .x24 (by decide), g8 .x24 (by decide), g7 .x24 (by decide), g6 .x24 (by decide), g5 .x24 (by decide), g4 .x24 (by decide), g3 .x24 (by decide), g2 .x24 (by decide), g1 .x24 (by decide), g0 .x24 (by decide)]; exact hcs_other .x24 (Or.inr (Or.inl rfl))
    · rw [gf .x25, g9 .x25 (by decide), g8 .x25 (by decide), g7 .x25 (by decide), g6 .x25 (by decide), g5 .x25 (by decide), g4 .x25 (by decide), g3 .x25 (by decide), g2 .x25 (by decide), g1 .x25 (by decide), g0 .x25 (by decide)]; exact hcs_other .x25 (Or.inr (Or.inr (Or.inl rfl)))
    · rw [gf .x26, g9 .x26 (by decide), g8 .x26 (by decide), g7 .x26 (by decide), g6 .x26 (by decide), g5 .x26 (by decide), g4 .x26 (by decide), g3 .x26 (by decide), g2 .x26 (by decide), g1 .x26 (by decide), g0 .x26 (by decide)]; exact hcs_other .x26 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · rw [gf .x27, g9 .x27 (by decide), g8 .x27 (by decide), g7 .x27 (by decide), g6 .x27 (by decide), g5 .x27 (by decide), g4 .x27 (by decide), g3 .x27 (by decide), g2 .x27 (by decide), g1 .x27 (by decide), g0 .x27 (by decide)]; exact hcs_other .x27 (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- **Complete Verification of `w14UnpackBlockRowsCode` (`44` instrs, `IsFullCalleeSaved`):**
Unpacks `CellLayout64.basis[a..a+q-1, 0..n-1]` into `bBlockPtr` (`q * n * L_B` signed limbs). -/
theorem w14UnpackBlockRows_spec {regions : MemoryRegions} {image : Image}
    {entryBase bBlockPtr basisBase a q n L_B regSave : Nat} {s : State} {retPC : BitVec 64}
    (hslUnpk : SliceAt image (entryBase + w14OffLib + w14OffUnpack) digit32UnpackCode)
    (hslRows : SliceAt image (entryBase + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hb : BufOk regions image bBlockPtr (q * n * L_B) true)
    (hsave : BufOk regions image regSave 9 true)
    (hcells_buf : ∀ r < q, ∀ c < n, Digit32CellBufOk regions image (basisEntryPtr basisBase (a + r) c) 19)
    (hcells_val : ∀ r < q, ∀ c < n, Digit32CellValid s (basisEntryPtr basisBase (a + r) c) 19)
    (hcells_fit : ∀ r < q, ∀ c < n,
      cellUsedLen s (basisEntryPtr basisBase (a + r) c) ≤ 2 * L_B ∧
      -(2 ^ (64 * L_B - 1) : Int) ≤ cellIntVal s (basisEntryPtr basisBase (a + r) c) ∧
      cellIntVal s (basisEntryPtr basisBase (a + r) c) < (2 ^ (64 * L_B - 1) : Int))
    (hdisj_bs : bBlockPtr + 8 * (q * n * L_B) ≤ regSave ∨ regSave + 72 ≤ bBlockPtr)
    (hdisj_bc : ∀ r < q, ∀ c < n,
      bBlockPtr + 8 * (q * n * L_B) ≤ basisEntryPtr basisBase (a + r) c - 16 ∨
      basisEntryPtr basisBase (a + r) c + 8 * 19 ≤ bBlockPtr)
    (hdisj_sc : ∀ r < q, ∀ c < n,
      regSave + 72 ≤ basisEntryPtr basisBase (a + r) c - 16 ∨
      basisEntryPtr basisBase (a + r) c + 8 * 19 ≤ regSave)
    (haq : a + q ≤ n) (hn : n ≤ 1024) (hLB1 : 1 ≤ L_B) (hLB : L_B < 2 ^ 30)
    (hbase_lt : 0x1000 + 4 * (entryBase + w14OffUnpackRows + 44) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt (entryBase + w14OffUnpackRows))
    (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 bBlockPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 basisBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 a)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 n)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_B)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 regSave) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf
        (28 + q * (5 + n * (14 + digit32UnpackCyc L_B)))
        (28 + q * (5 + n * (15 + digit32UnpackCyc L_B))) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (UnpackRowsMod bBlockPtr regSave q n L_B) ∧
      ∀ r < q, ∀ c < n,
        getS sf (bBlockPtr + 8 * ((r * n + c) * L_B)) L_B =
          cellIntVal s (basisEntryPtr basisBase (a + r) c) := by
  let base := entryBase + w14OffUnpackRows
  obtain ⟨p0, rp0, hpp0, hgp0, hmp0, hs0⟩ :=
    unpack_save9_spec hslRows rfl rfl rfl rfl rfl rfl rfl rfl rfl hsave hpc hx16
  obtain ⟨p1, rp1, hpp1, hmp1, hx8_1, hrp1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 9) (by decide) hpp0) hpp0 (by decide)
  obtain ⟨p2, rp2, hpp2, hmp2, hx9_2, hrp2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 10) (by decide) hpp1) hpp1 (by decide)
  obtain ⟨p3, rp3, hpp3, hmp3, hx18_3, hrp3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 11) (by decide) hpp2) hpp2 (by decide)
  obtain ⟨p4, rp4, hpp4, hmp4, hx19_4, hrp4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 12) (by decide) hpp3) hpp3 (by decide)
  obtain ⟨p5, rp5, hpp5, hmp5, hx20_5, hrp5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 13) (by decide) hpp4) hpp4 (by decide)
  obtain ⟨p6, rp6, hpp6, hmp6, hx21_6, hrp6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 14) (by decide) hpp5) hpp5 (by decide)
  obtain ⟨p7, rp7, hpp7, hmp7, hx22_7, hrp7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 15) (by decide) hpp6) hpp6 (by decide)
  have r_pro : GuardedRuns regions image s p7 16 16 :=
    ((((((rp0.thenDo rp1).thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7
  have hm_p7 : p7.mem = p0.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))
  have hmem_p7 : MemOnlyIn s p7 regSave (regSave + 72) := hmp0.trans (MemOnlyIn.of_mem_eq hm_p7 _ _)
  -- Row loop invariant over `r = 0..q`
  have hrow_loop : ∀ r (hr : r ≤ q),
      ∃ st : State,
        GuardedRunsLe regions image p7 st (r * (5 + n * (14 + digit32UnpackCyc L_B))) (r * (5 + n * (15 + digit32UnpackCyc L_B))) ∧
        MemOnlyIn p7 st bBlockPtr (bBlockPtr + 8 * (q * n * L_B)) ∧
        st.pc = pcAt (base + 16) ∧
        st.getReg .x8 = BitVec.ofNat 64 regSave ∧
        st.getReg .x9 = BitVec.ofNat 64 (bBlockPtr + 8 * (r * n * L_B)) ∧
        st.getReg .x18 = BitVec.ofNat 64 basisBase ∧
        st.getReg .x19 = BitVec.ofNat 64 (a + r) ∧
        st.getReg .x20 = BitVec.ofNat 64 (a + q) ∧
        st.getReg .x21 = BitVec.ofNat 64 n ∧
        st.getReg .x22 = BitVec.ofNat 64 L_B ∧
        (∀ reg, (reg = .x2 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27) → st.getReg reg = s.getReg reg) ∧
        (∀ r' < r, ∀ c < n, getS st (bBlockPtr + 8 * ((r' * n + c) * L_B)) L_B = cellIntVal s (basisEntryPtr basisBase (a + r') c)) := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨p7, (GuardedRunsLe.zero _ _ _).mono (by omega) (by omega), MemOnlyIn.refl _ _ _, hpp7,
        by rw [hrp7 .x8 (by decide), hrp6 .x8 (by decide), hrp5 .x8 (by decide), hrp4 .x8 (by decide), hrp3 .x8 (by decide), hrp2 .x8 (by decide), hx8_1, hgp0 .x16, hx16],
        by rw [hrp7 .x9 (by decide), hrp6 .x9 (by decide), hrp5 .x9 (by decide), hrp4 .x9 (by decide), hrp3 .x9 (by decide), hx9_2, hrp1 .x10 (by decide), hgp0 .x10, hx10, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        by rw [hrp7 .x18 (by decide), hrp6 .x18 (by decide), hrp5 .x18 (by decide), hrp4 .x18 (by decide), hx18_3, hrp2 .x11 (by decide), hrp1 .x11 (by decide), hgp0 .x11, hx11],
        by rw [hrp7 .x19 (by decide), hrp6 .x19 (by decide), hrp5 .x19 (by decide), hx19_4, hrp3 .x12 (by decide), hrp2 .x12 (by decide), hrp1 .x12 (by decide), hgp0 .x12, hx12, Nat.add_zero],
        by rw [hrp7 .x20 (by decide), hrp6 .x20 (by decide), hx20_5, hrp4 .x12 (by decide), hrp3 .x12 (by decide), hrp2 .x12 (by decide), hrp1 .x12 (by decide), hgp0 .x12, hx12, hrp4 .x13 (by decide), hrp3 .x13 (by decide), hrp2 .x13 (by decide), hrp1 .x13 (by decide), hgp0 .x13, hx13, bv64_add],
        by rw [hrp7 .x21 (by decide), hx21_6, hrp5 .x14 (by decide), hrp4 .x14 (by decide), hrp3 .x14 (by decide), hrp2 .x14 (by decide), hrp1 .x14 (by decide), hgp0 .x14, hx14],
        by rw [hx22_7, hrp6 .x15 (by decide), hrp5 .x15 (by decide), hrp4 .x15 (by decide), hrp3 .x15 (by decide), hrp2 .x15 (by decide), hrp1 .x15 (by decide), hgp0 .x15, hx15],
        fun reg hreg => by
          have hne : reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x18 ∧ reg ≠ .x19 ∧ reg ≠ .x20 ∧ reg ≠ .x21 ∧ reg ≠ .x22 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrp7 reg hne.2.2.2.2.2.2).trans ((hrp6 reg hne.2.2.2.2.2.1).trans ((hrp5 reg hne.2.2.2.2.1).trans
            ((hrp4 reg hne.2.2.2.1).trans ((hrp3 reg hne.2.2.1).trans ((hrp2 reg hne.2.1).trans ((hrp1 reg hne.1).trans (hgp0 reg))))))),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ r' ih =>
      intro hr
      obtain ⟨st, rst, hmst, hpc_st, hx8_st, hx9_st, hx18_st, hx19_st, hx20_st, hx21_st, hx22_st, hcs_st, hprev_r⟩ := ih (by omega)
      obtain ⟨c0, rc0, hpc0, hmc0, hrc0⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslRows (k := 16) (by decide) hpc_st) hpc_st
          (by rw [hx19_st, hx20_st, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨c1, rc1, hpc1, hmc1, hx23_1, hrc1⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslRows (k := 17) (by decide) hpc0) hpc0 (by decide)
      -- Inner col loop over `c = 0..n`
      have hcol_loop : ∀ c (hc : c ≤ n),
          ∃ cs : State,
            GuardedRunsLe regions image c1 cs (c * (14 + digit32UnpackCyc L_B)) (c * (15 + digit32UnpackCyc L_B)) ∧
            MemOnlyIn st cs (bBlockPtr + 8 * (r' * n * L_B)) (bBlockPtr + 8 * ((r' + 1) * n * L_B)) ∧
            cs.pc = pcAt (base + 18) ∧
            cs.getReg .x8 = BitVec.ofNat 64 regSave ∧
            cs.getReg .x9 = BitVec.ofNat 64 (bBlockPtr + 8 * ((r' * n + c) * L_B)) ∧
            cs.getReg .x18 = BitVec.ofNat 64 basisBase ∧
            cs.getReg .x19 = BitVec.ofNat 64 (a + r') ∧
            cs.getReg .x20 = BitVec.ofNat 64 (a + q) ∧
            cs.getReg .x21 = BitVec.ofNat 64 n ∧
            cs.getReg .x22 = BitVec.ofNat 64 L_B ∧
            cs.getReg .x23 = BitVec.ofNat 64 c ∧
            (∀ reg, (reg = .x2 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27) → cs.getReg reg = s.getReg reg) ∧
            (∀ c' < c, getS cs (bBlockPtr + 8 * ((r' * n + c') * L_B)) L_B = cellIntVal s (basisEntryPtr basisBase (a + r') c')) := by
        intro c; induction c with
        | zero =>
          intro _
          refine ⟨c1, (GuardedRunsLe.zero _ _ _).mono (by omega) (by omega), MemOnlyIn.of_mem_eq (hmc1.trans hmc0) _ _, hpc1,
            (hrc1 .x8 (by decide)).trans ((hrc0 .x8).trans hx8_st),
            by rw [hrc1 .x9 (by decide), hrc0 .x9, hx9_st, Nat.add_zero],
            (hrc1 .x18 (by decide)).trans ((hrc0 .x18).trans hx18_st),
            (hrc1 .x19 (by decide)).trans ((hrc0 .x19).trans hx19_st),
            (hrc1 .x20 (by decide)).trans ((hrc0 .x20).trans hx20_st),
            (hrc1 .x21 (by decide)).trans ((hrc0 .x21).trans hx21_st),
            (hrc1 .x22 (by decide)).trans ((hrc0 .x22).trans hx22_st),
            by rw [hx23_1, sext12_zero],
            fun reg hreg => (hrc1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hrc0 reg).trans (hcs_st reg hreg)),
            fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ c' ihc =>
          intro hc
          obtain ⟨cs, rcs, hmcs, hpcs, hx8c, hx9c, hx18c, hx19c, hx20c, hx21c, hx22c, hx23c, hcs_c, hprev_c⟩ := ihc (by omega)
          obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ :=
            step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslRows (k := 18) (by decide) hpcs) hpcs
              (by rw [hx23c, hx21c, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨d1, rd1, hpd1, hmd1, hx5_1, hrd1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslRows (k := 19) (by decide) hpd0) hpd0 (by decide)
          obtain ⟨d2, rd2, hpd2, hmd2, hx5_2, hrd2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 20) (by decide) hpd1) hpd1 (by decide)
          obtain ⟨d3, rd3, hpd3, hmd3, hx6_3, hrd3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslRows (k := 21) (by decide) hpd2) hpd2 (by decide)
          obtain ⟨d4, rd4, hpd4, hmd4, hx5_4, hrd4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslRows (k := 22) (by decide) hpd3) hpd3 (by decide)
          obtain ⟨d5, rd5, hpd5, hmd5, hx11_5, hrd5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 23) (by decide) hpd4) hpd4 (by decide)
          obtain ⟨d6, rd6, hpd6, hmd6, hx10_6, hrd6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 24) (by decide) hpd5) hpd5 (by decide)
          obtain ⟨d7, rd7, hpd7, hmd7, hx12_7, hrd7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 25) (by decide) hpd6) hpd6 (by decide)
          have hjal_tgt : pcAt (base + 26) + signExtend21 (relJalOff 2970 92) = pcAt (entryBase + w14OffLib + w14OffUnpack) := by
            rw [show entryBase + w14OffLib + w14OffUnpack = entryBase + 92 by unfold w14OffLib w14OffUnpack; omega]
            exact row_pcAt_jl entryBase (by dsimp only [base]; unfold w14OffUnpackRows; omega) (by decide) (by decide)
          obtain ⟨d8, rd8, hpd8, hmd8, hx1_8, hrd8⟩ :=
            step_jal_ex (regions := regions) (fetch_of_slice hslRows (k := 26) (by decide) hpd7) hpd7 hjal_tgt (by decide)
          have hmd8_cs : d8.mem = cs.mem := hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0)))))))
          have hkd8 : ∀ reg, IsFullCalleeSaved reg → reg ≠ .x1 → d8.getReg reg = cs.getReg reg := fun reg hr' h1 => by
            have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 := by
              rcases hr' with rfl | hcs'
              · decide
              · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hrd8 reg h1).trans ((hrd7 reg hne.2.2.2.2).trans ((hrd6 reg hne.2.2.1).trans
              ((hrd5 reg hne.2.2.2.1).trans ((hrd4 reg hne.1).trans ((hrd3 reg hne.2.1).trans
                ((hrd2 reg hne.1).trans ((hrd1 reg hne.1).trans (hrd0 reg))))))))
          -- Check `d8` preserves the basis cell from `s`!
          have hcell_eq_s : ∀ addr, InRange addr (basisEntryPtr basisBase (a + r') c' - 16) (basisEntryPtr basisBase (a + r') c' + 8 * 19) →
              rdW d8 addr = rdW s addr := fun addr hrg => by
            unfold InRange at hrg
            have hbufc := hcells_buf r' (by omega) c' (by omega)
            have hlt64 : addr < 2 ^ 64 := by have := hbufc.2.lt_pow64; omega
            have hbc := hdisj_bc r' (by omega) c' (by omega)
            have hsc := hdisj_sc r' (by omega) c' (by omega)
            have hrr : bBlockPtr + 8 * ((r' + 1) * n * L_B) ≤ bBlockPtr + 8 * (q * n * L_B) := by
              have : (r' + 1) * n * L_B ≤ q * n * L_B := Nat.mul_le_mul_right L_B (Nat.mul_le_mul_right n (by omega))
              omega
            rw [show rdW d8 addr = rdW cs addr by unfold rdW MachineState.getMem; rw [hmd8_cs]]
            rw [hmcs.rdW_eq hlt64 (by rcases hbc with h | h <;> [right; left] <;> omega)]
            rw [hmst.rdW_eq hlt64 (by rcases hbc with h | h <;> [right; left] <;> omega)]
            exact hmem_p7.rdW_eq hlt64 (by rcases hsc with h | h <;> [right; left] <;> omega)
          have hcell_valid_d8 : Digit32CellValid d8 (basisEntryPtr basisBase (a + r') c') 19 := by
            have hv := hcells_val r' (by omega) c' (by omega)
            have hbufc := hcells_buf r' (by omega) c' (by omega)
            have hlen_eq : cellUsedLen d8 (basisEntryPtr basisBase (a + r') c') = cellUsedLen s (basisEntryPtr basisBase (a + r') c') := by
              unfold cellUsedLen; rw [hcell_eq_s _ ⟨le_rfl, by omega⟩]
            have hsgn_eq : rdW d8 (basisEntryPtr basisBase (a + r') c' - 8) = rdW s (basisEntryPtr basisBase (a + r') c' - 8) :=
              hcell_eq_s _ ⟨by omega, by omega⟩
            refine ⟨hv.hptr_ge, hlen_eq ▸ hv.hlen_pos, hlen_eq ▸ hv.hlen_le, fun i hi => ?_, hsgn_eq ▸ hv.hsign_bit⟩
            rw [hlen_eq] at hi
            rw [hcell_eq_s _ ⟨by omega, by have := hv.hlen_le; omega⟩]
            exact hv.hdigits i hi
          have hcell_int_d8 : cellIntVal d8 (basisEntryPtr basisBase (a + r') c') = cellIntVal s (basisEntryPtr basisBase (a + r') c') := by
            have hv := hcells_val r' (by omega) c' (by omega)
            exact cellIntVal_congr
              ⟨hcell_eq_s _ ⟨le_rfl, by have := hv.hptr_ge; omega⟩, hcell_eq_s _ ⟨by have := hv.hptr_ge; omega, by have := hv.hptr_ge; omega⟩⟩
              (fun i hi => hcell_eq_s _ ⟨by have := hv.hptr_ge; omega, by have := hv.hlen_le; omega⟩)
          have hslot_le : (r' * n + c') * L_B + L_B ≤ (r' + 1) * n * L_B := by
            have : r' * n + c' + 1 ≤ (r' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h := Nat.mul_le_mul_right L_B this; rwa [Nat.add_mul, Nat.one_mul] at h
          have hq_le : (r' + 1) * n * L_B ≤ q * n * L_B := Nat.mul_le_mul_right L_B (Nat.mul_le_mul_right n (by omega))
          have hdst_buf : BufOk regions image (bBlockPtr + 8 * ((r' * n + c') * L_B)) L_B true :=
            hb.sub (by omega)
          have hfit_rc := hcells_fit r' (by omega) c' (by omega)
          have hlen_d8 : cellUsedLen d8 (basisEntryPtr basisBase (a + r') c') ≤ 2 * L_B := by
            have hv := hcells_val r' (by omega) c' (by omega)
            have : cellUsedLen d8 (basisEntryPtr basisBase (a + r') c') = cellUsedLen s (basisEntryPtr basisBase (a + r') c') := by
              unfold cellUsedLen; rw [hcell_eq_s _ ⟨le_rfl, by have := hv.hptr_ge; omega⟩]
            rw [this]; exact hfit_rc.1
          obtain ⟨u, ru, hpu, _, hcs_u, hmu, hval_u⟩ :=
            digit32Unpack_spec_pcAt hslUnpk hdst_buf (hcells_buf r' (by omega) c' (by omega)) hcell_valid_d8
              (by rcases hdisj_bc r' (by omega) c' (by omega) with h | h <;> [left; right] <;> omega)
              hLB1 (by omega) hlen_d8 (hcell_int_d8.symm ▸ hfit_rc.2.1) (hcell_int_d8.symm ▸ hfit_rc.2.2)
              hpd8 hx1_8
              (by rw [hrd8 .x10 (by decide), hrd7 .x10 (by decide), hx10_6, hrd5 .x9 (by decide), hrd4 .x9 (by decide), hrd3 .x9 (by decide), hrd2 .x9 (by decide), hrd1 .x9 (by decide), hrd0 .x9, hx9c])
              (by rw [hrd8 .x11 (by decide), hrd7 .x11 (by decide), hrd6 .x11 (by decide), hx11_5, hrd4 .x18 (by decide), hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), hrd0 .x18, hx18c, hx5_4, hx6_3, hrd3 .x5 (by decide), hx5_2, hrd1 .x23 (by decide), hrd0 .x23, hx23c, hx5_1, hrd0 .x19, hx19c, row_bv64_shl10 (by omega), bv64_add, show signExtend12 (168 : BitVec 12) = BitVec.ofNat 64 168 by decide, row_bv64_mul, bv64_add]; rfl)
              (by rw [hrd8 .x12 (by decide), hx12_7, hrd6 .x22 (by decide), hrd5 .x22 (by decide), hrd4 .x22 (by decide), hrd3 .x22 (by decide), hrd2 .x22 (by decide), hrd1 .x22 (by decide), hrd0 .x22, hx22c])
          obtain ⟨e1, re1, hpe1, hme1, hx5_e1, hre1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslRows (k := 27) (by decide) hpu) hpu (by decide)
          obtain ⟨e2, re2, hpe2, hme2, hx9_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 28) (by decide) hpe1) hpe1 (by decide)
          obtain ⟨e3, re3, hpe3, hme3, hx23_e3, hre3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslRows (k := 29) (by decide) hpe2) hpe2 (by decide)
            (by rw [hre2 .x23 (by decide), hre1 .x23 (by decide), hcs_u .x23 (by decide), hkd8 .x23 (by decide) (by decide), hx23c]) (by decide)
          obtain ⟨e4, re4, hpe4, hme4, hre4⟩ := step_j_ex (regions := regions) (fetch_of_slice hslRows (k := 30) (by decide) hpe3) hpe3
            (row_pcAt_jl base (by omega) (by decide) (by decide))
          have hme4_u : e4.mem = u.mem := hme4.trans (hme3.trans (hme2.trans hme1))
          have hmem_step : MemOnlyIn st e4 (bBlockPtr + 8 * (r' * n * L_B)) (bBlockPtr + 8 * ((r' + 1) * n * L_B)) :=
            hmcs.trans ((MemOnlyIn.of_mem_eq hmd8_cs _ _).trans ((hmu.mono (by
              have : r' * n * L_B ≤ (r' * n + c') * L_B := Nat.mul_le_mul_right L_B (by omega)
              omega) (by omega)).trans (MemOnlyIn.of_mem_eq hme4_u _ _)))
          have r_hd : GuardedRuns regions image cs d8 9 10 :=
            (((((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8
          have r_tl : GuardedRuns regions image u e4 4 4 := ((re1.thenDo re2).thenDo re3).thenDo re4
          refine ⟨e4, ((rcs.thenDo (GuardedRunsLe.of_exact r_hd)).thenDo (ru.thenDo (GuardedRunsLe.of_exact r_tl))).mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega),
            hmem_step, hpe4,
            by rw [hre4 .x8, hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hcs_u .x8 (by decide), hkd8 .x8 (by decide) (by decide), hx8c],
            by rw [hre4 .x9, hre3 .x9 (by decide), hx9_e2, hre1 .x9 (by decide), hcs_u .x9 (by decide), hkd8 .x9 (by decide) (by decide), hx9c, hx5_e1, hcs_u .x22 (by decide), hkd8 .x22 (by decide) (by decide), hx22c, row_bv64_shl3 (by omega), bv64_add]
               congr 1; ring,
            by rw [hre4 .x18, hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hcs_u .x18 (by decide), hkd8 .x18 (by decide) (by decide), hx18c],
            by rw [hre4 .x19, hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), hcs_u .x19 (by decide), hkd8 .x19 (by decide) (by decide), hx19c],
            by rw [hre4 .x20, hre3 .x20 (by decide), hre2 .x20 (by decide), hre1 .x20 (by decide), hcs_u .x20 (by decide), hkd8 .x20 (by decide) (by decide), hx20c],
            by rw [hre4 .x21, hre3 .x21 (by decide), hre2 .x21 (by decide), hre1 .x21 (by decide), hcs_u .x21 (by decide), hkd8 .x21 (by decide) (by decide), hx21c],
            by rw [hre4 .x22, hre3 .x22 (by decide), hre2 .x22 (by decide), hre1 .x22 (by decide), hcs_u .x22 (by decide), hkd8 .x22 (by decide) (by decide), hx22c],
            (hre4 .x23).trans hx23_e3,
            fun reg hreg => by
              have hfull : IsFullCalleeSaved reg := by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide
              have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x9 ∧ reg ≠ .x23 := by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hre4 reg).trans ((hre3 reg hne.2.2.2).trans ((hre2 reg hne.2.2.1).trans
                ((hre1 reg hne.2.1).trans ((hcs_u reg hfull).trans ((hkd8 reg hfull hne.1).trans (hcs_c reg hreg)))))),
            fun c'' hc'' => by
              by_cases hce : c'' = c'
              · subst hce
                rw [show getS e4 (bBlockPtr + 8 * ((r' * n + c'') * L_B)) L_B = getS u (bBlockPtr + 8 * ((r' * n + c'') * L_B)) L_B from
                  getS_congr (fun _ _ => by unfold rdW MachineState.getMem; rw [hme4_u]), hval_u, hcell_int_d8]
              · have hlt_c : c'' < c' := by omega
                have hgt_eq : getS e4 (bBlockPtr + 8 * ((r' * n + c'') * L_B)) L_B = getS cs (bBlockPtr + 8 * ((r' * n + c'') * L_B)) L_B :=
                  getS_congr fun l hl => by
                    have hlt_slot : (r' * n + c'') * L_B + l < (r' * n + c') * L_B := by
                      have h1 : (r' * n + c'' + 1) * L_B ≤ (r' * n + c') * L_B := Nat.mul_le_mul_right L_B (by omega)
                      rw [Nat.add_mul, Nat.one_mul] at h1; omega
                    rw [show rdW e4 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hme4_u]]
                    rw [hmu.rdW_eq (by have := hb.lt_pow64; omega) (by left; omega)]
                    unfold rdW MachineState.getMem; rw [hmd8_cs]
                rw [hgt_eq]; exact hprev_c c'' hlt_c⟩
      obtain ⟨cs, rcol, hmcol, hpcs, hx8c, hx9c, hx18c, hx19c, hx20c, hx21c, hx22c, hx23c, hcs_c, hrow_vals⟩ := hcol_loop n le_rfl
      obtain ⟨t1, rt1, hpt1, hmt1, hrt1⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslRows (k := 18) (by decide) hpcs) hpcs
          (by rw [hx23c, hx21c]) (row_pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t2, rt2, hpt2, hmt2, hx19_t2, hrt2⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslRows (k := 31) (by decide) hpt1) hpt1 (by decide)
          ((hrt1 .x19).trans hx19c) (by decide)
      obtain ⟨t3, rt3, hpt3, hmt3, hrt3⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslRows (k := 32) (by decide) hpt2) hpt2
          (row_pcAt_jl base (by omega) (by decide) (by decide))
      have hmt3_cs : t3.mem = cs.mem := hmt3.trans (hmt2.trans hmt1)
      have hmem_r : MemOnlyIn p7 t3 bBlockPtr (bBlockPtr + 8 * (q * n * L_B)) :=
        hmst.trans ((hmcol.mono (by omega) (by
          have : (r' + 1) * n * L_B ≤ q * n * L_B := Nat.mul_le_mul_right L_B (Nat.mul_le_mul_right n (by omega))
          omega)).trans (MemOnlyIn.of_mem_eq hmt3_cs _ _))
      have r_tot := ((rst.thenDo (GuardedRunsLe.of_exact (rc0.thenDo rc1))).thenDo rcol).thenDo
        (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3))
      refine ⟨t3, r_tot.mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega), hmem_r, hpt3,
        (hrt3 .x8).trans ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hx8c)),
        by rw [hrt3 .x9, hrt2 .x9 (by decide), hrt1 .x9, hx9c]; congr 1; ring,
        (hrt3 .x18).trans ((hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans hx18c)),
        by rw [hrt3 .x19, hx19_t2]; congr 1,
        (hrt3 .x20).trans ((hrt2 .x20 (by decide)).trans ((hrt1 .x20).trans hx20c)),
        (hrt3 .x21).trans ((hrt2 .x21 (by decide)).trans ((hrt1 .x21).trans hx21c)),
        (hrt3 .x22).trans ((hrt2 .x22 (by decide)).trans ((hrt1 .x22).trans hx22c)),
        fun reg hreg => (hrt3 reg).trans ((hrt2 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hrt1 reg).trans (hcs_c reg hreg))),
        fun r'' hr'' c'' hc'' => by
          by_cases hre : r'' = r'
          · subst hre
            rw [show getS t3 (bBlockPtr + 8 * ((r'' * n + c'') * L_B)) L_B = getS cs (bBlockPtr + 8 * ((r'' * n + c'') * L_B)) L_B from
              getS_congr (fun _ _ => by unfold rdW MachineState.getMem; rw [hmt3_cs])]
            exact hrow_vals c'' hc''
          · have hlt_r : r'' < r' := by omega
            have hgt_eq : getS t3 (bBlockPtr + 8 * ((r'' * n + c'') * L_B)) L_B = getS st (bBlockPtr + 8 * ((r'' * n + c'') * L_B)) L_B :=
              getS_congr fun l hl => by
                have hlt_slot : (r'' * n + c'') * L_B + l < r' * n * L_B := by
                  have h2 : r'' * n + c'' + 1 ≤ (r'' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
                  have h3 : (r'' + 1) * n ≤ r' * n := Nat.mul_le_mul_right n (by omega)
                  have h1 : (r'' * n + c'' + 1) * L_B ≤ r' * n * L_B := Nat.mul_le_mul_right L_B (h2.trans h3)
                  rw [Nat.add_mul, Nat.one_mul] at h1; omega
                have hq_le' : r' * n * L_B ≤ q * n * L_B := Nat.mul_le_mul_right L_B (Nat.mul_le_mul_right n (by omega))
                rw [show rdW t3 _ = rdW cs _ by unfold rdW MachineState.getMem; rw [hmt3_cs]]
                exact hmcol.rdW_eq (by have := hb.lt_pow64; omega) (by left; omega)
            rw [hgt_eq]; exact hprev_r r'' hlt_r c'' hc''⟩
  obtain ⟨st, rloop, hmloop, hpc_st, hx8_st, _, _, hx19_st, hx20_st, _, _, hcs_st, hvals⟩ := hrow_loop q le_rfl
  obtain ⟨ex, rex, hpex, hmex, hrex⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslRows (k := 16) (by decide) hpc_st) hpc_st
      (by rw [hx19_st, hx20_st]) (row_pcAt_br base (by omega) (by decide) (by decide))
  have hs0_ex : rdW ex (regSave + 0)  = s.getReg .x1  ∧ rdW ex (regSave + 8)  = s.getReg .x8  ∧
      rdW ex (regSave + 16) = s.getReg .x9  ∧ rdW ex (regSave + 24) = s.getReg .x18 ∧
      rdW ex (regSave + 32) = s.getReg .x19 ∧ rdW ex (regSave + 40) = s.getReg .x20 ∧
      rdW ex (regSave + 48) = s.getReg .x21 ∧ rdW ex (regSave + 56) = s.getReg .x22 ∧
      rdW ex (regSave + 64) = s.getReg .x23 := by
    have hke : ∀ k < 9, rdW ex (regSave + 8 * k) = rdW p0 (regSave + 8 * k) := fun k hk => by
      rw [show rdW ex _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmex]]
      rw [hmloop.rdW_eq (by have := hsave.lt_pow64; omega) (by rcases hdisj_bs with h | h <;> omega)]
      unfold rdW MachineState.getMem; rw [hm_p7]
    exact ⟨(hke 0 (by decide)).trans hs0.1, (hke 1 (by decide)).trans hs0.2.1, (hke 2 (by decide)).trans hs0.2.2.1,
      (hke 3 (by decide)).trans hs0.2.2.2.1, (hke 4 (by decide)).trans hs0.2.2.2.2.1,
      (hke 5 (by decide)).trans hs0.2.2.2.2.2.1, (hke 6 (by decide)).trans hs0.2.2.2.2.2.2.1,
      (hke 7 (by decide)).trans hs0.2.2.2.2.2.2.2.1, (hke 8 (by decide)).trans hs0.2.2.2.2.2.2.2.2⟩
  obtain ⟨sf, rret, hpcf, hmf, hcsf⟩ :=
    unpack_restore9_ret_spec hslRows (off := 33) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsave.toRead halign hpex ((hrex .x8).trans hx8_st) (fun reg hreg => (hrex reg).trans (hcs_st reg hreg)) hra hs0_ex
  have r_all := (((GuardedRunsLe.of_exact r_pro).thenDo rloop).thenDo (GuardedRunsLe.of_exact rex)).thenDo (GuardedRunsLe.of_exact rret)
  refine ⟨sf, r_all.mono (by omega) (by omega), hpcf, hcsf, ?_, ?_⟩
  · intro addr ha hnot
    unfold UnpackRowsMod InRange at hnot; push_neg at hnot
    rw [show rdW sf addr = rdW st addr by unfold rdW MachineState.getMem; rw [hmf, hmex]]
    rw [hmloop.rdW_eq ha (by omega)]
    exact hmem_p7.rdW_eq ha (by omega)
  · intro r hr c hc
    rw [show getS sf (bBlockPtr + 8 * ((r * n + c) * L_B)) L_B = getS st (bBlockPtr + 8 * ((r * n + c) * L_B)) L_B from
      getS_congr (fun _ _ => by unfold rdW MachineState.getMem; rw [hmf, hmex])]
    exact hvals r hr c hc

/-- **Complete Verification of `w14PackBlockRowsCode` (`45` instrs, `IsFullCalleeSaved`):**
Packs `bBlockPtr` (`q * n * L_B` signed limbs, `|entry| < 2^{608}`) back into canonical
`CellLayout64.basis[a..a+q-1, 0..n-1]` (`cap = 19`), discharging BOTH `Digit32CellValid` AND
`HermiteSVP.Lll.Digit32Cell.Valid` on every modified cell with exact `PackRowsMod` framing! -/
theorem w14PackBlockRows_spec {regions : MemoryRegions} {image : Image}
    {entryBase bBlockPtr basisBase a q n L_B regSave : Nat} {s : State} {retPC : BitVec 64}
    (hslPack : SliceAt image (entryBase + w14OffLib + w14OffPack) digit32PackCode)
    (hslRows : SliceAt image (entryBase + w14OffPackRows) w14PackBlockRowsCode)
    (hb : BufOk regions image bBlockPtr (q * n * L_B) false)
    (hsave : BufOk regions image regSave 9 true)
    (hcells_buf : ∀ r < q, ∀ c < n,
      16 ≤ basisEntryPtr basisBase (a + r) c ∧
      BufOk regions image (basisEntryPtr basisBase (a + r) c - 16) (2 + 19) true)
    (hmag_fit : ∀ r < q, ∀ c < n,
      (getS s (bBlockPtr + 8 * ((r * n + c) * L_B)) L_B).natAbs < 2 ^ (32 * 19))
    (hdisj_bs : bBlockPtr + 8 * (q * n * L_B) ≤ regSave ∨ regSave + 72 ≤ bBlockPtr)
    (hdisj_bc : ∀ r < q, ∀ c < n,
      basisEntryPtr basisBase (a + r) c + 8 * 19 ≤ bBlockPtr ∨
      bBlockPtr + 8 * (q * n * L_B) ≤ basisEntryPtr basisBase (a + r) c - 16)
    (hdisj_sc : ∀ r < q, ∀ c < n,
      basisEntryPtr basisBase (a + r) c + 8 * 19 ≤ regSave ∨
      regSave + 72 ≤ basisEntryPtr basisBase (a + r) c - 16)
    (haq : a + q ≤ n) (hn : n ≤ 1024) (hLB1 : 1 ≤ L_B) (hLB : L_B < 2 ^ 30)
    (hbase_lt : 0x1000 + 4 * (entryBase + w14OffPackRows + 45) < 2 ^ 64)
    (halign : retPC.toNat % 4 = 0)
    (hpc : s.pc = pcAt (entryBase + w14OffPackRows))
    (hra : s.getReg .x1 = retPC)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 bBlockPtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 basisBase)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 a)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 q)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 n)
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 L_B)
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 regSave) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf
        (28 + q * (5 + n * (15 + (16 + 28 * L_B))))
        (28 + q * (5 + n * (16 + (16 + 28 * L_B)))) ∧
      sf.pc = retPC ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s.getReg r) ∧
      MemExcept s sf (PackRowsMod basisBase regSave a q n) ∧
      ∀ r < q, ∀ c < n,
        Digit32CellValid sf (basisEntryPtr basisBase (a + r) c) 19 ∧
        Digit32Cell.Valid sf (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r) c)) 19 ∧
        Digit32Cell.value sf (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r) c)) =
          getS s (bBlockPtr + 8 * ((r * n + c) * L_B)) L_B := by
  let base := entryBase + w14OffPackRows
  obtain ⟨p0, rp0, hpp0, hgp0, hmp0, hs0⟩ :=
    unpack_save9_spec hslRows rfl rfl rfl rfl rfl rfl rfl rfl rfl hsave hpc hx16
  obtain ⟨p1, rp1, hpp1, hmp1, hx8_1, hrp1⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 9) (by decide) hpp0) hpp0 (by decide)
  obtain ⟨p2, rp2, hpp2, hmp2, hx9_2, hrp2⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 10) (by decide) hpp1) hpp1 (by decide)
  obtain ⟨p3, rp3, hpp3, hmp3, hx18_3, hrp3⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 11) (by decide) hpp2) hpp2 (by decide)
  obtain ⟨p4, rp4, hpp4, hmp4, hx19_4, hrp4⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 12) (by decide) hpp3) hpp3 (by decide)
  obtain ⟨p5, rp5, hpp5, hmp5, hx20_5, hrp5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 13) (by decide) hpp4) hpp4 (by decide)
  obtain ⟨p6, rp6, hpp6, hmp6, hx21_6, hrp6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 14) (by decide) hpp5) hpp5 (by decide)
  obtain ⟨p7, rp7, hpp7, hmp7, hx22_7, hrp7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 15) (by decide) hpp6) hpp6 (by decide)
  have r_pro : GuardedRuns regions image s p7 16 16 :=
    ((((((rp0.thenDo rp1).thenDo rp2).thenDo rp3).thenDo rp4).thenDo rp5).thenDo rp6).thenDo rp7
  have hm_p7 : p7.mem = p0.mem := hmp7.trans (hmp6.trans (hmp5.trans (hmp4.trans (hmp3.trans (hmp2.trans hmp1)))))
  have hmem_p7 : MemOnlyIn s p7 regSave (regSave + 72) := hmp0.trans (MemOnlyIn.of_mem_eq hm_p7 _ _)
  -- Distinct `(r1, c1) ≠ (r2, c2)` have disjoint 168-byte basis cells!
  have hcell_disj : ∀ r1 c1 r2 c2, c1 < 1024 → c2 < 1024 → (r1 ≠ r2 ∨ c1 ≠ c2) →
      basisEntryPtr basisBase r1 c1 + 8 * 19 ≤ basisEntryPtr basisBase r2 c2 - 16 ∨
      basisEntryPtr basisBase r2 c2 + 8 * 19 ≤ basisEntryPtr basisBase r1 c1 - 16 := by
    intro r1 c1 r2 c2 hc1 hc2 hne
    unfold basisEntryPtr
    have hidx_ne : 1024 * r1 + c1 ≠ 1024 * r2 + c2 := by omega
    rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
    · left; omega
    · right; omega
  -- Row loop invariant over `r = 0..q`
  have hrow_loop : ∀ r (hr : r ≤ q),
      ∃ st : State,
        GuardedRunsLe regions image p7 st (r * (5 + n * (15 + (16 + 28 * L_B)))) (r * (5 + n * (16 + (16 + 28 * L_B)))) ∧
        MemExcept p7 st (fun addr => ∃ r' < r, ∃ c' < n, InRange addr (basisEntryPtr basisBase (a + r') c' - 16) (basisEntryPtr basisBase (a + r') c' + 8 * 19)) ∧
        st.pc = pcAt (base + 16) ∧
        st.getReg .x8 = BitVec.ofNat 64 regSave ∧
        st.getReg .x9 = BitVec.ofNat 64 (bBlockPtr + 8 * (r * n * L_B)) ∧
        st.getReg .x18 = BitVec.ofNat 64 basisBase ∧
        st.getReg .x19 = BitVec.ofNat 64 (a + r) ∧
        st.getReg .x20 = BitVec.ofNat 64 (a + q) ∧
        st.getReg .x21 = BitVec.ofNat 64 n ∧
        st.getReg .x22 = BitVec.ofNat 64 L_B ∧
        (∀ reg, (reg = .x2 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27) → st.getReg reg = s.getReg reg) ∧
        (∀ r' < r, ∀ c < n,
          Digit32CellValid st (basisEntryPtr basisBase (a + r') c) 19 ∧
          Digit32Cell.Valid st (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c)) 19 ∧
          Digit32Cell.value st (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c)) =
            getS s (bBlockPtr + 8 * ((r' * n + c) * L_B)) L_B) := by
    intro r; induction r with
    | zero =>
      intro _
      refine ⟨p7, (GuardedRunsLe.zero _ _ _).mono (by omega) (by omega), fun _ _ _ => rfl, hpp7,
        by rw [hrp7 .x8 (by decide), hrp6 .x8 (by decide), hrp5 .x8 (by decide), hrp4 .x8 (by decide), hrp3 .x8 (by decide), hrp2 .x8 (by decide), hx8_1, hgp0 .x16, hx16],
        by rw [hrp7 .x9 (by decide), hrp6 .x9 (by decide), hrp5 .x9 (by decide), hrp4 .x9 (by decide), hrp3 .x9 (by decide), hx9_2, hrp1 .x10 (by decide), hgp0 .x10, hx10, Nat.zero_mul, Nat.zero_mul, Nat.mul_zero, Nat.add_zero],
        by rw [hrp7 .x18 (by decide), hrp6 .x18 (by decide), hrp5 .x18 (by decide), hrp4 .x18 (by decide), hx18_3, hrp2 .x11 (by decide), hrp1 .x11 (by decide), hgp0 .x11, hx11],
        by rw [hrp7 .x19 (by decide), hrp6 .x19 (by decide), hrp5 .x19 (by decide), hx19_4, hrp3 .x12 (by decide), hrp2 .x12 (by decide), hrp1 .x12 (by decide), hgp0 .x12, hx12, Nat.add_zero],
        by rw [hrp7 .x20 (by decide), hrp6 .x20 (by decide), hx20_5, hrp4 .x12 (by decide), hrp3 .x12 (by decide), hrp2 .x12 (by decide), hrp1 .x12 (by decide), hgp0 .x12, hx12, hrp4 .x13 (by decide), hrp3 .x13 (by decide), hrp2 .x13 (by decide), hrp1 .x13 (by decide), hgp0 .x13, hx13, bv64_add],
        by rw [hrp7 .x21 (by decide), hx21_6, hrp5 .x14 (by decide), hrp4 .x14 (by decide), hrp3 .x14 (by decide), hrp2 .x14 (by decide), hrp1 .x14 (by decide), hgp0 .x14, hx14],
        by rw [hx22_7, hrp6 .x15 (by decide), hrp5 .x15 (by decide), hrp4 .x15 (by decide), hrp3 .x15 (by decide), hrp2 .x15 (by decide), hrp1 .x15 (by decide), hgp0 .x15, hx15],
        fun reg hreg => by
          have hne : reg ≠ .x8 ∧ reg ≠ .x9 ∧ reg ≠ .x18 ∧ reg ≠ .x19 ∧ reg ≠ .x20 ∧ reg ≠ .x21 ∧ reg ≠ .x22 := by
            rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrp7 reg hne.2.2.2.2.2.2).trans ((hrp6 reg hne.2.2.2.2.2.1).trans ((hrp5 reg hne.2.2.2.2.1).trans
            ((hrp4 reg hne.2.2.2.1).trans ((hrp3 reg hne.2.2.1).trans ((hrp2 reg hne.2.1).trans ((hrp1 reg hne.1).trans (hgp0 reg))))))),
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
    | succ r' ih =>
      intro hr
      obtain ⟨st, rst, hmst, hpc_st, hx8_st, hx9_st, hx18_st, hx19_st, hx20_st, hx21_st, hx22_st, hcs_st, hprev_r⟩ := ih (by omega)
      obtain ⟨c0, rc0, hpc0, hmc0, hrc0⟩ :=
        step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslRows (k := 16) (by decide) hpc_st) hpc_st
          (by rw [hx19_st, hx20_st, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
      obtain ⟨c1, rc1, hpc1, hmc1, hx23_1, hrc1⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslRows (k := 17) (by decide) hpc0) hpc0 (by decide)
      -- Inner col loop over `c = 0..n`
      have hcol_loop : ∀ c (hc : c ≤ n),
          ∃ cs : State,
            GuardedRunsLe regions image c1 cs (c * (15 + (16 + 28 * L_B))) (c * (16 + (16 + 28 * L_B))) ∧
            MemExcept st cs (fun addr => ∃ c' < c, InRange addr (basisEntryPtr basisBase (a + r') c' - 16) (basisEntryPtr basisBase (a + r') c' + 8 * 19)) ∧
            cs.pc = pcAt (base + 18) ∧
            cs.getReg .x8 = BitVec.ofNat 64 regSave ∧
            cs.getReg .x9 = BitVec.ofNat 64 (bBlockPtr + 8 * ((r' * n + c) * L_B)) ∧
            cs.getReg .x18 = BitVec.ofNat 64 basisBase ∧
            cs.getReg .x19 = BitVec.ofNat 64 (a + r') ∧
            cs.getReg .x20 = BitVec.ofNat 64 (a + q) ∧
            cs.getReg .x21 = BitVec.ofNat 64 n ∧
            cs.getReg .x22 = BitVec.ofNat 64 L_B ∧
            cs.getReg .x23 = BitVec.ofNat 64 c ∧
            (∀ reg, (reg = .x2 ∨ reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27) → cs.getReg reg = s.getReg reg) ∧
            (∀ c' < c,
              Digit32CellValid cs (basisEntryPtr basisBase (a + r') c') 19 ∧
              Digit32Cell.Valid cs (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c')) 19 ∧
              Digit32Cell.value cs (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c')) =
                getS s (bBlockPtr + 8 * ((r' * n + c') * L_B)) L_B) := by
        intro c; induction c with
        | zero =>
          intro _
          refine ⟨c1, (GuardedRunsLe.zero _ _ _).mono (by omega) (by omega), fun addr _ _ => by unfold rdW MachineState.getMem; rw [hmc1, hmc0], hpc1,
            (hrc1 .x8 (by decide)).trans ((hrc0 .x8).trans hx8_st),
            by rw [hrc1 .x9 (by decide), hrc0 .x9, hx9_st, Nat.add_zero],
            (hrc1 .x18 (by decide)).trans ((hrc0 .x18).trans hx18_st),
            (hrc1 .x19 (by decide)).trans ((hrc0 .x19).trans hx19_st),
            (hrc1 .x20 (by decide)).trans ((hrc0 .x20).trans hx20_st),
            (hrc1 .x21 (by decide)).trans ((hrc0 .x21).trans hx21_st),
            (hrc1 .x22 (by decide)).trans ((hrc0 .x22).trans hx22_st),
            by rw [hx23_1, sext12_zero],
            fun reg hreg => (hrc1 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hrc0 reg).trans (hcs_st reg hreg)),
            fun _ h => absurd h (Nat.not_lt_zero _)⟩
        | succ c' ihc =>
          intro hc
          obtain ⟨cs, rcs, hmcs, hpcs, hx8c, hx9c, hx18c, hx19c, hx20c, hx21c, hx22c, hx23c, hcs_c, hprev_c⟩ := ihc (by omega)
          obtain ⟨d0, rd0, hpd0, hmd0, hrd0⟩ :=
            step_bgeu_nt_ex (regions := regions) (fetch_of_slice hslRows (k := 18) (by decide) hpcs) hpcs
              (by rw [hx23c, hx21c, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; omega)
          obtain ⟨d1, rd1, hpd1, hmd1, hx5_1, hrd1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslRows (k := 19) (by decide) hpd0) hpd0 (by decide)
          obtain ⟨d2, rd2, hpd2, hmd2, hx5_2, hrd2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 20) (by decide) hpd1) hpd1 (by decide)
          obtain ⟨d3, rd3, hpd3, hmd3, hx6_3, hrd3⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslRows (k := 21) (by decide) hpd2) hpd2 (by decide)
          obtain ⟨d4, rd4, hpd4, hmd4, hx5_4, hrd4⟩ := step_mul_ex (regions := regions) (fetch_of_slice hslRows (k := 22) (by decide) hpd3) hpd3 (by decide)
          obtain ⟨d5, rd5, hpd5, hmd5, hx10_5, hrd5⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 23) (by decide) hpd4) hpd4 (by decide)
          obtain ⟨d6, rd6, hpd6, hmd6, hx11_6, hrd6⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 24) (by decide) hpd5) hpd5 (by decide)
          obtain ⟨d7, rd7, hpd7, hmd7, hx12_7, hrd7⟩ := step_mv_ex (regions := regions) (fetch_of_slice hslRows (k := 25) (by decide) hpd6) hpd6 (by decide)
          obtain ⟨d8, rd8, hpd8, hmd8, hx13_8, hrd8⟩ := step_li12_ex (regions := regions) (fetch_of_slice hslRows (k := 26) (by decide) hpd7) hpd7 (by decide)
          have hjal_tgt : pcAt (base + 27) + signExtend21 (relJalOff 3015 35) = pcAt (entryBase + w14OffLib + w14OffPack) := by
            rw [show entryBase + w14OffLib + w14OffPack = entryBase + 35 by unfold w14OffLib w14OffPack; omega]
            exact row_pcAt_jl entryBase (by dsimp only [base]; unfold w14OffPackRows; omega) (by decide) (by decide)
          obtain ⟨d9, rd9, hpd9, hmd9, hx1_9, hrd9⟩ :=
            step_jal_ex (regions := regions) (fetch_of_slice hslRows (k := 27) (by decide) hpd8) hpd8 hjal_tgt (by decide)
          have hmd9_cs : d9.mem = cs.mem := hmd9.trans (hmd8.trans (hmd7.trans (hmd6.trans (hmd5.trans (hmd4.trans (hmd3.trans (hmd2.trans (hmd1.trans hmd0))))))))
          have hkd9 : ∀ reg, IsFullCalleeSaved reg → reg ≠ .x1 → d9.getReg reg = cs.getReg reg := fun reg hr' h1 => by
            have hne : reg ≠ .x5 ∧ reg ≠ .x6 ∧ reg ≠ .x10 ∧ reg ≠ .x11 ∧ reg ≠ .x12 ∧ reg ≠ .x13 := by
              rcases hr' with rfl | hcs'
              · decide
              · rcases hcs' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
            exact (hrd9 reg h1).trans ((hrd8 reg hne.2.2.2.2.2).trans ((hrd7 reg hne.2.2.2.2.1).trans
              ((hrd6 reg hne.2.2.2.1).trans ((hrd5 reg hne.2.2.1).trans ((hrd4 reg hne.1).trans
                ((hrd3 reg hne.2.1).trans ((hrd2 reg hne.1).trans ((hrd1 reg hne.1).trans (hrd0 reg)))))))))
          have hslot_le : (r' * n + c') * L_B + L_B ≤ q * n * L_B := by
            have h1 : r' * n + c' + 1 ≤ (r' + 1) * n := by rw [Nat.add_mul, Nat.one_mul]; omega
            have h2 : (r' + 1) * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
            have h3 := Nat.mul_le_mul_right L_B (h1.trans h2); rwa [Nat.add_mul, Nat.one_mul] at h3
          have hsrc_buf : BufOk regions image (bBlockPtr + 8 * ((r' * n + c') * L_B)) L_B false :=
            hb.sub hslot_le
          have hsrc_eq_s : getS d9 (bBlockPtr + 8 * ((r' * n + c') * L_B)) L_B = getS s (bBlockPtr + 8 * ((r' * n + c') * L_B)) L_B :=
            getS_congr fun l hl => by
              have hlt64 : bBlockPtr + 8 * ((r' * n + c') * L_B) + 8 * l < 2 ^ 64 := by have := hb.lt_pow64; omega
              rw [show rdW d9 _ = rdW cs _ by unfold rdW MachineState.getMem; rw [hmd9_cs]]
              rw [hmcs _ hlt64 (by rintro ⟨c0, hc0, hrg⟩; rcases hdisj_bc r' (by omega) c0 (by omega) with h | h <;> unfold InRange at hrg <;> omega)]
              rw [hmst _ hlt64 (by rintro ⟨r0, hr0, c0, hc0, hrg⟩; rcases hdisj_bc r0 (by omega) c0 (by omega) with h | h <;> unfold InRange at hrg <;> omega)]
              exact hmem_p7.rdW_eq hlt64 (by rcases hdisj_bs with h | h <;> omega)
          have hcbuf := hcells_buf r' (by omega) c' (by omega)
          obtain ⟨u, ru, hpu, hcs_u, hmu, hdv_u, hdv_cell_u, _, hval_cell_u⟩ :=
            digit32Pack_spec hslPack hcbuf.2 hsrc_buf
              (by rcases hdisj_bc r' (by omega) c' (by omega) with h | h <;> [left; right] <;> omega)
              hcbuf.1 hLB1 (by decide) (by omega) (by decide)
              (hsrc_eq_s.symm ▸ hmag_fit r' (by omega) c' (by omega))
              (pcAt_aligned4 _) hpd9 hx1_9
              (by rw [hrd9 .x10 (by decide), hrd8 .x10 (by decide), hrd7 .x10 (by decide), hrd6 .x10 (by decide), hx10_5, hrd4 .x18 (by decide), hrd3 .x18 (by decide), hrd2 .x18 (by decide), hrd1 .x18 (by decide), hrd0 .x18, hx18c, hx5_4, hx6_3, hrd3 .x5 (by decide), hx5_2, hrd1 .x23 (by decide), hrd0 .x23, hx23c, hx5_1, hrd0 .x19, hx19c, row_bv64_shl10 (by omega), bv64_add, show signExtend12 (168 : BitVec 12) = BitVec.ofNat 64 168 by decide, row_bv64_mul, bv64_add]; rfl)
              (by rw [hrd9 .x11 (by decide), hrd8 .x11 (by decide), hrd7 .x11 (by decide), hx11_6, hrd5 .x9 (by decide), hrd4 .x9 (by decide), hrd3 .x9 (by decide), hrd2 .x9 (by decide), hrd1 .x9 (by decide), hrd0 .x9, hx9c])
              (by rw [hrd9 .x12 (by decide), hrd8 .x12 (by decide), hx12_7, hrd6 .x22 (by decide), hrd5 .x22 (by decide), hrd4 .x22 (by decide), hrd3 .x22 (by decide), hrd2 .x22 (by decide), hrd1 .x22 (by decide), hrd0 .x22, hx22c])
              (by rw [hrd9 .x13 (by decide), hx13_8]; decide)
          obtain ⟨e1, re1, hpe1, hme1, hx5_e1, hre1⟩ := step_slli_ex (regions := regions) (fetch_of_slice hslRows (k := 28) (by decide) hpu) hpu (by decide)
          obtain ⟨e2, re2, hpe2, hme2, hx9_e2, hre2⟩ := step_add_ex (regions := regions) (fetch_of_slice hslRows (k := 29) (by decide) hpe1) hpe1 (by decide)
          obtain ⟨e3, re3, hpe3, hme3, hx23_e3, hre3⟩ := step_addi_nat_ex (regions := regions) (fetch_of_slice hslRows (k := 30) (by decide) hpe2) hpe2 (by decide)
            (by rw [hre2 .x23 (by decide), hre1 .x23 (by decide), hcs_u .x23 (by decide), hkd9 .x23 (by decide) (by decide), hx23c]) (by decide)
          obtain ⟨e4, re4, hpe4, hme4, hre4⟩ := step_j_ex (regions := regions) (fetch_of_slice hslRows (k := 31) (by decide) hpe3) hpe3
            (row_pcAt_jl base (by omega) (by decide) (by decide))
          have hme4_u : e4.mem = u.mem := hme4.trans (hme3.trans (hme2.trans hme1))
          have hmem_step : MemExcept st e4 (fun addr => ∃ c0 < c' + 1, InRange addr (basisEntryPtr basisBase (a + r') c0 - 16) (basisEntryPtr basisBase (a + r') c0 + 8 * 19)) := by
            intro addr ha hnot
            rw [show rdW e4 addr = rdW u addr by unfold rdW MachineState.getMem; rw [hme4_u]]
            have hnot_c' : ¬ InRange addr (basisEntryPtr basisBase (a + r') c' - 16) (basisEntryPtr basisBase (a + r') c' + 8 * 19) :=
              fun h => hnot ⟨c', by omega, h⟩
            unfold InRange at hnot_c'
            rw [hmu.rdW_eq ha (by omega), show rdW d9 addr = rdW cs addr by unfold rdW MachineState.getMem; rw [hmd9_cs]]
            exact hmcs addr ha (fun ⟨c0, hc0, hrg⟩ => hnot ⟨c0, by omega, hrg⟩)
          have hpres_cell : ∀ ptr, (ptr + 8 * 19 ≤ basisEntryPtr basisBase (a + r') c' - 16 ∨
              basisEntryPtr basisBase (a + r') c' + 8 * 19 ≤ ptr - 16) →
              16 ≤ ptr → ptr + 8 * 19 ≤ 2 ^ 64 →
              (∀ addr, InRange addr (ptr - 16) (ptr + 8 * 19) → rdW e4 addr = rdW cs addr) := by
            intro ptr hdis h16 h64 addr hrg
            rw [show rdW e4 addr = rdW u addr by unfold rdW MachineState.getMem; rw [hme4_u]]
            rw [hmu.rdW_eq (by unfold InRange at hrg; omega) (by unfold InRange at hrg; rcases hdis with h | h <;> omega)]
            unfold rdW MachineState.getMem; rw [hmd9_cs]
          have r_hd : GuardedRuns regions image cs d9 10 11 :=
            ((((((((rd0.thenDo rd1).thenDo rd2).thenDo rd3).thenDo rd4).thenDo rd5).thenDo rd6).thenDo rd7).thenDo rd8).thenDo rd9
          have r_tl : GuardedRuns regions image u e4 4 4 := ((re1.thenDo re2).thenDo re3).thenDo re4
          refine ⟨e4, ((rcs.thenDo (GuardedRunsLe.of_exact r_hd)).thenDo (ru.thenDo (GuardedRunsLe.of_exact r_tl))).mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega),
            hmem_step, hpe4,
            by rw [hre4 .x8, hre3 .x8 (by decide), hre2 .x8 (by decide), hre1 .x8 (by decide), hcs_u .x8 (by decide), hkd9 .x8 (by decide) (by decide), hx8c],
            by rw [hre4 .x9, hre3 .x9 (by decide), hx9_e2, hre1 .x9 (by decide), hcs_u .x9 (by decide), hkd9 .x9 (by decide) (by decide), hx9c, hx5_e1, hcs_u .x22 (by decide), hkd9 .x22 (by decide) (by decide), hx22c, row_bv64_shl3 (by omega), bv64_add]
               congr 1; ring,
            by rw [hre4 .x18, hre3 .x18 (by decide), hre2 .x18 (by decide), hre1 .x18 (by decide), hcs_u .x18 (by decide), hkd9 .x18 (by decide) (by decide), hx18c],
            by rw [hre4 .x19, hre3 .x19 (by decide), hre2 .x19 (by decide), hre1 .x19 (by decide), hcs_u .x19 (by decide), hkd9 .x19 (by decide) (by decide), hx19c],
            by rw [hre4 .x20, hre3 .x20 (by decide), hre2 .x20 (by decide), hre1 .x20 (by decide), hcs_u .x20 (by decide), hkd9 .x20 (by decide) (by decide), hx20c],
            by rw [hre4 .x21, hre3 .x21 (by decide), hre2 .x21 (by decide), hre1 .x21 (by decide), hcs_u .x21 (by decide), hkd9 .x21 (by decide) (by decide), hx21c],
            by rw [hre4 .x22, hre3 .x22 (by decide), hre2 .x22 (by decide), hre1 .x22 (by decide), hcs_u .x22 (by decide), hkd9 .x22 (by decide) (by decide), hx22c],
            (hre4 .x23).trans hx23_e3,
            fun reg hreg => by
              have hfull : IsFullCalleeSaved reg := by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide
              have hne : reg ≠ .x1 ∧ reg ≠ .x5 ∧ reg ≠ .x9 ∧ reg ≠ .x23 := by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide
              exact (hre4 reg).trans ((hre3 reg hne.2.2.2).trans ((hre2 reg hne.2.2.1).trans
                ((hre1 reg hne.2.1).trans ((hcs_u reg hfull).trans ((hkd9 reg hfull hne.1).trans (hcs_c reg hreg)))))),
            fun c'' hc'' => by
              by_cases hce : c'' = c'
              · subst hce
                exact ⟨row_digit32CellValid_of_mem_eq hme4_u hdv_u,
                  row_cellValid_of_mem_eq hme4_u hdv_cell_u,
                  (row_cellValue_of_mem_eq hme4_u).trans (hval_cell_u.trans hsrc_eq_s)⟩
              · have hlt_c : c'' < c' := by omega
                have hprev := hprev_c c'' hlt_c
                have hcb'' := hcells_buf r' (by omega) c'' (by omega)
                have hdis := hcell_disj (a + r') c'' (a + r') c' (by omega) (by omega) (Or.inr (by omega))
                have hpeq := hpres_cell (basisEntryPtr basisBase (a + r') c'') hdis hcb''.1 (by have := hcb''.2.lt_pow64; omega)
                have hptr64 : basisEntryPtr basisBase (a + r') c'' + 8 * 19 ≤ 2 ^ 64 := by have := hcb''.2.lt_pow64; omega
                have hlen_eq : cellUsedLen e4 (basisEntryPtr basisBase (a + r') c'') = cellUsedLen cs (basisEntryPtr basisBase (a + r') c'') := by
                  unfold cellUsedLen; exact congrArg BitVec.toNat (hpeq _ ⟨le_rfl, by have := hcb''.1; omega⟩)
                have hsgn_eq : rdW e4 (basisEntryPtr basisBase (a + r') c'' - 8) = rdW cs (basisEntryPtr basisBase (a + r') c'' - 8) :=
                  hpeq _ ⟨by have := hcb''.1; omega, by have := hcb''.1; omega⟩
                have hdig_eq : ∀ i < 19, rdW e4 (basisEntryPtr basisBase (a + r') c'' + 8 * i) = rdW cs (basisEntryPtr basisBase (a + r') c'' + 8 * i) :=
                  fun i hi => hpeq _ ⟨by have := hcb''.1; omega, by omega⟩
                have hsub16 : BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'') - 16 = BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'' - 16) := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
                  change (2 ^ 64 - 16 + basisEntryPtr basisBase (a + r') c'') % 2 ^ 64 = _; omega
                have hsub8 : BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'') - 8 = BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'' - 8) := by
                  apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
                  change (2 ^ 64 - 8 + basisEntryPtr basisBase (a + r') c'') % 2 ^ 64 = _; omega
                have hulen_c : Digit32Cell.usedLength e4 (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'')) =
                    Digit32Cell.usedLength cs (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'')) := by
                  unfold Digit32Cell.usedLength; rw [hsub16]; exact congrArg BitVec.toNat (hpeq _ ⟨le_rfl, by have := hcb''.1; omega⟩)
                have hwords_c : Digit32Cell.words e4 (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'')) =
                    Digit32Cell.words cs (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'')) := by
                  unfold Digit32Cell.words; rw [hulen_c]
                  exact row_readWords_of_rdW_eq _ _ fun i hi => hdig_eq i (lt_of_lt_of_le hi hprev.2.1.fits)
                refine ⟨⟨hprev.1.hptr_ge, hlen_eq ▸ hprev.1.hlen_pos, hlen_eq ▸ hprev.1.hlen_le,
                  fun i hi => by rw [hlen_eq] at hi; rw [hdig_eq i (by have := hprev.1.hlen_le; omega)]; exact hprev.1.hdigits i hi,
                  hsgn_eq ▸ hprev.1.hsign_bit⟩,
                  ⟨hulen_c ▸ hprev.2.1.positive, hulen_c ▸ hprev.2.1.fits, hwords_c ▸ hprev.2.1.digits,
                   hwords_c ▸ hprev.2.1.canonical, by
                    rw [hsub8]; change rdW e4 _ = 0 ∨ rdW e4 _ = 1; rw [hsgn_eq]
                    have hsb := hprev.2.1.signBit; rw [hsub8] at hsb; exact hsb⟩,
                  by unfold Digit32Cell.value Digit32Cell.sign; rw [hsub8, hwords_c]
                     have : e4.getMem (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'' - 8)) =
                         cs.getMem (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r') c'' - 8)) := hsgn_eq
                     rw [this]; rw [← hsub8]; exact hprev.2.2⟩⟩
      obtain ⟨cs, rcol, hmcol, hpcs, hx8c, hx9c, hx18c, hx19c, hx20c, hx21c, hx22c, hx23c, hcs_c, hrow_vals⟩ := hcol_loop n le_rfl
      obtain ⟨t1, rt1, hpt1, hmt1, hrt1⟩ :=
        step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslRows (k := 18) (by decide) hpcs) hpcs
          (by rw [hx23c, hx21c]) (row_pcAt_br base (by omega) (by decide) (by decide))
      obtain ⟨t2, rt2, hpt2, hmt2, hx19_t2, hrt2⟩ :=
        step_addi_nat_ex (regions := regions) (fetch_of_slice hslRows (k := 32) (by decide) hpt1) hpt1 (by decide)
          ((hrt1 .x19).trans hx19c) (by decide)
      obtain ⟨t3, rt3, hpt3, hmt3, hrt3⟩ :=
        step_j_ex (regions := regions) (fetch_of_slice hslRows (k := 33) (by decide) hpt2) hpt2
          (row_pcAt_jl base (by omega) (by decide) (by decide))
      have hmt3_cs : t3.mem = cs.mem := hmt3.trans (hmt2.trans hmt1)
      have hmem_r : MemExcept p7 t3 (fun addr => ∃ r0 < r' + 1, ∃ c0 < n, InRange addr (basisEntryPtr basisBase (a + r0) c0 - 16) (basisEntryPtr basisBase (a + r0) c0 + 8 * 19)) := by
        intro addr ha hnot
        rw [show rdW t3 addr = rdW cs addr by unfold rdW MachineState.getMem; rw [hmt3_cs]]
        rw [hmcol addr ha (fun ⟨c0, hc0, hrg⟩ => hnot ⟨r', by omega, c0, hc0, hrg⟩)]
        exact hmst addr ha (fun ⟨r0, hr0, c0, hc0, hrg⟩ => hnot ⟨r0, by omega, c0, hc0, hrg⟩)
      have r_tot := ((rst.thenDo (GuardedRunsLe.of_exact (rc0.thenDo rc1))).thenDo rcol).thenDo
        (GuardedRunsLe.of_exact ((rt1.thenDo rt2).thenDo rt3))
      refine ⟨t3, r_tot.mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega), hmem_r, hpt3,
        (hrt3 .x8).trans ((hrt2 .x8 (by decide)).trans ((hrt1 .x8).trans hx8c)),
        by rw [hrt3 .x9, hrt2 .x9 (by decide), hrt1 .x9, hx9c]; congr 1; ring,
        (hrt3 .x18).trans ((hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans hx18c)),
        by rw [hrt3 .x19, hx19_t2]; congr 1,
        (hrt3 .x20).trans ((hrt2 .x20 (by decide)).trans ((hrt1 .x20).trans hx20c)),
        (hrt3 .x21).trans ((hrt2 .x21 (by decide)).trans ((hrt1 .x21).trans hx21c)),
        (hrt3 .x22).trans ((hrt2 .x22 (by decide)).trans ((hrt1 .x22).trans hx22c)),
        fun reg hreg => (hrt3 reg).trans ((hrt2 reg (by rcases hreg with rfl|rfl|rfl|rfl|rfl <;> decide)).trans ((hrt1 reg).trans (hcs_c reg hreg))),
        fun r'' hr'' c'' hc'' => by
          by_cases hre : r'' = r'
          · subst hre
            have hv := hrow_vals c'' hc''
            exact ⟨row_digit32CellValid_of_mem_eq hmt3_cs hv.1,
              row_cellValid_of_mem_eq hmt3_cs hv.2.1,
              (row_cellValue_of_mem_eq hmt3_cs).trans hv.2.2⟩
          · have hlt_r : r'' < r' := by omega
            have hprev := hprev_r r'' hlt_r c'' hc''
            have hcb'' := hcells_buf r'' (by omega) c'' (by omega)
            have hptr64 : basisEntryPtr basisBase (a + r'') c'' + 8 * 19 ≤ 2 ^ 64 := by have := hcb''.2.lt_pow64; omega
            have hpeq : ∀ addr, InRange addr (basisEntryPtr basisBase (a + r'') c'' - 16) (basisEntryPtr basisBase (a + r'') c'' + 8 * 19) →
                rdW t3 addr = rdW st addr := fun addr hrg => by
              rw [show rdW t3 addr = rdW cs addr by unfold rdW MachineState.getMem; rw [hmt3_cs]]
              exact hmcol addr (by unfold InRange at hrg; omega) (by
                rintro ⟨c0, hc0, hrg0⟩
                have hdis := hcell_disj (a + r'') c'' (a + r') c0 (by omega) (by omega) (Or.inl (by omega))
                unfold InRange at hrg hrg0; omega)
            have hlen_eq : cellUsedLen t3 (basisEntryPtr basisBase (a + r'') c'') = cellUsedLen st (basisEntryPtr basisBase (a + r'') c'') := by
              unfold cellUsedLen; exact congrArg BitVec.toNat (hpeq _ ⟨le_rfl, by have := hcb''.1; omega⟩)
            have hsgn_eq : rdW t3 (basisEntryPtr basisBase (a + r'') c'' - 8) = rdW st (basisEntryPtr basisBase (a + r'') c'' - 8) :=
              hpeq _ ⟨by have := hcb''.1; omega, by have := hcb''.1; omega⟩
            have hdig_eq : ∀ i < 19, rdW t3 (basisEntryPtr basisBase (a + r'') c'' + 8 * i) = rdW st (basisEntryPtr basisBase (a + r'') c'' + 8 * i) :=
              fun i hi => hpeq _ ⟨by have := hcb''.1; omega, by omega⟩
            have hsub16 : BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'') - 16 = BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'' - 16) := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
              change (2 ^ 64 - 16 + basisEntryPtr basisBase (a + r'') c'') % 2 ^ 64 = _; omega
            have hsub8 : BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'') - 8 = BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'' - 8) := by
              apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_sub, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
              change (2 ^ 64 - 8 + basisEntryPtr basisBase (a + r'') c'') % 2 ^ 64 = _; omega
            have hulen_c : Digit32Cell.usedLength t3 (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'')) =
                Digit32Cell.usedLength st (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'')) := by
              unfold Digit32Cell.usedLength; rw [hsub16]; exact congrArg BitVec.toNat (hpeq _ ⟨le_rfl, by have := hcb''.1; omega⟩)
            have hwords_c : Digit32Cell.words t3 (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'')) =
                Digit32Cell.words st (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'')) := by
              unfold Digit32Cell.words; rw [hulen_c]
              exact row_readWords_of_rdW_eq _ _ fun i hi => hdig_eq i (lt_of_lt_of_le hi hprev.2.1.fits)
            refine ⟨⟨hprev.1.hptr_ge, hlen_eq ▸ hprev.1.hlen_pos, hlen_eq ▸ hprev.1.hlen_le,
              fun i hi => by rw [hlen_eq] at hi; rw [hdig_eq i (by have := hprev.1.hlen_le; omega)]; exact hprev.1.hdigits i hi,
              hsgn_eq ▸ hprev.1.hsign_bit⟩,
              ⟨hulen_c ▸ hprev.2.1.positive, hulen_c ▸ hprev.2.1.fits, hwords_c ▸ hprev.2.1.digits,
               hwords_c ▸ hprev.2.1.canonical, by
                rw [hsub8]; change rdW t3 _ = 0 ∨ rdW t3 _ = 1; rw [hsgn_eq]
                have hsb := hprev.2.1.signBit; rw [hsub8] at hsb; exact hsb⟩,
              by unfold Digit32Cell.value Digit32Cell.sign; rw [hsub8, hwords_c]
                 have : t3.getMem (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'' - 8)) =
                     st.getMem (BitVec.ofNat 64 (basisEntryPtr basisBase (a + r'') c'' - 8)) := hsgn_eq
                 rw [this]; rw [← hsub8]; exact hprev.2.2⟩⟩
  obtain ⟨st, rloop, hmloop, hpc_st, hx8_st, _, _, hx19_st, hx20_st, _, _, hcs_st, hvals⟩ := hrow_loop q le_rfl
  obtain ⟨ex, rex, hpex, hmex, hrex⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hslRows (k := 16) (by decide) hpc_st) hpc_st
      (by rw [hx19_st, hx20_st]) (row_pcAt_br base (by omega) (by decide) (by decide))
  have hs0_ex : rdW ex (regSave + 0)  = s.getReg .x1  ∧ rdW ex (regSave + 8)  = s.getReg .x8  ∧
      rdW ex (regSave + 16) = s.getReg .x9  ∧ rdW ex (regSave + 24) = s.getReg .x18 ∧
      rdW ex (regSave + 32) = s.getReg .x19 ∧ rdW ex (regSave + 40) = s.getReg .x20 ∧
      rdW ex (regSave + 48) = s.getReg .x21 ∧ rdW ex (regSave + 56) = s.getReg .x22 ∧
      rdW ex (regSave + 64) = s.getReg .x23 := by
    have hke : ∀ k < 9, rdW ex (regSave + 8 * k) = rdW p0 (regSave + 8 * k) := fun k hk => by
      rw [show rdW ex _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmex]]
      rw [hmloop _ (by have := hsave.lt_pow64; omega) (by
        rintro ⟨r0, hr0, c0, hc0, hrg⟩; rcases hdisj_sc r0 hr0 c0 hc0 with h | h <;> unfold InRange at hrg <;> omega)]
      unfold rdW MachineState.getMem; rw [hm_p7]
    exact ⟨(hke 0 (by decide)).trans hs0.1, (hke 1 (by decide)).trans hs0.2.1, (hke 2 (by decide)).trans hs0.2.2.1,
      (hke 3 (by decide)).trans hs0.2.2.2.1, (hke 4 (by decide)).trans hs0.2.2.2.2.1,
      (hke 5 (by decide)).trans hs0.2.2.2.2.2.1, (hke 6 (by decide)).trans hs0.2.2.2.2.2.2.1,
      (hke 7 (by decide)).trans hs0.2.2.2.2.2.2.2.1, (hke 8 (by decide)).trans hs0.2.2.2.2.2.2.2.2⟩
  obtain ⟨sf, rret, hpcf, hmf, hcsf⟩ :=
    unpack_restore9_ret_spec hslRows (off := 34) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hsave.toRead halign hpex ((hrex .x8).trans hx8_st) (fun reg hreg => (hrex reg).trans (hcs_st reg hreg)) hra hs0_ex
  have hmf_st : sf.mem = st.mem := hmf.trans hmex
  have r_all := (((GuardedRunsLe.of_exact r_pro).thenDo rloop).thenDo (GuardedRunsLe.of_exact rex)).thenDo (GuardedRunsLe.of_exact rret)
  refine ⟨sf, r_all.mono (by omega) (by omega), hpcf, hcsf, ?_, ?_⟩
  · intro addr ha hnot
    unfold PackRowsMod at hnot; push_neg at hnot
    rw [show rdW sf addr = rdW st addr by unfold rdW MachineState.getMem; rw [hmf_st]]
    rw [hmloop addr ha (by rintro ⟨r0, hr0, c0, hc0, hrg⟩; exact hnot.1 r0 hr0 c0 hc0 hrg)]
    exact hmem_p7.rdW_eq ha (by have := hnot.2; unfold InRange at this; omega)
  · intro r hr c hc
    have hv := hvals r hr c hc
    exact ⟨row_digit32CellValid_of_mem_eq hmf_st hv.1,
      row_cellValid_of_mem_eq hmf_st hv.2.1,
      (row_cellValue_of_mem_eq hmf_st).trans hv.2.2⟩

#print axioms w14UnpackBlockRows_spec
#print axioms w14PackBlockRows_spec

end HermiteSVP.W14.DualExecRows
