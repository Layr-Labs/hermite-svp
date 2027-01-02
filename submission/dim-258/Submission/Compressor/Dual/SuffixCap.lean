import Submission.Compressor.Dual.SuffixScan
import Submission.Compressor.Dual.DualCap

/-!
# Combined Max-Covolume Suffix Selector, Mode C Selector & Dual Capping (`Compressor.Dual.SuffixCap`)

Umbrella module re-exporting `DualCap` and `SuffixScan` and providing the full relocatable
RV64IM routines calling `intLog2BinSqCode`, `prefixSelectFromLogsCode`, and
`suffixSelectFromLogsCode`:
- `dualSelectSuffixCode` (114 instrs) & `dualSelectSuffix_spec`
- `modeCSelectCode` (142 instrs) & `modeCSelect_spec`
-/

namespace Compressor.Dual

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

private theorem pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

-- =====================================================================
-- Section 5: Combined Relocatable `dualSelectSuffixCode` & `modeCSelectCode`
-- =====================================================================

/-- Shared relocatable prologue + log-table fill loop (25 instrs):
saves `ra, s0..s6` to `regSave[0..7]` (`x14`), fills `logBuf[i] = intLog2BinSqSpec (D[i])`
for `i = 0 .. t-1` by calling `intLog2BinSqCode` at relative instruction index `log2Off`,
and falls through to index `25` with `s0 = regSave, s3 = t, s4 = logBuf`. -/
def logTablePrologueCode (log2Off : Nat) : List Instruction :=
  [ .base (.SD   .x14 .x1  (0 : BitVec 12))          -- 0:  regSave[0] = ra
  , .base (.SD   .x14 .x8  (8 : BitVec 12))          -- 1:  regSave[1] = s0
  , .base (.SD   .x14 .x9  (16 : BitVec 12))         -- 2:  regSave[2] = s1
  , .base (.SD   .x14 .x18 (24 : BitVec 12))         -- 3:  regSave[3] = s2
  , .base (.SD   .x14 .x19 (32 : BitVec 12))         -- 4:  regSave[4] = s3
  , .base (.SD   .x14 .x20 (40 : BitVec 12))         -- 5:  regSave[5] = s4
  , .base (.SD   .x14 .x21 (48 : BitVec 12))         -- 6:  regSave[6] = s5
  , .base (.SD   .x14 .x22 (56 : BitVec 12))         -- 7:  regSave[7] = s6
  , .base (.ADDI .x8  .x14 (0 : BitVec 12))          -- 8:  s0 = regSave
  , .base (.ADDI .x9  .x10 (0 : BitVec 12))          -- 9:  s1 = cur = D_ptr
  , .base (.ADDI .x18 .x11 (0 : BitVec 12))          -- 10: s2 = L
  , .base (.ADDI .x19 .x12 (0 : BitVec 12))          -- 11: s3 = t
  , .base (.ADDI .x20 .x13 (0 : BitVec 12))          -- 12: s4 = logBuf
  , .base (.ADDI .x21 .x0  (0 : BitVec 12))          -- 13: s5 = i = 0
  , .base (.SLLI .x22 .x18 (3 : BitVec 6))           -- 14: s6 = 8 * L
  , .base (.BGEU .x21 .x19 (relBranchOff 15 25))     -- 15: if i >= t goto 25
  , .base (.ADDI .x10 .x9  (0 : BitVec 12))          -- 16: a0 = cur
  , .base (.ADDI .x11 .x18 (0 : BitVec 12))          -- 17: a1 = L
  , .base (.JAL  .x1  (relJalOff 18 log2Off))        -- 18: call intLog2BinSq
  , .base (.SLLI .x5  .x21 (3 : BitVec 6))           -- 19: 8 * i
  , .base (.ADD  .x5  .x20 .x5)                      -- 20: logBuf + 8 * i
  , .base (.SD   .x5  .x10 (0 : BitVec 12))          -- 21: logBuf[i] = log2(D[i])
  , .base (.ADD  .x9  .x9  .x22)                     -- 22: cur += 8 * L
  , .base (.ADDI .x21 .x21 (1 : BitVec 12))          -- 23: i++
  , .base (.JAL  .x0  (relJalOff 24 15))             -- 24: goto 15
  ]

/-- Shared relocatable epilogue (9 instrs): restores `ra, s1..s6, s0` from `s0 = regSave`
and returns via `JALR x0, x1, 0`. Preserves `x10, x11, x12`. -/
def logTableEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x8  (0 : BitVec 12))          -- 0: restore ra
  , .base (.LD   .x9  .x8  (16 : BitVec 12))         -- 1: restore s1
  , .base (.LD   .x18 .x8  (24 : BitVec 12))         -- 2: restore s2
  , .base (.LD   .x19 .x8  (32 : BitVec 12))         -- 3: restore s3
  , .base (.LD   .x20 .x8  (40 : BitVec 12))         -- 4: restore s4
  , .base (.LD   .x21 .x8  (48 : BitVec 12))         -- 5: restore s5
  , .base (.LD   .x22 .x8  (56 : BitVec 12))         -- 6: restore s6
  , .base (.LD   .x8  .x8  (8 : BitVec 12))          -- 7: restore s0 LAST
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 8: ret
  ]

/-- Full relocatable max-covolume suffix selector (114 instructions):
`logTablePrologueCode 37` (25) + call `suffixSelectFromLogs` (3) + `logTableEpilogueCode` (9)
+ `intLog2BinSqCode` (52, at +37) + `suffixSelectFromLogsCode` (25, at +89).
Args: `x10 = D_ptr`, `x11 = L`, `x12 = t`, `x13 = logBuf`, `x14 = regSave` (8 dwords).
Returns `x10 = s₀`, `x11 = k = t - s₀`. -/
def dualSelectSuffixBody : List Instruction :=
  [ .base (.ADDI .x10 .x20 (0 : BitVec 12))          -- 25: a0 = logBuf
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))          -- 26: a1 = t
  , .base (.JAL  .x1  (relJalOff 27 89))             -- 27: call suffixSelectFromLogs
  ]

def dualSelectSuffixCode : List Instruction :=
  logTablePrologueCode 37 ++
  dualSelectSuffixBody ++
  logTableEpilogueCode ++
  intLog2BinSqCode ++
  suffixSelectFromLogsCode

def modeCSelectBody : List Instruction :=
  [ .base (.ADDI .x10 .x20 (0 : BitVec 12))          -- 25: a0 = logBuf
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))          -- 26: a1 = t
  , .base (.JAL  .x1  (relJalOff 27 99))             -- 27: call prefixSelectFromLogs
  , .base (.ADDI .x21 .x10 (0 : BitVec 12))          -- 28: s5 = k_pref
  , .base (.ADDI .x10 .x20 (0 : BitVec 12))          -- 29: a0 = logBuf
  , .base (.ADDI .x11 .x19 (0 : BitVec 12))          -- 30: a1 = t
  , .base (.JAL  .x1  (relJalOff 31 117))            -- 31: call suffixSelectFromLogs
  , .base (.ADDI .x11 .x10 (0 : BitVec 12))          -- 32: a1 = s₀
  , .base (.ADDI .x10 .x21 (0 : BitVec 12))          -- 33: a0 = k_pref
  , .base (.ADDI .x12 .x0  (0 : BitVec 12))          -- 34: a2 = fullFlag = 0
  , .base (.BNE  .x10 .x19 (relBranchOff 35 38))     -- 35: if k_pref != t goto 38
  , .base (.BNE  .x11 .x0  (relBranchOff 36 38))     -- 36: if s₀ != 0 goto 38
  , .base (.ADDI .x12 .x0  (1 : BitVec 12))          -- 37: a2 = fullFlag = 1
  ]

def modeCSelectCode : List Instruction :=
  logTablePrologueCode 47 ++
  modeCSelectBody ++
  logTableEpilogueCode ++
  intLog2BinSqCode ++
  prefixSelectFromLogsCode ++
  suffixSelectFromLogsCode

private theorem logPrologue_len (log2Off : Nat) : (logTablePrologueCode log2Off).length = 25 := rfl
private theorem dualSelectSuffixBody_len : dualSelectSuffixBody.length = 3 := rfl
private theorem modeCSelectBody_len : modeCSelectBody.length = 13 := rfl
private theorem logEpilogue_len : logTableEpilogueCode.length = 9 := rfl
private theorem intLog2_len : intLog2BinSqCode.length = 52 := rfl
private theorem prefixSelect_len : prefixSelectFromLogsCode.length = 18 := rfl

theorem dualSelectSuffixCode_encodable : dualSelectSuffixCode.all isEncodable = true := by decide
theorem modeCSelectCode_encodable : modeCSelectCode.all isEncodable = true := by decide

/-- Helper: memory writes restricted to the union of two buffers `logBuf` and `regSave`. -/
def MemOnlyIn2 (s s' : State) (p1 e1 p2 e2 : Nat) : Prop :=
  ∀ a : Nat, a < 2 ^ 64 → (a < p1 ∨ e1 ≤ a) → (a < p2 ∨ e2 ≤ a) → rdW s' a = rdW s a

theorem MemOnlyIn2.refl (s : State) (p1 e1 p2 e2 : Nat) : MemOnlyIn2 s s p1 e1 p2 e2 :=
  fun _ _ _ _ => rfl

theorem MemOnlyIn2.trans {s1 s2 s3 : State} {p1 e1 p2 e2 : Nat}
    (h1 : MemOnlyIn2 s1 s2 p1 e1 p2 e2) (h2 : MemOnlyIn2 s2 s3 p1 e1 p2 e2) :
    MemOnlyIn2 s1 s3 p1 e1 p2 e2 :=
  fun a ha h1' h2' => (h2 a ha h1' h2').trans (h1 a ha h1' h2')

theorem MemOnlyIn2.of_mem_eq {s1 s2 : State} (h : s2.mem = s1.mem) (p1 e1 p2 e2 : Nat) :
    MemOnlyIn2 s1 s2 p1 e1 p2 e2 :=
  fun _ _ _ _ => by unfold rdW MachineState.getMem; rw [h]

private theorem regSave_addr {reg : BitVec 64} {base : Nat} (m : Nat)
    (hreg : reg = BitVec.ofNat 64 base) (hm : m < 8) :
    reg + signExtend12 (BitVec.ofNat 12 (8 * m)) = BitVec.ofNat 64 (base + 8 * m) := by
  rw [hreg, sext12_ofNat (by omega), bv64_add]

private theorem logTablePrologue_save {regions : MemoryRegions} {image : Image}
    {base log2Off D_ptr L t logBuf regSave : Nat} {s : State}
    (hslice : SliceAt image base (logTablePrologueCode log2Off))
    (hsave : BufOk regions image regSave 8 true) (hL : L < 2 ^ 28)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 15 15 ∧
      s'.pc = pcAt (base + 15) ∧
      MemOnlyIn s s' regSave (regSave + 64) ∧
      rdW s' (regSave + 0) = s.getReg .x1 ∧ rdW s' (regSave + 8) = s.getReg .x8 ∧
      rdW s' (regSave + 16) = s.getReg .x9 ∧ rdW s' (regSave + 24) = s.getReg .x18 ∧
      rdW s' (regSave + 32) = s.getReg .x19 ∧ rdW s' (regSave + 40) = s.getReg .x20 ∧
      rdW s' (regSave + 48) = s.getReg .x21 ∧ rdW s' (regSave + 56) = s.getReg .x22 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 →
        r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x8 = BitVec.ofNat 64 regSave ∧ s'.getReg .x9 = BitVec.ofNat 64 D_ptr ∧
      s'.getReg .x18 = BitVec.ofNat 64 L ∧ s'.getReg .x19 = BitVec.ofNat 64 t ∧
      s'.getReg .x20 = BitVec.ofNat 64 logBuf ∧ s'.getReg .x21 = BitVec.ofNat 64 0 ∧
      s'.getReg .x22 = BitVec.ofNat 64 (8 * L) := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hw0, hf0, hr1⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by rw [logPrologue_len]; decide) hpc0) hpc0 hsave (by decide) (regSave_addr 0 hx14 (by decide))
  obtain ⟨s2, r2, hpc2, hw1, hf1, hr2⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by rw [logPrologue_len]; decide) hpc1) hpc1 hsave (by decide) (regSave_addr 1 ((hr1 .x14).trans hx14) (by decide))
  obtain ⟨s3, r3, hpc3, hw2, hf2, hr3⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by rw [logPrologue_len]; decide) hpc2) hpc2 hsave (by decide) (regSave_addr 2 ((hr2 .x14).trans ((hr1 .x14).trans hx14)) (by decide))
  obtain ⟨s4, r4, hpc4, hw3, hf3, hr4⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by rw [logPrologue_len]; decide) hpc3) hpc3 hsave (by decide) (regSave_addr 3 ((hr3 .x14).trans ((hr2 .x14).trans ((hr1 .x14).trans hx14))) (by decide))
  obtain ⟨s5, r5, hpc5, hw4, hf4, hr5⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by rw [logPrologue_len]; decide) hpc4) hpc4 hsave (by decide) (regSave_addr 4 ((hr4 .x14).trans ((hr3 .x14).trans ((hr2 .x14).trans ((hr1 .x14).trans hx14)))) (by decide))
  obtain ⟨s6, r6, hpc6, hw5, hf5, hr6⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by rw [logPrologue_len]; decide) hpc5) hpc5 hsave (by decide) (regSave_addr 5 ((hr5 .x14).trans ((hr4 .x14).trans ((hr3 .x14).trans ((hr2 .x14).trans ((hr1 .x14).trans hx14))))) (by decide))
  obtain ⟨s7, r7, hpc7, hw6, hf6, hr7⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by rw [logPrologue_len]; decide) hpc6) hpc6 hsave (by decide) (regSave_addr 6 ((hr6 .x14).trans ((hr5 .x14).trans ((hr4 .x14).trans ((hr3 .x14).trans ((hr2 .x14).trans ((hr1 .x14).trans hx14)))))) (by decide))
  obtain ⟨s8, r8, hpc8, hw7, hf7, hr8⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by rw [logPrologue_len]; decide) hpc7) hpc7 hsave (by decide) (regSave_addr 7 ((hr7 .x14).trans ((hr6 .x14).trans ((hr5 .x14).trans ((hr4 .x14).trans ((hr3 .x14).trans ((hr2 .x14).trans ((hr1 .x14).trans hx14))))))) (by decide))
  have hr_s8 : ∀ r, s8.getReg r = s.getReg r := fun r =>
    (hr8 r).trans ((hr7 r).trans ((hr6 r).trans ((hr5 r).trans ((hr4 r).trans ((hr3 r).trans ((hr2 r).trans (hr1 r)))))))
  obtain ⟨s9, r9, hpc9, hm9, hx8_9, hr9⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by rw [logPrologue_len]; decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx9_10, hr10⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by rw [logPrologue_len]; decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx18_11, hr11⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 10) (by rw [logPrologue_len]; decide) hpc10) hpc10 (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx19_12, hr12⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 11) (by rw [logPrologue_len]; decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx20_13, hr13⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 12) (by rw [logPrologue_len]; decide) hpc12) hpc12 (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx21_14, hr14⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 13) (by rw [logPrologue_len]; decide) hpc13) hpc13 (by decide)
  obtain ⟨s15, r15, hpc15, hm15, hx22_15, hr15⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by rw [logPrologue_len]; decide) hpc14) hpc14 (by decide)
  rw [sext12_zero] at hx21_14
  have hm15_8 : s15.mem = s8.mem :=
    hm15.trans (hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans hm9)))))
  have hlt64 := hsave.lt_pow64
  have hmem : MemOnlyIn s s15 regSave (regSave + 64) := fun a ha hd => by
    rw [show rdW s15 a = rdW s8 a by unfold rdW MachineState.getMem; rw [hm15_8]]
    rw [hf7 a ha (by omega), hf6 a ha (by omega), hf5 a ha (by omega), hf4 a ha (by omega),
        hf3 a ha (by omega), hf2 a ha (by omega), hf1 a ha (by omega), hf0 a ha (by omega)]
  have hrun := ((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15)
  have hx18_14 : s14.getReg .x18 = BitVec.ofNat 64 L :=
    (hr14 .x18 (by decide)).trans ((hr13 .x18 (by decide)).trans ((hr12 .x18 (by decide)).trans
      (hx18_11.trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr_s8 .x11).trans hx11))))))
  refine ⟨s15, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc15, hmem,
    by rw [show rdW s15 (regSave + 0) = rdW s8 (regSave + 0) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
           hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega),
           hf1 _ (by omega) (by omega)]; exact hw0,
    by rw [show rdW s15 (regSave + 8) = rdW s8 (regSave + 8) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
           hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hf2 _ (by omega) (by omega),
           hw1]; exact hr1 .x8,
    by rw [show rdW s15 (regSave + 16) = rdW s8 (regSave + 16) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
           hf4 _ (by omega) (by omega), hf3 _ (by omega) (by omega), hw2]; exact (hr2 .x9).trans (hr1 .x9),
    by rw [show rdW s15 (regSave + 24) = rdW s8 (regSave + 24) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
           hf4 _ (by omega) (by omega), hw3]; exact (hr3 .x18).trans ((hr2 .x18).trans (hr1 .x18)),
    by rw [show rdW s15 (regSave + 32) = rdW s8 (regSave + 32) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega), hf5 _ (by omega) (by omega),
           hw4]; exact (hr4 .x19).trans ((hr3 .x19).trans ((hr2 .x19).trans (hr1 .x19))),
    by rw [show rdW s15 (regSave + 40) = rdW s8 (regSave + 40) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega), hf6 _ (by omega) (by omega),
           hw5]; exact (hr5 .x20).trans ((hr4 .x20).trans ((hr3 .x20).trans ((hr2 .x20).trans (hr1 .x20)))),
    by rw [show rdW s15 (regSave + 48) = rdW s8 (regSave + 48) by unfold rdW MachineState.getMem; rw [hm15_8],
           hf7 _ (by omega) (by omega),
           hw6]; exact (hr6 .x21).trans ((hr5 .x21).trans ((hr4 .x21).trans ((hr3 .x21).trans ((hr2 .x21).trans (hr1 .x21))))),
    by rw [show rdW s15 (regSave + 56) = rdW s8 (regSave + 56) by unfold rdW MachineState.getMem; rw [hm15_8],
           hw7]; exact (hr7 .x22).trans ((hr6 .x22).trans ((hr5 .x22).trans ((hr4 .x22).trans ((hr3 .x22).trans ((hr2 .x22).trans (hr1 .x22)))))),
    fun r _ _ h8 h9 h18 h19 h20 h21 h22 =>
      (hr15 r h22).trans ((hr14 r h21).trans ((hr13 r h20).trans ((hr12 r h19).trans
        ((hr11 r h18).trans ((hr10 r h9).trans ((hr9 r h8).trans (hr_s8 r))))))),
    (hr15 .x8 (by decide)).trans ((hr14 .x8 (by decide)).trans ((hr13 .x8 (by decide)).trans
      ((hr12 .x8 (by decide)).trans ((hr11 .x8 (by decide)).trans ((hr10 .x8 (by decide)).trans
        (hx8_9.trans ((hr_s8 .x14).trans hx14))))))),
    (hr15 .x9 (by decide)).trans ((hr14 .x9 (by decide)).trans ((hr13 .x9 (by decide)).trans
      ((hr12 .x9 (by decide)).trans ((hr11 .x9 (by decide)).trans
        (hx9_10.trans ((hr9 .x10 (by decide)).trans ((hr_s8 .x10).trans hx10))))))),
    (hr15 .x18 (by decide)).trans hx18_14,
    (hr15 .x19 (by decide)).trans ((hr14 .x19 (by decide)).trans ((hr13 .x19 (by decide)).trans
      (hx19_12.trans ((hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans
        ((hr9 .x12 (by decide)).trans ((hr_s8 .x12).trans hx12))))))),
    (hr15 .x20 (by decide)).trans ((hr14 .x20 (by decide)).trans
      (hx20_13.trans ((hr12 .x13 (by decide)).trans ((hr11 .x13 (by decide)).trans
        ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans ((hr_s8 .x13).trans hx13))))))),
    (hr15 .x21 (by decide)).trans hx21_14,
    by rw [hx22_15, hx18_14, slli3_eq_mul8 (by omega)]⟩

private theorem logTablePrologue_spec {regions : MemoryRegions} {image : Image}
    {base log2Off D_ptr L t logBuf regSave : Nat} {s : State}
    (hsliceP : SliceAt image base (logTablePrologueCode log2Off))
    (hsliceL : SliceAt image (base + log2Off) intLog2BinSqCode)
    (hoff_lo : -(1048576 : Int) ≤ 4 * ((log2Off : Int) - 18))
    (hoff_hi : 4 * ((log2Off : Int) - 18) < 1048576)
    (hbase19 : 0x1000 + 4 * (base + 19) < 2 ^ 64)
    (hD : BufOk regions image D_ptr (t * L) false)
    (hlog : BufOk regions image logBuf t true)
    (hsave : BufOk regions image regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (16 + t * (650 + 7 * L)) (16 + t * (700 + 7 * L)) ∧
      s'.pc = pcAt (base + 25) ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      rdW s' (regSave + 0) = s.getReg .x1 ∧ rdW s' (regSave + 8) = s.getReg .x8 ∧
      rdW s' (regSave + 16) = s.getReg .x9 ∧ rdW s' (regSave + 24) = s.getReg .x18 ∧
      rdW s' (regSave + 32) = s.getReg .x19 ∧ rdW s' (regSave + 40) = s.getReg .x20 ∧
      rdW s' (regSave + 48) = s.getReg .x21 ∧ rdW s' (regSave + 56) = s.getReg .x22 ∧
      (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 →
        r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → s'.getReg r = s.getReg r) ∧
      s'.getReg .x8 = BitVec.ofNat 64 regSave ∧
      s'.getReg .x19 = BitVec.ofNat 64 t ∧
      s'.getReg .x20 = BitVec.ofNat 64 logBuf ∧
      (∀ i, i < t → rdW s' (logBuf + 8 * i) = BitVec.ofNat 64 (intLog2BinSqSpec (getU s (D_ptr + 8 * L * i) L))) := by
  obtain ⟨s0, r0, hpc0, hmem0, hs_ra, hs_s0, hs_s1, hs_s2, hs_s3, hs_s4, hs_s5, hs_s6,
          hother0, hx8_0, hx9_0, hx18_0, hx19_0, hx20_0, hx21_0, hx22_0⟩ :=
    logTablePrologue_save hsliceP hsave hL hpc hx10 hx11 hx12 hx13 hx14
  let Inv : Nat → State → Prop := fun i st =>
    st.pc = pcAt (base + 15) ∧
    (∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 →
      r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → st.getReg r = s.getReg r) ∧
    st.getReg .x8 = BitVec.ofNat 64 regSave ∧
    st.getReg .x9 = BitVec.ofNat 64 (D_ptr + 8 * L * i) ∧
    st.getReg .x18 = BitVec.ofNat 64 L ∧
    st.getReg .x19 = BitVec.ofNat 64 t ∧
    st.getReg .x20 = BitVec.ofNat 64 logBuf ∧
    st.getReg .x21 = BitVec.ofNat 64 i ∧
    st.getReg .x22 = BitVec.ofNat 64 (8 * L) ∧
    (∀ j, j < i → rdW st (logBuf + 8 * j) = BitVec.ofNat 64 (intLog2BinSqSpec (getU s (D_ptr + 8 * L * j) L))) ∧
    (∀ j, j < t → getU st (D_ptr + 8 * L * j) L = getU s (D_ptr + 8 * L * j) L) ∧
    (∀ m, m < 8 → rdW st (regSave + 8 * m) = rdW s0 (regSave + 8 * m))
  have h0 : Inv 0 s0 := ⟨hpc0, hother0, hx8_0, by rw [Nat.mul_zero, Nat.add_zero]; exact hx9_0,
    hx18_0, hx19_0, hx20_0, hx21_0, hx22_0,
    fun _ hj => absurd hj (Nat.not_lt_zero _),
    fun j hj => by
      have hjL : j * L + L ≤ t * L := by
        have h1 := Nat.mul_le_mul_right L (show j + 1 ≤ t by omega); rw [Nat.succ_mul] at h1; exact h1
      have hjM : 8 * L * j = 8 * (j * L) := by ring
      have hdisj_j : D_ptr + 8 * L * j + 8 * L ≤ regSave ∨ regSave + 64 ≤ D_ptr + 8 * L * j := by
        rcases hdisj_DS with h | h <;> [left; right] <;> omega
      exact hmem0.getU_eq (by have := hD.lt_pow64; omega) hdisj_j,
    fun _ _ => rfl⟩
  have hstep : ∀ i st, i < t → Inv i st →
      ∃ st', GuardedRunsLe regions image st st' (650 + 7 * L) (700 + 7 * L) ∧
        MemOnlyIn st st' logBuf (logBuf + 8 * t) ∧ Inv (i + 1) st' := by
    intro i st hi ⟨hpc_i, hoth_i, hx8_i, hx9_i, hx18_i, hx19_i, hx20_i, hx21_i, hx22_i, hdone_i, hD_i, hsave_i⟩
    have hlt_it : (st.getReg .x21).toNat < (st.getReg .x19).toNat := by
      rw [hx21_i, hx19_i, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]; exact hi
    obtain ⟨t1, rt1, hpct1, hmt1, hrt1⟩ :=
      step_bgeu_nt_ex (regions := regions) (fetch_of_slice hsliceP (k := 15) (by rw [logPrologue_len]; decide) hpc_i) hpc_i hlt_it
    obtain ⟨t2, rt2, hpct2, hmt2, hx10_2, hrt2⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hsliceP (k := 16) (by rw [logPrologue_len]; decide) hpct1) hpct1 (by decide)
    obtain ⟨t3, rt3, hpct3, hmt3, hx11_3, hrt3⟩ :=
      step_mv_ex (regions := regions) (fetch_of_slice hsliceP (k := 17) (by rw [logPrologue_len]; decide) hpct2) hpct2 (by decide)
    obtain ⟨t4, rt4, hpct4, hmt4, hx1_4, hrt4⟩ :=
      step_jal_ex (regions := regions) (fetch_of_slice hsliceP (k := 18) (by rw [logPrologue_len]; decide) hpct3) hpct3
        (pcAt_jl base (by omega) hoff_lo hoff_hi) (by decide)
    have hcur_off : D_ptr + 8 * L * i = D_ptr + 8 * (i * L) := by ring
    have hcur_buf : BufOk regions image (D_ptr + 8 * L * i) L false := by
      rw [hcur_off]; exact hD.sub (by nlinarith)
    have hm4_st : t4.mem = st.mem := hmt4.trans (hmt3.trans (hmt2.trans hmt1))
    have hu4 : getU t4 (D_ptr + 8 * L * i) L = getU s (D_ptr + 8 * L * i) L :=
      (getU_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hm4_st]).trans (hD_i i hi)
    obtain ⟨t5, rt5, hpct5, hmt5, hcs5, hx10_5⟩ :=
      intLog2BinSq_spec hsliceL hcur_buf (by omega) (by rw [hu4]; exact hDpos i hi) hbase19
        hpct4 (by rw [hx1_4, show base + 15 + 1 + 1 + 1 + 1 = base + 19 by omega])
        ((hrt4 .x10 (by decide)).trans ((hrt3 .x10 (by decide)).trans (hx10_2.trans ((hrt1 .x9).trans hx9_i))))
        ((hrt4 .x11 (by decide)).trans (hx11_3.trans ((hrt2 .x18 (by decide)).trans ((hrt1 .x18).trans hx18_i))))
    rw [hu4] at hx10_5
    have hcs_t4 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t4.getReg r = st.getReg r := fun r hr hne1 => by
      have hne : r ≠ .x10 ∧ r ≠ .x11 := by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      exact (hrt4 r hne1).trans ((hrt3 r hne.2).trans ((hrt2 r hne.1).trans (hrt1 r)))
    have hcs_t5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → t5.getReg r = st.getReg r := fun r hr hne1 =>
      (hcs5 r hr).trans (hcs_t4 r hr hne1)
    obtain ⟨t6, rt6, hpct6, hmt6, hx5_6, hrt6⟩ :=
      step_slli_ex (regions := regions) (fetch_of_slice hsliceP (k := 19) (by rw [logPrologue_len]; decide) hpct5) hpct5 (by decide)
    obtain ⟨t7, rt7, hpct7, hmt7, hx5_7, hrt7⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hsliceP (k := 20) (by rw [logPrologue_len]; decide) hpct6) hpct6 (by decide)
    have haddr_log : t7.getReg .x5 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (logBuf + 8 * i) := by
      rw [sext12_zero, BitVec.add_zero, hx5_7, hrt6 .x20 (by decide), hcs_t5 .x20 (by decide) (by decide),
          hx20_i, hx5_6, hcs_t5 .x21 (by decide) (by decide), hx21_i, slli3_eq_mul8 (by omega), bv64_add]
    obtain ⟨t8, rt8, hpct8, hwr8, hfr8, hrt8⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hsliceP (k := 21) (by rw [logPrologue_len]; decide) hpct7)
        hpct7 hlog hi haddr_log
    obtain ⟨t9, rt9, hpct9, hmt9, hx9_9, hrt9⟩ :=
      step_add_ex (regions := regions) (fetch_of_slice hsliceP (k := 22) (by rw [logPrologue_len]; decide) hpct8) hpct8 (by decide)
    obtain ⟨t10, rt10, hpct10, hmt10, hx21_10, hrt10⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hsliceP (k := 23) (by rw [logPrologue_len]; decide) hpct9)
        hpct9 (by decide) ((hrt9 .x21 (by decide)).trans ((hrt8 .x21).trans ((hrt7 .x21 (by decide)).trans
          ((hrt6 .x21 (by decide)).trans ((hcs_t5 .x21 (by decide) (by decide)).trans hx21_i))))) (by decide)
    obtain ⟨t11, rt11, hpct11, hmt11, hrt11⟩ :=
      step_j_ex (regions := regions) (fetch_of_slice hsliceP (k := 24) (by rw [logPrologue_len]; decide) hpct10) hpct10
        (pcAt_jl base (by omega) (by decide) (by decide))
    have hm7_st : t7.mem = st.mem := hmt7.trans (hmt6.trans (hmt5.trans hm4_st))
    have hmem_log : MemOnlyIn st t11 logBuf (logBuf + 8 * t) := fun a ha hd => by
      rw [show rdW t11 a = rdW t8 a by unfold rdW MachineState.getMem; rw [hmt11, hmt10, hmt9],
          hfr8 a ha (by omega)]
      unfold rdW MachineState.getMem; rw [hm7_st]
    have hrun := ((GuardedRunsLe.of_exact (((rt1.thenDo rt2).thenDo rt3).thenDo rt4)).thenDo rt5).thenDo
      (GuardedRunsLe.of_exact (((((rt6.thenDo rt7).thenDo rt8).thenDo rt9).thenDo rt10).thenDo rt11))
    have hlt_log := hlog.lt_pow64
    refine ⟨t11, hrun.mono (by omega) (by omega), hmem_log, hpct11,
      fun r hcs h1 h8 h9 h18 h19 h20 h21 h22 =>
        have h5 : r ≠ .x5 := by rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        (hrt11 r).trans ((hrt10 r h21).trans ((hrt9 r h9).trans ((hrt8 r).trans
          ((hrt7 r h5).trans ((hrt6 r h5).trans ((hcs_t5 r hcs h1).trans (hoth_i r hcs h1 h8 h9 h18 h19 h20 h21 h22))))))),
      (hrt11 .x8).trans ((hrt10 .x8 (by decide)).trans ((hrt9 .x8 (by decide)).trans ((hrt8 .x8).trans
        ((hrt7 .x8 (by decide)).trans ((hrt6 .x8 (by decide)).trans ((hcs_t5 .x8 (by decide) (by decide)).trans hx8_i)))))),
      by rw [hrt11 .x9, hrt10 .x9 (by decide), hx9_9, hrt8 .x9, hrt7 .x9 (by decide), hrt6 .x9 (by decide),
             hcs_t5 .x9 (by decide) (by decide), hx9_i, hrt8 .x22, hrt7 .x22 (by decide), hrt6 .x22 (by decide),
             hcs_t5 .x22 (by decide) (by decide), hx22_i, bv64_add]; congr 1; ring,
      (hrt11 .x18).trans ((hrt10 .x18 (by decide)).trans ((hrt9 .x18 (by decide)).trans ((hrt8 .x18).trans
        ((hrt7 .x18 (by decide)).trans ((hrt6 .x18 (by decide)).trans ((hcs_t5 .x18 (by decide) (by decide)).trans hx18_i)))))),
      (hrt11 .x19).trans ((hrt10 .x19 (by decide)).trans ((hrt9 .x19 (by decide)).trans ((hrt8 .x19).trans
        ((hrt7 .x19 (by decide)).trans ((hrt6 .x19 (by decide)).trans ((hcs_t5 .x19 (by decide) (by decide)).trans hx19_i)))))),
      (hrt11 .x20).trans ((hrt10 .x20 (by decide)).trans ((hrt9 .x20 (by decide)).trans ((hrt8 .x20).trans
        ((hrt7 .x20 (by decide)).trans ((hrt6 .x20 (by decide)).trans ((hcs_t5 .x20 (by decide) (by decide)).trans hx20_i)))))),
      (hrt11 .x21).trans hx21_10,
      (hrt11 .x22).trans ((hrt10 .x22 (by decide)).trans ((hrt9 .x22 (by decide)).trans ((hrt8 .x22).trans
        ((hrt7 .x22 (by decide)).trans ((hrt6 .x22 (by decide)).trans ((hcs_t5 .x22 (by decide) (by decide)).trans hx22_i)))))),
      fun j hj => by
        by_cases hji : j = i
        · subst hji
          rw [show rdW t11 (logBuf + 8 * j) = rdW t8 (logBuf + 8 * j) by unfold rdW MachineState.getMem; rw [hmt11, hmt10, hmt9],
              hwr8, hrt7 .x10 (by decide), hrt6 .x10 (by decide), hx10_5]
        · rw [show rdW t11 (logBuf + 8 * j) = rdW t8 (logBuf + 8 * j) by unfold rdW MachineState.getMem; rw [hmt11, hmt10, hmt9],
              hfr8 (logBuf + 8 * j) (by omega) (by omega),
              show rdW t7 (logBuf + 8 * j) = rdW st (logBuf + 8 * j) by unfold rdW MachineState.getMem; rw [hm7_st]]
          exact hdone_i j (by omega),
      fun j hj => by
        have hjL : j * L + L ≤ t * L := by
          have h1 := Nat.mul_le_mul_right L (show j + 1 ≤ t by omega); rw [Nat.succ_mul] at h1; exact h1
        have hjM : 8 * L * j = 8 * (j * L) := by ring
        have hdisj_j : D_ptr + 8 * L * j + 8 * L ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr + 8 * L * j := by
          rcases hdisj_DL with h | h <;> [left; right] <;> omega
        rw [hmem_log.getU_eq (by have := hD.lt_pow64; omega) hdisj_j]; exact hD_i j hj,
      fun m hm => by
        rw [hmem_log (regSave + 8 * m) (by have := hsave.lt_pow64; omega) (by omega)]; exact hsave_i m hm⟩
  obtain ⟨sf, rloop, hmem_loop, hpcf, hothf, hx8f, _, _, hx19f, hx20f, hx21f, _, hdonef, _, hsavef⟩ :=
    GuardedRunsLe.loop_up (R := fun a b => MemOnlyIn a b logBuf (logBuf + 8 * t))
      (fun st => MemOnlyIn.refl st logBuf (logBuf + 8 * t)) (fun _ _ _ => MemOnlyIn.trans) t hstep h0
  have hge_t : (sf.getReg .x19).toNat ≤ (sf.getReg .x21).toNat := by rw [hx21f, hx19f]
  obtain ⟨e1, re1, hpce1, hme1, hre1⟩ :=
    step_bgeu_taken_ex (regions := regions) (fetch_of_slice hsliceP (k := 15) (by rw [logPrologue_len]; decide) hpcf) hpcf hge_t
      (pcAt_br base (by omega) (by decide) (by decide))
  have hmem2 : MemOnlyIn2 s e1 logBuf (logBuf + 8 * t) regSave (regSave + 64) := fun a ha h1 h2 => by
    rw [show rdW e1 a = rdW sf a by unfold rdW MachineState.getMem; rw [hme1],
        hmem_loop a ha h1, hmem0 a ha h2]
  have hrun := (r0.thenDo rloop).thenDo (GuardedRunsLe.of_exact re1)
  have hsave_e : ∀ m, m < 8 → rdW e1 (regSave + 8 * m) = rdW s0 (regSave + 8 * m) := fun m hm => by
    rw [show rdW e1 (regSave + 8 * m) = rdW sf (regSave + 8 * m) by unfold rdW MachineState.getMem; rw [hme1]]
    exact hsavef m hm
  refine ⟨e1, hrun.mono (by omega) (by omega), hpce1, hmem2,
    (hsave_e 0 (by decide)).trans hs_ra, (hsave_e 1 (by decide)).trans hs_s0,
    (hsave_e 2 (by decide)).trans hs_s1, (hsave_e 3 (by decide)).trans hs_s2,
    (hsave_e 4 (by decide)).trans hs_s3, (hsave_e 5 (by decide)).trans hs_s4,
    (hsave_e 6 (by decide)).trans hs_s5, (hsave_e 7 (by decide)).trans hs_s6,
    fun r hcs h1 h8 h9 h18 h19 h20 h21 h22 => (hre1 r).trans (hothf r hcs h1 h8 h9 h18 h19 h20 h21 h22),
    (hre1 .x8).trans hx8f, (hre1 .x19).trans hx19f, (hre1 .x20).trans hx20f,
    fun i hi => by
      rw [show rdW e1 (logBuf + 8 * i) = rdW sf (logBuf + 8 * i) by unfold rdW MachineState.getMem; rw [hme1]]
      exact hdonef i hi⟩

private theorem logTableEpilogue_spec {regions : MemoryRegions} {image : Image}
    {base regSave ret : Nat} {s sInit : State}
    (hslice : SliceAt image base logTableEpilogueCode)
    (hsave : BufOk regions image regSave 8 false)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt base)
    (hx8 : s.getReg .x8 = BitVec.ofNat 64 regSave)
    (hs0 : rdW s (regSave + 0) = sInit.getReg .x1) (hra : sInit.getReg .x1 = pcAt ret)
    (hs1 : rdW s (regSave + 8) = sInit.getReg .x8) (hs2 : rdW s (regSave + 16) = sInit.getReg .x9)
    (hs3 : rdW s (regSave + 24) = sInit.getReg .x18) (hs4 : rdW s (regSave + 32) = sInit.getReg .x19)
    (hs5 : rdW s (regSave + 40) = sInit.getReg .x20) (hs6 : rdW s (regSave + 48) = sInit.getReg .x21)
    (hs7 : rdW s (regSave + 56) = sInit.getReg .x22)
    (hoth : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x8 → r ≠ .x9 → r ≠ .x18 →
      r ≠ .x19 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → s.getReg r = sInit.getReg r) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' 9 9 ∧
      s'.pc = pcAt ret ∧ s'.mem = s.mem ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = sInit.getReg r) ∧
      s'.getReg .x10 = s.getReg .x10 ∧ s'.getReg .x11 = s.getReg .x11 ∧
      s'.getReg .x12 = s.getReg .x12 := by
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx1_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0)
      hpc0 hsave (by decide) (regSave_addr 0 hx8 (by decide)) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx9_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1)
      hpc1 hsave (by decide) (regSave_addr 2 ((hr1 .x8 (by decide)).trans hx8) (by decide)) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx18_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2)
      hpc2 hsave (by decide) (regSave_addr 3 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)) (by decide)) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx19_4, hr4⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3)
      hpc3 hsave (by decide) (regSave_addr 4 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))) (by decide)) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx20_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4)
      hpc4 hsave (by decide) (regSave_addr 5 ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))) (by decide)) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx21_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5)
      hpc5 hsave (by decide) (regSave_addr 6 ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))) (by decide)) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx22_7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6)
      hpc6 hsave (by decide) (regSave_addr 7 ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8)))))) (by decide)) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx8_8, hr8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7)
      hpc7 hsave (by decide) (regSave_addr 1 ((hr7 .x8 (by decide)).trans ((hr6 .x8 (by decide)).trans ((hr5 .x8 (by decide)).trans ((hr4 .x8 (by decide)).trans ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hx8))))))) (by decide)) (by decide)
  have hx1_8 : s8.getReg .x1 = sInit.getReg .x1 :=
    (hr8 .x1 (by decide)).trans ((hr7 .x1 (by decide)).trans ((hr6 .x1 (by decide)).trans
      ((hr5 .x1 (by decide)).trans ((hr4 .x1 (by decide)).trans ((hr3 .x1 (by decide)).trans
        ((hr2 .x1 (by decide)).trans (hx1_1.trans hs0)))))))
  obtain ⟨s9, r9, hpc9, hm9, hr9⟩ :=
    step_ret_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8 (hx1_8.trans hra) hret
  have hrun := (((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9
  have hmem : s9.mem = s.mem :=
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))))))
  have hkeepA : ∀ r, (r = .x10 ∨ r = .x11 ∨ r = .x12) → s9.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x1 ∧ r ≠ .x9 ∧ r ≠ .x18 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 ∧ r ≠ .x8 := by
      rcases hr with rfl | rfl | rfl <;> decide
    exact (hr9 r).trans ((hr8 r hne.2.2.2.2.2.2.2).trans ((hr7 r hne.2.2.2.2.2.2.1).trans
      ((hr6 r hne.2.2.2.2.2.1).trans ((hr5 r hne.2.2.2.2.1).trans ((hr4 r hne.2.2.2.1).trans
        ((hr3 r hne.2.2.1).trans ((hr2 r hne.2.1).trans (hr1 r hne.1))))))))
  refine ⟨s9, (GuardedRunsLe.of_exact hrun).mono (by omega) (by omega), hpc9, hmem, fun r hr => ?_,
    hkeepA .x10 (Or.inl rfl), hkeepA .x11 (Or.inr (Or.inl rfl)), hkeepA .x12 (Or.inr (Or.inr rfl))⟩
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (hr9 .x1).trans hx1_8
  · rw [hr9 .x8, hx8_8]; unfold rdW MachineState.getMem at hs1 ⊢; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hs1
  · rw [hr9 .x9, hr8 .x9 (by decide), hr7 .x9 (by decide), hr6 .x9 (by decide), hr5 .x9 (by decide),
        hr4 .x9 (by decide), hr3 .x9 (by decide), hx9_2]; unfold rdW MachineState.getMem at hs2 ⊢; rw [hm1]; exact hs2
  · rw [hr9 .x18, hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide), hr5 .x18 (by decide),
        hr4 .x18 (by decide), hx18_3]; unfold rdW MachineState.getMem at hs3 ⊢; rw [hm2, hm1]; exact hs3
  · rw [hr9 .x19, hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide), hr5 .x19 (by decide),
        hx19_4]; unfold rdW MachineState.getMem at hs4 ⊢; rw [hm3, hm2, hm1]; exact hs4
  · rw [hr9 .x20, hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide),
        hx20_5]; unfold rdW MachineState.getMem at hs5 ⊢; rw [hm4, hm3, hm2, hm1]; exact hs5
  · rw [hr9 .x21, hr8 .x21 (by decide), hr7 .x21 (by decide),
        hx21_6]; unfold rdW MachineState.getMem at hs6 ⊢; rw [hm5, hm4, hm3, hm2, hm1]; exact hs6
  · rw [hr9 .x22, hr8 .x22 (by decide),
        hx22_7]; unfold rdW MachineState.getMem at hs7 ⊢; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hs7
  · exact (hr9 .x23).trans ((hr8 .x23 (by decide)).trans ((hr7 .x23 (by decide)).trans ((hr6 .x23 (by decide)).trans
      ((hr5 .x23 (by decide)).trans ((hr4 .x23 (by decide)).trans ((hr3 .x23 (by decide)).trans
        ((hr2 .x23 (by decide)).trans ((hr1 .x23 (by decide)).trans
          (hoth .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · exact (hr9 .x24).trans ((hr8 .x24 (by decide)).trans ((hr7 .x24 (by decide)).trans ((hr6 .x24 (by decide)).trans
      ((hr5 .x24 (by decide)).trans ((hr4 .x24 (by decide)).trans ((hr3 .x24 (by decide)).trans
        ((hr2 .x24 (by decide)).trans ((hr1 .x24 (by decide)).trans
          (hoth .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · exact (hr9 .x25).trans ((hr8 .x25 (by decide)).trans ((hr7 .x25 (by decide)).trans ((hr6 .x25 (by decide)).trans
      ((hr5 .x25 (by decide)).trans ((hr4 .x25 (by decide)).trans ((hr3 .x25 (by decide)).trans
        ((hr2 .x25 (by decide)).trans ((hr1 .x25 (by decide)).trans
          (hoth .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · exact (hr9 .x26).trans ((hr8 .x26 (by decide)).trans ((hr7 .x26 (by decide)).trans ((hr6 .x26 (by decide)).trans
      ((hr5 .x26 (by decide)).trans ((hr4 .x26 (by decide)).trans ((hr3 .x26 (by decide)).trans
        ((hr2 .x26 (by decide)).trans ((hr1 .x26 (by decide)).trans
          (hoth .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))
  · exact (hr9 .x27).trans ((hr8 .x27 (by decide)).trans ((hr7 .x27 (by decide)).trans ((hr6 .x27 (by decide)).trans
      ((hr5 .x27 (by decide)).trans ((hr4 .x27 (by decide)).trans ((hr3 .x27 (by decide)).trans
        ((hr2 .x27 (by decide)).trans ((hr1 .x27 (by decide)).trans
          (hoth .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))))))))))

private theorem intLog2BinSqSpec_le_64L {s : State} {ptr L : Nat}
    (hpos : 0 < getU s ptr L) : intLog2BinSqSpec (getU s ptr L) ≤ 64 * L * 2 ^ 24 := by
  have hlt1 := intLog2BinSqSpec_lt hpos
  have hlt2 := getU_lt s ptr L
  have hlog_lt : Nat.log 2 (getU s ptr L) < 64 * L := by
    by_contra hge
    have h1 := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (Nat.le_of_not_lt hge)
    have h2 := Nat.pow_log_le_self 2 (by omega : getU s ptr L ≠ 0)
    omega
  have h3 : (Nat.log 2 (getU s ptr L) + 1) * 2 ^ 24 ≤ 64 * L * 2 ^ 24 :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- **Master Relocatable RV64IM Theorem for `dualSelectSuffixCode` (114 instructions):**
Computes `logs[i] = intLog2BinSqSpec (D[i])` for all `i < t`, selects the largest maximizer `s₀`,
and returns `x10 = s₀`, `x11 = k = t - s₀` in `≤ 40 + t * (716 + 7 * L)` cycles, modifying ONLY
`logBuf` and `regSave` while preserving `IsCalleeSaved`. -/
theorem dualSelectSuffix_spec {regions : MemoryRegions} {image : Image}
    {base D_ptr L t logBuf regSave ret : Nat} {s : State}
    (hslice : SliceAt image base dualSelectSuffixCode)
    (hD : BufOk regions image D_ptr (t * L) false)
    (hlog : BufOk regions image logBuf t true)
    (hsave : BufOk regions image regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (htpos : 0 < t) (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hprod_lt : t * t * (64 * L * 2 ^ 24) < 2 ^ 64)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hbase : 0x1000 + 4 * (base + 28) < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave) :
    let logs : Nat → Nat := fun i => if i < t then intLog2BinSqSpec (getU s (D_ptr + 8 * L * i) L) else 0
    ∃ (s' : State) (s₀ : Nat),
      GuardedRunsLe regions image s s' (40 + t * (664 + 7 * L)) (40 + t * (716 + 7 * L)) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      s₀ < t ∧
      s'.getReg .x10 = BitVec.ofNat 64 s₀ ∧
      s'.getReg .x11 = BitVec.ofNat 64 (t - s₀) ∧
      (∀ u ∈ Finset.range t, suffixScale (logQuantDiag (t := t) logs) u ≤
        suffixScale (logQuantDiag (t := t) logs) s₀) ∧
      (∀ u, s₀ < u → u < t → suffixScale (logQuantDiag (t := t) logs) u <
        suffixScale (logQuantDiag (t := t) logs) s₀) := by
  intro logs
  have hsl0123 : SliceAt image base (((logTablePrologueCode 37 ++ dualSelectSuffixBody) ++ logTableEpilogueCode) ++ intLog2BinSqCode) :=
    hslice.left
  have hslS : SliceAt image (base + 89) suffixSelectFromLogsCode := by
    have h := hslice.right
    rw [List.length_append, List.length_append, List.length_append,
        logPrologue_len, dualSelectSuffixBody_len, logEpilogue_len, intLog2_len] at h
    exact h
  have hsl012 : SliceAt image base ((logTablePrologueCode 37 ++ dualSelectSuffixBody) ++ logTableEpilogueCode) := hsl0123.left
  have hslL : SliceAt image (base + 37) intLog2BinSqCode := by
    have h := hsl0123.right
    rw [List.length_append, List.length_append, logPrologue_len, dualSelectSuffixBody_len, logEpilogue_len] at h
    exact h
  have hsl01 : SliceAt image base (logTablePrologueCode 37 ++ dualSelectSuffixBody) := hsl012.left
  have hslE : SliceAt image (base + 28) logTableEpilogueCode := by
    have h := hsl012.right
    rw [List.length_append, logPrologue_len, dualSelectSuffixBody_len] at h
    exact h
  have hslP : SliceAt image base (logTablePrologueCode 37) := hsl01.left
  have hslB : SliceAt image (base + 25) dualSelectSuffixBody := by
    have h := hsl01.right; rw [logPrologue_len] at h; exact h
  obtain ⟨s1, r1, hpc1, hmem1, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hoth1, hx8_1, hx19_1, hx20_1, hlogs1⟩ :=
    logTablePrologue_spec hslP hslL (by decide) (by decide) (by omega)
      hD hlog hsave hdisj_DL hdisj_DS hdisj_LS hL ht hDpos hpc hx10 hx11 hx12 hx13 hx14
  have hpc1' : s1.pc = pcAt (base + 25 + 0) := hpc1
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 0) (by decide) hpc1') hpc1' (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 1) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslB (k := 2) (by decide) hpc3) hpc3
      (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
  have hB4 : ∀ i, i < t → (rdW s4 (logBuf + 8 * i)).toNat ≤ 64 * L * 2 ^ 24 := fun i hi => by
    rw [show rdW s4 (logBuf + 8 * i) = rdW s1 (logBuf + 8 * i) by unfold rdW MachineState.getMem; rw [hm4_1],
        hlogs1 i hi, bv64_toNat_eq]
    · exact intLog2BinSqSpec_le_64L (hDpos i hi)
    · have hle := intLog2BinSqSpec_le_64L (hDpos i hi)
      have h1 : 64 * L * 2 ^ 24 ≤ t * t * (64 * L * 2 ^ 24) :=
        Nat.le_mul_of_pos_left _ (Nat.mul_pos htpos htpos)
      omega
  obtain ⟨s5, s₀, r5, hpc5, hm5, hcs5, hs0_lt, hx10_5, hx11_5, hmax5, hstr5⟩ :=
    suffixSelectFromLogs_spec (ret := base + 28) hslS hlog.toRead htpos (by omega) hB4 hprod_lt hbase hpc4
      (by rw [hx1_4, show base + 25 + 0 + 1 + 1 + 1 = base + 28 by omega])
      ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans (hx10_2.trans hx20_1)))
      ((hr4 .x11 (by decide)).trans (hx11_3.trans ((hr2 .x19 (by decide)).trans hx19_1)))
  have hm5_1 : s5.mem = s1.mem := hm5.trans hm4_1
  have hcs_s5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s1.getReg r := fun r hr hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hcs5 r hr).trans ((hr4 r hne1).trans ((hr3 r hne.2).trans (hr2 r hne.1)))
  obtain ⟨s6, r6, hpc6, hm6, hcs6, hx10_6, hx11_6, _⟩ :=
    logTableEpilogue_spec hslE hsave.toRead hret hpc5 ((hcs_s5 .x8 (by decide) (by decide)).trans hx8_1)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs0) hra
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs1)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs2)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs3)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs4)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs5)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs6)
      (by unfold rdW MachineState.getMem; rw [hm5_1]; exact hs7)
      (fun r hr h1 h8 h9 h18 h19 h20 h21 h22 =>
        (hcs_s5 r hr h1).trans (hoth1 r hr h1 h8 h9 h18 h19 h20 h21 h22))
  have hdiag_eq : logQuantDiag (t := t) (fun i => (rdW s4 (logBuf + 8 * i)).toNat) = logQuantDiag (t := t) logs := by
    funext i; unfold logQuantDiag logs
    simp only [i.isLt, ↓reduceIte]
    rw [show rdW s4 (logBuf + 8 * i.val) = rdW s1 (logBuf + 8 * i.val) by
          unfold rdW MachineState.getMem; rw [hm4_1],
        hlogs1 i.val i.isLt, bv64_toNat_eq]
    have hle := intLog2BinSqSpec_le_64L (hDpos i.val i.isLt)
    have h1 : 64 * L * 2 ^ 24 ≤ t * t * (64 * L * 2 ^ 24) := Nat.le_mul_of_pos_left _ (Nat.mul_pos htpos htpos)
    omega
  rw [hdiag_eq] at hmax5 hstr5
  have hrun := ((r1.thenDo (GuardedRunsLe.of_exact ((r2.thenDo r3).thenDo r4))).thenDo r5).thenDo r6
  have hcyc_lo : 16 + t * (650 + 7 * L) + 3 + (12 + 14 * (t - 1)) + 9 ≤ 40 + t * (664 + 7 * L) := by
    have : t * (650 + 7 * L) + 14 * t = t * (664 + 7 * L) := by ring
    omega
  have hcyc_hi : 16 + t * (700 + 7 * L) + 3 + (12 + 16 * (t - 1)) + 9 ≤ 40 + t * (716 + 7 * L) := by
    have : t * (700 + 7 * L) + 16 * t = t * (716 + 7 * L) := by ring
    omega
  refine ⟨s6, s₀, hrun.mono (by omega) (by omega), hpc6,
    hmem1.trans (MemOnlyIn2.of_mem_eq (hm6.trans hm5_1) _ _ _ _),
    hcs6, hs0_lt, hx10_6.trans hx10_5, hx11_6.trans hx11_5, hmax5, hstr5⟩

private theorem modeC_flag_step {regions : MemoryRegions} {image : Image}
    {base k_pref s₀ t : Nat} {s13 : State}
    (hslB : SliceAt image (base + 25) modeCSelectBody)
    (ht : t < 2 ^ 20) (hkpt : k_pref ≤ t) (hs0_lt : s₀ < t)
    (hpc13 : s13.pc = pcAt (base + 25 + 10))
    (hx10_13 : s13.getReg .x10 = BitVec.ofNat 64 k_pref)
    (hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 s₀)
    (hx12_13 : s13.getReg .x12 = BitVec.ofNat 64 0)
    (hx19_13 : s13.getReg .x19 = BitVec.ofNat 64 t) :
    ∃ s14, GuardedRunsLe regions image s13 s14 3 3 ∧ s14.pc = pcAt (base + 38) ∧
      s14.mem = s13.mem ∧
      (∀ r, r ≠ .x12 → s14.getReg r = s13.getReg r) ∧
      s14.getReg .x12 = BitVec.ofNat 64 (if k_pref = t ∧ s₀ = 0 then 1 else 0) := by
  by_cases hkt : k_pref = t
  · have heq1 : s13.getReg .x10 = s13.getReg .x19 := by rw [hx10_13, hx19_13, hkt]
    obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice hslB (k := 10) (by decide) hpc13) hpc13 heq1
    by_cases hs0z : s₀ = 0
    · have heq2 : u1.getReg .x11 = u1.getReg .x0 := by rw [hru1 .x11, hx11_13, hs0z, getReg_x0]
      obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hslB (k := 11) (by decide) hpcu1) hpcu1 heq2
      obtain ⟨u3, ru3, hpcu3, hmu3, hx12_u3, hru3⟩ :=
        step_li12_ex (regions := regions) (fetch_of_slice hslB (k := 12) (by decide) hpcu2) hpcu2 (by decide)
      rw [sext12_one] at hx12_u3
      exact ⟨u3, (GuardedRunsLe.of_exact ((ru1.thenDo ru2).thenDo ru3)).mono (by omega) (by omega),
        by rw [hpcu3], hmu3.trans (hmu2.trans hmu1),
        fun r hr => (hru3 r hr).trans ((hru2 r).trans (hru1 r)),
        by simp only [hkt, hs0z, and_self, ↓reduceIte]; exact hx12_u3⟩
    · have hne2 : u1.getReg .x11 ≠ u1.getReg .x0 := by
        rw [hru1 .x11, hx11_13, getReg_x0]; intro h
        have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), show (0#64).toNat = 0 from rfl] at this; exact hs0z this
      obtain ⟨u2, ru2, hpcu2, hmu2, hru2⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hslB (k := 11) (by decide) hpcu1) hpcu1 hne2
          (pcAt_br base (by omega) (by decide) (by decide))
      exact ⟨u2, (GuardedRunsLe.of_exact (ru1.thenDo ru2)).mono (by omega) (by omega),
        hpcu2, hmu2.trans hmu1, fun r _ => (hru2 r).trans (hru1 r),
        by simp only [hs0z, and_false, ↓reduceIte]; exact (hru2 .x12).trans ((hru1 .x12).trans hx12_13)⟩
  · have hne1 : s13.getReg .x10 ≠ s13.getReg .x19 := by
      rw [hx10_13, hx19_13]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; exact hkt this
    obtain ⟨u1, ru1, hpcu1, hmu1, hru1⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice hslB (k := 10) (by decide) hpc13) hpc13 hne1
        (pcAt_br base (by omega) (by decide) (by decide))
    exact ⟨u1, (GuardedRunsLe.of_exact ru1).mono (by omega) (by omega),
      hpcu1, hmu1, fun r _ => hru1 r,
      by simp only [hkt, false_and, ↓reduceIte]; exact (hru1 .x12).trans hx12_13⟩

/-- **Master Relocatable RV64IM Theorem for `modeCSelectCode` (142 instructions):**
Runs both `prefixSelectFromLogs` and `suffixSelectFromLogs` on the `intLog2BinSqSpec` log table,
returning `x10 = k_pref`, `x11 = s₀`, `x12 = (if k_pref = t ∧ s₀ = 0 then 1 else 0)`, and
directly proves the **exact Mode C Self-Dual Trichotomy** `(k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀`! -/
theorem modeCSelect_spec {regions : MemoryRegions} {image : Image}
    {base D_ptr L t logBuf regSave ret : Nat} {s : State}
    (hslice : SliceAt image base modeCSelectCode)
    (hD : BufOk regions image D_ptr (t * L) false)
    (hlog : BufOk regions image logBuf t true)
    (hsave : BufOk regions image regSave 8 true)
    (hdisj_DL : D_ptr + 8 * (t * L) ≤ logBuf ∨ logBuf + 8 * t ≤ D_ptr)
    (hdisj_DS : D_ptr + 8 * (t * L) ≤ regSave ∨ regSave + 64 ≤ D_ptr)
    (hdisj_LS : logBuf + 8 * t ≤ regSave ∨ regSave + 64 ≤ logBuf)
    (htpos : 0 < t) (hL : L < 2 ^ 28) (ht : t < 2 ^ 20)
    (hprod_lt : t * t * (64 * L * 2 ^ 24) < 2 ^ 64)
    (hDpos : ∀ i, i < t → 0 < getU s (D_ptr + 8 * L * i) L)
    (hret : 0x1000 + 4 * ret < 2 ^ 64) (hbase : 0x1000 + 4 * (base + 32) < 2 ^ 64)
    (hpc : s.pc = pcAt base) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 D_ptr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 L)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 t)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 logBuf)
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 regSave) :
    let logs : Nat → Nat := fun i => if i < t then intLog2BinSqSpec (getU s (D_ptr + 8 * L * i) L) else 0
    ∃ (s' : State) (k_pref s₀ : Nat),
      GuardedRunsLe regions image s s' (57 + t * (676 + 7 * L)) (57 + t * (730 + 7 * L)) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn2 s s' logBuf (logBuf + 8 * t) regSave (regSave + 64) ∧
      (∀ r, IsCalleeSaved r → s'.getReg r = s.getReg r) ∧
      1 ≤ k_pref ∧ k_pref ≤ t ∧ s₀ < t ∧
      s'.getReg .x10 = BitVec.ofNat 64 k_pref ∧
      s'.getReg .x11 = BitVec.ofNat 64 s₀ ∧
      s'.getReg .x12 = BitVec.ofNat 64 (if k_pref = t ∧ s₀ = 0 then 1 else 0) ∧
      ((k_pref = t ∧ s₀ = 0) ∨ k_pref ≤ s₀) ∧
      (∀ j ∈ Finset.Icc 1 t, prefixScale (logQuantDiag (t := t) logs) k_pref ≤
        prefixScale (logQuantDiag (t := t) logs) j) ∧
      (∀ u ∈ Finset.range t, suffixScale (logQuantDiag (t := t) logs) u ≤
        suffixScale (logQuantDiag (t := t) logs) s₀) := by
  intro logs
  have hsl01234 := hslice.left
  have hslSu : SliceAt image (base + 117) suffixSelectFromLogsCode := by
    have h := hslice.right
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
        logPrologue_len, modeCSelectBody_len, logEpilogue_len, intLog2_len, prefixSelect_len] at h
    exact h
  have hsl0123 := hsl01234.left
  have hslPr : SliceAt image (base + 99) prefixSelectFromLogsCode := by
    have h := hsl01234.right
    rw [List.length_append, List.length_append, List.length_append,
        logPrologue_len, modeCSelectBody_len, logEpilogue_len, intLog2_len] at h
    exact h
  have hsl012 := hsl0123.left
  have hslL : SliceAt image (base + 47) intLog2BinSqCode := by
    have h := hsl0123.right
    rw [List.length_append, List.length_append, logPrologue_len, modeCSelectBody_len, logEpilogue_len] at h
    exact h
  have hsl01 := hsl012.left
  have hslE : SliceAt image (base + 38) logTableEpilogueCode := by
    have h := hsl012.right
    rw [List.length_append, logPrologue_len, modeCSelectBody_len] at h
    exact h
  have hslP : SliceAt image base (logTablePrologueCode 47) := hsl01.left
  have hslB : SliceAt image (base + 25) modeCSelectBody := by
    have h := hsl01.right; rw [logPrologue_len] at h; exact h
  obtain ⟨s1, r1, hpc1, hmem1, hs0, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hoth1, hx8_1, hx19_1, hx20_1, hlogs1⟩ :=
    logTablePrologue_spec hslP hslL (by decide) (by decide) (by omega)
      hD hlog hsave hdisj_DL hdisj_DS hdisj_LS hL ht hDpos hpc hx10 hx11 hx12 hx13 hx14
  -- Call prefixSelectFromLogs
  have hpc1' : s1.pc = pcAt (base + 25 + 0) := hpc1
  obtain ⟨s2, r2, hpc2, hm2, hx10_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 0) (by decide) hpc1') hpc1' (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 1) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx1_4, hr4⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslB (k := 2) (by decide) hpc3) hpc3
      (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm4_1 : s4.mem = s1.mem := hm4.trans (hm3.trans hm2)
  have hB4 : ∀ i, i < t → (rdW s4 (logBuf + 8 * i)).toNat ≤ 64 * L * 2 ^ 24 := fun i hi => by
    rw [show rdW s4 (logBuf + 8 * i) = rdW s1 (logBuf + 8 * i) by unfold rdW MachineState.getMem; rw [hm4_1],
        hlogs1 i hi, bv64_toNat_eq]
    · exact intLog2BinSqSpec_le_64L (hDpos i hi)
    · have hle := intLog2BinSqSpec_le_64L (hDpos i hi)
      have h1 : 64 * L * 2 ^ 24 ≤ t * t * (64 * L * 2 ^ 24) := Nat.le_mul_of_pos_left _ (Nat.mul_pos htpos htpos)
      omega
  obtain ⟨s5, k_pref, r5, hpc5, hm5, hcs5, hkp1, hkpt, hx10_5, hmin5, hminS5⟩ :=
    prefixSelectFromLogs_spec (ret := base + 28) hslPr hlog.toRead htpos (by omega) hB4 hprod_lt (by omega) hpc4
      (by rw [hx1_4, show base + 25 + 0 + 1 + 1 + 1 = base + 28 by omega])
      ((hr4 .x10 (by decide)).trans ((hr3 .x10 (by decide)).trans (hx10_2.trans hx20_1)))
      ((hr4 .x11 (by decide)).trans (hx11_3.trans ((hr2 .x19 (by decide)).trans hx19_1)))
  have hcs_s5 : ∀ r, IsCalleeSaved r → r ≠ .x1 → s5.getReg r = s1.getReg r := fun r hr hne1 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hcs5 r hr).trans ((hr4 r hne1).trans ((hr3 r hne.2).trans (hr2 r hne.1)))
  -- Save k_pref in x21 and call suffixSelectFromLogs
  have hpc5' : s5.pc = pcAt (base + 25 + 3) := by rw [hpc5]
  obtain ⟨s6, r6, hpc6, hm6, hx21_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 3) (by decide) hpc5') hpc5' (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx10_7, hr7⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 4) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx11_8, hr8⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 5) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx1_9, hr9⟩ :=
    step_jal_ex (regions := regions) (fetch_of_slice hslB (k := 6) (by decide) hpc8) hpc8
      (pcAt_jl base (by omega) (by decide) (by decide)) (by decide)
  have hm9_4 : s9.mem = s4.mem := hm9.trans (hm8.trans (hm7.trans (hm6.trans hm5)))
  have hB9 : ∀ i, i < t → (rdW s9 (logBuf + 8 * i)).toNat ≤ 64 * L * 2 ^ 24 := fun i hi => by
    rw [show rdW s9 (logBuf + 8 * i) = rdW s4 (logBuf + 8 * i) by unfold rdW MachineState.getMem; rw [hm9_4]]
    exact hB4 i hi
  obtain ⟨s10, s₀, r10, hpc10, hm10, hcs10, hs0_lt, hx10_10, _, hmax10, hmaxS10⟩ :=
    suffixSelectFromLogs_spec (ret := base + 32) hslSu hlog.toRead htpos (by omega) hB9 hprod_lt hbase hpc9
      (by rw [hx1_9, show base + 25 + 3 + 1 + 1 + 1 + 1 = base + 32 by omega])
      ((hr9 .x10 (by decide)).trans ((hr8 .x10 (by decide)).trans
        (hx10_7.trans ((hr6 .x20 (by decide)).trans ((hcs_s5 .x20 (by decide) (by decide)).trans hx20_1)))))
      ((hr9 .x11 (by decide)).trans (hx11_8.trans ((hr7 .x19 (by decide)).trans
        ((hr6 .x19 (by decide)).trans ((hcs_s5 .x19 (by decide) (by decide)).trans hx19_1)))))
  have hcs_s10 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → s10.getReg r = s1.getReg r := fun r hr h1 h21 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hcs10 r hr).trans ((hr9 r h1).trans ((hr8 r hne.2).trans
      ((hr7 r hne.1).trans ((hr6 r h21).trans (hcs_s5 r hr h1)))))
  have hx21_10 : s10.getReg .x21 = BitVec.ofNat 64 k_pref :=
    (hcs10 .x21 (by decide)).trans ((hr9 .x21 (by decide)).trans ((hr8 .x21 (by decide)).trans
      ((hr7 .x21 (by decide)).trans (hx21_6.trans hx10_5))))
  -- Compute fullFlag = (k_pref == t && s₀ == 0) in x12, move a0 = k_pref, a1 = s₀
  have hpc10' : s10.pc = pcAt (base + 25 + 7) := by rw [hpc10]
  obtain ⟨s11, r11, hpc11, hm11, hx11_11, hr11⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 7) (by decide) hpc10') hpc10' (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx10_12, hr12⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslB (k := 8) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx12_13, hr13⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslB (k := 9) (by decide) hpc12) hpc12 (by decide)
  rw [sext12_zero] at hx12_13
  have hx10_13 : s13.getReg .x10 = BitVec.ofNat 64 k_pref :=
    (hr13 .x10 (by decide)).trans (hx10_12.trans ((hr11 .x21 (by decide)).trans hx21_10))
  have hx11_13 : s13.getReg .x11 = BitVec.ofNat 64 s₀ :=
    (hr13 .x11 (by decide)).trans ((hr12 .x11 (by decide)).trans (hx11_11.trans hx10_10))
  have hx19_13 : s13.getReg .x19 = BitVec.ofNat 64 t :=
    (hr13 .x19 (by decide)).trans ((hr12 .x19 (by decide)).trans ((hr11 .x19 (by decide)).trans
      ((hcs_s10 .x19 (by decide) (by decide) (by decide)).trans hx19_1)))
  obtain ⟨s14, r14, hpc14, hm14, hr14, hx12_14⟩ :=
    modeC_flag_step hslB ht hkpt hs0_lt hpc13 hx10_13 hx11_13 hx12_13 hx19_13
  have hm14_1 : s14.mem = s1.mem := hm14.trans (hm13.trans (hm12.trans (hm11.trans (hm10.trans (hm9_4.trans hm4_1)))))
  have hcs_s14 : ∀ r, IsCalleeSaved r → r ≠ .x1 → r ≠ .x21 → s14.getReg r = s1.getReg r := fun r hr h1 h21 => by
    have hne : r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hr14 r hne.2.2).trans ((hr13 r hne.2.2).trans ((hr12 r hne.1).trans ((hr11 r hne.2.1).trans (hcs_s10 r hr h1 h21))))
  obtain ⟨s15, r15, hpc15, hm15, hcs15, hx10_15, hx11_15, hx12_15⟩ :=
    logTableEpilogue_spec hslE hsave.toRead hret hpc14 ((hcs_s14 .x8 (by decide) (by decide) (by decide)).trans hx8_1)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs0) hra
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs1)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs2)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs3)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs4)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs5)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs6)
      (by unfold rdW MachineState.getMem; rw [hm14_1]; exact hs7)
      (fun r hr h1 h8 h9 h18 h19 h20 h21 h22 =>
        (hcs_s14 r hr h1 h21).trans (hoth1 r hr h1 h8 h9 h18 h19 h20 h21 h22))
  have hdiag4 : logQuantDiag (t := t) (fun i => (rdW s4 (logBuf + 8 * i)).toNat) = logQuantDiag (t := t) logs := by
    funext i; unfold logQuantDiag logs
    simp only [i.isLt, ↓reduceIte]
    rw [show rdW s4 (logBuf + 8 * i.val) = rdW s1 (logBuf + 8 * i.val) by
          unfold rdW MachineState.getMem; rw [hm4_1],
        hlogs1 i.val i.isLt, bv64_toNat_eq]
    have hle := intLog2BinSqSpec_le_64L (hDpos i.val i.isLt)
    have h1 : 64 * L * 2 ^ 24 ≤ t * t * (64 * L * 2 ^ 24) := Nat.le_mul_of_pos_left _ (Nat.mul_pos htpos htpos)
    omega
  have hdiag9 : logQuantDiag (t := t) (fun i => (rdW s9 (logBuf + 8 * i)).toNat) = logQuantDiag (t := t) logs := by
    rw [← hdiag4]; funext i; unfold logQuantDiag rdW MachineState.getMem; rw [hm9_4]
  rw [hdiag4] at hmin5 hminS5
  rw [hdiag9] at hmax10 hmaxS10
  have htri := modeC_rv64_trichotomy htpos logs hkp1 hkpt hs0_lt hmin5 hminS5 hmax10 hmaxS10
  have hrun := ((((((r1.thenDo (GuardedRunsLe.of_exact ((r2.thenDo r3).thenDo r4))).thenDo r5).thenDo
    (GuardedRunsLe.of_exact (((r6.thenDo r7).thenDo r8).thenDo r9))).thenDo r10).thenDo
    (GuardedRunsLe.of_exact ((r11.thenDo r12).thenDo r13))).thenDo r14).thenDo r15
  have hcyc_lo : 16 + t * (650 + 7 * L) + 3 + (7 + 12 * (t - 1)) + 4 + (12 + 14 * (t - 1)) + 3 + 3 + 9 ≤
      57 + t * (676 + 7 * L) := by
    have : t * (650 + 7 * L) + 26 * t = t * (676 + 7 * L) := by ring
    omega
  have hcyc_hi : 16 + t * (700 + 7 * L) + 3 + (7 + 14 * (t - 1)) + 4 + (12 + 16 * (t - 1)) + 3 + 3 + 9 ≤
      57 + t * (730 + 7 * L) := by
    have : t * (700 + 7 * L) + 30 * t = t * (730 + 7 * L) := by ring
    omega
  refine ⟨s15, k_pref, s₀, hrun.mono (by omega) (by omega), hpc15,
    hmem1.trans (MemOnlyIn2.of_mem_eq (hm15.trans hm14_1) _ _ _ _),
    hcs15, hkp1, hkpt, hs0_lt,
    hx10_15.trans ((hr14 .x10 (by decide)).trans hx10_13),
    hx11_15.trans ((hr14 .x11 (by decide)).trans hx11_13),
    hx12_15.trans hx12_14, htri, hmin5, hmax10⟩

end Compressor.Dual
