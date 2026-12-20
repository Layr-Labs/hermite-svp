import InputLayout
import RiscvArtifact
import RiscvCandidate.Execution
import Submission.FirstColumn

namespace HermiteSVP.DispatchCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 RiscvChallenge

abbrev image : Image := RiscvArtifact.image
private abbrev word := BitVec.ofNat 64

/-- A block runs for `steps` ordinary instructions and charges `cycles` cycles. -/
def GuardedRuns (regions : MemoryRegions) (start finish : State) (steps cycles : Nat) : Prop :=
  ∀ fuel, execute image (steps + fuel) start (some regions) =
    (execute image fuel finish (some regions)).charge cycles

theorem GuardedRuns.zero (regions : MemoryRegions) (s : State) : GuardedRuns regions s s 0 0 := by
  intro fuel; simp [charge_zero]

theorem GuardedRuns.thenDo {regions : MemoryRegions} {s m t : State} {s1 c1 s2 c2 : Nat}
    (h1 : GuardedRuns regions s m s1 c1) (h2 : GuardedRuns regions m t s2 c2) :
    GuardedRuns regions s t (s1 + s2) (c1 + c2) := by
  intro fuel; rw [Nat.add_assoc, h1, h2, charge_add]

private theorem execute_allowed_step (regions : MemoryRegions) (instruction : Instruction)
    (state next : State) (fuel : Nat)
    (fetched : fetch image state = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image state instruction = true)
    (stepped : ordinaryStep state instruction = some next) :
    execute image (fuel + 1) state (some regions) =
      (execute image fuel next (some regions)).charge (instructionCycles instruction) := by
  cases instruction with
  | base instruction => cases instruction <;> simp_all [execute, ordinaryStep]
  | word op rd rs1 rs2 => simp only [execute, fetched, stepped]
  | sraiw rd rs shift => simp only [execute, fetched, stepped]

theorem GuardedRuns.ordinary {regions : MemoryRegions} {instruction : Instruction} {s next : State}
    (fetched : fetch image s = some instruction)
    (allowed : instructionMemoryAllowed (some regions) image s instruction = true)
    (stepped : ordinaryStep s instruction = some next) :
    GuardedRuns regions s next 1 (instructionCycles instruction) := by
  intro fuel
  rw [Nat.add_comm 1 fuel]
  exact execute_allowed_step regions instruction s next fuel fetched allowed stepped

theorem GuardedRuns.halt_success {regions : MemoryRegions} {s finish : State} {steps cycles : Nat}
    (run : GuardedRuns regions s finish steps cycles)
    (fetched : fetch image finish = some (.base .ECALL))
    (halt : finish.getReg .x5 = 1) (status : finish.getReg .x10 = 0) (extra : Nat) :
    execute image (steps + (extra + 1)) s (some regions) =
      { exit := .success, state := finish, cycles := cycles + 1 } := by
  rw [run]
  simp [execute, fetched, halt, status]
  rfl

private def source (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * row)
private def destination (k row : Nat) : Nat := DIMENSION_INPUT_BASE + 8 * (1 + k * k) + 8 * row

private theorem inputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp8 : p ≤ 8) : inputLimbs p = 1 := by
  interval_cases p <;> decide

private theorem outputLimbs_eq_one {p : Nat} (hp0 : 0 < p) (hp8 : p ≤ 8) :
    outputLimbs p gammaNum gammaDen = 1 := by
  interval_cases p <;> decide

private theorem address_bounds {k i j : Nat} (hk : k ≤ 8) (hi : i < k) (hj : j < k) :
    source k i + 8 ≤ destination k j ∧ destination k j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < k by omega)
  have hsq := Nat.mul_le_mul hk hk
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES) (align : address % 8 = 0) :
    accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {k i j : Nat} (hk : k ≤ 8) (hi : i < k) (hj : j < k) :
    word (source k i) ≠ word (destination k j) := by
  obtain ⟨hsep, h64⟩ := address_bounds hk hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private structure CopyAccess (k : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < k, regions.permits image (word (source k i)).toNat 8 false = true
  store : ∀ i < k, regions.permits image (word (destination k i)).toNat 8 true = true

private theorem mkCopyAccess {p k : Nat} (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (S : Nat) :
    CopyAccess k (dimensionRegions p k image S gammaNum gammaDen) := by
  have iw := inputLimbs_eq_one (by omega) hp
  have ow := outputLimbs_eq_one (by omega) hp
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p k) (source k i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi hk0
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination k i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p k, outputBytes p k gammaNum gammaDen)
        (destination k i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem initial_firstColumn {p k : Nat} (basis : Basis k)
    (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8) (S : Nat) (i : Fin k) :
    (riscvDimensionInitial p image basis S gammaNum gammaDen).getMem (word (source k i.val)) =
      BitVec.ofInt 64 (basis i ⟨0, hk0⟩) := by
  have iw := inputLimbs_eq_one (by omega) hp
  have limb := dimensionInitial_limb (by omega : p ≤ 1024) hkp image basis S gammaNum gammaDen i
    ⟨0, hk0⟩ 0 (by omega)
  simpa only [iw, Nat.add_zero, Nat.mul_one, Nat.add_comm 1, signedLimb, source] using limb

/-- State invariant during the straight-line row-copying phase for a fixed dimension `k`. -/
private structure CopyState (k : Nat) (pcIdx : Nat) (input : Fin k → Word) (copied : Fin k → Prop)
    (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * pcIdx)
  a0 : s.getReg .x10 = 0#64
  a1 : s.getReg .x11 = word (destination k 0)
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i
  outputs : ∀ i : Fin k, copied i → s.getMem (word (destination k i.val)) = input i

/-- Execute one `ld t1, srcOff(a1); sd t1, dstOff(a1)` pair copying row `row`. -/
private theorem copy_pair {k pcIdx : Nat} {row : Fin k} {srcOff dstOff : BitVec 12}
    {input : Fin k → Word} {copied : Fin k → Prop} {s : State} {regions : MemoryRegions}
    (access : CopyAccess k regions) (hk8 : k ≤ 8)
    (hsrcOff : word (destination k 0) + signExtend12 srcOff = word (source k row.val))
    (hdstOff : word (destination k 0) + signExtend12 dstOff = word (destination k row.val))
    (hld : (image.code[pcIdx]?).bind decodeInstruction = some (.base (.LD .x6 .x11 srcOff)))
    (hsd : (image.code[pcIdx + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x6 dstOff)))
    (hbound : pcIdx + 1 < 2 ^ 40)
    (st : CopyState k pcIdx input copied s) :
    ∃ next, GuardedRuns regions s next 2 2 ∧
      CopyState k (pcIdx + 2) input (fun i => i = row ∨ copied i) next := by
  let s1 := execInstrBr s (.LD .x6 .x11 srcOff)
  let s2 := execInstrBr s1 (.SD .x11 .x6 dstOff)
  have hpc1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4#64 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have hpc2 : s2.pc = word (4096 + 4 * (pcIdx + 2)) := by
    change s1.pc + 4#64 = _
    rw [hpc1]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have hsrcAddr : s.getReg .x11 + signExtend12 srcOff = word (source k row.val) := by
    rw [st.a1, hsrcOff]
  have hdstAddrS : s.getReg .x11 + signExtend12 dstOff = word (destination k row.val) := by
    rw [st.a1, hdstOff]
  have hdstAddr : s1.getReg .x11 + signExtend12 dstOff = word (destination k row.val) :=
    hdstAddrS
  obtain ⟨hsep, hmem⟩ := address_bounds hk8 row.isLt row.isLt
  have hldValid : accessValid (s.getReg .x11 + signExtend12 srcOff) 8 = true := by
    rw [hsrcAddr]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have hsdValid : accessValid (s1.getReg .x11 + signExtend12 dstOff) 8 = true := by
    rw [hdstAddr]; apply access_word hmem; unfold destination DIMENSION_INPUT_BASE; omega
  have r1 : GuardedRuns regions s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s pcIdx (.base (.LD .x6 .x11 srcOff)) (by omega) st.pc hld)
    · change regions.permits image (s.getReg .x11 + signExtend12 srcOff).toNat 8 false = true
      rw [hsrcAddr]; exact access.load row.val row.isLt
    change (if accessValid (s.getReg .x11 + signExtend12 srcOff) 8 then some s1 else none) = _
    rw [hldValid]; rfl
  have r2 : GuardedRuns regions s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 (pcIdx + 1) (.base (.SD .x11 .x6 dstOff)) (by omega) hpc1 hsd)
    · change regions.permits image (s1.getReg .x11 + signExtend12 dstOff).toNat 8 true = true
      rw [hdstAddr]; exact access.store row.val row.isLt
    change (if accessValid (s1.getReg .x11 + signExtend12 dstOff) 8 then some s2 else none) = _
    rw [hsdValid]; rfl
  refine ⟨s2, r1.thenDo r2, ⟨hpc2, st.a0, st.a1, ?_, ?_⟩⟩
  · intro i
    have hmem2 : s2.getMem (word (source k i.val)) =
        if word (source k i.val) = word (destination k row.val) then input row
        else s.getMem (word (source k i.val)) := by
      change (s.setMem (s.getReg .x11 + signExtend12 dstOff)
        (s.getMem (s.getReg .x11 + signExtend12 srcOff))).getMem _ = _
      rw [readMem_writeMem, hdstAddrS, hsrcAddr, st.inputs row]
    rw [hmem2, if_neg (read_write_separate hk8 i.isLt row.isLt), st.inputs i]
  · intro i hi
    have hmem2 : s2.getMem (word (destination k i.val)) =
        if word (destination k i.val) = word (destination k row.val) then input row
        else s.getMem (word (destination k i.val)) := by
      change (s.setMem (s.getReg .x11 + signExtend12 dstOff)
        (s.getMem (s.getReg .x11 + signExtend12 srcOff))).getMem _ = _
      rw [readMem_writeMem, hdstAddrS, hsrcAddr, st.inputs row]
    rcases hi with rfl | hprev
    · rw [hmem2, if_pos rfl]
    · by_cases heq : i = row
      · subst heq; rw [hmem2, if_pos rfl]
      · have hmemI := (address_bounds hk8 row.isLt i.isLt).2
        unfold MEMORY_BYTES at hmem hmemI
        have hne : word (destination k i.val) ≠ word (destination k row.val) :=
          encoded_ne (by omega) (by omega) (by unfold destination; intro h; exact heq (Fin.ext (by omega)))
        rw [hmem2, if_neg hne, st.outputs i hprev]

/-- Execute `addi t0, x0, 1; ecall` at `pcIdx`, returning a successful halt with 2 cycles. -/
private theorem finish_epilogue {k pcIdx steps cycles fuel : Nat}
    {input : Fin k → Word} {copied : Fin k → Prop} {s0 s : State} {regions : MemoryRegions}
    (hrun : GuardedRuns regions s0 s steps cycles)
    (haddi : (image.code[pcIdx]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)))
    (hecall : (image.code[pcIdx + 1]?).bind decodeInstruction = some (.base .ECALL))
    (hbound : pcIdx + 1 < 2 ^ 40)
    (hall : ∀ i : Fin k, copied i)
    (hfuel : steps + 2 ≤ fuel)
    (st : CopyState k pcIdx input copied s) :
    let res := execute image fuel s0 (some regions)
    res.exit = .success ∧
      (∀ i : Fin k, res.state.getMem (word (destination k i.val)) = input i) ∧
      res.cycles = cycles + 2 := by
  let s1 := execInstrBr s (.ADDI .x5 .x0 1)
  have hpc1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4#64 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have r1 : GuardedRuns regions s s1 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s pcIdx (.base (.ADDI .x5 .x0 1)) (by omega) st.pc haddi) rfl rfl
  have rtotal := hrun.thenDo r1
  have halted := rtotal.halt_success
    (fetch_of_code image s1 (pcIdx + 1) (.base .ECALL) (by omega) hpc1 hecall)
    (by change (0#64 : Word) + signExtend12 1 = 1#64; rfl) st.a0 (fuel - (steps + 2))
  dsimp only
  rw [show fuel = (steps + 1) + ((fuel - (steps + 2)) + 1) by omega, halted]
  refine ⟨rfl, ?_, by simp⟩
  intro i
  exact st.outputs i (hall i)

/-- Execute a single `ADDI` instruction on `x10` (register `a0`), keeping memory and `a1` unchanged. -/
private theorem step_addi_a0 {regions : MemoryRegions} {s : State} {pcIdx : Nat} {rs1 : Reg} {imm : BitVec 12}
    (hpc : s.pc = word (4096 + 4 * pcIdx)) (hbound : pcIdx < 2 ^ 40)
    (hdec : (image.code[pcIdx]?).bind decodeInstruction = some (.base (.ADDI .x10 rs1 imm))) :
    GuardedRuns regions s (execInstrBr s (.ADDI .x10 rs1 imm)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s pcIdx (.base (.ADDI .x10 rs1 imm)) hbound hpc hdec) rfl rfl

/-- Execute a `BNE .x10 .x0 off` instruction. -/
private theorem step_bne_a0 {regions : MemoryRegions} {s : State} {pcIdx : Nat} {off : BitVec 13}
    (hpc : s.pc = word (4096 + 4 * pcIdx)) (hbound : pcIdx < 2 ^ 40)
    (hdec : (image.code[pcIdx]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 off))) :
    GuardedRuns regions s (execInstrBr s (.BNE .x10 .x0 off)) 1 1 :=
  GuardedRuns.ordinary (fetch_of_code image s pcIdx (.base (.BNE .x10 .x0 off)) hbound hpc hdec) rfl rfl

/-- State before a dispatch check at `pcIdx`, holding `a0 = val` and preserving `a1`, `a2`, and inputs. -/
private structure DispatchState (k pcIdx : Nat) (a0Val : Word) (input : Fin k → Word) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * pcIdx)
  a0 : s.getReg .x10 = a0Val
  a1 : s.getReg .x11 = word (destination k 0)
  a2 : s.getReg .x12 = word k
  inputs : ∀ i : Fin k, s.getMem (word (source k i.val)) = input i

/-- Miss one dispatch check (`addi a0, rs1, imm; bne a0, x0, off` taken). -/
private theorem dispatch_miss {k pcIdx nextIdx : Nat} {a0In a0Mid : Word} {rs1 : Reg}
    {imm : BitVec 12} {off : BitVec 13} {input : Fin k → Word} {s : State} {regions : MemoryRegions}
    (haddi : (image.code[pcIdx]?).bind decodeInstruction = some (.base (.ADDI .x10 rs1 imm)))
    (hbne : (image.code[pcIdx + 1]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 off)))
    (hbound : pcIdx + 1 < 2 ^ 40)
    (hval : s.getReg rs1 + signExtend12 imm = a0Mid)
    (hne : a0Mid ≠ 0#64)
    (htarget : word (4096 + 4 * (pcIdx + 1)) + signExtend13 off = word (4096 + 4 * nextIdx))
    (st : DispatchState k pcIdx a0In input s) :
    ∃ next, GuardedRuns regions s next 2 2 ∧ DispatchState k nextIdx a0Mid input next := by
  let s1 := execInstrBr s (.ADDI .x10 rs1 imm)
  let s2 := execInstrBr s1 (.BNE .x10 .x0 off)
  have hpc1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4#64 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have ha0_1 : s1.getReg .x10 = a0Mid := hval
  have r1 := step_addi_a0 (regions := regions) st.pc (by omega) haddi
  have r2 := step_bne_a0 (regions := regions) hpc1 (by omega) hbne
  have hpc2 : s2.pc = word (4096 + 4 * nextIdx) := by
    simp [s2, execInstrBr, ha0_1, hne, show s1.getReg .x0 = 0#64 from rfl, hpc1, htarget, MachineState.setPC]
  have hregs (r : Reg) : s2.getReg r = s1.getReg r := by dsimp [s2, execInstrBr]; split <;> simp
  have hmem (a : Word) : s2.getMem a = s.getMem a := by dsimp [s2, s1, execInstrBr]; split <;> simp
  refine ⟨s2, r1.thenDo r2, ⟨hpc2, by rw [hregs, ha0_1], by rw [hregs]; exact st.a1,
    by rw [hregs]; exact st.a2, fun i => by rw [hmem]; exact st.inputs i⟩⟩

/-- Hit one dispatch check (`addi a0, rs1, imm; bne a0, x0, off` NOT taken, entering `CopyState`). -/
private theorem dispatch_hit {k pcIdx : Nat} {a0In : Word} {rs1 : Reg}
    {imm : BitVec 12} {off : BitVec 13} {input : Fin k → Word} {s : State} {regions : MemoryRegions}
    (haddi : (image.code[pcIdx]?).bind decodeInstruction = some (.base (.ADDI .x10 rs1 imm)))
    (hbne : (image.code[pcIdx + 1]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 off)))
    (hbound : pcIdx + 1 < 2 ^ 40)
    (hval : s.getReg rs1 + signExtend12 imm = 0#64)
    (st : DispatchState k pcIdx a0In input s) :
    ∃ next, GuardedRuns regions s next 2 2 ∧ CopyState k (pcIdx + 2) input (fun _ => False) next := by
  let s1 := execInstrBr s (.ADDI .x10 rs1 imm)
  let s2 := execInstrBr s1 (.BNE .x10 .x0 off)
  have hpc1 : s1.pc = word (4096 + 4 * (pcIdx + 1)) := by
    change s.pc + 4#64 = _
    rw [st.pc]; change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have ha0_1 : s1.getReg .x10 = 0#64 := hval
  have r1 := step_addi_a0 (regions := regions) st.pc (by omega) haddi
  have r2 := step_bne_a0 (regions := regions) hpc1 (by omega) hbne
  have hpc2 : s2.pc = word (4096 + 4 * (pcIdx + 2)) := by
    simp only [s2, execInstrBr, ha0_1, show s1.getReg .x0 = 0#64 from rfl, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte, MachineState.setPC, hpc1]
    change word _ + word 4 = _; rw [← BitVec.ofNat_add]; congr 1
  have hregs (r : Reg) : s2.getReg r = s1.getReg r := by dsimp [s2, execInstrBr]; split <;> simp
  have hmem (a : Word) : s2.getMem a = s.getMem a := by dsimp [s2, s1, execInstrBr]; split <;> simp
  refine ⟨s2, r1.thenDo r2, ⟨hpc2, by rw [hregs, ha0_1], by rw [hregs]; exact st.a1,
    fun i => by rw [hmem]; exact st.inputs i, fun _ h => False.elim h⟩⟩

/-- Helper for chaining `copy_pair` over a list of `(rowIdx, srcOff, dstOff)` triples. -/
private theorem copy_pairs {k pcIdx : Nat} {input : Fin k → Word} {copied : Fin k → Prop}
    {s : State} {regions : MemoryRegions} (access : CopyAccess k regions) (hk8 : k ≤ 8)
    (rows : List (Fin k × BitVec 12 × BitVec 12))
    (hsteps : ∀ (t : Nat) (ht : t < rows.length),
      let r := rows[t]
      word (destination k 0) + signExtend12 r.2.1 = word (source k r.1.val) ∧
      word (destination k 0) + signExtend12 r.2.2 = word (destination k r.1.val) ∧
      (image.code[pcIdx + 2 * t]?).bind decodeInstruction = some (.base (.LD .x6 .x11 r.2.1)) ∧
      (image.code[pcIdx + 2 * t + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x6 r.2.2)))
    (hbound : pcIdx + 2 * rows.length < 2 ^ 40)
    (st : CopyState k pcIdx input copied s) :
    ∃ next, GuardedRuns regions s next (2 * rows.length) (2 * rows.length) ∧
      CopyState k (pcIdx + 2 * rows.length) input (fun i => (∃ t : Fin rows.length, i = rows[t].1) ∨ copied i) next := by
  induction rows generalizing pcIdx copied s with
  | nil =>
    refine ⟨s, GuardedRuns.zero _ _, ?_⟩
    simpa using st
  | cons hd tl ih =>
    have h0 := hsteps 0 (by simp)
    dsimp at h0
    obtain ⟨hsrc0, hdst0, hld0, hsd0⟩ := h0
    obtain ⟨s1, r1, st1⟩ := copy_pair access hk8 hsrc0 hdst0 hld0 hsd0 (by simp at hbound; omega) st
    have htl : ∀ (t : Nat) (ht : t < tl.length),
        let r := tl[t]
        word (destination k 0) + signExtend12 r.2.1 = word (source k r.1.val) ∧
        word (destination k 0) + signExtend12 r.2.2 = word (destination k r.1.val) ∧
        (image.code[(pcIdx + 2) + 2 * t]?).bind decodeInstruction = some (.base (.LD .x6 .x11 r.2.1)) ∧
        (image.code[(pcIdx + 2) + 2 * t + 1]?).bind decodeInstruction = some (.base (.SD .x11 .x6 r.2.2)) := by
      intro t ht
      have := hsteps (t + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, show pcIdx + 2 * (t + 1) = (pcIdx + 2) + 2 * t by omega] using this
    obtain ⟨s2, r2, st2⟩ := ih htl (by simp at hbound; omega) st1
    refine ⟨s2, ?_, ?_⟩
    · have hlen : 2 * (hd :: tl).length = 2 + 2 * tl.length := by simp; omega
      rw [hlen]
      exact r1.thenDo r2
    · refine ⟨by rw [show pcIdx + 2 * (hd :: tl).length = pcIdx + 2 + 2 * tl.length by simp; omega]; exact st2.pc,
        st2.a0, st2.a1, st2.inputs, ?_⟩
      intro i hi
      apply st2.outputs i
      rcases hi with ⟨⟨idx, hidx⟩, rfl⟩ | hprev
      · cases idx with
        | zero => right; left; rfl
        | succ m => left; exact ⟨⟨m, by simp at hidx; omega⟩, rfl⟩
      · right; right; exact hprev

/-- Execute the exact `W = 20` program for `k = 1`. -/
private theorem exec_k1 {fuel : Nat} (s : State) (input : Fin 1 → Word)
    {regions : MemoryRegions} (access : CopyAccess 1 regions) (hfuel : 20 ≤ fuel)
    (st0 : DispatchState 1 0 (word DIMENSION_INPUT_BASE) input s) :
    let res := execute image fuel s (some regions)
    res.exit = .success ∧
      (∀ i : Fin 1, res.state.getMem (word (destination 1 i.val)) = input i) ∧
      res.cycles = 20 := by
  obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-7))
    (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
  obtain ⟨s2, r2, d2⟩ := dispatch_miss (nextIdx := 38) (a0Mid := BitVec.ofInt 64 (-6))
    (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) (by decide) (by decide) d1
  obtain ⟨s3, r3, d3⟩ := dispatch_miss (nextIdx := 54) (a0Mid := BitVec.ofInt 64 (-5))
    (rs1 := .x10) (imm := 1) (off := 60) rfl rfl (by decide) (by rw [d2.a0]; decide) (by decide) (by decide) d2
  obtain ⟨s4, r4, d4⟩ := dispatch_miss (nextIdx := 68) (a0Mid := BitVec.ofInt 64 (-4))
    (rs1 := .x10) (imm := 1) (off := 52) rfl rfl (by decide) (by rw [d3.a0]; decide) (by decide) (by decide) d3
  obtain ⟨s5, r5, d5⟩ := dispatch_miss (nextIdx := 80) (a0Mid := BitVec.ofInt 64 (-3))
    (rs1 := .x10) (imm := 1) (off := 44) rfl rfl (by decide) (by rw [d4.a0]; decide) (by decide) (by decide) d4
  obtain ⟨s6, r6, d6⟩ := dispatch_miss (nextIdx := 90) (a0Mid := BitVec.ofInt 64 (-2))
    (rs1 := .x10) (imm := 1) (off := 36) rfl rfl (by decide) (by rw [d5.a0]; decide) (by decide) (by decide) d5
  obtain ⟨s7, r7, d7⟩ := dispatch_miss (nextIdx := 98) (a0Mid := BitVec.ofInt 64 (-1))
    (rs1 := .x10) (imm := 1) (off := 28) rfl rfl (by decide) (by rw [d6.a0]; decide) (by decide) (by decide) d6
  -- PC 98: addi a0, a0, 1
  let s8 := execInstrBr s7 (.ADDI .x10 .x10 1)
  have r8 := step_addi_a0 (regions := regions) d7.pc (by decide) (rs1 := .x10) (imm := 1) rfl
  have hpc8 : s8.pc = word (4096 + 4 * 99) := by change s7.pc + 4#64 = _; rw [d7.pc]; decide
  have ha0_8 : s8.getReg .x10 = 0#64 := by change s7.getReg .x10 + signExtend12 1 = 0#64; rw [d7.a0]; decide
  have ha1_8 : s8.getReg .x11 = word (destination 1 0) := d7.a1
  have hmem8 : ∀ a, s8.getMem a = s7.getMem a := fun _ => rfl
  -- PC 99: ld t1, -8(a1)
  let s9 := execInstrBr s8 (.LD .x6 .x11 (-8))
  have hsrc9 : s8.getReg .x11 + signExtend12 (-8) = word (source 1 0) := by rw [ha1_8]; decide
  have r9 : GuardedRuns regions s8 s9 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s8 99 (.base (.LD .x6 .x11 (-8))) (by decide) hpc8 rfl)
    · change regions.permits image (s8.getReg .x11 + signExtend12 (-8)).toNat 8 false = true
      rw [hsrc9]; exact access.load 0 (by decide)
    change (if accessValid (s8.getReg .x11 + signExtend12 (-8)) 8 then some s9 else none) = _
    rw [hsrc9, access_word (by unfold source DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold source DIMENSION_INPUT_BASE; omega)]; rfl
  have hpc9 : s9.pc = word (4096 + 4 * 100) := by change s8.pc + 4#64 = _; rw [hpc8]; decide
  have ha0_9 : s9.getReg .x10 = 0#64 := ha0_8
  have ha1_9 : s9.getReg .x11 = word (destination 1 0) := ha1_8
  have ht1_9 : s9.getReg .x6 = input ⟨0, by decide⟩ := by
    change s8.getMem (s8.getReg .x11 + signExtend12 (-8)) = _
    rw [hsrc9, hmem8, d7.inputs ⟨0, by decide⟩]
  have hmem9 : ∀ a, s9.getMem a = s7.getMem a := fun _ => rfl
  -- PC 100: jal x0, -20 -> PC 95
  let s10 := execInstrBr s9 (.JAL .x0 (-20))
  have r10 : GuardedRuns regions s9 s10 1 1 :=
    GuardedRuns.ordinary (fetch_of_code image s9 100 (.base (.JAL .x0 (-20))) (by decide) hpc9 rfl) rfl rfl
  have hpc10 : s10.pc = word (4096 + 4 * 95) := by
    change s9.pc + signExtend21 (-20) = _; rw [hpc9]; decide
  have ha0_10 : s10.getReg .x10 = 0#64 := by simpa [s10, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg] using ha0_9
  have ha1_10 : s10.getReg .x11 = word (destination 1 0) := by simpa [s10, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg] using ha1_9
  have ht1_10 : s10.getReg .x6 = input ⟨0, by decide⟩ := by simpa [s10, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getReg] using ht1_9
  have hmem10 : ∀ a, s10.getMem a = s7.getMem a := fun a => by simpa [s10, execInstrBr, MachineState.setPC, MachineState.setReg, MachineState.getMem] using hmem9 a
  -- PC 95: sd t1, 0(a1)
  let s11 := execInstrBr s10 (.SD .x11 .x6 0)
  have hdst10 : s10.getReg .x11 + signExtend12 0 = word (destination 1 0) := by rw [ha1_10]; decide
  have r11 : GuardedRuns regions s10 s11 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s10 95 (.base (.SD .x11 .x6 0)) (by decide) hpc10 rfl)
    · change regions.permits image (s10.getReg .x11 + signExtend12 0).toNat 8 true = true
      rw [hdst10]; exact access.store 0 (by decide)
    change (if accessValid (s10.getReg .x11 + signExtend12 0) 8 then some s11 else none) = _
    rw [hdst10, access_word (by unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES; omega) (by unfold destination DIMENSION_INPUT_BASE; omega)]; rfl
  have hpc11 : s11.pc = word (4096 + 4 * 96) := by change s10.pc + 4#64 = _; rw [hpc10]; decide
  have ha0_11 : s11.getReg .x10 = 0#64 := by simpa [s11, execInstrBr, MachineState.setPC, MachineState.setMem, MachineState.getReg] using ha0_10
  have ha1_11 : s11.getReg .x11 = word (destination 1 0) := by simpa [s11, execInstrBr, MachineState.setPC, MachineState.setMem, MachineState.getReg] using ha1_10
  have hmem11 : ∀ a, s11.getMem a = if a = word (destination 1 0) then input ⟨0, by decide⟩ else s7.getMem a := by
    intro a
    simp [s11, execInstrBr, MachineState.setPC, MachineState.getMem, MachineState.setMem, ht1_10, show s10.mem a = s7.mem a from hmem10 a]
    rw [show s10.getReg .x11 + signExtend12 0#12 = word (destination 1 0) from hdst10]
  have hst11 : CopyState 1 96 input (fun _ => True) s11 := by
    refine ⟨hpc11, ha0_11, ha1_11, ?_, ?_⟩
    · intro i; fin_cases i
      rw [hmem11, if_neg (read_write_separate (by decide) (by decide) (by decide)), d7.inputs ⟨0, by decide⟩]
    · intro i _; fin_cases i
      rw [hmem11, if_pos rfl]
  have rtot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
    |>.thenDo r8 |>.thenDo r9 |>.thenDo r10 |>.thenDo r11
  exact finish_epilogue rtot rfl rfl (by decide) (fun _ => trivial) hfuel hst11

/-- Execute the exact `W = 20` program for any `k ∈ {1..8}`. -/
private theorem execute_dispatch_k {k fuel : Nat} (s : State) (input : Fin k → Word)
    {regions : MemoryRegions} (access : CopyAccess k regions)
    (hk1 : 1 ≤ k) (hk8 : k ≤ 8) (hfuel : 20 ≤ fuel)
    (st0 : DispatchState k 0 (word DIMENSION_INPUT_BASE) input s) :
    let res := execute image fuel s (some regions)
    res.exit = .success ∧
      (∀ i : Fin k, res.state.getMem (word (destination k i.val)) = input i) ∧
      res.cycles = 20 := by
  interval_cases k
  · exact exec_k1 s input access hfuel st0
  · -- k = 2: 6 misses, hit at 90, 2 pairs (row 1 then row 0), epilogue at 96
    obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-6))
      (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
    obtain ⟨s2, r2, d2⟩ := dispatch_miss (nextIdx := 38) (a0Mid := BitVec.ofInt 64 (-5))
      (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) (by decide) (by decide) d1
    obtain ⟨s3, r3, d3⟩ := dispatch_miss (nextIdx := 54) (a0Mid := BitVec.ofInt 64 (-4))
      (rs1 := .x10) (imm := 1) (off := 60) rfl rfl (by decide) (by rw [d2.a0]; decide) (by decide) (by decide) d2
    obtain ⟨s4, r4, d4⟩ := dispatch_miss (nextIdx := 68) (a0Mid := BitVec.ofInt 64 (-3))
      (rs1 := .x10) (imm := 1) (off := 52) rfl rfl (by decide) (by rw [d3.a0]; decide) (by decide) (by decide) d3
    obtain ⟨s5, r5, d5⟩ := dispatch_miss (nextIdx := 80) (a0Mid := BitVec.ofInt 64 (-2))
      (rs1 := .x10) (imm := 1) (off := 44) rfl rfl (by decide) (by rw [d4.a0]; decide) (by decide) (by decide) d4
    obtain ⟨s6, r6, d6⟩ := dispatch_miss (nextIdx := 90) (a0Mid := BitVec.ofInt 64 (-1))
      (rs1 := .x10) (imm := 1) (off := 36) rfl rfl (by decide) (by rw [d5.a0]; decide) (by decide) (by decide) d5
    obtain ⟨s7, r7, c7⟩ := dispatch_hit (rs1 := .x10) (imm := 1) (off := 28) rfl rfl (by decide) (by rw [d6.a0]; decide) d6
    let rows : List (Fin 2 × BitVec 12 × BitVec 12) := [(⟨1, by decide⟩, -16, 8), (⟨0, by decide⟩, -32, 0)]
    obtain ⟨s8, r8, c8⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c7
    have rtot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7 |>.thenDo r8
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; fin_cases i; exact Or.inl ⟨⟨1, by decide⟩, rfl⟩; exact Or.inl ⟨⟨0, by decide⟩, rfl⟩) hfuel c8
  · -- k = 3: 5 misses, hit at 80, 3 pairs, epilogue at 88
    obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-5))
      (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
    obtain ⟨s2, r2, d2⟩ := dispatch_miss (nextIdx := 38) (a0Mid := BitVec.ofInt 64 (-4))
      (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) (by decide) (by decide) d1
    obtain ⟨s3, r3, d3⟩ := dispatch_miss (nextIdx := 54) (a0Mid := BitVec.ofInt 64 (-3))
      (rs1 := .x10) (imm := 1) (off := 60) rfl rfl (by decide) (by rw [d2.a0]; decide) (by decide) (by decide) d2
    obtain ⟨s4, r4, d4⟩ := dispatch_miss (nextIdx := 68) (a0Mid := BitVec.ofInt 64 (-2))
      (rs1 := .x10) (imm := 1) (off := 52) rfl rfl (by decide) (by rw [d3.a0]; decide) (by decide) (by decide) d3
    obtain ⟨s5, r5, d5⟩ := dispatch_miss (nextIdx := 80) (a0Mid := BitVec.ofInt 64 (-1))
      (rs1 := .x10) (imm := 1) (off := 44) rfl rfl (by decide) (by rw [d4.a0]; decide) (by decide) (by decide) d4
    obtain ⟨s6, r6, c6⟩ := dispatch_hit (rs1 := .x10) (imm := 1) (off := 36) rfl rfl (by decide) (by rw [d5.a0]; decide) d5
    let rows : List (Fin 3 × BitVec 12 × BitVec 12) :=
      [(⟨0, by decide⟩, -72, 0), (⟨1, by decide⟩, -48, 8), (⟨2, by decide⟩, -24, 16)]
    obtain ⟨s7, r7, c7⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c6
    have rtot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6 |>.thenDo r7
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; exact Or.inl ⟨⟨i.val, i.isLt⟩, by fin_cases i <;> rfl⟩) hfuel c7
  · -- k = 4: 4 misses, hit at 68, 4 pairs, epilogue at 78
    obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-4))
      (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
    obtain ⟨s2, r2, d2⟩ := dispatch_miss (nextIdx := 38) (a0Mid := BitVec.ofInt 64 (-3))
      (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) (by decide) (by decide) d1
    obtain ⟨s3, r3, d3⟩ := dispatch_miss (nextIdx := 54) (a0Mid := BitVec.ofInt 64 (-2))
      (rs1 := .x10) (imm := 1) (off := 60) rfl rfl (by decide) (by rw [d2.a0]; decide) (by decide) (by decide) d2
    obtain ⟨s4, r4, d4⟩ := dispatch_miss (nextIdx := 68) (a0Mid := BitVec.ofInt 64 (-1))
      (rs1 := .x10) (imm := 1) (off := 52) rfl rfl (by decide) (by rw [d3.a0]; decide) (by decide) (by decide) d3
    obtain ⟨s5, r5, c5⟩ := dispatch_hit (rs1 := .x10) (imm := 1) (off := 44) rfl rfl (by decide) (by rw [d4.a0]; decide) d4
    let rows : List (Fin 4 × BitVec 12 × BitVec 12) :=
      [(⟨0, by decide⟩, -128, 0), (⟨1, by decide⟩, -96, 8), (⟨2, by decide⟩, -64, 16), (⟨3, by decide⟩, -32, 24)]
    obtain ⟨s6, r6, c6⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c5
    have rtot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5 |>.thenDo r6
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; exact Or.inl ⟨⟨i.val, i.isLt⟩, by fin_cases i <;> rfl⟩) hfuel c6
  · -- k = 5: 3 misses, hit at 54, 5 pairs, epilogue at 66
    obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-3))
      (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
    obtain ⟨s2, r2, d2⟩ := dispatch_miss (nextIdx := 38) (a0Mid := BitVec.ofInt 64 (-2))
      (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) (by decide) (by decide) d1
    obtain ⟨s3, r3, d3⟩ := dispatch_miss (nextIdx := 54) (a0Mid := BitVec.ofInt 64 (-1))
      (rs1 := .x10) (imm := 1) (off := 60) rfl rfl (by decide) (by rw [d2.a0]; decide) (by decide) (by decide) d2
    obtain ⟨s4, r4, c4⟩ := dispatch_hit (rs1 := .x10) (imm := 1) (off := 52) rfl rfl (by decide) (by rw [d3.a0]; decide) d3
    let rows : List (Fin 5 × BitVec 12 × BitVec 12) :=
      [(⟨0, by decide⟩, -200, 0), (⟨1, by decide⟩, -160, 8), (⟨2, by decide⟩, -120, 16),
       (⟨3, by decide⟩, -80, 24), (⟨4, by decide⟩, -40, 32)]
    obtain ⟨s5, r5, c5⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c4
    have rtot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4 |>.thenDo r5
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; exact Or.inl ⟨⟨i.val, i.isLt⟩, by fin_cases i <;> rfl⟩) hfuel c5
  · -- k = 6: 2 misses, hit at 38, 6 pairs, epilogue at 52
    obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-2))
      (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
    obtain ⟨s2, r2, d2⟩ := dispatch_miss (nextIdx := 38) (a0Mid := BitVec.ofInt 64 (-1))
      (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) (by decide) (by decide) d1
    obtain ⟨s3, r3, c3⟩ := dispatch_hit (rs1 := .x10) (imm := 1) (off := 60) rfl rfl (by decide) (by rw [d2.a0]; decide) d2
    let rows : List (Fin 6 × BitVec 12 × BitVec 12) :=
      [(⟨0, by decide⟩, -288, 0), (⟨1, by decide⟩, -240, 8), (⟨2, by decide⟩, -192, 16),
       (⟨3, by decide⟩, -144, 24), (⟨4, by decide⟩, -96, 32), (⟨5, by decide⟩, -48, 40)]
    obtain ⟨s4, r4, c4⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c3
    have rtot := r1.thenDo r2 |>.thenDo r3 |>.thenDo r4
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; exact Or.inl ⟨⟨i.val, i.isLt⟩, by fin_cases i <;> rfl⟩) hfuel c4
  · -- k = 7: 1 miss, hit at 20, 7 pairs, epilogue at 36
    obtain ⟨s1, r1, d1⟩ := dispatch_miss (nextIdx := 20) (a0Mid := BitVec.ofInt 64 (-1))
      (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) (by decide) (by decide) st0
    obtain ⟨s2, r2, c2⟩ := dispatch_hit (rs1 := .x10) (imm := 1) (off := 68) rfl rfl (by decide) (by rw [d1.a0]; decide) d1
    let rows : List (Fin 7 × BitVec 12 × BitVec 12) :=
      [(⟨0, by decide⟩, -392, 0), (⟨1, by decide⟩, -336, 8), (⟨2, by decide⟩, -280, 16),
       (⟨3, by decide⟩, -224, 24), (⟨4, by decide⟩, -168, 32), (⟨5, by decide⟩, -112, 40),
       (⟨6, by decide⟩, -56, 48)]
    obtain ⟨s3, r3, c3⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c2
    have rtot := r1.thenDo r2 |>.thenDo r3
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; exact Or.inl ⟨⟨i.val, i.isLt⟩, by fin_cases i <;> rfl⟩) hfuel c3
  · -- k = 8: 0 misses, hit at 0, 8 pairs, epilogue at 18
    obtain ⟨s1, r1, c1⟩ := dispatch_hit (rs1 := .x12) (imm := -8) (off := 76) rfl rfl (by decide) (by rw [st0.a2]; decide) st0
    let rows : List (Fin 8 × BitVec 12 × BitVec 12) :=
      [(⟨0, by decide⟩, -512, 0), (⟨1, by decide⟩, -448, 8), (⟨2, by decide⟩, -384, 16),
       (⟨3, by decide⟩, -320, 24), (⟨4, by decide⟩, -256, 32), (⟨5, by decide⟩, -192, 40),
       (⟨6, by decide⟩, -128, 48), (⟨7, by decide⟩, -64, 56)]
    obtain ⟨s2, r2, c2⟩ := copy_pairs access (by decide) rows (by intro t ht; simp [rows] at ht; interval_cases t <;> (simp only [rows, List.getElem_cons_zero, List.getElem_cons_succ]; exact ⟨by decide, by decide, rfl, rfl⟩)) (by decide) c1
    have rtot := r1.thenDo r2
    exact finish_epilogue rtot rfl rfl (by decide) (by intro i; exact Or.inl ⟨⟨i.val, i.isLt⟩, by fin_cases i <;> rfl⟩) hfuel c2

/-- Main deterministic execution theorem for the `W = 20` dispatch-unrolled kernel. -/
theorem run {p k W : Nat} (basis : Basis k) (hk0 : 0 < k) (hkp : k ≤ p) (hp : p ≤ 8)
    (S : Nat) (hW : 20 ≤ W) (input : RiscvDimensionInput p basis) :
    let res := execute image W (riscvDimensionInitial p image basis S gammaNum gammaDen)
      (some (dimensionRegions p k image S gammaNum gammaDen))
    res.exit = .success ∧
      riscvDimensionOutput p k gammaNum gammaDen res.state = (fun i : Fin k => basis i ⟨0, hk0⟩) ∧
      res.cycles = 20 := by
  let initial := riscvDimensionInitial p image basis S gammaNum gammaDen
  have iw := inputLimbs_eq_one (by omega) hp
  have ow := outputLimbs_eq_one (by omega) hp
  have hbase : riscvDimensionOutputBase p k = destination k 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have st0 : DispatchState k 0 (word DIMENSION_INPUT_BASE)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, hk0⟩)) initial :=
    ⟨rfl, rfl, congrArg word hbase, rfl, initial_firstColumn basis hk0 hkp hp S⟩
  obtain ⟨hsucc, houts, hcyc⟩ := execute_dispatch_k initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, hk0⟩)) (mkCopyAccess hk0 hkp hp S)
    hk0 (by omega) hW st0
  refine ⟨hsucc, ?_, hcyc⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
  refine (congrArg BitVec.toInt (houts i)).trans ?_
  have hentry := input.2 i ⟨0, hk0⟩
  have hbits : riscvDimensionEntryBits p ≤ 18 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 18 := Nat.pow_le_pow_right (by decide) hbits
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.DispatchCopy
