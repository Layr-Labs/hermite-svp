import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- 2x-unrolled first-column copy with odd-dimension peel.
Covers all dimensions 1..16 in at most 79 cycles and 21 instructions (S = 20256 bits). -/
def image : Image := ⟨[
  0x00361313, -- 0  (0x1000): slli x6, x12, 3
  0x00167293, -- 1  (0x1004): andi x5, x12, 1
  0x00028c63, -- 2  (0x1008): beq  x5, x0, +24  (-> 0x1020)
  0x00853383, -- 3  (0x100c): ld   x7, 8(x10)
  0x0075b023, -- 4  (0x1010): sd   x7, 0(x11)
  0x00650533, -- 5  (0x1014): add  x10, x10, x6
  0x00858593, -- 6  (0x1018): addi x11, x11, 8
  0xfff60613, -- 7  (0x101c): addi x12, x12, -1
  0x02060463, -- 8  (0x1020): beq  x12, x0, +40 (-> 0x1048)
  0x00853383, -- 9  (0x1024): ld   x7, 8(x10)
  0x0075b023, -- 10 (0x1028): sd   x7, 0(x11)
  0x00650533, -- 11 (0x102c): add  x10, x10, x6
  0x00853383, -- 12 (0x1030): ld   x7, 8(x10)
  0x0075b423, -- 13 (0x1034): sd   x7, 8(x11)
  0x00650533, -- 14 (0x1038): add  x10, x10, x6
  0x01058593, -- 15 (0x103c): addi x11, x11, 16
  0xffe60613, -- 16 (0x1040): addi x12, x12, -2
  0xfe0610e3, -- 17 (0x1044): bne  x12, x0, -32 (-> 0x1024)
  0x00100293, -- 18 (0x1048): addi x5, x0, 1
  0x00000513, -- 19 (0x104c): addi x10, x0, 0
  0x00000073  -- 20 (0x1050): ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (dims : n ≤ 16) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 8 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hn : n ≤ p) (hp : p ≤ 16) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 4194300 1) := by
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have ow : outputLimbs p 4194300 1 = 1 := by interval_cases p <;> decide
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 4194300 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem access_word {address : Nat} (h : address + 8 ≤ MEMORY_BYTES)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by unfold MEMORY_BYTES at h; omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, h, align]

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 16) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private theorem decrement1 {k : Nat} (hk : 1 ≤ k) :
    word k + signExtend12 (-1) = word (k - 1) := by
  unfold word
  conv_lhs => rw [show k = (k - 1) + 1 by omega]
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 1 + signExtend12 (-1) = 0#64 from rfl, BitVec.add_zero]

private theorem decrement2 {k : Nat} (hk : 2 ≤ k) :
    word k + signExtend12 (-2) = word (k - 2) := by
  unfold word
  conv_lhs => rw [show k = (k - 2) + 2 by omega]
  rw [BitVec.ofNat_add, BitVec.add_assoc,
    show BitVec.ofNat 64 2 + signExtend12 (-2) = 0#64 from rfl, BitVec.add_zero]

private theorem and_one_word (n : Nat) :
    word n &&& signExtend12 1 = word (n % 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [word, signExtend12, Nat.and_one_is_mod]
  omega

/-- State invariant at the 2x-unrolled loop boundary (PC = 0x1024 if more pairs remain, else 0x1048). -/
private structure AtPair (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1024 else 0x1048
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  count : s.getReg .x12 = word (n - index)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i

/-- Instructions 9..11: copy row index, advance x10. -/
private theorem pair_part1 {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 16)
    (hi0 : index < n) (row : AtPair n index input s) :
    ∃ s3, GuardedRuns regions image s s3 3 3 ∧
      s3.pc = 0x1030 ∧
      s3.getReg .x6 = word (8 * n) ∧
      s3.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 1))) ∧
      s3.getReg .x11 = word (destination n index) ∧
      s3.getReg .x12 = word (n - index) ∧
      (∀ a, s3.getMem a = if a = word (destination n index) then input ⟨index, hi0⟩ else s.getMem a) := by
  let s1 := execInstrBr s  (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.ADD .x10 .x10 .x6)
  have pc  : s.pc  = 0x1024 := row.pc.trans (if_pos hi0)
  have at1 : s1.pc = 0x1028 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x102c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1030 := by change s2.pc + 4 = _; rw [at2]; rfl
  have src0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨sep0, mem0⟩ := address_bounds dims hi0 hi0
  have load0OK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [src0]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have store0OK : accessValid (s1.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word mem0 (destination_aligned _ _)
  have h_ld0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 9 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [src0]; exact access.load index hi0
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [load0OK]; rfl
  have h_sd0 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 10 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi0
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [BitVec.add_zero, store0OK]; rfl
  have h_add0 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 11 (.base (.ADD .x10 .x10 .x6)) (by decide) at2 rfl) rfl rfl
  refine ⟨s3, h_ld0.thenDo h_sd0 |>.thenDo h_add0, at3, row.stride, ?_, row.dst, row.count, ?_⟩
  · change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro a
    change (s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, BitVec.add_zero, src0, row.dst, row.inputs ⟨index, hi0⟩]

/-- Instructions 12..14: copy row index+1, advance x10. -/
private theorem pair_part2 {n index : Nat} {input : Fin n → Word} {s3 : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 16)
    (hi : index + 1 < n)
    (at3 : s3.pc = 0x1030)
    (s3_x6 : s3.getReg .x6 = word (8 * n))
    (s3_x10 : s3.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 1))))
    (s3_x11 : s3.getReg .x11 = word (destination n index))
    (s3_x12 : s3.getReg .x12 = word (n - index))
    (s3_in1 : s3.getMem (word (source n (index + 1))) = input ⟨index + 1, hi⟩) :
    ∃ s6, GuardedRuns regions image s3 s6 3 3 ∧
      s6.pc = 0x103c ∧
      s6.getReg .x6 = word (8 * n) ∧
      s6.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))) ∧
      s6.getReg .x11 = word (destination n index) ∧
      s6.getReg .x12 = word (n - index) ∧
      (∀ a, s6.getMem a = if a = word (destination n (index + 1)) then input ⟨index + 1, hi⟩ else s3.getMem a) := by
  let s4 := execInstrBr s3 (.LD .x7 .x10 8)
  let s5 := execInstrBr s4 (.SD .x11 .x7 8)
  let s6 := execInstrBr s5 (.ADD .x10 .x10 .x6)
  have at4 : s4.pc = 0x1034 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1038 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x103c := by change s5.pc + 4 = _; rw [at5]; rfl
  have src1 : s3.getReg .x10 + 8 = word (source n (index + 1)) := by
    rw [s3_x10]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have dst1 : s4.getReg .x11 + 8 = word (destination n (index + 1)) := by
    change s3.getReg .x11 + word 8 = _
    rw [s3_x11, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  obtain ⟨sep1, mem1⟩ := address_bounds dims hi hi
  have load1OK : accessValid (s3.getReg .x10 + 8) 8 = true := by
    rw [src1]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have store1OK : accessValid (s4.getReg .x11 + 8) 8 = true := by
    rw [dst1]; exact access_word mem1 (destination_aligned _ _)
  have h_ld1 : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 12 (.base (.LD .x7 .x10 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x10 + 8).toNat 8 false = true
      rw [src1]; exact access.load (index + 1) hi
    change (if accessValid (s3.getReg .x10 + 8) 8 then some s4 else none) = _
    rw [load1OK]; rfl
  have h_sd1 : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s4 13 (.base (.SD .x11 .x7 8)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 8).toNat 8 true = true
      rw [dst1]; exact access.store (index + 1) hi
    change (if accessValid (s4.getReg .x11 + 8) 8 then some s5 else none) = _
    rw [store1OK]; rfl
  have h_add1 : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 14 (.base (.ADD .x10 .x10 .x6)) (by decide) at5 rfl) rfl rfl
  refine ⟨s6, h_ld1.thenDo h_sd1 |>.thenDo h_add1, at6, s3_x6, ?_, s3_x11, s3_x12, ?_⟩
  · change s3.getReg .x10 + s3.getReg .x6 = _
    rw [s3_x10, s3_x6, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro a
    change (s3.setMem (s4.getReg .x11 + 8) (s3.getMem (s3.getReg .x10 + 8))).getMem a = _
    rw [readMem_writeMem, dst1, src1, s3_in1]

/-- Instructions 15..17: advance x11 by 16, decrement x12 by 2, branch. -/
private theorem pair_part3 {n index : Nat} {s6 : State}
    {regions : MemoryRegions} (dims : n ≤ 16) (hi : index + 1 < n)
    (at6 : s6.pc = 0x103c)
    (s6_x6 : s6.getReg .x6 = word (8 * n))
    (s6_x10 : s6.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))))
    (s6_x11 : s6.getReg .x11 = word (destination n index))
    (s6_x12 : s6.getReg .x12 = word (n - index)) :
    ∃ next, GuardedRuns regions image s6 next 3 3 ∧
      next.pc = (if index + 2 < n then 0x1024 else 0x1048) ∧
      next.getReg .x6 = word (8 * n) ∧
      next.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * (index + 2))) ∧
      next.getReg .x11 = word (destination n (index + 2)) ∧
      next.getReg .x12 = word (n - (index + 2)) ∧
      (∀ a, next.getMem a = s6.getMem a) := by
  let s7 := execInstrBr s6 (.ADDI .x11 .x11 16)
  let s8 := execInstrBr s7 (.ADDI .x12 .x12 (-2))
  let next := execInstrBr s8 (.BNE .x12 .x0 (-32))
  have at7 : s7.pc = 0x1040 := by change s6.pc + 4 = _; rw [at6]; rfl
  have at8 : s8.pc = 0x1044 := by change s7.pc + 4 = _; rw [at7]; rfl
  have h_dst : GuardedRuns regions image s6 s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 15 (.base (.ADDI .x11 .x11 16)) (by decide) at6 rfl) rfl rfl
  have h_cnt : GuardedRuns regions image s7 s8 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 16 (.base (.ADDI .x12 .x12 (-2))) (by decide) at7 rfl) rfl rfl
  have h_br : GuardedRuns regions image s8 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s8 17 (.base (.BNE .x12 .x0 (-32))) (by decide) at8 rfl) rfl rfl
  have counter : s8.getReg .x12 = word (n - (index + 2)) := by
    change s6.getReg .x12 + signExtend12 (-2) = _
    rw [s6_x12, decrement2 (by omega)]
    apply congrArg word; omega
  have nextPC : next.pc = if index + 2 < n then 0x1024 else 0x1048 := by
    by_cases more : index + 2 < n
    · have ne := encoded_ne (a := n - (index + 2)) (b := 0) (by omega) (by decide) (by omega)
      change word (n - (index + 2)) ≠ 0#64 at ne
      simp [next, execInstrBr, counter, ne, more, MachineState.setPC, at8,
        show s8.getReg .x0 = 0 from rfl, signExtend13]
    · have done : n - (index + 2) = 0 := by omega
      simp [next, execInstrBr, counter, done, more, MachineState.setPC, at8,
        show s8.getReg .x0 = 0 from rfl, word]
  have nextRegs (r : Reg) : next.getReg r = s8.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = s6.getMem a := by
    dsimp [next, execInstrBr]; split <;> rfl
  refine ⟨next, h_dst.thenDo h_cnt |>.thenDo h_br, nextPC, ?_, ?_, ?_, ?_, nextMem⟩
  · rw [nextRegs]; exact s6_x6
  · rw [nextRegs]; exact s6_x10
  · rw [nextRegs]; change s6.getReg .x11 + word 16 = _
    rw [s6_x11, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  · rw [nextRegs]; exact counter

private theorem pair_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 16)
    (hi : index + 1 < n) (row : AtPair n index input s) :
    ∃ next, GuardedRuns regions image s next 9 9 ∧ AtPair n (index + 2) input next := by
  have hi0 : index < n := by omega
  obtain ⟨s3, h1, at3, s3_x6, s3_x10, s3_x11, s3_x12, s3Mem⟩ := pair_part1 access dims hi0 row
  have s3_in1 : s3.getMem (word (source n (index + 1))) = input ⟨index + 1, hi⟩ := by
    rw [s3Mem, if_neg (read_write_separate dims hi hi0), row.inputs ⟨index + 1, hi⟩]
  obtain ⟨s6, h2, at6, s6_x6, s6_x10, s6_x11, s6_x12, s6Mem⟩ :=
    pair_part2 access dims hi at3 s3_x6 s3_x10 s3_x11 s3_x12 s3_in1
  obtain ⟨next, h3, npc, nx6, nx10, nx11, nx12, nMem⟩ :=
    pair_part3 dims hi at6 s6_x6 s6_x10 s6_x11 s6_x12
  obtain ⟨_, mem0⟩ := address_bounds dims hi0 hi0
  obtain ⟨_, mem1⟩ := address_bounds dims hi hi
  refine ⟨next, h1.thenDo h2 |>.thenDo h3, npc, nx6, nx10, nx11, nx12, ?_, ?_⟩
  · intro i
    rw [nMem, s6Mem, if_neg (read_write_separate dims i.isLt hi),
      s3Mem, if_neg (read_write_separate dims i.isLt hi0), row.inputs]
  · intro i earlier
    by_cases same1 : i.val = index + 1
    · rw [nMem, s6Mem, show i = ⟨index + 1, hi⟩ by ext; exact same1, if_pos rfl]
    · by_cases same0 : i.val = index
      · unfold MEMORY_BYTES at mem0 mem1
        have ne1 : word (destination n i.val) ≠ word (destination n (index + 1)) :=
          encoded_ne (by rw [same0]; omega) (by omega) (by unfold destination; omega)
        rw [nMem, s6Mem, if_neg ne1, s3Mem, show i = ⟨index, hi0⟩ by ext; exact same0, if_pos rfl]
      · have boundI := (address_bounds dims hi i.isLt).2
        unfold MEMORY_BYTES at boundI mem0 mem1
        have ne1 : word (destination n i.val) ≠ word (destination n (index + 1)) :=
          encoded_ne (by omega) (by omega) (by unfold destination; omega)
        have ne0 : word (destination n i.val) ≠ word (destination n index) :=
          encoded_ne (by omega) (by omega) (by unfold destination; omega)
        rw [nMem, s6Mem, if_neg ne1, s3Mem, if_neg ne0, row.outputs i (by omega)]

private theorem copy_pairs {n startIdx : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 16)
    (initial : AtPair n startIdx input start) (m : Nat) (hm : startIdx + 2 * m ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (9 * m) (9 * m) ∧
      AtPair n (startIdx + 2 * m) input finish := by
  induction m with
  | zero =>
    simpa only [Nat.mul_zero, Nat.add_zero] using ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨middle, prev, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := pair_step access dims (by omega) row
    refine ⟨finish, ?_, ?_⟩
    · simpa only [Nat.mul_succ] using prev.thenDo step
    · simpa only [Nat.mul_succ, Nat.add_assoc] using row'

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 16)
    (enough : 79 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      result.cycles ≤ 79 := by
  let s1 := execInstrBr s (.SLLI .x6 .x12 3)
  let s2 := execInstrBr s1 (.ANDI .x5 .x12 1)
  let s3 := execInstrBr s2 (.BEQ .x5 .x0 24)

  have at1 : s1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1008 := by change s1.pc + 4 = _; rw [at1]; rfl
  have h0 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have h1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 1 (.base (.ANDI .x5 .x12 1)) (by decide) at1 rfl) rfl rfl
  have h2 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 2 (.base (.BEQ .x5 .x0 24)) (by decide) at2 rfl) rfl rfl
  have preamble := h0.thenDo h1 |>.thenDo h2

  have s2_x5 : s2.getReg .x5 = word (n % 2) := by
    change s.getReg .x12 &&& signExtend12 1 = _
    rw [count, and_one_word]
  have s2_x6 : s2.getReg .x6 = word (8 * n) := by
    change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
  have s2_x10 : s2.getReg .x10 = word DIMENSION_INPUT_BASE := src
  have s2_x11 : s2.getReg .x11 = word (destination n 0) := dst
  have s2_x12 : s2.getReg .x12 = word n := count

  have finish_from_halt : ∀ (st : State) (steps : Nat),
      steps + 3 ≤ 79 →
      GuardedRuns regions image s st steps steps →
      st.pc = 0x1048 →
      (∀ i : Fin n, st.getMem (word (destination n i.val)) = input i) →
      let result := execute image fuel s (some regions)
      result.exit = .success ∧
        (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
        result.cycles ≤ 79 := by
    intro st steps hle hrun hpc hout
    let h1s := execInstrBr st (.ADDI .x5 .x0 1)
    let h2s := execInstrBr h1s (.ADDI .x10 .x0 0)
    have hat1 : h1s.pc = 0x104c := by change st.pc + 4 = _; rw [hpc]; rfl
    have hat2 : h2s.pc = 0x1050 := by change h1s.pc + 4 = _; rw [hat1]; rfl
    have setHalt : GuardedRuns regions image st h1s 1 1 := GuardedRuns.ordinary
      (fetch_of_code image st 18 (.base (.ADDI .x5 .x0 1)) (by decide) hpc rfl) rfl rfl
    have setStat : GuardedRuns regions image h1s h2s 1 1 := GuardedRuns.ordinary
      (fetch_of_code image h1s 19 (.base (.ADDI .x10 .x0 0)) (by decide) hat1 rfl) rfl rfl
    have allSteps := hrun.thenDo setHalt |>.thenDo setStat
    have halted := allSteps.halt_success (fetch_of_code image h2s 20 (.base .ECALL) (by decide) hat2 rfl)
      rfl rfl (fuel - (steps + 3))
    dsimp only
    rw [show fuel = (steps + 1 + 1) + (fuel - (steps + 3) + 1) by omega, halted]
    exact ⟨rfl, hout, by dsimp; omega⟩

  by_cases heven : n % 2 = 0
  · have s3_pc : s3.pc = 0x1020 := by
      simp [s3, execInstrBr, s2_x5, heven, MachineState.setPC, at2,
        show s2.getReg .x0 = 0 from rfl, word, signExtend13]
    have s3_regs (r : Reg) : s3.getReg r = s2.getReg r := by
      dsimp [s3, execInstrBr]; split <;> simp
    have s3_mem (a : Word) : s3.getMem a = s.getMem a := by
      dsimp [s3, execInstrBr]; split <;> rfl
    let s4 := execInstrBr s3 (.BEQ .x12 .x0 40)
    have h3 : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
      (fetch_of_code image s3 8 (.base (.BEQ .x12 .x0 40)) (by decide) s3_pc rfl) rfl rfl
    have s3_x12 : s3.getReg .x12 = word n := by rw [s3_regs]; exact s2_x12
    have ne0 : word n ≠ 0#64 := encoded_ne (by omega) (by decide) (by omega)
    have s4_pc : s4.pc = 0x1024 := by
      simp [s4, execInstrBr, s3_x12, ne0, MachineState.setPC, s3_pc,
        show s3.getReg .x0 = 0 from rfl]
    have s4_regs (r : Reg) : s4.getReg r = s2.getReg r := by
      have : s4.getReg r = s3.getReg r := by dsimp [s4, execInstrBr]; split <;> simp
      rw [this, s3_regs]
    have s4_mem (a : Word) : s4.getMem a = s.getMem a := by
      have : s4.getMem a = s3.getMem a := by dsimp [s4, execInstrBr]; split <;> rfl
      rw [this, s3_mem]
    have initPair : AtPair n 0 input s4 := by
      refine ⟨by rw [s4_pc, if_pos pos], ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega)⟩
      · rw [s4_regs]; exact s2_x6
      · rw [s4_regs]; simpa using s2_x10
      · rw [s4_regs]; simpa [destination] using s2_x11
      · rw [s4_regs]; simpa using s2_x12
      · intro i; rw [s4_mem]; exact inputs i
    obtain ⟨fin, pairs, done⟩ := copy_pairs access dims initPair (n / 2) (by omega)
    have hfin_eq : 0 + 2 * (n / 2) = n := by omega
    rw [hfin_eq] at done
    exact finish_from_halt fin (1 + 1 + 1 + 1 + 9 * (n / 2)) (by omega)
      (preamble.thenDo h3 |>.thenDo pairs) (by simpa using done.pc) (fun i => done.outputs i i.isLt)
  · have hmod : n % 2 = 1 := by omega
    have hodd_le : n ≤ 15 := by omega
    have ne1 : word 1 ≠ 0#64 := by decide
    have s3_pc : s3.pc = 0x100c := by
      simp [s3, execInstrBr, s2_x5, hmod, ne1, MachineState.setPC, at2,
        show s2.getReg .x0 = 0 from rfl]
    have s3_regs (r : Reg) : s3.getReg r = s2.getReg r := by
      dsimp [s3, execInstrBr]; split <;> simp
    have s3_mem (a : Word) : s3.getMem a = s.getMem a := by
      dsimp [s3, execInstrBr]; split <;> rfl
    let p1 := execInstrBr s3 (.LD .x7 .x10 8)
    let p2 := execInstrBr p1 (.SD .x11 .x7 0)
    let p3 := execInstrBr p2 (.ADD .x10 .x10 .x6)
    let p4 := execInstrBr p3 (.ADDI .x11 .x11 8)
    let p5 := execInstrBr p4 (.ADDI .x12 .x12 (-1))
    let p6 := execInstrBr p5 (.BEQ .x12 .x0 40)

    have pat1 : p1.pc = 0x1010 := by change s3.pc + 4 = _; rw [s3_pc]; rfl
    have pat2 : p2.pc = 0x1014 := by change p1.pc + 4 = _; rw [pat1]; rfl
    have pat3 : p3.pc = 0x1018 := by change p2.pc + 4 = _; rw [pat2]; rfl
    have pat4 : p4.pc = 0x101c := by change p3.pc + 4 = _; rw [pat3]; rfl
    have pat5 : p5.pc = 0x1020 := by change p4.pc + 4 = _; rw [pat4]; rfl

    have s3_x10 : s3.getReg .x10 = word DIMENSION_INPUT_BASE := by rw [s3_regs]; exact s2_x10
    have s3_x11 : s3.getReg .x11 = word (destination n 0) := by rw [s3_regs]; exact s2_x11
    have s3_x6  : s3.getReg .x6  = word (8 * n) := by rw [s3_regs]; exact s2_x6
    have s3_x12 : s3.getReg .x12 = word n := by rw [s3_regs]; exact s2_x12

    have src0 : s3.getReg .x10 + 8 = word (source n 0) := by
      rw [s3_x10]; change word _ + word 8 = _
      rw [← BitVec.ofNat_add]; congr 1
    obtain ⟨sep0, mem0⟩ := address_bounds dims pos pos
    have load0OK : accessValid (s3.getReg .x10 + 8) 8 = true := by
      rw [src0]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
    have store0OK : accessValid (p1.getReg .x11) 8 = true := by
      change accessValid (s3.getReg .x11) 8 = true
      rw [s3_x11]; exact access_word mem0 (destination_aligned _ _)

    have hp1 : GuardedRuns regions image s3 p1 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image s3 3 (.base (.LD .x7 .x10 8)) (by decide) s3_pc rfl)
      · change regions.permits image (s3.getReg .x10 + 8).toNat 8 false = true
        rw [src0]; exact access.load 0 pos
      change (if accessValid (s3.getReg .x10 + 8) 8 then some p1 else none) = _
      rw [load0OK]; rfl
    have hp2 : GuardedRuns regions image p1 p2 1 1 := by
      apply GuardedRuns.ordinary (fetch_of_code image p1 4 (.base (.SD .x11 .x7 0)) (by decide) pat1 rfl)
      · change regions.permits image (p1.getReg .x11 + 0#64).toNat 8 true = true
        rw [BitVec.add_zero]; change regions.permits image (s3.getReg .x11).toNat 8 true = true
        rw [s3_x11]; exact access.store 0 pos
      change (if accessValid (p1.getReg .x11 + 0#64) 8 then some p2 else none) = _
      rw [BitVec.add_zero, store0OK]; rfl
    have hp3 : GuardedRuns regions image p2 p3 1 1 := GuardedRuns.ordinary
      (fetch_of_code image p2 5 (.base (.ADD .x10 .x10 .x6)) (by decide) pat2 rfl) rfl rfl
    have hp4 : GuardedRuns regions image p3 p4 1 1 := GuardedRuns.ordinary
      (fetch_of_code image p3 6 (.base (.ADDI .x11 .x11 8)) (by decide) pat3 rfl) rfl rfl
    have hp5 : GuardedRuns regions image p4 p5 1 1 := GuardedRuns.ordinary
      (fetch_of_code image p4 7 (.base (.ADDI .x12 .x12 (-1))) (by decide) pat4 rfl) rfl rfl
    have hp6 : GuardedRuns regions image p5 p6 1 1 := GuardedRuns.ordinary
      (fetch_of_code image p5 8 (.base (.BEQ .x12 .x0 40)) (by decide) pat5 rfl) rfl rfl
    have afterPeel := preamble.thenDo hp1 |>.thenDo hp2 |>.thenDo hp3 |>.thenDo hp4 |>.thenDo hp5 |>.thenDo hp6

    have p5_x12 : p5.getReg .x12 = word (n - 1) := by
      change s3.getReg .x12 + signExtend12 (-1) = _
      rw [s3_x12, decrement1 pos]
    have p6_regs (r : Reg) : p6.getReg r = p5.getReg r := by
      dsimp [p6, execInstrBr]; split <;> simp
    have p6_mem (a : Word) : p6.getMem a = if a = word (destination n 0) then
        input ⟨0, pos⟩ else s.getMem a := by
      have : p6.getMem a = p2.getMem a := by dsimp [p6, execInstrBr]; split <;> rfl
      rw [this]
      change (s3.setMem (s3.getReg .x11 + 0#64) (s3.getMem (s3.getReg .x10 + 8))).getMem a = _
      rw [readMem_writeMem, BitVec.add_zero, src0, s3_x11, s3_mem, s3_mem, inputs ⟨0, pos⟩]

    by_cases hn1 : n = 1
    · have p6_pc : p6.pc = 0x1048 := by
        simp [p6, execInstrBr, p5_x12, hn1, MachineState.setPC, pat5,
          show p5.getReg .x0 = 0 from rfl, word, signExtend13]
      refine finish_from_halt p6 (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by omega) afterPeel p6_pc ?_
      intro i
      have hi0 : i = ⟨0, pos⟩ := by ext; omega
      rw [hi0, p6_mem, if_pos rfl]
    · have ne0 : word (n - 1) ≠ 0#64 := encoded_ne (by omega) (by decide) (by omega)
      have p6_pc : p6.pc = 0x1024 := by
        simp [p6, execInstrBr, p5_x12, ne0, MachineState.setPC, pat5,
          show p5.getReg .x0 = 0 from rfl]
      have initPair : AtPair n 1 input p6 := by
        refine ⟨by rw [p6_pc, if_pos (by omega)], ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [p6_regs]; exact s3_x6
        · rw [p6_regs]; change s3.getReg .x10 + s3.getReg .x6 = _
          rw [s3_x10, s3_x6, ← BitVec.ofNat_add]; apply congrArg word; ring
        · rw [p6_regs]; change s3.getReg .x11 + word 8 = _
          rw [s3_x11, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
        · rw [p6_regs]; exact p5_x12
        · intro i; rw [p6_mem, if_neg (read_write_separate dims i.isLt pos), inputs]
        · intro i hi1
          have hi0 : i = ⟨0, pos⟩ := by ext; simp; omega
          rw [hi0, p6_mem, if_pos rfl]
      obtain ⟨fin, pairs, done⟩ := copy_pairs access dims initPair ((n - 1) / 2) (by omega)
      have hfin_eq : 1 + 2 * ((n - 1) / 2) = n := by omega
      rw [hfin_eq] at done
      exact finish_from_halt fin (1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 9 * ((n - 1) / 2)) (by omega)
        (afterPeel.thenDo pairs) (by simpa using done.pc) (fun i => done.outputs i i.isLt)

theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 16)
    (S : Nat) (enough : 79 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 4194300 1)
      (some (dimensionRegions p n image S 4194300 1))
    result.exit = .success ∧ riscvDimensionOutput p n 4194300 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 79 := by
  let initial := riscvDimensionInitial p image basis S 4194300 1
  have iw : inputLimbs p = 1 := by interval_cases p <;> decide
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  obtain ⟨succeeded, outputs, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess hn hp S) pos (by omega) enough
    rfl rfl (congrArg word base) rfl (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have ow : outputLimbs p 4194300 1 = 1 := by interval_cases p <;> decide
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, base]
  refine (congrArg BitVec.toInt (outputs i)).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have bits : riscvDimensionEntryBits p ≤ 20 := by
    have : 0 < p := by omega
    interval_cases p <;> decide
  have hpow : 2 ^ riscvDimensionEntryBits p ≤ 2 ^ 20 := Nat.pow_le_pow_right (by omega) bits
  have hlt : (basis i ⟨0, pos⟩).natAbs < 2 ^ 20 := lt_of_lt_of_le entry hpow
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FirstColumnCopy
