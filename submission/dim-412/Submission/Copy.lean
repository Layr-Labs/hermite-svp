import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- 43 instructions, TWO-LEVEL dispatch.  `gamma = 13490190794505968956232081812609907861` is the minimal
integer `ceil (sqrt n * (2^119 - 1))`, so `Nat.log2 gamma = 123` and
`outputLimbs p a b` is NOT a fixed offset of `inputLimbs p`.  The image
therefore dispatches twice: the ABI key `x13 = inputLimbs p` selects the
limb group (largest `il` tested first, so the most expensive body is entered
after two cycles), then where a group spans two output widths a 2-word
`x14 = outputLimbs p a b` test splits it.  Every leaf is a straight-line
first-column copy loop ending in its own successful HALT. -/
def image : Image := ⟨[
  0x00200493,
  0x06968863,
  0x00400493,
  0x02970a63,
  0x00361313,
  0x00853383,
  0x43f3d413,
  0x0075b023,
  0x0085b423,
  0x0085b823,
  0x00650533,
  0x01858593,
  0xfef592e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00361313,
  0x00853383,
  0x43f3d413,
  0x0075b023,
  0x0085b423,
  0x0085b823,
  0x0085bc23,
  0x00650533,
  0x02058593,
  0xfef590e3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00461313,
  0x00853383,
  0x01053403,
  0x43f45493,
  0x0075b023,
  0x0085b423,
  0x0095b823,
  0x0095bc23,
  0x00650533,
  0x02058593,
  0xfcf59ee3,
  0x00100293,
  0x00000513,
  0x00000073
], []⟩

private abbrev word := BitVec.ofNat 64

/-- The sign limb written by an arithmetic shift of the top input limb. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

theorem inLimbs_c0 (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 164) :
    inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c1 (p : Nat) (h1 : 165 ≤ p) (h2 : p ≤ 188) :
    inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_c2 (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 412) :
    inputLimbs p = 2 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_c0 (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 164) :
    outputLimbs p 13490190794505968956232081812609907861 1 = 3 := by
  have hlog : Nat.log2 13490190794505968956232081812609907861 = 123 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem outLimbs_c1 (p : Nat) (h1 : 165 ≤ p) (h2 : p ≤ 188) :
    outputLimbs p 13490190794505968956232081812609907861 1 = 4 := by
  have hlog : Nat.log2 13490190794505968956232081812609907861 = 123 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem outLimbs_c2 (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 412) :
    outputLimbs p 13490190794505968956232081812609907861 1 = 4 := by
  have hlog : Nat.log2 13490190794505968956232081812609907861 = 123 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_le_c0 (p : Nat) (h : p ≤ 164) :
    riscvDimensionEntryBits p ≤ 57 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le_c1 (p : Nat) (h : p ≤ 188) :
    riscvDimensionEntryBits p ≤ 63 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le_c2 (p : Nat) (h : p ≤ 412) :
    riscvDimensionEntryBits p ≤ 119 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega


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

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]


/-! ### `inputLimbs p = 1` (1 ≤ p ≤ 164), 3 output limbs -/
namespace C1_3

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 1 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 1 * n * n) + 24 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    1 * n * i + 1 * n ≤ 1 * n * n := by
  have hstep := Nat.mul_le_mul_left (1 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 412) :
    1 * n * n ≤ 1 * 412 * 412 := Nat.mul_le_mul (by omega) dims

private theorem swap_in (n : Nat) : n * n * 1 = 1 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 412) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 24 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 412 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 412) (hj : j ≤ n) :
    destination n j + 24 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 412 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_aligned0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_aligned0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 1 ≤ p)
    (hhi : p ≤ 164) (hp : p ≤ 412) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 13490190794505968956232081812609907861 1) := by
  have iw : inputLimbs p = 1 := inLimbs_c0 p hlo hhi
  have ow : outputLimbs p 13490190794505968956232081812609907861 1 = 3 := outLimbs_c0 p hlo hhi
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hrow1 : n * i + n ≤ n * n := by simpa using hrow
      have hcomm := swap_in n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 8) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 16) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 412) (hi : i < n) (hj : j < n)
    (ha : a = source n i)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl <;> rcases hb with rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (n index : Nat) (v0 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1014 else 0x1034
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (1 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = signWord (v0 i)
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (v0 i)

/-- 1 x `ld` + `srai x8, x7, 63` - pc 0x1014 → 0x101c. -/
private theorem seg_loads {n index : Nat} {v0 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (row : AtRow n index v0 s) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x101c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x7 = v0 ⟨index, hidx⟩ ∧
      f.getReg .x8 = signWord (v0 ⟨index, hidx⟩) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)
  have pc : s.pc = 0x1014 := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x1018 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x101c := by change s1.pc + 4 = _; rw [at1]; rfl
  have addr0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [addr0]; exact access_word (by omega) (src_aligned0 _ _)
  have got0 : s1.getReg .x7 = v0 ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [addr0]
    exact row.inputs0 ⟨index, hidx⟩
  have signed : s2.getReg .x8 = signWord (v0 ⟨index, hidx⟩) := by
    have reduce : s2.getReg .x8 = BitVec.sshiftRight (s1.getReg .x7) 63 := rfl
    rw [reduce, got0]
  have run0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 5 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [addr0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [ok0]; rfl
  have runS : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 6 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl
  exact ⟨s2, run0 |>.thenDo runS, at2, rfl, got0, signed, rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd` offsets 0..8 - pc 0x101c → 0x1024. -/
private theorem seg_stores_a {n index : Nat} {w0 w1 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (hpc : s.pc = 0x101c)
    (hdst : s.getReg .x11 = word (destination n index))
    (h0 : s.getReg .x7 = w0)
    (h1 : s.getReg .x8 = w1)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1024 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 8) then w1 else
        if a = word (destination n index) then w0 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x7 0)
  let q1 := execInstrBr q0 (.SD .x11 .x8 8)
  have aq0 : q0.pc = 0x1020 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x1024 := by change q0.pc + 4 = _; rw [aq0]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 = word (destination n index) := by
    exact hdst
  have av0 : accessValid (s.getReg .x11) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned0 _ _)
  have ad1 : q0.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 8#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned1 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 7 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, ad0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some q0 else none) = _
    rw [BitVec.add_zero, av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 8 (.base (.SD .x11 .x8 8)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 8#64).toNat 8 true = true
      rw [ad1]; exact access.store1 index hidx
    change (if accessValid (q0.getReg .x11 + 8#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 8#64) (q0.getReg .x8)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w1 from h1]
  change (if a = word (destination n index + 8) then w1 else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, ad0, h0]

/-- `sd` offsets 16..16 - pc 0x1024 → 0x1028. -/
private theorem seg_stores_b {n index : Nat} {w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (hpc : s.pc = 0x1024)
    (hdst : s.getReg .x11 = word (destination n index))
    (h2 : s.getReg .x8 = w2)
    : ∃ f : State, GuardedRuns regions image s f 1 1 ∧ f.pc = 0x1028 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then w2 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x8 16)
  have aq0 : q0.pc = 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have av0 : accessValid (s.getReg .x11 + 16#64) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned2 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 9 (.base (.SD .x11 .x8 16)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [ad0]; exact access.store2 index hidx
    change (if accessValid (s.getReg .x11 + 16#64) 8 then some q0 else none) = _
    rw [av0]; rfl
  refine ⟨q0, st0, aq0, fun _ => rfl, fun a => ?_⟩
  change (s.setMem (s.getReg .x11 + 16#64) (s.getReg .x8)).getMem a = _
  rw [readMem_writeMem, ad0, show s.getReg .x8 = w2 from h2]

/-- `add x10,x10,x6; addi x11,x11,24; bne x11,x15,-32` - pc 0x1028 → 0x1014/0x1034. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 412) (hidx : index < n) (hpc : s.pc = 0x1028)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1014 else 0x1034) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let u1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let u2 := execInstrBr u1 (.ADDI .x11 .x11 24)
  let nxt := execInstrBr u2 (.BNE .x11 .x15 (-28))
  have au1 : u1.pc = 0x102c := by change s.pc + 4 = _; rw [hpc]; rfl
  have au2 : u2.pc = 0x1030 := by change u1.pc + 4 = _; rw [au1]; rfl
  have r1 : GuardedRuns regions image s u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 10 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u1 11 (.base (.ADDI .x11 .x11 24)) (by decide) au1 rfl) rfl rfl
  have r3 : GuardedRuns regions image u2 nxt 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 12 (.base (.BNE .x11 .x15 (-28))) (by decide) au2 rfl) rfl rfl
  have dstNext : u2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 24 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : u2.getReg .x15 = word (destination n n) := hlim
  have nextPC : nxt.pc = if index + 1 < n then 0x1014 else 0x1034 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : u2.getReg .x11 ≠ u2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [nxt, execInstrBr, hne, more, MachineState.setPC, au2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : u2.getReg .x11 = u2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [nxt, execInstrBr, heq, more, MachineState.setPC, au2]
  have nextRegs (r : Reg) : nxt.getReg r = u2.getReg r := by
    dsimp [nxt, execInstrBr]; split <;> simp
  have nextMem (a : Word) : nxt.getMem a = u2.getMem a := by
    dsimp [nxt, execInstrBr]; split <;> simp
  exact ⟨nxt, r1.thenDo r2 |>.thenDo r3, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (row : AtRow n index v0 s) :
    ∃ nxt, GuardedRuns regions image s nxt 8 8 ∧ AtRow n (index + 1) v0 nxt := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  obtain ⟨f1, run1, pc1, g6, gl0, gsg, g10, g11, g15, mem1⟩ :=
    seg_loads access dims hidx row
  obtain ⟨f2, run2, pc2, regs2, mem2⟩ :=
    seg_stores_a (w0 := v0 ⟨index, hidx⟩) (w1 := signWord (v0 ⟨index, hidx⟩))
      access dims hidx pc1 (g11.trans row.dst) gl0 gsg
  obtain ⟨f3, run3, pc3, regs3, mem3⟩ :=
    seg_stores_b (w2 := signWord (v0 ⟨index, hidx⟩))
      access dims hidx pc2 ((regs2 .x11).trans (g11.trans row.dst)) ((regs2 .x8).trans gsg)
  obtain ⟨nxt, runN, pcN, n6, n10, n11, n15, memN⟩ :=
    seg_advance dims hidx pc3
      ((regs3 .x11).trans ((regs2 .x11).trans (g11.trans row.dst)))
      ((regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit)))
  refine ⟨nxt, run1.thenDo run2 |>.thenDo run3 |>.thenDo runN, ?_⟩
  have strideSame : f3.getReg .x6 = word (8 * n) :=
    (regs3 .x6).trans ((regs2 .x6).trans (g6.trans row.stride))
  have srcSame : f3.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (1 * n * index)) :=
    (regs3 .x10).trans ((regs2 .x10).trans (g10.trans row.src))
  have limitSame : f3.getReg .x15 = word (destination n n) :=
    (regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit))
  have nextMem (a : Word) : nxt.getMem a =
      if a = word (destination n index + 16) then signWord (v0 ⟨index, hidx⟩) else
      if a = word (destination n index + 8) then signWord (v0 ⟨index, hidx⟩) else
      if a = word (destination n index) then v0 ⟨index, hidx⟩ else
      s.getMem a := by
    rw [memN a, mem3 a, mem2 a, mem1 a]
  have ne_0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨pcN, ?_, ?_, n11, ?_, ?_, ?_, ?_, ?_⟩
  · exact n6.trans strideSame
  · rw [n10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact n15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx rfl (Or.inr (Or.inr rfl))), if_neg (addr_ne dims i.isLt hidx rfl (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx rfl (Or.inl rfl)), row.inputs0]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_0_2, if_neg ne_0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d2, if_neg d1, if_neg d0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d2, if_neg d1, if_neg d0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d2, if_neg d1, if_neg d0, row.outputs2 i (by omega)]

private theorem copy_rows {n : Nat} {v0 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (initial : AtRow n 0 v0 start) (k : Nat) (hk : k ≤ n) :
    ∃ fin, GuardedRuns regions image start fin (8 * k) (8 * k) ∧
      AtRow n k v0 fin := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨fin, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨fin, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 412)
    (enough : 8 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 1)
    (olimb : s.getReg .x14 = word 3) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    : let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (v0 i)) ∧
      result.cycles = 8 * n + 8 := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 2)
  let b0 := execInstrBr a0 (.BEQ .x13 .x9 (112))
  have aa0 : a0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have r9_0 : a0.getReg .x9 = (2 : Word) := rfl
  have rk_0 : a0.getReg .x13 = word 1 := limb
  have hc0 : a0.getReg .x13 ≠ a0.getReg .x9 := by rw [r9_0, rk_0]; decide
  have ab0 : b0.pc = 0x1008 := by
    simp [b0, execInstrBr, hc0, MachineState.setPC, aa0]
  have b0Regs : ∀ r : Reg, b0.getReg r = a0.getReg r := by
    intro r; dsimp [b0, execInstrBr]; split <;> simp
  have b0Mem : ∀ a : Word, b0.getMem a = a0.getMem a := by
    intro a; dsimp [b0, execInstrBr]; split <;> simp
  let a1 := execInstrBr b0 (.ADDI .x9 .x0 4)
  let b1 := execInstrBr a1 (.BEQ .x14 .x9 (52))
  have aa1 : a1.pc = 0x100c := by change b0.pc + 4 = _; rw [ab0]; rfl
  have r9_1 : a1.getReg .x9 = (4 : Word) := rfl
  have rk_1 : a1.getReg .x14 = word 3 := by
    rw [show a1.getReg .x14 = b0.getReg .x14 from rfl]
    rw [b0Regs, show a0.getReg .x14 = s.getReg .x14 from rfl]
    exact olimb
  have hc1 : a1.getReg .x14 ≠ a1.getReg .x9 := by rw [r9_1, rk_1]; decide
  have ab1 : b1.pc = 0x1010 := by
    simp [b1, execInstrBr, hc1, MachineState.setPC, aa1]
  have b1Regs : ∀ r : Reg, b1.getReg r = a1.getReg r := by
    intro r; dsimp [b1, execInstrBr]; split <;> simp
  have b1Mem : ∀ a : Word, b1.getMem a = a1.getMem a := by
    intro a; dsimp [b1, execInstrBr]; split <;> simp
  let start := execInstrBr b1 (.SLLI .x6 .x12 3)
  have disA0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 2)) (by decide) pc rfl) rfl rfl
  have disB0 : GuardedRuns regions image a0 b0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 1 (.base (.BEQ .x13 .x9 (112))) (by decide) aa0 rfl) rfl rfl
  have disA1 : GuardedRuns regions image b0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b0 2 (.base (.ADDI .x9 .x0 4)) (by decide) ab0 rfl) rfl rfl
  have disB1 : GuardedRuns regions image a1 b1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a1 3 (.base (.BEQ .x14 .x9 (52))) (by decide) aa1 rfl) rfl rfl
  have entry : GuardedRuns regions image b1 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b1 4 (.base (.SLLI .x6 .x12 3)) (by decide) ab1 rfl) rfl rfl
  have atZero : AtRow n 0 v0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change b1.pc + 4 = if 0 < n then _ else _; rw [ab1, if_pos (by omega)]; rfl
    · change b1.getReg .x12 <<< 3 = _
      rw [b1Regs, show a1.getReg .x12 = b0.getReg .x12 from rfl, b0Regs, show a0.getReg .x12 = s.getReg .x12 from rfl]; rw [count, stride_shift]
    · change b1.getReg .x10 = word _
      rw [b1Regs, show a1.getReg .x10 = b0.getReg .x10 from rfl, b0Regs, show a0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change b1.getReg .x11 = word _
      rw [b1Regs, show a1.getReg .x11 = b0.getReg .x11 from rfl, b0Regs, show a0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change b1.getReg .x15 = _
      rw [b1Regs, show a1.getReg .x15 = b0.getReg .x15 from rfl, b0Regs, show a0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change b1.getMem _ = _
      rw [b1Mem, show a1.getMem (word (source n i.val)) = b0.getMem (word (source n i.val)) from rfl, b0Mem, show a0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs0 i
  obtain ⟨fin, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : fin.pc = 0x1034 := by simpa using copied.pc
  let t1 := execInstrBr fin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x1038 := by change fin.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x103c := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image fin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image fin 13 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 14 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := disA0.thenDo disB0 |>.thenDo disA1 |>.thenDo disB1 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 15 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (8 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 8 * n + 1 + 1) + (fuel - (8 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 1 ≤ p)
    (hhi : p ≤ 164) (hp : p ≤ 412) (S : Nat) (enough : 8 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1)
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))
    result.exit = .success ∧ riscvDimensionOutput p n 13490190794505968956232081812609907861 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 8 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1
  have iw : inputLimbs p = 1 := inLimbs_c0 p hlo hhi
  have ow : outputLimbs p 13490190794505968956232081812609907861 1 = 3 := outLimbs_c0 p hlo hhi
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 13490190794505968956232081812609907861 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have init0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 13490190794505968956232081812609907861 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  have olimbKey : initial.getReg .x14 = word 3 := by
    change BitVec.ofNat 64 (outputLimbs p 13490190794505968956232081812609907861 1) = word 3
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0)
    (copyAccess pos hn hlo hhi hp S) pos (by omega) enough limbKey olimbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) init0
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 57 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_c0 p (by omega))
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 57 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 57 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 1 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 1 - 1) ≤ -(2:Int)^57) (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 1 - 1) :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 3 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 1) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 3 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 3 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2)]
  have hmn : (2:Nat) ^ 57 ≤ (2:Nat) ^ (64 * 3 - 1) := by
    first
      | exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      | exact Nat.pow_le_pow_right (by omega) (by omega)
      | exact Nat.pow_le_pow_right (by decide) (by decide)
      | gcongr <;> omega
  have hmono : (2:Int) ^ 57 ≤ (2:Int) ^ (64 * 3 - 1) := by exact_mod_cast hmn
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · refine le_trans ?_ (abs_lt.mp habs).1.le
    first
      | linarith [hmono]
      | simpa using hmono
      | exact neg_le_neg hmono
      | exact Int.neg_le_neg hmono
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 hmono

end C1_3

/-! ### `inputLimbs p = 1` (165 ≤ p ≤ 188), 4 output limbs -/
namespace C1_4

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 1 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 1 * n * n) + 32 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    1 * n * i + 1 * n ≤ 1 * n * n := by
  have hstep := Nat.mul_le_mul_left (1 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 412) :
    1 * n * n ≤ 1 * 412 * 412 := Nat.mul_le_mul (by omega) dims

private theorem swap_in (n : Nat) : n * n * 1 = 1 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 412) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 32 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 412 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 412) (hj : j ≤ n) :
    destination n j + 32 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 412 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_aligned0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_aligned0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 165 ≤ p)
    (hhi : p ≤ 188) (hp : p ≤ 412) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 13490190794505968956232081812609907861 1) := by
  have iw : inputLimbs p = 1 := inLimbs_c1 p hlo hhi
  have ow : outputLimbs p 13490190794505968956232081812609907861 1 = 4 := outLimbs_c1 p hlo hhi
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hrow1 : n * i + n ≤ n * n := by simpa using hrow
      have hcomm := swap_in n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 8) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 16) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 24) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 412) (hi : i < n) (hj : j < n)
    (ha : a = source n i)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (n index : Nat) (v0 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1044 else 0x1068
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (1 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = signWord (v0 i)
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (v0 i)
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v0 i)

/-- 1 x `ld` + `srai x8, x7, 63` - pc 0x1044 → 0x104c. -/
private theorem seg_loads {n index : Nat} {v0 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (row : AtRow n index v0 s) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x104c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x7 = v0 ⟨index, hidx⟩ ∧
      f.getReg .x8 = signWord (v0 ⟨index, hidx⟩) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)
  have pc : s.pc = 0x1044 := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x1048 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x104c := by change s1.pc + 4 = _; rw [at1]; rfl
  have addr0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [addr0]; exact access_word (by omega) (src_aligned0 _ _)
  have got0 : s1.getReg .x7 = v0 ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [addr0]
    exact row.inputs0 ⟨index, hidx⟩
  have signed : s2.getReg .x8 = signWord (v0 ⟨index, hidx⟩) := by
    have reduce : s2.getReg .x8 = BitVec.sshiftRight (s1.getReg .x7) 63 := rfl
    rw [reduce, got0]
  have run0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 17 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [addr0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [ok0]; rfl
  have runS : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 18 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl
  exact ⟨s2, run0 |>.thenDo runS, at2, rfl, got0, signed, rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd` offsets 0..8 - pc 0x104c → 0x1054. -/
private theorem seg_stores_a {n index : Nat} {w0 w1 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (hpc : s.pc = 0x104c)
    (hdst : s.getReg .x11 = word (destination n index))
    (h0 : s.getReg .x7 = w0)
    (h1 : s.getReg .x8 = w1)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1054 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 8) then w1 else
        if a = word (destination n index) then w0 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x7 0)
  let q1 := execInstrBr q0 (.SD .x11 .x8 8)
  have aq0 : q0.pc = 0x1050 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x1054 := by change q0.pc + 4 = _; rw [aq0]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 = word (destination n index) := by
    exact hdst
  have av0 : accessValid (s.getReg .x11) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned0 _ _)
  have ad1 : q0.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 8#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned1 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 19 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, ad0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some q0 else none) = _
    rw [BitVec.add_zero, av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 20 (.base (.SD .x11 .x8 8)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 8#64).toNat 8 true = true
      rw [ad1]; exact access.store1 index hidx
    change (if accessValid (q0.getReg .x11 + 8#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 8#64) (q0.getReg .x8)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w1 from h1]
  change (if a = word (destination n index + 8) then w1 else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, ad0, h0]

/-- `sd` offsets 16..24 - pc 0x1054 → 0x105c. -/
private theorem seg_stores_b {n index : Nat} {w2 w3 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (hpc : s.pc = 0x1054)
    (hdst : s.getReg .x11 = word (destination n index))
    (h2 : s.getReg .x8 = w2)
    (h3 : s.getReg .x8 = w3)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x105c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 24) then w3 else
        if a = word (destination n index + 16) then w2 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x8 16)
  let q1 := execInstrBr q0 (.SD .x11 .x8 24)
  have aq0 : q0.pc = 0x1058 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x105c := by change q0.pc + 4 = _; rw [aq0]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have av0 : accessValid (s.getReg .x11 + 16#64) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned2 _ _)
  have ad1 : q0.getReg .x11 + 24#64 = word (destination n index + 24) := by
    change s.getReg .x11 + 24#64 = _
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 24#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned3 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 21 (.base (.SD .x11 .x8 16)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [ad0]; exact access.store2 index hidx
    change (if accessValid (s.getReg .x11 + 16#64) 8 then some q0 else none) = _
    rw [av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 22 (.base (.SD .x11 .x8 24)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 24#64).toNat 8 true = true
      rw [ad1]; exact access.store3 index hidx
    change (if accessValid (q0.getReg .x11 + 24#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 24#64) (q0.getReg .x8)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w3 from h3]
  change (if a = word (destination n index + 24) then w3 else (s.setMem (s.getReg .x11 + 16#64) (s.getReg .x8)).getMem a) = _
  rw [readMem_writeMem, ad0, show s.getReg .x8 = w2 from h2]

/-- `add x10,x10,x6; addi x11,x11,32; bne x11,x15,-36` - pc 0x105c → 0x1044/0x1068. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 412) (hidx : index < n) (hpc : s.pc = 0x105c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1044 else 0x1068) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let u1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let u2 := execInstrBr u1 (.ADDI .x11 .x11 32)
  let nxt := execInstrBr u2 (.BNE .x11 .x15 (-32))
  have au1 : u1.pc = 0x1060 := by change s.pc + 4 = _; rw [hpc]; rfl
  have au2 : u2.pc = 0x1064 := by change u1.pc + 4 = _; rw [au1]; rfl
  have r1 : GuardedRuns regions image s u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 23 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u1 24 (.base (.ADDI .x11 .x11 32)) (by decide) au1 rfl) rfl rfl
  have r3 : GuardedRuns regions image u2 nxt 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 25 (.base (.BNE .x11 .x15 (-32))) (by decide) au2 rfl) rfl rfl
  have dstNext : u2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 32 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : u2.getReg .x15 = word (destination n n) := hlim
  have nextPC : nxt.pc = if index + 1 < n then 0x1044 else 0x1068 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : u2.getReg .x11 ≠ u2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [nxt, execInstrBr, hne, more, MachineState.setPC, au2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : u2.getReg .x11 = u2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [nxt, execInstrBr, heq, more, MachineState.setPC, au2]
  have nextRegs (r : Reg) : nxt.getReg r = u2.getReg r := by
    dsimp [nxt, execInstrBr]; split <;> simp
  have nextMem (a : Word) : nxt.getMem a = u2.getMem a := by
    dsimp [nxt, execInstrBr]; split <;> simp
  exact ⟨nxt, r1.thenDo r2 |>.thenDo r3, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (row : AtRow n index v0 s) :
    ∃ nxt, GuardedRuns regions image s nxt 9 9 ∧ AtRow n (index + 1) v0 nxt := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  obtain ⟨f1, run1, pc1, g6, gl0, gsg, g10, g11, g15, mem1⟩ :=
    seg_loads access dims hidx row
  obtain ⟨f2, run2, pc2, regs2, mem2⟩ :=
    seg_stores_a (w0 := v0 ⟨index, hidx⟩) (w1 := signWord (v0 ⟨index, hidx⟩))
      access dims hidx pc1 (g11.trans row.dst) gl0 gsg
  obtain ⟨f3, run3, pc3, regs3, mem3⟩ :=
    seg_stores_b (w2 := signWord (v0 ⟨index, hidx⟩)) (w3 := signWord (v0 ⟨index, hidx⟩))
      access dims hidx pc2 ((regs2 .x11).trans (g11.trans row.dst)) ((regs2 .x8).trans gsg) ((regs2 .x8).trans gsg)
  obtain ⟨nxt, runN, pcN, n6, n10, n11, n15, memN⟩ :=
    seg_advance dims hidx pc3
      ((regs3 .x11).trans ((regs2 .x11).trans (g11.trans row.dst)))
      ((regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit)))
  refine ⟨nxt, run1.thenDo run2 |>.thenDo run3 |>.thenDo runN, ?_⟩
  have strideSame : f3.getReg .x6 = word (8 * n) :=
    (regs3 .x6).trans ((regs2 .x6).trans (g6.trans row.stride))
  have srcSame : f3.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (1 * n * index)) :=
    (regs3 .x10).trans ((regs2 .x10).trans (g10.trans row.src))
  have limitSame : f3.getReg .x15 = word (destination n n) :=
    (regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit))
  have nextMem (a : Word) : nxt.getMem a =
      if a = word (destination n index + 24) then signWord (v0 ⟨index, hidx⟩) else
      if a = word (destination n index + 16) then signWord (v0 ⟨index, hidx⟩) else
      if a = word (destination n index + 8) then signWord (v0 ⟨index, hidx⟩) else
      if a = word (destination n index) then v0 ⟨index, hidx⟩ else
      s.getMem a := by
    rw [memN a, mem3 a, mem2 a, mem1 a]
  have ne_0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨pcN, ?_, ?_, n11, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact n6.trans strideSame
  · rw [n10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact n15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx rfl (Or.inr (Or.inr (Or.inr rfl)))), if_neg (addr_ne dims i.isLt hidx rfl (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx rfl (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx rfl (Or.inl rfl)), row.inputs0]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_0_3, if_neg ne_0_2, if_neg ne_0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_1_3, if_neg ne_1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs3 i (by omega)]

private theorem copy_rows {n : Nat} {v0 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (initial : AtRow n 0 v0 start) (k : Nat) (hk : k ≤ n) :
    ∃ fin, GuardedRuns regions image start fin (9 * k) (9 * k) ∧
      AtRow n k v0 fin := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨fin, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨fin, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 412)
    (enough : 9 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 1)
    (olimb : s.getReg .x14 = word 4) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    : let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (v0 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v0 i)) ∧
      result.cycles = 9 * n + 8 := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 2)
  let b0 := execInstrBr a0 (.BEQ .x13 .x9 (112))
  have aa0 : a0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have r9_0 : a0.getReg .x9 = (2 : Word) := rfl
  have rk_0 : a0.getReg .x13 = word 1 := limb
  have hc0 : a0.getReg .x13 ≠ a0.getReg .x9 := by rw [r9_0, rk_0]; decide
  have ab0 : b0.pc = 0x1008 := by
    simp [b0, execInstrBr, hc0, MachineState.setPC, aa0]
  have b0Regs : ∀ r : Reg, b0.getReg r = a0.getReg r := by
    intro r; dsimp [b0, execInstrBr]; split <;> simp
  have b0Mem : ∀ a : Word, b0.getMem a = a0.getMem a := by
    intro a; dsimp [b0, execInstrBr]; split <;> simp
  let a1 := execInstrBr b0 (.ADDI .x9 .x0 4)
  let b1 := execInstrBr a1 (.BEQ .x14 .x9 (52))
  have aa1 : a1.pc = 0x100c := by change b0.pc + 4 = _; rw [ab0]; rfl
  have r9_1 : a1.getReg .x9 = (4 : Word) := rfl
  have rk_1 : a1.getReg .x14 = word 4 := by
    rw [show a1.getReg .x14 = b0.getReg .x14 from rfl]
    rw [b0Regs, show a0.getReg .x14 = s.getReg .x14 from rfl]
    exact olimb
  have hc1 : a1.getReg .x14 = a1.getReg .x9 := by rw [r9_1, rk_1]; rfl
  have ab1 : b1.pc = 0x1040 := by
    simp [b1, execInstrBr, hc1, MachineState.setPC, aa1, signExtend13]
  have b1Regs : ∀ r : Reg, b1.getReg r = a1.getReg r := by
    intro r; dsimp [b1, execInstrBr]; split <;> simp
  have b1Mem : ∀ a : Word, b1.getMem a = a1.getMem a := by
    intro a; dsimp [b1, execInstrBr]; split <;> simp
  let start := execInstrBr b1 (.SLLI .x6 .x12 3)
  have disA0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 2)) (by decide) pc rfl) rfl rfl
  have disB0 : GuardedRuns regions image a0 b0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 1 (.base (.BEQ .x13 .x9 (112))) (by decide) aa0 rfl) rfl rfl
  have disA1 : GuardedRuns regions image b0 a1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b0 2 (.base (.ADDI .x9 .x0 4)) (by decide) ab0 rfl) rfl rfl
  have disB1 : GuardedRuns regions image a1 b1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a1 3 (.base (.BEQ .x14 .x9 (52))) (by decide) aa1 rfl) rfl rfl
  have entry : GuardedRuns regions image b1 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b1 16 (.base (.SLLI .x6 .x12 3)) (by decide) ab1 rfl) rfl rfl
  have atZero : AtRow n 0 v0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change b1.pc + 4 = if 0 < n then _ else _; rw [ab1, if_pos (by omega)]; rfl
    · change b1.getReg .x12 <<< 3 = _
      rw [b1Regs, show a1.getReg .x12 = b0.getReg .x12 from rfl, b0Regs, show a0.getReg .x12 = s.getReg .x12 from rfl]; rw [count, stride_shift]
    · change b1.getReg .x10 = word _
      rw [b1Regs, show a1.getReg .x10 = b0.getReg .x10 from rfl, b0Regs, show a0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change b1.getReg .x11 = word _
      rw [b1Regs, show a1.getReg .x11 = b0.getReg .x11 from rfl, b0Regs, show a0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change b1.getReg .x15 = _
      rw [b1Regs, show a1.getReg .x15 = b0.getReg .x15 from rfl, b0Regs, show a0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change b1.getMem _ = _
      rw [b1Mem, show a1.getMem (word (source n i.val)) = b0.getMem (word (source n i.val)) from rfl, b0Mem, show a0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs0 i
  obtain ⟨fin, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : fin.pc = 0x1068 := by simpa using copied.pc
  let t1 := execInstrBr fin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x106c := by change fin.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x1070 := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image fin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image fin 26 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 27 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := disA0.thenDo disB0 |>.thenDo disA1 |>.thenDo disB1 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 28 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (9 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 9 * n + 1 + 1) + (fuel - (9 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 165 ≤ p)
    (hhi : p ≤ 188) (hp : p ≤ 412) (S : Nat) (enough : 9 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1)
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))
    result.exit = .success ∧ riscvDimensionOutput p n 13490190794505968956232081812609907861 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 9 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1
  have iw : inputLimbs p = 1 := inLimbs_c1 p hlo hhi
  have ow : outputLimbs p 13490190794505968956232081812609907861 1 = 4 := outLimbs_c1 p hlo hhi
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 13490190794505968956232081812609907861 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have init0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 13490190794505968956232081812609907861 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  have olimbKey : initial.getReg .x14 = word 4 := by
    change BitVec.ofNat 64 (outputLimbs p 13490190794505968956232081812609907861 1) = word 4
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0)
    (copyAccess pos hn hlo hhi hp S) pos (by omega) enough limbKey olimbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) init0
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_c1 p (by omega))
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 63 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 63 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 1 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 1 - 1) ≤ -(2:Int)^63) (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 1 - 1) :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 3) = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 1) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 4 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3)]
  have hmn : (2:Nat) ^ 63 ≤ (2:Nat) ^ (64 * 4 - 1) := by
    first
      | exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      | exact Nat.pow_le_pow_right (by omega) (by omega)
      | exact Nat.pow_le_pow_right (by decide) (by decide)
      | gcongr <;> omega
  have hmono : (2:Int) ^ 63 ≤ (2:Int) ^ (64 * 4 - 1) := by exact_mod_cast hmn
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · refine le_trans ?_ (abs_lt.mp habs).1.le
    first
      | linarith [hmono]
      | simpa using hmono
      | exact neg_le_neg hmono
      | exact Int.neg_le_neg hmono
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 hmono

end C1_4

/-! ### `inputLimbs p = 2` (189 ≤ p ≤ 412), 4 output limbs -/
namespace C2_4

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * n) + 32 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    2 * n * i + 2 * n ≤ 2 * n * n := by
  have hstep := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 412) :
    2 * n * n ≤ 2 * 412 * 412 := Nat.mul_le_mul (by omega) dims

private theorem swap_in (n : Nat) : n * n * 2 = 2 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 412) (hi : i < n) (hj : j < n) :
    source n i + 16 ≤ destination n j ∧ destination n j + 32 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 412 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 412) (hj : j ≤ n) :
    destination n j + 32 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 412 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem dst_aligned0 (n row : Nat) : (destination n row) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned1 (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned2 (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned3 (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_aligned0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_aligned1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hhi : p ≤ 412) (hp : p ≤ 412) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 13490190794505968956232081812609907861 1) := by
  have iw : inputLimbs p = 2 := inLimbs_c2 p hlo hhi
  have ow : outputLimbs p 13490190794505968956232081812609907861 1 = 4 := outLimbs_c2 p hlo hhi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_in n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_in n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 8) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 16) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 13490190794505968956232081812609907861 1) (destination n i + 24) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 412) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) : word n <<< 4 = word (16 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 16 = word (16 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (n index : Nat) (v0 : Fin n → Word) (v1 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1078 else 0x10a0
  stride : s.getReg .x6 = word (16 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (v1 i)
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v1 i)

/-- 2 x `ld` + `srai x9, x8, 63` - pc 0x1078 → 0x1084. -/
private theorem seg_loads {n index : Nat} {v0 v1 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (row : AtRow n index v0 v1 s) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1084 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x7 = v0 ⟨index, hidx⟩ ∧
      f.getReg .x8 = v1 ⟨index, hidx⟩ ∧
      f.getReg .x9 = signWord (v1 ⟨index, hidx⟩) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.SRAI .x9 .x8 63)
  have pc : s.pc = 0x1078 := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x107c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1080 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1084 := by change s2.pc + 4 = _; rw [at2]; rfl
  have addr0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have addr1 : s1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [row.src]
    change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [addr0]; exact access_word (by omega) (src_aligned0 _ _)
  have ok1 : accessValid (s1.getReg .x10 + 16) 8 = true := by
    rw [addr1]; exact access_word (by omega) (src_aligned1 _ _)
  have got0 : s1.getReg .x7 = v0 ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [addr0]
    exact row.inputs0 ⟨index, hidx⟩
  have got1 : s2.getReg .x8 = v1 ⟨index, hidx⟩ := by
    change s1.getMem (s1.getReg .x10 + 16) = _
    rw [addr1]
    change s.getMem (word (source n index + 8)) = _
    exact row.inputs1 ⟨index, hidx⟩
  have signed : s3.getReg .x9 = signWord (v1 ⟨index, hidx⟩) := by
    have reduce : s3.getReg .x9 = BitVec.sshiftRight (s2.getReg .x8) 63 := rfl
    rw [reduce, got1]
  have run0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 30 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [addr0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 31 (.base (.LD .x8 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x10 + 16).toNat 8 false = true
      rw [addr1]; exact access.load1 index hidx
    change (if accessValid (s1.getReg .x10 + 16) 8 then some s2 else none) = _
    rw [ok1]; rfl
  have runS : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 32 (.base (.SRAI .x9 .x8 63)) (by decide) at2 rfl) rfl rfl
  exact ⟨s3, run0 |>.thenDo run1 |>.thenDo runS, at3, rfl, got0, got1, signed, rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd` offsets 0..8 - pc 0x1084 → 0x108c. -/
private theorem seg_stores_a {n index : Nat} {w0 w1 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (hpc : s.pc = 0x1084)
    (hdst : s.getReg .x11 = word (destination n index))
    (h0 : s.getReg .x7 = w0)
    (h1 : s.getReg .x8 = w1)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x108c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 8) then w1 else
        if a = word (destination n index) then w0 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x7 0)
  let q1 := execInstrBr q0 (.SD .x11 .x8 8)
  have aq0 : q0.pc = 0x1088 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x108c := by change q0.pc + 4 = _; rw [aq0]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 = word (destination n index) := by
    exact hdst
  have av0 : accessValid (s.getReg .x11) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned0 _ _)
  have ad1 : q0.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 8#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned1 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 33 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, ad0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some q0 else none) = _
    rw [BitVec.add_zero, av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 34 (.base (.SD .x11 .x8 8)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 8#64).toNat 8 true = true
      rw [ad1]; exact access.store1 index hidx
    change (if accessValid (q0.getReg .x11 + 8#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 8#64) (q0.getReg .x8)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w1 from h1]
  change (if a = word (destination n index + 8) then w1 else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, ad0, h0]

/-- `sd` offsets 16..24 - pc 0x108c → 0x1094. -/
private theorem seg_stores_b {n index : Nat} {w2 w3 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (hpc : s.pc = 0x108c)
    (hdst : s.getReg .x11 = word (destination n index))
    (h2 : s.getReg .x9 = w2)
    (h3 : s.getReg .x9 = w3)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1094 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 24) then w3 else
        if a = word (destination n index + 16) then w2 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x9 16)
  let q1 := execInstrBr q0 (.SD .x11 .x9 24)
  have aq0 : q0.pc = 0x1090 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x1094 := by change q0.pc + 4 = _; rw [aq0]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have av0 : accessValid (s.getReg .x11 + 16#64) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned2 _ _)
  have ad1 : q0.getReg .x11 + 24#64 = word (destination n index + 24) := by
    change s.getReg .x11 + 24#64 = _
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 24#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned3 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 35 (.base (.SD .x11 .x9 16)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [ad0]; exact access.store2 index hidx
    change (if accessValid (s.getReg .x11 + 16#64) 8 then some q0 else none) = _
    rw [av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 36 (.base (.SD .x11 .x9 24)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 24#64).toNat 8 true = true
      rw [ad1]; exact access.store3 index hidx
    change (if accessValid (q0.getReg .x11 + 24#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 24#64) (q0.getReg .x9)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x9 = w3 from h3]
  change (if a = word (destination n index + 24) then w3 else (s.setMem (s.getReg .x11 + 16#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, ad0, show s.getReg .x9 = w2 from h2]

/-- `add x10,x10,x6; addi x11,x11,32; bne x11,x15,-40` - pc 0x1094 → 0x1078/0x10a0. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 412) (hidx : index < n) (hpc : s.pc = 0x1094)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1078 else 0x10a0) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let u1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let u2 := execInstrBr u1 (.ADDI .x11 .x11 32)
  let nxt := execInstrBr u2 (.BNE .x11 .x15 (-36))
  have au1 : u1.pc = 0x1098 := by change s.pc + 4 = _; rw [hpc]; rfl
  have au2 : u2.pc = 0x109c := by change u1.pc + 4 = _; rw [au1]; rfl
  have r1 : GuardedRuns regions image s u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 37 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u1 38 (.base (.ADDI .x11 .x11 32)) (by decide) au1 rfl) rfl rfl
  have r3 : GuardedRuns regions image u2 nxt 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 39 (.base (.BNE .x11 .x15 (-36))) (by decide) au2 rfl) rfl rfl
  have dstNext : u2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 32 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : u2.getReg .x15 = word (destination n n) := hlim
  have nextPC : nxt.pc = if index + 1 < n then 0x1078 else 0x10a0 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : u2.getReg .x11 ≠ u2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [nxt, execInstrBr, hne, more, MachineState.setPC, au2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : u2.getReg .x11 = u2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [nxt, execInstrBr, heq, more, MachineState.setPC, au2]
  have nextRegs (r : Reg) : nxt.getReg r = u2.getReg r := by
    dsimp [nxt, execInstrBr]; split <;> simp
  have nextMem (a : Word) : nxt.getMem a = u2.getMem a := by
    dsimp [nxt, execInstrBr]; split <;> simp
  exact ⟨nxt, r1.thenDo r2 |>.thenDo r3, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {v0 v1 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (hidx : index < n) (row : AtRow n index v0 v1 s) :
    ∃ nxt, GuardedRuns regions image s nxt 10 10 ∧ AtRow n (index + 1) v0 v1 nxt := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  obtain ⟨f1, run1, pc1, g6, gl0, gl1, gsg, g10, g11, g15, mem1⟩ :=
    seg_loads access dims hidx row
  obtain ⟨f2, run2, pc2, regs2, mem2⟩ :=
    seg_stores_a (w0 := v0 ⟨index, hidx⟩) (w1 := v1 ⟨index, hidx⟩)
      access dims hidx pc1 (g11.trans row.dst) gl0 gl1
  obtain ⟨f3, run3, pc3, regs3, mem3⟩ :=
    seg_stores_b (w2 := signWord (v1 ⟨index, hidx⟩)) (w3 := signWord (v1 ⟨index, hidx⟩))
      access dims hidx pc2 ((regs2 .x11).trans (g11.trans row.dst)) ((regs2 .x9).trans gsg) ((regs2 .x9).trans gsg)
  obtain ⟨nxt, runN, pcN, n6, n10, n11, n15, memN⟩ :=
    seg_advance dims hidx pc3
      ((regs3 .x11).trans ((regs2 .x11).trans (g11.trans row.dst)))
      ((regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit)))
  refine ⟨nxt, run1.thenDo run2 |>.thenDo run3 |>.thenDo runN, ?_⟩
  have strideSame : f3.getReg .x6 = word (16 * n) :=
    (regs3 .x6).trans ((regs2 .x6).trans (g6.trans row.stride))
  have srcSame : f3.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)) :=
    (regs3 .x10).trans ((regs2 .x10).trans (g10.trans row.src))
  have limitSame : f3.getReg .x15 = word (destination n n) :=
    (regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit))
  have nextMem (a : Word) : nxt.getMem a =
      if a = word (destination n index + 24) then signWord (v1 ⟨index, hidx⟩) else
      if a = word (destination n index + 16) then signWord (v1 ⟨index, hidx⟩) else
      if a = word (destination n index + 8) then v1 ⟨index, hidx⟩ else
      if a = word (destination n index) then v0 ⟨index, hidx⟩ else
      s.getMem a := by
    rw [memN a, mem3 a, mem2 a, mem1 a]
  have ne_0_1 : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_0_2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_0_3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨pcN, ?_, ?_, n11, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact n6.trans strideSame
  · rw [n10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact n15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)), row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inr rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inl rfl)), row.inputs1]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_0_3, if_neg ne_0_2, if_neg ne_0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_1_3, if_neg ne_1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs3 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 412)
    (initial : AtRow n 0 v0 v1 start) (k : Nat) (hk : k ≤ n) :
    ∃ fin, GuardedRuns regions image start fin (10 * k) (10 * k) ∧
      AtRow n k v0 v1 fin := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨fin, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨fin, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 : Fin n → Word) (v1 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 412)
    (enough : 10 * n + 6 ≤ fuel)
    (limb : s.getReg .x13 = word 2)
    (olimb : s.getReg .x14 = word 4) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    : let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (v1 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v1 i)) ∧
      result.cycles = 10 * n + 6 := by
  let a0 := execInstrBr s (.ADDI .x9 .x0 2)
  let b0 := execInstrBr a0 (.BEQ .x13 .x9 (112))
  have aa0 : a0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have r9_0 : a0.getReg .x9 = (2 : Word) := rfl
  have rk_0 : a0.getReg .x13 = word 2 := limb
  have hc0 : a0.getReg .x13 = a0.getReg .x9 := by rw [r9_0, rk_0]; rfl
  have ab0 : b0.pc = 0x1074 := by
    simp [b0, execInstrBr, hc0, MachineState.setPC, aa0, signExtend13]
  have b0Regs : ∀ r : Reg, b0.getReg r = a0.getReg r := by
    intro r; dsimp [b0, execInstrBr]; split <;> simp
  have b0Mem : ∀ a : Word, b0.getMem a = a0.getMem a := by
    intro a; dsimp [b0, execInstrBr]; split <;> simp
  let start := execInstrBr b0 (.SLLI .x6 .x12 4)
  have disA0 : GuardedRuns regions image s a0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 2)) (by decide) pc rfl) rfl rfl
  have disB0 : GuardedRuns regions image a0 b0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image a0 1 (.base (.BEQ .x13 .x9 (112))) (by decide) aa0 rfl) rfl rfl
  have entry : GuardedRuns regions image b0 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image b0 29 (.base (.SLLI .x6 .x12 4)) (by decide) ab0 rfl) rfl rfl
  have atZero : AtRow n 0 v0 v1 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change b0.pc + 4 = if 0 < n then _ else _; rw [ab0, if_pos (by omega)]; rfl
    · change b0.getReg .x12 <<< 4 = _
      rw [b0Regs, show a0.getReg .x12 = s.getReg .x12 from rfl]; rw [count, stride_shift]
    · change b0.getReg .x10 = word _
      rw [b0Regs, show a0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change b0.getReg .x11 = word _
      rw [b0Regs, show a0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change b0.getReg .x15 = _
      rw [b0Regs, show a0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change b0.getMem _ = _
      rw [b0Mem, show a0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs0 i
    · intro i; change b0.getMem _ = _
      rw [b0Mem, show a0.getMem (word (source n i.val + 8)) = s.getMem (word (source n i.val + 8)) from rfl]
      exact inputs1 i
  obtain ⟨fin, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : fin.pc = 0x10a0 := by simpa using copied.pc
  let t1 := execInstrBr fin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x10a4 := by change fin.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x10a8 := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image fin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image fin 40 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 41 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := disA0.thenDo disB0 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 42 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (10 * n + 6))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 10 * n + 1 + 1) + (fuel - (10 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hhi : p ≤ 412) (hp : p ≤ 412) (S : Nat) (enough : 10 * n + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1)
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))
    result.exit = .success ∧ riscvDimensionOutput p n 13490190794505968956232081812609907861 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 10 * n + 6 := by
  let initial := riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1
  have iw : inputLimbs p = 2 := inLimbs_c2 p hlo hhi
  have ow : outputLimbs p 13490190794505968956232081812609907861 1 = 4 := outLimbs_c2 p hlo hhi
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 13490190794505968956232081812609907861 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have init0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 13490190794505968956232081812609907861 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have init1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 13490190794505968956232081812609907861 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1) = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 2 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 2
    rw [iw]
  have olimbKey : initial.getReg .x14 = word 4 := by
    change BitVec.ofNat 64 (outputLimbs p 13490190794505968956232081812609907861 1) = word 4
    rw [ow]
  obtain ⟨succeeded, out0, out1, out2, out3, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1)
    (copyAccess pos hn hlo hhi hp S) pos (by omega) enough limbKey olimbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) init0 init1
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 119 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_c2 p (by omega))
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 119 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 119 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 2 - 1) ≤ -(2:Int)^119) (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 2 - 1) :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 4 + 3) = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 4 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3)]
  have hmn : (2:Nat) ^ 119 ≤ (2:Nat) ^ (64 * 4 - 1) := by
    first
      | exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      | exact Nat.pow_le_pow_right (by omega) (by omega)
      | exact Nat.pow_le_pow_right (by decide) (by decide)
      | gcongr <;> omega
  have hmono : (2:Int) ^ 119 ≤ (2:Int) ^ (64 * 4 - 1) := by exact_mod_cast hmn
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · refine le_trans ?_ (abs_lt.mp habs).1.le
    first
      | linarith [hmono]
      | simpa using hmono
      | exact neg_le_neg hmono
      | exact Int.neg_le_neg hmono
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 hmono

end C2_4


/-- The two-level dispatch covers every admitted `p` through `412`. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 412)
    (S : Nat) (enough : 10 * p + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 13490190794505968956232081812609907861 1)
      (some (dimensionRegions p n image S 13490190794505968956232081812609907861 1))
    result.exit = .success ∧ riscvDimensionOutput p n 13490190794505968956232081812609907861 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 10 * p + 6 := by
  by_cases hb0 : p ≤ 164
  · obtain ⟨halted, out, cyc⟩ := C1_3.solve basis pos hn (by omega) (by omega) hp S
      (show 8 * n + 8 ≤ W by omega) input
    exact ⟨halted, out, by omega⟩
  · 
    by_cases hb1 : p ≤ 188
    · obtain ⟨halted, out, cyc⟩ := C1_4.solve basis pos hn (by omega) (by omega) hp S
        (show 9 * n + 8 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩
    · 
      obtain ⟨halted, out, cyc⟩ := C2_4.solve basis pos hn (by omega) (by omega) hp S
        (show 10 * n + 6 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩

end HermiteSVP.FirstColumnCopy