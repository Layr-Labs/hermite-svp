import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- 51 instructions.  Two `BEQ`s dispatch on the ABI-supplied input-limb key
`x13`, testing `il = 3` first so the most expensive body is reached in two
cycles.  The aligned gamma `2^181` is the unique alignment with
`Nat.log2 (ceil gamma) = 181`, which makes `outputLimbs p a b` equal
`inputLimbs p + 3` for EVERY admitted `p`, so the dispatch selects between
three straight-line first-column copy loops with no further case analysis.
Each path ends in its own successful HALT. -/
def image : Image := ⟨[
  0x00300493,
  0x06968e63,
  0x00200493,
  0x02968c63,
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
  0x0295b023,
  0x00650533,
  0x02858593,
  0xfcf59ce3,
  0x00100293,
  0x00000513,
  0x00000073,
  0x00361313,
  0x00461713,
  0x00e30333,
  0x00853383,
  0x01053403,
  0x01853483,
  0x43f4d713,
  0x0075b023,
  0x0085b423,
  0x0095b823,
  0x00e5bc23,
  0x02e5b023,
  0x02e5b423,
  0x00650533,
  0x03058593,
  0xfcf598e3,
  0x00100293,
  0x00000513,
  0x00000073
], []⟩

private abbrev word := BitVec.ofNat 64

/-- The sign limb written by an arithmetic shift of the top input limb. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

theorem inLimbs_1 (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) : inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_2 (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 444) : inputLimbs p = 2 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_3 (p : Nat) (h1 : 445 ≤ p) (h2 : p ≤ 555) : inputLimbs p = 3 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_1 (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) :
    outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 4 := by
  have hlog : Nat.log2 3064991081731777716716694054300618367237478244367204352 = 181 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem outLimbs_2 (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 444) :
    outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 5 := by
  have hlog : Nat.log2 3064991081731777716716694054300618367237478244367204352 = 181 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem outLimbs_3 (p : Nat) (h1 : 445 ≤ p) (h2 : p ≤ 555) :
    outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 6 := by
  have hlog : Nat.log2 3064991081731777716716694054300618367237478244367204352 = 181 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_le (p : Nat) (h : p ≤ 555) : riscvDimensionEntryBits p ≤ 155 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le_188 (p : Nat) (h : p ≤ 188) : riscvDimensionEntryBits p ≤ 63 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le_444 (p : Nat) (h : p ≤ 444) : riscvDimensionEntryBits p ≤ 127 := by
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


/-! ### `inputLimbs p = 1` (1 ≤ p ≤ 188), 4 output limbs -/
namespace C1

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 1 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 1 * n * n) + 32 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    1 * n * i + 1 * n ≤ 1 * n * n := by
  have hstep := Nat.mul_le_mul_left (1 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 555) :
    1 * n * n ≤ 1 * 555 * 555 := Nat.mul_le_mul (by omega) dims

private theorem swap_in (n : Nat) : n * n * 1 = 1 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 555) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 32 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 555 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 555) (hj : j ≤ n) :
    destination n j + 32 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 555 := by omega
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

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 1 ≤ p)
    (hhi : p ≤ 188) (hp : p ≤ 555) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1) := by
  have iw : inputLimbs p = 1 := inLimbs_1 p hlo hhi
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 4 := outLimbs_1 p hlo hhi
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 8) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 16) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 24) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 555) (hi : i < n) (hj : j < n)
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
  pc : s.pc = if index < n then 0x1014 else 0x1038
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

/-- 1 x `ld` + `srai x8, x7, 63` - pc 0x1014 → 0x101c. -/
private theorem seg_loads {n index : Nat} {v0 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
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

/-- `sd` offsets 16..24 - pc 0x1024 → 0x102c. -/
private theorem seg_stores_b {n index : Nat} {w2 w3 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (hpc : s.pc = 0x1024)
    (hdst : s.getReg .x11 = word (destination n index))
    (h2 : s.getReg .x8 = w2)
    (h3 : s.getReg .x8 = w3)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x102c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 24) then w3 else
        if a = word (destination n index + 16) then w2 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x8 16)
  let q1 := execInstrBr q0 (.SD .x11 .x8 24)
  have aq0 : q0.pc = 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x102c := by change q0.pc + 4 = _; rw [aq0]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 9 (.base (.SD .x11 .x8 16)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [ad0]; exact access.store2 index hidx
    change (if accessValid (s.getReg .x11 + 16#64) 8 then some q0 else none) = _
    rw [av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 10 (.base (.SD .x11 .x8 24)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 24#64).toNat 8 true = true
      rw [ad1]; exact access.store3 index hidx
    change (if accessValid (q0.getReg .x11 + 24#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 24#64) (q0.getReg .x8)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w3 from h3]
  change (if a = word (destination n index + 24) then w3 else (s.setMem (s.getReg .x11 + 16#64) (s.getReg .x8)).getMem a) = _
  rw [readMem_writeMem, ad0, show s.getReg .x8 = w2 from h2]

/-- `add x10,x10,x6; addi x11,x11,32; bne x11,x15,-36` - pc 0x102c → 0x1014/0x1038. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 555) (hidx : index < n) (hpc : s.pc = 0x102c)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1014 else 0x1038) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let u1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let u2 := execInstrBr u1 (.ADDI .x11 .x11 32)
  let nxt := execInstrBr u2 (.BNE .x11 .x15 (-32))
  have au1 : u1.pc = 0x1030 := by change s.pc + 4 = _; rw [hpc]; rfl
  have au2 : u2.pc = 0x1034 := by change u1.pc + 4 = _; rw [au1]; rfl
  have r1 : GuardedRuns regions image s u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 11 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u1 12 (.base (.ADDI .x11 .x11 32)) (by decide) au1 rfl) rfl rfl
  have r3 : GuardedRuns regions image u2 nxt 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 13 (.base (.BNE .x11 .x15 (-32))) (by decide) au2 rfl) rfl rfl
  have dstNext : u2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 32 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : u2.getReg .x15 = word (destination n n) := hlim
  have nextPC : nxt.pc = if index + 1 < n then 0x1014 else 0x1038 := by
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 555)
    (enough : 9 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 1) (pc : s.pc = 0x1000)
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
  let d0 := execInstrBr s (.ADDI .x9 .x0 3)
  let d1 := execInstrBr d0 (.BEQ .x13 .x9 124)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (3 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 1 := limb
  have hc : d0.getReg .x13 ≠ d0.getReg .x9 := by rw [reg9, reg13]; decide
  have atd1 : d1.pc = 0x1008 := by
    simp [d1, execInstrBr, hc, MachineState.setPC, atd0]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  let d2 := execInstrBr d1 (.ADDI .x9 .x0 2)
  let d3 := execInstrBr d2 (.BEQ .x13 .x9 56)
  have atd2 : d2.pc = 0x100c := by change d1.pc + 4 = _; rw [atd1]; rfl
  have reg9b : d2.getReg .x9 = (2 : Word) := rfl
  have reg13b : d2.getReg .x13 = word 1 := by
    change d1.getReg .x13 = _; rw [d1Regs]; exact limb
  have hc2 : d2.getReg .x13 ≠ d2.getReg .x9 := by rw [reg9b, reg13b]; decide
  have atd3 : d3.pc = 0x1010 := by
    simp [d3, execInstrBr, hc2, MachineState.setPC, atd2]
  have d3Regs : ∀ r : Reg, d3.getReg r = d2.getReg r := by
    intro r; dsimp [d3, execInstrBr]; split <;> simp
  have d3Mem : ∀ a : Word, d3.getMem a = d2.getMem a := by
    intro a; dsimp [d3, execInstrBr]; split <;> simp
  let start := execInstrBr d3 (.SLLI .x6 .x12 3)
  have dis0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 3)) (by decide) pc rfl) rfl rfl
  have dis1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BEQ .x13 .x9 124)) (by decide) atd0 rfl) rfl rfl
  have dis2 : GuardedRuns regions image d1 d2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 2 (.base (.ADDI .x9 .x0 2)) (by decide) atd1 rfl) rfl rfl
  have dis3 : GuardedRuns regions image d2 d3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d2 3 (.base (.BEQ .x13 .x9 56)) (by decide) atd2 rfl) rfl rfl
  have entry : GuardedRuns regions image d3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d3 4 (.base (.SLLI .x6 .x12 3)) (by decide) atd3 rfl) rfl rfl
  have atZero : AtRow n 0 v0 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change d3.pc + 4 = if 0 < n then _ else _; rw [atd3, if_pos (by omega)]; rfl
    · change d3.getReg .x12 <<< 3 = _
      rw [d3Regs, show d2.getReg .x12 = d1.getReg .x12 from rfl, d1Regs, show d0.getReg .x12 = s.getReg .x12 from rfl]; rw [count, stride_shift]
    · change d3.getReg .x10 = word _
      rw [d3Regs, show d2.getReg .x10 = d1.getReg .x10 from rfl, d1Regs, show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d3.getReg .x11 = word _
      rw [d3Regs, show d2.getReg .x11 = d1.getReg .x11 from rfl, d1Regs, show d0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change d3.getReg .x15 = _
      rw [d3Regs, show d2.getReg .x15 = d1.getReg .x15 from rfl, d1Regs, show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d3.getMem _ = _
      rw [d3Mem, show d2.getMem (word (source n i.val)) = d1.getMem (word (source n i.val)) from rfl, d1Mem, show d0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs0 i
  obtain ⟨fin, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : fin.pc = 0x1038 := by simpa using copied.pc
  let t1 := execInstrBr fin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x103c := by change fin.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x1040 := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image fin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image fin 14 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 15 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := dis0.thenDo dis1 |>.thenDo dis2 |>.thenDo dis3 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 16 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (9 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 9 * n + 1 + 1) + (fuel - (9 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 1 ≤ p)
    (hhi : p ≤ 188) (hp : p ≤ 555) (S : Nat) (enough : 9 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 9 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1
  have iw : inputLimbs p = 1 := inLimbs_1 p hlo hhi
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 4 := outLimbs_1 p hlo hhi
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 3064991081731777716716694054300618367237478244367204352 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have init0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  obtain ⟨succeeded, out0, out1, out2, out3, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0)
    (copyAccess pos hn hlo hhi hp S) pos (by omega) enough limbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) init0
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_188 p (by omega))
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
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 1) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 1) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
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

end C1

/-! ### `inputLimbs p = 2` (189 ≤ p ≤ 444), 5 output limbs -/
namespace C2

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * n) + 40 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    2 * n * i + 2 * n ≤ 2 * n * n := by
  have hstep := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 555) :
    2 * n * n ≤ 2 * 555 * 555 := Nat.mul_le_mul (by omega) dims

private theorem swap_in (n : Nat) : n * n * 2 = 2 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 555) (hi : i < n) (hj : j < n) :
    source n i + 16 ≤ destination n j ∧ destination n j + 40 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 555 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 555) (hj : j ≤ n) :
    destination n j + 40 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 555 := by omega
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

private theorem dst_aligned4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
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
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hhi : p ≤ 444) (hp : p ≤ 555) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1) := by
  have iw : inputLimbs p = 2 := inLimbs_2 p hlo hhi
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 5 := outLimbs_2 p hlo hhi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 8) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 16) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 24) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 32) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 555) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) : word n <<< 4 = word (16 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 16 = word (16 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

private structure AtRow (n index : Nat) (v0 : Fin n → Word) (v1 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1048 else 0x1074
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
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v1 i)

/-- 2 x `ld` + `srai x9, x8, 63` - pc 0x1048 → 0x1054. -/
private theorem seg_loads {n index : Nat} {v0 v1 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (row : AtRow n index v0 v1 s) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1054 ∧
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
  have pc : s.pc = 0x1048 := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x104c := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1050 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1054 := by change s2.pc + 4 = _; rw [at2]; rfl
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
    apply GuardedRuns.ordinary (fetch_of_code image s 18 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [addr0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 19 (.base (.LD .x8 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x10 + 16).toNat 8 false = true
      rw [addr1]; exact access.load1 index hidx
    change (if accessValid (s1.getReg .x10 + 16) 8 then some s2 else none) = _
    rw [ok1]; rfl
  have runS : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 20 (.base (.SRAI .x9 .x8 63)) (by decide) at2 rfl) rfl rfl
  exact ⟨s3, run0 |>.thenDo run1 |>.thenDo runS, at3, rfl, got0, got1, signed, rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd` offsets 0..16 - pc 0x1054 → 0x1060. -/
private theorem seg_stores_a {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (hpc : s.pc = 0x1054)
    (hdst : s.getReg .x11 = word (destination n index))
    (h0 : s.getReg .x7 = w0)
    (h1 : s.getReg .x8 = w1)
    (h2 : s.getReg .x9 = w2)
    : ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x1060 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then w2 else
        if a = word (destination n index + 8) then w1 else
        if a = word (destination n index) then w0 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x7 0)
  let q1 := execInstrBr q0 (.SD .x11 .x8 8)
  let q2 := execInstrBr q1 (.SD .x11 .x9 16)
  have aq0 : q0.pc = 0x1058 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x105c := by change q0.pc + 4 = _; rw [aq0]; rfl
  have aq2 : q2.pc = 0x1060 := by change q1.pc + 4 = _; rw [aq1]; rfl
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
  have ad2 : q1.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have av2 : accessValid (q1.getReg .x11 + 16#64) 8 = true := by
    rw [ad2]; exact access_word (by omega) (dst_aligned2 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 21 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, ad0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some q0 else none) = _
    rw [BitVec.add_zero, av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 22 (.base (.SD .x11 .x8 8)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 8#64).toNat 8 true = true
      rw [ad1]; exact access.store1 index hidx
    change (if accessValid (q0.getReg .x11 + 8#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  have st2 : GuardedRuns regions image q1 q2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q1 23 (.base (.SD .x11 .x9 16)) (by decide) aq1 rfl)
    · change regions.permits image (q1.getReg .x11 + 16#64).toNat 8 true = true
      rw [ad2]; exact access.store2 index hidx
    change (if accessValid (q1.getReg .x11 + 16#64) 8 then some q2 else none) = _
    rw [av2]; rfl
  refine ⟨q2, st0 |>.thenDo st1 |>.thenDo st2, aq2, fun _ => rfl, fun a => ?_⟩
  change (q1.setMem (q1.getReg .x11 + 16#64) (q1.getReg .x9)).getMem a = _
  rw [readMem_writeMem, ad2, show q1.getReg .x9 = w2 from h2]
  change (if a = word (destination n index + 16) then w2 else (q0.setMem (q0.getReg .x11 + 8#64) (q0.getReg .x8)).getMem a) = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w1 from h1]
  change (if a = word (destination n index + 16) then w2 else if a = word (destination n index + 8) then w1 else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, ad0, h0]

/-- `sd` offsets 24..32 - pc 0x1060 → 0x1068. -/
private theorem seg_stores_b {n index : Nat} {w3 w4 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (hpc : s.pc = 0x1060)
    (hdst : s.getReg .x11 = word (destination n index))
    (h3 : s.getReg .x9 = w3)
    (h4 : s.getReg .x9 = w4)
    : ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1068 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 32) then w4 else
        if a = word (destination n index + 24) then w3 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x9 24)
  let q1 := execInstrBr q0 (.SD .x11 .x9 32)
  have aq0 : q0.pc = 0x1064 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x1068 := by change q0.pc + 4 = _; rw [aq0]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    change s.getReg .x11 + 24#64 = _
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have av0 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned3 _ _)
  have ad1 : q0.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 32#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned4 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 24 (.base (.SD .x11 .x9 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [ad0]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some q0 else none) = _
    rw [av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 25 (.base (.SD .x11 .x9 32)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 32#64).toNat 8 true = true
      rw [ad1]; exact access.store4 index hidx
    change (if accessValid (q0.getReg .x11 + 32#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  refine ⟨q1, st0 |>.thenDo st1, aq1, fun _ => rfl, fun a => ?_⟩
  change (q0.setMem (q0.getReg .x11 + 32#64) (q0.getReg .x9)).getMem a = _
  rw [readMem_writeMem, ad1, show q0.getReg .x9 = w4 from h4]
  change (if a = word (destination n index + 32) then w4 else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, ad0, show s.getReg .x9 = w3 from h3]

/-- `add x10,x10,x6; addi x11,x11,40; bne x11,x15,-44` - pc 0x1068 → 0x1048/0x1074. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 555) (hidx : index < n) (hpc : s.pc = 0x1068)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1048 else 0x1074) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let u1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let u2 := execInstrBr u1 (.ADDI .x11 .x11 40)
  let nxt := execInstrBr u2 (.BNE .x11 .x15 (-40))
  have au1 : u1.pc = 0x106c := by change s.pc + 4 = _; rw [hpc]; rfl
  have au2 : u2.pc = 0x1070 := by change u1.pc + 4 = _; rw [au1]; rfl
  have r1 : GuardedRuns regions image s u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 26 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u1 27 (.base (.ADDI .x11 .x11 40)) (by decide) au1 rfl) rfl rfl
  have r3 : GuardedRuns regions image u2 nxt 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 28 (.base (.BNE .x11 .x15 (-40))) (by decide) au2 rfl) rfl rfl
  have dstNext : u2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 40 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : u2.getReg .x15 = word (destination n n) := hlim
  have nextPC : nxt.pc = if index + 1 < n then 0x1048 else 0x1074 := by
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
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (row : AtRow n index v0 v1 s) :
    ∃ nxt, GuardedRuns regions image s nxt 11 11 ∧ AtRow n (index + 1) v0 v1 nxt := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  obtain ⟨f1, run1, pc1, g6, gl0, gl1, gsg, g10, g11, g15, mem1⟩ :=
    seg_loads access dims hidx row
  obtain ⟨f2, run2, pc2, regs2, mem2⟩ :=
    seg_stores_a (w0 := v0 ⟨index, hidx⟩) (w1 := v1 ⟨index, hidx⟩) (w2 := signWord (v1 ⟨index, hidx⟩))
      access dims hidx pc1 (g11.trans row.dst) gl0 gl1 gsg
  obtain ⟨f3, run3, pc3, regs3, mem3⟩ :=
    seg_stores_b (w3 := signWord (v1 ⟨index, hidx⟩)) (w4 := signWord (v1 ⟨index, hidx⟩))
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
      if a = word (destination n index + 32) then signWord (v1 ⟨index, hidx⟩) else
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
  have ne_0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨pcN, ?_, ?_, n11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact n6.trans strideSame
  · rw [n10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact n15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)), row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inl rfl)), row.inputs1]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_0_4, if_neg ne_0_3, if_neg ne_0_2, if_neg ne_0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_1_4, if_neg ne_1_3, if_neg ne_1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_2_4, if_neg ne_2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs4 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (initial : AtRow n 0 v0 v1 start) (k : Nat) (hk : k ≤ n) :
    ∃ fin, GuardedRuns regions image start fin (11 * k) (11 * k) ∧
      AtRow n k v0 v1 fin := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨fin, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨fin, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 : Fin n → Word) (v1 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 555)
    (enough : 11 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 2) (pc : s.pc = 0x1000)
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
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v1 i)) ∧
      result.cycles = 11 * n + 8 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 3)
  let d1 := execInstrBr d0 (.BEQ .x13 .x9 124)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (3 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 2 := limb
  have hc : d0.getReg .x13 ≠ d0.getReg .x9 := by rw [reg9, reg13]; decide
  have atd1 : d1.pc = 0x1008 := by
    simp [d1, execInstrBr, hc, MachineState.setPC, atd0]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  let d2 := execInstrBr d1 (.ADDI .x9 .x0 2)
  let d3 := execInstrBr d2 (.BEQ .x13 .x9 56)
  have atd2 : d2.pc = 0x100c := by change d1.pc + 4 = _; rw [atd1]; rfl
  have reg9b : d2.getReg .x9 = (2 : Word) := rfl
  have reg13b : d2.getReg .x13 = word 2 := by
    change d1.getReg .x13 = _; rw [d1Regs]; exact limb
  have hc2 : d2.getReg .x13 = d2.getReg .x9 := by rw [reg9b, reg13b]; rfl
  have atd3 : d3.pc = 0x1044 := by
    simp [d3, execInstrBr, hc2, MachineState.setPC, atd2, signExtend13]
  have d3Regs : ∀ r : Reg, d3.getReg r = d2.getReg r := by
    intro r; dsimp [d3, execInstrBr]; split <;> simp
  have d3Mem : ∀ a : Word, d3.getMem a = d2.getMem a := by
    intro a; dsimp [d3, execInstrBr]; split <;> simp
  let start := execInstrBr d3 (.SLLI .x6 .x12 4)
  have dis0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 3)) (by decide) pc rfl) rfl rfl
  have dis1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BEQ .x13 .x9 124)) (by decide) atd0 rfl) rfl rfl
  have dis2 : GuardedRuns regions image d1 d2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 2 (.base (.ADDI .x9 .x0 2)) (by decide) atd1 rfl) rfl rfl
  have dis3 : GuardedRuns regions image d2 d3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d2 3 (.base (.BEQ .x13 .x9 56)) (by decide) atd2 rfl) rfl rfl
  have entry : GuardedRuns regions image d3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d3 17 (.base (.SLLI .x6 .x12 4)) (by decide) atd3 rfl) rfl rfl
  have atZero : AtRow n 0 v0 v1 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change d3.pc + 4 = if 0 < n then _ else _; rw [atd3, if_pos (by omega)]; rfl
    · change d3.getReg .x12 <<< 4 = _
      rw [d3Regs, show d2.getReg .x12 = d1.getReg .x12 from rfl, d1Regs, show d0.getReg .x12 = s.getReg .x12 from rfl]; rw [count, stride_shift]
    · change d3.getReg .x10 = word _
      rw [d3Regs, show d2.getReg .x10 = d1.getReg .x10 from rfl, d1Regs, show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d3.getReg .x11 = word _
      rw [d3Regs, show d2.getReg .x11 = d1.getReg .x11 from rfl, d1Regs, show d0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change d3.getReg .x15 = _
      rw [d3Regs, show d2.getReg .x15 = d1.getReg .x15 from rfl, d1Regs, show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d3.getMem _ = _
      rw [d3Mem, show d2.getMem (word (source n i.val)) = d1.getMem (word (source n i.val)) from rfl, d1Mem, show d0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs0 i
    · intro i; change d3.getMem _ = _
      rw [d3Mem, show d2.getMem (word (source n i.val + 8)) = d1.getMem (word (source n i.val + 8)) from rfl, d1Mem, show d0.getMem (word (source n i.val + 8)) = s.getMem (word (source n i.val + 8)) from rfl]
      exact inputs1 i
  obtain ⟨fin, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : fin.pc = 0x1074 := by simpa using copied.pc
  let t1 := execInstrBr fin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x1078 := by change fin.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x107c := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image fin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image fin 29 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 30 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := dis0.thenDo dis1 |>.thenDo dis2 |>.thenDo dis3 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 31 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (11 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 11 * n + 1 + 1) + (fuel - (11 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hhi : p ≤ 444) (hp : p ≤ 555) (S : Nat) (enough : 11 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 11 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1
  have iw : inputLimbs p = 2 := inLimbs_2 p hlo hhi
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 5 := outLimbs_2 p hlo hhi
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 3064991081731777716716694054300618367237478244367204352 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have init0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have init1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1) = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 2 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 2
    rw [iw]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1)
    (copyAccess pos hn hlo hhi hp S) pos (by omega) enough limbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) init0 init1
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 127 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_444 p (by omega))
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 127 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 127 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 2 - 1) ≤ -(2:Int)^127) (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 2 - 1) :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 5 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 5 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 5 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 5 + 3) = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 5 + 4) = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 5 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4)]
  have hmn : (2:Nat) ^ 127 ≤ (2:Nat) ^ (64 * 5 - 1) := by
    first
      | exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      | exact Nat.pow_le_pow_right (by omega) (by omega)
      | exact Nat.pow_le_pow_right (by decide) (by decide)
      | gcongr <;> omega
  have hmono : (2:Int) ^ 127 ≤ (2:Int) ^ (64 * 5 - 1) := by exact_mod_cast hmn
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · refine le_trans ?_ (abs_lt.mp habs).1.le
    first
      | linarith [hmono]
      | simpa using hmono
      | exact neg_le_neg hmono
      | exact Int.neg_le_neg hmono
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 hmono

end C2

/-! ### `inputLimbs p = 3` (445 ≤ p ≤ 700), 6 output limbs -/
namespace C3

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 3 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 3 * n * n) + 48 * row

private theorem row_offset {n i : Nat} (hi : i < n) :
    3 * n * i + 3 * n ≤ 3 * n * n := by
  have hstep := Nat.mul_le_mul_left (3 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 555) :
    3 * n * n ≤ 3 * 555 * 555 := Nat.mul_le_mul (by omega) dims

private theorem swap_in (n : Nat) : n * n * 3 = 3 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 555) (hi : i < n) (hj : j < n) :
    source n i + 24 ≤ destination n j ∧ destination n j + 48 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 555 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 555) (hj : j ≤ n) :
    destination n j + 48 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 555 := by omega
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

private theorem dst_aligned4 (n row : Nat) : (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem dst_aligned5 (n row : Nat) : (destination n row + 40) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem src_aligned0 (n row : Nat) : (source n row) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_aligned1 (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem src_aligned2 (n row : Nat) : (source n row + 16) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load0 : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  load1 : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  load2 : ∀ i < n, regions.permits image (word (source n i + 16)).toNat 8 false = true
  store0 : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  store1 : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  store2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  store3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  store4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true
  store5 : ∀ i < n, regions.permits image (word (destination n i + 40)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 445 ≤ p)
    (hhi : p ≤ 555) (hp : p ≤ 555) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1) := by
  have iw : inputLimbs p = 3 := inLimbs_3 p hlo hhi
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 6 := outLimbs_3 p hlo hhi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 16) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_in n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 8) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 16) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 24) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 32) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 40 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1) (destination n i + 40) 8 = true := by
      have hcomm := swap_in n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 555) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8 ∨ a = source n i + 16)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16 ∨ b = destination n j + 24 ∨ b = destination n j + 32 ∨ b = destination n j + 40) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) :
    word n <<< 3 + word n <<< 4 = word (24 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 + word n * word 16 = word (24 * n)
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  apply congrArg word; omega

private structure AtRow (n index : Nat) (v0 : Fin n → Word) (v1 : Fin n → Word) (v2 : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x108c else 0x10c0
  stride : s.getReg .x6 = word (24 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i
  inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i
  inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i
  outputs0 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val)) = v0 i
  outputs1 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = v1 i
  outputs2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = v2 i
  outputs3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (v2 i)
  outputs4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (v2 i)
  outputs5 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 40)) = signWord (v2 i)

/-- 3 x `ld` + `srai x14, x9, 63` - pc 0x108c → 0x109c. -/
private theorem seg_loads {n index : Nat} {v0 v1 v2 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 s) :
    ∃ f : State, GuardedRuns regions image s f 4 4 ∧ f.pc = 0x109c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x7 = v0 ⟨index, hidx⟩ ∧
      f.getReg .x8 = v1 ⟨index, hidx⟩ ∧
      f.getReg .x9 = v2 ⟨index, hidx⟩ ∧
      f.getReg .x14 = signWord (v2 ⟨index, hidx⟩) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.LD .x9 .x10 24)
  let s4 := execInstrBr s3 (.SRAI .x14 .x9 63)
  have pc : s.pc = 0x108c := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x1090 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1094 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1098 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x109c := by change s3.pc + 4 = _; rw [at3]; rfl
  have addr0 : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]
    change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have addr1 : s1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [row.src]
    change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have addr2 : s2.getReg .x10 + 24 = word (source n index + 16) := by
    change s.getReg .x10 + 24 = _
    rw [row.src]
    change word _ + word 24 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ok0 : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [addr0]; exact access_word (by omega) (src_aligned0 _ _)
  have ok1 : accessValid (s1.getReg .x10 + 16) 8 = true := by
    rw [addr1]; exact access_word (by omega) (src_aligned1 _ _)
  have ok2 : accessValid (s2.getReg .x10 + 24) 8 = true := by
    rw [addr2]; exact access_word (by omega) (src_aligned2 _ _)
  have got0 : s1.getReg .x7 = v0 ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [addr0]
    exact row.inputs0 ⟨index, hidx⟩
  have got1 : s2.getReg .x8 = v1 ⟨index, hidx⟩ := by
    change s1.getMem (s1.getReg .x10 + 16) = _
    rw [addr1]
    change s.getMem (word (source n index + 8)) = _
    exact row.inputs1 ⟨index, hidx⟩
  have got2 : s3.getReg .x9 = v2 ⟨index, hidx⟩ := by
    change s2.getMem (s2.getReg .x10 + 24) = _
    rw [addr2]
    change s.getMem (word (source n index + 16)) = _
    exact row.inputs2 ⟨index, hidx⟩
  have signed : s4.getReg .x14 = signWord (v2 ⟨index, hidx⟩) := by
    have reduce : s4.getReg .x14 = BitVec.sshiftRight (s3.getReg .x9) 63 := rfl
    rw [reduce, got2]
  have run0 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 35 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [addr0]; exact access.load0 index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [ok0]; rfl
  have run1 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 36 (.base (.LD .x8 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x10 + 16).toNat 8 false = true
      rw [addr1]; exact access.load1 index hidx
    change (if accessValid (s1.getReg .x10 + 16) 8 then some s2 else none) = _
    rw [ok1]; rfl
  have run2 : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 37 (.base (.LD .x9 .x10 24)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x10 + 24).toNat 8 false = true
      rw [addr2]; exact access.load2 index hidx
    change (if accessValid (s2.getReg .x10 + 24) 8 then some s3 else none) = _
    rw [ok2]; rfl
  have runS : GuardedRuns regions image s3 s4 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s3 38 (.base (.SRAI .x14 .x9 63)) (by decide) at3 rfl) rfl rfl
  exact ⟨s4, run0 |>.thenDo run1 |>.thenDo run2 |>.thenDo runS, at4, rfl, got0, got1, got2, signed, rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd` offsets 0..16 - pc 0x109c → 0x10a8. -/
private theorem seg_stores_a {n index : Nat} {w0 w1 w2 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (hpc : s.pc = 0x109c)
    (hdst : s.getReg .x11 = word (destination n index))
    (h0 : s.getReg .x7 = w0)
    (h1 : s.getReg .x8 = w1)
    (h2 : s.getReg .x9 = w2)
    : ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x10a8 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 16) then w2 else
        if a = word (destination n index + 8) then w1 else
        if a = word (destination n index) then w0 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x7 0)
  let q1 := execInstrBr q0 (.SD .x11 .x8 8)
  let q2 := execInstrBr q1 (.SD .x11 .x9 16)
  have aq0 : q0.pc = 0x10a0 := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x10a4 := by change q0.pc + 4 = _; rw [aq0]; rfl
  have aq2 : q2.pc = 0x10a8 := by change q1.pc + 4 = _; rw [aq1]; rfl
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
  have ad2 : q1.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have av2 : accessValid (q1.getReg .x11 + 16#64) 8 = true := by
    rw [ad2]; exact access_word (by omega) (dst_aligned2 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 39 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, ad0]; exact access.store0 index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some q0 else none) = _
    rw [BitVec.add_zero, av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 40 (.base (.SD .x11 .x8 8)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 8#64).toNat 8 true = true
      rw [ad1]; exact access.store1 index hidx
    change (if accessValid (q0.getReg .x11 + 8#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  have st2 : GuardedRuns regions image q1 q2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q1 41 (.base (.SD .x11 .x9 16)) (by decide) aq1 rfl)
    · change regions.permits image (q1.getReg .x11 + 16#64).toNat 8 true = true
      rw [ad2]; exact access.store2 index hidx
    change (if accessValid (q1.getReg .x11 + 16#64) 8 then some q2 else none) = _
    rw [av2]; rfl
  refine ⟨q2, st0 |>.thenDo st1 |>.thenDo st2, aq2, fun _ => rfl, fun a => ?_⟩
  change (q1.setMem (q1.getReg .x11 + 16#64) (q1.getReg .x9)).getMem a = _
  rw [readMem_writeMem, ad2, show q1.getReg .x9 = w2 from h2]
  change (if a = word (destination n index + 16) then w2 else (q0.setMem (q0.getReg .x11 + 8#64) (q0.getReg .x8)).getMem a) = _
  rw [readMem_writeMem, ad1, show q0.getReg .x8 = w1 from h1]
  change (if a = word (destination n index + 16) then w2 else if a = word (destination n index + 8) then w1 else (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, ad0, h0]

/-- `sd` offsets 24..40 - pc 0x10a8 → 0x10b4. -/
private theorem seg_stores_b {n index : Nat} {w3 w4 w5 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (hpc : s.pc = 0x10a8)
    (hdst : s.getReg .x11 = word (destination n index))
    (h3 : s.getReg .x14 = w3)
    (h4 : s.getReg .x14 = w4)
    (h5 : s.getReg .x14 = w5)
    : ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x10b4 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 40) then w5 else
        if a = word (destination n index + 32) then w4 else
        if a = word (destination n index + 24) then w3 else
        s.getMem a) := by
  let q0 := execInstrBr s (.SD .x11 .x14 24)
  let q1 := execInstrBr q0 (.SD .x11 .x14 32)
  let q2 := execInstrBr q1 (.SD .x11 .x14 40)
  have aq0 : q0.pc = 0x10ac := by change s.pc + 4 = _; rw [hpc]; rfl
  have aq1 : q1.pc = 0x10b0 := by change q0.pc + 4 = _; rw [aq0]; rfl
  have aq2 : q2.pc = 0x10b4 := by change q1.pc + 4 = _; rw [aq1]; rfl
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have ad0 : s.getReg .x11 + 24#64 = word (destination n index + 24) := by
    change s.getReg .x11 + 24#64 = _
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have av0 : accessValid (s.getReg .x11 + 24#64) 8 = true := by
    rw [ad0]; exact access_word (by omega) (dst_aligned3 _ _)
  have ad1 : q0.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have av1 : accessValid (q0.getReg .x11 + 32#64) 8 = true := by
    rw [ad1]; exact access_word (by omega) (dst_aligned4 _ _)
  have ad2 : q1.getReg .x11 + 40#64 = word (destination n index + 40) := by
    change s.getReg .x11 + 40#64 = _
    rw [hdst]; change word _ + word 40 = _
    rw [← BitVec.ofNat_add]
  have av2 : accessValid (q1.getReg .x11 + 40#64) 8 = true := by
    rw [ad2]; exact access_word (by omega) (dst_aligned5 _ _)
  have st0 : GuardedRuns regions image s q0 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 42 (.base (.SD .x11 .x14 24)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 24#64).toNat 8 true = true
      rw [ad0]; exact access.store3 index hidx
    change (if accessValid (s.getReg .x11 + 24#64) 8 then some q0 else none) = _
    rw [av0]; rfl
  have st1 : GuardedRuns regions image q0 q1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q0 43 (.base (.SD .x11 .x14 32)) (by decide) aq0 rfl)
    · change regions.permits image (q0.getReg .x11 + 32#64).toNat 8 true = true
      rw [ad1]; exact access.store4 index hidx
    change (if accessValid (q0.getReg .x11 + 32#64) 8 then some q1 else none) = _
    rw [av1]; rfl
  have st2 : GuardedRuns regions image q1 q2 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image q1 44 (.base (.SD .x11 .x14 40)) (by decide) aq1 rfl)
    · change regions.permits image (q1.getReg .x11 + 40#64).toNat 8 true = true
      rw [ad2]; exact access.store5 index hidx
    change (if accessValid (q1.getReg .x11 + 40#64) 8 then some q2 else none) = _
    rw [av2]; rfl
  refine ⟨q2, st0 |>.thenDo st1 |>.thenDo st2, aq2, fun _ => rfl, fun a => ?_⟩
  change (q1.setMem (q1.getReg .x11 + 40#64) (q1.getReg .x14)).getMem a = _
  rw [readMem_writeMem, ad2, show q1.getReg .x14 = w5 from h5]
  change (if a = word (destination n index + 40) then w5 else (q0.setMem (q0.getReg .x11 + 32#64) (q0.getReg .x14)).getMem a) = _
  rw [readMem_writeMem, ad1, show q0.getReg .x14 = w4 from h4]
  change (if a = word (destination n index + 40) then w5 else if a = word (destination n index + 32) then w4 else (s.setMem (s.getReg .x11 + 24#64) (s.getReg .x14)).getMem a) = _
  rw [readMem_writeMem, ad0, show s.getReg .x14 = w3 from h3]

/-- `add x10,x10,x6; addi x11,x11,48; bne x11,x15,-52` - pc 0x10b4 → 0x108c/0x10c0. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 555) (hidx : index < n) (hpc : s.pc = 0x10b4)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x108c else 0x10c0) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let u1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let u2 := execInstrBr u1 (.ADDI .x11 .x11 48)
  let nxt := execInstrBr u2 (.BNE .x11 .x15 (-48))
  have au1 : u1.pc = 0x10b8 := by change s.pc + 4 = _; rw [hpc]; rfl
  have au2 : u2.pc = 0x10bc := by change u1.pc + 4 = _; rw [au1]; rfl
  have r1 : GuardedRuns regions image s u1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 45 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have r2 : GuardedRuns regions image u1 u2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u1 46 (.base (.ADDI .x11 .x11 48)) (by decide) au1 rfl) rfl rfl
  have r3 : GuardedRuns regions image u2 nxt 1 1 := GuardedRuns.ordinary
    (fetch_of_code image u2 47 (.base (.BNE .x11 .x15 (-48))) (by decide) au2 rfl) rfl rfl
  have dstNext : u2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 48 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : u2.getReg .x15 = word (destination n n) := hlim
  have nextPC : nxt.pc = if index + 1 < n then 0x108c else 0x10c0 := by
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

private theorem row_step {n index : Nat} {v0 v1 v2 : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (hidx : index < n) (row : AtRow n index v0 v1 v2 s) :
    ∃ nxt, GuardedRuns regions image s nxt 13 13 ∧ AtRow n (index + 1) v0 v1 v2 nxt := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  obtain ⟨f1, run1, pc1, g6, gl0, gl1, gl2, gsg, g10, g11, g15, mem1⟩ :=
    seg_loads access dims hidx row
  obtain ⟨f2, run2, pc2, regs2, mem2⟩ :=
    seg_stores_a (w0 := v0 ⟨index, hidx⟩) (w1 := v1 ⟨index, hidx⟩) (w2 := v2 ⟨index, hidx⟩)
      access dims hidx pc1 (g11.trans row.dst) gl0 gl1 gl2
  obtain ⟨f3, run3, pc3, regs3, mem3⟩ :=
    seg_stores_b (w3 := signWord (v2 ⟨index, hidx⟩)) (w4 := signWord (v2 ⟨index, hidx⟩)) (w5 := signWord (v2 ⟨index, hidx⟩))
      access dims hidx pc2 ((regs2 .x11).trans (g11.trans row.dst)) ((regs2 .x14).trans gsg) ((regs2 .x14).trans gsg) ((regs2 .x14).trans gsg)
  obtain ⟨nxt, runN, pcN, n6, n10, n11, n15, memN⟩ :=
    seg_advance dims hidx pc3
      ((regs3 .x11).trans ((regs2 .x11).trans (g11.trans row.dst)))
      ((regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit)))
  refine ⟨nxt, run1.thenDo run2 |>.thenDo run3 |>.thenDo runN, ?_⟩
  have strideSame : f3.getReg .x6 = word (24 * n) :=
    (regs3 .x6).trans ((regs2 .x6).trans (g6.trans row.stride))
  have srcSame : f3.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (3 * n * index)) :=
    (regs3 .x10).trans ((regs2 .x10).trans (g10.trans row.src))
  have limitSame : f3.getReg .x15 = word (destination n n) :=
    (regs3 .x15).trans ((regs2 .x15).trans (g15.trans row.limit))
  have nextMem (a : Word) : nxt.getMem a =
      if a = word (destination n index + 40) then signWord (v2 ⟨index, hidx⟩) else
      if a = word (destination n index + 32) then signWord (v2 ⟨index, hidx⟩) else
      if a = word (destination n index + 24) then signWord (v2 ⟨index, hidx⟩) else
      if a = word (destination n index + 16) then v2 ⟨index, hidx⟩ else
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
  have ne_0_4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_0_5 : word (destination n index) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_1_5 : word (destination n index + 8) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_2_5 : word (destination n index + 16) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_3_4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_3_5 : word (destination n index + 24) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have ne_4_5 : word (destination n index + 32) ≠ word (destination n index + 40) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  refine ⟨pcN, ?_, ?_, n11, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact n6.trans strideSame
  · rw [n10, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact n15.trans limitSame
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)), row.inputs0]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inl rfl)) (Or.inl rfl)), row.inputs1]
  · intro i
    rw [nextMem, if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr rfl)) (Or.inr (Or.inr (Or.inl rfl)))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl))), if_neg (addr_ne dims i.isLt hidx (Or.inr (Or.inr rfl)) (Or.inl rfl)), row.inputs2]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_0_5, if_neg ne_0_4, if_neg ne_0_3, if_neg ne_0_2, if_neg ne_0_1, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d5 : word (destination n i.val) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d5, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs0 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_1_5, if_neg ne_1_4, if_neg ne_1_3, if_neg ne_1_2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d5 : word (destination n i.val + 8) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d5, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs1 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_2_5, if_neg ne_2_4, if_neg ne_2_3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d5 : word (destination n i.val + 16) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d5, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_3_5, if_neg ne_3_4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d5 : word (destination n i.val + 24) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d5, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg ne_4_5, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d5 : word (destination n i.val + 32) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d5, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs4 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have d5 : word (destination n i.val + 40) ≠ word (destination n index + 40) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d4 : word (destination n i.val + 40) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d3 : word (destination n i.val + 40) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d2 : word (destination n i.val + 40) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d1 : word (destination n i.val + 40) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have d0 : word (destination n i.val + 40) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg d5, if_neg d4, if_neg d3, if_neg d2, if_neg d1, if_neg d0, row.outputs5 i (by omega)]

private theorem copy_rows {n : Nat} {v0 v1 v2 : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 555)
    (initial : AtRow n 0 v0 v1 v2 start) (k : Nat) (hk : k ≤ n) :
    ∃ fin, GuardedRuns regions image start fin (13 * k) (13 * k) ∧
      AtRow n k v0 v1 v2 fin := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨fin, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨fin, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (v0 : Fin n → Word) (v1 : Fin n → Word) (v2 : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 555)
    (enough : 13 * n + 8 ≤ fuel)
    (limb : s.getReg .x13 = word 3) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs0 : ∀ i : Fin n, s.getMem (word (source n i.val)) = v0 i)
    (inputs1 : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = v1 i)
    (inputs2 : ∀ i : Fin n, s.getMem (word (source n i.val + 16)) = v2 i)
    : let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = v0 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = v1 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = v2 i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (v2 i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 40)) = signWord (v2 i)) ∧
      result.cycles = 13 * n + 8 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 3)
  let d1 := execInstrBr d0 (.BEQ .x13 .x9 124)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (3 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 3 := limb
  have hc : d0.getReg .x13 = d0.getReg .x9 := by rw [reg9, reg13]; rfl
  have atd1 : d1.pc = 0x1080 := by
    simp [d1, execInstrBr, hc, MachineState.setPC, atd0, signExtend13]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  let e0 := execInstrBr d1 (.SLLI .x6 .x12 3)
  let e1 := execInstrBr e0 (.SLLI .x14 .x12 4)
  let start := execInstrBr e1 (.ADD .x6 .x6 .x14)
  have ae0 : e0.pc = 0x1084 := by change d1.pc + 4 = _; rw [atd1]; rfl
  have ae1 : e1.pc = 0x1088 := by change e0.pc + 4 = _; rw [ae0]; rfl
  have dis0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 3)) (by decide) pc rfl) rfl rfl
  have dis1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BEQ .x13 .x9 124)) (by decide) atd0 rfl) rfl rfl
  have ent0 : GuardedRuns regions image d1 e0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 32 (.base (.SLLI .x6 .x12 3)) (by decide) atd1 rfl) rfl rfl
  have ent1 : GuardedRuns regions image e0 e1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e0 33 (.base (.SLLI .x14 .x12 4)) (by decide) ae0 rfl) rfl rfl
  have ent2 : GuardedRuns regions image e1 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image e1 34 (.base (.ADD .x6 .x6 .x14)) (by decide) ae1 rfl) rfl rfl
  have atZero : AtRow n 0 v0 v1 v2 start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change e1.pc + 4 = if 0 < n then _ else _; rw [ae1, if_pos (by omega)]; rfl
    · change e1.getReg .x6 + e1.getReg .x14 = _
      change e0.getReg .x6 + (d1.getReg .x12 <<< 4) = _
      change (d1.getReg .x12 <<< 3) + (d1.getReg .x12 <<< 4) = _
      rw [d1Regs, show d0.getReg .x12 = s.getReg .x12 from rfl, count, stride_shift]
    · change e1.getReg .x10 = word _
      change d1.getReg .x10 = word _
      rw [d1Regs, show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change e1.getReg .x11 = word _
      change d1.getReg .x11 = word _
      rw [d1Regs, show d0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change e1.getReg .x15 = _
      change d1.getReg .x15 = _
      rw [d1Regs, show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change e1.getMem _ = _
      change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs0 i
    · intro i; change e1.getMem _ = _
      change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val + 8)) = s.getMem (word (source n i.val + 8)) from rfl]
      exact inputs1 i
    · intro i; change e1.getMem _ = _
      change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val + 16)) = s.getMem (word (source n i.val + 16)) from rfl]
      exact inputs2 i
  obtain ⟨fin, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : fin.pc = 0x10c0 := by simpa using copied.pc
  let t1 := execInstrBr fin (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x10c4 := by change fin.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x10c8 := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image fin t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image fin 48 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 49 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := dis0.thenDo dis1 |>.thenDo ent0 |>.thenDo ent1 |>.thenDo ent2 |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 50 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (13 * n + 8))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 1 + 13 * n + 1 + 1) + (fuel - (13 * n + 8) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs0 i i.isLt, fun i => copied.outputs1 i i.isLt, fun i => copied.outputs2 i i.isLt, fun i => copied.outputs3 i i.isLt, fun i => copied.outputs4 i i.isLt, fun i => copied.outputs5 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 445 ≤ p)
    (hhi : p ≤ 555) (hp : p ≤ 555) (S : Nat) (enough : 13 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 13 * n + 8 := by
  let initial := riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1
  have iw : inputLimbs p = 3 := inLimbs_3 p hlo hhi
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 6 := outLimbs_3 p hlo hhi
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 3064991081731777716716694054300618367237478244367204352 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have init0 : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have init1 : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1) = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have init2 : ∀ i : Fin n, initial.getMem (word (source n i.val + 16))
      = signedLimb (basis i ⟨0, pos⟩) 2 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 2 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 2 + 1) = source n i.val + 16 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 3 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 3
    rw [iw]
  obtain ⟨succeeded, out0, out1, out2, out3, out4, out5, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1) (fun i => signedLimb (basis i ⟨0, pos⟩) 2)
    (copyAccess pos hn hlo hhi hp S) pos (by omega) enough limbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) init0 init1 init2
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 155 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 155 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 155 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 3 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 3 - 1) ≤ -(2:Int)^155) (abs_lt.mp habs).1.le
  have hhi2 : basis i ⟨0, pos⟩ < (2:Int) ^ (64 * 3 - 1) :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  have addr0 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 0) = destination n i.val := by
    rw [base]; unfold destination; omega
  have addr1 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 1) = destination n i.val + 8 := by
    rw [base]; unfold destination; omega
  have addr2 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 2) = destination n i.val + 16 := by
    rw [base]; unfold destination; omega
  have addr3 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 3) = destination n i.val + 24 := by
    rw [base]; unfold destination; omega
  have addr4 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 4) = destination n i.val + 32 := by
    rw [base]; unfold destination; omega
  have addr5 : riscvDimensionOutputBase p n + 8 * (i.val * 6 + 5) = destination n i.val + 40 := by
    rw [base]; unfold destination; omega
  have key0 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 0)))
        = signedLimb (basis i ⟨0, pos⟩) 0 := by
    rw [addr0, out0 i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, out1 i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, out2 i]
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, out3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, out4 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 4) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key5 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 6 + 5)))
        = signedLimb (basis i ⟨0, pos⟩) 5 := by
    rw [addr5, out5 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 3) (j := 5) (by omega)
      hlo2 hhi2 (by omega)).symm
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 6 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3
    · exact key4
    · exact key5)]
  have hmn : (2:Nat) ^ 155 ≤ (2:Nat) ^ (64 * 6 - 1) := by
    first
      | exact Nat.pow_le_pow_right (by norm_num) (by norm_num)
      | exact Nat.pow_le_pow_right (by omega) (by omega)
      | exact Nat.pow_le_pow_right (by decide) (by decide)
      | gcongr <;> omega
  have hmono : (2:Int) ^ 155 ≤ (2:Int) ^ (64 * 6 - 1) := by exact_mod_cast hmn
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · refine le_trans ?_ (abs_lt.mp habs).1.le
    first
      | linarith [hmono]
      | simpa using hmono
      | exact neg_le_neg hmono
      | exact Int.neg_le_neg hmono
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 hmono

end C3


/-- The dispatch covers all three admitted limb keys through the cutoff. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 555)
    (S : Nat) (enough : 13 * p + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 13 * p + 8 := by
  by_cases h188 : p ≤ 188
  · obtain ⟨halted, out, cyc⟩ := C1.solve basis pos hn (by omega) (by omega) hp S
      (show 9 * n + 8 ≤ W by omega) input
    exact ⟨halted, out, by omega⟩
  · by_cases h444 : p ≤ 444
    · obtain ⟨halted, out, cyc⟩ := C2.solve basis pos hn (by omega) (by omega) hp S
        (show 11 * n + 8 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩
    · obtain ⟨halted, out, cyc⟩ := C3.solve basis pos hn (by omega) (by omega) hp S
        (show 13 * n + 8 ≤ W by omega) input
      exact ⟨halted, out, by omega⟩

end HermiteSVP.FirstColumnCopy
