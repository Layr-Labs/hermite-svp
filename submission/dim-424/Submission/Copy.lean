import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

set_option maxHeartbeats 4000000
-- The `∃ f : State` segment lemmas close their `split` goals by `rfl`, which
-- reduces through `execInstrBr`'s ~50-constructor `match`; the default 512 is
-- not enough depth for that, though the terms themselves stay `O(1)`.
set_option maxRecDepth 100000
set_option exponentiation.threshold 512

/-- Thirty instructions.  `x9` is first loaded with `1` and compared against the
ABI-supplied input-limb key `x13`: through this cutoff the key is `1` for
`p ≤ 188` and `2` for `189 ≤ p`.  The aligned gamma `2^181` is the `D = 3`
alignment with `Nat.log2 ⌈a/b⌉ = 181 = 64*2 + 53`, which makes `outputLimbs p a b`
equal `inputLimbs p + 3` for EVERY `p` — `4` on the one-limb half and `5` on the
two-limb half — so the single `bne` selects between two straight-line
first-column copy loops with no further case analysis.  The one-limb loop copies
the coordinate and appends the `srai` sign limb three times; the two-limb loop
copies both input limbs and appends the sign limb three times.  Each path ends in
its own successful HALT. -/
def image : Image := ⟨[
  0x00100493,
  0x02969c63,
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
  0x00000073
], []⟩

private abbrev word := BitVec.ofNat 64

/-- The sign limb written by an arithmetic shift of the top input limb. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

theorem inLimbs_one (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) : inputLimbs p = 1 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem inLimbs_two (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 424) : inputLimbs p = 2 := by
  unfold inputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem outLimbs_four (p : Nat) (h1 : 1 ≤ p) (h2 : p ≤ 188) :
    outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 4 := by
  have hlog : Nat.log2 3064991081731777716716694054300618367237478244367204352 = 181 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem outLimbs_five (p : Nat) (h1 : 189 ≤ p) (h2 : p ≤ 424) :
    outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 5 := by
  have hlog : Nat.log2 3064991081731777716716694054300618367237478244367204352 = 181 := by decide
  unfold outputLimbs riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    SIGN_BIT_COUNT WORD_BITS OUTPUT_DIMENSION_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_cancel, Nat.div_one, hlog]
  omega

theorem entryBits_le (p : Nat) (h : p ≤ 424) : riscvDimensionEntryBits p ≤ 122 := by
  unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
  simp only [Nat.ceilDiv_eq_add_pred_div]
  omega

theorem entryBits_le_188 (p : Nat) (h : p ≤ 188) : riscvDimensionEntryBits p ≤ 63 := by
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

/-! ### One input limb per entry (`p ≤ 188`), four output limbs -/
namespace L1

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 32 * row
private abbrev word := BitVec.ofNat 64

/-- The sign limb written by `srai x8, x7, 63`. -/
private abbrev signWord (v : Word) : Word := BitVec.sshiftRight v 63

private theorem address_bounds {n i j : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 32 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  have hj' : j < 424 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

/-- The loop sentinel `destination n n` is the exclusive end of the output
region, one slot past the last coordinate, and is still a legal address. -/
private theorem sentinel_bound {n j : Nat} (dims : n ≤ 424) (hj : j ≤ n) :
    destination n j + 32 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  have : j ≤ 424 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi_aligned (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi2_aligned (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi3_aligned (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  storeLo : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  storeHi2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  storeHi3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hp : p ≤ 188)
    (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1) := by
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := inLimbs_one p hp1 hp
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 4 := outLimbs_four p hp1 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 8) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 16) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 24) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi {n i j : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 8) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi2 {n i j : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 16) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi3 {n i j : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 24) := by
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

/-- The arithmetic shift materialises exactly the specified sign limb. -/
private theorem sign_limb (x : Int) (j : Nat) (hj : 1 ≤ j) (lo : -(2:Int)^63 ≤ x)
    (hi : x < (2:Int)^63) : signWord (BitVec.ofInt 64 x) = signedLimb x j := by
  have key := signedLimb_high (x := x) (w := 1) (j := j) (by omega)
    (by simpa using lo) (by simpa using hi) hj
  rw [key]
  congr 1
  all_goals simp [signedLimb]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words
together with their three sign limbs. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x100c else 0x1030
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputsHi : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = signWord (input i)
  outputsHi2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (input i)
  outputsHi3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (input i)

/-! ### The loop body, in four opaque-state segments

`MachineState` has eight fields, so `{s with ... }` elaborates to an
eight-argument `MachineState.mk` carrying seven textual copies of `s`; a
`d`-instruction textual nest of `execInstrBr` is therefore `Θ(7^d)`.  A single
nine-instruction `let` chain for this body is `7^9 ≈ 4 · 10^7` and does not
elaborate inside the heartbeat ceiling.  Each segment below instead hands its
successor on as an opaque `∃ f : State`, exposing only the `pc`, the registers
and the memory image that the next segment needs, so no nest here is deeper than
three instructions (`7^3 = 343`) and every proof term stays `O(1)` per step. -/

/-- `ld x7, 8(x10); srai x8, x7, 63` — `pc 0x100c → 0x1014`. -/
private theorem seg_loads {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (hidx : index < n) (row : AtRow n index input s) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1014 ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x7 = input ⟨index, hidx⟩ ∧
      f.getReg .x8 = signWord (input ⟨index, hidx⟩) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)

  have pc : s.pc = 0x100c := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x1010 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1014 := by change s1.pc + 4 = _; rw [at1]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega

  have loaded : s1.getReg .x7 = input ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [srcWord]; exact row.inputs ⟨index, hidx⟩
  have signed : s2.getReg .x8 = signWord (input ⟨index, hidx⟩) := by
    have reduce : s2.getReg .x8 = BitVec.sshiftRight (s1.getReg .x7) 63 := rfl
    rw [reduce, loaded]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 3 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have shift : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 4 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl

  exact ⟨s2, load.thenDo shift, at2, rfl, loaded, signed, rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd x7, 0(x11); sd x8, 8(x11)` — `pc 0x1014 → 0x101c`.  Stores never touch the
register file, so the successor's registers are handed back wholesale. -/
private theorem seg_stores_lo {n index : Nat} {v7 v8 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (hidx : index < n) (hpc : s.pc = 0x1014)
    (hdst : s.getReg .x11 = word (destination n index))
    (h7 : s.getReg .x7 = v7) (h8 : s.getReg .x8 = v8) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x101c ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 8) then v8
        else if a = word (destination n index) then v7
        else s.getMem a) := by
  let t1 := execInstrBr s (.SD .x11 .x7 0)
  let t2 := execInstrBr t1 (.SD .x11 .x8 8)

  have at1 : t1.pc = 0x1018 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : t2.pc = 0x101c := by change t1.pc + 4 = _; rw [at1]; rfl

  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have dstLo : s.getReg .x11 = word (destination n index) := hdst
  have dstHi : t1.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have storeLoOK : accessValid (s.getReg .x11) 8 = true := by
    rw [dstLo]; exact access_word (by omega) (destination_aligned _ _)
  have storeHiOK : accessValid (t1.getReg .x11 + 8#64) 8 = true := by
    rw [dstHi]; exact access_word (by omega) (destination_hi_aligned _ _)

  have storeLo : GuardedRuns regions image s t1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 5 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, dstLo]; exact access.storeLo index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some t1 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have storeHi : GuardedRuns regions image t1 t2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image t1 6 (.base (.SD .x11 .x8 8)) (by decide) at1 rfl)
    · change regions.permits image (t1.getReg .x11 + 8#64).toNat 8 true = true
      rw [dstHi]; exact access.storeHi index hidx
    change (if accessValid (t1.getReg .x11 + 8#64) 8 then some t2 else none) = _
    rw [storeHiOK]; rfl

  refine ⟨t2, storeLo.thenDo storeHi, at2, fun _ => rfl, fun a => ?_⟩
  change (t1.setMem (t1.getReg .x11 + 8#64) (t1.getReg .x8)).getMem a = _
  rw [readMem_writeMem, dstHi, show t1.getReg .x8 = v8 from h8]
  change (if a = word (destination n index + 8) then v8 else
    (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, dstLo, h7]

/-- `sd x8, 16(x11); sd x8, 24(x11)` — `pc 0x101c → 0x1024`.  Both sign limbs come
from the same register, so one value hypothesis suffices. -/
private theorem seg_stores_hi {n index : Nat} {v8 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (hidx : index < n) (hpc : s.pc = 0x101c)
    (hdst : s.getReg .x11 = word (destination n index))
    (h8 : s.getReg .x8 = v8) :
    ∃ f : State, GuardedRuns regions image s f 2 2 ∧ f.pc = 0x1024 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 24) then v8
        else if a = word (destination n index + 16) then v8
        else s.getMem a) := by
  let u1 := execInstrBr s (.SD .x11 .x8 16)
  let u2 := execInstrBr u1 (.SD .x11 .x8 24)

  have at1 : u1.pc = 0x1020 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : u2.pc = 0x1024 := by change u1.pc + 4 = _; rw [at1]; rfl

  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have dstHi2 : s.getReg .x11 + 16#64 = word (destination n index + 16) := by
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dstHi3 : u1.getReg .x11 + 24#64 = word (destination n index + 24) := by
    change s.getReg .x11 + 24#64 = _
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have storeHi2OK : accessValid (s.getReg .x11 + 16#64) 8 = true := by
    rw [dstHi2]; exact access_word (by omega) (destination_hi2_aligned _ _)
  have storeHi3OK : accessValid (u1.getReg .x11 + 24#64) 8 = true := by
    rw [dstHi3]; exact access_word (by omega) (destination_hi3_aligned _ _)

  have storeHi2 : GuardedRuns regions image s u1 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 7 (.base (.SD .x11 .x8 16)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 16#64).toNat 8 true = true
      rw [dstHi2]; exact access.storeHi2 index hidx
    change (if accessValid (s.getReg .x11 + 16#64) 8 then some u1 else none) = _
    rw [storeHi2OK]; rfl
  have storeHi3 : GuardedRuns regions image u1 u2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image u1 8 (.base (.SD .x11 .x8 24)) (by decide) at1 rfl)
    · change regions.permits image (u1.getReg .x11 + 24#64).toNat 8 true = true
      rw [dstHi3]; exact access.storeHi3 index hidx
    change (if accessValid (u1.getReg .x11 + 24#64) 8 then some u2 else none) = _
    rw [storeHi3OK]; rfl

  refine ⟨u2, storeHi2.thenDo storeHi3, at2, fun _ => rfl, fun a => ?_⟩
  change (u1.setMem (u1.getReg .x11 + 24#64) (u1.getReg .x8)).getMem a = _
  rw [readMem_writeMem, dstHi3, show u1.getReg .x8 = v8 from h8]
  change (if a = word (destination n index + 24) then v8 else
    (s.setMem (s.getReg .x11 + 16#64) (s.getReg .x8)).getMem a) = _
  rw [readMem_writeMem, dstHi2, h8]

/-- `add x10, x10, x6; addi x11, x11, 32; bne x11, x15, -32` — `pc 0x1024 → 0x100c`
on the back edge, `0x1030` on fall-through.  This is the segment that carries the
`BNE`'s `split`, which is exactly why it must sit on an opaque predecessor. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 424) (hidx : index < n) (hpc : s.pc = 0x1024)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x100c else 0x1030) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let w1 := execInstrBr s (.ADD .x10 .x10 .x6)
  let w2 := execInstrBr w1 (.ADDI .x11 .x11 32)
  let next := execInstrBr w2 (.BNE .x11 .x15 (-32))

  have at1 : w1.pc = 0x1028 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at2 : w2.pc = 0x102c := by change w1.pc + 4 = _; rw [at1]; rfl

  have advanceSrc : GuardedRuns regions image s w1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 9 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image w1 w2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image w1 10 (.base (.ADDI .x11 .x11 32)) (by decide) at1 rfl) rfl rfl
  have branch : GuardedRuns regions image w2 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image w2 11 (.base (.BNE .x11 .x15 (-32))) (by decide) at2 rfl) rfl rfl

  have dstNext : w2.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 32 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : w2.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x100c else 0x1030 := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : w2.getReg .x11 ≠ w2.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, at2, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : w2.getReg .x11 = w2.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at2]
  have nextRegs (r : Reg) : next.getReg r = w2.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = w2.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

/-- The row body, composed from the four segments above. -/
private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424) (hi : index < n)
    (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 9 9 ∧ AtRow n (index + 1) input next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi

  obtain ⟨f2, run2, pc2, x6_2, x7_2, x8_2, x10_2, x11_2, x15_2, mem2⟩ :=
    seg_loads access dims hi row
  obtain ⟨f4, run4, pc4, regs4, mem4⟩ :=
    seg_stores_lo (v7 := input ⟨index, hi⟩) (v8 := signWord (input ⟨index, hi⟩))
      access dims hi pc2 (x11_2.trans row.dst) x7_2 x8_2
  obtain ⟨f6, run6, pc6, regs6, mem6⟩ :=
    seg_stores_hi (v8 := signWord (input ⟨index, hi⟩)) access dims hi pc4
      ((regs4 .x11).trans (x11_2.trans row.dst)) ((regs4 .x8).trans x8_2)
  obtain ⟨next, runNext, pcNext, x6_n, x10_n, x11_n, x15_n, memNext⟩ :=
    seg_advance dims hi pc6
      ((regs6 .x11).trans ((regs4 .x11).trans (x11_2.trans row.dst)))
      ((regs6 .x15).trans ((regs4 .x15).trans (x15_2.trans row.limit)))

  refine ⟨next, run2.thenDo run4 |>.thenDo run6 |>.thenDo runNext, ?_⟩

  have strideSame : f6.getReg .x6 = word (8 * n) :=
    (regs6 .x6).trans ((regs4 .x6).trans (x6_2.trans row.stride))
  have srcSame : f6.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index)) :=
    (regs6 .x10).trans ((regs4 .x10).trans (x10_2.trans row.src))
  have limitSame : f6.getReg .x15 = word (destination n n) :=
    (regs6 .x15).trans ((regs4 .x15).trans (x15_2.trans row.limit))

  -- The four stores, composed back into one memory image.
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 24) then signWord (input ⟨index, hi⟩)
      else if a = word (destination n index + 16) then signWord (input ⟨index, hi⟩)
      else if a = word (destination n index + 8) then signWord (input ⟨index, hi⟩)
      else if a = word (destination n index) then input ⟨index, hi⟩ else s.getMem a := by
    rw [memNext a, mem6 a, mem4 a, mem2 a]

  -- Writes land strictly past every source word and past every earlier slot.
  have loNeHi : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hi2NeHi3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)

  refine ⟨pcNext, ?_, ?_, x11_n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact x6_n.trans strideSame
  · rw [x10_n, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact x15_n.trans limitSame
  · intro i
    rw [nextMem, if_neg (read_write_separate_hi3 dims i.isLt hi),
      if_neg (read_write_separate_hi2 dims i.isLt hi),
      if_neg (read_write_separate_hi dims i.isLt hi),
      if_neg (read_write_separate dims i.isLt hi), row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg loNeHi3, if_neg loNeHi2, if_neg loNeHi, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsLo i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hiNeHi3, if_neg hiNeHi2, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hi2NeHi3, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo, row.outputsHi3 i (by omega)]

/-- Compose the checked nine-instruction loop one row at a time. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (9 * k) (9 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 424)
    (enough : 9 * n + 6 ≤ fuel)
    (limb : s.getReg .x13 = word 1) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = signWord (input i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (input i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (input i)) ∧
      result.cycles = 9 * n + 6 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 1)
  let d1 := execInstrBr d0 (.BNE .x13 .x9 56)
  let start := execInstrBr d1 (.SLLI .x6 .x12 3)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (1 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 1 := limb
  have heqk : d0.getReg .x13 = d0.getReg .x9 := by rw [reg9, reg13]; rfl
  have atd1 : d1.pc = 0x1008 := by
    simp [d1, execInstrBr, heqk, MachineState.setPC, atd0]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  have dispatch0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 1)) (by decide) pc rfl) rfl rfl
  have dispatch1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BNE .x13 .x9 56)) (by decide) atd0 rfl) rfl rfl
  have entry : GuardedRuns regions image d1 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 2 (.base (.SLLI .x6 .x12 3)) (by decide) atd1 rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega), fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · change d1.pc + 4 = if 0 < n then _ else _; rw [atd1, if_pos (by omega)]; rfl
    · change d1.getReg .x12 <<< 3 = _
      rw [d1Regs, show d0.getReg .x12 = s.getReg .x12 from rfl, count, stride_shift]
    · change d1.getReg .x10 = word _
      rw [d1Regs, show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d1.getReg .x11 = word _
      rw [d1Regs, show d0.getReg .x11 = s.getReg .x11 from rfl]
      simpa [destination] using dst
    · change d1.getReg .x15 = _
      rw [d1Regs, show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val))
        = s.getMem (word (source n i.val)) from rfl]
      exact inputs i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1030 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1034 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1038 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 12 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 13 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := dispatch0.thenDo dispatch1 |>.thenDo entry |>.thenDo rows
    |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 14 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (9 * n + 6))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 9 * n + 1 + 1) + (fuel - (9 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt,
    fun i => copied.outputsHi2 i i.isLt, fun i => copied.outputsHi3 i i.isLt,
    by dsimp; omega⟩

/-- The same copy loop fits the common budget at every dimension and precision
through the cutoff. Extra reserved scratch and unused cycle fuel do not affect
the output. -/
theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p)
    (hp : p ≤ 188) (S : Nat) (enough : 9 * n + 6 ≤ W)
    (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 9 * n + 6 := by
  let initial := riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1
  have hp1 : 1 ≤ p := by omega
  have iw : inputLimbs p = 1 := inLimbs_one p hp1 hp
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 4 := outLimbs_four p hp1 (by omega)
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 3064991081731777716716694054300618367237478244367204352 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initialWords : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = BitVec.ofInt 64 (basis i ⟨0, pos⟩) := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1 i 0
      (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    rw [h]
    simp [signedLimb]
  have limbKey : initial.getReg .x13 = word 1 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 1
    rw [iw]
  obtain ⟨succeeded, outLo, outHi, outHi2, outHi3, cycles⟩ := execute_copy initial
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess pos hn hp S) pos (by omega) enough
    limbKey rfl rfl (congrArg word base) rfl (congrArg word limitEq) initialWords
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  -- The entry fits well inside a single signed limb, so the shift is the sign extension.
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 63 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le_188 p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 63 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 63 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo : -(2:Int)^63 ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int)^63 ≤ -(2:Int)^63) (abs_lt.mp habs).1.le
  have hhi : basis i ⟨0, pos⟩ < (2:Int)^63 :=
    lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)
  -- All four stored words agree with the specified signed-limb encoding.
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
    rw [addr0, outLo i]; simp [signedLimb]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, outHi i]; exact sign_limb _ 1 (by omega) hlo hhi
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, outHi2 i]; exact sign_limb _ 2 (by omega) hlo hhi
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 4 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, outHi3 i]; exact sign_limb _ 3 (by omega) hlo hhi
  simp only [riscvDimensionOutput, ow]
  rw [decodeSigned_congr 4 _ (signedLimb (basis i ⟨0, pos⟩)) (by
    intro j hj
    interval_cases j
    · exact key0
    · exact key1
    · exact key2
    · exact key3)]
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end L1

/-! ### Two input limbs per entry (`189 ≤ p`), five output limbs

Entry `(i,0)` occupies the two words at `source n i` and `source n i + 8`; the
row stride is `16 n`.  The loop stores both input limbs verbatim and then the
sign limb `srai x9, x8, 63` **three times**, because the aligned gamma `2^181`
makes `outputLimbs p a b = inputLimbs p + 3 = 5` on this half of the dispatch. -/
namespace L2

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * row)
private def destination (n row : Nat) :=
  DIMENSION_INPUT_BASE + 8 * (1 + 2 * n * n) + 40 * row

/-- `2 n i + 2 n ≤ 2 n^2` for `i < n`: the row offset of a strict prefix row. -/
private theorem row_offset {n i : Nat} (hi : i < n) : 2 * n * i + 2 * n ≤ 2 * n * n := by
  have hstep := Nat.mul_le_mul_left (2 * n) (show i + 1 ≤ n by omega)
  rw [Nat.mul_succ] at hstep
  exact hstep

private theorem square_bound {n : Nat} (dims : n ≤ 424) : 2 * n * n ≤ 2 * 424 * 424 :=
  Nat.mul_le_mul (by omega) dims

private theorem swap_two (n : Nat) : n * n * 2 = 2 * n * n := by ring

private theorem address_bounds {n i j : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n) :
    source n i + 16 ≤ destination n j ∧ destination n j + 40 ≤ MEMORY_BYTES := by
  have hrow := row_offset hi
  have hsize := square_bound dims
  have hj' : j < 424 := by omega
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem sentinel_bound {n j : Nat} (dims : n ≤ 424) (hj : j ≤ n) :
    destination n j + 40 ≤ MEMORY_BYTES := by
  have hsize := square_bound dims
  have : j ≤ 424 := by omega
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi_aligned (n row : Nat) : (destination n row + 8) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi2_aligned (n row : Nat) : (destination n row + 16) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi3_aligned (n row : Nat) : (destination n row + 24) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem destination_hi4_aligned (n row : Nat) :
    (destination n row + 32) % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

private theorem source_aligned (n row : Nat) : source n row % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem source_hi_aligned (n row : Nat) : (source n row + 8) % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  loadLo : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  loadHi : ∀ i < n, regions.permits image (word (source n i + 8)).toNat 8 false = true
  storeLo : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true
  storeHi2 : ∀ i < n, regions.permits image (word (destination n i + 16)).toNat 8 true = true
  storeHi3 : ∀ i < n, regions.permits image (word (destination n i + 24)).toNat 8 true = true
  storeHi4 : ∀ i < n, regions.permits image (word (destination n i + 32)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hpos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hp : p ≤ 424) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1) := by
  have iw : inputLimbs p = 2 := inLimbs_two p hlo hp
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 5 := outLimbs_five p hlo hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i + 8) 8
        = true := by
      have hrow := row_offset hi
      have hcomm := swap_two n
      simp [regionContains, source, inputBytes, iw]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 8) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 16 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 16) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 24 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 24) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 32 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 3064991081731777716716694054300618367237478244367204352 1)
        (destination n i + 32) 8 = true := by
      have hcomm := swap_two n
      have hrow := row_offset hi
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]

/-- Reads land strictly below every write. -/
private theorem addr_ne {n i j a b : Nat} (dims : n ≤ 424) (hi : i < n) (hj : j < n)
    (ha : a = source n i ∨ a = source n i + 8)
    (hb : b = destination n j ∨ b = destination n j + 8 ∨ b = destination n j + 16
      ∨ b = destination n j + 24 ∨ b = destination n j + 32) :
    word a ≠ word b := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    exact encoded_ne (by omega) (by omega) (by omega)

private theorem stride_shift (n : Nat) : word n <<< 4 = word (16 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 16 = word (16 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-- Control and memory at the row boundary. -/
private structure AtRow (n index : Nat) (lo hi : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1040 else 0x106c
  stride : s.getReg .x6 = word (16 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index))
  dst : s.getReg .x11 = word (destination n index)
  limit : s.getReg .x15 = word (destination n n)
  inputsLo : ∀ i : Fin n, s.getMem (word (source n i.val)) = lo i
  inputsHi : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = hi i
  outputsLo : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = lo i
  outputsHi : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val + 8)) = hi i
  outputsHi2 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 16)) = signWord (hi i)
  outputsHi3 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 24)) = signWord (hi i)
  outputsHi4 : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 32)) = signWord (hi i)

/-! ### The loop body, in three opaque-state segments

`MachineState` has eight fields, so `{s with ... }` elaborates to an eight-argument
`MachineState.mk` carrying seven textual copies of `s`; a `d`-instruction textual nest
of `execInstrBr` is therefore `Θ(7^d)`.  A single eleven-instruction `let` chain for
this body is `7^11 ≈ 2.0 · 10^9` and does not elaborate.  Each segment below instead
hands its successor on as an opaque `∃ f : State`, exposing only the `pc`, the registers
and the memory image that the next segment needs, so no nest here is deeper than five
instructions (`7^5 = 16807`) and every proof term stays `O(1)` per step. -/

/-- `ld x7, 8(x10); ld x8, 16(x10); srai x9, x8, 63` — `pc 0x1040 → 0x104c`. -/
private theorem seg_loads {n index : Nat} {lo hi : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (hidx : index < n) (row : AtRow n index lo hi s) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧ f.pc = 0x104c ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x7 = lo ⟨index, hidx⟩ ∧
      f.getReg .x8 = hi ⟨index, hidx⟩ ∧
      f.getReg .x9 = signWord (hi ⟨index, hidx⟩) ∧
      f.getReg .x10 = s.getReg .x10 ∧
      f.getReg .x11 = s.getReg .x11 ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.LD .x8 .x10 16)
  let s3 := execInstrBr s2 (.SRAI .x9 .x8 63)

  have pc : s.pc = 0x1040 := row.pc.trans (if_pos hidx)
  have at1 : s1.pc = 0x1044 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1048 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x104c := by change s2.pc + 4 = _; rw [at2]; rfl

  have srcLo : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have srcHi : s1.getReg .x10 + 16 = word (source n index + 8) := by
    change s.getReg .x10 + 16 = _
    rw [row.src]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have loadLoOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcLo]; exact access_word (by omega) (source_aligned _ _)
  have loadHiOK : accessValid (s1.getReg .x10 + 16) 8 = true := by
    rw [srcHi]; exact access_word (by omega) (source_hi_aligned _ _)

  have loadedLo : s1.getReg .x7 = lo ⟨index, hidx⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [srcLo]; exact row.inputsLo ⟨index, hidx⟩
  have loadedHi : s2.getReg .x8 = hi ⟨index, hidx⟩ := by
    change s1.getMem (s1.getReg .x10 + 16) = _
    rw [srcHi]
    change s.getMem (word (source n index + 8)) = _
    exact row.inputsHi ⟨index, hidx⟩
  have signed : s3.getReg .x9 = signWord (hi ⟨index, hidx⟩) := by
    have reduce : s3.getReg .x9 = BitVec.sshiftRight (s2.getReg .x8) 63 := rfl
    rw [reduce, loadedHi]

  have load1 : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 16 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcLo]; exact access.loadLo index hidx
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadLoOK]; rfl
  have load2 : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 17 (.base (.LD .x8 .x10 16)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x10 + 16).toNat 8 false = true
      rw [srcHi]; exact access.loadHi index hidx
    change (if accessValid (s1.getReg .x10 + 16) 8 then some s2 else none) = _
    rw [loadHiOK]; rfl
  have shift : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 18 (.base (.SRAI .x9 .x8 63)) (by decide) at2 rfl) rfl rfl

  exact ⟨s3, load1.thenDo load2 |>.thenDo shift, at3, rfl, loadedLo, loadedHi, signed,
    rfl, rfl, rfl, fun _ => rfl⟩

/-- `sd 0(x11), x7; sd 8(x11), x8; sd 16(x11), x9; sd 24(x11), x9; sd 32(x11), x9` —
`pc 0x104c → 0x1060`.  Stores never touch the register file, so the successor's
registers are handed back wholesale. -/
private theorem seg_stores {n index : Nat} {v7 v8 v9 : Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (hidx : index < n) (hpc : s.pc = 0x104c)
    (hdst : s.getReg .x11 = word (destination n index))
    (h7 : s.getReg .x7 = v7) (h8 : s.getReg .x8 = v8) (h9 : s.getReg .x9 = v9) :
    ∃ f : State, GuardedRuns regions image s f 5 5 ∧ f.pc = 0x1060 ∧
      (∀ r : Reg, f.getReg r = s.getReg r) ∧
      (∀ a : Word, f.getMem a =
        if a = word (destination n index + 32) then v9
        else if a = word (destination n index + 24) then v9
        else if a = word (destination n index + 16) then v9
        else if a = word (destination n index + 8) then v8
        else if a = word (destination n index) then v7
        else s.getMem a) := by
  let s4 := execInstrBr s (.SD .x11 .x7 0)
  let s5 := execInstrBr s4 (.SD .x11 .x8 8)
  let s6 := execInstrBr s5 (.SD .x11 .x9 16)
  let s6b := execInstrBr s6 (.SD .x11 .x9 24)
  let s6c := execInstrBr s6b (.SD .x11 .x9 32)

  have at4 : s4.pc = 0x1050 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at5 : s5.pc = 0x1054 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1058 := by change s5.pc + 4 = _; rw [at5]; rfl
  have at6b : s6b.pc = 0x105c := by change s6.pc + 4 = _; rw [at6]; rfl
  have at6c : s6c.pc = 0x1060 := by change s6b.pc + 4 = _; rw [at6b]; rfl

  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx
  have dstLo : s.getReg .x11 = word (destination n index) := hdst
  have dstHi : s4.getReg .x11 + 8#64 = word (destination n index + 8) := by
    change s.getReg .x11 + 8#64 = _
    rw [hdst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]
  have dstHi2 : s5.getReg .x11 + 16#64 = word (destination n index + 16) := by
    change s.getReg .x11 + 16#64 = _
    rw [hdst]; change word _ + word 16 = _
    rw [← BitVec.ofNat_add]
  have dstHi3 : s6.getReg .x11 + 24#64 = word (destination n index + 24) := by
    change s.getReg .x11 + 24#64 = _
    rw [hdst]; change word _ + word 24 = _
    rw [← BitVec.ofNat_add]
  have dstHi4 : s6b.getReg .x11 + 32#64 = word (destination n index + 32) := by
    change s.getReg .x11 + 32#64 = _
    rw [hdst]; change word _ + word 32 = _
    rw [← BitVec.ofNat_add]
  have storeLoOK : accessValid (s.getReg .x11) 8 = true := by
    rw [dstLo]; exact access_word (by omega) (destination_aligned _ _)
  have storeHiOK : accessValid (s4.getReg .x11 + 8#64) 8 = true := by
    rw [dstHi]; exact access_word (by omega) (destination_hi_aligned _ _)
  have storeHi2OK : accessValid (s5.getReg .x11 + 16#64) 8 = true := by
    rw [dstHi2]; exact access_word (by omega) (destination_hi2_aligned _ _)
  have storeHi3OK : accessValid (s6.getReg .x11 + 24#64) 8 = true := by
    rw [dstHi3]; exact access_word (by omega) (destination_hi3_aligned _ _)
  have storeHi4OK : accessValid (s6b.getReg .x11 + 32#64) 8 = true := by
    rw [dstHi4]; exact access_word (by omega) (destination_hi4_aligned _ _)

  have storeLo : GuardedRuns regions image s s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s 19 (.base (.SD .x11 .x7 0)) (by decide) hpc rfl)
    · change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero, dstLo]; exact access.storeLo index hidx
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s4 else none) = _
    rw [BitVec.add_zero, storeLoOK]; rfl
  have storeHi : GuardedRuns regions image s4 s5 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s4 20 (.base (.SD .x11 .x8 8)) (by decide) at4 rfl)
    · change regions.permits image (s4.getReg .x11 + 8#64).toNat 8 true = true
      rw [dstHi]; exact access.storeHi index hidx
    change (if accessValid (s4.getReg .x11 + 8#64) 8 then some s5 else none) = _
    rw [storeHiOK]; rfl
  have storeHi2 : GuardedRuns regions image s5 s6 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s5 21 (.base (.SD .x11 .x9 16)) (by decide) at5 rfl)
    · change regions.permits image (s5.getReg .x11 + 16#64).toNat 8 true = true
      rw [dstHi2]; exact access.storeHi2 index hidx
    change (if accessValid (s5.getReg .x11 + 16#64) 8 then some s6 else none) = _
    rw [storeHi2OK]; rfl
  have storeHi3 : GuardedRuns regions image s6 s6b 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s6 22 (.base (.SD .x11 .x9 24)) (by decide) at6 rfl)
    · change regions.permits image (s6.getReg .x11 + 24#64).toNat 8 true = true
      rw [dstHi3]; exact access.storeHi3 index hidx
    change (if accessValid (s6.getReg .x11 + 24#64) 8 then some s6b else none) = _
    rw [storeHi3OK]; rfl
  have storeHi4 : GuardedRuns regions image s6b s6c 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s6b 23 (.base (.SD .x11 .x9 32)) (by decide) at6b rfl)
    · change regions.permits image (s6b.getReg .x11 + 32#64).toNat 8 true = true
      rw [dstHi4]; exact access.storeHi4 index hidx
    change (if accessValid (s6b.getReg .x11 + 32#64) 8 then some s6c else none) = _
    rw [storeHi4OK]; rfl

  refine ⟨s6c, storeLo.thenDo storeHi |>.thenDo storeHi2 |>.thenDo storeHi3
    |>.thenDo storeHi4, at6c, fun _ => rfl, fun a => ?_⟩
  change (s6b.setMem (s6b.getReg .x11 + 32#64) (s6b.getReg .x9)).getMem a = _
  rw [readMem_writeMem, dstHi4, show s6b.getReg .x9 = v9 from h9]
  change (if a = word (destination n index + 32) then v9 else
    (s6.setMem (s6.getReg .x11 + 24#64) (s6.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, dstHi3, show s6.getReg .x9 = v9 from h9]
  change (if a = word (destination n index + 32) then v9 else
    if a = word (destination n index + 24) then v9 else
    (s5.setMem (s5.getReg .x11 + 16#64) (s5.getReg .x9)).getMem a) = _
  rw [readMem_writeMem, dstHi2, show s5.getReg .x9 = v9 from h9]
  change (if a = word (destination n index + 32) then v9 else
    if a = word (destination n index + 24) then v9 else
    if a = word (destination n index + 16) then v9 else
    (s4.setMem (s4.getReg .x11 + 8#64) (s4.getReg .x8)).getMem a) = _
  rw [readMem_writeMem, dstHi, show s4.getReg .x8 = v8 from h8]
  change (if a = word (destination n index + 32) then v9 else
    if a = word (destination n index + 24) then v9 else
    if a = word (destination n index + 16) then v9 else
    if a = word (destination n index + 8) then v8 else
    (s.setMem (s.getReg .x11 + 0#64) (s.getReg .x7)).getMem a) = _
  rw [BitVec.add_zero, readMem_writeMem, dstLo, h7]

/-- `add x10, x10, x6; addi x11, x11, 40; bne x11, x15, -40` — `pc 0x1060 → 0x1040`
on the back edge, `0x106c` on fall-through.  This is the segment that carries the
`BNE`'s `split`, which is exactly why it must sit on an opaque predecessor. -/
private theorem seg_advance {n index : Nat} {s : State}
    {regions : MemoryRegions} (dims : n ≤ 424) (hidx : index < n) (hpc : s.pc = 0x1060)
    (hdst : s.getReg .x11 = word (destination n index))
    (hlim : s.getReg .x15 = word (destination n n)) :
    ∃ f : State, GuardedRuns regions image s f 3 3 ∧
      f.pc = (if index + 1 < n then 0x1040 else 0x106c) ∧
      f.getReg .x6 = s.getReg .x6 ∧
      f.getReg .x10 = s.getReg .x10 + s.getReg .x6 ∧
      f.getReg .x11 = word (destination n (index + 1)) ∧
      f.getReg .x15 = s.getReg .x15 ∧
      (∀ a : Word, f.getMem a = s.getMem a) := by
  let s7 := execInstrBr s (.ADD .x10 .x10 .x6)
  let s8 := execInstrBr s7 (.ADDI .x11 .x11 40)
  let next := execInstrBr s8 (.BNE .x11 .x15 (-40))

  have at7 : s7.pc = 0x1064 := by change s.pc + 4 = _; rw [hpc]; rfl
  have at8 : s8.pc = 0x1068 := by change s7.pc + 4 = _; rw [at7]; rfl

  have advanceSrc : GuardedRuns regions image s s7 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 24 (.base (.ADD .x10 .x10 .x6)) (by decide) hpc rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s7 s8 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s7 25 (.base (.ADDI .x11 .x11 40)) (by decide) at7 rfl) rfl rfl
  have branch : GuardedRuns regions image s8 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s8 26 (.base (.BNE .x11 .x15 (-40))) (by decide) at8 rfl) rfl rfl

  have dstNext : s8.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 40 = _
    rw [hdst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have limitSame : s8.getReg .x15 = word (destination n n) := hlim

  have nextPC : next.pc = if index + 1 < n then 0x1040 else 0x106c := by
    by_cases more : index + 1 < n
    · have h1 := sentinel_bound dims (show index + 1 ≤ n by omega)
      have h2 := sentinel_bound dims (le_refl n)
      unfold MEMORY_BYTES at h1 h2
      have hne : s8.getReg .x11 ≠ s8.getReg .x15 := by
        rw [dstNext, limitSame]
        exact encoded_ne (by omega) (by omega) (by unfold destination; omega)
      simp [next, execInstrBr, hne, more, MachineState.setPC, at8, signExtend13]
    · have same : index + 1 = n := by omega
      have heq : s8.getReg .x11 = s8.getReg .x15 := by
        rw [dstNext, limitSame, same]
      simp [next, execInstrBr, heq, more, MachineState.setPC, at8]
  have nextRegs (r : Reg) : next.getReg r = s8.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have nextMem (a : Word) : next.getMem a = s8.getMem a := by
    dsimp [next, execInstrBr]; split <;> simp

  exact ⟨next, advanceSrc.thenDo advanceDst |>.thenDo branch, nextPC,
    (nextRegs .x6).trans rfl, (nextRegs .x10).trans rfl, (nextRegs .x11).trans dstNext,
    (nextRegs .x15).trans rfl, fun a => (nextMem a).trans rfl⟩

private theorem row_step {n index : Nat} {lo hi : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424) (hidx : index < n)
    (row : AtRow n index lo hi s) :
    ∃ next, GuardedRuns regions image s next 11 11 ∧ AtRow n (index + 1) lo hi next := by
  obtain ⟨separate, inMemory⟩ := address_bounds dims hidx hidx

  obtain ⟨f3, run3, pc3, x6_3, x7_3, x8_3, x9_3, x10_3, x11_3, x15_3, mem3⟩ :=
    seg_loads access dims hidx row
  obtain ⟨f6b, run6b, pc6b, regs6b, mem6b⟩ :=
    seg_stores (v7 := lo ⟨index, hidx⟩) (v8 := hi ⟨index, hidx⟩)
      (v9 := signWord (hi ⟨index, hidx⟩))
      access dims hidx pc3 (x11_3.trans row.dst) x7_3 x8_3 x9_3
  obtain ⟨next, runNext, pcNext, x6_n, x10_n, x11_n, x15_n, memNext⟩ :=
    seg_advance dims hidx pc6b
      ((regs6b .x11).trans (x11_3.trans row.dst))
      ((regs6b .x15).trans (x15_3.trans row.limit))

  refine ⟨next, run3.thenDo run6b |>.thenDo runNext, ?_⟩

  have strideSame : f6b.getReg .x6 = word (16 * n) :=
    (regs6b .x6).trans (x6_3.trans row.stride)
  have srcSame : f6b.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (2 * n * index)) :=
    (regs6b .x10).trans (x10_3.trans row.src)
  have limitSame : f6b.getReg .x15 = word (destination n n) :=
    (regs6b .x15).trans (x15_3.trans row.limit)

  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 32) then signWord (hi ⟨index, hidx⟩)
      else if a = word (destination n index + 24) then signWord (hi ⟨index, hidx⟩)
      else if a = word (destination n index + 16) then signWord (hi ⟨index, hidx⟩)
      else if a = word (destination n index + 8) then hi ⟨index, hidx⟩
      else if a = word (destination n index) then lo ⟨index, hidx⟩ else s.getMem a := by
    rw [memNext a, mem6b a, mem3 a]

  have loNeHi : word (destination n index) ≠ word (destination n index + 8) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi2 : word (destination n index) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi3 : word (destination n index) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi2 : word (destination n index + 8) ≠ word (destination n index + 16) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi3 : word (destination n index + 8) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hi2NeHi3 : word (destination n index + 16) ≠ word (destination n index + 24) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have loNeHi4 : word (destination n index) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hiNeHi4 : word (destination n index + 8) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hi2NeHi4 : word (destination n index + 16) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)
  have hi3NeHi4 : word (destination n index + 24) ≠ word (destination n index + 32) := by
    unfold MEMORY_BYTES at inMemory
    exact encoded_ne (by omega) (by omega) (by omega)

  refine ⟨pcNext, ?_, ?_, x11_n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact x6_n.trans strideSame
  · rw [x10_n, srcSame, strideSame, ← BitVec.ofNat_add]
    apply congrArg word; ring
  · exact x15_n.trans limitSame
  · intro i
    rw [nextMem,
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inr (Or.inl rfl)))),
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inr (Or.inl rfl))),
      if_neg (addr_ne dims i.isLt hidx (Or.inl rfl) (Or.inl rfl)), row.inputsLo]
  · intro i
    rw [nextMem,
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))),
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inr (Or.inl rfl)))),
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inr (Or.inl rfl))),
      if_neg (addr_ne dims i.isLt hidx (Or.inr rfl) (Or.inl rfl)), row.inputsHi]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg loNeHi4, if_neg loNeHi3, if_neg loNeHi2, if_neg loNeHi, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi4 : word (destination n i.val) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi3 : word (destination n i.val) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi4, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo,
        row.outputsLo i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hiNeHi4, if_neg hiNeHi3, if_neg hiNeHi2, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi4 : word (destination n i.val + 8) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi3 : word (destination n i.val + 8) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 8) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 8) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 8) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi4, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo,
        row.outputsHi i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hi2NeHi4, if_neg hi2NeHi3, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi4 : word (destination n i.val + 16) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi3 : word (destination n i.val + 16) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 16) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 16) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 16) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi4, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo,
        row.outputsHi2 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg hi3NeHi4, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi4 : word (destination n i.val + 24) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi3 : word (destination n i.val + 24) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 24) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 24) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 24) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi4, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo,
        row.outputsHi3 i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hidx i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have neHi4 : word (destination n i.val + 32) ≠ word (destination n index + 32) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi3 : word (destination n i.val + 32) ≠ word (destination n index + 24) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi2 : word (destination n i.val + 32) ≠ word (destination n index + 16) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neHi : word (destination n i.val + 32) ≠ word (destination n index + 8) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      have neLo : word (destination n i.val + 32) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg neHi4, if_neg neHi3, if_neg neHi2, if_neg neHi, if_neg neLo,
        row.outputsHi4 i (by omega)]

private theorem copy_rows {n : Nat} {lo hi : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 424)
    (initial : AtRow n 0 lo hi start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (11 * k) (11 * k) ∧
      AtRow n k lo hi finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (lo hi : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 424)
    (enough : 11 * n + 6 ≤ fuel)
    (limb : s.getReg .x13 = word 2) (pc : s.pc = 0x1000)
    (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (limit : s.getReg .x15 = word (destination n n))
    (inputsLo : ∀ i : Fin n, s.getMem (word (source n i.val)) = lo i)
    (inputsHi : ∀ i : Fin n, s.getMem (word (source n i.val + 8)) = hi i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = lo i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 8)) = hi i) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 16)) = signWord (hi i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 24)) = signWord (hi i)) ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val + 32)) = signWord (hi i)) ∧
      result.cycles = 11 * n + 6 := by
  let d0 := execInstrBr s (.ADDI .x9 .x0 1)
  let d1 := execInstrBr d0 (.BNE .x13 .x9 56)
  let start := execInstrBr d1 (.SLLI .x6 .x12 4)
  have atd0 : d0.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have reg9 : d0.getReg .x9 = (1 : Word) := rfl
  have reg13 : d0.getReg .x13 = word 2 := limb
  have hne : d0.getReg .x13 ≠ d0.getReg .x9 := by rw [reg9, reg13]; decide
  have atd1 : d1.pc = 0x103c := by
    simp [d1, execInstrBr, hne, MachineState.setPC, atd0, signExtend13]
  have d1Regs : ∀ r : Reg, d1.getReg r = d0.getReg r := by
    intro r; dsimp [d1, execInstrBr]; split <;> simp
  have d1Mem : ∀ a : Word, d1.getMem a = d0.getMem a := by
    intro a; dsimp [d1, execInstrBr]; split <;> simp
  have dispatch0 : GuardedRuns regions image s d0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.ADDI .x9 .x0 1)) (by decide) pc rfl) rfl rfl
  have dispatch1 : GuardedRuns regions image d0 d1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d0 1 (.base (.BNE .x13 .x9 56)) (by decide) atd0 rfl) rfl rfl
  have entry : GuardedRuns regions image d1 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image d1 15 (.base (.SLLI .x6 .x12 4)) (by decide) atd1 rfl) rfl rfl
  have atZero : AtRow n 0 lo hi start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega), fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega), fun _ h => False.elim (by omega)⟩
    · change d1.pc + 4 = if 0 < n then _ else _; rw [atd1, if_pos (by omega)]; rfl
    · change d1.getReg .x12 <<< 4 = _
      rw [d1Regs, show d0.getReg .x12 = s.getReg .x12 from rfl, count, stride_shift]
    · change d1.getReg .x10 = word _
      rw [d1Regs, show d0.getReg .x10 = s.getReg .x10 from rfl]; simpa using src
    · change d1.getReg .x11 = word _
      rw [d1Regs, show d0.getReg .x11 = s.getReg .x11 from rfl]; simpa [destination] using dst
    · change d1.getReg .x15 = _
      rw [d1Regs, show d0.getReg .x15 = s.getReg .x15 from rfl]; exact limit
    · intro i; change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputsLo i
    · intro i; change d1.getMem _ = _
      rw [d1Mem, show d0.getMem (word (source n i.val + 8))
        = s.getMem (word (source n i.val + 8)) from rfl]
      exact inputsHi i
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x106c := by simpa using copied.pc
  let t1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have bt1 : t1.pc = 0x1070 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have bt2 : t2.pc = 0x1074 := by change t1.pc + 4 = _; rw [bt1]; rfl
  have setHalt : GuardedRuns regions image finish t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 27 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 28 (.base (.ADDI .x10 .x0 0)) (by decide) bt1 rfl) rfl rfl
  have steps := dispatch0.thenDo dispatch1 |>.thenDo entry |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 29 (.base .ECALL) (by decide) bt2 rfl) rfl rfl (fuel - (11 * n + 6))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 11 * n + 1 + 1) + (fuel - (11 * n + 6) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputsLo i i.isLt, fun i => copied.outputsHi i i.isLt,
    fun i => copied.outputsHi2 i i.isLt, fun i => copied.outputsHi3 i i.isLt,
    fun i => copied.outputsHi4 i i.isLt, by dsimp; omega⟩

theorem solve {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hlo : 189 ≤ p)
    (hp : p ≤ 424) (S : Nat) (enough : 11 * n + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 11 * n + 6 := by
  let initial := riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1
  have iw : inputLimbs p = 2 := inLimbs_two p hlo hp
  have ow : outputLimbs p 3064991081731777716716694054300618367237478244367204352 1 = 5 := outLimbs_five p hlo hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    unfold riscvDimensionOutputBase inputBytes destination
    rw [iw]
    ring
  have limitEq : riscvDimensionOutputBase p n + outputBytes p n 3064991081731777716716694054300618367237478244367204352 1 = destination n n := by
    unfold riscvDimensionOutputBase inputBytes outputBytes destination
    rw [iw, ow]
    ring
  have initialLo : ∀ i : Fin n, initial.getMem (word (source n i.val))
      = signedLimb (basis i ⟨0, pos⟩) 0 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 0 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 0 + 1) = source n i.val := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have initialHi : ∀ i : Fin n, initial.getMem (word (source n i.val + 8))
      = signedLimb (basis i ⟨0, pos⟩) 1 := by
    intro i
    have h := Starter.initial_firstColumn (p := p) (k := n) (by omega) hn image basis S 3064991081731777716716694054300618367237478244367204352 1
      i 1 (by rw [iw]; omega)
    have addr : DIMENSION_INPUT_BASE + 8 * (n * i.val * inputLimbs p + 1 + 1)
        = source n i.val + 8 := by
      rw [iw]; unfold source; ring_nf
    rw [addr] at h
    exact h
  have limbKey : initial.getReg .x13 = word 2 := by
    change BitVec.ofNat 64 (inputLimbs p) = word 2
    rw [iw]
  obtain ⟨succeeded, outLo, outHi, outHi2, outHi3, outHi4, cycles⟩ := execute_copy initial
    (fun i => signedLimb (basis i ⟨0, pos⟩) 0) (fun i => signedLimb (basis i ⟨0, pos⟩) 1)
    (copyAccess pos hn hlo hp S) pos (by omega) enough limbKey rfl rfl (congrArg word base) rfl
    (congrArg word limitEq) initialLo initialHi
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  have entry := input.2 i ⟨0, pos⟩
  have hpow : (2 : Nat) ^ riscvDimensionEntryBits p ≤ 2 ^ 122 :=
    Nat.pow_le_pow_right (by norm_num) (entryBits_le p hp)
  have entry' : (basis i ⟨0, pos⟩).natAbs < 2 ^ 122 := entry.trans_le hpow
  have habs : |basis i ⟨0, pos⟩| < (2 : Int) ^ 122 := by
    rw [← Int.natCast_natAbs]; exact_mod_cast entry'
  have hlo2 : -(2:Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2:Int) ^ (64 * 2 - 1) ≤ -(2:Int)^122) (abs_lt.mp habs).1.le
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
    rw [addr0, outLo i]
  have key1 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 1)))
        = signedLimb (basis i ⟨0, pos⟩) 1 := by
    rw [addr1, outHi i]
  have key2 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 2)))
        = signedLimb (basis i ⟨0, pos⟩) 2 := by
    rw [addr2, outHi2 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 2) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key3 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 3)))
        = signedLimb (basis i ⟨0, pos⟩) 3 := by
    rw [addr3, outHi3 i]
    exact (Starter.signedLimb_high (x := basis i ⟨0, pos⟩) (w := 2) (j := 3) (by omega)
      hlo2 hhi2 (by omega)).symm
  have key4 : (execute image W initial
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))).state.getMem
      (word (riscvDimensionOutputBase p n + 8 * (i.val * 5 + 4)))
        = signedLimb (basis i ⟨0, pos⟩) 4 := by
    rw [addr4, outHi4 i]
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
  refine decodeSigned_signedLimb (by decide) _ ?_ ?_
  · exact le_trans (by norm_num) (abs_lt.mp habs).1.le
  · exact lt_of_lt_of_le (abs_lt.mp habs).2 (by norm_num)

end L2

/-- The dispatch covers both admitted limb keys through the cutoff. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 424)
    (S : Nat) (enough : 11 * n + 6 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 3064991081731777716716694054300618367237478244367204352 1)
      (some (dimensionRegions p n image S 3064991081731777716716694054300618367237478244367204352 1))
    result.exit = .success ∧ riscvDimensionOutput p n 3064991081731777716716694054300618367237478244367204352 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 11 * n + 6 := by
  by_cases h188 : p ≤ 188
  · obtain ⟨halted, out, cyc⟩ := L1.solve basis pos hn h188 S (show 9 * n + 6 ≤ W by omega) input
    exact ⟨halted, out, by omega⟩
  · obtain ⟨halted, out, cyc⟩ := L2.solve basis pos hn (by omega) hp S
      (show 11 * n + 6 ≤ W from enough) input
    exact ⟨halted, out, by omega⟩

end HermiteSVP.FirstColumnCopy
