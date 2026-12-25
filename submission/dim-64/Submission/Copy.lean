import Submission.Input

namespace HermiteSVP.FirstColumnCopy

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- `x6` holds the input row stride `8 * k` and `x15` (the scratch base supplied by
the ABI) already equals the output end `outputBase + 16 * k`, so the loop needs no
counter: each trip loads one signed coordinate of the first column, sign-extends it
into the second output limb, stores both limbs, advances both pointers, and loops
while the output pointer has not reached `x15`. The final ECALL is a successful
HALT. Output slots hold two limbs at every layout through cutoff 64. -/
def image : Image := ⟨[
  0x00361313, -- slli x6, x12, 3
  0x00853383, -- ld   x7, 8(x10)
  0x43F3D413, -- srai x8, x7, 63
  0x0075B023, -- sd   x7, 0(x11)
  0x0085B423, -- sd   x8, 8(x11)
  0x00650533, -- add  x10, x10, x6
  0x01058593, -- addi x11, x11, 16
  0xFEF594E3, -- bne  x11, x15, -24
  0x00100293, -- addi x5, x0, 1
  0x00000513, -- addi x10, x0, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 16 * row
private abbrev word := BitVec.ofNat 64

private theorem address_bounds {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    source n i + 8 ≤ destination n j ∧ destination n j + 16 ≤ MEMORY_BYTES := by
  have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
  have hsize := Nat.mul_le_mul dims dims
  unfold source destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

/-- The output end `destination n n` (which the ABI hands us in `x15`) stays in
range at every covered dimension. -/
private theorem destination_end_bounds {n : Nat} (dims : n ≤ 64) :
    destination n n + 16 ≤ MEMORY_BYTES := by
  have hsize := Nat.mul_le_mul dims dims
  unfold destination DIMENSION_INPUT_BASE MEMORY_BYTES
  omega

private theorem destination_aligned (n row : Nat) : destination n row % 8 = 0 := by
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- Consecutive output slots are 16 bytes apart, so earlier slots stay clear of
the two limbs written at row `j` whenever `i + 1 ≤ j`. -/
private theorem destination_step {n i j : Nat} (h : i + 1 ≤ j) :
    destination n i + 16 ≤ destination n j := by
  unfold destination
  omega

/-- Every output slot address (plus margin) stays below `2^64` through cutoff 64. -/
private theorem destination_lt_2pow {n row : Nat} (dims : n ≤ 64) (hrow : row ≤ n) :
    destination n row + 16 < 2 ^ 64 := by
  have hnn : n * n ≤ 64 * 64 := Nat.mul_le_mul dims dims
  unfold destination DIMENSION_INPUT_BASE
  omega

/-- These are the only data addresses touched by the copy loop. -/
private structure CopyAccess (n : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  store : ∀ i < n, regions.permits image (word (destination n i)).toNat 8 true = true
  storeHi : ∀ i < n, regions.permits image (word (destination n i + 8)).toNat 8 true = true

private theorem copyAccess {p n : Nat} (hp1 : 1 ≤ p) (hn : n ≤ p) (hp : p ≤ 64) (S : Nat) :
    CopyAccess n (dimensionRegions p n image S 68719476736 1) := by
  have iw : inputLimbs p = 1 := HermiteSVP.RiscvChallenge.inputLimbs_eq_one hp
  have ow : outputLimbs p 68719476736 1 = 2 := HermiteSVP.RiscvChallenge.outputLimbs_eq_two hp1 hp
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
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 68719476736 1)
        (destination n i) 8 = true := by
      simp [regionContains, destination, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow]
      omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i + 8 < 2^64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (riscvDimensionOutputBase p n, outputBytes p n 68719476736 1)
        (destination n i + 8) 8 = true := by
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

private theorem read_write_separate {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j) := by
  obtain ⟨h, h64⟩ := address_bounds dims hi hj
  unfold MEMORY_BYTES at h64
  exact encoded_ne (by omega) (by omega) (by omega)

private theorem read_write_separate_hi {n i j : Nat} (dims : n ≤ 64) (hi : i < n) (hj : j < n) :
    word (source n i) ≠ word (destination n j + 8) := by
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

/-- `srai x8, x7, 63` writes the sign-extension limb of the loaded coordinate:
for `|v| < 2^63` the arithmetic shift yields exactly `signedLimb v 1`. -/
private theorem srai_sign (v : Int) (lo : -(2 : Int) ^ 63 ≤ v) (hi : v < (2 : Int) ^ 63) :
    BitVec.sshiftRight (BitVec.ofInt 64 v) 63 = signedLimb v 1 := by
  rw [BitVec.sshiftRight]
  rw [BitVec.toInt_ofInt_eq_self (by decide) lo hi]
  rw [signedLimb]
  congr 1
  have hshift : v >>> 63 = v / (2 : Int) ^ 63 := by
    rw [Int.shiftRight_eq_div_pow]
    norm_cast
  rw [hshift]
  simp only [Nat.zero_add, Nat.mul_one]
  -- `v / 2^63 = v / 2^64` on `-2^63 ≤ v < 2^63`: both sides are the sign mask.
  by_cases hv : 0 ≤ v
  · have h63 : v / (2 : Int) ^ 63 = 0 := by omega
    have h64 : v / (2 : Int) ^ 64 = 0 := by omega
    rw [h63, h64]
  · have h63 : v / (2 : Int) ^ 63 = -1 := by omega
    have h64 : v / (2 : Int) ^ 64 = -1 := by omega
    rw [h63, h64]

/-- Control and memory at the row boundary. All source words are preserved.
The copied prefix of the output holds exactly the corresponding source words and
their sign-extension limbs. `x15` keeps the output end supplied by the ABI. -/
private structure AtRow (n index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1004 else 0x1020
  stride : s.getReg .x6 = word (8 * n)
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (destination n index)
  fin : s.getReg .x15 = word (destination n n)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i
  outputsHi : ∀ i : Fin n, i.val < index →
    s.getMem (word (destination n i.val + 8)) = BitVec.sshiftRight (input i) 63

private theorem row_step {n index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64) (hi : index < n)
    (row : AtRow n index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow n (index + 1) input next := by
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SRAI .x8 .x7 63)
  let s3 := execInstrBr s2 (.SD .x11 .x7 0)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADDI .x11 .x11 16)
  let next := execInstrBr s6 (.BNE .x11 .x15 (-24))

  have pc : s.pc = 0x1004 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1008 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x100c := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x1010 := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1014 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1018 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x101c := by change s5.pc + 4 = _; rw [at5]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s2.getReg .x11) 8 = true := by
    change accessValid (s.getReg .x11) 8 = true
    rw [row.dst]; exact access_word (by omega) (destination_aligned _ _)
  have storeHiOK : accessValid (s3.getReg .x11 + 8) 8 = true := by
    change accessValid (s.getReg .x11 + 8) 8 = true
    rw [row.dst]
    rw [show word (destination n index) + 8 = word (destination n index + 8) from
      BitVec.ofNat_add_ofNat _ _]
    apply access_word (by omega) (by
      have := destination_aligned n index
      omega)

  -- Each instruction is decoded from the submitted image at its actual PC.
  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 1 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have sign : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 2 (.base (.SRAI .x8 .x7 63)) (by decide) at1 rfl) rfl rfl
  have store : GuardedRuns regions image s2 s3 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s2 3 (.base (.SD .x11 .x7 0)) (by decide) at2 rfl)
    · change regions.permits image (s2.getReg .x11 + 0#64).toNat 8 true = true
      rw [BitVec.add_zero]; change regions.permits image (s.getReg .x11).toNat 8 true = true
      rw [row.dst]; exact access.store index hi
    change (if accessValid (s2.getReg .x11 + 0#64) 8 then some s3 else none) = _
    rw [BitVec.add_zero, storeOK]; rfl
  have storeHi : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s3 4 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [row.dst]
      rw [show word (destination n index) + 8 = word (destination n index + 8) from
        BitVec.ofNat_add_ofNat _ _]
      exact access.storeHi index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [storeHiOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 5 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 6 (.base (.ADDI .x11 .x11 16)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 7 (.base (.BNE .x11 .x15 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo sign |>.thenDo store |>.thenDo storeHi |>.thenDo advanceSrc |>.thenDo
    advanceDst |>.thenDo branch, ?_⟩

  -- The branch continues exactly while the output pointer has not reached the end.
  have advanced : s6.getReg .x11 = word (destination n (index + 1)) := by
    change s.getReg .x11 + word 16 = _
    rw [row.dst, ← BitVec.ofNat_add]; apply congrArg word; unfold destination; omega
  have nextPC : next.pc = if index + 1 < n then 0x1004 else 0x1020 := by
    by_cases more : index + 1 < n
    · have hend := destination_end_bounds dims
      unfold MEMORY_BYTES at hend
      have hlt2 : index + 1 ≤ n := by omega
      have hd1 := destination_lt_2pow dims hlt2
      have hdn := destination_lt_2pow dims (le_refl n)
      have hstep := destination_step (n := n) (i := index + 1) (j := n) (by omega)
      have ne := encoded_ne (a := destination n (index + 1)) (b := destination n n)
        (by omega) (by omega) (by omega)
      simp [next, execInstrBr, advanced, row.fin, ne, more, MachineState.setPC, at6,
        show s6.getReg .x15 = s.getReg .x15 from rfl, signExtend13]
    · have done : index + 1 = n := by omega
      simp [next, execInstrBr, advanced, row.fin, done, more, MachineState.setPC, at6,
        show s6.getReg .x15 = s.getReg .x15 from rfl, word]
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have loaded : s2.getReg .x7 = input ⟨index, hi⟩ := by
    change s.getMem (s.getReg .x10 + 8) = _
    rw [srcWord, row.inputs ⟨index, hi⟩]
  have signValue : s2.getReg .x8 = BitVec.sshiftRight (input ⟨index, hi⟩) 63 := by
    change BitVec.sshiftRight (s1.getReg .x7) 63 = _
    rw [show s1.getReg .x7 = s2.getReg .x7 from rfl, loaded]
  have nextMem (a : Word) : next.getMem a =
      if a = word (destination n index + 8) then BitVec.sshiftRight (input ⟨index, hi⟩) 63
      else if a = word (destination n index) then input ⟨index, hi⟩
      else s.getMem a := by
    have h3 (a : Word) : s3.getMem a = if a = word (destination n index) then input ⟨index, hi⟩
        else s.getMem a := by
      change (s2.setMem (s2.getReg .x11 + 0#64) (s2.getReg .x7)).getMem a = _
      rw [BitVec.add_zero, show s2.getReg .x11 = s.getReg .x11 from rfl, row.dst, loaded,
        readMem_writeMem]
      simp only [show s2.getMem a = s.getMem a from rfl]
    have h4 (a : Word) : s4.getMem a = if a = word (destination n index + 8) then
        BitVec.sshiftRight (input ⟨index, hi⟩) 63 else s3.getMem a := by
      change (s3.setMem (s3.getReg .x11 + 8) (s3.getReg .x8)).getMem a = _
      rw [show s3.getReg .x11 = s.getReg .x11 from rfl, row.dst,
        show word (destination n index) + 8 = word (destination n index + 8) from
          BitVec.ofNat_add_ofNat _ _,
        show s3.getReg .x8 = s2.getReg .x8 from rfl, signValue, readMem_writeMem]
    have hnext (a : Word) : next.getMem a = s4.getMem a := by
      dsimp [next, s6, s5, execInstrBr]; split <;> simp
    rw [hnext, h4, h3]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · rw [nextRegs]; exact advanced
  · rw [nextRegs]; exact row.fin
  · intro i
    rw [nextMem]
    rw [if_neg (read_write_separate_hi dims i.isLt hi), if_neg (read_write_separate dims i.isLt hi),
      row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_neg (encoded_ne (by
        obtain ⟨_, h64⟩ := address_bounds dims i.isLt i.isLt
        unfold MEMORY_BYTES at h64; omega) (by
        obtain ⟨_, h64⟩ := address_bounds dims i.isLt i.isLt
        unfold MEMORY_BYTES at h64; omega) (by unfold destination; omega)),
        if_pos rfl]
    · have hlt : i.val + 1 ≤ index := by omega
      have hdi := destination_lt_2pow dims (Nat.le_of_lt i.isLt)
      have hdx := destination_lt_2pow dims (Nat.le_of_lt hi)
      have hstep := destination_step (n := n) (i := i.val) (j := index) hlt
      rw [nextMem, if_neg (encoded_ne (by omega) (by omega) (by omega)),
        if_neg (encoded_ne (by omega) (by omega) (by omega)), row.outputs i (by omega)]
  · intro i earlier
    by_cases same : i.val = index
    · subst index
      rw [nextMem, if_pos rfl]
    · have hlt : i.val + 1 ≤ index := by omega
      have hdi := destination_lt_2pow dims (Nat.le_of_lt i.isLt)
      have hdx := destination_lt_2pow dims (Nat.le_of_lt hi)
      have hstep := destination_step (n := n) (i := i.val) (j := index) hlt
      rw [nextMem, if_neg (encoded_ne (by omega) (by omega) (by omega)),
        if_neg (encoded_ne (by omega) (by omega) (by omega)), row.outputsHi i (by omega)]

/-- Compose the checked seven-instruction loop one row at a time. -/
private theorem copy_rows {n : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions) (dims : n ≤ 64)
    (initial : AtRow n 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * k) (7 * k) ∧ AtRow n k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions) (pos : 0 < n) (dims : n ≤ 64)
    (enough : 7 * n + 4 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (destination n 0)) (count : s.getReg .x12 = word n)
    (fin : s.getReg .x15 = word (destination n n))
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (BitVec.ofNat 64 (destination n i.val)) = input i) ∧
      (∀ i : Fin n, result.state.getMem (BitVec.ofNat 64 (destination n i.val + 8)) =
        BitVec.sshiftRight (input i) 63) ∧
      result.cycles = 7 * n + 4 := by
  let start := execInstrBr s (.SLLI .x6 .x12 3)
  have entry : GuardedRuns regions image s start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have atZero : AtRow n 0 input start := by
    refine ⟨?_, ?_, ?_, ?_, ?_, inputs, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · change s.pc + 4 = if 0 < n then _ else _; rw [pc, if_pos (by omega)]; rfl
    · change s.getReg .x12 <<< 3 = _
      rw [count, stride_shift]
    · change s.getReg .x10 = word _; simpa using src
    · change s.getReg .x11 = word _; simpa [destination] using dst
    · change s.getReg .x15 = word _; simpa using fin
  obtain ⟨finish, rows, copied⟩ := copy_rows access dims atZero n (le_refl n)
  have afterLoop : finish.pc = 0x1020 := by simpa using copied.pc
  let s1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let s2 := execInstrBr s1 (.ADDI .x10 .x0 0)
  have at1 : s1.pc = 0x1024 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have at2 : s2.pc = 0x1028 := by change s1.pc + 4 = _; rw [at1]; rfl
  have setHalt : GuardedRuns regions image finish s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 8 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 9 (.base (.ADDI .x10 .x0 0)) (by decide) at1 rfl) rfl rfl
  have steps := entry.thenDo rows |>.thenDo setHalt |>.thenDo setStatus
  have halted := steps.halt_success (fetch_of_code image s2 10 (.base .ECALL) (by decide) at2 rfl)
    rfl rfl (fuel - (7 * n + 4))
  dsimp only
  rw [show fuel = (1 + 7 * n + 1 + 1) + (fuel - (7 * n + 4) + 1) by omega, halted]
  exact ⟨rfl, fun i => copied.outputs i i.isLt, fun i => copied.outputsHi i i.isLt, by dsimp; omega⟩

/-- The scratch base `x15` supplied by the ABI is exactly the output end, so the
loop bound needs no extra instruction. -/
private theorem scratchBase_eq_destination_end {p n S : Nat} (hp1 : 1 ≤ p) (hp : p ≤ 64) :
    (dimensionRegions p n image S 68719476736 1).scratch.1 = destination n n := by
  have iw : inputLimbs p = 1 := HermiteSVP.RiscvChallenge.inputLimbs_eq_one hp
  have ow : outputLimbs p 68719476736 1 = 2 := HermiteSVP.RiscvChallenge.outputLimbs_eq_two hp1 hp
  simp [dimensionRegions, riscvDimensionOutputBase, inputBytes, outputBytes, iw, ow, destination,
    Nat.mul_one]
  ring

/-- The same copy loop fits the common budget at every dimension and precision
through 64. The two-limb output slots decode back to the first column exactly. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (enough : 7 * n + 4 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S 68719476736 1)
      (some (dimensionRegions p n image S 68719476736 1))
    result.exit = .success ∧ riscvDimensionOutput p n 68719476736 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 4 := by
  have iw : inputLimbs p = 1 := HermiteSVP.RiscvChallenge.inputLimbs_eq_one hp
  have ow : outputLimbs p 68719476736 1 = 2 :=
    HermiteSVP.RiscvChallenge.outputLimbs_eq_two (by omega) hp
  have base : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have fin0 : (riscvDimensionInitial p image basis S 68719476736 1).getReg .x15 =
      word (destination n n) := by
    change BitVec.ofNat 64 (dimensionRegions p n image S 68719476736 1).scratch.1 =
      word (destination n n)
    rw [scratchBase_eq_destination_end (by omega) hp]
  obtain ⟨succeeded, outputs, outputsHi, cycles⟩ :=
    execute_copy (riscvDimensionInitial p image basis S 68719476736 1)
      (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩)) (copyAccess (by omega) hn hp S) pos (by omega) enough
      rfl rfl (congrArg word base) rfl fin0 (Starter.initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  obtain ⟨determinant, entries⟩ := input
  have hb : riscvDimensionEntryBits p ≤ 32 := HermiteSVP.RiscvChallenge.entryBits_le_32 hp
  have hv (i : Fin n) : |basis i ⟨0, pos⟩| ≤ (2 : Int) ^ 32 := by
    have h := entries i ⟨0, pos⟩
    have h32 : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 :=
      lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide : 0 < 2) hb)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h32.le
  funext i
  simp only [riscvDimensionOutput, ow, base, decodeSigned, Nat.zero_add, Nat.add_zero,
    Nat.mul_one, Nat.mul_zero]
  have h0 : destination n 0 + 8 * (i.val * 2) = destination n i.val := by
    unfold destination; omega
  have h1 : destination n 0 + 8 * (i.val * 2 + 1) = destination n i.val + 8 := by
    unfold destination; omega
  rw [h0, h1]
  rw [outputs i, outputsHi i]
  have hlo : -(2 : Int) ^ 63 ≤ basis i ⟨0, pos⟩ :=
    le_trans (by norm_num : -(2 : Int) ^ 63 ≤ -(2 : Int) ^ 32) (abs_le.mp (hv i)).1
  have hhi : basis i ⟨0, pos⟩ < (2 : Int) ^ 63 :=
    lt_of_le_of_lt (abs_le.mp (hv i)).2 (by norm_num : (2 : Int) ^ 32 < (2 : Int) ^ 63)
  rw [srai_sign (basis i ⟨0, pos⟩) hlo hhi]
  have hdec := decodeSigned_signedLimb (by decide : 0 < 2) (basis i ⟨0, pos⟩)
    (le_trans (by norm_num : -((2 : Int) ^ (64 * 2 - 1)) ≤ -(2 : Int) ^ 32) (abs_le.mp (hv i)).1)
    (lt_of_le_of_lt (abs_le.mp (hv i)).2 (by norm_num : (2 : Int) ^ 32 < (2 : Int) ^ (64 * 2 - 1)))
  simpa [decodeSigned, signedLimb] using hdec

end HermiteSVP.FirstColumnCopy
