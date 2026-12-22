import Submission.Input

namespace HermiteSVP.Copy64

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- The certified multiplier `8 * (2^32 - 1)`: the exact worst-case length of a
first basis column at cutoff 64, where entries stay below `2^32`. -/
def gammaNum : Nat := 34359738360
def gammaDen : Nat := 1

/-- `x6` holds the input row stride `8k`, `x9` the output coordinate stride
`8 * outputLimbs`, and `x5` the exclusive end of the output buffer. Each trip
copies one signed coordinate as two limbs: the value itself and its arithmetic
sign extension. The loop exits when the output pointer reaches the end. -/
def image : Image := ⟨[
  0x00361313, -- slli x6,  x12, 3
  0x00371493, -- slli x9,  x14, 3
  0x02c482b3, -- mul  x5,  x9,  x12
  0x005582b3, -- add  x5,  x11, x5
  0x00853383, -- ld   x7,  8(x10)
  0x0075b023, -- sd   x7,  0(x11)
  0x43f3d413, -- srai x8,  x7,  63
  0x0085b423, -- sd   x8,  8(x11)
  0x00650533, -- add  x10, x10, x6
  0x009585b3, -- add  x11, x11, x9
  0xfe5594e3, -- bne  x11, x5,  -24
  0x00100293, -- addi x5,  zero, 1
  0x00000513, -- addi x10, zero, 0
  0x00000073  -- ecall
], []⟩

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def outBase (n : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n)
private def slot (n limb : Nat) := outBase n + 8 * limb
private abbrev word := BitVec.ofNat 64

/-! ### Address arithmetic -/

private theorem source_lt {n i : Nat} (dims : n ≤ 64) (hi : i < n) :
    source n i + 8 ≤ outBase n := by
  have hrow : n * i + 1 ≤ n * n := by
    have := Nat.mul_le_mul_left n (show i + 1 ≤ n by omega)
    nlinarith [Nat.mul_le_mul_left n (show i + 1 ≤ n by omega)]
  unfold source outBase
  omega

private theorem slot_small {n t : Nat} (dims : n ≤ 64) (ht : t ≤ 129) :
    slot n t + 8 ≤ 0x200000 + 8 * 4231 := by
  have hsq : n * n ≤ 4096 := Nat.mul_le_mul dims dims
  unfold slot outBase DIMENSION_INPUT_BASE
  omega

private theorem source_small {n i : Nat} (dims : n ≤ 64) (hi : i < n) :
    source n i + 8 ≤ 0x200000 + 8 * 4231 := by
  have := source_lt dims hi
  have := slot_small (n := n) (t := 0) dims (by omega)
  unfold slot at this
  omega

private theorem slot_aligned (n t : Nat) : slot n t % 8 = 0 := by
  unfold slot outBase DIMENSION_INPUT_BASE
  omega

private theorem source_aligned (n i : Nat) : source n i % 8 = 0 := by
  unfold source DIMENSION_INPUT_BASE
  omega

private theorem access_word {address : Nat} (h : address + 8 ≤ 0x200000 + 8 * 4231)
    (align : address % 8 = 0) : accessValid (word address) 8 = true := by
  have h64 : address < 2 ^ 64 := by omega
  have hnat : (word address).toNat = address := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h64)
  simp [accessValid, rangeValid, hnat, MEMORY_BYTES, h, align]
  omega

private theorem encoded_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) :
    word a ≠ word b := by
  intro eq
  have := congrArg BitVec.toNat eq
  simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  exact h this

private theorem readMem_writeMem (s : State) (a b v : Word) :
    (s.setMem a v).getMem b = if b = a then v else s.getMem b := by
  simp [MachineState.getMem, MachineState.setMem]

private theorem stride_shift (n : Nat) : word n <<< 3 = word (8 * n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change word n * word 8 = word (8 * n)
  rw [← BitVec.ofNat_mul, Nat.mul_comm]

/-! ### Memory permissions -/

/-- The loop touches one input word and two output limbs per trip. -/
private structure CopyAccess (n ow : Nat) (regions : MemoryRegions) : Prop where
  load : ∀ i < n, regions.permits image (word (source n i)).toNat 8 false = true
  low : ∀ i < n, regions.permits image (word (slot n (i * ow))).toNat 8 true = true
  high : ∀ i < n, regions.permits image (word (slot n (i * ow + 1))).toNat 8 true = true

private theorem toNat_slot {n t : Nat} (dims : n ≤ 64) (ht : t ≤ 129) :
    (word (slot n t)).toNat = slot n t := by
  have := slot_small dims ht
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))

private theorem toNat_source {n i : Nat} (dims : n ≤ 64) (hi : i < n) :
    (word (source n i)).toNat = source n i := by
  have := source_small dims hi
  exact (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt (by omega))

private theorem copyAccess {p n ow : Nat} (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64) (S : Nat)
    (iw : inputLimbs p = 1) (hout : outputLimbs p gammaNum gammaDen = ow)
    (hw : ow = 1 ∨ ow = 2)
    (ow1 : ow = 1 → 64 + fixedSpaceBits p n image gammaNum gammaDen ≤ S) :
    CopyAccess n ow (dimensionRegions p n image S gammaNum gammaDen) := by
  have dims : n ≤ 64 := by omega
  have hsq : n * n ≤ 4096 := Nat.mul_le_mul dims dims
  have hwpos : 0 < ow := by rcases hw with rfl | rfl <;> try omega
  have base : riscvDimensionOutputBase p n = outBase n := by
    simp [riscvDimensionOutputBase, inputBytes, iw, outBase]
  have obytes : outputBytes p n gammaNum gammaDen = 8 * (n * ow) := by
    simp [outputBytes, hout, Nat.mul_assoc]
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have inside : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow : n * i + 1 ≤ n * n := by
        nlinarith [Nat.mul_le_mul_left n (show i + 1 ≤ n by omega)]
      simp only [regionContains, inputBytes, iw, source, Nat.mul_one, decide_eq_true_eq]
      omega
    rw [toNat_source dims hi]
    simp [MemoryRegions.permits, dimensionRegions, inside]
  · intro i hi
    have hmul : i * ow + 1 ≤ n * ow := by
      have h : (i + 1) * ow ≤ n * ow := Nat.mul_le_mul_right ow (by omega)
      rw [Nat.succ_mul] at h; omega
    have hle : i * ow ≤ 129 := by rcases hw with rfl | rfl <;> try omega
    have inside : regionContains (riscvDimensionOutputBase p n,
        outputBytes p n gammaNum gammaDen) (slot n (i * ow)) 8 = true := by
      simp only [regionContains, base, obytes, slot, outBase, decide_eq_true_eq]
      omega
    rw [toNat_slot dims hle]
    simp [MemoryRegions.permits, dimensionRegions, inside]
  · intro i hi
    have hmul : i * ow + 1 ≤ n * ow := by
      have h : (i + 1) * ow ≤ n * ow := Nat.mul_le_mul_right ow (by omega)
      rw [Nat.succ_mul] at h; omega
    have hle : i * ow + 1 ≤ 129 := by rcases hw with rfl | rfl <;> try omega
    rw [toNat_slot dims hle]
    by_cases hfits : i * ow + 2 ≤ n * ow
    · have inside : regionContains (riscvDimensionOutputBase p n,
          outputBytes p n gammaNum gammaDen) (slot n (i * ow + 1)) 8 = true := by
        simp only [regionContains, base, obytes, slot, outBase, decide_eq_true_eq]
        omega
      simp [MemoryRegions.permits, dimensionRegions, inside]
    · -- One-limb layouts write the sign of the last coordinate into scratch.
      have hone : ow = 1 := by
        rcases hw with h | h
        · exact h
        · exfalso; subst h; omega
      subst hone
      have room : 64 + fixedSpaceBits p n image gammaNum gammaDen ≤ S := ow1 rfl
      have hscratch : 8 ≤ (S - fixedSpaceBits p n image gammaNum gammaDen) / 8 := by
        omega
      have inside : regionContains
          (riscvDimensionOutputBase p n + outputBytes p n gammaNum gammaDen,
            (S - fixedSpaceBits p n image gammaNum gammaDen) / 8)
          (slot n (i + 1)) 8 = true := by
        simp only [regionContains, base, obytes, slot, outBase, decide_eq_true_eq]
        omega
      simp [MemoryRegions.permits, dimensionRegions, inside]

/-! ### The copy loop -/

/-- Control, pointers and memory at a coordinate boundary. The input stays
intact and every finished coordinate holds its value and sign limb. -/
private structure AtRow (n ow index : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = if index < n then 0x1010 else 0x102c
  stride : s.getReg .x6 = word (8 * n)
  ostride : s.getReg .x9 = word (8 * ow)
  final : s.getReg .x5 = word (slot n (n * ow))
  src : s.getReg .x10 = word (DIMENSION_INPUT_BASE + 8 * (n * index))
  dst : s.getReg .x11 = word (slot n (index * ow))
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  lows : ∀ i : Fin n, i.val < index → s.getMem (word (slot n (i.val * ow))) = input i
  highs : ∀ i : Fin n, i.val < index → 2 ≤ ow →
    s.getMem (word (slot n (i.val * ow + 1))) = (input i).sshiftRight 63

private theorem row_step {n ow index : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n ow regions) (dims : n ≤ 64)
    (hw : ow = 1 ∨ ow = 2) (hi : index < n) (row : AtRow n ow index input s) :
    ∃ next, GuardedRuns regions image s next 7 7 ∧ AtRow n ow (index + 1) input next := by
  have hwpos : 0 < ow := by rcases hw with rfl | rfl <;> try omega
  have hle : index * ow + 1 ≤ 129 := by rcases hw with rfl | rfl <;> try omega
  have hle0 : index * ow ≤ 129 := by omega
  have hnow : n * ow ≤ 129 := by rcases hw with rfl | rfl <;> try omega
  let s1 := execInstrBr s (.LD .x7 .x10 8)
  let s2 := execInstrBr s1 (.SD .x11 .x7 0)
  let s3 := execInstrBr s2 (.SRAI .x8 .x7 63)
  let s4 := execInstrBr s3 (.SD .x11 .x8 8)
  let s5 := execInstrBr s4 (.ADD .x10 .x10 .x6)
  let s6 := execInstrBr s5 (.ADD .x11 .x11 .x9)
  let next := execInstrBr s6 (.BNE .x11 .x5 (-24))

  have pc : s.pc = 0x1010 := row.pc.trans (if_pos hi)
  have at1 : s1.pc = 0x1014 := by change s.pc + 4 = _; rw [pc]; rfl
  have at2 : s2.pc = 0x1018 := by change s1.pc + 4 = _; rw [at1]; rfl
  have at3 : s3.pc = 0x101c := by change s2.pc + 4 = _; rw [at2]; rfl
  have at4 : s4.pc = 0x1020 := by change s3.pc + 4 = _; rw [at3]; rfl
  have at5 : s5.pc = 0x1024 := by change s4.pc + 4 = _; rw [at4]; rfl
  have at6 : s6.pc = 0x1028 := by change s5.pc + 4 = _; rw [at5]; rfl

  have srcWord : s.getReg .x10 + 8 = word (source n index) := by
    rw [row.src]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1; unfold source; omega
  have lowWord : s.getReg .x11 + 0#64 = word (slot n (index * ow)) := by
    rw [BitVec.add_zero]; exact row.dst
  have highWord : s.getReg .x11 + 8 = word (slot n (index * ow + 1)) := by
    rw [row.dst]; change word _ + word 8 = _
    rw [← BitVec.ofNat_add]; congr 1 <;> (unfold slot; omega)

  have loadOK : accessValid (s.getReg .x10 + 8) 8 = true := by
    rw [srcWord]; exact access_word (source_small dims hi) (source_aligned _ _)
  have lowOK : accessValid (s.getReg .x11 + 0#64) 8 = true := by
    rw [lowWord]; exact access_word (slot_small dims hle0) (slot_aligned _ _)
  have highOK : accessValid (s.getReg .x11 + 8) 8 = true := by
    rw [highWord]; exact access_word (slot_small dims hle) (slot_aligned _ _)

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s 4 (.base (.LD .x7 .x10 8)) (by decide) pc rfl)
    · change regions.permits image (s.getReg .x10 + 8).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + 8) 8 then some s1 else none) = _
    rw [loadOK]; rfl
  have store : GuardedRuns regions image s1 s2 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s1 5 (.base (.SD .x11 .x7 0)) (by decide) at1 rfl)
    · change regions.permits image (s1.getReg .x11 + 0#64).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 0#64).toNat 8 true = true
      rw [lowWord]; exact access.low index hi
    change (if accessValid (s1.getReg .x11 + 0#64) 8 then some s2 else none) = _
    change (if accessValid (s.getReg .x11 + 0#64) 8 then some s2 else none) = _
    rw [lowOK]; rfl
  have signExt : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 6 (.base (.SRAI .x8 .x7 63)) (by decide) at2 rfl) rfl rfl
  have storeSign : GuardedRuns regions image s3 s4 1 1 := by
    apply GuardedRuns.ordinary
      (fetch_of_code image s3 7 (.base (.SD .x11 .x8 8)) (by decide) at3 rfl)
    · change regions.permits image (s3.getReg .x11 + 8).toNat 8 true = true
      change regions.permits image (s.getReg .x11 + 8).toNat 8 true = true
      rw [highWord]; exact access.high index hi
    change (if accessValid (s3.getReg .x11 + 8) 8 then some s4 else none) = _
    change (if accessValid (s.getReg .x11 + 8) 8 then some s4 else none) = _
    rw [highOK]; rfl
  have advanceSrc : GuardedRuns regions image s4 s5 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s4 8 (.base (.ADD .x10 .x10 .x6)) (by decide) at4 rfl) rfl rfl
  have advanceDst : GuardedRuns regions image s5 s6 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s5 9 (.base (.ADD .x11 .x11 .x9)) (by decide) at5 rfl) rfl rfl
  have branch : GuardedRuns regions image s6 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s6 10 (.base (.BNE .x11 .x5 (-24))) (by decide) at6 rfl) rfl rfl
  refine ⟨next, load.thenDo store |>.thenDo signExt |>.thenDo storeSign |>.thenDo advanceSrc
    |>.thenDo advanceDst |>.thenDo branch, ?_⟩

  have expand : (index + 1) * ow = index * ow + ow := by ring
  have pointer : s6.getReg .x11 = word (slot n ((index + 1) * ow)) := by
    change s.getReg .x11 + s.getReg .x9 = _
    rw [row.dst, row.ostride, ← BitVec.ofNat_add]
    apply congrArg word
    rw [expand]; unfold slot; omega
  have x5at6 : s6.getReg .x5 = word (slot n (n * ow)) := row.final
  have nextPC : next.pc = if index + 1 < n then 0x1010 else 0x102c := by
    by_cases more : index + 1 < n
    · have hne : slot n ((index + 1) * ow) ≠ slot n (n * ow) := by
        have : (index + 1) * ow < n * ow := by
          rcases hw with rfl | rfl <;> try omega
        unfold slot; omega
      have ne : word (slot n ((index + 1) * ow)) ≠ word (slot n (n * ow)) := by
        refine encoded_ne ?_ ?_ hne
        · have h' : (index + 1) * ow ≤ 129 := by rcases hw with rfl | rfl <;> try omega
          have := slot_small dims h'; omega
        · have := slot_small dims hnow; omega
      simp [next, execInstrBr, pointer, x5at6, ne, more, MachineState.setPC, at6,
        signExtend13]
    · have hsame : (index + 1) * ow = n * ow := by
        have : index + 1 = n := by omega
        rw [this]
      simp [next, execInstrBr, pointer, x5at6, hsame, more, MachineState.setPC, at6]
  have nextRegs (r : Reg) : next.getReg r = s6.getReg r := by
    dsimp [next, execInstrBr]; split <;> simp
  have memAfter (a : Word) : next.getMem a =
      if a = word (slot n (index * ow + 1)) then (input ⟨index, hi⟩).sshiftRight 63
      else if a = word (slot n (index * ow)) then input ⟨index, hi⟩ else s.getMem a := by
    have afterBranch : next.getMem a = s4.getMem a := by
      have h6 : s6.getMem a = s5.getMem a := by dsimp [s6, execInstrBr]; simp
      have h5 : s5.getMem a = s4.getMem a := by dsimp [s5, execInstrBr]; simp
      have hb : next.getMem a = s6.getMem a := by dsimp [next, execInstrBr]; split <;> simp
      rw [hb, h6, h5]
    rw [afterBranch]
    have value : s.getMem (s.getReg .x10 + 8) = input ⟨index, hi⟩ := by
      rw [srcWord]; exact row.inputs ⟨index, hi⟩
    change (((s.setMem (s.getReg .x11 + 0#64) (s.getMem (s.getReg .x10 + 8))).setMem
      (s.getReg .x11 + 8) (((s.getMem (s.getReg .x10 + 8))).sshiftRight 63))).getMem a = _
    rw [readMem_writeMem, highWord, readMem_writeMem, lowWord, value]

  refine ⟨nextPC, ?_, ?_, ?_, ?_, (by rw [nextRegs]; exact pointer), ?_, ?_, ?_⟩
  · rw [nextRegs]; exact row.stride
  · rw [nextRegs]; exact row.ostride
  · rw [nextRegs]; exact row.final
  · rw [nextRegs]; change s.getReg .x10 + s.getReg .x6 = _
    rw [row.src, row.stride, ← BitVec.ofNat_add]; apply congrArg word; ring
  · intro i
    have h1 : word (source n i.val) ≠ word (slot n (index * ow + 1)) := by
      refine encoded_ne (by have := source_small dims i.isLt; omega)
        (by have := slot_small dims hle; omega) ?_
      have := source_lt dims i.isLt
      unfold slot; omega
    have h2 : word (source n i.val) ≠ word (slot n (index * ow)) := by
      refine encoded_ne (by have := source_small dims i.isLt; omega)
        (by have := slot_small dims hle0; omega) ?_
      have := source_lt dims i.isLt
      unfold slot; omega
    rw [memAfter, if_neg h1, if_neg h2, row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · have hieq : i = ⟨index, hi⟩ := Fin.ext same
      have hne : word (slot n (index * ow)) ≠ word (slot n (index * ow + 1)) := by
        refine encoded_ne (by have := slot_small dims hle0; omega)
          (by have := slot_small dims hle; omega) (by unfold slot; omega)
      rw [same, memAfter, if_neg hne, if_pos rfl, hieq]
    · have hlt : i.val < index := by omega
      have hne1 : word (slot n (i.val * ow)) ≠ word (slot n (index * ow + 1)) := by
        have hidx : i.val * ow ≠ index * ow + 1 := by
          have := i.isLt; rcases hw with rfl | rfl <;> try omega
        refine encoded_ne (by have := slot_small dims (show i.val * ow ≤ 129 by
          rcases hw with rfl | rfl <;> try omega); omega)
          (by have := slot_small dims hle; omega) (by unfold slot; omega)
      have hne2 : word (slot n (i.val * ow)) ≠ word (slot n (index * ow)) := by
        refine encoded_ne (by have := slot_small dims (show i.val * ow ≤ 129 by
          rcases hw with rfl | rfl <;> try omega); omega)
          (by have := slot_small dims hle0; omega) ?_
        have : i.val * ow ≠ index * ow := by
          intro heq
          exact absurd (Nat.eq_of_mul_eq_mul_right hwpos heq) (by omega)
        unfold slot; omega
      rw [memAfter, if_neg hne1, if_neg hne2, row.lows i hlt]
  · intro i earlier two
    by_cases same : i.val = index
    · have hieq : i = ⟨index, hi⟩ := Fin.ext same
      rw [same, memAfter, if_pos rfl, hieq]
    · have hlt : i.val < index := by omega
      have hne1 : word (slot n (i.val * ow + 1)) ≠ word (slot n (index * ow + 1)) := by
        refine encoded_ne (by have := slot_small dims (show i.val * ow + 1 ≤ 129 by
          rcases hw with rfl | rfl <;> try omega); omega)
          (by have := slot_small dims hle; omega) ?_
        have : i.val * ow ≠ index * ow := by
          intro heq
          exact absurd (Nat.eq_of_mul_eq_mul_right hwpos heq) (by omega)
        unfold slot; omega
      have hne2 : word (slot n (i.val * ow + 1)) ≠ word (slot n (index * ow)) := by
        have hidx : i.val * ow + 1 ≠ index * ow := by
          have := i.isLt; rcases hw with rfl | rfl <;> try omega
        refine encoded_ne (by have := slot_small dims (show i.val * ow + 1 ≤ 129 by
          rcases hw with rfl | rfl <;> try omega); omega)
          (by have := slot_small dims hle0; omega)
          (by unfold slot; omega)
      rw [memAfter, if_neg hne1, if_neg hne2, row.highs i hlt two]

/-- Compose the checked seven-instruction loop one coordinate at a time. -/
private theorem copy_rows {n ow : Nat} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n ow regions) (dims : n ≤ 64)
    (hw : ow = 1 ∨ ow = 2) (initial : AtRow n ow 0 input start) (k : Nat) (hk : k ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (7 * k) (7 * k) ∧
      AtRow n ow k input finish := by
  induction k with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ k ih =>
    obtain ⟨middle, previous, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := row_step access dims hw (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using previous.thenDo step, row'⟩

private theorem execute_copy {n ow fuel : Nat} (s : State) (input : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n ow regions) (pos : 0 < n) (dims : n ≤ 64)
    (hw : ow = 1 ∨ ow = 2) (enough : 7 * n + 8 ≤ fuel)
    (pc : s.pc = 0x1000) (src : s.getReg .x10 = word DIMENSION_INPUT_BASE)
    (dst : s.getReg .x11 = word (outBase n)) (count : s.getReg .x12 = word n)
    (limbs : s.getReg .x14 = word ow)
    (inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i) :
    let result := execute image fuel s (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (slot n (i.val * ow))) = input i) ∧
      (∀ i : Fin n, 2 ≤ ow →
        result.state.getMem (word (slot n (i.val * ow + 1))) = (input i).sshiftRight 63) ∧
      result.cycles = 7 * n + 8 := by
  let p1 := execInstrBr s (.SLLI .x6 .x12 3)
  let p2 := execInstrBr p1 (.SLLI .x9 .x14 3)
  let p3 := execInstrBr p2 (.MUL .x5 .x9 .x12)
  let start := execInstrBr p3 (.ADD .x5 .x11 .x5)
  have q1 : p1.pc = 0x1004 := by change s.pc + 4 = _; rw [pc]; rfl
  have q2 : p2.pc = 0x1008 := by change p1.pc + 4 = _; rw [q1]; rfl
  have q3 : p3.pc = 0x100c := by change p2.pc + 4 = _; rw [q2]; rfl
  have e1 : GuardedRuns regions image s p1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 0 (.base (.SLLI .x6 .x12 3)) (by decide) pc rfl) rfl rfl
  have e2 : GuardedRuns regions image p1 p2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p1 1 (.base (.SLLI .x9 .x14 3)) (by decide) q1 rfl) rfl rfl
  have e3 : GuardedRuns regions image p2 p3 1 2 := GuardedRuns.ordinary
    (fetch_of_code image p2 2 (.base (.MUL .x5 .x9 .x12)) (by decide) q2 rfl) rfl rfl
  have e4 : GuardedRuns regions image p3 start 1 1 := GuardedRuns.ordinary
    (fetch_of_code image p3 3 (.base (.ADD .x5 .x11 .x5)) (by decide) q3 rfl) rfl rfl

  have strideVal : p1.getReg .x6 = word (8 * n) := by
    change s.getReg .x12 <<< 3 = _; rw [count, stride_shift]
  have ostrideVal : p2.getReg .x9 = word (8 * ow) := by
    change p1.getReg .x14 <<< 3 = _
    rw [show p1.getReg .x14 = s.getReg .x14 from rfl, limbs, stride_shift]
  have productVal : p3.getReg .x5 = word (8 * ow * n) := by
    change p2.getReg .x9 * p2.getReg .x12 = _
    rw [show p2.getReg .x9 = word (8 * ow) from ostrideVal,
      show p2.getReg .x12 = s.getReg .x12 from rfl, count, ← BitVec.ofNat_mul]
  have endVal : start.getReg .x5 = word (slot n (n * ow)) := by
    change p3.getReg .x11 + p3.getReg .x5 = _
    rw [show p3.getReg .x11 = s.getReg .x11 from rfl, dst, productVal, ← BitVec.ofNat_add]
    apply congrArg word; unfold slot; ring

  have atZero : AtRow n ow 0 input start := by
    refine ⟨?_, ?_, ?_, endVal, ?_, ?_, ?_, fun _ h => False.elim (by omega),
      fun _ h => False.elim (by omega)⟩
    · change p3.pc + 4 = if 0 < n then _ else _
      rw [if_pos pos, show p3.pc = (0x100c : Word) from q3]; rfl
    · rw [show start.getReg .x6 = p1.getReg .x6 from rfl]; exact strideVal
    · rw [show start.getReg .x9 = p2.getReg .x9 from rfl]; exact ostrideVal
    · rw [show start.getReg .x10 = s.getReg .x10 from rfl, src]
      apply congrArg word; omega
    · rw [show start.getReg .x11 = s.getReg .x11 from rfl, dst]
      apply congrArg word; unfold slot; omega
    · intro i
      rw [show start.getMem (word (source n i.val)) = s.getMem (word (source n i.val)) from rfl]
      exact inputs i

  obtain ⟨finish, rows, copied⟩ := copy_rows access dims hw atZero n (le_refl n)
  have afterLoop : finish.pc = 0x102c := by simpa using copied.pc
  let t1 := execInstrBr finish (.ADDI .x5 .x0 1)
  let t2 := execInstrBr t1 (.ADDI .x10 .x0 0)
  have u1 : t1.pc = 0x1030 := by change finish.pc + 4 = _; rw [afterLoop]; rfl
  have u2 : t2.pc = 0x1034 := by change t1.pc + 4 = _; rw [u1]; rfl
  have setHalt : GuardedRuns regions image finish t1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image finish 11 (.base (.ADDI .x5 .x0 1)) (by decide) afterLoop rfl) rfl rfl
  have setStatus : GuardedRuns regions image t1 t2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image t1 12 (.base (.ADDI .x10 .x0 0)) (by decide) u1 rfl) rfl rfl
  have steps := e1.thenDo e2 |>.thenDo e3 |>.thenDo e4 |>.thenDo rows |>.thenDo setHalt
    |>.thenDo setStatus
  have halted := steps.halt_success
    (fetch_of_code image t2 13 (.base .ECALL) (by decide) u2 rfl) rfl rfl (fuel - (7 * n + 7))
  dsimp only
  rw [show fuel = (1 + 1 + 1 + 1 + 7 * n + 1 + 1) + (fuel - (7 * n + 7) + 1) by omega, halted]
  refine ⟨rfl, fun i => ?_, fun i two => ?_, by dsimp; omega⟩
  · have := copied.lows i i.isLt
    simpa only [show t2.getMem = t1.getMem from rfl, show t1.getMem = finish.getMem from rfl]
      using this
  · have := copied.highs i i.isLt two
    simpa only [show t2.getMem = t1.getMem from rfl, show t1.getMem = finish.getMem from rfl]
      using this

/-! ### Output decoding -/

/-- The arithmetic sign extension of a value that fits one signed limb is
exactly the second limb of its signed multi-limb encoding. -/
private theorem sign_limb {v : Int} (lo : -(2 : Int) ^ 63 ≤ v) (hi : v < (2 : Int) ^ 63) :
    (BitVec.ofInt 64 v).sshiftRight 63 = signedLimb v 1 := by
  have hv : (BitVec.ofInt 64 v).toInt = v :=
    BitVec.toInt_ofInt_eq_self (by decide) (by norm_num at lo ⊢; omega)
      (by norm_num at hi ⊢; omega)
  have quotient : v >>> (63 : Nat) = v / (2 : Int) ^ (64 * (0 + 1)) := by
    simp only [Int.shiftRight_eq_div_pow]
    norm_num at lo hi ⊢
    omega
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sshiftRight, hv, signedLimb, quotient,
    BitVec.toInt_ofInt_eq_self (by decide)
      (by rw [← quotient]; simp only [Int.shiftRight_eq_div_pow]; norm_num at lo hi ⊢; omega)
      (by rw [← quotient]; simp only [Int.shiftRight_eq_div_pow]; norm_num at lo hi ⊢; omega)]

/-- The copy loop meets the common budget at every dimension and precision
through cutoff 64. Unused cycle fuel and reserved scratch do not affect the output. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 64)
    (S : Nat) (iw : inputLimbs p = 1) (hw : outputLimbs p gammaNum gammaDen = 1 ∨
      outputLimbs p gammaNum gammaDen = 2)
    (ow1 : outputLimbs p gammaNum gammaDen = 1 →
      64 + fixedSpaceBits p n image gammaNum gammaDen ≤ S)
    (enough : 7 * n + 8 ≤ W) (input : RiscvDimensionInput p basis) :
    let result := execute image W (riscvDimensionInitial p image basis S gammaNum gammaDen)
      (some (dimensionRegions p n image S gammaNum gammaDen))
    result.exit = .success ∧
      riscvDimensionOutput p n gammaNum gammaDen result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles = 7 * n + 8 := by
  have dims : n ≤ 64 := by omega
  have base : riscvDimensionOutputBase p n = outBase n := by
    simp [riscvDimensionOutputBase, inputBytes, iw, outBase]
  have bits : riscvDimensionEntryBits p ≤ 32 := by
    unfold riscvDimensionEntryBits BASIS_DIMENSION_DIVISOR BASIS_ROUNDING_BITS
    rw [Nat.ceilDiv_eq_add_pred_div]
    omega
  have entry (i : Fin n) : -(2 : Int) ^ 63 ≤ basis i ⟨0, pos⟩ ∧
      basis i ⟨0, pos⟩ < (2 : Int) ^ 63 := by
    have habs : (basis i ⟨0, pos⟩).natAbs < 2 ^ 32 :=
      lt_of_lt_of_le (input.2 i ⟨0, pos⟩) (Nat.pow_le_pow_right (by norm_num) bits)
    have hb : |basis i ⟨0, pos⟩| < (2 : Int) ^ 32 := by
      rw [← Int.natCast_natAbs]; exact_mod_cast habs
    rw [abs_lt] at hb
    constructor
    · have := hb.1; norm_num at this ⊢; omega
    · have := hb.2; norm_num at this ⊢; omega
  obtain ⟨succeeded, lows, highs, cycles⟩ := execute_copy
    (riscvDimensionInitial p image basis S gammaNum gammaDen)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (copyAccess pos hn hp S iw rfl hw ow1) pos dims hw enough rfl rfl
    (by
      show BitVec.ofNat 64 (dimensionRegions p n image S gammaNum gammaDen).output.1 =
        word (outBase n)
      simp only [dimensionRegions, base])
    rfl rfl
    (fun i => Starter.initial_firstColumn_oneLimb image basis hn (by omega) iw
      gammaNum gammaDen S i)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  obtain ⟨elo, ehi⟩ := entry i
  simp only [riscvDimensionOutput, base]
  rcases hw with hone | htwo
  · rw [hone] at lows ⊢
    have h0 := lows i
    simp only [decodeSigned]
    simp only [slot, word, Nat.mul_one, Nat.add_zero] at h0 ⊢
    rw [h0]
    exact BitVec.toInt_ofInt_eq_self (by decide) (by norm_num at elo ⊢; omega)
      (by norm_num at ehi ⊢; omega)
  · rw [htwo] at lows highs ⊢
    have h0 := lows i
    have h1 := highs i (by omega)
    simp only [decodeSigned]
    simp only [slot, word, Nat.add_zero] at h0 h1 ⊢
    rw [h0, h1, sign_limb elo ehi]
    have elo' : -(2 : Int) ^ (64 * 2 - 1) ≤ basis i ⟨0, pos⟩ :=
      le_trans (by norm_num) elo
    have ehi' : basis i ⟨0, pos⟩ < (2 : Int) ^ (64 * 2 - 1) :=
      lt_of_lt_of_le ehi (by norm_num)
    have round := decodeSigned_signedLimb (limbs := 2) (by norm_num) (basis i ⟨0, pos⟩) elo' ehi'
    simpa only [decodeSigned, signedLimb] using round

end HermiteSVP.Copy64
