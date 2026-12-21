import RiscvArtifact
import Submission.Input

namespace HermiteSVP.FastCopy16

open Riscv RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter

def image : Image := RiscvArtifact.image
abbrev word := BitVec.ofNat 64

private def source (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * row)
private def destination (n row : Nat) := DIMENSION_INPUT_BASE + 8 * (1 + n * n) + 8 * row

def blockStart : Nat → Nat
  | 16 => 0
  | 15 => 36
  | 14 => 69
  | 13 => 100
  | 12 => 129
  | 11 => 156
  | 10 => 181
  | 9 => 204
  | 8 => 225
  | 7 => 244
  | 6 => 261
  | 5 => 276
  | 4 => 289
  | 3 => 300
  | 2 => 309
  | 1 => 316
  | _ => 0

def copyStart (k : Nat) : Nat :=
  if k = 16 then 1
  else if k = 1 then 317
  else blockStart k + 2

/-! ### Fast symbolic instruction encodings and decoders -/

def encLD (off : BitVec 12) : BitVec 32 :=
  off ++ (0x53383#20)

def encSD (off : BitVec 12) : BitVec 32 :=
  off.extractLsb' 5 7 ++ (0x07#5) ++ (0x0b#5) ++ (0x3#3) ++ off.extractLsb' 0 5 ++ (0x23#7)

def encBNE_x5_x13 (off : BitVec 13) : BitVec 32 :=
  off.extractLsb' 12 1 ++ off.extractLsb' 5 6 ++ (0x0d#5) ++ (0x05#5) ++ (0x1#3) ++
  off.extractLsb' 1 4 ++ off.extractLsb' 11 1 ++ (0x63#7)

def encJAL_x0 (off : BitVec 21) : BitVec 32 :=
  off.extractLsb' 20 1 ++ off.extractLsb' 1 10 ++ off.extractLsb' 11 1 ++
  off.extractLsb' 12 8 ++ (0x00#5) ++ (0x6f#7)

local macro "bv_bits" : tactic => `(tactic| (
  ext i hi
  simp only [encLD, encSD, encBNE_x5_x13, encJAL_x0, BitVec.getElem_append, BitVec.getElem_extractLsb']
  interval_cases i <;>
    (try simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceDIte, Nat.reduceSub]
     repeat (rw [BitVec.getLsbD_append]; simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, Nat.reduceSub, Bool.false_eq_true])
     simp_all)))

private theorem decode_encLD (off : BitVec 12) :
    decodeInstruction (encLD off) = some (.base (.LD .x7 .x10 off)) := by
  have h1 : (encLD off).extractLsb' 0 7 = 0x03#7 := by bv_bits
  have h2 : (encLD off).extractLsb' 7 5 = 0x07#5 := by bv_bits
  have h3 : (encLD off).extractLsb' 12 3 = 0x3#3 := by bv_bits
  have h4 : (encLD off).extractLsb' 15 5 = 0x0a#5 := by bv_bits
  have h5 : (encLD off).extractLsb' 20 12 = off := by bv_bits
  simp [decodeInstruction, decode, immI, h1, h2, h3, h4, h5, regOfBits]

private theorem blockStart_lt (d : Nat) : blockStart d + 1 < 2 ^ 40 := by
  unfold blockStart; split <;> decide

private theorem decode_encSD (off : BitVec 12) :
    decodeInstruction (encSD off) = some (.base (.SD .x11 .x7 off)) := by
  have h1 : (encSD off).extractLsb' 0 7 = 0x23#7 := by bv_bits
  have h2 : (encSD off).extractLsb' 12 3 = 0x3#3 := by bv_bits
  have h3 : (encSD off).extractLsb' 15 5 = 0x0b#5 := by bv_bits
  have h4 : (encSD off).extractLsb' 20 5 = 0x07#5 := by bv_bits
  have h5 : (encSD off).extractLsb' 25 7 ++ (encSD off).extractLsb' 7 5 = off := by bv_bits
  simp [decodeInstruction, decode, immS, h1, h2, h3, h4, h5, regOfBits]

private theorem decode_encBNE (off : BitVec 13) (heven : off[0] = false) :
    decodeInstruction (encBNE_x5_x13 off) = some (.base (.BNE .x5 .x13 off)) := by
  have h1 : (encBNE_x5_x13 off).extractLsb' 0 7 = 0x63#7 := by bv_bits
  have h2 : (encBNE_x5_x13 off).extractLsb' 12 3 = 0x1#3 := by bv_bits
  have h3 : (encBNE_x5_x13 off).extractLsb' 15 5 = 0x05#5 := by bv_bits
  have h4 : (encBNE_x5_x13 off).extractLsb' 20 5 = 0x0d#5 := by bv_bits
  have h5 : (encBNE_x5_x13 off).extractLsb' 31 1 ++ (encBNE_x5_x13 off).extractLsb' 7 1 ++
      (encBNE_x5_x13 off).extractLsb' 25 6 ++ (encBNE_x5_x13 off).extractLsb' 8 4 ++ (0#1) = off := by bv_bits
  simp [decodeInstruction, decode, immB, h1, h2, h3, h4, h5, regOfBits]

private theorem decode_encJAL (off : BitVec 21) (heven : off[0] = false) :
    decodeInstruction (encJAL_x0 off) = some (.base (.JAL .x0 off)) := by
  have h1 : (encJAL_x0 off).extractLsb' 0 7 = 0x6f#7 := by bv_bits
  have h2 : (encJAL_x0 off).extractLsb' 7 5 = 0x00#5 := by bv_bits
  have h3 : (encJAL_x0 off).extractLsb' 31 1 ++ (encJAL_x0 off).extractLsb' 12 8 ++
      (encJAL_x0 off).extractLsb' 20 1 ++ (encJAL_x0 off).extractLsb' 21 10 ++ (0#1) = off := by bv_bits
  simp [decodeInstruction, decode, immJ, h1, h2, h3, regOfBits]

/-- Direct index-to-word specification of our 320-instruction program. -/
def codeAt (idx : Nat) : BitVec 32 :=
  if idx = 0 then 0x08081863#32        -- bne a6, x0, 144
  else if idx < 33 then
    let i := (idx - 1) / 2
    if (idx - 1) % 2 = 0 then encLD (BitVec.ofNat 12 (8 + 8 * 16 * i))
    else encSD (BitVec.ofNat 12 (8 * i))
  else if idx = 33 then 0x00100293#32  -- addi x5, x0, 1
  else if idx = 34 then 0x00000513#32  -- addi x10, x0, 0
  else if idx = 35 then 0x00000073#32  -- ecall
  else if idx = 316 then 0x00100293#32 -- addi x5, x0, 1
  else if idx = 317 then encLD (BitVec.ofNat 12 8)
  else if idx = 318 then encSD (BitVec.ofNat 12 0)
  else if idx = 319 then encJAL_x0 (BitVec.ofInt 21 (4 * ((34 : Int) - 319)))
  else
    -- Find block k ∈ {2..15} containing idx
    let k :=
      if idx < 69 then 15 else if idx < 100 then 14 else if idx < 129 then 13
      else if idx < 156 then 12 else if idx < 181 then 11 else if idx < 204 then 10
      else if idx < 225 then 9 else if idx < 244 then 8 else if idx < 261 then 7
      else if idx < 276 then 6 else if idx < 289 then 5 else if idx < 300 then 4
      else if idx < 309 then 3 else 2
    let off := idx - blockStart k
    if off = 0 then
      if k = 15 then 0xff260293#32 else 0x00128293#32
    else if off = 1 then
      encBNE_x5_x13 (BitVec.ofNat 13 ((2 * k + 2) * 4))
    else if off < 2 + 2 * k then
      let i := (off - 2) / 2
      if (off - 2) % 2 = 0 then encLD (BitVec.ofNat 12 (8 + 8 * k * i))
      else encSD (BitVec.ofNat 12 (8 * i))
    else
      encJAL_x0 (BitVec.ofInt 21 (4 * ((34 : Int) - idx)))

set_option maxRecDepth 4096 in
private theorem image_code_eq : image.code = List.ofFn (fun i : Fin 320 => codeAt i.val) := by
  rfl

theorem image_code_length : image.code.length = 320 := by
  rw [image_code_eq, List.length_ofFn]

theorem image_byteSize : image.byteSize = 1280 := by
  unfold Image.byteSize
  rw [image_code_length]
  rfl

theorem image_dataBase : Riscv.dataBase image = 2 ^ 64 := by
  rfl

private theorem image_getElem?_eq (idx : Nat) (h : idx < 320) :
    image.code[idx]? = some (codeAt idx) := by
  rw [image_code_eq, List.getElem?_ofFn]
  simp [h]

private theorem codeAt_ld {n i : Nat} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hi : i < n) :
    codeAt (copyStart n + 2 * i) = encLD (BitVec.ofNat 12 (8 + 8 * n * i)) := by
  interval_cases n <;> interval_cases i <;> rfl

private theorem codeAt_sd {n i : Nat} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hi : i < n) :
    codeAt (copyStart n + 2 * i + 1) = encSD (BitVec.ofNat 12 (8 * i)) := by
  interval_cases n <;> interval_cases i <;> rfl

private theorem codeAt_jal {n : Nat} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    codeAt (copyStart n + 2 * n) =
      encJAL_x0 (BitVec.ofInt 21 (4 * ((34 : Int) - (copyStart n + 2 * n)))) := by
  interval_cases n <;> rfl

private theorem decode_ld {n i : Nat} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hi : i < n) :
    (image.code[copyStart n + 2 * i]?).bind decodeInstruction =
      some (.base (.LD .x7 .x10 (BitVec.ofNat 12 (8 + 8 * n * i)))) := by
  have hlt : copyStart n + 2 * i < 320 := by interval_cases n <;> simp [copyStart, blockStart] <;> omega
  rw [image_getElem?_eq _ hlt, Option.bind_some, codeAt_ld hn1 hn16 hi, decode_encLD]

private theorem decode_sd {n i : Nat} (hn1 : 1 ≤ n) (hn16 : n ≤ 16) (hi : i < n) :
    (image.code[copyStart n + 2 * i + 1]?).bind decodeInstruction =
      some (.base (.SD .x11 .x7 (BitVec.ofNat 12 (8 * i)))) := by
  have hlt : copyStart n + 2 * i + 1 < 320 := by interval_cases n <;> simp [copyStart, blockStart] <;> omega
  rw [image_getElem?_eq _ hlt, Option.bind_some, codeAt_sd hn1 hn16 hi, decode_encSD]

private theorem decode_jal {n : Nat} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) :
    (image.code[copyStart n + 2 * n]?).bind decodeInstruction =
      some (.base (.JAL .x0 (BitVec.ofInt 21 (4 * ((34 : Int) - (copyStart n + 2 * n)))))) := by
  have hlt : copyStart n + 2 * n < 320 := by interval_cases n <;> decide
  rw [image_getElem?_eq _ hlt, Option.bind_some, codeAt_jal hn1 hn15]
  apply decode_encJAL
  interval_cases n <;> decide

private theorem decode_addi_step {d : Nat} (hd2 : 2 ≤ d) (hd14 : d ≤ 14) :
    (image.code[blockStart d]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 1)) := by
  have hlt : blockStart d < 320 := by interval_cases d <;> decide
  have hc : codeAt (blockStart d) = 0x00128293#32 := by interval_cases d <;> rfl
  rw [image_getElem?_eq _ hlt, Option.bind_some, hc]; rfl

private theorem decode_bne_step {d : Nat} (hd2 : 2 ≤ d) (hd15 : d ≤ 15) :
    (image.code[blockStart d + 1]?).bind decodeInstruction =
      some (.base (.BNE .x5 .x13 (BitVec.ofNat 13 ((2 * d + 2) * 4)))) := by
  have hlt : blockStart d + 1 < 320 := by interval_cases d <;> decide
  have hc : codeAt (blockStart d + 1) = encBNE_x5_x13 (BitVec.ofNat 13 ((2 * d + 2) * 4)) := by
    interval_cases d <;> rfl
  rw [image_getElem?_eq _ hlt, Option.bind_some, hc]
  apply decode_encBNE
  interval_cases d <;> decide

/-! ### Memory layout and execution proof -/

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
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p 4194300 1 = 1 := outputLimbs_eq_one hp
  constructor
  · intro i hi
    obtain ⟨hsep, hend⟩ := address_bounds (by omega) hi hi
    have haddr : source n i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
    have allowed : regionContains (DIMENSION_INPUT_BASE, inputBytes p n) (source n i) 8 = true := by
      have hrow := Nat.mul_lt_mul_of_pos_left hi (show 0 < n by omega)
      simp [regionContains, source, inputBytes, iw]; omega
    simp only [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haddr]
    simp [MemoryRegions.permits, dimensionRegions, allowed]
  · intro i hi
    obtain ⟨_, hend⟩ := address_bounds (by omega) hi hi
    have haddr : destination n i < 2 ^ 64 := by unfold MEMORY_BYTES at hend; omega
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

private theorem signExtend12_ofNat_small {v : Nat} (hv : v < 2048) :
    signExtend12 (BitVec.ofNat 12 v) = word v := by
  unfold signExtend12 word
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 12 ≤ 64)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  omega

private theorem signExtend13_ofNat_small {v : Nat} (hv : v < 4096) :
    signExtend13 (BitVec.ofNat 13 v) = word v := by
  unfold signExtend13 word
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 13 ≤ 64)]
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
  omega

private theorem pc_add_four (idx : Nat) :
    word (4096 + 4 * idx) + 4 = word (4096 + 4 * (idx + 1)) := by
  change word (4096 + 4 * idx) + word 4 = _
  rw [← BitVec.ofNat_add]
  congr 1

private structure AtCopy (n baseIdx index : Nat) (t0Val : Word) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * (baseIdx + 2 * index))
  t0 : s.getReg .x5 = t0Val
  src : s.getReg .x10 = word DIMENSION_INPUT_BASE
  dst : s.getReg .x11 = word (destination n 0)
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i
  outputs : ∀ i : Fin n, i.val < index → s.getMem (word (destination n i.val)) = input i

private theorem copy_step {n index : Nat} {t0Val : Word} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (access : CopyAccess n regions)
    (pos : 1 ≤ n) (dims : n ≤ 16) (hi : index < n)
    (row : AtCopy n (copyStart n) index t0Val input s) :
    ∃ next, GuardedRuns regions image s next 2 2 ∧
      AtCopy n (copyStart n) (index + 1) t0Val input next := by
  let ldOff : BitVec 12 := BitVec.ofNat 12 (8 + 8 * n * index)
  let sdOff : BitVec 12 := BitVec.ofNat 12 (8 * index)
  let s1 := execInstrBr s (.LD .x7 .x10 ldOff)
  let next := execInstrBr s1 (.SD .x11 .x7 sdOff)

  have hcs : copyStart n + 2 * index + 1 < 2 ^ 40 := by
    have : copyStart n ≤ 320 := by interval_cases n <;> decide
    omega
  have hldOff_lt : 8 + 8 * n * index < 2048 := by
    have : n * index ≤ 16 * 15 := Nat.mul_le_mul dims (by omega)
    rw [Nat.mul_assoc]; omega
  have hsdOff_lt : 8 * index < 2048 := by omega

  have hld_dec := decode_ld pos dims hi
  have hsd_dec := decode_sd pos dims hi

  have srcWord : s.getReg .x10 + signExtend12 ldOff = word (source n index) := by
    rw [row.src, signExtend12_ofNat_small hldOff_lt]
    rw [← BitVec.ofNat_add]
    congr 1; unfold source; ring
  have dstWord : s1.getReg .x11 + signExtend12 sdOff = word (destination n index) := by
    have hr11 : s1.getReg .x11 = word (destination n 0) := by
      change s.getReg .x11 = _; exact row.dst
    rw [hr11, signExtend12_ofNat_small hsdOff_lt]
    rw [← BitVec.ofNat_add]
    rfl

  obtain ⟨separate, inMemory⟩ := address_bounds dims hi hi
  have loadOK : accessValid (s.getReg .x10 + signExtend12 ldOff) 8 = true := by
    rw [srcWord]; apply access_word (by omega); unfold source DIMENSION_INPUT_BASE; omega
  have storeOK : accessValid (s1.getReg .x11 + signExtend12 sdOff) 8 = true := by
    rw [dstWord]; exact access_word inMemory (destination_aligned _ _)

  have pc1 : s1.pc = word (4096 + 4 * (copyStart n + 2 * index + 1)) := by
    change s.pc + 4 = _; rw [row.pc, pc_add_four]

  have load : GuardedRuns regions image s s1 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s (copyStart n + 2 * index)
      (.base (.LD .x7 .x10 ldOff)) (by omega) row.pc hld_dec)
    · change regions.permits image (s.getReg .x10 + signExtend12 ldOff).toNat 8 false = true
      rw [srcWord]; exact access.load index hi
    change (if accessValid (s.getReg .x10 + signExtend12 ldOff) 8 then some s1 else none) = _
    rw [loadOK]; rfl

  have store : GuardedRuns regions image s1 next 1 1 := by
    apply GuardedRuns.ordinary (fetch_of_code image s1 (copyStart n + 2 * index + 1)
      (.base (.SD .x11 .x7 sdOff)) (by omega) pc1 hsd_dec)
    · change regions.permits image (s1.getReg .x11 + signExtend12 sdOff).toNat 8 true = true
      rw [dstWord]; exact access.store index hi
    change (if accessValid (s1.getReg .x11 + signExtend12 sdOff) 8 then some next else none) = _
    rw [storeOK]; rfl

  refine ⟨next, load.thenDo store, ?_⟩
  have nextMem (a : Word) : next.getMem a = if a = word (destination n index) then
      input ⟨index, hi⟩ else s.getMem a := by
    change (s1.setMem (s1.getReg .x11 + signExtend12 sdOff) (s1.getReg .x7)).getMem a = _
    rw [readMem_writeMem, dstWord]
    have hx7 : s1.getReg .x7 = input ⟨index, hi⟩ := by
      change s.getMem (s.getReg .x10 + signExtend12 ldOff) = _
      rw [srcWord]; exact row.inputs ⟨index, hi⟩
    rw [hx7]
    rfl

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change s1.pc + 4 = _; rw [pc1, pc_add_four]; congr 1
  · change s.getReg .x5 = _; exact row.t0
  · change s.getReg .x10 = _; exact row.src
  · change s.getReg .x11 = _; exact row.dst
  · intro i; rw [nextMem, if_neg (read_write_separate dims i.isLt hi), row.inputs]
  · intro i earlier
    by_cases same : i.val = index
    · subst same; rw [nextMem, if_pos rfl]
    · have bound := (address_bounds dims hi i.isLt).2
      unfold MEMORY_BYTES at bound inMemory
      have ne : word (destination n i.val) ≠ word (destination n index) :=
        encoded_ne (by omega) (by omega) (by unfold destination; omega)
      rw [nextMem, if_neg ne, row.outputs i (by omega)]

private theorem copy_rows {n : Nat} {t0Val : Word} {input : Fin n → Word} {start : State}
    {regions : MemoryRegions} (access : CopyAccess n regions)
    (pos : 1 ≤ n) (dims : n ≤ 16)
    (initial : AtCopy n (copyStart n) 0 t0Val input start) (m : Nat) (hm : m ≤ n) :
    ∃ finish, GuardedRuns regions image start finish (2 * m) (2 * m) ∧
      AtCopy n (copyStart n) m t0Val input finish := by
  induction m with
  | zero => exact ⟨start, GuardedRuns.zero _ _ _, initial⟩
  | succ m ih =>
    obtain ⟨mid, prev, row⟩ := ih (by omega)
    obtain ⟨finish, step, row'⟩ := copy_step access pos dims (by omega) row
    exact ⟨finish, by simpa only [Nat.mul_succ] using prev.thenDo step, row'⟩

private theorem decode_33 :
    (image.code[33]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := by
  rw [image_getElem?_eq 33 (by decide)]; rfl

private theorem decode_34 :
    (image.code[34]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 0)) := by
  rw [image_getElem?_eq 34 (by decide)]; rfl

private theorem decode_35 :
    (image.code[35]?).bind decodeInstruction = some (.base .ECALL) := by
  rw [image_getElem?_eq 35 (by decide)]; rfl

private theorem decode_0 :
    (image.code[0]?).bind decodeInstruction = some (.base (.BNE .x16 .x0 (BitVec.ofNat 13 (36 * 4)))) := by
  rw [image_getElem?_eq 0 (by decide)]; rfl

private theorem decode_36 :
    (image.code[36]?).bind decodeInstruction = some (.base (.ADDI .x5 .x12 (-14))) := by
  rw [image_getElem?_eq 36 (by decide)]; rfl

private theorem decode_37 :
    (image.code[37]?).bind decodeInstruction =
      some (.base (.BNE .x5 .x13 (BitVec.ofNat 13 ((2 * 15 + 2) * 4)))) :=
  decode_bne_step (d := 15) (by decide) (by decide)

private theorem decode_316 :
    (image.code[316]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 1)) := by
  rw [image_getElem?_eq 316 (by decide)]; rfl

private theorem halt_from_34 {n fuel : Nat} {regions : MemoryRegions} {s : State}
    (pc : s.pc = word (4096 + 4 * 34)) (t0 : s.getReg .x5 = 1) (enough : 2 ≤ fuel) :
    ∃ res, execute image fuel s (some regions) = res ∧
      res.exit = .success ∧ res.cycles = 2 ∧
      ∀ a, res.state.getMem a = s.getMem a := by
  let s1 := execInstrBr s (.ADDI .x10 .x0 0)
  have pc1 : s1.pc = word (4096 + 4 * 35) := by
    change s.pc + 4 = _; rw [pc, pc_add_four]
  have step1 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s 34 (.base (.ADDI .x10 .x0 0)) (by decide) pc decode_34) rfl rfl
  have hhalt := step1.halt_success
    (fetch_of_code image s1 35 (.base .ECALL) (by decide) pc1 decode_35)
    (by change s.getReg .x5 = 1; exact t0)
    (by change s.getReg .x0 + signExtend12 0 = 0; rfl)
    (fuel - 2)
  refine ⟨{ exit := .success, state := s1, cycles := 2 }, ?_, rfl, rfl, fun a => rfl⟩
  rw [show fuel = 1 + (fuel - 2 + 1) by omega, hhalt]

private structure AtDispatch (n d : Nat) (input : Fin n → Word) (s : State) : Prop where
  pc : s.pc = word (4096 + 4 * blockStart d)
  t0 : s.getReg .x5 = BitVec.ofInt 64 ((n : Int) - (d : Int))
  src : s.getReg .x10 = word DIMENSION_INPUT_BASE
  dst : s.getReg .x11 = word (destination n 0)
  a3 : s.getReg .x13 = word 1
  inputs : ∀ i : Fin n, s.getMem (word (source n i.val)) = input i

private theorem dispatch_miss {n d : Nat} {input : Fin n → Word} {s : State}
    {regions : MemoryRegions} (hnd : n < d) (hd2 : 2 ≤ d) (hd14 : d ≤ 14) (hn1 : 1 ≤ n)
    (st : AtDispatch n d input s) :
    ∃ next, GuardedRuns regions image s next 2 2 ∧ AtDispatch n (d - 1) input next := by
  let s1 := execInstrBr s (.ADDI .x5 .x5 1)
  let off : BitVec 13 := BitVec.ofNat 13 ((2 * d + 2) * 4)
  let next := execInstrBr s1 (.BNE .x5 .x13 off)

  have hbs : blockStart d + 1 < 2 ^ 40 := by interval_cases d <;> decide
  have hnext_bs : blockStart d + 1 + (2 * d + 2) = blockStart (d - 1) := by
    interval_cases d <;> decide
  have hoff_lt : (2 * d + 2) * 4 < 4096 := by omega

  have pc1 : s1.pc = word (4096 + 4 * (blockStart d + 1)) := by
    change s.pc + 4 = _; rw [st.pc, pc_add_four]

  have step1 : GuardedRuns regions image s s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s (blockStart d) (.base (.ADDI .x5 .x5 1)) (by omega) st.pc
      (decode_addi_step hd2 hd14)) rfl rfl
  have step2 : GuardedRuns regions image s1 next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 (blockStart d + 1) (.base (.BNE .x5 .x13 off)) (by omega) pc1
      (decode_bne_step hd2 (by omega))) rfl rfl

  have ht0_1 : s1.getReg .x5 = BitVec.ofInt 64 ((n : Int) - ((d - 1 : Nat) : Int)) := by
    change s.getReg .x5 + signExtend12 1 = _
    rw [st.t0]
    change BitVec.ofInt 64 ((n : Int) - (d : Int)) + BitVec.ofInt 64 1 = _
    rw [← BitVec.ofInt_add]
    congr 1; omega
  have hne : s1.getReg .x5 ≠ s1.getReg .x13 := by
    rw [ht0_1]; change _ ≠ s.getReg .x13; rw [st.a3]
    intro eq
    have h1 := congrArg BitVec.toInt eq
    have hl : (BitVec.ofInt 64 ((n : Int) - ((d - 1 : Nat) : Int))).toInt =
        (n : Int) - ((d - 1 : Nat) : Int) :=
      BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
    have hr : (word 1).toInt = 1 := by decide
    omega

  have hpc_next : next.pc = word (4096 + 4 * blockStart (d - 1)) := by
    have hcond : (s1.getReg .x5 != s1.getReg .x13) = true := by simp [hne]
    change (if s1.getReg .x5 != s1.getReg .x13 then s1.setPC (s1.pc + signExtend13 off)
      else s1.setPC (s1.pc + 4)).pc = _
    simp only [hcond, ↓reduceIte]
    change s1.pc + signExtend13 off = _
    rw [pc1, signExtend13_ofNat_small hoff_lt, ← BitVec.ofNat_add]
    congr 1; omega

  have hregs (r : Reg) : next.getReg r = s1.getReg r := by
    dsimp [next, execInstrBr]; split <;> rfl
  have hmem (a : Word) : next.getMem a = s.getMem a := by
    dsimp [next, execInstrBr]; split <;> rfl

  refine ⟨next, step1.thenDo step2, ?_⟩
  refine ⟨hpc_next, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hregs]; exact ht0_1
  · rw [hregs]; exact st.src
  · rw [hregs]; exact st.dst
  · rw [hregs]; exact st.a3
  · intro i; rw [hmem]; exact st.inputs i

private theorem dispatch_down {n : Nat} {input : Fin n → Word} {regions : MemoryRegions}
    (hn1 : 1 ≤ n) (m : Nat) (hm : n + m ≤ 14) {s : State}
    (st : AtDispatch n (n + m) input s) :
    ∃ finish, GuardedRuns regions image s finish (2 * m) (2 * m) ∧
      AtDispatch n n input finish := by
  induction m generalizing s with
  | zero => exact ⟨s, GuardedRuns.zero _ _ _, st⟩
  | succ m ih =>
    obtain ⟨mid, step, st'⟩ := dispatch_miss (by omega) (by omega) (by omega) hn1 st
    have st'' : AtDispatch n (n + m) input mid := by
      simpa only [show n + (m + 1) - 1 = n + m by omega] using st'
    obtain ⟨finish, rest, fin⟩ := ih (by omega) st''
    refine ⟨finish, ?_, fin⟩
    have h := step.thenDo rest
    simpa only [show 2 + 2 * m = 2 * (m + 1) by omega] using h

private theorem jal_to_34 {n : Nat} {s : State} {regions : MemoryRegions}
    (hn1 : 1 ≤ n) (hn15 : n ≤ 15)
    (pc : s.pc = word (4096 + 4 * (copyStart n + 2 * n))) :
    let next := execInstrBr s (.JAL .x0 (BitVec.ofInt 21 (4 * ((34 : Int) - (copyStart n + 2 * n)))))
    GuardedRuns regions image s next 1 1 ∧
      next.pc = word (4096 + 4 * 34) ∧
      next.getReg .x5 = s.getReg .x5 ∧
      ∀ a, next.getMem a = s.getMem a := by
  let idx := copyStart n + 2 * n
  let off : BitVec 21 := BitVec.ofInt 21 (4 * ((34 : Int) - idx))
  let next := execInstrBr s (.JAL .x0 off)
  have hidx_lt : idx < 320 := by
    change copyStart n + 2 * n < 320
    interval_cases n <;> decide
  have hstep : GuardedRuns regions image s next 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s idx (.base (.JAL .x0 off)) (by omega) pc (decode_jal hn1 hn15)) rfl rfl
  have hpc : next.pc = word (4096 + 4 * 34) := by
    change s.pc + signExtend21 off = _
    rw [pc]
    have hse : signExtend21 off = BitVec.ofInt 64 (4 * ((34 : Int) - idx)) := by
      unfold signExtend21 off
      apply BitVec.eq_of_toInt_eq
      rw [BitVec.toInt_signExtend_of_le (by decide : 21 ≤ 64)]
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
      rw [BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    rw [hse]
    change BitVec.ofInt 64 (4096 + 4 * idx : Int) + BitVec.ofInt 64 (4 * ((34 : Int) - idx)) =
      BitVec.ofInt 64 (4096 + 4 * 34 : Int)
    rw [← BitVec.ofInt_add]
    congr 1; ring
  exact ⟨hstep, hpc, rfl, fun _ => rfl⟩

private theorem execInstrBr_bne_getReg (s : State) (r1 r2 : Reg) (off : BitVec 13) (r : Reg) :
    (execInstrBr s (.BNE r1 r2 off)).getReg r = s.getReg r := by
  dsimp [execInstrBr]; split <;> rfl

private theorem execInstrBr_bne_getMem (s : State) (r1 r2 : Reg) (off : BitVec 13) (a : Word) :
    (execInstrBr s (.BNE r1 r2 off)).getMem a = s.getMem a := by
  dsimp [execInstrBr]; split <;> rfl

private theorem execInstrBr_bne_pc_true (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = true) :
    (execInstrBr s (.BNE r1 r2 off)).pc = s.pc + signExtend13 off := by
  dsimp only [execInstrBr]; rw [h]; rfl

private theorem execInstrBr_bne_pc_false (s : State) (r1 r2 : Reg) (off : BitVec 13)
    (h : (s.getReg r1 != s.getReg r2) = false) :
    (execInstrBr s (.BNE r1 r2 off)).pc = s.pc + 4 := by
  dsimp only [execInstrBr]; rw [h]; rfl

private theorem finish_from_copy {n W kSteps : Nat} {s0 sCopy : State} {col : Fin n → Word}
    {regions : MemoryRegions} (hn1 : 1 ≤ n) (hn15 : n ≤ 15) (hW : kSteps + 3 ≤ W) (hcyc36 : kSteps + 3 ≤ 36)
    (hRun : GuardedRuns regions image s0 sCopy kSteps kSteps)
    (atEnd : AtCopy n (copyStart n) n 1 col sCopy) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 36 := by
  obtain ⟨hJal, hpcJal, ht0Jal, hmemJal⟩ := jal_to_34 (regions := regions) hn1 hn15 atEnd.pc
  obtain ⟨res, hres, hsucc, hcyc, hmemRes⟩ := halt_from_34 (regions := regions) (n := n)
    (fuel := W - (kSteps + 1)) hpcJal (ht0Jal.trans atEnd.t0) (by omega)
  have htotal := (hRun.thenDo hJal) (W - (kSteps + 1))
  rw [show kSteps + 1 + (W - (kSteps + 1)) = W by omega] at htotal
  dsimp only
  rw [htotal, hres]
  refine ⟨hsucc, fun i => ?_, ?_⟩
  · change res.state.getMem _ = _
    rw [hmemRes, hmemJal]; exact atEnd.outputs i i.isLt
  · simp only [Execution.charge, hcyc]; omega

private theorem run_from_disp_1 {n W kSteps : Nat} {s0 sDisp : State} {col : Fin n → Word}
    {regions : MemoryRegions} (access : CopyAccess n regions)
    (hn1 : n = 1) (hW : kSteps + 6 ≤ W) (hcyc36 : kSteps + 6 ≤ 36)
    (hRun : GuardedRuns regions image s0 sDisp kSteps kSteps)
    (atN : AtDispatch n n col sDisp) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 36 := by
  have hpc316 : sDisp.pc = word (4096 + 4 * 316) := by rw [atN.pc, hn1]; rfl
  let sT0 := execInstrBr sDisp (.ADDI .x5 .x0 1)
  have hstepT0 : GuardedRuns regions image sDisp sT0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image sDisp 316 (.base (.ADDI .x5 .x0 1)) (by decide) hpc316 decode_316) rfl rfl
  have hpcCopy : sT0.pc = word (4096 + 4 * copyStart n) := by
    change sDisp.pc + 4 = _; rw [hpc316, pc_add_four, hn1]; rfl
  have hstart : AtCopy n (copyStart n) 0 1 col sT0 :=
    ⟨hpcCopy, by change sDisp.getReg .x0 + signExtend12 1 = 1; rfl,
     atN.src, atN.dst, atN.inputs, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨sCopy, hCopy, atEnd⟩ := copy_rows access (by omega) (by omega) hstart n (le_refl n)
  exact finish_from_copy (by omega) (by omega) (by omega) (by omega)
    (hRun.thenDo hstepT0 |>.thenDo hCopy) atEnd

private theorem run_from_disp_mid {n W kSteps : Nat} {s0 sDisp : State} {col : Fin n → Word}
    {regions : MemoryRegions} (access : CopyAccess n regions)
    (hn2 : 2 ≤ n) (hn14 : n ≤ 14) (hW : kSteps + 2 + 2 * n + 3 ≤ W) (hcyc36 : kSteps + 2 + 2 * n + 3 ≤ 36)
    (hRun : GuardedRuns regions image s0 sDisp kSteps kSteps)
    (atN : AtDispatch n n col sDisp) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 36 := by
  let sInc := execInstrBr sDisp (.ADDI .x5 .x5 1)
  let off : BitVec 13 := BitVec.ofNat 13 ((2 * n + 2) * 4)
  let sHit := execInstrBr sInc (.BNE .x5 .x13 off)
  have hbs : blockStart n + 1 < 2 ^ 40 := blockStart_lt n
  have hstepInc : GuardedRuns regions image sDisp sInc 1 1 := GuardedRuns.ordinary
    (fetch_of_code image sDisp (blockStart n) (.base (.ADDI .x5 .x5 1)) (Nat.lt_of_succ_lt hbs) atN.pc
      (decode_addi_step hn2 hn14)) rfl rfl
  have hpcInc : sInc.pc = word (4096 + 4 * (blockStart n + 1)) := by
    change sDisp.pc + 4 = _; rw [atN.pc, pc_add_four]
  have hstepHit : GuardedRuns regions image sInc sHit 1 1 := GuardedRuns.ordinary
    (fetch_of_code image sInc (blockStart n + 1) (.base (.BNE .x5 .x13 off)) hbs hpcInc
      (decode_bne_step hn2 (by omega))) rfl rfl
  have ht0Inc : sInc.getReg .x5 = 1 := by
    change sDisp.getReg .x5 + signExtend12 1 = 1
    rw [atN.t0]
    have hsub : (n : Int) - (n : Int) = 0 := sub_self _
    rw [hsub]; rfl
  have heqHit : sInc.getReg .x5 = sInc.getReg .x13 := by
    rw [ht0Inc]; change 1 = sDisp.getReg .x13; rw [atN.a3]; rfl
  have hcondHit : (sInc.getReg .x5 != sInc.getReg .x13) = false := by simp [heqHit]
  have hpcHit : sHit.pc = word (4096 + 4 * copyStart n) := by
    change (if sInc.getReg .x5 != sInc.getReg .x13 then _ else sInc.setPC (sInc.pc + 4)).pc = _
    rw [hcondHit]; simp only [Bool.false_eq_true, ↓reduceIte]
    change sInc.pc + 4 = _
    rw [hpcInc, pc_add_four]
    have hcs : copyStart n = blockStart n + 2 := by
      unfold copyStart; rw [if_neg (by omega), if_neg (by omega)]
    rw [hcs]
  have hregsHit (r : Reg) : sHit.getReg r = sInc.getReg r := execInstrBr_bne_getReg ..
  have hmemHit (a : Word) : sHit.getMem a = sDisp.getMem a := execInstrBr_bne_getMem ..
  have hstart : AtCopy n (copyStart n) 0 1 col sHit :=
    ⟨hpcHit, (hregsHit .x5).trans ht0Inc,
     (hregsHit .x10).trans atN.src, (hregsHit .x11).trans atN.dst,
     fun i => (hmemHit _).trans (atN.inputs i), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨sCopy, hCopy, atEnd⟩ := copy_rows access (by omega) (by omega) hstart n (le_refl n)
  exact finish_from_copy (by omega) (by omega) (by omega) (by omega)
    (hRun.thenDo hstepInc |>.thenDo hstepHit |>.thenDo hCopy) atEnd

private theorem step_entry_16 {n W : Nat} {s0 : State} {col : Fin n → Word}
    {regions : MemoryRegions} (access : CopyAccess n regions)
    (hn16 : n = 16) (enough : 36 ≤ W)
    (hpc0 : s0.pc = word (4096 + 4 * 0))
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (destination n 0))
    (ha6 : s0.getReg .x16 = 0#64)
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 36 := by
  let s1 := execInstrBr s0 (.BNE .x16 .x0 (BitVec.ofNat 13 (36 * 4)))
  have hstep0 : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 0 (.base (.BNE .x16 .x0 (BitVec.ofNat 13 (36 * 4)))) (by decide) hpc0 decode_0)
    rfl rfl
  have hregs1 (r : Reg) : s1.getReg r = s0.getReg r := execInstrBr_bne_getReg ..
  have hmem1 (a : Word) : s1.getMem a = s0.getMem a := execInstrBr_bne_getMem ..
  have hcond : (s0.getReg .x16 != s0.getReg .x0) = false := by rw [ha6]; rfl
  have hpc1 : s1.pc = word (4096 + 4 * copyStart n) := by
    change (if s0.getReg .x16 != s0.getReg .x0 then _ else s0.setPC (s0.pc + 4)).pc = _
    rw [hcond]; simp only [Bool.false_eq_true, ↓reduceIte, hn16, copyStart]
    change s0.pc + 4 = _; rw [hpc0, pc_add_four]
  have hstart : AtCopy n (copyStart n) 0 (s0.getReg .x5) col s1 :=
    ⟨hpc1, hregs1 .x5, (hregs1 .x10).trans ha0, (hregs1 .x11).trans ha1,
     fun i => (hmem1 _).trans (hinputs i), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  obtain ⟨sCopy, hCopy, atEnd⟩ := copy_rows access (by omega) (by omega) hstart n (le_refl n)
  have hpcEnd : sCopy.pc = word (4096 + 4 * 33) := by rw [atEnd.pc, hn16]; rfl
  let sT0 := execInstrBr sCopy (.ADDI .x5 .x0 1)
  have hstepT0 : GuardedRuns regions image sCopy sT0 1 1 := GuardedRuns.ordinary
    (fetch_of_code image sCopy 33 (.base (.ADDI .x5 .x0 1)) (by decide) hpcEnd decode_33) rfl rfl
  have hpcT0 : sT0.pc = word (4096 + 4 * 34) := by
    change sCopy.pc + 4 = _; rw [hpcEnd, pc_add_four]
  obtain ⟨res, hres, hsucc, hcyc, hmemRes⟩ := halt_from_34 (regions := regions) (n := n)
    (fuel := W - (1 + 2 * n + 1)) hpcT0 (by change sCopy.getReg .x0 + signExtend12 1 = 1; rfl)
    (by omega)
  have htotal := (hstep0.thenDo hCopy |>.thenDo hstepT0) (W - (1 + 2 * n + 1))
  rw [show 1 + 2 * n + 1 + (W - (1 + 2 * n + 1)) = W by omega] at htotal
  dsimp only
  rw [htotal, hres]
  refine ⟨hsucc, fun i => ?_, ?_⟩
  · change res.state.getMem _ = _
    rw [hmemRes]; exact atEnd.outputs i i.isLt
  · simp only [Execution.charge, hcyc]; omega

private theorem step_entry_lt16 {n : Nat} {s0 : State} {col : Fin n → Word}
    {regions : MemoryRegions}
    (hpc0 : s0.pc = word (4096 + 4 * 0))
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (destination n 0))
    (ha2 : s0.getReg .x12 = word n)
    (ha3 : s0.getReg .x13 = word 1)
    (ha6_ne : s0.getReg .x16 ≠ 0#64)
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    ∃ s1, GuardedRuns regions image s0 s1 1 1 ∧
      s1.pc = word (4096 + 4 * 36) ∧
      s1.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s1.getReg .x11 = word (destination n 0) ∧
      s1.getReg .x12 = word n ∧
      s1.getReg .x13 = word 1 ∧
      ∀ i : Fin n, s1.getMem (word (source n i.val)) = col i := by
  let s1 := execInstrBr s0 (.BNE .x16 .x0 (BitVec.ofNat 13 (36 * 4)))
  have hstep0 : GuardedRuns regions image s0 s1 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s0 0 (.base (.BNE .x16 .x0 (BitVec.ofNat 13 (36 * 4)))) (by decide) hpc0 decode_0)
    rfl rfl
  have hcond : (s0.getReg .x16 != s0.getReg .x0) = true := by
    change (s0.getReg .x16 != 0#64) = true; simp [ha6_ne]
  have hpc1 : s1.pc = word (4096 + 4 * 36) := by
    dsimp only [s1, execInstrBr]
    rw [hcond]; simp only [↓reduceIte]
    change s0.pc + signExtend13 (BitVec.ofNat 13 (36 * 4)) = word (4096 + 4 * 36)
    calc s0.pc + signExtend13 (BitVec.ofNat 13 (36 * 4))
        = word (4096 + 4 * 0) + word (36 * 4) := by rw [hpc0, signExtend13_ofNat_small (by decide)]
      _ = word (4096 + 4 * 0 + 36 * 4) := (BitVec.ofNat_add ..).symm
      _ = word (4096 + 4 * 36) := congrArg word (by decide)
  refine ⟨s1, hstep0, hpc1,
    (execInstrBr_bne_getReg ..).trans ha0,
    (execInstrBr_bne_getReg ..).trans ha1,
    (execInstrBr_bne_getReg ..).trans ha2,
    (execInstrBr_bne_getReg ..).trans ha3,
    fun i => (execInstrBr_bne_getMem ..).trans (hinputs i)⟩

private theorem step_addi15 {n : Nat} {s1 : State} {col : Fin n → Word}
    {regions : MemoryRegions}
    (hpc1 : s1.pc = word (4096 + 4 * 36))
    (ha0 : s1.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s1.getReg .x11 = word (destination n 0))
    (ha2 : s1.getReg .x12 = word n)
    (ha3 : s1.getReg .x13 = word 1)
    (hinputs : ∀ i : Fin n, s1.getMem (word (source n i.val)) = col i) :
    ∃ s2, GuardedRuns regions image s1 s2 1 1 ∧
      s2.pc = word (4096 + 4 * 37) ∧
      s2.getReg .x5 = BitVec.ofInt 64 ((n : Int) - 14) ∧
      s2.getReg .x10 = word DIMENSION_INPUT_BASE ∧
      s2.getReg .x11 = word (destination n 0) ∧
      s2.getReg .x13 = word 1 ∧
      ∀ i : Fin n, s2.getMem (word (source n i.val)) = col i := by
  let s2 := execInstrBr s1 (.ADDI .x5 .x12 (-14))
  have hstep1 : GuardedRuns regions image s1 s2 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s1 36 (.base (.ADDI .x5 .x12 (-14))) (by decide) hpc1 decode_36) rfl rfl
  have hpc2 : s2.pc = word (4096 + 4 * 37) := by
    change s1.pc + 4 = _; rw [hpc1, pc_add_four]
  have ht0_2 : s2.getReg .x5 = BitVec.ofInt 64 ((n : Int) - 14) := by
    change s1.getReg .x12 + signExtend12 (-14) = _
    rw [ha2, show word n = BitVec.ofInt 64 (n : Int) from (BitVec.ofInt_natCast 64 n).symm,
      show signExtend12 (-14) = BitVec.ofInt 64 (-14) from rfl, ← BitVec.ofInt_add]
    exact congrArg (BitVec.ofInt 64) (by omega)
  exact ⟨s2, hstep1, hpc2, ht0_2, ha0, ha1, ha3, hinputs⟩

private theorem step_block15 {n : Nat} {s1 : State} {col : Fin n → Word}
    {regions : MemoryRegions} (pos : 0 < n) (hn15 : n ≤ 15)
    (hpc1 : s1.pc = word (4096 + 4 * 36))
    (ha0 : s1.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s1.getReg .x11 = word (destination n 0))
    (ha2 : s1.getReg .x12 = word n)
    (ha3 : s1.getReg .x13 = word 1)
    (hinputs : ∀ i : Fin n, s1.getMem (word (source n i.val)) = col i) :
    ∃ s3, GuardedRuns regions image s1 s3 2 2 ∧
      (n = 15 → AtCopy n (copyStart n) 0 1 col s3) ∧
      (n ≤ 14 → AtDispatch n 14 col s3) := by
  obtain ⟨s2, hstep1, hpc2, ht0_2, ha0_2, ha1_2, ha3_2, hin_2⟩ :=
    step_addi15 hpc1 ha0 ha1 ha2 ha3 hinputs
  let s3 := execInstrBr s2 (.BNE .x5 .x13 (BitVec.ofNat 13 ((2 * 15 + 2) * 4)))
  have hstep2 : GuardedRuns regions image s2 s3 1 1 := GuardedRuns.ordinary
    (fetch_of_code image s2 37 (.base (.BNE .x5 .x13 (BitVec.ofNat 13 ((2 * 15 + 2) * 4))))
      (by decide) hpc2 decode_37) rfl rfl
  have hregs3 (r : Reg) : s3.getReg r = s2.getReg r := execInstrBr_bne_getReg ..
  have hmem3 (a : Word) : s3.getMem a = s2.getMem a := execInstrBr_bne_getMem ..
  refine ⟨s3, hstep1.thenDo hstep2, ?_, ?_⟩
  · intro hn15_eq
    have h15_14 : BitVec.ofInt 64 ((15 : Int) - 14) = word 1 := by
      rw [show (15 : Int) - 14 = (1 : Nat) by decide, BitVec.ofInt_natCast]
    have heq15 : s2.getReg .x5 = s2.getReg .x13 := by
      rw [ht0_2, hn15_eq, ha3_2]; exact h15_14
    have hcond2 : (s2.getReg .x5 != s2.getReg .x13) = false := by simp [heq15]
    have hpc3 : s3.pc = word (4096 + 4 * copyStart n) := by
      rw [execInstrBr_bne_pc_false _ _ _ _ hcond2, hpc2, pc_add_four, hn15_eq]
      exact congrArg word (by decide)
    exact ⟨hpc3, by rw [hregs3 .x5, ht0_2, hn15_eq]; exact h15_14,
      (hregs3 .x10).trans ha0_2, (hregs3 .x11).trans ha1_2,
      fun i => (hmem3 _).trans (hin_2 i), fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  · intro hn14
    have hne15 : s2.getReg .x5 ≠ s2.getReg .x13 := by
      rw [ht0_2, ha3_2]
      intro eq
      have h1 := congrArg BitVec.toInt eq
      have hl : (BitVec.ofInt 64 ((n : Int) - 14)).toInt = (n : Int) - 14 :=
        BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
      have hr : (word 1).toInt = 1 := by decide
      omega
    have hcond2 : (s2.getReg .x5 != s2.getReg .x13) = true := by simp [hne15]
    have hpc3 : s3.pc = word (4096 + 4 * blockStart 14) := by
      rw [execInstrBr_bne_pc_true _ _ _ _ hcond2, hpc2, signExtend13_ofNat_small (by decide)]
      calc word (4096 + 4 * 37) + word ((2 * 15 + 2) * 4)
          = word (4096 + 4 * 37 + (2 * 15 + 2) * 4) := (BitVec.ofNat_add ..).symm
        _ = word (4096 + 4 * blockStart 14) := congrArg word (by decide)
    exact ⟨hpc3, (hregs3 .x5).trans ht0_2,
      (hregs3 .x10).trans ha0_2, (hregs3 .x11).trans ha1_2, (hregs3 .x13).trans ha3_2,
      fun i => (hmem3 _).trans (hin_2 i)⟩

private theorem execute_unrolled {n W : Nat} (s0 : State) (col : Fin n → Word)
    {regions : MemoryRegions} (access : CopyAccess n regions)
    (pos : 0 < n) (dims : n ≤ 16) (enough : 36 ≤ W)
    (hpc0 : s0.pc = word (4096 + 4 * 0))
    (ha0 : s0.getReg .x10 = word DIMENSION_INPUT_BASE)
    (ha1 : s0.getReg .x11 = word (destination n 0))
    (ha2 : s0.getReg .x12 = word n)
    (ha3 : s0.getReg .x13 = word 1)
    (ha6_eq : n = 16 → s0.getReg .x16 = 0#64)
    (ha6_ne : n ≠ 16 → s0.getReg .x16 ≠ 0#64)
    (hinputs : ∀ i : Fin n, s0.getMem (word (source n i.val)) = col i) :
    let result := execute image W s0 (some regions)
    result.exit = .success ∧
      (∀ i : Fin n, result.state.getMem (word (destination n i.val)) = col i) ∧
      result.cycles ≤ 36 := by
  by_cases hn16 : n = 16
  · exact step_entry_16 access hn16 enough hpc0 ha0 ha1 (ha6_eq hn16) hinputs
  · have hn15 : n ≤ 15 := by omega
    obtain ⟨s1, hstep0, hpc1, ha0_1, ha1_1, ha2_1, ha3_1, hin_1⟩ :=
      step_entry_lt16 hpc0 ha0 ha1 ha2 ha3 (ha6_ne hn16) hinputs
    obtain ⟨s3, hstep12, hhit15, hmiss15⟩ :=
      step_block15 pos hn15 hpc1 ha0_1 ha1_1 ha2_1 ha3_1 hin_1
    by_cases hn15_eq : n = 15
    · obtain ⟨sCopy, hCopy, atEnd⟩ := copy_rows access pos dims (hhit15 hn15_eq) n (le_refl n)
      exact finish_from_copy pos hn15 (by omega) (by omega)
        (hstep0.thenDo hstep12 |>.thenDo hCopy) atEnd
    · have hn14 : n ≤ 14 := by omega
      have hat14' : AtDispatch n (n + (14 - n)) col s3 := by
        simpa only [show n + (14 - n) = 14 by omega] using hmiss15 hn14
      obtain ⟨sDisp, hDisp, atN⟩ := dispatch_down pos (14 - n) (by omega) hat14'
      have hPre := hstep0.thenDo hstep12 |>.thenDo hDisp
      by_cases hn1_eq : n = 1
      · exact run_from_disp_1 access hn1_eq (by omega) (by omega) hPre atN
      · exact run_from_disp_mid access (Nat.lt_of_le_of_ne pos (Ne.symm hn1_eq)) hn14
          (by omega) (by omega) hPre atN

/-- Execute the unrolled program on any dimension `1 ≤ n ≤ 16` with `S = 29824` and `W = 36`. -/
theorem run {p n W : Nat} (basis : Basis n) (pos : 0 < n) (hn : n ≤ p) (hp : p ≤ 16)
    (enough : 36 ≤ W) (input : RiscvDimensionInput p basis) :
    let S := 29824
    let result := execute image W (riscvDimensionInitial p image basis S 4194300 1)
      (some (dimensionRegions p n image S 4194300 1))
    result.exit = .success ∧ riscvDimensionOutput p n 4194300 1 result.state =
        (fun i : Fin n => basis i ⟨0, pos⟩) ∧ result.cycles ≤ 36 := by
  intro S
  have iw : inputLimbs p = 1 := inputLimbs_eq_one hp
  have ow : outputLimbs p 4194300 1 = 1 := outputLimbs_eq_one hp
  have hbase : riscvDimensionOutputBase p n = destination n 0 := by
    simp [riscvDimensionOutputBase, inputBytes, iw, destination]
  have hlen : image.byteSize = 1280 := by
    unfold Image.byteSize
    rw [image_code_eq, List.length_ofFn]
    decide
  have hfixed : fixedSpaceBits p n image 4194300 1 = 33 * 64 + 8 * (1280 + 8 * (1 + n * n) + 8 * n) := by
    simp [fixedSpaceBits, WORD_BITS, hlen, inputBytes, outputBytes, iw, ow]
  have ha6_eq : n = 16 → (riscvDimensionInitial p image basis S 4194300 1).getReg .x16 = 0#64 := by
    intro hn16
    change word ((S - fixedSpaceBits p n image 4194300 1) / 8) = 0#64
    rw [hfixed, hn16]; decide
  have ha6_ne : n ≠ 16 → (riscvDimensionInitial p image basis S 4194300 1).getReg .x16 ≠ 0#64 := by
    intro hne16
    have hn15 : n ≤ 15 := by omega
    have hsq : n * n ≤ 225 := Nat.mul_le_mul hn15 hn15
    change word ((S - fixedSpaceBits p n image 4194300 1) / 8) ≠ word 0
    rw [hfixed]
    exact encoded_ne (by omega) (by decide) (by omega)
  obtain ⟨succeeded, outputs, cycles⟩ := execute_unrolled
    (riscvDimensionInitial p image basis S 4194300 1)
    (fun i => BitVec.ofInt 64 (basis i ⟨0, pos⟩))
    (copyAccess hn hp S) pos (by omega) enough
    rfl rfl (congrArg word hbase) rfl (congrArg word iw) ha6_eq ha6_ne
    (initial_firstColumn image basis hn hp S)
  refine ⟨succeeded, ?_, cycles⟩
  funext i
  simp only [riscvDimensionOutput, ow, decodeSigned, Nat.mul_one, Nat.add_zero, hbase]
  refine (congrArg BitVec.toInt (outputs i)).trans ?_
  have entry := input.2 i ⟨0, pos⟩
  have hbits := entryBits_le hp
  have hlt : (basis i ⟨0, pos⟩).natAbs < 2 ^ 20 :=
    lt_of_lt_of_le entry (Nat.pow_le_pow_right (by decide) hbits)
  apply BitVec.toInt_ofInt_eq_self (by decide) <;> omega

end HermiteSVP.FastCopy16
