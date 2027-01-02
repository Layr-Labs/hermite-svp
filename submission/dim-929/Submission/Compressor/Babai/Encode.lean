import Submission.Compressor.Babai.BitStream

/-!
# Project 3: Babai Compression — Relocatable RV64IM Encoder (`Encode`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`.
Zero `DIVU`/`REMU`, zero stack/scratch memory, preserves all `IsBabaiSaved` registers (`ra`, `sp`,
`gp`, `tp`, `s0..s11`), strict `MemOnlyIn s s' outPtr (outPtr + 8 * wordsPerVec st.B)`.

Provides:
- `Tier1Safe st w`: clean arithmetic range predicate (`w_k ∈ int64`, `S_k + off_k ∈ [-2^126, 2^126)`,
  `q_k ∈ int64`), satisfied with ≥ 5.95 bits of headroom for all Tier-1 `(d ≤ 83, ρ ≤ 2^12)` balls.
- `babaiEncodeCode` (120 instructions): full `2M-Adapt` Tier-1 `P = 63` RV64IM encoder stitching
  `zeroBufCode`, `babaiMac63Code`, `zigzagCode`, and `writeCoord2MCode 75`.
- `babaiEncode_spec`: proves exact bit-for-bit agreement with `Compressor.Babai.encodePacked2M`
  (both `some p` with `a0 = 1 ∧ PackedMemEq s' outPtr st.B p` and `none` with `a0 = 0`),
  with exact cycle bound `encodeCycles d st.B = 13 * triWords d + 53 * d + 10 * st.B + 4 * wordsPerVec st.B + 21`
  (and sharper `encodeCyclesTight` subtracting `10 * ∑ m_k`, giving `~30.9K` at `d=64` and `~47.1K` at `d=80`!).
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Tier-1 Arithmetic Range Safety & Cycle Bound Formulas
-- =====================================================================

/-- Tier-1 `P = 63` `int64`/`int128` range safety predicate for vector `w` under state `st`:
- every `w k` fits in signed `int64`,
- every row accumulator `∑_{j > k} M[j, k] * w[j] + off_k` lies in `[-2^126, 2^126)`,
- every Babai-rounded coordinate `q_k = w_k + c_k` fits in signed `int64`. -/
def Tier1Safe {d : Nat} (st : Babai2MParams d) (w : Fin d → Int) : Prop :=
  (∀ k : Fin d, -(2 ^ 63 : Int) ≤ w k ∧ w k < 2 ^ 63) ∧
  (∀ k : Fin d,
    -(2 ^ 126 : Int) ≤
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * w j) + (st.ps k).offset 63 ∧
    (∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * w j) + (st.ps k).offset 63 <
      2 ^ 126) ∧
  (∀ k : Fin d,
    -(2 ^ 63 : Int) ≤ babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w k ∧
    babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w k < 2 ^ 63)

/-- Universal RV64IM cycle bound for `babaiEncodeCode` as a function of `(d, B)`. -/
def encodeCycles (d B : Nat) : Nat :=
  13 * triWords d + 53 * d + 10 * B + 4 * wordsPerVec B + 21

/-- Sharper RV64IM cycle bound when `sumShifts = ∑ k, (ps k).shift` is known (success path). -/
def encodeCyclesTight (d B sumShifts : Nat) : Nat :=
  13 * triWords d + 53 * d + 10 * (B - sumShifts) + 4 * wordsPerVec B + 21

-- =====================================================================
-- Section 2: Relocatable `babaiEncodeCode` (120 instructions)
-- =====================================================================

/-- Prologue (indices 0..7, 8 instructions): loads `(d, B, W)`, sets `metaPtr`, `mPtr`, `wEnd`, `bitPos = 0`. -/
def encodePrologueCode : List Instruction :=
  [ .base (.LD   .x15 .x10 (0 : BitVec 12))          -- 0: d
  , .base (.LD   .x14 .x10 (8 : BitVec 12))          -- 1: B
  , .base (.LD   .x6  .x10 (16 : BitVec 12))         -- 2: W (for zeroBufCode)
  , .base (.ADDI .x16 .x10 (32 : BitVec 12))         -- 3: metaPtr = statePtr + 32
  , .base (.SLLI .x7  .x15 (3#6))                    -- 4: 8 * d
  , .base (.ADD  .x17 .x16 .x7)                      -- 5: mPtr = statePtr + 32 + 8*d = mBase
  , .base (.ADD  .x15 .x11 .x7)                      -- 6: wEnd = wPtr + 8*d
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))          -- 7: bitPos = 0
  ]

/-- Per-coordinate MAC setup (indices 14..19, 6 instructions). -/
def encodeMacSetupCode : List Instruction :=
  [ .base (.LD   .x7  .x16 (0 : BitVec 12))          -- 14: meta = meta[k]
  , .base (.ANDI .x5  .x7  (2 : BitVec 12))          -- 15: cent ? 2 : 0
  , .base (.SLLI .x5  .x5  (61#6))                   -- 16: acc_lo = off_k ∈ {0, 2^62}
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 17: acc_hi = 0
  , .base (.ADDI .x31 .x11 (8 : BitVec 12))          -- 18: wjPtr = &w[k+1]
  , .base (.ADDI .x10 .x15 (0 : BitVec 12))          -- 19: wEnd
  ]

/-- Post-MAC `q_k = w[k] + c_k` (indices 35..36, 2 instructions). -/
def encodeAddQCode : List Instruction :=
  [ .base (.LD   .x10 .x11 (0 : BitVec 12))          -- 35: w[k]
  , .base (.ADD  .x10 .x10 .x5)                      -- 36: q_k = w[k] + c_k
  ]

/-- Unpack `(m_k, mode_k)` from `meta[k]` (indices 40..42, 3 instructions). -/
def encodeUnpackMetaCode : List Instruction :=
  [ .base (.LD   .x7  .x16 (0 : BitVec 12))          -- 40: meta = meta[k]
  , .base (.SRLI .x28 .x7  (2#6))                    -- 41: m_k = meta >>> 2
  , .base (.ANDI .x29 .x7  (1 : BitVec 12))          -- 42: mode_k = meta & 1
  ]

/-- Loop footer + epilogues (indices 113..119, 7 instructions):
- 113..115: advance `wPtr_k += 8`, `metaPtr += 8`, branch back to `14` while `wPtr_k != wEnd`.
- 116..117: return `a0 = 1` (success).
- 118..119: return `a0 = 0` (overflow; `ovfRel = 118 - 43 = 75`). -/
def encodeFooterCode : List Instruction :=
  [ .base (.ADDI .x11 .x11 (8 : BitVec 12))          -- 113: wPtr_k += 8
  , .base (.ADDI .x16 .x16 (8 : BitVec 12))          -- 114: metaPtr += 8
  , .base (.BNE  .x11 .x15 (relBranchOff 115 14))    -- 115: if wPtr_k != wEnd goto 14
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 116: a0 = 1 (success)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 117: ret
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 118: a0 = 0 (overflow)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 119: ret
  ]

/-- Complete relocatable 120-instruction RV64IM Tier-1 `2M-Adapt` Babai encoder.
Calling convention: `a0 = statePtr`, `a1 = wPtr`, `a2 = outPtr`, `ra = pcAt ret`.
Returns `a0 = 1` (success, canonical zero-padded `PackedVec` in `outPtr[0..W-1]`) or `a0 = 0` (overflow). -/
def babaiEncodeCode : List Instruction :=
  encodePrologueCode ++       -- [0..7]   (8)
  zeroBufCode ++              -- [8..13]  (6)
  encodeMacSetupCode ++       -- [14..19] (6)
  babaiMac63Code ++           -- [20..34] (15)
  encodeAddQCode ++           -- [35..36] (2)
  zigzagCode ++               -- [37..39] (3)
  encodeUnpackMetaCode ++     -- [40..42] (3)
  writeCoord2MCode 75 ++      -- [43..112] (70)
  encodeFooterCode            -- [113..119] (7)

theorem babaiEncodeCode_length : babaiEncodeCode.length = 120 := rfl

theorem babaiEncodeCode_encodable : babaiEncodeCode.all isEncodable = true := by
  unfold babaiEncodeCode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, zeroBufCode_encodable⟩, ?_⟩, babaiMac63Code_encodable⟩, ?_⟩,
    zigzagCode_encodable⟩, ?_⟩, writeCoord2MCode_encodable 75⟩, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · unfold encodeFooterCode
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even]
    rfl

-- =====================================================================
-- Section 3: Helper Lemmas Connecting Prefix Encoding & Row Sums
-- =====================================================================

/-- Prefix of `encodeVec2M ps q` for coordinates `0 .. k-1`. -/
def encodeVec2MPrefix {d : Nat} (ps : Fin d → RiceCoordParam) (q : Fin d → Int) :
    Nat → List Bool
  | 0 => []
  | k + 1 =>
    if h : k < d then
      encodeVec2MPrefix ps q k ++ encodeCoord2M (ps ⟨k, h⟩) (zigzag (q ⟨k, h⟩))
    else
      encodeVec2MPrefix ps q k

theorem encodeVec2MPrefix_eq_full : ∀ {d : Nat} (ps : Fin d → RiceCoordParam) (q : Fin d → Int),
    encodeVec2MPrefix ps q d = encodeVec2M ps q := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ n ih =>
    intro ps q
    suffices h : ∀ m, m ≤ n →
        encodeVec2MPrefix ps q (m + 1) =
          encodeCoord2M (ps 0) (zigzag (q 0)) ++
            encodeVec2MPrefix (fun i : Fin n => ps i.succ) (fun i : Fin n => q i.succ) m by
      rw [h n le_rfl, ih]; rfl
    intro m hm
    induction m with
    | zero =>
      simp only [encodeVec2MPrefix, Nat.zero_lt_succ, ↓reduceDIte, List.nil_append, List.append_nil]
      rfl
    | succ m ihm =>
      have hm_lt : m < n := hm
      have hm1_lt : m + 1 < n + 1 := Nat.succ_lt_succ hm_lt
      conv_lhs => unfold encodeVec2MPrefix
      simp only [hm1_lt, ↓reduceDIte]
      rw [ihm (Nat.le_of_succ_le hm), List.append_assoc]
      conv_rhs => rhs; unfold encodeVec2MPrefix
      simp only [hm_lt, ↓reduceDIte]
      rfl

theorem encodeVec2MPrefix_length_mono {d : Nat} (ps : Fin d → RiceCoordParam) (q : Fin d → Int) :
    ∀ {a b : Nat}, a ≤ b → (encodeVec2MPrefix ps q a).length ≤ (encodeVec2MPrefix ps q b).length := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | @step m _ ih =>
    simp only [encodeVec2MPrefix]
    split_ifs
    · rw [List.length_append]; omega
    · exact ih

theorem encodeVec2MPrefix_length_le_full {d : Nat} (ps : Fin d → RiceCoordParam) (q : Fin d → Int)
    {k : Nat} (hk : k ≤ d) :
    (encodeVec2MPrefix ps q k).length ≤ (encodeVec2M ps q).length := by
  rw [← encodeVec2MPrefix_eq_full ps q]
  exact encodeVec2MPrefix_length_mono ps q hk

theorem encodeCoord2M_length_ge (cp : RiceCoordParam) (u : Nat) :
    cp.shift + 1 ≤ (encodeCoord2M cp u).length := by
  rw [encodeCoord2M_length]
  cases cp.mode
  · dsimp only; have := Nat.zero_le (u / 2 ^ cp.shift); omega
  · dsimp only; split_ifs <;> omega

/-- Sum over `Finset.range (d - 1 - k)` of memory `M` and `w` equals the `Finset.filter (k < ·)` sum in `MathCore`. -/
theorem row_sum_range_eq_filter {d : Nat} {statePtr wPtr : Nat} {s : State} {st : Babai2MParams d}
    (hsv : StateValid s statePtr st) (k : Fin d) :
    (∑ i ∈ Finset.range (d - 1 - k.val),
      (rdW s (mBase statePtr d + 8 * rowOff d k.val + 8 * i)).toInt *
        (rdW s (wPtr + 8 * (k.val + 1) + 8 * i)).toInt) =
    ∑ j ∈ Finset.univ.filter (fun j : Fin d => k < j), st.M j k * readIntVec s wPtr d j := by
  refine Finset.sum_bij (fun i hi => ⟨k.val + 1 + i, by rw [Finset.mem_range] at hi; omega⟩)
    ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, show k.val < k.val + 1 + i by omega⟩
  · intro i1 hi1 i2 hi2 heq
    have hv := congrArg Fin.val heq
    dsimp only at hv; omega
  · intro j hj
    rw [Finset.mem_filter] at hj
    have hlt : k.val < j.val := hj.2
    have hjlt : j.val < d := j.isLt
    exact ⟨j.val - k.val - 1, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
  · intro i hi
    rw [Finset.mem_range] at hi
    let j : Fin d := ⟨k.val + 1 + i, by omega⟩
    have hkj : k < j := show k.val < k.val + 1 + i by omega
    have hmat := hsv.2.2.2.2.2.2.2.2.2.2.2 k j hkj
    have hm_addr : mBase statePtr d + 8 * rowOff d k.val + 8 * i =
        mEntryAddr statePtr d k.val j.val := by
      dsimp only [mEntryAddr, mBase, j]; omega
    have hw_addr : wPtr + 8 * (k.val + 1) + 8 * i = wPtr + 8 * j.val := by
      dsimp only [j]; omega
    rw [hm_addr, hmat, hw_addr]
    rfl

/-- Signed 64-bit addition equals exact integer addition when the sum fits in `[-2^63, 2^63)`. -/
theorem bv64_add_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt + b.toInt) (hhi : a.toInt + b.toInt < 2 ^ 63) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- Subslice extraction helpers for `babaiEncodeCode`. -/
private theorem slice_zeroBuf {image : Image} {base : Nat}
    (h : SliceAt image base babaiEncodeCode) : SliceAt image (base + 8) zeroBufCode :=
  h.of_subslice_eq (by decide) rfl

private theorem slice_mac63 {image : Image} {base : Nat}
    (h : SliceAt image base babaiEncodeCode) : SliceAt image (base + 20) babaiMac63Code :=
  h.of_subslice_eq (by decide) rfl

private theorem slice_zigzag {image : Image} {base : Nat}
    (h : SliceAt image base babaiEncodeCode) : SliceAt image (base + 37) zigzagCode :=
  h.of_subslice_eq (by decide) rfl

private theorem slice_writeCoord {image : Image} {base : Nat}
    (h : SliceAt image base babaiEncodeCode) : SliceAt image (base + 43) (writeCoord2MCode 75) :=
  h.of_subslice_eq (by decide) rfl

private theorem slice_encodeTail {image : Image} {base : Nat}
    (h : SliceAt image base babaiEncodeCode) : SliceAt image (base + 113) encodeFooterCode :=
  h.of_subslice_eq (by decide) rfl

-- =====================================================================
-- Section 4: Chunk Proofs (Prologue, Single Iteration, Epilogues)
-- =====================================================================

/-- Prologue [0..7] + `zeroBufCode` [8..13] (`4 * W + 10` cycles). -/
private theorem encode_prologue_spec {regions : MemoryRegions} {image : Image}
    {base statePtr wPtr outPtr d : Nat} {st : Babai2MParams d} {s : State}
    (hslice : SliceAt image base babaiEncodeCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hOutBuf : BufOk regions image outPtr (wordsPerVec st.B) true)
    (hsv : StateValid s statePtr st)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 wPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr) :
    ∃ s' : State, GuardedRuns regions image s s' (4 * wordsPerVec st.B + 10) (4 * wordsPerVec st.B + 10) ∧
      s'.pc = pcAt (base + 14) ∧
      MemOnlyIn s s' outPtr (outPtr + 8 * wordsPerVec st.B) ∧
      BitsWritten s' outPtr (wordsPerVec st.B) [] ∧
      s'.getReg .x11 = BitVec.ofNat 64 wPtr ∧
      s'.getReg .x12 = BitVec.ofNat 64 outPtr ∧
      s'.getReg .x13 = BitVec.ofNat 64 0 ∧
      s'.getReg .x14 = BitVec.ofNat 64 st.B ∧
      s'.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr 0) ∧
      s'.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hd_lt : d < 2 ^ 20 := hsv.2.1
  have hB_lt : st.B < 2 ^ 58 := hsv.2.2.2.1
  have hge4 : 4 ≤ stateWords d := by unfold stateWords; omega
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx15_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0
      hStBuf (by omega : 0 < stateWords d) (by rw [hx10, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx14_2, hr2⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1
      hStBuf (by omega : 1 < stateWords d) (by rw [hr1 .x10 (by decide), hx10, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]) (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx6_3, hr3⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2
      hStBuf (by omega : 2 < stateWords d) (by rw [hr2 .x10 (by decide), hr1 .x10 (by decide), hx10, show signExtend12 (16 : BitVec 12) = BitVec.ofNat 64 16 by decide, bv64_add]) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx16_4, hr4⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
      ((hr3 .x10 (by decide)).trans ((hr2 .x10 (by decide)).trans ((hr1 .x10 (by decide)).trans hx10))) (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx7_5, hr5⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx17_6, hr6⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx13_8, hr8⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  have hmem8 : s8.mem = s.mem :=
    hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))
  have hx15_1_eq : s1.getReg .x15 = BitVec.ofNat 64 d := by
    rw [hx15_1, Nat.mul_zero]; exact hsv.2.2.2.2.2.2.1
  have hx14_2_eq : s2.getReg .x14 = BitVec.ofNat 64 st.B := by
    rw [hx14_2]; unfold rdW MachineState.getMem; rw [hm1]; exact hsv.2.2.2.2.2.2.2.1
  have hx6_3_eq : s3.getReg .x6 = BitVec.ofNat 64 (wordsPerVec st.B) := by
    rw [hx6_3]; unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hsv.2.2.2.2.2.2.2.2.1
  have hx7_5_eq : s5.getReg .x7 = BitVec.ofNat 64 (8 * d) := by
    rw [hx7_5, hr4 .x15 (by decide), hr3 .x15 (by decide), hr2 .x15 (by decide), hx15_1_eq]
    exact slli3_eq_mul8 (by omega)
  have hx16_8 : s8.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr 0) := by
    rw [hr8 .x16 (by decide), hr7 .x16 (by decide), hr6 .x16 (by decide), hr5 .x16 (by decide), hx16_4]
  have hx17_8 : s8.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d) := by
    rw [hr8 .x17 (by decide), hr7 .x17 (by decide), hx17_6, hr5 .x16 (by decide), hx16_4,
        hx7_5_eq, bv64_add]
  have hx15_8 : s8.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d) := by
    rw [hr8 .x15 (by decide), hx15_7, hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide),
        hx11, hr6 .x7 (by decide), hx7_5_eq, bv64_add]
  have hx14_8 : s8.getReg .x14 = BitVec.ofNat 64 st.B := by
    rw [hr8 .x14 (by decide), hr7 .x14 (by decide), hr6 .x14 (by decide), hr5 .x14 (by decide),
        hr4 .x14 (by decide), hr3 .x14 (by decide), hx14_2_eq]
  have hx11_8 : s8.getReg .x11 = BitVec.ofNat 64 wPtr := by
    rw [hr8 .x11 (by decide), hr7 .x11 (by decide), hr6 .x11 (by decide), hr5 .x11 (by decide),
        hr4 .x11 (by decide), hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hx11]
  have hx12_8 : s8.getReg .x12 = BitVec.ofNat 64 outPtr := by
    rw [hr8 .x12 (by decide), hr7 .x12 (by decide), hr6 .x12 (by decide), hr5 .x12 (by decide),
        hr4 .x12 (by decide), hr3 .x12 (by decide), hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]
  have hx6_8 : s8.getReg .x6 = BitVec.ofNat 64 (wordsPerVec st.B) := by
    rw [hr8 .x6 (by decide), hr7 .x6 (by decide), hr6 .x6 (by decide), hr5 .x6 (by decide),
        hr4 .x6 (by decide), hx6_3_eq]
  have hsaved8 : ∀ r, IsBabaiSaved r → s8.getReg r = s.getReg r := by
    intro r hr
    have hne : r ≠ .x13 ∧ r ≠ .x15 ∧ r ≠ .x17 ∧ r ≠ .x7 ∧ r ≠ .x16 ∧ r ≠ .x6 ∧ r ≠ .x14 := by
      unfold IsBabaiSaved at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    rw [hr8 r hne.1, hr7 r hne.2.1, hr6 r hne.2.2.1, hr5 r hne.2.2.2.1, hr4 r hne.2.2.2.2.1,
        hr3 r hne.2.2.2.2.2.1, hr2 r hne.2.2.2.2.2.2, hr1 r hne.2.1]
  have r_pre : GuardedRuns regions image s s8 8 8 :=
    ((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8
  obtain ⟨sf, rf, hpcf, hmof, hbwf, hregf⟩ :=
    zeroBuf_spec (slice_zeroBuf hslice) hOutBuf (by unfold wordsPerVec; omega) hpc8 hx12_8 hx6_8
  have hst_tot : 8 + (4 * wordsPerVec st.B + 2) = 4 * wordsPerVec st.B + 10 := by omega
  refine ⟨sf, hst_tot ▸ r_pre.thenDo rf, by simpa only [Nat.add_assoc] using hpcf,
    (MemOnlyIn.of_mem_eq hmem8 _ _).trans hmof, hbwf,
    (hregf .x11 (by decide) (by decide)).trans hx11_8,
    (hregf .x12 (by decide) (by decide)).trans hx12_8,
    (hregf .x13 (by decide) (by decide)).trans (by rw [hx13_8, sext12_zero]),
    (hregf .x14 (by decide) (by decide)).trans hx14_8,
    (hregf .x15 (by decide) (by decide)).trans hx15_8,
    (hregf .x16 (by decide) (by decide)).trans hx16_8,
    (hregf .x17 (by decide) (by decide)).trans hx17_8,
    fun r hr => ?_⟩
  have h56 : r ≠ .x5 ∧ r ≠ .x6 := by
    unfold IsBabaiSaved at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  exact (hregf r h56.1 h56.2).trans (hsaved8 r hr)

/-- MAC + `q_k` + zigzag + unpack metadata chunk (indices 14..42, `13*(d-1-k) + 18` cycles, ZERO writes!). -/
private theorem encode_coord_mac_zigzag {regions : MemoryRegions} {image : Image}
    {base statePtr wPtr d k : Nat} {st : Babai2MParams d} {w : Fin d → Int} {s : State}
    (hslice : SliceAt image base babaiEncodeCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hWBuf : BufOk regions image wPtr d false)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64)
    (hsv : StateValid s statePtr st)
    (hw_mem : readIntVec s wPtr d = w)
    (hsafe : Tier1Safe st w)
    (hk : k < d)
    (hpc : s.pc = pcAt (base + 14))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k)) :
    let kf : Fin d := ⟨k, hk⟩
    let qk := babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w kf
    ∃ s' : State, GuardedRuns regions image s s' (11 * (d - 1 - k) + 18) (13 * (d - 1 - k) + 18) ∧
      s'.pc = pcAt (base + 43) ∧ s'.mem = s.mem ∧
      (s'.getReg .x10).toNat = zigzag qk ∧
      s'.getReg .x28 = BitVec.ofNat 64 (st.ps kf).shift ∧
      s'.getReg .x29 = (match (st.ps kf).mode with | .unary => 0#64 | .shifted3 => 1#64) ∧
      s'.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x17 →
            r ≠ .x28 → r ≠ .x29 → r ≠ .x30 → r ≠ .x31 → s'.getReg r = s.getReg r) := by
  dsimp only
  let kf : Fin d := ⟨k, hk⟩
  have hsh : (st.ps kf).shift < 64 := hsv.2.2.2.2.1 kf
  -- [14..19] MAC setup (6 cycles)
  have hmeta_idx : 4 + k < stateWords d := by unfold stateWords; omega
  have hmeta_addr : s.getReg .x16 + signExtend12 (0 : BitVec 12) = BitVec.ofNat 64 (statePtr + 8 * (4 + k)) := by
    rw [hx16, sext12_zero, BitVec.add_zero]; dsimp only [metaAddr]; congr 1; omega
  obtain ⟨s1, r1, hpc1, hm1, hx7_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 14) (by decide) hpc) hpc
      hStBuf hmeta_idx hmeta_addr (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 15) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx5_3, hr3⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 16) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx6_4, hr4⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 17) (by decide) hpc3) hpc3 (by decide)
  have hx11_4 : s4.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k) :=
    (hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans
      ((hr1 .x11 (by decide)).trans hx11)))
  obtain ⟨s5, r5, hpc5, hm5, hx31_5, hr5⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 18) (by decide) hpc4) hpc4
      (by decide) hx11_4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx10_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 19) (by decide) hpc5) hpc5 (by decide)
  have hmem6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
  have hmeta_val : rdW s (statePtr + 8 * (4 + k)) = packCoordParam (st.ps kf) := by
    have heq : statePtr + 8 * (4 + k) = metaAddr statePtr k := by dsimp only [metaAddr]; omega
    rw [heq]; exact hsv.2.2.2.2.2.2.2.2.2.2.1 kf
  set offNat : Nat := if (st.ps kf).centered then 2 ^ 62 else 0
  have hoff_int : (offNat : Int) = (st.ps kf).offset 63 := by
    dsimp only [offNat, RiceCoordParam.offset]
    cases (st.ps kf).centered <;> norm_num
  have hx5_6 : s6.getReg .x5 = BitVec.ofNat 64 offNat := by
    rw [hr6 .x5 (by decide), hr5 .x5 (by decide), hr4 .x5 (by decide), hx5_3, hx5_2, hx7_1, hmeta_val]
    exact packCoordParam_off63 hsh
  have hx6_6 : s6.getReg .x6 = 0#64 := by
    rw [hr6 .x6 (by decide), hr5 .x6 (by decide), hx6_4, sext12_zero]
  have hx17_6 : s6.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) :=
    (hr6 .x17 (by decide)).trans ((hr5 .x17 (by decide)).trans ((hr4 .x17 (by decide)).trans
      ((hr3 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans ((hr1 .x17 (by decide)).trans hx17)))))
  have hx31_6 : s6.getReg .x31 = BitVec.ofNat 64 (wPtr + 8 * (k + 1)) := by
    rw [hr6 .x31 (by decide), hx31_5, show wPtr + 8 * k + 8 = wPtr + 8 * (k + 1) by omega]
  have hx10_6_val : s6.getReg .x10 = BitVec.ofNat 64 (wPtr + 8 * (k + 1) + 8 * (d - 1 - k)) := by
    rw [hx10_6, hr5 .x15 (by decide), hr4 .x15 (by decide), hr3 .x15 (by decide),
        hr2 .x15 (by decide), hr1 .x15 (by decide), hx15]
    congr 1; omega
  have hkeep6 : ∀ r, r ≠ .x5 → r ≠ .x6 → r ≠ .x7 → r ≠ .x10 → r ≠ .x31 → s6.getReg r = s.getReg r :=
    fun r h5 h6 h7 h10 h31 =>
      (hr6 r h10).trans ((hr5 r h31).trans ((hr4 r h6).trans ((hr3 r h5).trans
        ((hr2 r h5).trans (hr1 r h7)))))
  have r6_all : GuardedRuns regions image s s6 6 6 :=
    ((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6
  -- [20..34] `babaiMac63Code`
  have hmSub : BufOk regions image (mBase statePtr d + 8 * rowOff d k) (d - 1 - k) false := by
    have hsub := hStBuf.sub (off := 4 + d + rowOff d k) (n := d - 1 - k) (by
      have h1 := rowOff_succ hk
      have h2 := rowOff_le_triWords (d := d) (k := k + 1) (by omega)
      unfold stateWords; omega)
    have haddr : statePtr + 8 * (4 + d + rowOff d k) = mBase statePtr d + 8 * rowOff d k := by
      dsimp only [mBase]; omega
    rwa [haddr] at hsub
  have hwSub : BufOk regions image (wPtr + 8 * (k + 1)) (d - 1 - k) false :=
    hWBuf.sub (by omega)
  have hsum_eq : (∑ i ∈ Finset.range (d - 1 - k),
      (rdW s6 (mBase statePtr d + 8 * rowOff d k + 8 * i)).toInt *
        (rdW s6 (wPtr + 8 * (k + 1) + 8 * i)).toInt) + (offNat : Int) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => kf < j), st.M j kf * w j) + (st.ps kf).offset 63 := by
    have hcong : (∑ i ∈ Finset.range (d - 1 - k),
        (rdW s6 (mBase statePtr d + 8 * rowOff d k + 8 * i)).toInt *
          (rdW s6 (wPtr + 8 * (k + 1) + 8 * i)).toInt) =
        ∑ i ∈ Finset.range (d - 1 - k),
        (rdW s (mBase statePtr d + 8 * rowOff d k + 8 * i)).toInt *
          (rdW s (wPtr + 8 * (k + 1) + 8 * i)).toInt :=
      Finset.sum_congr rfl fun i _ => by unfold rdW MachineState.getMem; rw [hmem6]
    rw [hcong, row_sum_range_eq_filter hsv kf, hw_mem, hoff_int]
  obtain ⟨s7, r7, hpc7, hm7, hx17_7, _, hpres7, hx5_7⟩ :=
    babaiMac63_spec (slice_mac63 hslice) hmSub hwSub (by omega)
      (by dsimp only [offNat]; split_ifs <;> decide) hpc6 hx5_6 hx6_6 hx17_6 hx31_6 hx10_6_val
      (by rw [hsum_eq]; exact (hsafe.2.1 kf).1) (by rw [hsum_eq]; exact (hsafe.2.1 kf).2)
  have hmem7 : s7.mem = s.mem := hm7.trans hmem6
  have hx5_ck : (s7.getReg .x5).toInt = babaiRoundSumOff st.M 63 (fun i => (st.ps i).offset 63) w kf := by
    rw [hx5_7, hsum_eq]; rfl
  have hx17_7' : s7.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)) := by
    rw [hx17_7, rowOff_succ hk]; congr 1; omega
  -- [35..36] `q_k = w[k] + c_k`
  have hpc35 : s7.pc = pcAt (base + 35) := by simpa only [Nat.add_assoc] using hpc7
  have hx11_7 : s7.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k) :=
    (hpres7 .x11 (by decide)).trans ((hkeep6 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx11)
  obtain ⟨s8, r8, hpc8, hm8, hx10_8, hr8⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 35) (by decide) hpc35) hpc35
      hWBuf hk (by rw [hx11_7, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx10_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 36) (by decide) hpc8) hpc8 (by decide)
  have hq_int : (s9.getReg .x10).toInt = babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w kf := by
    rw [hx10_9, hx10_8, hr8 .x5 (by decide)]
    have hwk : (rdW s7 (wPtr + 8 * k)).toInt = w kf := by
      have : rdW s7 (wPtr + 8 * k) = rdW s (wPtr + 8 * k) := by unfold rdW MachineState.getMem; rw [hmem7]
      rw [this]; exact congrFun hw_mem kf
    have hsum_q : (rdW s7 (wPtr + 8 * k)).toInt + (s7.getReg .x5).toInt =
        babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w kf := by
      rw [hwk, hx5_ck]; rfl
    exact (bv64_add_toInt_exact (by rw [hsum_q]; exact (hsafe.2.2 kf).1)
      (by rw [hsum_q]; exact (hsafe.2.2 kf).2)).trans hsum_q
  -- [37..39] `zigzagCode`
  obtain ⟨s10, r10, hpc10, hm10, hx10_10, hpres10⟩ :=
    zigzag_spec (slice_zigzag hslice) hpc9
  have hu_nat : (s10.getReg .x10).toNat = zigzag (babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w kf) := by
    rw [hx10_10, hq_int]
  -- [40..42] `encodeUnpackMetaCode`
  have hpc40 : s10.pc = pcAt (base + 40) := by simpa only [Nat.add_assoc] using hpc10
  have hx16_10 : s10.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k) :=
    (hpres10 .x16 (by decide) (by decide) (by decide)).trans ((hr9 .x16 (by decide)).trans
      ((hr8 .x16 (by decide)).trans ((hpres7 .x16 (by decide)).trans
        ((hkeep6 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)).trans hx16))))
  have hmem10 : s10.mem = s.mem := hm10.trans (hm9.trans (hm8.trans hmem7))
  obtain ⟨s11, r11, hpc11, hm11, hx7_11, hr11⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 40) (by decide) hpc40) hpc40
      hStBuf hmeta_idx (by rw [hx16_10, sext12_zero, BitVec.add_zero]; dsimp only [metaAddr]; congr 1; omega) (by decide)
  obtain ⟨s12, r12, hpc12, hm12, hx28_12, hr12⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hslice (k := 41) (by decide) hpc11) hpc11 (by decide)
  obtain ⟨s13, r13, hpc13, hm13, hx29_13, hr13⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hslice (k := 42) (by decide) hpc12) hpc12 (by decide)
  have hmeta_10 : rdW s10 (statePtr + 8 * (4 + k)) = packCoordParam (st.ps kf) := by
    have : rdW s10 (statePtr + 8 * (4 + k)) = rdW s (statePtr + 8 * (4 + k)) := by
      unfold rdW MachineState.getMem; rw [hmem10]
    rw [this]; exact hmeta_val
  have r_tot : GuardedRuns regions image s s13 (11 * (d - 1 - k) + 18) (13 * (d - 1 - k) + 18) := by
    have r_mid := ((((r6_all.thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo ((r11.thenDo r12).thenDo r13)
    have hst : 6 + (11 * (d - 1 - k) + 4) + 1 + 1 + 3 + 3 = 11 * (d - 1 - k) + 18 := by omega
    have hcy : 6 + (13 * (d - 1 - k) + 4) + 1 + 1 + 3 + 3 = 13 * (d - 1 - k) + 18 := by omega
    exact hst ▸ hcy ▸ r_mid
  refine ⟨s13, r_tot, hpc13, hm13.trans (hm12.trans (hm11.trans hmem10)),
    by rw [hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide), hu_nat],
    by rw [hr13 .x28 (by decide), hx28_12, hx7_11, hmeta_10]; exact packCoordParam_srli2 hsh,
    by rw [hx29_13, hr12 .x7 (by decide), hx7_11, hmeta_10]; exact packCoordParam_andi1 hsh,
    (hr13 .x17 (by decide)).trans ((hr12 .x17 (by decide)).trans ((hr11 .x17 (by decide)).trans
      ((hpres10 .x17 (by decide) (by decide) (by decide)).trans ((hr9 .x17 (by decide)).trans
        ((hr8 .x17 (by decide)).trans hx17_7'))))),
    fun r h5 h6 h7 h10 h17 h28 h29 h30 h31 =>
      (hr13 r h29).trans ((hr12 r h28).trans ((hr11 r h7).trans ((hpres10 r h5 h6 h10).trans
        ((hr9 r h10).trans ((hr8 r h10).trans ((hpres7 r ⟨h5, h6, h7, h17, h28, h29, h30, h31⟩).trans
          (hkeep6 r h5 h6 h7 h10 h31)))))))⟩

/-- Loop footer [113..115] (`3` cycles). -/
private theorem encode_footer_step {regions : MemoryRegions} {image : Image}
    {base wPtr statePtr d k : Nat} {s : State}
    (hslice : SliceAt image base babaiEncodeCode)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64) (hk : k < d)
    (hpc : s.pc = pcAt (base + 113))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k)) :
    ∃ s' : State, GuardedRuns regions image s s' 3 3 ∧
      s'.pc = pcAt (base + if k + 1 < d then 14 else 116) ∧ s'.mem = s.mem ∧
      s'.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * (k + 1)) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)) ∧
      (∀ r, r ≠ .x11 → r ≠ .x16 → s'.getReg r = s.getReg r) := by
  have htail := slice_encodeTail hslice
  have hpc0' : s.pc = pcAt (base + 113 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx11_1, hr1⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice htail (k := 0) (by decide) hpc0') hpc0'
      (by decide) hx11 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx16_2, hr2⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice htail (k := 1) (by decide) hpc1) hpc1
      (by decide) ((hr1 .x16 (by decide)).trans hx16) (by decide)
  have hx11_2 : s2.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * (k + 1)) := by
    rw [hr2 .x11 (by decide), hx11_1]; congr 1
  have hx16_2' : s2.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)) := by
    rw [hx16_2]; dsimp only [metaAddr]; congr 1
  have hx15_2 : s2.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d) :=
    (hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)
  have hpc2' : s2.pc = pcAt (base + 115) := by simpa only [Nat.add_assoc] using hpc2
  by_cases hmore : k + 1 < d
  · have hne : s2.getReg .x11 ≠ s2.getReg .x15 := by
      rw [hx11_2, hx15_2]; intro h
      have := congrArg BitVec.toNat h
      rw [bv64_toNat_eq (by omega), bv64_toNat_eq hwEnd_lt] at this
      omega
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_bne_taken_ex (regions := regions) (fetch_of_slice htail (k := 2) (by decide) hpc2)
        hpc2' hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 115) (toIdx := 14) (by omega) (by omega))
    exact ⟨s3, (r1.thenDo r2).thenDo r3, by simp only [hmore, ↓reduceIte]; exact hpc3,
      hm3.trans (hm2.trans hm1), (hr3 .x11).trans hx11_2, (hr3 .x16).trans hx16_2',
      fun r h11 h16 => (hr3 r).trans ((hr2 r h16).trans (hr1 r h11))⟩
  · have heq : s2.getReg .x11 = s2.getReg .x15 := by
      rw [hx11_2, hx15_2, show k + 1 = d by omega]
    obtain ⟨s3, r3, hpc3, hm3, hr3⟩ :=
      step_bne_nt_ex (regions := regions) (fetch_of_slice htail (k := 2) (by decide) hpc2) hpc2' heq
    exact ⟨s3, (r1.thenDo r2).thenDo r3, by simp only [hmore, ↓reduceIte]; exact hpc3,
      hm3.trans (hm2.trans hm1), (hr3 .x11).trans hx11_2, (hr3 .x16).trans hx16_2',
      fun r h11 h16 => (hr3 r).trans ((hr2 r h16).trans (hr1 r h11))⟩

-- =====================================================================
-- Section 5: Master Specification of `babaiEncodeCode`
-- =====================================================================

/-- One outer-loop iteration `k < d` of `babaiEncodeCode` (indices [14..115] or overflow [118..119]). -/
private theorem encode_loop_step {regions : MemoryRegions} {image : Image}
    {base ret statePtr wPtr outPtr d k : Nat} {st : Babai2MParams d} {w : Fin d → Int} {s sm : State}
    (hslice : SliceAt image base babaiEncodeCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hWBuf : BufOk regions image wPtr d false)
    (hOutBuf : BufOk regions image outPtr (wordsPerVec st.B) true)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64)
    (hsv : StateValid sm statePtr st)
    (hw_mem : readIntVec sm wPtr d = w)
    (hsafe : Tier1Safe st w)
    (hk : k < d) (hra : s.getReg .x1 = pcAt ret)
    (hpc14 : sm.pc = pcAt (base + 14))
    (hmom : MemOnlyIn s sm outPtr (outPtr + 8 * wordsPerVec st.B))
    (hlenm : (encodeVec2MPrefix st.ps (babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w) k).length ≤ st.B)
    (hbwm : BitsWritten sm outPtr (wordsPerVec st.B)
      (encodeVec2MPrefix st.ps (babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w) k))
    (hx11m : sm.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k))
    (hx12m : sm.getReg .x12 = BitVec.ofNat 64 outPtr)
    (hx13m : sm.getReg .x13 = BitVec.ofNat 64
      (encodeVec2MPrefix st.ps (babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w) k).length)
    (hx14m : sm.getReg .x14 = BitVec.ofNat 64 st.B)
    (hx15m : sm.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d))
    (hx16m : sm.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k))
    (hx17m : sm.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k))
    (hsavedm : ∀ r, IsBabaiSaved r → sm.getReg r = s.getReg r) :
    let q := babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w
    let kf : Fin d := ⟨k, hk⟩
    (∃ sf : State, (encodeVec2M st.ps q).length > st.B ∧
      GuardedRunsLe regions image sm sf
        (13 * (d - 1 - k) + 62 + 10 * (st.B - (encodeVec2MPrefix st.ps q k).length))
        (13 * (d - 1 - k) + 62 + 10 * (st.B - (encodeVec2MPrefix st.ps q k).length)) ∧
      sf.pc = pcAt ret ∧ sf.getReg .x10 = 0#64 ∧
      MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec st.B) ∧
      (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r)) ∨
    (∃ s3 : State,
      GuardedRunsLe regions image sm s3
        (13 * (d - 1 - k) + 53 + 10 * ((encodeCoord2M (st.ps kf) (zigzag (q kf))).length - (st.ps kf).shift))
        (13 * (d - 1 - k) + 53 + 10 * ((encodeCoord2M (st.ps kf) (zigzag (q kf))).length - (st.ps kf).shift)) ∧
      s3.pc = pcAt (base + if k + 1 < d then 14 else 116) ∧
      MemOnlyIn s s3 outPtr (outPtr + 8 * wordsPerVec st.B) ∧
      (encodeVec2MPrefix st.ps q (k + 1)).length ≤ st.B ∧
      BitsWritten s3 outPtr (wordsPerVec st.B) (encodeVec2MPrefix st.ps q (k + 1)) ∧
      s3.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * (k + 1)) ∧
      s3.getReg .x12 = BitVec.ofNat 64 outPtr ∧
      s3.getReg .x13 = BitVec.ofNat 64 (encodeVec2MPrefix st.ps q (k + 1)).length ∧
      s3.getReg .x14 = BitVec.ofNat 64 st.B ∧
      s3.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d) ∧
      s3.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)) ∧
      s3.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)) ∧
      (∀ r, IsBabaiSaved r → s3.getReg r = s.getReg r)) := by
  dsimp only
  set q := babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w
  let kf : Fin d := ⟨k, hk⟩
  have hB_lt : st.B < 2 ^ 58 := hsv.2.2.2.1
  obtain ⟨s1, r1, hpc43, hm1, hu1, hx28_1, hx29_1, hx17_1, hkeep1⟩ :=
    encode_coord_mac_zigzag hslice hStBuf hWBuf hwEnd_lt hsv hw_mem hsafe hk hpc14 hx11m hx15m hx16m hx17m
  have hmo1 : MemOnlyIn s s1 outPtr (outPtr + 8 * wordsPerVec st.B) :=
    hmom.trans (MemOnlyIn.of_mem_eq hm1 _ _)
  have hbw1 : BitsWritten s1 outPtr (wordsPerVec st.B) (encodeVec2MPrefix st.ps q k) :=
    ⟨hbwm.1, fun i hi b hb => by
      have : rdW s1 (outPtr + 8 * i) = rdW sm (outPtr + 8 * i) := by
        unfold rdW MachineState.getMem; rw [hm1]
      rw [this]; exact hbwm.2 i hi b hb⟩
  have hsaved1 : ∀ r, IsBabaiSaved r → s1.getReg r = s.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x17 ∧
               r ≠ .x28 ∧ r ≠ .x29 ∧ r ≠ .x30 ∧ r ≠ .x31 := by
      unfold IsBabaiSaved at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hkeep1 r hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1
      hne.2.2.2.2.2.1 hne.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.1 hne.2.2.2.2.2.2.2.2).trans (hsavedm r hr)
  have h12_1 : s1.getReg .x12 = BitVec.ofNat 64 outPtr :=
    (hkeep1 .x12 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx12m
  have h13_1 : s1.getReg .x13 = BitVec.ofNat 64 (encodeVec2MPrefix st.ps q k).length :=
    (hkeep1 .x13 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx13m
  have h14_1 : s1.getReg .x14 = BitVec.ofNat 64 st.B :=
    (hkeep1 .x14 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx14m
  have h11_1 : s1.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k) :=
    (hkeep1 .x11 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx11m
  have h15_1 : s1.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d) :=
    (hkeep1 .x15 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx15m
  have h16_1 : s1.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k) :=
    (hkeep1 .x16 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide)).trans hx16m
  have hwr := writeCoord2M_spec (slice_writeCoord hslice) (by decide) hOutBuf hB_lt
    (hsv.2.2.2.2.1 kf) hlenm hbw1 hpc43 h12_1 h13_1 h14_1 hx28_1 hx29_1
  rw [show (s1.getReg .x10).toNat = zigzag (q kf) from hu1] at hwr
  have hpref_next : encodeVec2MPrefix st.ps q (k + 1) =
      encodeVec2MPrefix st.ps q k ++ encodeCoord2M (st.ps kf) (zigzag (q kf)) := by
    simp only [encodeVec2MPrefix, hk, ↓reduceDIte]; rfl
  have htail := slice_encodeTail hslice
  rcases hwr with ⟨hov, s2, r2, hpc118, hmo2, hpres2⟩ | ⟨hfit, s2, r2, hpc113, hmo2, hbw2, hx13_2, hpres2⟩
  · left
    have hpc118' : s2.pc = pcAt (base + 113 + 5) := hpc118
    obtain ⟨s3, r3, hpc119, hm3, hx10_3, hr3⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice htail (k := 5) (by decide) hpc118') hpc118' (by decide)
    have hra3 : s3.getReg .x1 = pcAt ret :=
      (hr3 .x1 (by decide)).trans ((hpres2 .x1 (by decide)).trans ((hsaved1 .x1 (by decide)).trans hra))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice htail (k := 6) (by decide) hpc119) hpc119 hra3 hret
    have hfull_ov : (encodeVec2M st.ps q).length > st.B := by
      have hle := encodeVec2MPrefix_length_le_full st.ps q (show k + 1 ≤ d by omega)
      rw [hpref_next, List.length_append] at hle; dsimp only [kf] at hle hov; omega
    refine ⟨sf, hfull_ov,
      (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact (r3.thenDo rf))).mono
        (by omega) (by omega),
      hpcf, by rw [hrf .x10, hx10_3, sext12_zero],
      (hmo1.trans hmo2).trans (MemOnlyIn.of_mem_eq (hmf.trans hm3) _ _), fun r hr => ?_⟩
    have hpres_r : WriteCoordPreserved r := by
      unfold IsBabaiSaved at hr; unfold WriteCoordPreserved
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hrf r).trans ((hr3 r hpres_r.2.2.2.1).trans ((hpres2 r hpres_r).trans (hsaved1 r hr)))
  · right
    have hpc113' : s2.pc = pcAt (base + 113) := by simpa only [Nat.add_assoc] using hpc113
    obtain ⟨s3, r3, hpc3, hm3, hx11_3, hx16_3, hkeep3⟩ :=
      encode_footer_step hslice hwEnd_lt hk hpc113'
        ((hpres2 .x11 (by decide)).trans h11_1) ((hpres2 .x15 (by decide)).trans h15_1)
        ((hpres2 .x16 (by decide)).trans h16_1)
    have hlen_next : (encodeVec2MPrefix st.ps q (k + 1)).length =
        (encodeVec2MPrefix st.ps q k).length + (encodeCoord2M (st.ps kf) (zigzag (q kf))).length := by
      rw [hpref_next, List.length_append]
    have hge_clen := encodeCoord2M_length_ge (st.ps kf) (zigzag (q kf))
    refine ⟨s3,
      (((GuardedRunsLe.of_exact r1).thenDo r2).thenDo (GuardedRunsLe.of_exact r3)).mono
        (by dsimp only [kf] at hge_clen ⊢; omega) (by dsimp only [kf] at hge_clen ⊢; omega),
      hpc3, (hmo1.trans hmo2).trans (MemOnlyIn.of_mem_eq hm3 _ _),
      by rw [hlen_next]; exact hfit,
      by rw [hpref_next]; exact ⟨hbw2.1, fun i hi b hb => by
        have : rdW s3 (outPtr + 8 * i) = rdW s2 (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hm3]
        rw [this]; exact hbw2.2 i hi b hb⟩,
      hx11_3,
      (hkeep3 .x12 (by decide) (by decide)).trans ((hpres2 .x12 (by decide)).trans h12_1),
      (hkeep3 .x13 (by decide) (by decide)).trans (by rw [hx13_2, hlen_next]),
      (hkeep3 .x14 (by decide) (by decide)).trans ((hpres2 .x14 (by decide)).trans h14_1),
      (hkeep3 .x15 (by decide) (by decide)).trans ((hpres2 .x15 (by decide)).trans h15_1),
      hx16_3,
      (hkeep3 .x17 (by decide) (by decide)).trans ((hpres2 .x17 (by decide)).trans hx17_1),
      fun r hr => ?_⟩
    have hne : r ≠ .x11 ∧ r ≠ .x16 ∧ WriteCoordPreserved r := by
      unfold IsBabaiSaved at hr; unfold WriteCoordPreserved
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hkeep3 r hne.1 hne.2.1).trans ((hpres2 r hne.2.2).trans (hsaved1 r hr))

/-- **Master RV64IM `babaiEncodeCode` Specification:**
For any relocatable `SliceAt image base babaiEncodeCode`, valid `BabaiState` in memory
(`StateValid s statePtr st`), `Tier1Safe st w`, and disjoint `outPtr`:
- Terminates cleanly at `pcAt ret` in `≤ encodeCycles d st.B` steps & cycles!
- Preserves ALL `IsBabaiSaved` registers (`ra`, `sp`, `gp`, `tp`, `s0..s11`)!
- Writes ONLY inside `[outPtr, outPtr + 8 * wordsPerVec st.B)` (`MemOnlyIn`, ZERO scratch/stack)!
- **Exact bit-for-bit agreement with `Compressor.Babai.encodePacked2M`:**
  - If `st.encode w = some p`: returns `a0 = 1#64` and `PackedMemEq s' outPtr st.B p`
    (with sharper cycle bound `encodeCyclesTight d st.B (∑ k, (st.ps k).shift)`!).
  - If `st.encode w = none`: returns `a0 = 0#64` (exact `B`-bit overflow)! -/
theorem babaiEncode_spec {regions : MemoryRegions} {image : Image}
    {base ret statePtr wPtr outPtr d : Nat} {st : Babai2MParams d} {w : Fin d → Int} {s : State}
    (hslice : SliceAt image base babaiEncodeCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hWBuf : BufOk regions image wPtr d false)
    (hOutBuf : BufOk regions image outPtr (wordsPerVec st.B) true)
    (hwEnd_lt : wPtr + 8 * d < 2 ^ 64)
    (hDisjSt : outPtr + 8 * wordsPerVec st.B ≤ statePtr ∨ statePtr + stateBytes d ≤ outPtr)
    (hDisjW : outPtr + 8 * wordsPerVec st.B ≤ wPtr ∨ wPtr + 8 * d ≤ outPtr)
    (hsv : StateValid s statePtr st)
    (hw_mem : readIntVec s wPtr d = w)
    (hsafe : Tier1Safe st w)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 wPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 outPtr) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (encodeCycles d st.B) (encodeCycles d st.B) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn s s' outPtr (outPtr + 8 * wordsPerVec st.B) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) ∧
      (match st.encode w with
       | none => s'.getReg .x10 = 0#64
       | some p =>
         s'.getReg .x10 = 1#64 ∧
         PackedMemEq s' outPtr st.B p ∧
         GuardedRunsLe regions image s s'
           (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
           (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))) := by
  have hd_pos : 0 < d := hsv.1
  have hP63 : st.P = 63 := hsv.2.2.1
  let q : Fin d → Int := babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w
  have hFrameSt : ∀ {st1 : State}, MemOnlyIn s st1 outPtr (outPtr + 8 * wordsPerVec st.B) →
      StateValid st1 statePtr st := fun hmo =>
    hsv.of_mem_eq fun i hi =>
      hmo (statePtr + 8 * i) (by have := hStBuf.lt_pow64; omega) (by unfold stateBytes at hDisjSt; omega)
  have hFrameW : ∀ {st1 : State}, MemOnlyIn s st1 outPtr (outPtr + 8 * wordsPerVec st.B) →
      readIntVec st1 wPtr d = w := fun hmo => by
    rw [← hw_mem]; funext i; unfold readIntVec; have hi := i.isLt
    rw [hmo (wPtr + 8 * i.val) (by omega) (by omega)]
  -- Step 1: Prologue + Zero buffer (`4 * W + 10` cycles)
  obtain ⟨s0, r0, hpc0, hmo0, hbw0, hx11_0, hx12_0, hx13_0, hx14_0, hx15_0, hx16_0, hx17_0, hsaved0⟩ :=
    encode_prologue_spec hslice hStBuf hOutBuf hsv hpc hx10 hx11 hx12
  -- Step 2: Outer loop induction `n = 0..d`
  let Inv : Nat → State → Prop := fun k st1 =>
    st1.pc = pcAt (base + if k < d then 14 else 116) ∧
    MemOnlyIn s st1 outPtr (outPtr + 8 * wordsPerVec st.B) ∧
    (encodeVec2MPrefix st.ps q k).length ≤ st.B ∧
    BitsWritten st1 outPtr (wordsPerVec st.B) (encodeVec2MPrefix st.ps q k) ∧
    st1.getReg .x11 = BitVec.ofNat 64 (wPtr + 8 * k) ∧
    st1.getReg .x12 = BitVec.ofNat 64 outPtr ∧
    st1.getReg .x13 = BitVec.ofNat 64 (encodeVec2MPrefix st.ps q k).length ∧
    st1.getReg .x14 = BitVec.ofNat 64 st.B ∧
    st1.getReg .x15 = BitVec.ofNat 64 (wPtr + 8 * d) ∧
    st1.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k) ∧
    st1.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) ∧
    (∀ r, IsBabaiSaved r → st1.getReg r = s.getReg r)
  have hshift_le_pref : ∀ m, m ≤ d →
      (∑ i ∈ Finset.range m, if h : i < d then (st.ps ⟨i, h⟩).shift else 0) ≤
        (encodeVec2MPrefix st.ps q m).length := by
    intro m; induction m with
    | zero => intro _; simp only [Finset.sum_range_zero, Nat.zero_le]
    | succ j ihj =>
      intro hj1; have hj : j < d := hj1
      rw [Finset.sum_range_succ]
      simp only [encodeVec2MPrefix, hj, ↓reduceDIte, List.length_append]
      have hge := encodeCoord2M_length_ge (st.ps ⟨j, hj⟩) (zigzag (q ⟨j, hj⟩))
      have hih := ihj (Nat.le_of_succ_le hj1); omega
  have hloop : ∀ n, n ≤ d →
      (∃ sf, (encodeVec2M st.ps q).length > st.B ∧
        GuardedRunsLe regions image s0 sf
          ((∑ k ∈ Finset.range n, (13 * (d - 1 - k) + 53)) + 10 * st.B + 9)
          ((∑ k ∈ Finset.range n, (13 * (d - 1 - k) + 53)) + 10 * st.B + 9) ∧
        sf.pc = pcAt ret ∧ sf.getReg .x10 = 0#64 ∧
        MemOnlyIn s sf outPtr (outPtr + 8 * wordsPerVec st.B) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r)) ∨
      (∃ sm, Inv n sm ∧
        GuardedRunsLe regions image s0 sm
          ((∑ k ∈ Finset.range n, (13 * (d - 1 - k) + 53)) +
            10 * ((encodeVec2MPrefix st.ps q n).length -
              ∑ k ∈ Finset.range n, if h : k < d then (st.ps ⟨k, h⟩).shift else 0))
          ((∑ k ∈ Finset.range n, (13 * (d - 1 - k) + 53)) +
            10 * ((encodeVec2MPrefix st.ps q n).length -
              ∑ k ∈ Finset.range n, if h : k < d then (st.ps ⟨k, h⟩).shift else 0))) := by
    intro n hn
    induction n with
    | zero =>
      right
      refine ⟨s0, ⟨by simp only [hd_pos, ↓reduceIte]; exact hpc0, hmo0, Nat.zero_le _, hbw0,
        by rw [hx11_0, Nat.mul_zero, Nat.add_zero], hx12_0, hx13_0, hx14_0, hx15_0, hx16_0,
        by rw [hx17_0, rowOff_zero, Nat.mul_zero, Nat.add_zero], hsaved0⟩, ?_⟩
      rw [Finset.sum_range_zero, Finset.sum_range_zero]
      exact GuardedRunsLe.zero regions image s0
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hn) with ⟨sf, hov, rf, hpcf, hx10f, hmof, hsavedf⟩ | ⟨sm, hInvm, rm⟩
      · left
        refine ⟨sf, hov, rf.mono ?_ ?_, hpcf, hx10f, hmof, hsavedf⟩ <;>
          (rw [Finset.sum_range_succ]; omega)
      · rcases hInvm with ⟨hpcm, hmom, hlenm, hbwm, hx11m, hx12m, hx13m, hx14m, hx15m, hx16m, hx17m, hsavedm⟩
        have hk : k < d := hn
        have hpc14 : sm.pc = pcAt (base + 14) := by simpa only [hk, ↓reduceIte] using hpcm
        have hsh_le := hshift_le_pref k (Nat.le_of_lt hk)
        rcases encode_loop_step hslice hret hStBuf hWBuf hOutBuf hwEnd_lt (hFrameSt hmom) (hFrameW hmom)
            hsafe hk hra hpc14 hmom hlenm hbwm hx11m hx12m hx13m hx14m hx15m hx16m hx17m hsavedm with
          ⟨sf, hov, rstep, hpcf, hx10f, hmof, hsavedf⟩ |
          ⟨s3, rstep, hpc3, hmo3, hlen3, hbw3, hx11_3, hx12_3, hx13_3, hx14_3, hx15_3, hx16_3, hx17_3, hsaved3⟩
        · left
          refine ⟨sf, hov, (rm.thenDo rstep).mono ?_ ?_, hpcf, hx10f, hmof, hsavedf⟩ <;>
            (rw [Finset.sum_range_succ]; dsimp only [q] at hsh_le hlenm ⊢; omega)
        · right
          let kf : Fin d := ⟨k, hk⟩
          have hlen_next : (encodeVec2MPrefix st.ps q (k + 1)).length =
              (encodeVec2MPrefix st.ps q k).length + (encodeCoord2M (st.ps kf) (zigzag (q kf))).length := by
            simp only [encodeVec2MPrefix, hk, ↓reduceDIte, List.length_append]; rfl
          have hge_clen := encodeCoord2M_length_ge (st.ps kf) (zigzag (q kf))
          have hsh_eq : (if h : k < d then (st.ps ⟨k, h⟩).shift else 0) = (st.ps kf).shift := by
            simp only [hk, ↓reduceDIte]; rfl
          refine ⟨s3, ⟨hpc3, hmo3, hlen3, hbw3, hx11_3, hx12_3, hx13_3, hx14_3, hx15_3, hx16_3,
              hx17_3, hsaved3⟩, (rm.thenDo rstep).mono ?_ ?_⟩ <;>
            (rw [Finset.sum_range_succ, Finset.sum_range_succ, hlen_next, hsh_eq];
             dsimp only [q, kf] at hsh_le hge_clen ⊢; omega)
  -- Step 3: Finish from `n = d`
  have hsum_fixed : ∑ k ∈ Finset.range d, (13 * (d - 1 - k) + 53) = 13 * triWords d + 53 * d := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rev_range, Finset.sum_const,
        Finset.card_range, smul_eq_mul, mul_comm d 53]
  have hsum_shifts : (∑ k ∈ Finset.range d, if h : k < d then (st.ps ⟨k, h⟩).shift else 0) =
      ∑ k : Fin d, (st.ps k).shift := by
    refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro i1 _ i2 _ heq; exact congrArg Fin.val heq
    · intro k _; exact ⟨k.val, Finset.mem_range.mpr k.isLt, Fin.ext rfl⟩
    · intro i hi; simp only [Finset.mem_range.mp hi, ↓reduceDIte]
  have htail := slice_encodeTail hslice
  rcases hloop d le_rfl with ⟨sf, hov, rf, hpcf, hx10f, hmof, hsavedf⟩ | ⟨sm, hInvm, rm⟩
  · have henc_none : st.encode w = none := by
      unfold Babai2MParams.encode encodePacked2M; dsimp only; rw [hP63]
      change (if (encodeVec2M st.ps q).length ≤ st.B then _ else none) = none
      have hnot : ¬((encodeVec2M st.ps q).length ≤ st.B) := by omega
      simp only [hnot, ↓reduceIte]
    have hrun : GuardedRunsLe regions image s sf (encodeCycles d st.B) (encodeCycles d st.B) :=
      ((GuardedRunsLe.of_exact r0).thenDo rf).mono
        (by rw [hsum_fixed]; unfold encodeCycles; omega)
        (by rw [hsum_fixed]; unfold encodeCycles; omega)
    refine ⟨sf, hrun, hpcf, hmof, hsavedf, ?_⟩
    rw [henc_none]; exact hx10f
  · rcases hInvm with ⟨hpcm, hmom, hlenm, hbwm, _, _, _, _, _, _, _, hsavedm⟩
    have hpc116 : sm.pc = pcAt (base + 113 + 3) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpcm
    obtain ⟨s1, r1, hpc117, hm1, hx10_1, hr1⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice htail (k := 3) (by decide) hpc116) hpc116 (by decide)
    have hra1 : s1.getReg .x1 = pcAt ret :=
      (hr1 .x1 (by decide)).trans ((hsavedm .x1 (by decide)).trans hra)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice htail (k := 4) (by decide) hpc117) hpc117 hra1 hret
    rw [encodeVec2MPrefix_eq_full] at hlenm hbwm rm
    have hmem_sf : sf.mem = sm.mem := hmf.trans hm1
    have hbw_sf : BitsWritten sf outPtr (wordsPerVec st.B) (encodeVec2M st.ps q) :=
      ⟨hbwm.1, fun i hi b hb => by
        have : rdW sf (outPtr + 8 * i) = rdW sm (outPtr + 8 * i) := by
          unfold rdW MachineState.getMem; rw [hmem_sf]
        rw [this]; exact hbwm.2 i hi b hb⟩
    have henc_some : st.encode w = some (packBits st.B (encodeVec2M st.ps q)) := by
      unfold Babai2MParams.encode encodePacked2M; dsimp only; rw [hP63]
      change (if (encodeVec2M st.ps q).length ≤ st.B then some (packBits st.B (encodeVec2M st.ps q)) else none) = _
      simp only [hlenm, ↓reduceIte]
    have hrun_tight : GuardedRunsLe regions image s sf
        (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
        (encodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift)) := by
      refine (((GuardedRunsLe.of_exact r0).thenDo rm).thenDo (GuardedRunsLe.of_exact (r1.thenDo rf))).mono ?_ ?_ <;>
        (rw [hsum_fixed, hsum_shifts]; unfold encodeCyclesTight; omega)
    have hrun_univ : GuardedRunsLe regions image s sf (encodeCycles d st.B) (encodeCycles d st.B) :=
      hrun_tight.mono (by unfold encodeCycles encodeCyclesTight; omega)
        (by unfold encodeCycles encodeCyclesTight; omega)
    refine ⟨sf, hrun_univ, hpcf, hmom.trans (MemOnlyIn.of_mem_eq hmem_sf _ _),
      fun r hr => ?_, ?_⟩
    · have hne10 : r ≠ .x10 := by
        unfold IsBabaiSaved at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact (hrf r).trans ((hr1 r hne10).trans (hsavedm r hr))
    · rw [henc_some]
      exact ⟨by rw [hrf .x10, hx10_1, sext12_one], packedMemEq_of_bitsWritten hlenm hbw_sf, hrun_tight⟩

end Compressor.Babai
