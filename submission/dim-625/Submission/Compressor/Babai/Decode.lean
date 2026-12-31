import Submission.Compressor.Babai.Encode

/-!
# Project 3: Babai Compression — Relocatable RV64IM Decoder (`Decode`)

100% relocatable over abstract `(regions : MemoryRegions)`, `(image : Image)`, `(base : Nat)`.
Zero `DIVU`/`REMU`, zero stack/scratch memory (Pass 1 decodes `q[0..d-1]` in-place into `wOutPtr`,
Pass 2 runs downward `k = d-1 .. 0` updating `wOutPtr[k] := q[k] - c_k` in-place!), preserves all
`IsBabaiSaved` registers (`ra`, `sp`, `gp`, `tp`, `s0..s11`), strict `MemOnlyIn s s' wOutPtr (wOutPtr + 8 * d)`.

Provides:
- `babaiDecodeCode` (122 instructions): full `2M-Adapt` Tier-1 `P = 63` RV64IM decoder stitching
  `readCoord2MCode 107`, `unzigzagCode`, and `babaiMac63Code`.
- `babaiDecode_spec`: proves exact bit-for-bit agreement with `Compressor.Babai.decodePacked2MFast`
  for any `PackedMemEq s packedPtr st.B p` (recovering `w` with `a0 = 1` when `decodePacked2MFast`
  returns `some w` with `Tier1Safe st w`, and returning `a0 = 0` on malformed bitstreams),
  with exact cycle bound `decodeCycles d st.B = 13 * triWords d + 63 * d + 10 * st.B + 22`
  (and sharper `decodeCyclesTight` subtracting `10 * ∑ m_k`, giving `~31.6K` at `d=64` and `~47.9K` at `d=80`!).
-/

namespace Compressor.Babai

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common

-- =====================================================================
-- Section 1: Cycle Bound Formulas & Relocatable `babaiDecodeCode` (122 instrs)
-- =====================================================================

/-- Universal RV64IM cycle bound for `babaiDecodeCode` as a function of `(d, B)`. -/
def decodeCycles (d B : Nat) : Nat :=
  13 * triWords d + 63 * d + 10 * B + 22

/-- Sharper RV64IM cycle bound when `sumShifts = ∑ k, (ps k).shift` is known (success path). -/
def decodeCyclesTight (d B sumShifts : Nat) : Nat :=
  13 * triWords d + 63 * d + 10 * (B - sumShifts) + 22

/-- Prologue (indices 0..9, 10 instructions): sets up Pass 1 registers.
Calling convention: `a0 = statePtr`, `a1 = packedPtr`, `a2 = wOutPtr`, `ra = pcAt ret`. -/
def decodePrologueCode : List Instruction :=
  [ .base (.ADDI .x17 .x10 (0 : BitVec 12))          -- 0: statePtr
  , .base (.ADDI .x5  .x11 (0 : BitVec 12))          -- 1: tmp = packedPtr
  , .base (.ADDI .x11 .x12 (0 : BitVec 12))          -- 2: wOutCur = wOutPtr
  , .base (.ADDI .x12 .x5  (0 : BitVec 12))          -- 3: packedPtr (for readCoord2MCode)
  , .base (.LD   .x15 .x17 (0 : BitVec 12))          -- 4: d
  , .base (.LD   .x14 .x17 (8 : BitVec 12))          -- 5: B
  , .base (.SLLI .x15 .x15 (3#6))                    -- 6: 8 * d
  , .base (.ADD  .x15 .x11 .x15)                     -- 7: wOutEnd = wOutPtr + 8 * d
  , .base (.ADDI .x16 .x17 (32 : BitVec 12))         -- 8: metaPtr = statePtr + 32
  , .base (.ADDI .x13 .x0  (0 : BitVec 12))          -- 9: bitPos = 0
  ]

/-- Pass 1 metadata load (indices 10..12, 3 instructions). -/
def decodePass1MetaCode : List Instruction :=
  [ .base (.LD   .x7  .x16 (0 : BitVec 12))          -- 10: meta[k]
  , .base (.SRLI .x28 .x7  (2#6))                    -- 11: m_k
  , .base (.ANDI .x29 .x7  (1 : BitVec 12))          -- 12: mode_k
  ]

/-- Pass 1 footer (indices 75..78, 4 instructions): store `q_k` and loop `k = 0..d-1`. -/
def decodePass1FooterCode : List Instruction :=
  [ .base (.SD   .x11 .x10 (0 : BitVec 12))          -- 75: wOut[k] = q_k
  , .base (.ADDI .x11 .x11 (8 : BitVec 12))          -- 76: wOutCur += 8
  , .base (.ADDI .x16 .x16 (8 : BitVec 12))          -- 77: metaPtr += 8
  , .base (.BNE  .x11 .x15 (relBranchOff 78 10))     -- 78: if wOutCur != wOutEnd goto 10
  ]

/-- Transition Pass 1 -> Pass 2 (indices 79..87, 9 instructions, 10 cycles): computes `wOutPtr`, `mEnd`. -/
def decodeTransitionCode : List Instruction :=
  [ .base (.LD   .x5  .x17 (0 : BitVec 12))          -- 79: d
  , .base (.SLLI .x6  .x5  (3#6))                    -- 80: 8 * d
  , .base (.SUB  .x12 .x15 .x6)                      -- 81: wOutPtr = wOutEnd - 8 * d
  , .base (.ADDI .x13 .x16 (0 : BitVec 12))          -- 82: metaPtr = statePtr + 32 + 8*d
  , .base (.ADDI .x6  .x5  (BitVec.ofInt 12 (-1)))   -- 83: d - 1
  , .base (.MUL  .x6  .x5  .x6)                      -- 84: d * (d - 1) (2 cyc)
  , .base (.SRLI .x6  .x6  (1#6))                    -- 85: triWords d = d * (d - 1) / 2
  , .base (.SLLI .x6  .x6  (3#6))                    -- 86: 8 * triWords d
  , .base (.ADD  .x14 .x16 .x6)                      -- 87: mRowPtr = mBase + 8 * triWords d
  ]

/-- Pass 2 downward Babai setup (indices 88..98, 11 instructions). -/
def decodePass2SetupCode : List Instruction :=
  [ .base (.ADDI .x11 .x11 (BitVec.ofInt 12 (-8)))   -- 88: wPtr_k -= 8
  , .base (.ADDI .x13 .x13 (BitVec.ofInt 12 (-8)))   -- 89: metaPtr -= 8
  , .base (.ADDI .x31 .x11 (8 : BitVec 12))          -- 90: wjPtr = wPtr_k + 8
  , .base (.SUB  .x28 .x15 .x31)                     -- 91: rowBytes = wOutEnd - wjPtr = 8*(d-1-k)
  , .base (.SUB  .x14 .x14 .x28)                     -- 92: mRowPtr -= rowBytes (rowStart k)
  , .base (.ADDI .x17 .x14 (0 : BitVec 12))          -- 93: mCur = mRowPtr
  , .base (.LD   .x7  .x13 (0 : BitVec 12))          -- 94: meta[k]
  , .base (.ANDI .x5  .x7  (2 : BitVec 12))          -- 95: cent ? 2 : 0
  , .base (.SLLI .x5  .x5  (61#6))                   -- 96: acc_lo = off_k ∈ {0, 2^62}
  , .base (.ADDI .x6  .x0  (0 : BitVec 12))          -- 97: acc_hi = 0
  , .base (.ADDI .x10 .x15 (0 : BitVec 12))          -- 98: wEnd = wOutEnd
  ]

/-- Pass 2 footer + epilogues (indices 114..121, 8 instructions):
- 114..117: `w[k] = q[k] - c_k`, store to `wOut[k]`, loop downward while `wPtr_k != wOutPtr`.
- 118..119: return `a0 = 1` (success).
- 120..121: return `a0 = 0` (malformed bitstream; `failRel = 120 - 13 = 107`). -/
def decodePass2FooterCode : List Instruction :=
  [ .base (.LD   .x6  .x11 (0 : BitVec 12))          -- 114: q_k = wOut[k]
  , .base (.SUB  .x6  .x6  .x5)                      -- 115: w_k = q_k - c_k
  , .base (.SD   .x11 .x6  (0 : BitVec 12))          -- 116: wOut[k] = w_k
  , .base (.BNE  .x11 .x12 (relBranchOff 117 88))    -- 117: if wPtr_k != wOutPtr goto 88
  , .base (.ADDI .x10 .x0  (1 : BitVec 12))          -- 118: a0 = 1 (success)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 119: ret
  , .base (.ADDI .x10 .x0  (0 : BitVec 12))          -- 120: a0 = 0 (fail)
  , .base (.JALR .x0  .x1  (0 : BitVec 12))          -- 121: ret
  ]

/-- Complete relocatable 122-instruction RV64IM Tier-1 `2M-Adapt` Babai decoder.
Calling convention: `a0 = statePtr`, `a1 = packedPtr`, `a2 = wOutPtr`, `ra = pcAt ret`.
Returns `a0 = 1` (success, `w[0..d-1]` in `wOutPtr`) or `a0 = 0` (malformed bitstream). -/
def babaiDecodeCode : List Instruction :=
  decodePrologueCode ++       -- [0..9]    (10)
  decodePass1MetaCode ++      -- [10..12]  (3)
  readCoord2MCode 107 ++      -- [13..70]  (58)
  unzigzagCode ++             -- [71..74]  (4)
  decodePass1FooterCode ++    -- [75..78]  (4)
  decodeTransitionCode ++     -- [79..87]  (9)
  decodePass2SetupCode ++     -- [88..98]  (11)
  babaiMac63Code ++           -- [99..113] (15)
  decodePass2FooterCode       -- [114..121] (8)

theorem babaiDecodeCode_length : babaiDecodeCode.length = 122 := rfl

theorem babaiDecodeCode_encodable : babaiDecodeCode.all isEncodable = true := by
  unfold babaiDecodeCode
  simp only [List.all_append, Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, readCoord2MCode_encodable 107⟩, unzigzagCode_encodable⟩, ?_⟩, ?_⟩,
    ?_⟩, babaiMac63Code_encodable⟩, ?_⟩
  · decide
  · decide
  · unfold decodePass1FooterCode
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even]
    rfl
  · decide
  · decide
  · unfold decodePass2FooterCode
    simp only [List.all_cons, List.all_nil, Bool.and_true, isEncodable, encodeInstr?,
      relBranchOff_even]
    rfl

-- =====================================================================
-- Section 2: Helper Lemmas for Suffix Decoding & BitVec Arithmetic
-- =====================================================================

/-- Decode coordinates `k .. d-1` recursively from bit-list `bs`. -/
def decodeVec2MSuffix {d : Nat} (ps : Fin d → RiceCoordParam) :
    Nat → List Bool → Option ((Fin d → Int) × List Bool)
  | 0, bs => some (fun _ => 0, bs)
  | rem + 1, bs =>
    let k := d - (rem + 1)
    if h : k < d then
      match decodeCoord2M (ps ⟨k, h⟩) bs with
      | none => none
      | some (u, bs1) =>
        match decodeVec2MSuffix ps rem bs1 with
        | none => none
        | some (q, rest) => some (Function.update q ⟨k, h⟩ (unzigzag u), rest)
    else
      some (fun _ => 0, bs)

/-- `decodeVec2MSuffix ps d bs` agrees with `decodeVec2M ps bs` identically! -/
theorem decodeVec2MSuffix_eq_full : ∀ {d : Nat} (ps : Fin d → RiceCoordParam) (bs : List Bool),
    decodeVec2MSuffix ps d bs = decodeVec2M ps bs := by
  intro d
  induction d with
  | zero =>
    intro ps bs
    simp only [decodeVec2MSuffix, decodeVec2M, Option.some.injEq, Prod.mk.injEq, and_true]
    funext k; exact Fin.elim0 k
  | succ n ih =>
    intro ps bs
    -- Helper relating `decodeVec2MSuffix ps rem` (for `rem ≤ n`) to shifted `decodeVec2MSuffix (tail) rem`
    have hshift : ∀ (rem : Nat) (hrem : rem ≤ n) (bs' : List Bool),
        decodeVec2MSuffix ps rem bs' =
          (decodeVec2MSuffix (fun i : Fin n => ps i.succ) rem bs').map
            (fun qr => (Fin.cons 0 qr.1, qr.2)) := by
      intro rem
      induction rem with
      | zero =>
        intro _ bs'
        simp only [decodeVec2MSuffix, Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        funext k; refine Fin.cases rfl (fun _ => rfl) k
      | succ r ihr =>
        intro hr bs'
        have hk1 : n + 1 - (r + 1) < n + 1 := by omega
        have hk2 : n - (r + 1) < n := by omega
        have hfin : (⟨n + 1 - (r + 1), hk1⟩ : Fin (n + 1)) = (⟨n - (r + 1), hk2⟩ : Fin n).succ := by
          apply Fin.ext; dsimp [Fin.succ]; omega
        conv_lhs => unfold decodeVec2MSuffix
        conv_rhs => unfold decodeVec2MSuffix
        simp only [hk1, hk2, ↓reduceDIte, hfin]
        cases h0 : decodeCoord2M (ps (Fin.succ ⟨n - (r + 1), hk2⟩)) bs' with
        | none => rfl
        | some ur =>
          rcases ur with ⟨u, bs1⟩
          dsimp only
          rw [ihr (by omega) bs1]
          cases ht : decodeVec2MSuffix (fun i : Fin n => ps i.succ) r bs1 with
          | none => rfl
          | some qr =>
            rcases qr with ⟨q, rest⟩
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
            funext k
            refine Fin.cases ?_ ?_ k
            · rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl
            · intro i
              simp only [Fin.cons_succ]
              by_cases hi : i = ⟨n - (r + 1), hk2⟩
              · subst hi; simp only [Function.update_self]
              · have hne : i.succ ≠ (⟨n - (r + 1), hk2⟩ : Fin n).succ := fun h => hi (Fin.succ_injective _ h)
                simp only [Function.update_of_ne hne, Function.update_of_ne hi, Fin.cons_succ]
    conv_lhs => unfold decodeVec2MSuffix
    simp only [Nat.sub_self, Nat.zero_lt_succ, ↓reduceDIte, decodeVec2M]
    have h0' : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
    rw [h0']
    cases h0 : decodeCoord2M (ps 0) bs with
    | none => rfl
    | some ur =>
      rcases ur with ⟨u, bs1⟩
      dsimp only
      rw [hshift n le_rfl bs1, ih]
      cases ht : decodeVec2M (fun i : Fin n => ps i.succ) bs1 with
      | none => rfl
      | some qr =>
        rcases qr with ⟨q, rest⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
        funext k
        refine Fin.cases ?_ ?_ k
        · simp only [Function.update_self, Fin.cons_zero]
        · intro i
          rw [Function.update_of_ne (Fin.succ_ne_zero i)]; rfl

private theorem bv64_sub_toInt_exact {a b : BitVec 64}
    (hlo : -(2 ^ 63 : Int) ≤ a.toInt - b.toInt) (hhi : a.toInt - b.toInt < 2 ^ 63) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

private theorem bv64_sub_nat8 {a : Nat} (hge : 8 ≤ a) :
    BitVec.ofNat 64 a + signExtend12 (BitVec.ofInt 12 (-8)) = BitVec.ofNat 64 (a - 8) := by
  have hse : signExtend12 (BitVec.ofInt 12 (-8)) = -BitVec.ofNat 64 8 := by decide
  rw [hse, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

private theorem bv64_sub_nat'' {a b : Nat} (hle : b ≤ a) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

/-- Subslice extraction helpers for `babaiDecodeCode`. -/
private theorem dslice_p1Meta {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 10) decodePass1MetaCode :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_readCoord {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 13) (readCoord2MCode 107) :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_unzigzag {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 71) unzigzagCode :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_p1Footer {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 75) decodePass1FooterCode :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_trans {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 79) decodeTransitionCode :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_p2Setup {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 88) decodePass2SetupCode :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_mac63 {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 99) babaiMac63Code :=
  h.of_subslice_eq (by decide) rfl

private theorem dslice_p2Footer {image : Image} {base : Nat}
    (h : SliceAt image base babaiDecodeCode) : SliceAt image (base + 114) decodePass2FooterCode :=
  h.of_subslice_eq (by decide) rfl

-- =====================================================================
-- Section 3: Chunk Proofs (Prologue, Pass 1, Transition, Pass 2)
-- =====================================================================

/-- Prologue [0..9] (`10` cycles). -/
private theorem decode_prologue_spec {regions : MemoryRegions} {image : Image}
    {base statePtr packedPtr wOutPtr d : Nat} {st : Babai2MParams d} {s : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hsv : StateValid s statePtr st)
    (hpc : s.pc = pcAt base)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 packedPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 wOutPtr) :
    ∃ s' : State, GuardedRuns regions image s s' 10 10 ∧
      s'.pc = pcAt (base + 10) ∧ s'.mem = s.mem ∧
      s'.getReg .x11 = BitVec.ofNat 64 wOutPtr ∧
      s'.getReg .x12 = BitVec.ofNat 64 packedPtr ∧
      s'.getReg .x13 = BitVec.ofNat 64 0 ∧
      s'.getReg .x14 = BitVec.ofNat 64 st.B ∧
      s'.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
      s'.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr 0) ∧
      s'.getReg .x17 = BitVec.ofNat 64 statePtr ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hd_lt : d < 2 ^ 20 := hsv.2.1
  have hge4 : 4 ≤ stateWords d := by unfold stateWords; omega
  have hpc0 : s.pc = pcAt (base + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx17_1, hr1⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx5_2, hr2⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx11_3, hr3⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx12_4, hr4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hslice (k := 3) (by decide) hpc3) hpc3 (by decide)
  have hx17_4 : s4.getReg .x17 = BitVec.ofNat 64 statePtr :=
    (hr4 .x17 (by decide)).trans ((hr3 .x17 (by decide)).trans ((hr2 .x17 (by decide)).trans (hx17_1.trans hx10)))
  obtain ⟨s5, r5, hpc5, hm5, hx15_5, hr5⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 4) (by decide) hpc4) hpc4
      hStBuf (by omega : 0 < stateWords d) (by rw [hx17_4, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx14_6, hr6⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hslice (k := 5) (by decide) hpc5) hpc5
      hStBuf (by omega : 1 < stateWords d) (by rw [hr5 .x17 (by decide), hx17_4, show signExtend12 (8 : BitVec 12) = BitVec.ofNat 64 8 by decide, bv64_add]) (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx15_7, hr7⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hslice (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx15_8, hr8⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice hslice (k := 7) (by decide) hpc7) hpc7 (by decide)
  have hx17_8 : s8.getReg .x17 = BitVec.ofNat 64 statePtr :=
    (hr8 .x17 (by decide)).trans ((hr7 .x17 (by decide)).trans ((hr6 .x17 (by decide)).trans
      ((hr5 .x17 (by decide)).trans hx17_4)))
  obtain ⟨s9, r9, hpc9, hm9, hx16_9, hr9⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hslice (k := 8) (by decide) hpc8) hpc8
      (by decide) hx17_8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx13_10, hr10⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hslice (k := 9) (by decide) hpc9) hpc9 (by decide)
  have hmem4 : s4.mem = s.mem := hm4.trans (hm3.trans (hm2.trans hm1))
  have hmem10 : s10.mem = s.mem :=
    hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans hmem4)))))
  have hx11_val : s3.getReg .x11 = BitVec.ofNat 64 wOutPtr := by
    rw [hx11_3, hr2 .x12 (by decide), hr1 .x12 (by decide), hx12]
  have hx12_val : s4.getReg .x12 = BitVec.ofNat 64 packedPtr := by
    rw [hx12_4, hr3 .x5 (by decide), hx5_2, hr1 .x11 (by decide), hx11]
  have hx15_5_eq : s5.getReg .x15 = BitVec.ofNat 64 d := by
    rw [hx15_5, Nat.mul_zero]; unfold rdW MachineState.getMem; rw [hmem4]; exact hsv.2.2.2.2.2.2.1
  have hx14_6_eq : s6.getReg .x14 = BitVec.ofNat 64 st.B := by
    rw [hx14_6]; unfold rdW MachineState.getMem; rw [hm5, hmem4]; exact hsv.2.2.2.2.2.2.2.1
  have r_all : GuardedRuns regions image s s10 10 10 :=
    (((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10)
  refine ⟨s10, r_all, hpc10, hmem10,
    (hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans
      ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans
        ((hr4 .x11 (by decide)).trans hx11_val)))))),
    (hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans
      ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans hx12_val))))),
    by rw [hx13_10, sext12_zero],
    (hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans ((hr8 .x14 (by decide)).trans
      ((hr7 .x14 (by decide)).trans hx14_6_eq))),
    by
      have hsll : s7.getReg .x15 = BitVec.ofNat 64 (8 * d) := by
        rw [hx15_7, hr6 .x15 (by decide), hx15_5_eq]; exact slli3_eq_mul8 (by omega)
      rw [hr10 .x15 (by decide), hr9 .x15 (by decide), hx15_8, hr7 .x11 (by decide),
          hr6 .x11 (by decide), hr5 .x11 (by decide), hr4 .x11 (by decide), hx11_val, hsll, bv64_add],
    by rw [hr10 .x16 (by decide), hx16_9],
    (hr10 .x17 (by decide)).trans ((hr9 .x17 (by decide)).trans hx17_8),
    fun r hr => ?_⟩
  have hne : r ≠ .x13 ∧ r ≠ .x16 ∧ r ≠ .x15 ∧ r ≠ .x14 ∧ r ≠ .x12 ∧ r ≠ .x11 ∧ r ≠ .x5 ∧ r ≠ .x17 := by
    unfold IsBabaiSaved at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rw [hr10 r hne.1, hr9 r hne.2.1, hr8 r hne.2.2.1, hr7 r hne.2.2.1, hr6 r hne.2.2.2.1,
      hr5 r hne.2.2.1, hr4 r hne.2.2.2.2.1, hr3 r hne.2.2.2.2.2.1, hr2 r hne.2.2.2.2.2.2.1,
      hr1 r hne.2.2.2.2.2.2.2]

/-- Transition [79..87] (`9` steps, `10` cycles). -/
private theorem decode_transition_spec {regions : MemoryRegions} {image : Image}
    {base statePtr wOutPtr d : Nat} {st : Babai2MParams d} {s : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (_hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hsv : StateValid s statePtr st)
    (hpc : s.pc = pcAt (base + 79))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d))
    (hx16 : s.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d))
    (hx17 : s.getReg .x17 = BitVec.ofNat 64 statePtr) :
    ∃ s' : State, GuardedRuns regions image s s' 9 10 ∧
      s'.pc = pcAt (base + 88) ∧ s'.mem = s.mem ∧
      s'.getReg .x11 = s.getReg .x11 ∧
      s'.getReg .x12 = BitVec.ofNat 64 wOutPtr ∧
      s'.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr d) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * triWords d) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  have hd_pos : 0 < d := hsv.1
  have hd_lt : d < 2 ^ 20 := hsv.2.1
  have hge4 : 4 ≤ stateWords d := by unfold stateWords; omega
  have htr := dslice_trans hslice
  have hpc0' : s.pc = pcAt (base + 79 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx5_1, hr1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice htr (k := 0) (by decide) hpc0') hpc0'
      hStBuf (by omega : 0 < stateWords d) (by rw [hx17, sext12_zero, BitVec.add_zero, Nat.mul_zero, Nat.add_zero]) (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx6_2, hr2⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice htr (k := 1) (by decide) hpc1) hpc1 (by decide)
  obtain ⟨s3, r3, hpc3, hm3, hx12_3, hr3⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice htr (k := 2) (by decide) hpc2) hpc2 (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx13_4, hr4⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice htr (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx6_5, hr5⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice htr (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx6_6, hr6⟩ :=
    step_mul_ex (regions := regions) (fetch_of_slice htr (k := 5) (by decide) hpc5) hpc5 (by decide)
  obtain ⟨s7, r7, hpc7, hm7, hx6_7, hr7⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice htr (k := 6) (by decide) hpc6) hpc6 (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx6_8, hr8⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice htr (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx14_9, hr9⟩ :=
    step_add_ex (regions := regions) (fetch_of_slice htr (k := 8) (by decide) hpc8) hpc8 (by decide)
  have hx5_1_eq : s1.getReg .x5 = BitVec.ofNat 64 d := by
    rw [hx5_1, Nat.mul_zero]; exact hsv.2.2.2.2.2.2.1
  have hx6_2_eq : s2.getReg .x6 = BitVec.ofNat 64 (8 * d) := by
    rw [hx6_2, hx5_1_eq]; exact slli3_eq_mul8 (by omega)
  have hx12_3_eq : s3.getReg .x12 = BitVec.ofNat 64 wOutPtr := by
    rw [hx12_3, hr2 .x15 (by decide), hr1 .x15 (by decide), hx15, hx6_2_eq,
        bv64_sub_nat'' (by omega), Nat.add_sub_cancel]
  have hx5_4 : s4.getReg .x5 = BitVec.ofNat 64 d :=
    (hr4 .x5 (by decide)).trans ((hr3 .x5 (by decide)).trans ((hr2 .x5 (by decide)).trans hx5_1_eq))
  have hx6_5_eq : s5.getReg .x6 = BitVec.ofNat 64 (d - 1) := by
    rw [hx6_5, hx5_4, bv64_sub_one hd_pos (by omega)]
  have hprod_lt : d * (d - 1) < 2 ^ 64 := by
    have : d - 1 ≤ d := Nat.sub_le d 1
    nlinarith
  have hx6_6_eq : s6.getReg .x6 = BitVec.ofNat 64 (d * (d - 1)) := by
    rw [hx6_6, hr5 .x5 (by decide), hx5_4, hx6_5_eq, ← BitVec.ofNat_mul]
  have hx6_7_eq : s7.getReg .x6 = BitVec.ofNat 64 (triWords d) := by
    rw [hx6_7, hx6_6_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, bv64_toNat_eq hprod_lt, show (1#6).toNat = 1 from rfl,
        Nat.shiftRight_eq_div_pow, pow_one,
        bv64_toNat_eq (by unfold triWords; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hprod_lt)]
    rfl
  have htri_lt : triWords d < 2 ^ 61 := by
    unfold triWords
    have : d - 1 ≤ d := Nat.sub_le d 1
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by nlinarith)
  have hx6_8_eq : s8.getReg .x6 = BitVec.ofNat 64 (8 * triWords d) := by
    rw [hx6_8, hx6_7_eq]; exact slli3_eq_mul8 htri_lt
  have hx16_8 : s8.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d) :=
    (hr8 .x16 (by decide)).trans ((hr7 .x16 (by decide)).trans ((hr6 .x16 (by decide)).trans
      ((hr5 .x16 (by decide)).trans ((hr4 .x16 (by decide)).trans ((hr3 .x16 (by decide)).trans
        ((hr2 .x16 (by decide)).trans ((hr1 .x16 (by decide)).trans hx16)))))))
  have r_all : GuardedRuns regions image s s9 9 10 :=
    ((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9)
  refine ⟨s9, r_all, hpc9,
    hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))),
    (hr9 .x11 (by decide)).trans ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans
      ((hr6 .x11 (by decide)).trans ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans
        ((hr3 .x11 (by decide)).trans ((hr2 .x11 (by decide)).trans (hr1 .x11 (by decide))))))))),
    (hr9 .x12 (by decide)).trans ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans
      ((hr6 .x12 (by decide)).trans ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans hx12_3_eq))))),
    by rw [hr9 .x13 (by decide), hr8 .x13 (by decide), hr7 .x13 (by decide), hr6 .x13 (by decide),
           hr5 .x13 (by decide), hx13_4, hr3 .x16 (by decide), hr2 .x16 (by decide),
           hr1 .x16 (by decide), hx16],
    by rw [hx14_9, hx16_8, hx6_8_eq, bv64_add],
    (hr9 .x15 (by decide)).trans ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans
      ((hr6 .x15 (by decide)).trans ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans
        ((hr3 .x15 (by decide)).trans ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)))))))),
    fun r hr => ?_⟩
  have hne : r ≠ .x14 ∧ r ≠ .x6 ∧ r ≠ .x13 ∧ r ≠ .x12 ∧ r ≠ .x5 := by
    unfold IsBabaiSaved at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rw [hr9 r hne.1, hr8 r hne.2.1, hr7 r hne.2.1, hr6 r hne.2.1, hr5 r hne.2.1,
      hr4 r hne.2.2.1, hr3 r hne.2.2.2.1, hr2 r hne.2.1, hr1 r hne.2.2.2.2]

/-- Pass 2 setup [88..98] (11 cycles). -/
private theorem decode_pass2_setup {regions : MemoryRegions} {image : Image}
    {base statePtr wOutPtr d k : Nat} {st : Babai2MParams d} {s : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hsv : StateValid s statePtr st) (hk : k < d)
    (hpc : s.pc = pcAt (base + 88))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * (k + 1)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 wOutPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d)) :
    let kf : Fin d := ⟨k, hk⟩
    let offNat : Nat := if (st.ps kf).centered then 2 ^ 62 else 0
    ∃ s11 : State, GuardedRuns regions image s s11 11 11 ∧
      s11.pc = pcAt (base + 99) ∧ s11.mem = s.mem ∧
      s11.getReg .x5 = BitVec.ofNat 64 offNat ∧ s11.getReg .x6 = 0#64 ∧
      s11.getReg .x10 = BitVec.ofNat 64 (wOutPtr + 8 * (k + 1) + 8 * (d - 1 - k)) ∧
      s11.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) ∧
      s11.getReg .x12 = BitVec.ofNat 64 wOutPtr ∧
      s11.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k) ∧
      s11.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) ∧
      s11.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
      s11.getReg .x17 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) ∧
      s11.getReg .x31 = BitVec.ofNat 64 (wOutPtr + 8 * (k + 1)) ∧
      (∀ r, IsBabaiSaved r → s11.getReg r = s.getReg r) := by
  dsimp only
  let kf : Fin d := ⟨k, hk⟩
  have hsh : (st.ps kf).shift < 64 := hsv.2.2.2.2.1 kf
  have hp2s := dslice_p2Setup hslice
  have hpc0' : s.pc = pcAt (base + 88 + 0) := hpc
  obtain ⟨s1, r1, hpc1, hm1, hx11_1, hr1⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hp2s (k := 0) (by decide) hpc0') hpc0' (by decide)
  obtain ⟨s2, r2, hpc2, hm2, hx13_2, hr2⟩ :=
    step_addi_ex (regions := regions) (fetch_of_slice hp2s (k := 1) (by decide) hpc1) hpc1 (by decide)
  have hx11_1_eq : s1.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) := by
    rw [hx11_1, hx11, bv64_sub_nat8 (by omega)]; congr 1
  have hx13_2_eq : s2.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k) := by
    rw [hx13_2, hr1 .x13 (by decide), hx13, bv64_sub_nat8 (by dsimp only [metaAddr]; omega)]
    dsimp only [metaAddr]; congr 1
  obtain ⟨s3, r3, hpc3, hm3, hx31_3, hr3⟩ :=
    step_addi_nat_ex (regions := regions) (fetch_of_slice hp2s (k := 2) (by decide) hpc2) hpc2
      (by decide) ((hr2 .x11 (by decide)).trans hx11_1_eq) (by decide)
  obtain ⟨s4, r4, hpc4, hm4, hx28_4, hr4⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hp2s (k := 3) (by decide) hpc3) hpc3 (by decide)
  obtain ⟨s5, r5, hpc5, hm5, hx14_5, hr5⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hp2s (k := 4) (by decide) hpc4) hpc4 (by decide)
  obtain ⟨s6, r6, hpc6, hm6, hx17_6, hr6⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hp2s (k := 5) (by decide) hpc5) hpc5 (by decide)
  have hmeta_idx : 4 + k < stateWords d := by unfold stateWords; omega
  have hx13_6 : s6.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k) :=
    (hr6 .x13 (by decide)).trans ((hr5 .x13 (by decide)).trans ((hr4 .x13 (by decide)).trans
      ((hr3 .x13 (by decide)).trans hx13_2_eq)))
  obtain ⟨s7, r7, hpc7, hm7, hx7_7, hr7⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hp2s (k := 6) (by decide) hpc6) hpc6
      hStBuf hmeta_idx (by rw [hx13_6, sext12_zero, BitVec.add_zero]; dsimp only [metaAddr]; congr 1; omega) (by decide)
  obtain ⟨s8, r8, hpc8, hm8, hx5_8, hr8⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hp2s (k := 7) (by decide) hpc7) hpc7 (by decide)
  obtain ⟨s9, r9, hpc9, hm9, hx5_9, hr9⟩ :=
    step_slli_ex (regions := regions) (fetch_of_slice hp2s (k := 8) (by decide) hpc8) hpc8 (by decide)
  obtain ⟨s10, r10, hpc10, hm10, hx6_10, hr10⟩ :=
    step_li12_ex (regions := regions) (fetch_of_slice hp2s (k := 9) (by decide) hpc9) hpc9 (by decide)
  obtain ⟨s11, r11, hpc11, hm11, hx10_11, hr11⟩ :=
    step_mv_ex (regions := regions) (fetch_of_slice hp2s (k := 10) (by decide) hpc10) hpc10 (by decide)
  have hx31_3_eq : s3.getReg .x31 = BitVec.ofNat 64 (wOutPtr + 8 * (k + 1)) := by rw [hx31_3]; congr 1
  have hx28_4_eq : s4.getReg .x28 = BitVec.ofNat 64 (8 * (d - 1 - k)) := by
    rw [hx28_4, hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide), hx15,
        hx31_3_eq, bv64_sub_nat'' (by omega)]; congr 1; omega
  have hx14_5_eq : s5.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) := by
    rw [hx14_5, hr4 .x14 (by decide), hr3 .x14 (by decide), hr2 .x14 (by decide), hr1 .x14 (by decide),
        hx14, hx28_4_eq, rowOff_succ hk, bv64_sub_nat'' (by omega)]; congr 1; omega
  have hmeta_6 : rdW s6 (statePtr + 8 * (4 + k)) = packCoordParam (st.ps kf) := by
    have hmem6 : s6.mem = s.mem := hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))
    have heq : statePtr + 8 * (4 + k) = metaAddr statePtr k := by dsimp only [metaAddr]; omega
    unfold rdW MachineState.getMem; rw [hmem6, heq]; exact hsv.2.2.2.2.2.2.2.2.2.2.1 kf
  refine ⟨s11,
    ((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo r8).thenDo r9).thenDo r10).thenDo r11),
    by simpa only [Nat.add_assoc] using hpc11,
    hm11.trans (hm10.trans (hm9.trans (hm8.trans (hm7.trans (hm6.trans (hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))))))))),
    by rw [hr11 .x5 (by decide), hr10 .x5 (by decide), hx5_9, hx5_8, hx7_7, hmeta_6]; exact packCoordParam_off63 hsh,
    by rw [hr11 .x6 (by decide), hx6_10, sext12_zero],
    by rw [hx10_11, hr10 .x15 (by decide), hr9 .x15 (by decide), hr8 .x15 (by decide),
           hr7 .x15 (by decide), hr6 .x15 (by decide), hr5 .x15 (by decide), hr4 .x15 (by decide),
           hr3 .x15 (by decide), hr2 .x15 (by decide), hr1 .x15 (by decide), hx15]; congr 1; omega,
    (hr11 .x11 (by decide)).trans ((hr10 .x11 (by decide)).trans ((hr9 .x11 (by decide)).trans
      ((hr8 .x11 (by decide)).trans ((hr7 .x11 (by decide)).trans ((hr6 .x11 (by decide)).trans
        ((hr5 .x11 (by decide)).trans ((hr4 .x11 (by decide)).trans ((hr3 .x11 (by decide)).trans
          ((hr2 .x11 (by decide)).trans hx11_1_eq))))))))),
    (hr11 .x12 (by decide)).trans ((hr10 .x12 (by decide)).trans ((hr9 .x12 (by decide)).trans
      ((hr8 .x12 (by decide)).trans ((hr7 .x12 (by decide)).trans ((hr6 .x12 (by decide)).trans
        ((hr5 .x12 (by decide)).trans ((hr4 .x12 (by decide)).trans ((hr3 .x12 (by decide)).trans
          ((hr2 .x12 (by decide)).trans ((hr1 .x12 (by decide)).trans hx12)))))))))),
    (hr11 .x13 (by decide)).trans ((hr10 .x13 (by decide)).trans ((hr9 .x13 (by decide)).trans
      ((hr8 .x13 (by decide)).trans ((hr7 .x13 (by decide)).trans hx13_6)))),
    (hr11 .x14 (by decide)).trans ((hr10 .x14 (by decide)).trans ((hr9 .x14 (by decide)).trans
      ((hr8 .x14 (by decide)).trans ((hr7 .x14 (by decide)).trans ((hr6 .x14 (by decide)).trans hx14_5_eq))))),
    (hr11 .x15 (by decide)).trans ((hr10 .x15 (by decide)).trans ((hr9 .x15 (by decide)).trans
      ((hr8 .x15 (by decide)).trans ((hr7 .x15 (by decide)).trans ((hr6 .x15 (by decide)).trans
        ((hr5 .x15 (by decide)).trans ((hr4 .x15 (by decide)).trans ((hr3 .x15 (by decide)).trans
          ((hr2 .x15 (by decide)).trans ((hr1 .x15 (by decide)).trans hx15)))))))))),
    (hr11 .x17 (by decide)).trans ((hr10 .x17 (by decide)).trans ((hr9 .x17 (by decide)).trans
      ((hr8 .x17 (by decide)).trans ((hr7 .x17 (by decide)).trans (hx17_6.trans hx14_5_eq))))),
    (hr11 .x31 (by decide)).trans ((hr10 .x31 (by decide)).trans ((hr9 .x31 (by decide)).trans
      ((hr8 .x31 (by decide)).trans ((hr7 .x31 (by decide)).trans ((hr6 .x31 (by decide)).trans
        ((hr5 .x31 (by decide)).trans ((hr4 .x31 (by decide)).trans hx31_3_eq))))))),
    fun r hr => ?_⟩
  have hne : r ≠ .x10 ∧ r ≠ .x6 ∧ r ≠ .x5 ∧ r ≠ .x7 ∧ r ≠ .x17 ∧
             r ≠ .x14 ∧ r ≠ .x28 ∧ r ≠ .x31 ∧ r ≠ .x13 ∧ r ≠ .x11 := by
    unfold IsBabaiSaved at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      decide
  rw [hr11 r hne.1, hr10 r hne.2.1, hr9 r hne.2.2.1, hr8 r hne.2.2.1, hr7 r hne.2.2.2.1,
      hr6 r hne.2.2.2.2.1, hr5 r hne.2.2.2.2.2.1, hr4 r hne.2.2.2.2.2.2.1,
      hr3 r hne.2.2.2.2.2.2.2.1, hr2 r hne.2.2.2.2.2.2.2.2.1, hr1 r hne.2.2.2.2.2.2.2.2.2]

/-- Pass 2 footer [114..117] (4 cycles): load `q_k`, compute `w_k = q_k - c_k`, store, branch. -/
private theorem decode_pass2_footer {regions : MemoryRegions} {image : Image}
    {base statePtr wOutPtr d k : Nat} {st : Babai2MParams d} {q w : Fin d → Int} {s s12 : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hWBuf : BufOk regions image wOutPtr d true)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hsafe : Tier1Safe st w)
    (hw_eq : w = babaiDecodeWOff st.M 63 (fun i => (st.ps i).offset 63) q)
    (hk : k < d) (hmem12 : s12.mem = s.mem)
    (hq_lo : ∀ j : Fin d, j.val ≤ k → (rdW s (wOutPtr + 8 * j.val)).toInt = q j)
    (hw_hi : ∀ j : Fin d, k < j.val → (rdW s (wOutPtr + 8 * j.val)).toInt = w j)
    (hpc114 : s12.pc = pcAt (base + 114 + 0))
    (hx5_ck : (s12.getReg .x5).toInt = babaiRoundSumOff st.M 63 (fun i => (st.ps i).offset 63) w ⟨k, hk⟩)
    (hx11_12 : s12.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k))
    (hx12_12 : s12.getReg .x12 = BitVec.ofNat 64 wOutPtr)
    (hx13_12 : s12.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k))
    (hx14_12 : s12.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k))
    (hx15_12 : s12.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d))
    (hsaved12 : ∀ r, IsBabaiSaved r → s12.getReg r = s.getReg r) :
    ∃ s' : State, GuardedRuns regions image s12 s' 4 4 ∧
      s'.pc = pcAt (base + if 0 < k then 88 else 118) ∧
      MemOnlyIn s s' wOutPtr (wOutPtr + 8 * d) ∧
      (∀ j : Fin d, j.val < k → (rdW s' (wOutPtr + 8 * j.val)).toInt = q j) ∧
      (∀ j : Fin d, k ≤ j.val → (rdW s' (wOutPtr + 8 * j.val)).toInt = w j) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) ∧
      s'.getReg .x12 = BitVec.ofNat 64 wOutPtr ∧
      s'.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  let kf : Fin d := ⟨k, hk⟩
  have hp2f := dslice_p2Footer hslice
  obtain ⟨s13, r13, hpc13, hm13, hx6_13, hr13⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hp2f (k := 0) (by decide) hpc114) hpc114
      hWBuf.toRead hk (by rw [hx11_12, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨s14, r14, hpc14, hm14, hx6_14, hr14⟩ :=
    step_sub_ex (regions := regions) (fetch_of_slice hp2f (k := 1) (by decide) hpc13) hpc13 (by decide)
  have hx11_14 : s14.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) :=
    (hr14 .x11 (by decide)).trans ((hr13 .x11 (by decide)).trans hx11_12)
  obtain ⟨s15, r15, hpc15, hwr15, hoth15, hr15⟩ :=
    step_sd_buf_ex (regions := regions) (fetch_of_slice hp2f (k := 2) (by decide) hpc14) hpc14
      hWBuf hk (by rw [hx11_14, sext12_zero, BitVec.add_zero])
  have hmem14 : s14.mem = s.mem := hm14.trans (hm13.trans hmem12)
  have hwk_val : (s14.getReg .x6).toInt = w kf := by
    rw [hx6_14, hx6_13, hr13 .x5 (by decide)]
    have hq_mem : (rdW s12 (wOutPtr + 8 * k)).toInt = q kf := by
      have : rdW s12 (wOutPtr + 8 * k) = rdW s (wOutPtr + 8 * k) := by
        unfold rdW MachineState.getMem; rw [hmem12]
      rw [this]; exact hq_lo kf (le_refl k)
    have hdiff : (rdW s12 (wOutPtr + 8 * k)).toInt - (s12.getReg .x5).toInt = w kf := by
      rw [hq_mem, hx5_ck, hw_eq]
      exact (babaiDecodeWOff_eq st.M 63 (fun i => (st.ps i).offset 63) q kf).symm
    exact (bv64_sub_toInt_exact (by rw [hdiff]; exact (hsafe.1 kf).1)
      (by rw [hdiff]; exact (hsafe.1 kf).2)).trans hdiff
  have hmo15 : MemOnlyIn s s15 wOutPtr (wOutPtr + 8 * d) := by
    intro a ha hdisj
    rw [hoth15 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hmem14]
  have hq_15 : ∀ j : Fin d, j.val < k → (rdW s15 (wOutPtr + 8 * j.val)).toInt = q j := by
    intro j hj
    rw [hoth15 (wOutPtr + 8 * j.val) (by omega) (by omega)]
    have : rdW s14 (wOutPtr + 8 * j.val) = rdW s (wOutPtr + 8 * j.val) := by
      unfold rdW MachineState.getMem; rw [hmem14]
    rw [this]; exact hq_lo j (le_of_lt hj)
  have hw_15 : ∀ j : Fin d, k ≤ j.val → (rdW s15 (wOutPtr + 8 * j.val)).toInt = w j := by
    intro j hj
    by_cases hjk : j.val = k
    · have hjf : j = kf := Fin.ext hjk
      subst hjf; rw [hwr15]; exact hwk_val
    · rw [hoth15 (wOutPtr + 8 * j.val) (by have := j.isLt; omega) (by omega)]
      have : rdW s14 (wOutPtr + 8 * j.val) = rdW s (wOutPtr + 8 * j.val) := by
        unfold rdW MachineState.getMem; rw [hmem14]
      rw [this]; exact hw_hi j (by omega)
  have hsaved15 : ∀ r, IsBabaiSaved r → s15.getReg r = s.getReg r := fun r hr => by
    have hne6 : r ≠ .x6 := by
      unfold IsBabaiSaved at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hr15 r).trans ((hr14 r hne6).trans ((hr13 r hne6).trans (hsaved12 r hr)))
  have hx11_15 : s15.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) := (hr15 .x11).trans hx11_14
  have hx12_15 : s15.getReg .x12 = BitVec.ofNat 64 wOutPtr :=
    (hr15 .x12).trans ((hr14 .x12 (by decide)).trans ((hr13 .x12 (by decide)).trans hx12_12))
  have hx13_15 : s15.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k) :=
    (hr15 .x13).trans ((hr14 .x13 (by decide)).trans ((hr13 .x13 (by decide)).trans hx13_12))
  have hx14_15 : s15.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) :=
    (hr15 .x14).trans ((hr14 .x14 (by decide)).trans ((hr13 .x14 (by decide)).trans hx14_12))
  have hx15_15 : s15.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) :=
    (hr15 .x15).trans ((hr14 .x15 (by decide)).trans ((hr13 .x15 (by decide)).trans hx15_12))
  have hpc15' : s15.pc = pcAt (base + 117) := by simpa only [Nat.add_assoc] using hpc15
  have hbr : ∃ s16 : State, GuardedRuns regions image s15 s16 1 1 ∧
      s16.pc = pcAt (base + if 0 < k then 88 else 118) ∧ s16.mem = s15.mem ∧
      (∀ r, s16.getReg r = s15.getReg r) := by
    by_cases hpos : 0 < k
    · have hne : s15.getReg .x11 ≠ s15.getReg .x12 := by
        rw [hx11_15, hx12_15]; intro h
        have := congrArg BitVec.toNat h
        rw [bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)] at this; omega
      obtain ⟨s16, r16, hpc16, hm16, hr16⟩ :=
        step_bne_taken_ex (regions := regions) (fetch_of_slice hp2f (k := 3) (by decide) hpc15)
          hpc15' hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 117) (toIdx := 88) (by omega) (by omega))
      exact ⟨s16, r16, by simp only [hpos, ↓reduceIte]; exact hpc16, hm16, hr16⟩
    · have heq : s15.getReg .x11 = s15.getReg .x12 := by
        rw [hx11_15, hx12_15, show k = 0 by omega, Nat.mul_zero, Nat.add_zero]
      obtain ⟨s16, r16, hpc16, hm16, hr16⟩ :=
        step_bne_nt_ex (regions := regions) (fetch_of_slice hp2f (k := 3) (by decide) hpc15) hpc15' heq
      exact ⟨s16, r16, by simp only [hpos, ↓reduceIte]; exact hpc16, hm16, hr16⟩
  obtain ⟨s16, r16, hpc16, hm16, hr16⟩ := hbr
  refine ⟨s16, ((r13.thenDo r14).thenDo r15).thenDo r16, hpc16,
    hmo15.trans (MemOnlyIn.of_mem_eq hm16 _ _),
    fun j hj => by
      have : rdW s16 (wOutPtr + 8 * j.val) = rdW s15 (wOutPtr + 8 * j.val) := by
        unfold rdW MachineState.getMem; rw [hm16]
      rw [this]; exact hq_15 j hj,
    fun j hj => by
      have : rdW s16 (wOutPtr + 8 * j.val) = rdW s15 (wOutPtr + 8 * j.val) := by
        unfold rdW MachineState.getMem; rw [hm16]
      rw [this]; exact hw_15 j hj,
    (hr16 .x11).trans hx11_15, (hr16 .x12).trans hx12_15, (hr16 .x13).trans hx13_15,
    (hr16 .x14).trans hx14_15, (hr16 .x15).trans hx15_15,
    fun r hr => (hr16 r).trans (hsaved15 r hr)⟩

/-- One downward step of Pass 2 (indices 88..117, `11*(d-1-k) + 19` steps, `13*(d-1-k) + 19` cycles). -/
private theorem decode_pass2_step {regions : MemoryRegions} {image : Image}
    {base statePtr wOutPtr d k : Nat} {st : Babai2MParams d} {q w : Fin d → Int} {s : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hWBuf : BufOk regions image wOutPtr d true)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hsv : StateValid s statePtr st)
    (hsafe : Tier1Safe st w)
    (hw_eq : w = babaiDecodeWOff st.M 63 (fun i => (st.ps i).offset 63) q)
    (hk : k < d)
    (hq_lo : ∀ j : Fin d, j.val ≤ k → (rdW s (wOutPtr + 8 * j.val)).toInt = q j)
    (hw_hi : ∀ j : Fin d, k < j.val → (rdW s (wOutPtr + 8 * j.val)).toInt = w j)
    (hpc : s.pc = pcAt (base + 88))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * (k + 1)))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 wOutPtr)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr (k + 1)))
    (hx14 : s.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d (k + 1)))
    (hx15 : s.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d)) :
    ∃ s' : State, GuardedRuns regions image s s' (11 * (d - 1 - k) + 19) (13 * (d - 1 - k) + 19) ∧
      s'.pc = pcAt (base + if 0 < k then 88 else 118) ∧
      MemOnlyIn s s' wOutPtr (wOutPtr + 8 * d) ∧
      (∀ j : Fin d, j.val < k → (rdW s' (wOutPtr + 8 * j.val)).toInt = q j) ∧
      (∀ j : Fin d, k ≤ j.val → (rdW s' (wOutPtr + 8 * j.val)).toInt = w j) ∧
      s'.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) ∧
      s'.getReg .x12 = BitVec.ofNat 64 wOutPtr ∧
      s'.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr k) ∧
      s'.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d k) ∧
      s'.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) := by
  let kf : Fin d := ⟨k, hk⟩
  set offNat : Nat := if (st.ps kf).centered then 2 ^ 62 else 0
  have hoff_int : (offNat : Int) = (st.ps kf).offset 63 := by
    dsimp only [offNat, RiceCoordParam.offset]; cases (st.ps kf).centered <;> norm_num
  obtain ⟨s11, r11, hpc11, hmem11, hx5_11, hx6_11, hx10_11, hx11_11, hx12_11, hx13_11, hx14_11,
          hx15_11, hx17_11, hx31_11, hsaved11⟩ :=
    decode_pass2_setup hslice hStBuf hwEnd_lt hsv hk hpc hx11 hx12 hx13 hx14 hx15
  have hmSub : BufOk regions image (mBase statePtr d + 8 * rowOff d k) (d - 1 - k) false := by
    have hsub := hStBuf.sub (off := 4 + d + rowOff d k) (n := d - 1 - k) (by
      have h1 := rowOff_succ hk
      have h2 := rowOff_le_triWords (d := d) (k := k + 1) (by omega)
      unfold stateWords; omega)
    have haddr : statePtr + 8 * (4 + d + rowOff d k) = mBase statePtr d + 8 * rowOff d k := by
      dsimp only [mBase]; omega
    rwa [haddr] at hsub
  have hwSub : BufOk regions image (wOutPtr + 8 * (k + 1)) (d - 1 - k) false :=
    hWBuf.toRead.sub (by omega)
  have hsum_eq : (∑ i ∈ Finset.range (d - 1 - k),
      (rdW s11 (mBase statePtr d + 8 * rowOff d k + 8 * i)).toInt *
        (rdW s11 (wOutPtr + 8 * (k + 1) + 8 * i)).toInt) + (offNat : Int) =
      (∑ j ∈ Finset.univ.filter (fun j : Fin d => kf < j), st.M j kf * w j) + (st.ps kf).offset 63 := by
    have hcong : (∑ i ∈ Finset.range (d - 1 - k),
        (rdW s11 (mBase statePtr d + 8 * rowOff d k + 8 * i)).toInt *
          (rdW s11 (wOutPtr + 8 * (k + 1) + 8 * i)).toInt) =
        ∑ i ∈ Finset.range (d - 1 - k),
        (rdW s (mBase statePtr d + 8 * rowOff d k + 8 * i)).toInt *
          (rdW s (wOutPtr + 8 * (k + 1) + 8 * i)).toInt :=
      Finset.sum_congr rfl fun i _ => by unfold rdW MachineState.getMem; rw [hmem11]
    rw [hcong, row_sum_range_eq_filter hsv kf, hoff_int]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    rw [show readIntVec s wOutPtr d j = w j from hw_hi j hj.2]
  obtain ⟨s12, r12, hpc12, hm12, _, _, hpres12, hx5_12⟩ :=
    babaiMac63_spec (dslice_mac63 hslice) hmSub hwSub (by omega)
      (by split_ifs <;> decide) hpc11 hx5_11 hx6_11 hx17_11 hx31_11 hx10_11
      (by rw [hsum_eq]; exact (hsafe.2.1 kf).1) (by rw [hsum_eq]; exact (hsafe.2.1 kf).2)
  have hsaved12 : ∀ r, IsBabaiSaved r → s12.getReg r = s.getReg r := fun r hr => by
    have hpres_r : Mac63Preserved r := by
      unfold IsBabaiSaved at hr; unfold Mac63Preserved
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hpres12 r hpres_r).trans (hsaved11 r hr)
  obtain ⟨sf, rf, hpcf, hmof, hqf, hwf, hx11f, hx12f, hx13f, hx14f, hx15f, hsavedf⟩ :=
    decode_pass2_footer hslice hWBuf hwEnd_lt hsafe hw_eq hk (hm12.trans hmem11) hq_lo hw_hi
      (by simpa only [Nat.add_assoc] using hpc12) (by rw [hx5_12, hsum_eq]; rfl)
      ((hpres12 .x11 (by decide)).trans hx11_11) ((hpres12 .x12 (by decide)).trans hx12_11)
      ((hpres12 .x13 (by decide)).trans hx13_11) ((hpres12 .x14 (by decide)).trans hx14_11)
      ((hpres12 .x15 (by decide)).trans hx15_11) hsaved12
  have hst_tot : 11 + (11 * (d - 1 - k) + 4) + 4 = 11 * (d - 1 - k) + 19 := by omega
  have hcy_tot : 11 + (13 * (d - 1 - k) + 4) + 4 = 13 * (d - 1 - k) + 19 := by omega
  exact ⟨sf, hst_tot ▸ hcy_tot ▸ (r11.thenDo r12).thenDo rf,
    hpcf, hmof, hqf, hwf, hx11f, hx12f, hx13f, hx14f, hx15f, hsavedf⟩

-- =====================================================================
-- Section 4: Master Specification of `babaiDecodeCode`
-- =====================================================================

/-- One Pass 1 coordinate step [10..78] (`meta[k]` -> `readCoord2M` -> `unzigzag` -> store `q_k` -> branch). -/
private theorem decode_pass1_step {regions : MemoryRegions} {image : Image}
    {base ret statePtr packedPtr wOutPtr d r pos : Nat}
    {st : Babai2MParams d} {p : st.PackedVec} {s st0 : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hPackBuf : BufOk regions image packedPtr (wordsPerVec st.B) false)
    (hWBuf : BufOk regions image wOutPtr d true)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hr : r + 1 ≤ d) (hpos : pos ≤ st.B)
    (hsv0 : StateValid st0 statePtr st)
    (hbits0 : memBits st0 packedPtr st.B = unpackBits p)
    (hra : s.getReg .x1 = pcAt ret)
    (hpc10 : st0.pc = pcAt (base + 10))
    (hmo0 : MemOnlyIn s st0 wOutPtr (wOutPtr + 8 * d))
    (hx11_0 : st0.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * (d - (r + 1))))
    (hx12_0 : st0.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13_0 : st0.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14_0 : st0.getReg .x14 = BitVec.ofNat 64 st.B)
    (hx15_0 : st0.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d))
    (hx16_0 : st0.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (d - (r + 1))))
    (hx17_0 : st0.getReg .x17 = BitVec.ofNat 64 statePtr)
    (hsaved_0 : ∀ reg, IsBabaiSaved reg → st0.getReg reg = s.getReg reg) :
    let kf : Fin d := ⟨d - (r + 1), by omega⟩
    match decodeCoord2M (st.ps kf) ((unpackBits p).drop pos) with
    | none =>
      ∃ sf : State,
        GuardedRunsLe regions image st0 sf (48 + 10 * (st.B - pos)) (48 + 10 * (st.B - pos)) ∧
        sf.pc = pcAt ret ∧ sf.getReg .x10 = 0#64 ∧
        MemOnlyIn s sf wOutPtr (wOutPtr + 8 * d) ∧
        (∀ reg, IsBabaiSaved reg → sf.getReg reg = s.getReg reg)
    | some (u, bs1) =>
      ∃ pos1 : Nat, pos + (st.ps kf).shift + 1 ≤ pos1 ∧ pos1 ≤ st.B ∧
        bs1 = (unpackBits p).drop pos1 ∧
        ∃ t9 : State,
          GuardedRunsLe regions image st0 t9
            (54 + 10 * (pos1 - pos - (st.ps kf).shift - 1))
            (54 + 10 * (pos1 - pos - (st.ps kf).shift - 1)) ∧
          t9.pc = pcAt (base + if 0 < r then 10 else 79) ∧
          MemOnlyIn s t9 wOutPtr (wOutPtr + 8 * d) ∧
          (rdW t9 (wOutPtr + 8 * (d - (r + 1)))).toInt = unzigzag (BitVec.ofNat 64 u).toNat ∧
          (∀ j : Fin d, j.val < d - (r + 1) →
            rdW t9 (wOutPtr + 8 * j.val) = rdW st0 (wOutPtr + 8 * j.val)) ∧
          t9.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * (d - r)) ∧
          t9.getReg .x12 = BitVec.ofNat 64 packedPtr ∧
          t9.getReg .x13 = BitVec.ofNat 64 pos1 ∧
          t9.getReg .x14 = BitVec.ofNat 64 st.B ∧
          t9.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
          t9.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (d - r)) ∧
          t9.getReg .x17 = BitVec.ofNat 64 statePtr ∧
          (∀ reg, IsBabaiSaved reg → t9.getReg reg = s.getReg reg) := by
  dsimp only
  set k := d - (r + 1)
  have hk : k < d := by omega
  let kf : Fin d := ⟨k, hk⟩
  have hB_lt : st.B < 2 ^ 58 := hsv0.2.2.2.1
  have hsh : (st.ps kf).shift < 64 := hsv0.2.2.2.2.1 kf
  have hp1m := dslice_p1Meta hslice
  have hpc10' : st0.pc = pcAt (base + 10 + 0) := hpc10
  have hmeta_idx : 4 + k < stateWords d := by unfold stateWords; omega
  obtain ⟨t1, rt1, hpct1, hmt1, hx7_1, hrt1⟩ :=
    step_ld_buf_ex (regions := regions) (fetch_of_slice hp1m (k := 0) (by decide) hpc10') hpc10'
      hStBuf hmeta_idx (by rw [hx16_0, sext12_zero, BitVec.add_zero]; dsimp only [metaAddr]; congr 1; omega) (by decide)
  obtain ⟨t2, rt2, hpct2, hmt2, hx28_2, hrt2⟩ :=
    step_srli_ex (regions := regions) (fetch_of_slice hp1m (k := 1) (by decide) hpct1) hpct1 (by decide)
  obtain ⟨t3, rt3, hpct3, hmt3, hx29_3, hrt3⟩ :=
    step_andi_ex (regions := regions) (fetch_of_slice hp1m (k := 2) (by decide) hpct2) hpct2 (by decide)
  have hmt3_all : t3.mem = st0.mem := hmt3.trans (hmt2.trans hmt1)
  have hmo3 : MemOnlyIn s t3 wOutPtr (wOutPtr + 8 * d) := hmo0.trans (MemOnlyIn.of_mem_eq hmt3_all _ _)
  have hmeta_val : rdW st0 (statePtr + 8 * (4 + k)) = packCoordParam (st.ps kf) := by
    have heq : statePtr + 8 * (4 + k) = metaAddr statePtr k := by dsimp only [metaAddr]; omega
    rw [heq]; exact hsv0.2.2.2.2.2.2.2.2.2.2.1 kf
  have hx28_3 : t3.getReg .x28 = BitVec.ofNat 64 (st.ps kf).shift := by
    rw [hrt3 .x28 (by decide), hx28_2, hx7_1, hmeta_val]; exact packCoordParam_srli2 hsh
  have hx29_3' : t3.getReg .x29 = match (st.ps kf).mode with | .unary => 0#64 | .shifted3 => 1#64 := by
    rw [hx29_3, hrt2 .x7 (by decide), hx7_1, hmeta_val]; exact packCoordParam_andi1 hsh
  have hkeep3 : ∀ reg, reg ≠ .x7 → reg ≠ .x28 → reg ≠ .x29 → t3.getReg reg = st0.getReg reg :=
    fun reg h7 h28 h29 => (hrt3 reg h29).trans ((hrt2 reg h28).trans (hrt1 reg h7))
  have rt3_all : GuardedRuns regions image st0 t3 3 3 := (rt1.thenDo rt2).thenDo rt3
  have hbits3 : memBits t3 packedPtr st.B = unpackBits p :=
    (memBits_congr fun i _ => by unfold rdW MachineState.getMem; rw [hmt3_all]).trans hbits0
  have hrc := readCoord2M_spec (dslice_readCoord hslice) (by decide) hPackBuf hB_lt hsh hpos
    (by simpa only [Nat.add_assoc] using hpct3)
    ((hkeep3 .x12 (by decide) (by decide) (by decide)).trans hx12_0)
    ((hkeep3 .x13 (by decide) (by decide) (by decide)).trans hx13_0)
    ((hkeep3 .x14 (by decide) (by decide) (by decide)).trans hx14_0) hx28_3 hx29_3'
  rw [hbits3] at hrc
  cases hdec0 : decodeCoord2M (st.ps kf) ((unpackBits p).drop pos) with
  | none =>
    rw [hdec0] at hrc; dsimp only at hrc ⊢
    obtain ⟨t4, rt4, hpc120, hm4, hpres4⟩ := hrc
    have hp2f := dslice_p2Footer hslice
    have hpc120' : t4.pc = pcAt (base + 114 + 6) := hpc120
    obtain ⟨t5, rt5, hpc121, hm5, hx10_5, hrt5⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hp2f (k := 6) (by decide) hpc120') hpc120' (by decide)
    have hsaved4 : ∀ reg, IsBabaiSaved reg → t4.getReg reg = s.getReg reg := fun reg hreg => by
      have hp : ReadCoordPreserved reg := by
        unfold IsBabaiSaved at hreg; unfold ReadCoordPreserved
        rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact (hpres4 reg hp).trans ((hkeep3 reg hp.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1).trans (hsaved_0 reg hreg))
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hp2f (k := 7) (by decide) hpc121)
        hpc121 ((hrt5 .x1 (by decide)).trans ((hsaved4 .x1 (by decide)).trans hra)) hret
    refine ⟨sf, (((GuardedRunsLe.of_exact rt3_all).thenDo rt4).thenDo (GuardedRunsLe.of_exact (rt5.thenDo rf))).mono
        (by omega) (by omega),
      hpcf, by rw [hrf .x10, hx10_5, sext12_zero],
      hmo3.trans (MemOnlyIn.of_mem_eq (hmf.trans (hm5.trans hm4)) _ _), fun reg hreg => ?_⟩
    have hne10 : reg ≠ .x10 := by
      unfold IsBabaiSaved at hreg
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hrf reg).trans ((hrt5 reg hne10).trans (hsaved4 reg hreg))
  | some ur =>
    rcases ur with ⟨u, bs1⟩
    rw [hdec0] at hrc; dsimp only at hrc ⊢
    obtain ⟨pos1, hpos1_lo, hpos1_hi, rfl, t4, rt4, hpc71, hm4, hx10_4, hx13_4, hpres4⟩ := hrc
    obtain ⟨t5, rt5, hpc75, hm5, hx10_5, hpres5⟩ :=
      unzigzag_spec (dslice_unzigzag hslice) (by simpa only [Nat.add_assoc] using hpc71)
    have hp1f := dslice_p1Footer hslice
    have hpc75' : t5.pc = pcAt (base + 75 + 0) := by simpa only [Nat.add_assoc] using hpc75
    have hkeep45 : ∀ reg, ReadCoordPreserved reg → t5.getReg reg = st0.getReg reg := fun reg hreg =>
      (hpres5 reg hreg.1 hreg.2.1 hreg.2.2.2.1).trans ((hpres4 reg hreg).trans
        (hkeep3 reg hreg.2.2.1 hreg.2.2.2.2.2.1 hreg.2.2.2.2.2.2.1))
    have hx11_5 : t5.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * k) := (hkeep45 .x11 (by decide)).trans hx11_0
    have hx16_5 : t5.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr k) := (hkeep45 .x16 (by decide)).trans hx16_0
    obtain ⟨t6, rt6, hpc76, hwr6, hoth6, hrt6⟩ :=
      step_sd_buf_ex (regions := regions) (fetch_of_slice hp1f (k := 0) (by decide) hpc75')
        hpc75' hWBuf hk (by rw [hx11_5, sext12_zero, BitVec.add_zero])
    obtain ⟨t7, rt7, hpc77, hm7, hx11_7, hrt7⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hp1f (k := 1) (by decide) hpc76)
        hpc76 (by decide) ((hrt6 .x11).trans hx11_5) (by decide)
    obtain ⟨t8, rt8, hpc78, hm8, hx16_8, hrt8⟩ :=
      step_addi_nat_ex (regions := regions) (fetch_of_slice hp1f (k := 2) (by decide) hpc77)
        hpc77 (by decide) ((hrt7 .x16 (by decide)).trans ((hrt6 .x16).trans hx16_5)) (by decide)
    have hmem5 : t5.mem = st0.mem := hm5.trans (hm4.trans hmt3_all)
    have hmem8 : t8.mem = t6.mem := hm8.trans hm7
    have hx11_8 : t8.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * (d - r)) := by
      rw [hrt8 .x11 (by decide), hx11_7]; congr 1; dsimp only [k]; omega
    have hx15_8 : t8.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) :=
      (hrt8 .x15 (by decide)).trans ((hrt7 .x15 (by decide)).trans ((hrt6 .x15).trans
        ((hkeep45 .x15 (by decide)).trans hx15_0)))
    have hx16_8' : t8.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (d - r)) := by
      rw [hx16_8]; dsimp only [metaAddr]; congr 1; omega
    have hpc78' : t8.pc = pcAt (base + 78) := by simpa only [Nat.add_assoc] using hpc78
    have hbranch : ∃ t9 : State, GuardedRuns regions image t8 t9 1 1 ∧
        t9.pc = pcAt (base + if 0 < r then 10 else 79) ∧ t9.mem = t8.mem ∧
        (∀ reg, t9.getReg reg = t8.getReg reg) := by
      by_cases hr0 : 0 < r
      · have hne : t8.getReg .x11 ≠ t8.getReg .x15 := by
          rw [hx11_8, hx15_8]; intro h
          have := congrArg BitVec.toNat h
          rw [bv64_toNat_eq (by omega), bv64_toNat_eq hwEnd_lt] at this; omega
        obtain ⟨t9, rt9, hpc9, hm9, hrt9⟩ :=
          step_bne_taken_ex (regions := regions) (fetch_of_slice hp1f (k := 3) (by decide) hpc78)
            hpc78' hne (pcAt_add_signExtend13_rel (base := base) (fromIdx := 78) (toIdx := 10) (by omega) (by omega))
        exact ⟨t9, rt9, by simp only [hr0, ↓reduceIte]; exact hpc9, hm9, hrt9⟩
      · have heq : t8.getReg .x11 = t8.getReg .x15 := by rw [hx11_8, hx15_8, show d - r = d by omega]
        obtain ⟨t9, rt9, hpc9, hm9, hrt9⟩ :=
          step_bne_nt_ex (regions := regions) (fetch_of_slice hp1f (k := 3) (by decide) hpc78) hpc78' heq
        exact ⟨t9, rt9, by simp only [hr0, ↓reduceIte]; exact hpc9, hm9, hrt9⟩
    obtain ⟨t9, rt9, hpc9, hm9, hrt9⟩ := hbranch
    have hmo8 : MemOnlyIn s t8 wOutPtr (wOutPtr + 8 * d) := by
      refine hmo0.trans ?_; intro a ha hdisj
      have h1 : rdW t8 a = rdW t6 a := by unfold rdW MachineState.getMem; rw [hmem8]
      have h2 : rdW t5 a = rdW st0 a := by unfold rdW MachineState.getMem; rw [hmem5]
      rw [h1, hoth6 a ha (by omega), h2]
    have r_tail : GuardedRuns regions image t4 t9 8 8 := (((rt5.thenDo rt6).thenDo rt7).thenDo rt8).thenDo rt9
    have hkeep69 : ∀ reg, reg ≠ .x11 → reg ≠ .x16 → t9.getReg reg = t5.getReg reg :=
      fun reg h11 h16 => (hrt9 reg).trans ((hrt8 reg h16).trans ((hrt7 reg h11).trans (hrt6 reg)))
    have hkf_sh : (st.ps ⟨d - (r + 1), by omega⟩).shift = (st.ps kf).shift := rfl
    refine ⟨pos1, hpos1_lo, hpos1_hi, rfl, t9,
      (((GuardedRunsLe.of_exact rt3_all).thenDo rt4).thenDo (GuardedRunsLe.of_exact r_tail)).mono
        (by rw [hkf_sh]; omega) (by rw [hkf_sh]; omega),
      hpc9, hmo8.trans (MemOnlyIn.of_mem_eq hm9 _ _),
      by have h1 : rdW t9 (wOutPtr + 8 * k) = rdW t6 (wOutPtr + 8 * k) := by
           unfold rdW MachineState.getMem; rw [hm9, hmem8]
         rw [h1, hwr6, hx10_5, hx10_4],
      fun j hj => by
        have h1 : rdW t9 (wOutPtr + 8 * j.val) = rdW t6 (wOutPtr + 8 * j.val) := by
          unfold rdW MachineState.getMem; rw [hm9, hmem8]
        have h2 : rdW t5 (wOutPtr + 8 * j.val) = rdW st0 (wOutPtr + 8 * j.val) := by
          unfold rdW MachineState.getMem; rw [hmem5]
        rw [h1, hoth6 (wOutPtr + 8 * j.val) (by have := j.isLt; omega) (by omega), h2],
      (hrt9 .x11).trans hx11_8,
      (hkeep69 .x12 (by decide) (by decide)).trans ((hkeep45 .x12 (by decide)).trans hx12_0),
      (hkeep69 .x13 (by decide) (by decide)).trans ((hpres5 .x13 (by decide) (by decide) (by decide)).trans hx13_4),
      (hkeep69 .x14 (by decide) (by decide)).trans ((hkeep45 .x14 (by decide)).trans hx14_0),
      (hrt9 .x15).trans hx15_8, (hrt9 .x16).trans hx16_8',
      (hkeep69 .x17 (by decide) (by decide)).trans ((hkeep45 .x17 (by decide)).trans hx17_0),
      fun reg hreg => ?_⟩
    have hp : ReadCoordPreserved reg ∧ reg ≠ .x11 ∧ reg ≠ .x16 := by
      unfold IsBabaiSaved at hreg; unfold ReadCoordPreserved
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        decide
    exact (hkeep69 reg hp.2.1 hp.2.2).trans ((hkeep45 reg hp.1).trans (hsaved_0 reg hreg))

/-- Pass 1 downward induction over remaining coordinates `rem = d` down to `0`. -/
private theorem decode_pass1_loop {regions : MemoryRegions} {image : Image}
    {base ret statePtr packedPtr wOutPtr d : Nat} {st : Babai2MParams d} {p : st.PackedVec} {s : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hPackBuf : BufOk regions image packedPtr (wordsPerVec st.B) false)
    (hWBuf : BufOk regions image wOutPtr d true)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hFrameSt : ∀ {st1 : State}, MemOnlyIn s st1 wOutPtr (wOutPtr + 8 * d) → StateValid st1 statePtr st)
    (hFrameBits : ∀ {st1 : State}, MemOnlyIn s st1 wOutPtr (wOutPtr + 8 * d) →
      memBits st1 packedPtr st.B = unpackBits p)
    (hra : s.getReg .x1 = pcAt ret)
    (rem : Nat) (hrem : rem ≤ d) (pos : Nat) (st0 : State)
    (hpos : pos ≤ st.B)
    (hpc_0 : st0.pc = pcAt (base + if 0 < rem then 10 else 79))
    (hmo_0 : MemOnlyIn s st0 wOutPtr (wOutPtr + 8 * d))
    (hx11_0 : st0.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * (d - rem)))
    (hx12_0 : st0.getReg .x12 = BitVec.ofNat 64 packedPtr)
    (hx13_0 : st0.getReg .x13 = BitVec.ofNat 64 pos)
    (hx14_0 : st0.getReg .x14 = BitVec.ofNat 64 st.B)
    (hx15_0 : st0.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d))
    (hx16_0 : st0.getReg .x16 = BitVec.ofNat 64 (metaAddr statePtr (d - rem)))
    (hx17_0 : st0.getReg .x17 = BitVec.ofNat 64 statePtr)
    (hsaved_0 : ∀ r, IsBabaiSaved r → st0.getReg r = s.getReg r) :
    match decodeVec2MSuffix st.ps rem ((unpackBits p).drop pos) with
    | none =>
      ∃ sf : State,
        GuardedRunsLe regions image st0 sf
          (44 * rem + 10 * (st.B - pos) + 4) (44 * rem + 10 * (st.B - pos) + 4) ∧
        sf.pc = pcAt ret ∧ sf.getReg .x10 = 0#64 ∧
        MemOnlyIn s sf wOutPtr (wOutPtr + 8 * d) ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r)
    | some (qTail, rest) =>
      (∀ j : Fin d, d - rem ≤ j.val → -(2 ^ 63 : Int) ≤ qTail j ∧ qTail j < 2 ^ 63) →
      ∃ pos' : Nat,
        pos + (∑ i ∈ Finset.range rem,
          if h : d - rem + i < d then (st.ps ⟨d - rem + i, h⟩).shift else 0) ≤ pos' ∧
        pos' ≤ st.B ∧ rest = (unpackBits p).drop pos' ∧
      ∃ sf : State,
        GuardedRunsLe regions image st0 sf
          (44 * rem + 10 * (pos' - pos - ∑ i ∈ Finset.range rem,
            if h : d - rem + i < d then (st.ps ⟨d - rem + i, h⟩).shift else 0))
          (44 * rem + 10 * (pos' - pos - ∑ i ∈ Finset.range rem,
            if h : d - rem + i < d then (st.ps ⟨d - rem + i, h⟩).shift else 0)) ∧
        sf.pc = pcAt (base + 79) ∧
        MemOnlyIn s sf wOutPtr (wOutPtr + 8 * d) ∧
        (∀ j : Fin d, j.val < d - rem → rdW sf (wOutPtr + 8 * j.val) = rdW st0 (wOutPtr + 8 * j.val)) ∧
        (∀ j : Fin d, d - rem ≤ j.val → (rdW sf (wOutPtr + 8 * j.val)).toInt = qTail j) ∧
        sf.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
        sf.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
        sf.getReg .x16 = BitVec.ofNat 64 (mBase statePtr d) ∧
        sf.getReg .x17 = BitVec.ofNat 64 statePtr ∧
        (∀ r, IsBabaiSaved r → sf.getReg r = s.getReg r) := by
  induction rem generalizing pos st0 with
  | zero =>
    simp only [decodeVec2MSuffix, Nat.sub_zero]
    intro _
    refine ⟨pos, by simp only [Finset.sum_range_zero, Nat.add_zero, le_rfl], hpos, rfl, st0,
      (GuardedRunsLe.zero regions image st0).mono (by omega) (by omega),
      by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpc_0, hmo_0,
      fun _ _ => rfl, fun j hj => absurd hj (by have := j.isLt; omega),
      hx11_0, hx15_0, by rw [Nat.sub_zero] at hx16_0; exact hx16_0, hx17_0, hsaved_0⟩
  | succ r ihr =>
    set k := d - (r + 1)
    have hk_raw : d - (r + 1) < d := by omega
    let kf : Fin d := ⟨k, hk_raw⟩
    have hstep := decode_pass1_step hslice hret hStBuf hPackBuf hWBuf hwEnd_lt hrem hpos
      (hFrameSt hmo_0) (hFrameBits hmo_0) hra
      (by simpa only [Nat.zero_lt_succ, ↓reduceIte] using hpc_0)
      hmo_0 hx11_0 hx12_0 hx13_0 hx14_0 hx15_0 hx16_0 hx17_0 hsaved_0
    dsimp only at hstep
    unfold decodeVec2MSuffix
    simp only [hk_raw, ↓reduceDIte]
    have hkf_eq : (⟨d - (r + 1), hk_raw⟩ : Fin d) = kf := rfl
    rw [hkf_eq]
    rw [show (⟨d - (r + 1), by omega⟩ : Fin d) = kf from rfl] at hstep
    cases hdec0 : decodeCoord2M (st.ps kf) ((unpackBits p).drop pos) with
    | none =>
      rw [hdec0] at hstep; dsimp only at hstep ⊢
      obtain ⟨sf, rf, hpcf, hx10f, hmof, hsavedf⟩ := hstep
      exact ⟨sf, rf.mono (by omega) (by omega), hpcf, hx10f, hmof, hsavedf⟩
    | some ur =>
      rcases ur with ⟨u, bs1⟩
      rw [hdec0] at hstep; dsimp only at hstep ⊢
      obtain ⟨pos1, hpos1_lo, hpos1_hi, rfl, t9, r_one, hpc9, hmo9, hqk_9, hkeep_9,
              hx11_9, hx12_9, hx13_9, hx14_9, hx15_9, hx16_9, hx17_9, hsaved9⟩ := hstep
      have hrec := ihr (Nat.le_of_succ_le hrem) pos1 t9 hpos1_hi hpc9 hmo9
        hx11_9 hx12_9 hx13_9 hx14_9 hx15_9 hx16_9 hx17_9 hsaved9
      cases htail : decodeVec2MSuffix st.ps r ((unpackBits p).drop pos1) with
      | none =>
        rw [htail] at hrec; dsimp only at hrec ⊢
        obtain ⟨sf, rf, hpcf, hx10f, hmof, hsavedf⟩ := hrec
        exact ⟨sf, (r_one.thenDo rf).mono (by omega) (by omega), hpcf, hx10f, hmof, hsavedf⟩
      | some qr =>
        rcases qr with ⟨qTail, rest⟩
        rw [htail] at hrec; dsimp only at hrec ⊢
        intro hq_bounds
        have hkf_val : kf.val = d - (r + 1) := rfl
        have hq_tail_bounds : ∀ j : Fin d, d - r ≤ j.val → -(2 ^ 63 : Int) ≤ qTail j ∧ qTail j < 2 ^ 63 := by
          intro j hj
          have hne : j ≠ kf := fun h => by subst h; omega
          have hb := hq_bounds j (by omega)
          rwa [Function.update_of_ne hne] at hb
        obtain ⟨pos', hpos'_lo, hpos'_hi, hrest, sf, rf, hpcf, hmof, hkeep_lo, hq_hi,
                hx11f, hx15f, hx16f, hx17f, hsavedf⟩ := hrec hq_tail_bounds
        have hshift_split : (∑ i ∈ Finset.range (r + 1),
            if h : d - (r + 1) + i < d then (st.ps ⟨d - (r + 1) + i, h⟩).shift else 0) =
            (st.ps kf).shift + ∑ i ∈ Finset.range r,
              if h : d - r + i < d then (st.ps ⟨d - r + i, h⟩).shift else 0 := by
          rw [Finset.sum_range_succ']
          simp only [Nat.add_zero, hk_raw, ↓reduceDIte]
          rw [Nat.add_comm]; congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          have heq : d - (r + 1) + (i + 1) = d - r + i := by omega
          split_ifs with h1 h2
          · congr 2; exact Fin.ext heq
          · omega
          · omega
          · rfl
        have hu_lt : u < 2 ^ 64 := by
          have hb := hq_bounds kf (le_refl k)
          rw [Function.update_self] at hb
          unfold unzigzag at hb; split_ifs at hb <;> omega
        refine ⟨pos', by rw [hshift_split]; omega, hpos'_hi, hrest, sf,
          (r_one.thenDo rf).mono (by rw [hshift_split]; omega) (by rw [hshift_split]; omega),
          hpcf, hmof,
          fun j hj => (hkeep_lo j (by omega)).trans (hkeep_9 j hj),
          fun j hj => by
            by_cases hjk : j.val = k
            · have hjf : j = kf := Fin.ext hjk
              subst hjf; rw [Function.update_self, hkeep_lo kf (by omega), hqk_9, bv64_toNat_eq hu_lt]
            · have hne : j ≠ kf := fun h => hjk (congrArg Fin.val h)
              rw [Function.update_of_ne hne]; exact hq_hi j (by omega),
          hx11f, hx15f, hx16f, hx17f, hsavedf⟩

/-- **Master RV64IM `babaiDecodeCode` Specification:**
For any relocatable `SliceAt image base babaiDecodeCode`, valid `BabaiState` in memory
(`StateValid s statePtr st`), `PackedMemEq s packedPtr st.B p`, disjoint write buffer `wOutPtr`,
and assuming that whenever `st.decodeFast p = some w` then `Tier1Safe st w`:
- Terminates cleanly at `pcAt ret` in `≤ decodeCycles d st.B` steps & cycles!
- Preserves ALL `IsBabaiSaved` registers (`ra`, `sp`, `gp`, `tp`, `s0..s11`)!
- Writes ONLY inside `[wOutPtr, wOutPtr + 8 * d)` (`MemOnlyIn`, ZERO scratch/stack)!
- **Exact bit-for-bit agreement with `Compressor.Babai.decodePacked2MFast`:**
  - If `st.decodeFast p = some w`: returns `a0 = 1#64` and `readIntVec s' wOutPtr d = w`
    (with sharper cycle bound `decodeCyclesTight d st.B (∑ k, (st.ps k).shift)`!).
  - If `st.decodeFast p = none`: returns `a0 = 0#64`! -/
theorem babaiDecode_spec {regions : MemoryRegions} {image : Image}
    {base ret statePtr packedPtr wOutPtr d : Nat} {st : Babai2MParams d} {p : st.PackedVec} {s : State}
    (hslice : SliceAt image base babaiDecodeCode)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hStBuf : BufOk regions image statePtr (stateWords d) false)
    (hPackBuf : BufOk regions image packedPtr (wordsPerVec st.B) false)
    (hWBuf : BufOk regions image wOutPtr d true)
    (hwEnd_lt : wOutPtr + 8 * d < 2 ^ 64)
    (hDisjSt : wOutPtr + 8 * d ≤ statePtr ∨ statePtr + stateBytes d ≤ wOutPtr)
    (hDisjPack : wOutPtr + 8 * d ≤ packedPtr ∨ packedPtr + 8 * wordsPerVec st.B ≤ wOutPtr)
    (hsv : StateValid s statePtr st)
    (hpack : PackedMemEq s packedPtr st.B p)
    (hsafe_dec : ∀ w, st.decodeFast p = some w → Tier1Safe st w)
    (hpc : s.pc = pcAt base)
    (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 statePtr)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 packedPtr)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 wOutPtr) :
    ∃ s' : State,
      GuardedRunsLe regions image s s' (decodeCycles d st.B) (decodeCycles d st.B) ∧
      s'.pc = pcAt ret ∧
      MemOnlyIn s s' wOutPtr (wOutPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → s'.getReg r = s.getReg r) ∧
      (match st.decodeFast p with
       | none => s'.getReg .x10 = 0#64
       | some w =>
         s'.getReg .x10 = 1#64 ∧
         readIntVec s' wOutPtr d = w ∧
         GuardedRunsLe regions image s s'
           (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
           (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))) := by
  have hd_pos : 0 < d := hsv.1
  have hP63 : st.P = 63 := hsv.2.2.1
  have hFrameSt : ∀ {st1 : State}, MemOnlyIn s st1 wOutPtr (wOutPtr + 8 * d) →
      StateValid st1 statePtr st := fun hmo =>
    hsv.of_mem_eq fun i hi =>
      hmo (statePtr + 8 * i) (by have := hStBuf.lt_pow64; omega) (by unfold stateBytes at hDisjSt; omega)
  have hFrameBits : ∀ {st1 : State}, MemOnlyIn s st1 wOutPtr (wOutPtr + 8 * d) →
      memBits st1 packedPtr st.B = unpackBits p := fun hmo =>
    (memBits_congr fun i hi =>
      hmo (packedPtr + 8 * i) (by have := hPackBuf.lt_pow64; omega) (by omega)).trans
      (memBits_eq_unpackBits hpack)
  -- Step 1: Prologue (10 cycles)
  obtain ⟨s0, r0, hpc0, hm0, hx11_0, hx12_0, hx13_0, hx14_0, hx15_0, hx16_0, hx17_0, hsaved0⟩ :=
    decode_prologue_spec hslice hStBuf hsv hpc hx10 hx11 hx12
  -- Step 2: Pass 1 from `rem = d, pos = 0`
  have hp1 := decode_pass1_loop hslice hret hStBuf hPackBuf hWBuf hwEnd_lt hFrameSt hFrameBits hra
    d le_rfl 0 s0 (Nat.zero_le _)
    (by simp only [hd_pos, ↓reduceIte]; exact hpc0) (MemOnlyIn.of_mem_eq hm0 _ _)
    (by rw [hx11_0, Nat.sub_self, Nat.mul_zero, Nat.add_zero]) hx12_0 hx13_0 hx14_0 hx15_0
    (by rw [hx16_0, Nat.sub_self]) hx17_0 hsaved0
  rw [List.drop_zero, decodeVec2MSuffix_eq_full] at hp1
  unfold Babai2MParams.decodeFast decodePacked2MFast
  dsimp only; rw [hP63]
  cases hdec : decodeVec2M st.ps (unpackBits p) with
  | none =>
    rw [hdec] at hp1; dsimp only at hp1 ⊢
    obtain ⟨sf, rf, hpcf, hx10f, hmof, hsavedf⟩ := hp1
    exact ⟨sf, ((GuardedRunsLe.of_exact r0).thenDo rf).mono
        (by unfold decodeCycles; omega) (by unfold decodeCycles; omega),
      hpcf, hmof, hsavedf, hx10f⟩
  | some qr =>
    rcases qr with ⟨q, rest⟩
    rw [hdec] at hp1; dsimp only at hp1 ⊢
    set w := babaiDecodeWOff st.M 63 (fun i => (st.ps i).offset 63) q
    have hdec_some : st.decodeFast p = some w := by
      unfold Babai2MParams.decodeFast decodePacked2MFast; dsimp only; rw [hP63, hdec]
    have hsafe := hsafe_dec w hdec_some
    have hq_eq : babaiEncodeQOff st.M 63 (fun i => (st.ps i).offset 63) w = q :=
      babaiEncodeQOff_babaiDecodeWOff st.M 63 _ q
    have hq_bounds : ∀ j : Fin d, d - d ≤ j.val → -(2 ^ 63 : Int) ≤ q j ∧ q j < 2 ^ 63 := by
      intro j _; rw [← hq_eq]; exact hsafe.2.2 j
    obtain ⟨pos', _, hpos'_hi, _, s1, r1, hpc79, hmo1, _, hq_mem1, hx11_1, hx15_1, hx16_1, hx17_1, hsaved1⟩ :=
      hp1 hq_bounds
    -- Step 3: Transition [79..87] (9 steps, 10 cycles)
    obtain ⟨s2, r2, hpc88, hm2, hx11_2, hx12_2, hx13_2, hx14_2, hx15_2, hsaved2⟩ :=
      decode_transition_spec hslice hStBuf hwEnd_lt (hFrameSt hmo1) hpc79 hx15_1 hx16_1 hx17_1
    have hmo2 : MemOnlyIn s s2 wOutPtr (wOutPtr + 8 * d) := hmo1.trans (MemOnlyIn.of_mem_eq hm2 _ _)
    -- Step 4: Pass 2 downward loop `rem = d` down to `0`
    let Inv2 : Nat → State → Prop := fun rem st2 =>
      st2.pc = pcAt (base + if 0 < rem then 88 else 118) ∧
      MemOnlyIn s st2 wOutPtr (wOutPtr + 8 * d) ∧
      (∀ j : Fin d, j.val < rem → (rdW st2 (wOutPtr + 8 * j.val)).toInt = q j) ∧
      (∀ j : Fin d, rem ≤ j.val → (rdW st2 (wOutPtr + 8 * j.val)).toInt = w j) ∧
      st2.getReg .x11 = BitVec.ofNat 64 (wOutPtr + 8 * rem) ∧
      st2.getReg .x12 = BitVec.ofNat 64 wOutPtr ∧
      st2.getReg .x13 = BitVec.ofNat 64 (metaAddr statePtr rem) ∧
      st2.getReg .x14 = BitVec.ofNat 64 (mBase statePtr d + 8 * rowOff d rem) ∧
      st2.getReg .x15 = BitVec.ofNat 64 (wOutPtr + 8 * d) ∧
      (∀ r, IsBabaiSaved r → st2.getReg r = s.getReg r)
    have hInv2_start : Inv2 d s2 :=
      ⟨by simp only [hd_pos, ↓reduceIte]; exact hpc88, hmo2,
        fun j _ => by
          have : rdW s2 (wOutPtr + 8 * j.val) = rdW s1 (wOutPtr + 8 * j.val) := by
            unfold rdW MachineState.getMem; rw [hm2]
          rw [this]; exact hq_mem1 j (by omega),
        fun j hj => absurd hj (by have := j.isLt; omega),
        hx11_2.trans hx11_1, hx12_2, hx13_2, by rw [hx14_2, rowOff_self], hx15_2,
        fun r hr => (hsaved2 r hr).trans (hsaved1 r hr)⟩
    have hloop2 : ∀ (rem : Nat) (st2 : State), rem ≤ d → Inv2 rem st2 →
        ∃ sm, GuardedRunsLe regions image st2 sm
            (∑ k ∈ Finset.range rem, (11 * (d - 1 - k) + 19))
            (∑ k ∈ Finset.range rem, (13 * (d - 1 - k) + 19)) ∧ Inv2 0 sm := by
      intro rem
      induction rem with
      | zero =>
        intro st2 _ hI
        rw [Finset.sum_range_zero, Finset.sum_range_zero]
        exact ⟨st2, GuardedRunsLe.zero regions image st2, hI⟩
      | succ k ihk =>
        intro st2 hrem ⟨hpck, hmok, hqk, hwk, hx11k, hx12k, hx13k, hx14k, hx15k, hsavedk⟩
        have hpc88k : st2.pc = pcAt (base + 88) := by simpa only [Nat.zero_lt_succ, ↓reduceIte] using hpck
        obtain ⟨s3, r3, hpc3, hmo3, hq3, hw3, hx11_3, hx12_3, hx13_3, hx14_3, hx15_3, hsaved3⟩ :=
          decode_pass2_step hslice hStBuf hWBuf hwEnd_lt (hFrameSt hmok) hsafe rfl hrem
            (fun j hj => hqk j (by omega)) (fun j hj => hwk j (by omega))
            hpc88k hx11k hx12k hx13k hx14k hx15k
        obtain ⟨sm, rm, hInvm⟩ := ihk s3 (Nat.le_of_succ_le hrem)
          ⟨hpc3, hmok.trans hmo3, hq3, hw3, hx11_3, hx12_3, hx13_3, hx14_3, hx15_3,
            fun r hr => (hsaved3 r hr).trans (hsavedk r hr)⟩
        refine ⟨sm, ((GuardedRunsLe.of_exact r3).thenDo rm).mono ?_ ?_, hInvm⟩ <;>
          (rw [Finset.sum_range_succ]; omega)
    obtain ⟨s3, r3, hpc3, hmo3, _, hw_mem3, _, _, _, _, _, hsaved3⟩ := hloop2 d s2 le_rfl hInv2_start
    -- Step 5: Success epilogue [118..119] (2 cycles)
    have hp2f := dslice_p2Footer hslice
    have hpc118 : s3.pc = pcAt (base + 114 + 4) := by simpa only [Nat.lt_irrefl, ↓reduceIte] using hpc3
    obtain ⟨s4, r4, hpc119, hm4, hx10_4, hr4⟩ :=
      step_li12_ex (regions := regions) (fetch_of_slice hp2f (k := 4) (by decide) hpc118) hpc118 (by decide)
    obtain ⟨sf, rf, hpcf, hmf, hrf⟩ :=
      step_ret_ex (regions := regions) (fetch_of_slice hp2f (k := 5) (by decide) hpc119)
        hpc119 ((hr4 .x1 (by decide)).trans ((hsaved3 .x1 (by decide)).trans hra)) hret
    have hsum_p2_st : ∑ k ∈ Finset.range d, (11 * (d - 1 - k) + 19) = 11 * triWords d + 19 * d := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rev_range, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_comm d 19]
    have hsum_p2_cy : ∑ k ∈ Finset.range d, (13 * (d - 1 - k) + 19) = 13 * triWords d + 19 * d := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_rev_range, Finset.sum_const,
          Finset.card_range, smul_eq_mul, mul_comm d 19]
    have hsum_shifts : (∑ i ∈ Finset.range d,
        if h : d - d + i < d then (st.ps ⟨d - d + i, h⟩).shift else 0) =
        ∑ k : Fin d, (st.ps k).shift := by
      refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro i1 _ i2 _ heq; exact congrArg Fin.val heq
      · intro k _; exact ⟨k.val, Finset.mem_range.mpr k.isLt, Fin.ext rfl⟩
      · intro i hi
        have hi' : i < d := Finset.mem_range.mp hi
        simp only [Nat.sub_self, Nat.zero_add, hi', ↓reduceDIte]
    have hrun_tight : GuardedRunsLe regions image s sf
        (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift))
        (decodeCyclesTight d st.B (∑ k : Fin d, (st.ps k).shift)) := by
      refine (((((GuardedRunsLe.of_exact r0).thenDo r1).thenDo (GuardedRunsLe.of_exact r2)).thenDo r3).thenDo
        (GuardedRunsLe.of_exact (r4.thenDo rf))).mono ?_ ?_
      · rw [hsum_p2_st, hsum_shifts]; unfold decodeCyclesTight; omega
      · rw [hsum_p2_cy, hsum_shifts]; unfold decodeCyclesTight; omega
    have hrun_univ : GuardedRunsLe regions image s sf (decodeCycles d st.B) (decodeCycles d st.B) :=
      hrun_tight.mono (by unfold decodeCycles decodeCyclesTight; omega)
        (by unfold decodeCycles decodeCyclesTight; omega)
    refine ⟨sf, hrun_univ, hpcf, hmo3.trans (MemOnlyIn.of_mem_eq (hmf.trans hm4) _ _),
      fun r hr => ?_, by rw [hrf .x10, hx10_4, sext12_one], ?_, hrun_tight⟩
    · have hne10 : r ≠ .x10 := by
        unfold IsBabaiSaved at hr
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          decide
      exact (hrf r).trans ((hr4 r hne10).trans (hsaved3 r hr))
    · funext j; unfold readIntVec
      have : rdW sf (wOutPtr + 8 * j.val) = rdW s3 (wOutPtr + 8 * j.val) := by
        unfold rdW MachineState.getMem; rw [hmf, hm4]
      rw [this]; exact hw_mem3 j (Nat.zero_le _)

end Compressor.Babai
