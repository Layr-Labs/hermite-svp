import Submission.Compressor.Common.StepLib
import Submission.Compressor.Adapters.JalrWrap
import Submission.Compressor.Adapters.EuclidMath

/-!
# Shared Descriptor, Memory Layout, Prologue & Epilogue for Primal/Dual Euclid

Zero stack usage, 100% relocatable over abstract `(regions : MemoryRegions)` and
`(image : Image)` via `SliceAt`:
- `EuclidCfg` / `EuclidCfg.Valid`: universal dimensions `(n, a, k, L_B, L_z)` with
  `L_m = max L_B L_z`, `scratchWords = 29 + 4 * L_z + 4 * L_m`.
- `EuclidMem` / `EuclidMem.Ok` / `EuclidMem.DescMatches`: 10-word descriptor `desc[0..9]`,
  `b_ptr` (`n × n × L_B`), read-only `z_ptr` (`k × L_z`), `u_ptr` (`k × L_z`), and
  28-word scratch header + 7 disjoint sub-buffers (`absA`, `absB`, `quot`, `rem`,
  `tmpA`, `tmpB`, `prod`).
- `EuclidFrameOk`: invariant holding all 7 persistent callee-saved registers (`x8, x9, x18..x22`)
  plus saved `IsFullCalleeSaved` registers (`scratch[0..13]`) and header pointers (`scratch[14..22]`).
- `euclidPrologueCode` (48 instrs) & `euclidPrologue_spec`.
- `euclidEpilogueCode` (15 instrs) & `euclidEpilogue_spec` (restores ALL 14 `IsFullCalleeSaved`
  registers `sp + ra, s0..s11` and returns via `JALR x0, ra, 0` to any 4-byte-aligned `retPC`).
-/

namespace Compressor.Adapters

open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Compressor.Common Compressor.Dual

-- =====================================================================
-- Section 1: Configuration & Memory Layout (`EuclidCfg`, `EuclidMem`)
-- =====================================================================

/-- Problem dimensions and limb widths for decoupled row-basis Primal/Dual Euclid. -/
structure EuclidCfg where
  n   : Nat
  a   : Nat
  k   : Nat
  L_B : Nat
  L_z : Nat
  deriving Repr, DecidableEq

def EuclidCfg.L_m (c : EuclidCfg) : Nat := max c.L_B c.L_z
def EuclidCfg.rowWords (c : EuclidCfg) : Nat := c.n * c.L_B
def EuclidCfg.rowBytes (c : EuclidCfg) : Nat := 8 * c.n * c.L_B
def EuclidCfg.scratchWords (c : EuclidCfg) : Nat := 29 + 4 * c.L_z + 4 * c.L_m

/-- Parameter validity conditions preventing 64-bit address/length overflow. -/
structure EuclidCfg.Valid (c : EuclidCfg) : Prop where
  hn_pos  : 0 < c.n
  hk_pos  : 1 ≤ c.k
  hak     : c.a + c.k ≤ c.n
  hLB     : 0 < c.L_B
  hLz     : 0 < c.L_z
  hLm_lt  : c.L_m < 2 ^ 50
  hrow_lt : c.n * c.L_B < 2 ^ 50
  hz_lt   : c.k * c.L_z < 2 ^ 50
  hmat_lt : c.n * c.n * c.L_B < 2 ^ 50

theorem EuclidCfg.Valid.hLB_le_Lm {c : EuclidCfg} (_h : c.Valid) : c.L_B ≤ c.L_m :=
  Nat.le_max_left _ _

theorem EuclidCfg.Valid.hLz_le_Lm {c : EuclidCfg} (_h : c.Valid) : c.L_z ≤ c.L_m :=
  Nat.le_max_right _ _

theorem EuclidCfg.Valid.hLm_pos {c : EuclidCfg} (h : c.Valid) : 0 < c.L_m :=
  Nat.lt_of_lt_of_le h.hLB (Nat.le_max_left _ _)

theorem EuclidCfg.Valid.hLB_lt {c : EuclidCfg} (h : c.Valid) : c.L_B < 2 ^ 50 :=
  Nat.lt_of_le_of_lt (Nat.le_max_left _ _) h.hLm_lt

theorem EuclidCfg.Valid.hLz_lt {c : EuclidCfg} (h : c.Valid) : c.L_z < 2 ^ 50 :=
  Nat.lt_of_le_of_lt (Nat.le_max_right _ _) h.hLm_lt

theorem EuclidCfg.Valid.hn_lt {c : EuclidCfg} (h : c.Valid) : c.n < 2 ^ 50 := by
  have h1 : c.n * 1 ≤ c.n * c.L_B := Nat.mul_le_mul_left _ h.hLB
  have := h.hrow_lt; omega

theorem EuclidCfg.Valid.hk_lt {c : EuclidCfg} (h : c.Valid) : c.k < 2 ^ 50 := by
  have := h.hak; have := h.hn_lt; omega

theorem EuclidCfg.Valid.ha_lt {c : EuclidCfg} (h : c.Valid) : c.a < 2 ^ 50 := by
  have := h.hak; have := h.hn_lt; omega

/-- Base addresses of the 5 caller buffers for Primal/Dual Euclid. -/
structure EuclidMem where
  desc_ptr    : Nat
  b_ptr       : Nat
  z_ptr       : Nat
  u_ptr       : Nat
  scratch_ptr : Nat
  deriving Repr, DecidableEq

def EuclidMem.bBlockPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.b_ptr + c.a * c.rowBytes
def EuclidMem.bRowPtr (m : EuclidMem) (c : EuclidCfg) (r : Nat) : Nat := m.bBlockPtr c + r * c.rowBytes
def EuclidMem.bEntryPtr (m : EuclidMem) (c : EuclidCfg) (r col : Nat) : Nat :=
  m.b_ptr + 8 * (r * c.n + col) * c.L_B
def EuclidMem.uElemPtr (m : EuclidMem) (c : EuclidCfg) (r : Nat) : Nat := m.u_ptr + 8 * r * c.L_z
def EuclidMem.zElemPtr (m : EuclidMem) (c : EuclidCfg) (r : Nat) : Nat := m.z_ptr + 8 * r * c.L_z
def EuclidMem.absAPtr (m : EuclidMem) : Nat := m.scratch_ptr + 224
def EuclidMem.absBPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.scratch_ptr + 224 + 8 * c.L_z
def EuclidMem.quotPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.scratch_ptr + 224 + 16 * c.L_z
def EuclidMem.remPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.scratch_ptr + 224 + 24 * c.L_z
def EuclidMem.tmpAPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.scratch_ptr + 232 + 32 * c.L_z
def EuclidMem.tmpBPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.scratch_ptr + 232 + 32 * c.L_z + 8 * c.L_m
def EuclidMem.prodPtr (m : EuclidMem) (c : EuclidCfg) : Nat := m.scratch_ptr + 232 + 32 * c.L_z + 16 * c.L_m

/-- Exact full-subroutine modified address set: ONLY rows `[a, a+k)` of `B`, `u_ptr`, and `scratch_ptr`. -/
def EuclidMem.ModP (m : EuclidMem) (c : EuclidCfg) (addr : Nat) : Prop :=
  InRange addr (m.bBlockPtr c) (m.bBlockPtr c + c.k * c.rowBytes) ∨
  InRange addr m.u_ptr (m.u_ptr + 8 * c.k * c.L_z) ∨
  InRange addr m.scratch_ptr (m.scratch_ptr + 8 * c.scratchWords)

/-- Modified address set during the body (excludes `scratch[0..22]`, preserving saved regs & header ptrs!). -/
def EuclidMem.ModBody (m : EuclidMem) (c : EuclidCfg) (addr : Nat) : Prop :=
  InRange addr (m.bBlockPtr c) (m.bBlockPtr c + c.k * c.rowBytes) ∨
  InRange addr m.u_ptr (m.u_ptr + 8 * c.k * c.L_z) ∨
  InRange addr (m.scratch_ptr + 184) (m.scratch_ptr + 8 * c.scratchWords)

theorem EuclidMem.modBody_imp_modP {m : EuclidMem} {c : EuclidCfg} {addr : Nat}
    (h : m.ModBody c addr) : m.ModP c addr := by
  rcases h with h1 | h2 | ⟨hlo, hhi⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr ⟨by omega, hhi⟩)

/-- Memory-region permissions and pairwise buffer disjointness for Primal/Dual Euclid. -/
structure EuclidMem.Ok (regions : MemoryRegions) (image : Image)
    (c : EuclidCfg) (m : EuclidMem) : Prop where
  hdesc    : BufOk regions image m.desc_ptr 10 false
  hb       : BufOk regions image m.b_ptr (c.n * c.n * c.L_B) true
  hz       : BufOk regions image m.z_ptr (c.k * c.L_z) false
  hu       : BufOk regions image m.u_ptr (c.k * c.L_z) true
  hscratch : BufOk regions image m.scratch_ptr c.scratchWords true
  hdisj_bu : m.b_ptr + 8 * (c.n * c.n * c.L_B) ≤ m.u_ptr ∨ m.u_ptr + 8 * (c.k * c.L_z) ≤ m.b_ptr
  hdisj_bs : m.b_ptr + 8 * (c.n * c.n * c.L_B) ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.b_ptr
  hdisj_us : m.u_ptr + 8 * (c.k * c.L_z) ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.u_ptr
  hdisj_zb : m.z_ptr + 8 * (c.k * c.L_z) ≤ m.b_ptr ∨ m.b_ptr + 8 * (c.n * c.n * c.L_B) ≤ m.z_ptr
  hdisj_zu : m.z_ptr + 8 * (c.k * c.L_z) ≤ m.u_ptr ∨ m.u_ptr + 8 * (c.k * c.L_z) ≤ m.z_ptr
  hdisj_zs : m.z_ptr + 8 * (c.k * c.L_z) ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.z_ptr
  hdisj_db : m.desc_ptr + 80 ≤ m.b_ptr ∨ m.b_ptr + 8 * (c.n * c.n * c.L_B) ≤ m.desc_ptr
  hdisj_du : m.desc_ptr + 80 ≤ m.u_ptr ∨ m.u_ptr + 8 * (c.k * c.L_z) ≤ m.desc_ptr
  hdisj_ds : m.desc_ptr + 80 ≤ m.scratch_ptr ∨ m.scratch_ptr + 8 * c.scratchWords ≤ m.desc_ptr

/-- 10-word descriptor contents at `desc_ptr`. -/
structure EuclidMem.DescMatches (s : State) (c : EuclidCfg) (m : EuclidMem) : Prop where
  d0 : rdW s (m.desc_ptr + 0)  = BitVec.ofNat 64 c.n
  d1 : rdW s (m.desc_ptr + 8)  = BitVec.ofNat 64 c.a
  d2 : rdW s (m.desc_ptr + 16) = BitVec.ofNat 64 c.k
  d3 : rdW s (m.desc_ptr + 24) = BitVec.ofNat 64 c.L_B
  d4 : rdW s (m.desc_ptr + 32) = BitVec.ofNat 64 c.L_z
  d5 : rdW s (m.desc_ptr + 40) = BitVec.ofNat 64 c.L_m
  d6 : rdW s (m.desc_ptr + 48) = BitVec.ofNat 64 m.b_ptr
  d7 : rdW s (m.desc_ptr + 56) = BitVec.ofNat 64 m.z_ptr
  d8 : rdW s (m.desc_ptr + 64) = BitVec.ofNat 64 m.u_ptr
  d9 : rdW s (m.desc_ptr + 72) = BitVec.ofNat 64 m.scratch_ptr

-- =====================================================================
-- Section 2: Memory Readers & Sub-Buffer `BufOk` Extractors
-- =====================================================================

/-- Decode raw `n × n × L_B` signed row-basis matrix from state `s`. -/
def readBasisMat (s : State) (c : EuclidCfg) (m : EuclidMem) : IntMat c.n :=
  fun r col => getS s (m.bEntryPtr c r.val col.val) c.L_B

/-- Decode working `k × L_z` signed vector `u` from `u_ptr`. -/
def readUBlock (s : State) (c : EuclidCfg) (m : EuclidMem) : Fin c.k → ℤ :=
  fun r => getS s (m.uElemPtr c r.val) c.L_z

/-- Decode read-only input `k × L_z` signed vector `z` from `z_ptr`. -/
def readZBlock (s : State) (c : EuclidCfg) (m : EuclidMem) : Fin c.k → ℤ :=
  fun r => getS s (m.zElemPtr c r.val) c.L_z

theorem bRowPtr_eq_entry (c : EuclidCfg) (m : EuclidMem) (r col : Nat) :
    m.bRowPtr c r + 8 * col * c.L_B = m.bEntryPtr c (c.a + r) col := by
  unfold EuclidMem.bRowPtr EuclidMem.bBlockPtr EuclidMem.bEntryPtr EuclidCfg.rowBytes
  ring

theorem bRowPtr_bounds {c : EuclidCfg} (hc : c.Valid) {m : EuclidMem} {r : Nat} (hr : r < c.k) :
    m.b_ptr ≤ m.bRowPtr c r ∧
    m.bRowPtr c r + c.rowBytes ≤ m.bBlockPtr c + c.k * c.rowBytes ∧
    m.bBlockPtr c + c.k * c.rowBytes ≤ m.b_ptr + 8 * (c.n * c.n * c.L_B) := by
  unfold EuclidMem.bRowPtr EuclidMem.bBlockPtr EuclidCfg.rowBytes
  have hak := hc.hak
  have h1 : (r + 1) * (8 * c.n * c.L_B) ≤ c.k * (8 * c.n * c.L_B) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (c.a + c.k) * (8 * c.n * c.L_B) ≤ c.n * (8 * c.n * c.L_B) :=
    Nat.mul_le_mul_right _ hak
  have h3 : c.n * (8 * c.n * c.L_B) = 8 * (c.n * c.n * c.L_B) := by ring
  have h4 : c.a * (8 * c.n * c.L_B) + r * (8 * c.n * c.L_B) + 8 * c.n * c.L_B =
      c.a * (8 * c.n * c.L_B) + (r + 1) * (8 * c.n * c.L_B) := by ring
  have h5 : c.a * (8 * c.n * c.L_B) + c.k * (8 * c.n * c.L_B) =
      (c.a + c.k) * (8 * c.n * c.L_B) := by ring
  omega

theorem EuclidMem.Ok.bRowBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hc : c.Valid) (hm : m.Ok regions image c)
    {r : Nat} (hr : r < c.k) :
    BufOk regions image (m.bRowPtr c r) c.rowWords true := by
  have heq : m.bRowPtr c r = m.b_ptr + 8 * ((c.a + r) * c.n * c.L_B) := by
    unfold EuclidMem.bRowPtr EuclidMem.bBlockPtr EuclidCfg.rowBytes; ring
  rw [heq]
  refine hm.hb.sub ?_
  have hak := hc.hak
  have h1 : (c.a + r + 1) * (c.n * c.L_B) ≤ c.n * (c.n * c.L_B) :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (c.a + r) * c.n * c.L_B + c.rowWords = (c.a + r + 1) * (c.n * c.L_B) := by
    unfold EuclidCfg.rowWords; ring
  have h3 : c.n * (c.n * c.L_B) = c.n * c.n * c.L_B := by ring
  omega

theorem EuclidMem.Ok.bEntryBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hc : c.Valid) (hm : m.Ok regions image c)
    {r col : Nat} (hr : r < c.k) (hcol : col < c.n) :
    BufOk regions image (m.bRowPtr c r + 8 * col * c.L_B) c.L_B true := by
  have hrow := hm.bRowBufOk hc hr
  rw [show m.bRowPtr c r + 8 * col * c.L_B = m.bRowPtr c r + 8 * (col * c.L_B) by ring]
  refine hrow.sub ?_
  have h1 : (col + 1) * c.L_B ≤ c.n * c.L_B := Nat.mul_le_mul_right _ (by omega)
  have h2 : col * c.L_B + c.L_B = (col + 1) * c.L_B := by ring
  unfold EuclidCfg.rowWords; omega

theorem EuclidMem.Ok.uElemBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) {r : Nat} (hr : r < c.k) :
    BufOk regions image (m.uElemPtr c r) c.L_z true := by
  unfold EuclidMem.uElemPtr
  rw [show 8 * r * c.L_z = 8 * (r * c.L_z) by ring]
  refine hm.hu.sub ?_
  have h1 : (r + 1) * c.L_z ≤ c.k * c.L_z := Nat.mul_le_mul_right _ (by omega)
  have h2 : r * c.L_z + c.L_z = (r + 1) * c.L_z := by ring
  omega

theorem EuclidMem.Ok.absABufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image m.absAPtr c.L_z true := by
  unfold EuclidMem.absAPtr
  rw [show m.scratch_ptr + 224 = m.scratch_ptr + 8 * 28 by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.absBBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image (m.absBPtr c) c.L_z true := by
  unfold EuclidMem.absBPtr
  rw [show m.scratch_ptr + 224 + 8 * c.L_z = m.scratch_ptr + 8 * (28 + c.L_z) by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.quotBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image (m.quotPtr c) c.L_z true := by
  unfold EuclidMem.quotPtr
  rw [show m.scratch_ptr + 224 + 16 * c.L_z = m.scratch_ptr + 8 * (28 + 2 * c.L_z) by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.remBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image (m.remPtr c) (c.L_z + 1) true := by
  unfold EuclidMem.remPtr
  rw [show m.scratch_ptr + 224 + 24 * c.L_z = m.scratch_ptr + 8 * (28 + 3 * c.L_z) by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.tmpABufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image (m.tmpAPtr c) c.L_m true := by
  unfold EuclidMem.tmpAPtr
  rw [show m.scratch_ptr + 232 + 32 * c.L_z = m.scratch_ptr + 8 * (29 + 4 * c.L_z) by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.tmpBBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image (m.tmpBPtr c) c.L_m true := by
  unfold EuclidMem.tmpBPtr
  rw [show m.scratch_ptr + 232 + 32 * c.L_z + 8 * c.L_m =
    m.scratch_ptr + 8 * (29 + 4 * c.L_z + c.L_m) by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.prodBufOk {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hm : m.Ok regions image c) :
    BufOk regions image (m.prodPtr c) (2 * c.L_m) true := by
  unfold EuclidMem.prodPtr
  rw [show m.scratch_ptr + 232 + 32 * c.L_z + 16 * c.L_m =
    m.scratch_ptr + 8 * (29 + 4 * c.L_z + 2 * c.L_m) by omega]
  exact hm.hscratch.sub (by unfold EuclidCfg.scratchWords; omega)

theorem EuclidMem.Ok.scratchHdr_not_modBody {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} (hc : c.Valid) (hm : m.Ok regions image c)
    {j : Nat} (hj : j < 23) : ¬ m.ModBody c (m.scratch_ptr + 8 * j) := by
  have hb_in : m.b_ptr ≤ m.bBlockPtr c ∧
      m.bBlockPtr c + c.k * c.rowBytes ≤ m.b_ptr + 8 * (c.n * c.n * c.L_B) := by
    have h0 := bRowPtr_bounds hc (m := m) (r := 0) (by have := hc.hk_pos; omega)
    unfold EuclidMem.bRowPtr at h0; rw [Nat.zero_mul, Nat.add_zero] at h0
    exact ⟨h0.1, h0.2.2⟩
  have hsw : 23 ≤ c.scratchWords := by unfold EuclidCfg.scratchWords; omega
  have h8k : 8 * c.k * c.L_z = 8 * (c.k * c.L_z) := by ring
  rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  · rcases hm.hdisj_bs with h | h <;> omega
  · rcases hm.hdisj_us with h | h <;> omega
  · omega

-- =====================================================================
-- Section 3: Persistent Frame Invariant (`EuclidFrameOk`)
-- =====================================================================

/-- Persistent callee-saved registers & scratch header slots (`[0..22]`) established by
`euclidPrologueCode` and preserved across the entire Primal/Dual body until `euclidEpilogueCode`. -/
structure EuclidFrameOk (s0 s : State) (c : EuclidCfg) (m : EuclidMem) : Prop where
  rx8  : s.getReg .x8  = BitVec.ofNat 64 m.scratch_ptr
  rx9  : s.getReg .x9  = BitVec.ofNat 64 m.u_ptr
  rx18 : s.getReg .x18 = BitVec.ofNat 64 c.k
  rx19 : s.getReg .x19 = BitVec.ofNat 64 c.n
  rx20 : s.getReg .x20 = BitVec.ofNat 64 c.L_B
  rx21 : s.getReg .x21 = BitVec.ofNat 64 c.L_z
  rx22 : s.getReg .x22 = BitVec.ofNat 64 c.L_m
  s_x1  : rdW s (m.scratch_ptr + 0)   = s0.getReg .x1
  s_x2  : rdW s (m.scratch_ptr + 8)   = s0.getReg .x2
  s_x8  : rdW s (m.scratch_ptr + 16)  = s0.getReg .x8
  s_x9  : rdW s (m.scratch_ptr + 24)  = s0.getReg .x9
  s_x18 : rdW s (m.scratch_ptr + 32)  = s0.getReg .x18
  s_x19 : rdW s (m.scratch_ptr + 40)  = s0.getReg .x19
  s_x20 : rdW s (m.scratch_ptr + 48)  = s0.getReg .x20
  s_x21 : rdW s (m.scratch_ptr + 56)  = s0.getReg .x21
  s_x22 : rdW s (m.scratch_ptr + 64)  = s0.getReg .x22
  s_x23 : rdW s (m.scratch_ptr + 72)  = s0.getReg .x23
  s_x24 : rdW s (m.scratch_ptr + 80)  = s0.getReg .x24
  s_x25 : rdW s (m.scratch_ptr + 88)  = s0.getReg .x25
  s_x26 : rdW s (m.scratch_ptr + 96)  = s0.getReg .x26
  s_x27 : rdW s (m.scratch_ptr + 104) = s0.getReg .x27
  h_bBlock : rdW s (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.bBlockPtr c)
  h_rowB   : rdW s (m.scratch_ptr + 120) = BitVec.ofNat 64 c.rowBytes
  h_absA   : rdW s (m.scratch_ptr + 128) = BitVec.ofNat 64 m.absAPtr
  h_absB   : rdW s (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.absBPtr c)
  h_quot   : rdW s (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.quotPtr c)
  h_rem    : rdW s (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.remPtr c)
  h_tmpA   : rdW s (m.scratch_ptr + 160) = BitVec.ofNat 64 (m.tmpAPtr c)
  h_tmpB   : rdW s (m.scratch_ptr + 168) = BitVec.ofNat 64 (m.tmpBPtr c)
  h_prod   : rdW s (m.scratch_ptr + 176) = BitVec.ofNat 64 (m.prodPtr c)

/-- Persistent-register predicate (the 7 fixed callee-saved regs `x8, x9, x18..x22`). -/
def IsEuclidPersist (r : Reg) : Prop :=
  r = .x8 ∨ r = .x9 ∨ r = .x18 ∨ r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22

instance instDecIsEuclidPersist (r : Reg) : Decidable (IsEuclidPersist r) := by
  unfold IsEuclidPersist; infer_instance

theorem isCalleeSaved_of_persist {r : Reg} (h : IsEuclidPersist r) : IsCalleeSaved r := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- One-line preservation of `EuclidFrameOk` across ANY body step whose memory footprint lies in
`ModBody` and which preserves `IsEuclidPersist`! -/
theorem EuclidFrameOk.preserve {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s0 s s' : State}
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hf : EuclidFrameOk s0 s c m)
    (hreg : ∀ r, IsEuclidPersist r → s'.getReg r = s.getReg r)
    (hmem : MemExcept s s' (m.ModBody c)) :
    EuclidFrameOk s0 s' c m := by
  have hlt : m.scratch_ptr + 8 * 23 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hrd : ∀ j, j < 23 → rdW s' (m.scratch_ptr + 8 * j) = rdW s (m.scratch_ptr + 8 * j) :=
    fun j hj => hmem.rdW_eq (by omega) (hm.scratchHdr_not_modBody hc hj)
  exact
    { rx8      := (hreg .x8  (by decide)).trans hf.rx8
      rx9      := (hreg .x9  (by decide)).trans hf.rx9
      rx18     := (hreg .x18 (by decide)).trans hf.rx18
      rx19     := (hreg .x19 (by decide)).trans hf.rx19
      rx20     := (hreg .x20 (by decide)).trans hf.rx20
      rx21     := (hreg .x21 (by decide)).trans hf.rx21
      rx22     := (hreg .x22 (by decide)).trans hf.rx22
      s_x1     := (hrd 0  (by decide)).trans hf.s_x1
      s_x2     := (hrd 1  (by decide)).trans hf.s_x2
      s_x8     := (hrd 2  (by decide)).trans hf.s_x8
      s_x9     := (hrd 3  (by decide)).trans hf.s_x9
      s_x18    := (hrd 4  (by decide)).trans hf.s_x18
      s_x19    := (hrd 5  (by decide)).trans hf.s_x19
      s_x20    := (hrd 6  (by decide)).trans hf.s_x20
      s_x21    := (hrd 7  (by decide)).trans hf.s_x21
      s_x22    := (hrd 8  (by decide)).trans hf.s_x22
      s_x23    := (hrd 9  (by decide)).trans hf.s_x23
      s_x24    := (hrd 10 (by decide)).trans hf.s_x24
      s_x25    := (hrd 11 (by decide)).trans hf.s_x25
      s_x26    := (hrd 12 (by decide)).trans hf.s_x26
      s_x27    := (hrd 13 (by decide)).trans hf.s_x27
      h_bBlock := (hrd 14 (by decide)).trans hf.h_bBlock
      h_rowB   := (hrd 15 (by decide)).trans hf.h_rowB
      h_absA   := (hrd 16 (by decide)).trans hf.h_absA
      h_absB   := (hrd 17 (by decide)).trans hf.h_absB
      h_quot   := (hrd 18 (by decide)).trans hf.h_quot
      h_rem    := (hrd 19 (by decide)).trans hf.h_rem
      h_tmpA   := (hrd 20 (by decide)).trans hf.h_tmpA
      h_tmpB   := (hrd 21 (by decide)).trans hf.h_tmpB
      h_prod   := (hrd 22 (by decide)).trans hf.h_prod }

-- =====================================================================
-- Section 4: `euclidPrologueCode` (48 instrs) & `euclidEpilogueCode` (15 instrs)
-- =====================================================================

/-- Sub-block 1 of prologue (16 instrs): load `scratch_ptr = desc[9]`, save all 14 `IsFullCalleeSaved`. -/
def euclidSaveRegsCode : List Instruction :=
  [ .base (.LD   .x5  .x10 (BitVec.ofNat 12 72))
  , .base (.SD   .x5  .x8  (BitVec.ofNat 12 16))
  , .base (.ADDI .x8  .x5  (0 : BitVec 12))
  , .base (.SD   .x8  .x1  (BitVec.ofNat 12 0))
  , .base (.SD   .x8  .x2  (BitVec.ofNat 12 8))
  , .base (.SD   .x8  .x9  (BitVec.ofNat 12 24))
  , .base (.SD   .x8  .x18 (BitVec.ofNat 12 32))
  , .base (.SD   .x8  .x19 (BitVec.ofNat 12 40))
  , .base (.SD   .x8  .x20 (BitVec.ofNat 12 48))
  , .base (.SD   .x8  .x21 (BitVec.ofNat 12 56))
  , .base (.SD   .x8  .x22 (BitVec.ofNat 12 64))
  , .base (.SD   .x8  .x23 (BitVec.ofNat 12 72))
  , .base (.SD   .x8  .x24 (BitVec.ofNat 12 80))
  , .base (.SD   .x8  .x25 (BitVec.ofNat 12 88))
  , .base (.SD   .x8  .x26 (BitVec.ofNat 12 96))
  , .base (.SD   .x8  .x27 (BitVec.ofNat 12 104))
  ]

/-- Sub-block 2 of prologue (15 instrs): load `desc[0..8]`, compute `rowBytes` and `bBlockPtr`. -/
def euclidLoadDescCode : List Instruction :=
  [ .base (.LD   .x19 .x10 (BitVec.ofNat 12 0))
  , .base (.LD   .x6  .x10 (BitVec.ofNat 12 8))
  , .base (.LD   .x18 .x10 (BitVec.ofNat 12 16))
  , .base (.LD   .x20 .x10 (BitVec.ofNat 12 24))
  , .base (.LD   .x21 .x10 (BitVec.ofNat 12 32))
  , .base (.LD   .x22 .x10 (BitVec.ofNat 12 40))
  , .base (.LD   .x7  .x10 (BitVec.ofNat 12 48))
  , .base (.LD   .x23 .x10 (BitVec.ofNat 12 56))
  , .base (.LD   .x9  .x10 (BitVec.ofNat 12 64))
  , .base (.MUL  .x28 .x19 .x20)
  , .base (.SLLI .x28 .x28 (3 : BitVec 6))
  , .base (.SD   .x8  .x28 (BitVec.ofNat 12 120))
  , .base (.MUL  .x29 .x6  .x28)
  , .base (.ADD  .x29 .x7  .x29)
  , .base (.SD   .x8  .x29 (BitVec.ofNat 12 112))
  ]

/-- Sub-block 3 of prologue (17 instrs): partition `scratch[28..]` into 7 disjoint sub-buffers. -/
def euclidInitScratchPtrsCode : List Instruction :=
  [ .base (.ADDI .x30 .x8  (BitVec.ofNat 12 224))
  , .base (.SLLI .x31 .x21 (3 : BitVec 6))
  , .base (.SLLI .x28 .x22 (3 : BitVec 6))
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 128))
  , .base (.ADD  .x30 .x30 .x31)
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 136))
  , .base (.ADD  .x30 .x30 .x31)
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 144))
  , .base (.ADD  .x30 .x30 .x31)
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 152))
  , .base (.ADD  .x30 .x30 .x31)
  , .base (.ADDI .x30 .x30 (BitVec.ofNat 12 8))
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 160))
  , .base (.ADD  .x30 .x30 .x28)
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 168))
  , .base (.ADD  .x30 .x30 .x28)
  , .base (.SD   .x8  .x30 (BitVec.ofNat 12 176))
  ]

/-- Full shared prologue (48 instrs). -/
def euclidPrologueCode : List Instruction :=
  euclidSaveRegsCode ++ euclidLoadDescCode ++ euclidInitScratchPtrsCode

/-- Shared epilogue (15 instrs): restores all 14 `IsFullCalleeSaved` (`sp + ra, s0..s11`) and returns. -/
def euclidEpilogueCode : List Instruction :=
  [ .base (.LD   .x1  .x8 (BitVec.ofNat 12 0))
  , .base (.LD   .x2  .x8 (BitVec.ofNat 12 8))
  , .base (.LD   .x9  .x8 (BitVec.ofNat 12 24))
  , .base (.LD   .x18 .x8 (BitVec.ofNat 12 32))
  , .base (.LD   .x19 .x8 (BitVec.ofNat 12 40))
  , .base (.LD   .x20 .x8 (BitVec.ofNat 12 48))
  , .base (.LD   .x21 .x8 (BitVec.ofNat 12 56))
  , .base (.LD   .x22 .x8 (BitVec.ofNat 12 64))
  , .base (.LD   .x23 .x8 (BitVec.ofNat 12 72))
  , .base (.LD   .x24 .x8 (BitVec.ofNat 12 80))
  , .base (.LD   .x25 .x8 (BitVec.ofNat 12 88))
  , .base (.LD   .x26 .x8 (BitVec.ofNat 12 96))
  , .base (.LD   .x27 .x8 (BitVec.ofNat 12 104))
  , .base (.LD   .x8  .x8 (BitVec.ofNat 12 16))
  , .base (.JALR .x0  .x1 (0 : BitVec 12))
  ]

theorem euclidPrologueCode_length : euclidPrologueCode.length = 48 := rfl
theorem euclidEpilogueCode_length : euclidEpilogueCode.length = 15 := rfl
theorem euclidPrologueCode_encodable : euclidPrologueCode.all isEncodable = true := by decide
theorem euclidEpilogueCode_encodable : euclidEpilogueCode.all isEncodable = true := by decide

-- =====================================================================
-- Section 5: Verification of Prologue & Epilogue
-- =====================================================================

/-- Tiny helper: `BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (base + 8 * i)`. -/
theorem bv64_slot_addr (base i : Nat) (hi : i < 256) :
    BitVec.ofNat 64 base + signExtend12 (BitVec.ofNat 12 (8 * i)) = BitVec.ofNat 64 (base + 8 * i) :=
  bv64_add_sext12_nat (by omega)

/-- Helper: `BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b)`. -/
theorem bv64_mul_nat (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

/-- Helper: single `SD` to scratch header slot `i < 28`. -/
private theorem sd_hdr_step {regions : MemoryRegions} {image : Image}
    {c : EuclidCfg} {m : EuclidMem} {s : State} {idx i : Nat} {rs1 rs2 : Reg}
    (hm : m.Ok regions image c) (hi : i < 28)
    (hfetch : fetch image s = some (.base (.SD rs1 rs2 (BitVec.ofNat 12 (8 * i)))))
    (hpc : s.pc = pcAt idx) (hrs1 : s.getReg rs1 = BitVec.ofNat 64 m.scratch_ptr) :
    ∃ s' : State, GuardedRuns regions image s s' 1 1 ∧
      s'.pc = pcAt (idx + 1) ∧
      rdW s' (m.scratch_ptr + 8 * i) = s.getReg rs2 ∧
      (∀ a, a < 2 ^ 64 → a ≠ m.scratch_ptr + 8 * i → rdW s' a = rdW s a) ∧
      (∀ r, s'.getReg r = s.getReg r) :=
  step_sd_buf_ex hfetch hpc hm.hscratch (by unfold EuclidCfg.scratchWords; omega)
    (by rw [hrs1]; exact bv64_slot_addr m.scratch_ptr i (by omega))

/-- Spec for sub-block 1 (`euclidSaveRegsCode`, 16 steps / 16 cycles). -/
private theorem euclidSaveRegs_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State}
    (hslice : SliceAt image base euclidSaveRegsCode)
    (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s0 c m)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRuns regions image s0 s1 16 16 ∧
      s1.pc = pcAt (base + 16) ∧
      s1.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr ∧
      s1.getReg .x10 = BitVec.ofNat 64 m.desc_ptr ∧
      MemOnlyIn s0 s1 m.scratch_ptr (m.scratch_ptr + 112) ∧
      rdW s1 (m.scratch_ptr + 0)   = s0.getReg .x1  ∧
      rdW s1 (m.scratch_ptr + 8)   = s0.getReg .x2  ∧
      rdW s1 (m.scratch_ptr + 16)  = s0.getReg .x8  ∧
      rdW s1 (m.scratch_ptr + 24)  = s0.getReg .x9  ∧
      rdW s1 (m.scratch_ptr + 32)  = s0.getReg .x18 ∧
      rdW s1 (m.scratch_ptr + 40)  = s0.getReg .x19 ∧
      rdW s1 (m.scratch_ptr + 48)  = s0.getReg .x20 ∧
      rdW s1 (m.scratch_ptr + 56)  = s0.getReg .x21 ∧
      rdW s1 (m.scratch_ptr + 64)  = s0.getReg .x22 ∧
      rdW s1 (m.scratch_ptr + 72)  = s0.getReg .x23 ∧
      rdW s1 (m.scratch_ptr + 80)  = s0.getReg .x24 ∧
      rdW s1 (m.scratch_ptr + 88)  = s0.getReg .x25 ∧
      rdW s1 (m.scratch_ptr + 96)  = s0.getReg .x26 ∧
      rdW s1 (m.scratch_ptr + 104) = s0.getReg .x27 := by
  have hlt64 : m.scratch_ptr + 112 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hpc0 : s0.pc = pcAt (base + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hx5_1, hr1⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hm.hdesc (i := 9) (by decide)
    (by rw [hx10]; exact bv64_slot_addr m.desc_ptr 9 (by decide)) (by decide)
  rw [hd.d9] at hx5_1
  obtain ⟨t2, r2, hp2, hw2, hn2, hr2⟩ := sd_hdr_step hm (i := 2) (by decide)
    (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 hx5_1
  obtain ⟨t3, r3, hp3, hm3, hx8_3, hr3⟩ := step_mv_ex (regions := regions)
    (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 (by decide)
  have hx8_eq : t3.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr := by rw [hx8_3, hr2 .x5, hx5_1]
  have hreg3 : ∀ r, r ≠ .x5 → r ≠ .x8 → t3.getReg r = s0.getReg r := fun r h5 h8 => by
    rw [hr3 r h8, hr2 r, hr1 r h5]
  obtain ⟨t4, r4, hp4, hw4, hn4, hr4⟩ := sd_hdr_step hm (i := 0) (by decide)
    (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 hx8_eq
  obtain ⟨t5, r5, hp5, hw5, hn5, hr5⟩ := sd_hdr_step hm (i := 1) (by decide)
    (fetch_of_slice hslice (k := 4) (by decide) hp4) hp4 (by rw [hr4 .x8, hx8_eq])
  obtain ⟨t6, r6, hp6, hw6, hn6, hr6⟩ := sd_hdr_step hm (i := 3) (by decide)
    (fetch_of_slice hslice (k := 5) (by decide) hp5) hp5 (by rw [hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t7, r7, hp7, hw7, hn7, hr7⟩ := sd_hdr_step hm (i := 4) (by decide)
    (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6 (by rw [hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t8, r8, hp8, hw8, hn8, hr8⟩ := sd_hdr_step hm (i := 5) (by decide)
    (fetch_of_slice hslice (k := 7) (by decide) hp7) hp7 (by rw [hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t9, r9, hp9, hw9, hn9, hr9⟩ := sd_hdr_step hm (i := 6) (by decide)
    (fetch_of_slice hslice (k := 8) (by decide) hp8) hp8
    (by rw [hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t10, r10, hp10, hw10, hn10, hr10⟩ := sd_hdr_step hm (i := 7) (by decide)
    (fetch_of_slice hslice (k := 9) (by decide) hp9) hp9
    (by rw [hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t11, r11, hp11, hw11, hn11, hr11⟩ := sd_hdr_step hm (i := 8) (by decide)
    (fetch_of_slice hslice (k := 10) (by decide) hp10) hp10
    (by rw [hr10 .x8, hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t12, r12, hp12, hw12, hn12, hr12⟩ := sd_hdr_step hm (i := 9) (by decide)
    (fetch_of_slice hslice (k := 11) (by decide) hp11) hp11
    (by rw [hr11 .x8, hr10 .x8, hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t13, r13, hp13, hw13, hn13, hr13⟩ := sd_hdr_step hm (i := 10) (by decide)
    (fetch_of_slice hslice (k := 12) (by decide) hp12) hp12
    (by rw [hr12 .x8, hr11 .x8, hr10 .x8, hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t14, r14, hp14, hw14, hn14, hr14⟩ := sd_hdr_step hm (i := 11) (by decide)
    (fetch_of_slice hslice (k := 13) (by decide) hp13) hp13
    (by rw [hr13 .x8, hr12 .x8, hr11 .x8, hr10 .x8, hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t15, r15, hp15, hw15, hn15, hr15⟩ := sd_hdr_step hm (i := 12) (by decide)
    (fetch_of_slice hslice (k := 14) (by decide) hp14) hp14
    (by rw [hr14 .x8, hr13 .x8, hr12 .x8, hr11 .x8, hr10 .x8, hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  obtain ⟨t16, r16, hp16, hw16, hn16, hr16⟩ := sd_hdr_step hm (i := 13) (by decide)
    (fetch_of_slice hslice (k := 15) (by decide) hp15) hp15
    (by rw [hr15 .x8, hr14 .x8, hr13 .x8, hr12 .x8, hr11 .x8, hr10 .x8, hr9 .x8, hr8 .x8, hr7 .x8, hr6 .x8, hr5 .x8, hr4 .x8, hx8_eq])
  have hrun : GuardedRuns regions image s0 t16 16 16 :=
    ((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo r16
  have hreg16 : ∀ r, t16.getReg r = t3.getReg r := fun r => by
    rw [hr16, hr15, hr14, hr13, hr12, hr11, hr10, hr9, hr8, hr7, hr6, hr5, hr4]
  have hm_eq : ∀ a, a < 2 ^ 64 → (a < m.scratch_ptr ∨ m.scratch_ptr + 112 ≤ a) →
      rdW t16 a = rdW s0 a := fun a ha hd' => by
    rw [hn16 a ha (by omega), hn15 a ha (by omega), hn14 a ha (by omega), hn13 a ha (by omega),
        hn12 a ha (by omega), hn11 a ha (by omega), hn10 a ha (by omega), hn9 a ha (by omega),
        hn8 a ha (by omega), hn7 a ha (by omega), hn6 a ha (by omega), hn5 a ha (by omega),
        hn4 a ha (by omega)]
    rw [show rdW t3 a = rdW t2 a by unfold rdW MachineState.getMem; rw [hm3]]
    rw [hn2 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm1]
  refine ⟨t16, hrun, hp16, (hreg16 .x8).trans hx8_eq, (hreg16 .x10).trans ((hreg3 .x10 (by decide) (by decide)).trans hx10),
    hm_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hn9 _ (by omega) (by omega), hn8 _ (by omega) (by omega),
        hn7 _ (by omega) (by omega), hn6 _ (by omega) (by omega), hn5 _ (by omega) (by omega),
        hw4, hreg3 .x1 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hn9 _ (by omega) (by omega), hn8 _ (by omega) (by omega),
        hn7 _ (by omega) (by omega), hn6 _ (by omega) (by omega), hw5, hr4 .x2, hreg3 .x2 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hn9 _ (by omega) (by omega), hn8 _ (by omega) (by omega),
        hn7 _ (by omega) (by omega), hn6 _ (by omega) (by omega), hn5 _ (by omega) (by omega),
        hn4 _ (by omega) (by omega), show rdW t3 _ = rdW t2 _ by unfold rdW MachineState.getMem; rw [hm3],
        hw2, hr1 .x8 (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hn9 _ (by omega) (by omega), hn8 _ (by omega) (by omega),
        hn7 _ (by omega) (by omega), hw6, hr5 .x9, hr4 .x9, hreg3 .x9 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hn9 _ (by omega) (by omega), hn8 _ (by omega) (by omega),
        hw7, hr6 .x18, hr5 .x18, hr4 .x18, hreg3 .x18 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hn9 _ (by omega) (by omega), hw8, hr7 .x19, hr6 .x19, hr5 .x19, hr4 .x19,
        hreg3 .x19 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hn10 _ (by omega) (by omega), hw9, hr8 .x20, hr7 .x20, hr6 .x20, hr5 .x20, hr4 .x20,
        hreg3 .x20 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hn11 _ (by omega) (by omega),
        hw10, hr9 .x21, hr8 .x21, hr7 .x21, hr6 .x21, hr5 .x21, hr4 .x21, hreg3 .x21 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hn12 _ (by omega) (by omega), hw11, hr10 .x22, hr9 .x22, hr8 .x22,
        hr7 .x22, hr6 .x22, hr5 .x22, hr4 .x22, hreg3 .x22 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hn13 _ (by omega) (by omega), hw12, hr11 .x23, hr10 .x23, hr9 .x23, hr8 .x23, hr7 .x23, hr6 .x23,
        hr5 .x23, hr4 .x23, hreg3 .x23 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hn14 _ (by omega) (by omega),
        hw13, hr12 .x24, hr11 .x24, hr10 .x24, hr9 .x24, hr8 .x24, hr7 .x24, hr6 .x24, hr5 .x24, hr4 .x24,
        hreg3 .x24 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hn15 _ (by omega) (by omega), hw14, hr13 .x25, hr12 .x25, hr11 .x25,
        hr10 .x25, hr9 .x25, hr8 .x25, hr7 .x25, hr6 .x25, hr5 .x25, hr4 .x25, hreg3 .x25 (by decide) (by decide)]
  · rw [hn16 _ (by omega) (by omega), hw15, hr14 .x26, hr13 .x26, hr12 .x26, hr11 .x26, hr10 .x26,
        hr9 .x26, hr8 .x26, hr7 .x26, hr6 .x26, hr5 .x26, hr4 .x26, hreg3 .x26 (by decide) (by decide)]
  · rw [hw16, hr15 .x27, hr14 .x27, hr13 .x27, hr12 .x27, hr11 .x27, hr10 .x27, hr9 .x27, hr8 .x27,
        hr7 .x27, hr6 .x27, hr5 .x27, hr4 .x27, hreg3 .x27 (by decide) (by decide)]

/-- Spec for sub-block 2 (`euclidLoadDescCode`, 15 steps / 17 cycles). -/
private theorem euclidLoadDesc_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : EuclidCfg} {m : EuclidMem} {s1 : State}
    (hslice : SliceAt image base euclidLoadDescCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s1 c m)
    (hpc : s1.pc = pcAt base)
    (hx8 : s1.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr)
    (hx10 : s1.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s2 : State, GuardedRuns regions image s1 s2 15 17 ∧
      s2.pc = pcAt (base + 15) ∧
      MemOnlyIn s1 s2 (m.scratch_ptr + 112) (m.scratch_ptr + 128) ∧
      s2.getReg .x8  = BitVec.ofNat 64 m.scratch_ptr ∧
      s2.getReg .x9  = BitVec.ofNat 64 m.u_ptr ∧
      s2.getReg .x18 = BitVec.ofNat 64 c.k ∧
      s2.getReg .x19 = BitVec.ofNat 64 c.n ∧
      s2.getReg .x20 = BitVec.ofNat 64 c.L_B ∧
      s2.getReg .x21 = BitVec.ofNat 64 c.L_z ∧
      s2.getReg .x22 = BitVec.ofNat 64 c.L_m ∧
      s2.getReg .x23 = BitVec.ofNat 64 m.z_ptr ∧
      rdW s2 (m.scratch_ptr + 112) = BitVec.ofNat 64 (m.bBlockPtr c) ∧
      rdW s2 (m.scratch_ptr + 120) = BitVec.ofNat 64 c.rowBytes := by
  have hlt64 : m.scratch_ptr + 128 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hpc0 : s1.pc = pcAt (base + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hx19, hr1⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 hm.hdesc (i := 0) (by decide)
    (by rw [hx10]; exact bv64_slot_addr m.desc_ptr 0 (by decide)) (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx6, hr2⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 hm.hdesc (i := 1) (by decide)
    (by rw [hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 1 (by decide)) (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx18, hr3⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 hm.hdesc (i := 2) (by decide)
    (by rw [hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 2 (by decide)) (by decide)
  obtain ⟨t4, r4, hp4, hm4, hx20, hr4⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 hm.hdesc (i := 3) (by decide)
    (by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 3 (by decide)) (by decide)
  obtain ⟨t5, r5, hp5, hm5, hx21, hr5⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 4) (by decide) hp4) hp4 hm.hdesc (i := 4) (by decide)
    (by rw [hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 4 (by decide)) (by decide)
  obtain ⟨t6, r6, hp6, hm6, hx22, hr6⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 5) (by decide) hp5) hp5 hm.hdesc (i := 5) (by decide)
    (by rw [hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 5 (by decide)) (by decide)
  obtain ⟨t7, r7, hp7, hm7, hx7, hr7⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6 hm.hdesc (i := 6) (by decide)
    (by rw [hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 6 (by decide)) (by decide)
  obtain ⟨t8, r8, hp8, hm8, hx23, hr8⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 7) (by decide) hp7) hp7 hm.hdesc (i := 7) (by decide)
    (by rw [hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 7 (by decide)) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hx9, hr9⟩ := step_ld_buf_ex (regions := regions)
    (fetch_of_slice hslice (k := 8) (by decide) hp8) hp8 hm.hdesc (i := 8) (by decide)
    (by rw [hr8 .x10 (by decide), hr7 .x10 (by decide), hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hx10]; exact bv64_slot_addr m.desc_ptr 8 (by decide)) (by decide)
  have hm9_eq : t9.mem = s1.mem := by rw [hm9, hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]
  have h19 : t9.getReg .x19 = BitVec.ofNat 64 c.n := by
    rw [hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide), hr6 .x19 (by decide),
        hr5 .x19 (by decide), hr4 .x19 (by decide), hr3 .x19 (by decide), hr2 .x19 (by decide), hx19, hd.d0]
  have h6 : t9.getReg .x6 = BitVec.ofNat 64 c.a := by
    rw [hr9 .x6 (by decide), hr8 .x6 (by decide), hr7 .x6 (by decide), hr6 .x6 (by decide),
        hr5 .x6 (by decide), hr4 .x6 (by decide), hr3 .x6 (by decide), hx6]
    unfold rdW MachineState.getMem; rw [hm1]; exact hd.d1
  have h18 : t9.getReg .x18 = BitVec.ofNat 64 c.k := by
    rw [hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide), hr6 .x18 (by decide),
        hr5 .x18 (by decide), hr4 .x18 (by decide), hx18]
    unfold rdW MachineState.getMem; rw [hm2, hm1]; exact hd.d2
  have h20 : t9.getReg .x20 = BitVec.ofNat 64 c.L_B := by
    rw [hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hr6 .x20 (by decide),
        hr5 .x20 (by decide), hx20]
    unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]; exact hd.d3
  have h21 : t9.getReg .x21 = BitVec.ofNat 64 c.L_z := by
    rw [hr9 .x21 (by decide), hr8 .x21 (by decide), hr7 .x21 (by decide), hr6 .x21 (by decide), hx21]
    unfold rdW MachineState.getMem; rw [hm4, hm3, hm2, hm1]; exact hd.d4
  have h22 : t9.getReg .x22 = BitVec.ofNat 64 c.L_m := by
    rw [hr9 .x22 (by decide), hr8 .x22 (by decide), hr7 .x22 (by decide), hx22]
    unfold rdW MachineState.getMem; rw [hm5, hm4, hm3, hm2, hm1]; exact hd.d5
  have h7 : t9.getReg .x7 = BitVec.ofNat 64 m.b_ptr := by
    rw [hr9 .x7 (by decide), hr8 .x7 (by decide), hx7]
    unfold rdW MachineState.getMem; rw [hm6, hm5, hm4, hm3, hm2, hm1]; exact hd.d6
  have h23 : t9.getReg .x23 = BitVec.ofNat 64 m.z_ptr := by
    rw [hr9 .x23 (by decide), hx23]
    unfold rdW MachineState.getMem; rw [hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hd.d7
  have h9 : t9.getReg .x9 = BitVec.ofNat 64 m.u_ptr := by
    rw [hx9]; unfold rdW MachineState.getMem; rw [hm8, hm7, hm6, hm5, hm4, hm3, hm2, hm1]; exact hd.d8
  have h8 : t9.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr := by
    rw [hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide),
        hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide),
        hr1 .x8 (by decide), hx8]
  obtain ⟨t10, r10, hp10, hm10, hx28_10, hr10⟩ := step_mul_ex (regions := regions)
    (fetch_of_slice hslice (k := 9) (by decide) hp9) hp9 (by decide)
  obtain ⟨t11, r11, hp11, hm11, hx28_11, hr11⟩ := step_slli_ex (regions := regions)
    (fetch_of_slice hslice (k := 10) (by decide) hp10) hp10 (by decide)
  have hx28_rb : t11.getReg .x28 = BitVec.ofNat 64 c.rowBytes := by
    rw [hx28_11, hx28_10, h19, h20, bv64_mul_nat, slli3_eq_mul8 (by have := hc.hrow_lt; omega)]
    unfold EuclidCfg.rowBytes; congr 1; ring
  obtain ⟨t12, r12, hp12, hw12, hn12, hr12⟩ := sd_hdr_step hm (i := 15) (by decide)
    (fetch_of_slice hslice (k := 11) (by decide) hp11) hp11
    (by rw [hr11 .x8 (by decide), hr10 .x8 (by decide), h8])
  obtain ⟨t13, r13, hp13, hm13, hx29_13, hr13⟩ := step_mul_ex (regions := regions)
    (fetch_of_slice hslice (k := 12) (by decide) hp12) hp12 (by decide)
  obtain ⟨t14, r14, hp14, hm14, hx29_14, hr14⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 13) (by decide) hp13) hp13 (by decide)
  have hx29_bb : t14.getReg .x29 = BitVec.ofNat 64 (m.bBlockPtr c) := by
    rw [hx29_14, hr13 .x7 (by decide), hr12 .x7, hr11 .x7 (by decide), hr10 .x7 (by decide), h7,
        hx29_13, hr12 .x6, hr11 .x6 (by decide), hr10 .x6 (by decide), h6, hr12 .x28, hx28_rb,
        bv64_mul_nat, bv64_add]
    rfl
  obtain ⟨t15, r15, hp15, hw15, hn15, hr15⟩ := sd_hdr_step hm (i := 14) (by decide)
    (fetch_of_slice hslice (k := 14) (by decide) hp14) hp14
    (by rw [hr14 .x8 (by decide), hr13 .x8 (by decide), hr12 .x8, hr11 .x8 (by decide), hr10 .x8 (by decide), h8])
  have hrun : GuardedRuns regions image s1 t15 15 17 :=
    (((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
  have hkeep : ∀ r, r ≠ .x28 → r ≠ .x29 → t15.getReg r = t9.getReg r := fun r h28 h29 => by
    rw [hr15, hr14 r h29, hr13 r h29, hr12, hr11 r h28, hr10 r h28]
  refine ⟨t15, hrun, hp15, fun a ha hd' => ?_,
    (hkeep .x8  (by decide) (by decide)).trans h8,
    (hkeep .x9  (by decide) (by decide)).trans h9,
    (hkeep .x18 (by decide) (by decide)).trans h18,
    (hkeep .x19 (by decide) (by decide)).trans h19,
    (hkeep .x20 (by decide) (by decide)).trans h20,
    (hkeep .x21 (by decide) (by decide)).trans h21,
    (hkeep .x22 (by decide) (by decide)).trans h22,
    (hkeep .x23 (by decide) (by decide)).trans h23,
    by rw [hw15, hx29_bb],
    by rw [hn15 _ (by omega) (by omega), show rdW t14 _ = rdW t12 _ by unfold rdW MachineState.getMem; rw [hm14, hm13],
           hw12, hx28_rb]⟩
  rw [hn15 a ha (by omega), show rdW t14 a = rdW t12 a by unfold rdW MachineState.getMem; rw [hm14, hm13],
      hn12 a ha (by omega)]
  unfold rdW MachineState.getMem; rw [hm11, hm10, hm9_eq]

/-- Spec for sub-block 3 (`euclidInitScratchPtrsCode`, 17 steps / 17 cycles). -/
private theorem euclidInitScratchPtrs_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : EuclidCfg} {m : EuclidMem} {s2 : State}
    (hslice : SliceAt image base euclidInitScratchPtrsCode)
    (hc : c.Valid) (hm : m.Ok regions image c)
    (hpc : s2.pc = pcAt base)
    (hx8 : s2.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr)
    (hx21 : s2.getReg .x21 = BitVec.ofNat 64 c.L_z)
    (hx22 : s2.getReg .x22 = BitVec.ofNat 64 c.L_m) :
    ∃ s3 : State, GuardedRuns regions image s2 s3 17 17 ∧
      s3.pc = pcAt (base + 17) ∧
      (∀ r, IsNotTemp r → s3.getReg r = s2.getReg r) ∧
      MemOnlyIn s2 s3 (m.scratch_ptr + 128) (m.scratch_ptr + 184) ∧
      rdW s3 (m.scratch_ptr + 128) = BitVec.ofNat 64 m.absAPtr ∧
      rdW s3 (m.scratch_ptr + 136) = BitVec.ofNat 64 (m.absBPtr c) ∧
      rdW s3 (m.scratch_ptr + 144) = BitVec.ofNat 64 (m.quotPtr c) ∧
      rdW s3 (m.scratch_ptr + 152) = BitVec.ofNat 64 (m.remPtr c) ∧
      rdW s3 (m.scratch_ptr + 160) = BitVec.ofNat 64 (m.tmpAPtr c) ∧
      rdW s3 (m.scratch_ptr + 168) = BitVec.ofNat 64 (m.tmpBPtr c) ∧
      rdW s3 (m.scratch_ptr + 176) = BitVec.ofNat 64 (m.prodPtr c) := by
  have hlt64 : m.scratch_ptr + 184 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hLz_lt := hc.hLz_lt; have hLm_lt := hc.hLm_lt
  have hpc0 : s2.pc = pcAt (base + 0) := hpc
  obtain ⟨t1, r1, hp1, hm1, hx30_1, hr1⟩ := step_addi_nat_ex (regions := regions)
    (fetch_of_slice hslice (k := 0) (by decide) hpc0) hpc0 (by decide) hx8 (by decide)
  obtain ⟨t2, r2, hp2, hm2, hx31_2, hr2⟩ := step_slli_ex (regions := regions)
    (fetch_of_slice hslice (k := 1) (by decide) hp1) hp1 (by decide)
  obtain ⟨t3, r3, hp3, hm3, hx28_3, hr3⟩ := step_slli_ex (regions := regions)
    (fetch_of_slice hslice (k := 2) (by decide) hp2) hp2 (by decide)
  have h31 : t3.getReg .x31 = BitVec.ofNat 64 (8 * c.L_z) := by
    rw [hr3 .x31 (by decide), hx31_2, hr1 .x21 (by decide), hx21, slli3_eq_mul8 (by omega)]
  have h28 : t3.getReg .x28 = BitVec.ofNat 64 (8 * c.L_m) := by
    rw [hx28_3, hr2 .x22 (by decide), hr1 .x22 (by decide), hx22, slli3_eq_mul8 (by omega)]
  have h30_0 : t3.getReg .x30 = BitVec.ofNat 64 m.absAPtr := by
    rw [hr3 .x30 (by decide), hr2 .x30 (by decide), hx30_1]; rfl
  have h8_3 : t3.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr := by
    rw [hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hx8]
  obtain ⟨t4, r4, hp4, hw4, hn4, hr4⟩ := sd_hdr_step hm (i := 16) (by decide)
    (fetch_of_slice hslice (k := 3) (by decide) hp3) hp3 h8_3
  obtain ⟨t5, r5, hp5, hm5, hx30_5, hr5⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 4) (by decide) hp4) hp4 (by decide)
  have h30_5 : t5.getReg .x30 = BitVec.ofNat 64 (m.absBPtr c) := by
    rw [hx30_5, hr4 .x30, h30_0, hr4 .x31, h31, bv64_add]; rfl
  obtain ⟨t6, r6, hp6, hw6, hn6, hr6⟩ := sd_hdr_step hm (i := 17) (by decide)
    (fetch_of_slice hslice (k := 5) (by decide) hp5) hp5 (by rw [hr5 .x8 (by decide), hr4 .x8, h8_3])
  obtain ⟨t7, r7, hp7, hm7, hx30_7, hr7⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 6) (by decide) hp6) hp6 (by decide)
  have h30_7 : t7.getReg .x30 = BitVec.ofNat 64 (m.quotPtr c) := by
    rw [hx30_7, hr6 .x30, h30_5, hr6 .x31, hr5 .x31 (by decide), hr4 .x31, h31, bv64_add]
    unfold EuclidMem.absBPtr EuclidMem.quotPtr; congr 1; omega
  obtain ⟨t8, r8, hp8, hw8, hn8, hr8⟩ := sd_hdr_step hm (i := 18) (by decide)
    (fetch_of_slice hslice (k := 7) (by decide) hp7) hp7
    (by rw [hr7 .x8 (by decide), hr6 .x8, hr5 .x8 (by decide), hr4 .x8, h8_3])
  obtain ⟨t9, r9, hp9, hm9, hx30_9, hr9⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 8) (by decide) hp8) hp8 (by decide)
  have h30_9 : t9.getReg .x30 = BitVec.ofNat 64 (m.remPtr c) := by
    rw [hx30_9, hr8 .x30, h30_7, hr8 .x31, hr7 .x31 (by decide), hr6 .x31, hr5 .x31 (by decide), hr4 .x31, h31, bv64_add]
    unfold EuclidMem.quotPtr EuclidMem.remPtr; congr 1; omega
  obtain ⟨t10, r10, hp10, hw10, hn10, hr10⟩ := sd_hdr_step hm (i := 19) (by decide)
    (fetch_of_slice hslice (k := 9) (by decide) hp9) hp9
    (by rw [hr9 .x8 (by decide), hr8 .x8, hr7 .x8 (by decide), hr6 .x8, hr5 .x8 (by decide), hr4 .x8, h8_3])
  obtain ⟨t11, r11, hp11, hm11, hx30_11, hr11⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 10) (by decide) hp10) hp10 (by decide)
  have h30_11 : t11.getReg .x30 = BitVec.ofNat 64 (m.remPtr c + 8 * c.L_z) := by
    rw [hx30_11, hr10 .x30, h30_9, hr10 .x31, hr9 .x31 (by decide), hr8 .x31, hr7 .x31 (by decide),
        hr6 .x31, hr5 .x31 (by decide), hr4 .x31, h31, bv64_add]
  obtain ⟨t12, r12, hp12, hm12, hx30_12, hr12⟩ := step_addi_nat_ex (regions := regions)
    (fetch_of_slice hslice (k := 11) (by decide) hp11) hp11 (by decide) h30_11 (by decide)
  have h30_12 : t12.getReg .x30 = BitVec.ofNat 64 (m.tmpAPtr c) := by
    rw [hx30_12]; unfold EuclidMem.remPtr EuclidMem.tmpAPtr; congr 1; omega
  obtain ⟨t13, r13, hp13, hw13, hn13, hr13⟩ := sd_hdr_step hm (i := 20) (by decide)
    (fetch_of_slice hslice (k := 12) (by decide) hp12) hp12
    (by rw [hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8, hr9 .x8 (by decide), hr8 .x8,
            hr7 .x8 (by decide), hr6 .x8, hr5 .x8 (by decide), hr4 .x8, h8_3])
  obtain ⟨t14, r14, hp14, hm14, hx30_14, hr14⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 13) (by decide) hp13) hp13 (by decide)
  have h30_14 : t14.getReg .x30 = BitVec.ofNat 64 (m.tmpBPtr c) := by
    rw [hx30_14, hr13 .x30, h30_12, hr13 .x28, hr12 .x28 (by decide), hr11 .x28 (by decide),
        hr10 .x28, hr9 .x28 (by decide), hr8 .x28, hr7 .x28 (by decide), hr6 .x28, hr5 .x28 (by decide),
        hr4 .x28, h28, bv64_add]
    rfl
  obtain ⟨t15, r15, hp15, hw15, hn15, hr15⟩ := sd_hdr_step hm (i := 21) (by decide)
    (fetch_of_slice hslice (k := 14) (by decide) hp14) hp14
    (by rw [hr14 .x8 (by decide), hr13 .x8, hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8,
            hr9 .x8 (by decide), hr8 .x8, hr7 .x8 (by decide), hr6 .x8, hr5 .x8 (by decide), hr4 .x8, h8_3])
  obtain ⟨t16, r16, hp16, hm16, hx30_16, hr16⟩ := step_add_ex (regions := regions)
    (fetch_of_slice hslice (k := 15) (by decide) hp15) hp15 (by decide)
  have h30_16 : t16.getReg .x30 = BitVec.ofNat 64 (m.prodPtr c) := by
    rw [hx30_16, hr15 .x30, h30_14, hr15 .x28, hr14 .x28 (by decide), hr13 .x28, hr12 .x28 (by decide),
        hr11 .x28 (by decide), hr10 .x28, hr9 .x28 (by decide), hr8 .x28, hr7 .x28 (by decide),
        hr6 .x28, hr5 .x28 (by decide), hr4 .x28, h28, bv64_add]
    unfold EuclidMem.tmpBPtr EuclidMem.prodPtr; congr 1; omega
  obtain ⟨t17, r17, hp17, hw17, hn17, hr17⟩ := sd_hdr_step hm (i := 22) (by decide)
    (fetch_of_slice hslice (k := 16) (by decide) hp16) hp16
    (by rw [hr16 .x8 (by decide), hr15 .x8, hr14 .x8 (by decide), hr13 .x8, hr12 .x8 (by decide),
            hr11 .x8 (by decide), hr10 .x8, hr9 .x8 (by decide), hr8 .x8, hr7 .x8 (by decide),
            hr6 .x8, hr5 .x8 (by decide), hr4 .x8, h8_3])
  have hrun : GuardedRuns regions image s2 t17 17 17 :=
    (((((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15).thenDo
      r16).thenDo r17
  refine ⟨t17, hrun, hp17, fun r hr => ?_, fun a ha hd' => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h28' : r ≠ .x28 := hr.2.2.2.1
    have h30' : r ≠ .x30 := hr.2.2.2.2.2.1
    have h31' : r ≠ .x31 := hr.2.2.2.2.2.2
    rw [hr17, hr16 r h30', hr15, hr14 r h30', hr13, hr12 r h30', hr11 r h30', hr10, hr9 r h30',
        hr8, hr7 r h30', hr6, hr5 r h30', hr4, hr3 r h28', hr2 r h31', hr1 r h30']
  · rw [hn17 a ha (by omega), show rdW t16 a = rdW t15 a by unfold rdW MachineState.getMem; rw [hm16],
        hn15 a ha (by omega), show rdW t14 a = rdW t13 a by unfold rdW MachineState.getMem; rw [hm14],
        hn13 a ha (by omega), show rdW t12 a = rdW t10 a by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hn10 a ha (by omega), show rdW t9 a = rdW t8 a by unfold rdW MachineState.getMem; rw [hm9],
        hn8 a ha (by omega), show rdW t7 a = rdW t6 a by unfold rdW MachineState.getMem; rw [hm7],
        hn6 a ha (by omega), show rdW t5 a = rdW t4 a by unfold rdW MachineState.getMem; rw [hm5],
        hn4 a ha (by omega)]
    unfold rdW MachineState.getMem; rw [hm3, hm2, hm1]
  · rw [hn17 _ (by omega) (by omega), show rdW t16 _ = rdW t15 _ by unfold rdW MachineState.getMem; rw [hm16],
        hn15 _ (by omega) (by omega), show rdW t14 _ = rdW t13 _ by unfold rdW MachineState.getMem; rw [hm14],
        hn13 _ (by omega) (by omega), show rdW t12 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hn10 _ (by omega) (by omega), show rdW t9 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm9],
        hn8 _ (by omega) (by omega), show rdW t7 _ = rdW t6 _ by unfold rdW MachineState.getMem; rw [hm7],
        hn6 _ (by omega) (by omega), show rdW t5 _ = rdW t4 _ by unfold rdW MachineState.getMem; rw [hm5],
        hw4, h30_0]
  · rw [hn17 _ (by omega) (by omega), show rdW t16 _ = rdW t15 _ by unfold rdW MachineState.getMem; rw [hm16],
        hn15 _ (by omega) (by omega), show rdW t14 _ = rdW t13 _ by unfold rdW MachineState.getMem; rw [hm14],
        hn13 _ (by omega) (by omega), show rdW t12 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hn10 _ (by omega) (by omega), show rdW t9 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm9],
        hn8 _ (by omega) (by omega), show rdW t7 _ = rdW t6 _ by unfold rdW MachineState.getMem; rw [hm7],
        hw6, h30_5]
  · rw [hn17 _ (by omega) (by omega), show rdW t16 _ = rdW t15 _ by unfold rdW MachineState.getMem; rw [hm16],
        hn15 _ (by omega) (by omega), show rdW t14 _ = rdW t13 _ by unfold rdW MachineState.getMem; rw [hm14],
        hn13 _ (by omega) (by omega), show rdW t12 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hn10 _ (by omega) (by omega), show rdW t9 _ = rdW t8 _ by unfold rdW MachineState.getMem; rw [hm9],
        hw8, h30_7]
  · rw [hn17 _ (by omega) (by omega), show rdW t16 _ = rdW t15 _ by unfold rdW MachineState.getMem; rw [hm16],
        hn15 _ (by omega) (by omega), show rdW t14 _ = rdW t13 _ by unfold rdW MachineState.getMem; rw [hm14],
        hn13 _ (by omega) (by omega), show rdW t12 _ = rdW t10 _ by unfold rdW MachineState.getMem; rw [hm12, hm11],
        hw10, h30_9]
  · rw [hn17 _ (by omega) (by omega), show rdW t16 _ = rdW t15 _ by unfold rdW MachineState.getMem; rw [hm16],
        hn15 _ (by omega) (by omega), show rdW t14 _ = rdW t13 _ by unfold rdW MachineState.getMem; rw [hm14],
        hw13, h30_12]
  · rw [hn17 _ (by omega) (by omega), show rdW t16 _ = rdW t15 _ by unfold rdW MachineState.getMem; rw [hm16],
        hw15, h30_14]
  · rw [hw17, h30_16]

/-- **Full Prologue Spec (`euclidPrologueCode`, 48 steps / 50 cycles):**
Establishes `EuclidFrameOk s0 s1 c m` and `x23 = z_ptr`, writing ONLY `scratch[0..22]`. -/
theorem euclidPrologue_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 : State}
    (hslice : SliceAt image base euclidPrologueCode)
    (hc : c.Valid) (hm : m.Ok regions image c) (hd : EuclidMem.DescMatches s0 c m)
    (hpc : s0.pc = pcAt base)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 m.desc_ptr) :
    ∃ s1 : State, GuardedRunsLe regions image s0 s1 48 50 ∧
      s1.pc = pcAt (base + 48) ∧
      EuclidFrameOk s0 s1 c m ∧
      s1.getReg .x23 = BitVec.ofNat 64 m.z_ptr ∧
      MemOnlyIn s0 s1 m.scratch_ptr (m.scratch_ptr + 184) := by
  have hsl1 : SliceAt image base euclidSaveRegsCode := hslice.left.left
  have hsl2 : SliceAt image (base + 16) euclidLoadDescCode := hslice.left.right
  have hsl3 : SliceAt image (base + 31) euclidInitScratchPtrsCode := by
    have hr := hslice.right
    rwa [List.length_append, show euclidSaveRegsCode.length = 16 from rfl,
         show euclidLoadDescCode.length = 15 from rfl] at hr
  obtain ⟨s1, r1, hp1, hx8_1, hx10_1, hm1,
    hs_x1, hs_x2, hs_x8, hs_x9, hs_x18, hs_x19, hs_x20, hs_x21, hs_x22, hs_x23, hs_x24, hs_x25, hs_x26, hs_x27⟩ :=
    euclidSaveRegs_spec hsl1 hm hd hpc hx10
  have hd1 : EuclidMem.DescMatches s1 c m := by
    have hlt_d : m.desc_ptr + 80 ≤ 2 ^ 64 := by have := hm.hdesc.lt_pow64; omega
    have hsw : 112 ≤ 8 * c.scratchWords := by unfold EuclidCfg.scratchWords; omega
    have hdeq : ∀ j, j < 10 → rdW s1 (m.desc_ptr + 8 * j) = rdW s0 (m.desc_ptr + 8 * j) := fun j hj =>
      hm1.rdW_eq (by omega) (by rcases hm.hdisj_ds with h | h <;> omega)
    exact
      { d0 := (hdeq 0 (by decide)).trans hd.d0, d1 := (hdeq 1 (by decide)).trans hd.d1
        d2 := (hdeq 2 (by decide)).trans hd.d2, d3 := (hdeq 3 (by decide)).trans hd.d3
        d4 := (hdeq 4 (by decide)).trans hd.d4, d5 := (hdeq 5 (by decide)).trans hd.d5
        d6 := (hdeq 6 (by decide)).trans hd.d6, d7 := (hdeq 7 (by decide)).trans hd.d7
        d8 := (hdeq 8 (by decide)).trans hd.d8, d9 := (hdeq 9 (by decide)).trans hd.d9 }
  obtain ⟨s2, r2, hp2, hm2, hx8_2, hx9_2, hx18_2, hx19_2, hx20_2, hx21_2, hx22_2, hx23_2, hbb2, hrb2⟩ :=
    euclidLoadDesc_spec hsl2 hc hm hd1 hp1 hx8_1 hx10_1
  obtain ⟨s3, r3, hp3, hnt3, hm3, habsA, habsB, hquot, hrem, htmpA, htmpB, hprod⟩ :=
    euclidInitScratchPtrs_spec hsl3 hc hm (by rw [hp2, Nat.add_assoc]) hx8_2 hx21_2 hx22_2
  have hlt_s : m.scratch_ptr + 184 ≤ 2 ^ 64 := by
    have := hm.hscratch.lt_pow64; unfold EuclidCfg.scratchWords at this; omega
  have hKeep12 : ∀ j, j < 14 → rdW s3 (m.scratch_ptr + 8 * j) = rdW s1 (m.scratch_ptr + 8 * j) := fun j hj =>
    (hm3.rdW_eq (by omega) (by omega)).trans (hm2.rdW_eq (by omega) (by omega))
  have hMem : MemOnlyIn s0 s3 m.scratch_ptr (m.scratch_ptr + 184) :=
    ((hm1.mono le_rfl (by omega)).trans (hm2.mono (by omega) (by omega))).trans (hm3.mono (by omega) le_rfl)
  refine ⟨s3, (GuardedRunsLe.of_exact ((r1.thenDo r2).thenDo r3)).mono (by omega) (by omega),
    by rw [hp3, Nat.add_assoc], ?_, (hnt3 .x23 (by decide)).trans hx23_2, hMem⟩
  exact
    { rx8      := (hnt3 .x8  (by decide)).trans hx8_2
      rx9      := (hnt3 .x9  (by decide)).trans hx9_2
      rx18     := (hnt3 .x18 (by decide)).trans hx18_2
      rx19     := (hnt3 .x19 (by decide)).trans hx19_2
      rx20     := (hnt3 .x20 (by decide)).trans hx20_2
      rx21     := (hnt3 .x21 (by decide)).trans hx21_2
      rx22     := (hnt3 .x22 (by decide)).trans hx22_2
      s_x1     := (hKeep12 0  (by decide)).trans hs_x1
      s_x2     := (hKeep12 1  (by decide)).trans hs_x2
      s_x8     := (hKeep12 2  (by decide)).trans hs_x8
      s_x9     := (hKeep12 3  (by decide)).trans hs_x9
      s_x18    := (hKeep12 4  (by decide)).trans hs_x18
      s_x19    := (hKeep12 5  (by decide)).trans hs_x19
      s_x20    := (hKeep12 6  (by decide)).trans hs_x20
      s_x21    := (hKeep12 7  (by decide)).trans hs_x21
      s_x22    := (hKeep12 8  (by decide)).trans hs_x22
      s_x23    := (hKeep12 9  (by decide)).trans hs_x23
      s_x24    := (hKeep12 10 (by decide)).trans hs_x24
      s_x25    := (hKeep12 11 (by decide)).trans hs_x25
      s_x26    := (hKeep12 12 (by decide)).trans hs_x26
      s_x27    := (hKeep12 13 (by decide)).trans hs_x27
      h_bBlock := (hm3.rdW_eq (by omega) (by omega)).trans hbb2
      h_rowB   := (hm3.rdW_eq (by omega) (by omega)).trans hrb2
      h_absA   := habsA
      h_absB   := habsB
      h_quot   := hquot
      h_rem    := hrem
      h_tmpA   := htmpA
      h_tmpB   := htmpB
      h_prod   := hprod }

/-- **Full Epilogue Spec (`euclidEpilogueCode`, 15 steps / 15 cycles):**
Restores ALL 14 `IsFullCalleeSaved` (`sp + ra, s0..s11`), preserves `x10` (`a0`) and memory,
and returns via `JALR x0, ra, 0` to any 4-byte-aligned `retPC : BitVec 64`. -/
theorem euclidEpilogue_spec {regions : MemoryRegions} {image : Image}
    {base : Nat} {c : EuclidCfg} {m : EuclidMem} {s0 sb : State} {retPC : BitVec 64}
    (hslice : SliceAt image base euclidEpilogueCode)
    (hm : m.Ok regions image c) (hf : EuclidFrameOk s0 sb c m)
    (hra0 : s0.getReg .x1 = retPC) (halign : retPC.toNat % 4 = 0)
    (hpc : sb.pc = pcAt base) :
    ∃ sf : State, GuardedRunsLe regions image sb sf 15 15 ∧
      sf.pc = retPC ∧
      sf.mem = sb.mem ∧
      sf.getReg .x10 = sb.getReg .x10 ∧
      (∀ r, IsFullCalleeSaved r → sf.getReg r = s0.getReg r) := by
  have hsr := hm.hscratch.toRead
  have hpc0 : sb.pc = pcAt (base + 0) := hpc
  have ld_step : ∀ {st : State} {idx i : Nat} {rd : Reg},
      i < 14 → st.pc = pcAt idx → st.mem = sb.mem →
      st.getReg .x8 = BitVec.ofNat 64 m.scratch_ptr →
      fetch image st = some (.base (.LD rd .x8 (BitVec.ofNat 12 (8 * i)))) → rd ≠ .x0 →
      ∃ st', GuardedRuns regions image st st' 1 1 ∧ st'.pc = pcAt (idx + 1) ∧ st'.mem = sb.mem ∧
        st'.getReg rd = rdW sb (m.scratch_ptr + 8 * i) ∧ (∀ r, r ≠ rd → st'.getReg r = st.getReg r) := by
    intro st idx i rd hi hp hme hx8 hfe hrd
    obtain ⟨st', rt, hp', hm', hval, hoth⟩ := step_ld_buf_ex (regions := regions) (i := i) hfe hp hsr
      (by unfold EuclidCfg.scratchWords; omega) (by rw [hx8]; exact bv64_slot_addr m.scratch_ptr i (by omega)) hrd
    exact ⟨st', rt, hp', hm'.trans hme, by rw [hval]; unfold rdW MachineState.getMem; rw [hme], hoth⟩
  obtain ⟨t1, r1, hp1, hm1, hv1, hr1⟩ := ld_step (i := 0) (by decide) hpc0 rfl hf.rx8 (fetch_of_slice hslice (k := 0) (by decide) hpc0) (by decide)
  obtain ⟨t2, r2, hp2, hm2, hv2, hr2⟩ := ld_step (i := 1) (by decide) hp1 hm1 ((hr1 .x8 (by decide)).trans hf.rx8) (fetch_of_slice hslice (k := 1) (by decide) hp1) (by decide)
  obtain ⟨t3, r3, hp3, hm3, hv3, hr3⟩ := ld_step (i := 3) (by decide) hp2 hm2 ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hf.rx8)) (fetch_of_slice hslice (k := 2) (by decide) hp2) (by decide)
  obtain ⟨t4, r4, hp4, hm4, hv4, hr4⟩ := ld_step (i := 4) (by decide) hp3 hm3 ((hr3 .x8 (by decide)).trans ((hr2 .x8 (by decide)).trans ((hr1 .x8 (by decide)).trans hf.rx8))) (fetch_of_slice hslice (k := 3) (by decide) hp3) (by decide)
  obtain ⟨t5, r5, hp5, hm5, hv5, hr5⟩ := ld_step (i := 5) (by decide) hp4 hm4 (by rw [hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 4) (by decide) hp4) (by decide)
  obtain ⟨t6, r6, hp6, hm6, hv6, hr6⟩ := ld_step (i := 6) (by decide) hp5 hm5 (by rw [hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 5) (by decide) hp5) (by decide)
  obtain ⟨t7, r7, hp7, hm7, hv7, hr7⟩ := ld_step (i := 7) (by decide) hp6 hm6 (by rw [hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 6) (by decide) hp6) (by decide)
  obtain ⟨t8, r8, hp8, hm8, hv8, hr8⟩ := ld_step (i := 8) (by decide) hp7 hm7 (by rw [hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 7) (by decide) hp7) (by decide)
  obtain ⟨t9, r9, hp9, hm9, hv9, hr9⟩ := ld_step (i := 9) (by decide) hp8 hm8 (by rw [hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 8) (by decide) hp8) (by decide)
  obtain ⟨t10, r10, hp10, hm10, hv10, hr10⟩ := ld_step (i := 10) (by decide) hp9 hm9 (by rw [hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 9) (by decide) hp9) (by decide)
  obtain ⟨t11, r11, hp11, hm11, hv11, hr11⟩ := ld_step (i := 11) (by decide) hp10 hm10 (by rw [hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 10) (by decide) hp10) (by decide)
  obtain ⟨t12, r12, hp12, hm12, hv12, hr12⟩ := ld_step (i := 12) (by decide) hp11 hm11 (by rw [hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 11) (by decide) hp11) (by decide)
  obtain ⟨t13, r13, hp13, hm13, hv13, hr13⟩ := ld_step (i := 13) (by decide) hp12 hm12 (by rw [hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 12) (by decide) hp12) (by decide)
  obtain ⟨t14, r14, hp14, hm14, hv14, hr14⟩ := ld_step (i := 2) (by decide) hp13 hm13 (by rw [hr13 .x8 (by decide), hr12 .x8 (by decide), hr11 .x8 (by decide), hr10 .x8 (by decide), hr9 .x8 (by decide), hr8 .x8 (by decide), hr7 .x8 (by decide), hr6 .x8 (by decide), hr5 .x8 (by decide), hr4 .x8 (by decide), hr3 .x8 (by decide), hr2 .x8 (by decide), hr1 .x8 (by decide), hf.rx8]) (fetch_of_slice hslice (k := 13) (by decide) hp13) (by decide)
  have hx1_14 : t14.getReg .x1 = retPC := by
    rw [hr14 .x1 (by decide), hr13 .x1 (by decide), hr12 .x1 (by decide), hr11 .x1 (by decide),
        hr10 .x1 (by decide), hr9 .x1 (by decide), hr8 .x1 (by decide), hr7 .x1 (by decide),
        hr6 .x1 (by decide), hr5 .x1 (by decide), hr4 .x1 (by decide), hr3 .x1 (by decide),
        hr2 .x1 (by decide), hv1, hf.s_x1, hra0]
  obtain ⟨sf, r15, hpcf, hmf, hrf⟩ := step_ret_pc_ex (regions := regions)
    (fetch_of_slice hslice (k := 14) (by decide) hp14) hp14 hx1_14 halign
  have hrun : GuardedRuns regions image sb sf 15 15 :=
    (((((((((((((r1.thenDo r2).thenDo r3).thenDo r4).thenDo r5).thenDo r6).thenDo r7).thenDo
      r8).thenDo r9).thenDo r10).thenDo r11).thenDo r12).thenDo r13).thenDo r14).thenDo r15
  refine ⟨sf, GuardedRunsLe.of_exact hrun, hpcf, hmf.trans hm14, ?_, ?_⟩
  · rw [hrf .x10, hr14 .x10 (by decide), hr13 .x10 (by decide), hr12 .x10 (by decide), hr11 .x10 (by decide),
        hr10 .x10 (by decide), hr9 .x10 (by decide), hr8 .x10 (by decide), hr7 .x10 (by decide),
        hr6 .x10 (by decide), hr5 .x10 (by decide), hr4 .x10 (by decide), hr3 .x10 (by decide),
        hr2 .x10 (by decide), hr1 .x10 (by decide)]
  · intro r hfull
    rw [hrf r]
    rcases hfull with rfl | hcs
    · rw [hr14 .x2 (by decide), hr13 .x2 (by decide), hr12 .x2 (by decide), hr11 .x2 (by decide),
          hr10 .x2 (by decide), hr9 .x2 (by decide), hr8 .x2 (by decide), hr7 .x2 (by decide),
          hr6 .x2 (by decide), hr5 .x2 (by decide), hr4 .x2 (by decide), hr3 .x2 (by decide), hv2, hf.s_x2]
    · rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [hx1_14, hra0]
      · rw [hv14, hf.s_x8]
      · rw [hr14 .x9 (by decide), hr13 .x9 (by decide), hr12 .x9 (by decide), hr11 .x9 (by decide),
            hr10 .x9 (by decide), hr9 .x9 (by decide), hr8 .x9 (by decide), hr7 .x9 (by decide),
            hr6 .x9 (by decide), hr5 .x9 (by decide), hr4 .x9 (by decide), hv3, hf.s_x9]
      · rw [hr14 .x18 (by decide), hr13 .x18 (by decide), hr12 .x18 (by decide), hr11 .x18 (by decide),
            hr10 .x18 (by decide), hr9 .x18 (by decide), hr8 .x18 (by decide), hr7 .x18 (by decide),
            hr6 .x18 (by decide), hr5 .x18 (by decide), hv4, hf.s_x18]
      · rw [hr14 .x19 (by decide), hr13 .x19 (by decide), hr12 .x19 (by decide), hr11 .x19 (by decide),
            hr10 .x19 (by decide), hr9 .x19 (by decide), hr8 .x19 (by decide), hr7 .x19 (by decide),
            hr6 .x19 (by decide), hv5, hf.s_x19]
      · rw [hr14 .x20 (by decide), hr13 .x20 (by decide), hr12 .x20 (by decide), hr11 .x20 (by decide),
            hr10 .x20 (by decide), hr9 .x20 (by decide), hr8 .x20 (by decide), hr7 .x20 (by decide), hv6, hf.s_x20]
      · rw [hr14 .x21 (by decide), hr13 .x21 (by decide), hr12 .x21 (by decide), hr11 .x21 (by decide),
            hr10 .x21 (by decide), hr9 .x21 (by decide), hr8 .x21 (by decide), hv7, hf.s_x21]
      · rw [hr14 .x22 (by decide), hr13 .x22 (by decide), hr12 .x22 (by decide), hr11 .x22 (by decide),
            hr10 .x22 (by decide), hr9 .x22 (by decide), hv8, hf.s_x22]
      · rw [hr14 .x23 (by decide), hr13 .x23 (by decide), hr12 .x23 (by decide), hr11 .x23 (by decide),
            hr10 .x23 (by decide), hv9, hf.s_x23]
      · rw [hr14 .x24 (by decide), hr13 .x24 (by decide), hr12 .x24 (by decide), hr11 .x24 (by decide), hv10, hf.s_x24]
      · rw [hr14 .x25 (by decide), hr13 .x25 (by decide), hr12 .x25 (by decide), hv11, hf.s_x25]
      · rw [hr14 .x26 (by decide), hr13 .x26 (by decide), hv12, hf.s_x26]
      · rw [hr14 .x27 (by decide), hv13, hf.s_x27]

end Compressor.Adapters
