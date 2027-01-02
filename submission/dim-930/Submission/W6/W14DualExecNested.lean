import Submission.W6.W14DualExecRows
import Submission.W6.W6EntryPre

/-!
# Wave-14 Zero-`heap2` In-Place Nested Primal Solver Execution Proof (`W14DualExecNested`)

Certifies the zero-`heap2` in-place `heap1` reuse nested primal solver on host `w6Image cfg1`
(cutting total scratch `553.54 GiB → 276.85 GiB`, `−49.99%`, zero edits to frozen `W6*`,
zero `W`/`γ` change, zero `sorry`/`native_decide`):
1. **`Digit32Cell.Valid` → `Compressor.Adapters.Digit32CellValid`, Canonical Length & Magnitude Bounds:**
   `digit32CellValid_of_realizes_basis`, `digit32_canonical_usedLen_le`, `digit32CellValid_abs_lt_pow639`,
   `basis_cellBufOk_of_scratch`.
2. **`W14SpaceOk`, Tight Space Budget `w14TightS`, and `w14_tight_lift_host`:**
   Because `CA_GUARD_BYTES = 42,024,960` strictly exceeds `max_{k≤p≤1024} (fixedSpaceBits p p - fixedSpaceBits p k)/8 + 1`,
   ALL of `compArena` lies strictly `OutsideRegions (w6ExtRegs cfg1 p k (w14TightS maxDim cfg1 a b) a b)`.
   Thus `w14_tight_lift_host` lifts ANY frozen `W6*` execution (`w6_call_init_at`, `w6_call_hexlll_at`,
   `W6ChildSpec` = `w6_child_l0`) at `w14TightS` directly onto host `S` with **100% bit-for-bit
   preservation of EVERY byte in `compArena`** and **ZERO edits to the 24 frozen `W6*` files**!
3. **`W6ApproxSVP` at `pos = 0` → `InLattice Z v` + `(1 + 1/16384)`-SVP + Coordinate Bound `< 2^57`:**
   `projectedNormSq_zero_eq_squaredNorm`, `w14_nested_approxSVP_to_short`, plus exact host-state
   restoration bridges `targetBounds_boundary_initial_of_boundary` and `nativeView_of_initial`
   (recovering the **exact same `st0`** with zero downstream `Core.initial` ripple!).
4. **Entry Trampoline, Host Fast Path & Modular In-Place Phases:**
   `w14_tramp_at`, `w14_nested_handler_host_at` (`CTRL_NESTED == 0 → idx 146`),
   `w14_inplace_save_loop_at` (`19..25 → 26`), `w14_inplace_transpose_at` (`44..57 → 58`),
   `w14_inplace_unpack_row0_at` (`96..104 → 105`), `w14_inplace_restore_loop_at` (`113..119 → 120`).
5. **Master `w14_inplace_nested_at` (`w14NestedHandlerCode[2..145] → retPC`):**
   Saves host `slot[0..2]`, `w6Base1[0..1272]`, and `heap1.basis[0..n-1, 0..n-1]` (via `w14UnpackBlockRowsCode`),
   transposes `Z'` (`ca_yukon_in + 8 → ca_comp_scr`), packs `Z'ᵀ` into `heap1.basis[0..k'-1, 0..k'-1]`,
   runs `Init(k') → HexLLL(k') → hChild(0, k', isTop=0)` in-place on `heap1`, unpacks `v = Z' *ᵥ z`
   into `ca_yukon_out`, restores `slot[0..2]`, `w6Base1[0..1272]`, host `heap1.basis[0..n-1, 0..n-1]`,
   rebuilds host GSO via `Init(n)`, restores `CTRL_MODE`/`CTRL_RET_PC` + `x30 := n`, and `JALR`s back!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 524288
set_option maxHeartbeats 6400000
set_option exponentiation.threshold 1024

namespace HermiteSVP.W14.DualExecNested

open scoped BigOperators
open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 CellStaging64 CellPlan64 LLLBounds StraightExecution
open ControlLoop64 (Cps)
open HermiteSVP.Bkz HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Program HermiteSVP.W6.ExecBase HermiteSVP.W6.ExecPrep
open HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal
open HermiteSVP.W6.CellSafety HermiteSVP.W6.CoroutineA HermiteSVP.W6.CoroutineB
open HermiteSVP.W6.Entry
open HermiteSVP.W14.DualLayout HermiteSVP.W14.DualProgram HermiteSVP.W14.DualExecLeaves HermiteSVP.W14.DualExecRows
open Compressor.Common Compressor.Adapters

private theorem w6CtrlAddr_eq (heap idx : Nat) : w6CtrlAddr heap idx = w6Addr heap (idx * 8) := by
  unfold w6CtrlAddr W6_CTRL_OFF; simp

/-! ## Section 1: `Digit32Cell.Valid` → `Digit32CellValid`, Canonical `usedLength`, Magnitude & `BufOk` -/

private theorem bv64_sub16_eq {ptr : Nat} (hge : 16 ≤ ptr) (hlt : ptr < 2 ^ 64) :
    BitVec.ofNat 64 ptr - 16 = BitVec.ofNat 64 (ptr - 16) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq hlt, bv64_toNat_eq (by omega)]
  change (2 ^ 64 - 16 + ptr) % 2 ^ 64 = ptr - 16; omega

private theorem bv64_sub8_eq {ptr : Nat} (hge : 8 ≤ ptr) (hlt : ptr < 2 ^ 64) :
    BitVec.ofNat 64 ptr - 8 = BitVec.ofNat 64 (ptr - 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, bv64_toNat_eq hlt, bv64_toNat_eq (by omega)]
  change (2 ^ 64 - 8 + ptr) % 2 ^ 64 = ptr - 8; omega

private theorem readWords_length (s : State) (addr : Word) (n : Nat) :
    (s.readWords addr n).length = n := by
  induction n generalizing addr with
  | zero => rfl
  | succ m ih => simp [MachineState.readWords, ih]

private theorem readWords_succ_append (s : State) (ptr m : Nat) :
    s.readWords (BitVec.ofNat 64 ptr) (m + 1) =
      s.readWords (BitVec.ofNat 64 ptr) m ++ [rdW s (ptr + 8 * m)] := by
  induction m generalizing ptr with
  | zero => simp [MachineState.readWords, rdW]
  | succ k ih =>
    simp only [MachineState.readWords, List.cons_append]
    congr 1
    have h8 : BitVec.ofNat 64 ptr + 8 = BitVec.ofNat 64 (ptr + 8) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [h8]
    have hstep := ih (ptr + 8)
    simp only [MachineState.readWords] at hstep
    rw [hstep]
    congr 2; unfold rdW; congr 1; congr 1; omega

private theorem readWords_getElem {s : State} {ptr n i : Nat} (hi : i < n) :
    (s.readWords (BitVec.ofNat 64 ptr) n)[i]'(by rw [readWords_length]; exact hi) =
      rdW s (ptr + 8 * i) := by
  induction n generalizing ptr i with
  | zero => omega
  | succ m ih =>
    cases i with
    | zero => simp [MachineState.readWords, rdW]
    | succ j =>
      simp only [MachineState.readWords, List.getElem_cons_succ]
      have h8 : BitVec.ofNat 64 ptr + 8 = BitVec.ofNat 64 (ptr + 8) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]
      simp only [h8]
      rw [ih (by omega)]
      unfold rdW; congr 1; congr 1; omega

private theorem digit32_value_eq_prefixMag (s : State) (ptr L : Nat) :
    Digit32.value (s.readWords (BitVec.ofNat 64 ptr) L) = digit32PrefixMag s ptr L := by
  induction L with
  | zero => rfl
  | succ m ih =>
    rw [readWords_succ_append, Digit32.value_append, ih, digit32PrefixMag_succ]
    simp only [Digit32.value, Nat.mul_zero, Nat.add_zero, readWords_length]
    have hpow : Digit32.base ^ m = 2 ^ (32 * m) := by
      unfold Digit32.base; rw [← Nat.pow_mul]
    rw [hpow, mul_comm (2 ^ (32 * m))]

/-- Convert `CellHeap64.Realizes` on a `basis` cell into `Compressor.Adapters.Digit32CellValid`
plus exact `cellIntVal` and `cellUsedLen` equalities! -/
theorem digit32CellValid_of_realizes_basis {s : State} {heap r c : Nat} {vals : Heap}
    (hreal : Realizes s heap vals) (hr : r < 1024) (hc : c < 1024)
    (hspace : heap + CellLayout64.scratchBytes ≤ 2 ^ 64) :
    Digit32CellValid s (basisCellPtr heap r c) 19 ∧
    cellIntVal s (basisCellPtr heap r c) = vals (CellStaging64.basis r c) ∧
    cellUsedLen s (basisCellPtr heap r c) = Digit32Cell.usedLength s (BitVec.ofNat 64 (basisCellPtr heap r c)) := by
  have hcell : CellStaging64.basis r c = Cell.mk .basis (1024 * r + c) := rfl
  have hpl : (Cell.mk .basis (1024 * r + c)).placed := by
    change 1024 * r + c < Kind.basis.count
    have hcnt : Kind.basis.count = 1048576 := by decide
    omega
  have hrp := hreal (Cell.mk .basis (1024 * r + c)) hpl
  rw [← basisCellPtr_eq_cell_pointer] at hrp
  have hcap : (Cell.mk .basis (1024 * r + c)).kind.capacity = 19 := rfl
  rw [hcap] at hrp
  obtain ⟨hv, hveq⟩ := hrp
  have hptr_ge : 16 ≤ basisCellPtr heap r c := by unfold basisCellPtr; omega
  have hptr_lt : basisCellPtr heap r c < 2 ^ 64 := by
    unfold basisCellPtr
    have h1 : Kind.basis.base = 432538256 := by decide
    have h2 : Kind.basis.stride = 168 := by decide
    have h3 : CellLayout64.scratchBytes = 297132359760 := by decide
    rw [h1, h2]; omega
  have hulen : cellUsedLen s (basisCellPtr heap r c) =
      Digit32Cell.usedLength s (BitVec.ofNat 64 (basisCellPtr heap r c)) := by
    unfold cellUsedLen Digit32Cell.usedLength rdW
    rw [bv64_sub16_eq hptr_ge hptr_lt]
  have hdig : ∀ i < cellUsedLen s (basisCellPtr heap r c),
      (rdW s (basisCellPtr heap r c + 8 * i)).toNat < 2 ^ 32 := by
    intro i hi
    rw [hulen] at hi
    have hmem : (s.readWords (BitVec.ofNat 64 (basisCellPtr heap r c))
        (Digit32Cell.usedLength s (BitVec.ofNat 64 (basisCellPtr heap r c))))[i]'(by
          rw [readWords_length]; exact hi) ∈
        Digit32Cell.words s (BitVec.ofNat 64 (basisCellPtr heap r c)) := List.getElem_mem _
    have hd := hv.digits _ hmem
    rw [readWords_getElem hi] at hd
    exact hd
  have hsgn : rdW s (basisCellPtr heap r c - 8) = 0#64 ∨ rdW s (basisCellPtr heap r c - 8) = 1#64 := by
    have hs := hv.signBit
    rw [bv64_sub8_eq (by omega) hptr_lt] at hs
    exact hs
  have hdv : Digit32CellValid s (basisCellPtr heap r c) 19 :=
    ⟨hptr_ge, hulen.symm ▸ hv.positive, hulen.symm ▸ hv.fits, hdig, hsgn⟩
  have hint : cellIntVal s (basisCellPtr heap r c) = vals (CellStaging64.basis r c) := by
    rw [hcell, ← hveq]
    unfold CellHeap64.value Digit32Cell.value Digit32Cell.signedValue Digit32Cell.sign Digit32Cell.words
    rw [← basisCellPtr_eq_cell_pointer, bv64_sub8_eq (by omega) hptr_lt, digit32_value_eq_prefixMag]
    unfold cellIntVal cellSignNeg digit32Mag
    rw [hulen]; rfl
  exact ⟨hdv, hint, hulen⟩

/-- Any valid `cap = 19` `Digit32` cell automatically has `|cellIntVal| < 2^608 < 2^639`
(so `w14UnpackBlockRowsCode` / `w14PackBlockRowsCode` at `L_B = 10` is 100% lossless!). -/
theorem digit32CellValid_abs_lt_pow608 {s : State} {ptr : Nat}
    (hv : Digit32CellValid s ptr 19) :
    (cellIntVal s ptr).natAbs < 2 ^ (32 * 19) ∧
    -(2 ^ (64 * 10 - 1) : Int) ≤ cellIntVal s ptr ∧
    cellIntVal s ptr < (2 ^ (64 * 10 - 1) : Int) := by
  have hpref : ∀ L ≤ cellUsedLen s ptr, digit32PrefixMag s ptr L < 2 ^ (32 * L) := by
    intro L
    induction L with
    | zero => intro _; simp [digit32PrefixMag]
    | succ m ih =>
      intro hm
      rw [digit32PrefixMag_succ]
      have h1 := ih (by omega)
      have h2 := hv.hdigits m (by omega)
      have hpow : 2 ^ (32 * (m + 1)) = 2 ^ (32 * m) * 2 ^ 32 := by
        rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]
      rw [hpow]
      have h3 : (rdW s (ptr + 8 * m)).toNat + 1 ≤ 2 ^ 32 := by omega
      have h4 : (rdW s (ptr + 8 * m)).toNat * 2 ^ (32 * m) + 2 ^ (32 * m) ≤ 2 ^ 32 * 2 ^ (32 * m) := by
        have := Nat.mul_le_mul_right (2 ^ (32 * m)) h3
        simpa only [Nat.add_mul, Nat.one_mul] using this
      rw [Nat.mul_comm (2 ^ (32 * m)) (2 ^ 32)]
      omega
  have hmag : digit32Mag s ptr < 2 ^ (32 * 19) := by
    unfold digit32Mag
    exact lt_of_lt_of_le (hpref _ le_rfl) (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 32 hv.hlen_le))
  have hnat : (cellIntVal s ptr).natAbs = digit32Mag s ptr := by
    unfold cellIntVal; split_ifs <;> simp
  have h608_lt : (2 : Int) ^ (32 * 19) < (2 : Int) ^ (64 * 10 - 1) := by decide
  have hmag_int : ((digit32Mag s ptr : Nat) : Int) < (2 : Int) ^ (64 * 10 - 1) :=
    lt_trans (by exact_mod_cast hmag) h608_lt
  refine ⟨hnat ▸ hmag, ?_, ?_⟩
  · unfold cellIntVal; split_ifs <;> omega
  · unfold cellIntVal; split_ifs <;> omega

/-- If a canonical `Digit32Cell.Valid` cell stores an integer `|x| < 2^(32 * m)` (`1 ≤ m`),
then its `usedLength ≤ m` (e.g. `|v_j| < 2^57 < 2^(32*8)` ⇒ `usedLength ≤ 8 = 2 * L_out`)! -/
theorem digit32_canonical_usedLen_le {s : State} {ptr : Word} {cap m : Nat}
    (hv : Digit32Cell.Valid s ptr cap) (hm1 : 1 ≤ m)
    (hlt : |Digit32Cell.value s ptr| < (2 : Int) ^ (32 * m)) :
    Digit32Cell.usedLength s ptr ≤ m := by
  by_contra hgt
  have hge : m + 1 ≤ Digit32Cell.usedLength s ptr := by omega
  have hlen_ws : (Digit32Cell.words s ptr).length = Digit32Cell.usedLength s ptr := by
    unfold Digit32Cell.words; exact readWords_length s ptr _
  have hne : Digit32Cell.words s ptr ≠ [] := by
    intro h; rw [h, List.length_nil] at hlen_ws; omega
  have hlast_ne : (Digit32Cell.words s ptr).getLast? ≠ some 0 := by
    rcases hv.canonical with h0 | ⟨_, hne0⟩
    · rw [h0] at hlen_ws; simp at hlen_ws; omega
    · exact hne0
  have hval_ge : ∀ (ws : List Word), ws ≠ [] → ws.getLast? ≠ some 0 →
      2 ^ (32 * (ws.length - 1)) ≤ Digit32.value ws := by
    intro ws
    induction ws with
    | nil => intro h; exact absurd rfl h
    | cons w rest ih =>
      intro _ hlast
      cases rest with
      | nil =>
        simp only [List.length_cons, List.length_nil, Nat.sub_self, Nat.mul_zero, pow_zero]
        simp only [Digit32.value, Nat.mul_zero, Nat.add_zero]
        simp only [List.getLast?_singleton, ne_eq, Option.some.injEq] at hlast
        have : w.toNat ≠ 0 := fun h0 => hlast (BitVec.eq_of_toNat_eq h0)
        omega
      | cons w' rest' =>
        have hlast' : (w' :: rest').getLast? ≠ some 0 := by simpa [List.getLast?_cons_cons] using hlast
        have hih := ih (List.cons_ne_nil _ _) hlast'
        simp only [Digit32.value, List.length_cons, Digit32.base]
        have h1 : 2 ^ (32 * (rest'.length + 1)) = 2 ^ 32 * 2 ^ (32 * rest'.length) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [Nat.add_sub_cancel, h1]
        have h2 := Nat.mul_le_mul_left (2 ^ 32) hih
        simp only [List.length_cons, Nat.add_sub_cancel] at h2
        exact h2.trans (Nat.le_add_left _ _)
  have hmag_ge : 2 ^ (32 * m) ≤ Digit32.value (Digit32Cell.words s ptr) := by
    have h1 := hval_ge _ hne hlast_ne
    rw [hlen_ws] at h1
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)).trans h1
  have habs_eq : |Digit32Cell.value s ptr| = (Digit32.value (Digit32Cell.words s ptr) : Int) := by
    unfold Digit32Cell.value Digit32Cell.signedValue
    cases Digit32Cell.sign s ptr <;> simp [abs_of_nonneg]
  rw [habs_eq] at hlt
  have hmag_ge_int : ((2 : Int) ^ (32 * m)) ≤ (Digit32.value (Digit32Cell.words s ptr) : Int) := by
    exact_mod_cast hmag_ge
  omega

/-- Any `basis[r, c]` cell inside `[heap1, heap1 + w14TotalScratchBytes)` satisfies
`Compressor.Adapters.Digit32CellBufOk` under host `dimensionRegions`! -/
theorem basis_cellBufOk_of_scratch {p k S a b offBase r c : Nat} {img : Image}
    (hscratch : w14TotalScratchBytes ≤ (dimensionRegions p k img S a b).scratch.2)
    (hspace : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (halign : offBase % 8 = 0)
    (hfit : offBase + CellLayout64.scratchBytes ≤ w14TotalScratchBytes)
    (hr : r < 1024) (hc : c < 1024) :
    let heap1 := riscvDimensionOutputBase p k + outputBytes p k a b
    Digit32CellBufOk (dimensionRegions p k img S a b) img (basisCellPtr (heap1 + offBase) r c) 19 := by
  intro heap1
  have h1 : Kind.basis.base = 432538256 := by decide
  have h2 : Kind.basis.stride = 168 := by decide
  have h3 : CellLayout64.scratchBytes = 297132359760 := by decide
  have hhdr_eq : basisCellPtr (heap1 + offBase) r c - 16 =
      heap1 + (offBase + Kind.basis.base + (1024 * r + c) * Kind.basis.stride) := by
    unfold basisCellPtr; omega
  have hfit' : offBase + 297132359760 ≤ w14TotalScratchBytes := h3 ▸ hfit
  refine ⟨by unfold basisCellPtr; omega, ?_⟩
  rw [hhdr_eq]
  exact w14_scratch_bufOk (off := offBase + Kind.basis.base + (1024 * r + c) * Kind.basis.stride) (L := 21)
    hscratch (by rw [h1, h2]; omega) (by rw [h1, h2]; omega) hspace

/-- Write-buffer twin of `basis_cellBufOk_of_scratch` for `w14PackBlockRows_spec`. -/
private theorem basis_cellWriteBufOk_of_scratch {p k a b S off r c : Nat} {img : Image}
    (hscr : w14TotalScratchBytes ≤ (S - fixedSpaceBits p k img a b) / 8)
    (hlt64 : riscvDimensionOutputBase p k + outputBytes p k a b + w14TotalScratchBytes ≤ 2 ^ 64)
    (hoff8 : off % 8 = 0)
    (hoff_hi : off + CellLayout64.scratchBytes ≤ w14TotalScratchBytes)
    (hr : r < 1024) (hc : c < 1024) :
    16 ≤ basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + off) r c ∧
    BufOk (dimensionRegions p k img S a b) img
      (basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + off) r c - 16) (2 + 19) true := by
  have hbas_base : Kind.basis.base = 432538256 := by decide
  have hbas_str : Kind.basis.stride = 168 := by decide
  have hsc_val : CellLayout64.scratchBytes = 297132359760 := by decide
  have hptr_eq : basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + off) r c - 16 =
      (riscvDimensionOutputBase p k + outputBytes p k a b) + (off + 432538256 + 168 * (1024 * r + c)) := by
    unfold basisCellPtr; rw [hbas_base, hbas_str]; omega
  refine ⟨by unfold basisCellPtr; rw [hbas_base, hbas_str]; omega, ?_⟩
  rw [hptr_eq]
  exact w14_scratch_bufOk hscr (by omega) (by omega) hlt64

/-! ## Section 2: `W14SpaceOk`, Tight Space Budget `w14TightS`, and `w14_tight_lift_host` -/

/-- Complete W14 space-and-ABI hypothesis covering `heap1`, `w6Base1`, `CA_GUARD_BYTES`, and `compArena`
(`w14TotalScratchBytes = 297,267,280,648 B = 276.85 GiB`, zero `heap2`!). -/
structure W14SpaceOk (maxDim : Nat) (cfg1 : W6Config) (S a b : Nat) : Prop where
  hs1 : W6SpaceOk maxDim cfg1 S a b
  hoff0 : cfg1.heapOff = 0
  space_w14 : fixedSpaceBits maxDim maxDim (w6Image cfg1) a b + 8 * w14TotalScratchBytes + 8 ≤ S

/-- Zero-`heap2` nested config alias: identical to host `cfg1` (`heapOff = 0`)! -/
def w14Cfg2 (cfg1 : W6Config) : W6Config := cfg1

theorem w14Cfg2_image (cfg1 : W6Config) : w6Image (w14Cfg2 cfg1) = w6Image cfg1 := rfl

/-- Tight W6-only space budget isolating `heap1 + w6Base1` strictly below `compArena`
for ALL `k ≤ p ≤ maxDim ≤ 1024` (enabling zero-edit reuse of all 24 frozen `W6*` files!). -/
def w14TightS (maxDim : Nat) (cfg1 : W6Config) (a b : Nat) : Nat :=
  fixedSpaceBits maxDim maxDim (w6Image cfg1) a b + 8 * w6TotalScratchBytes + 8

theorem W14SpaceOk.w14_scratch_le {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w14TotalScratchBytes ≤ (dimensionRegions p k (w6Image cfg1) S a b).scratch.2 := by
  have hfix := w6FixedSpaceBits_mono cfg1 (a := a) (b := b) hkp hp
  have hsp := hw.space_w14
  unfold dimensionRegions; dsimp only; omega

theorem W14SpaceOk.w14_space_lt {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim) :
    w6Heap cfg1 p k a b + w14TotalScratchBytes ≤ 2 ^ 64 := by
  have hlt := hw.hs1.heap_lt_2p40 hkp hp
  have htot := w14TotalScratchBytes_val
  omega

theorem W14SpaceOk.tightS_le {maxDim S a b : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) :
    w14TightS maxDim cfg1 a b ≤ S := by
  have h1 := hw.space_w14
  have h2 : w6TotalScratchBytes ≤ w14TotalScratchBytes := by
    unfold w6TotalScratchBytes w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF W6_BASE_OFF
    omega
  unfold w14TightS; omega

/-- `cfg1` satisfies `W6SpaceOk` at the tight budget `w14TightS`, so EVERY frozen `W6*` theorem
(`w6_call_init_at`, `w6_call_hexlll_at`, `w6_child_l0`) instantiates directly at `w14TightS`! -/
theorem W14SpaceOk.tight_spaceOk {maxDim S a b : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) :
    W6SpaceOk maxDim cfg1 (w14TightS maxDim cfg1 a b) a b := by
  refine ⟨hw.hs1.maxDim_le, hw.hs1.dim_le_cfg, hw.hs1.cfg_valid, hw.hs1.outLimbs_le, ?_, ?_⟩
  · rw [hw.hoff0, Nat.add_zero]; exact le_rfl
  · exact lt_of_le_of_lt hw.tightS_le hw.hs1.space_lt

/-- **One-Line Host Region Lift + Bit-for-Bit `compArena` Isolation:**
Lifts ANY frozen `W6*` `Cps` trace at tight budget `w14TightS maxDim cfg1 a b` onto host `S`
AND proves every byte in `compArena` (`[caPtr heap1 0, caPtr heap1 COMP_ARENA_BYTES)`) is untouched! -/
theorem w14_tight_lift_host {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s t : State} {st cy : Nat}
    (hcps : Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k (w14TightS maxDim cfg1 a b) a b)) s t st cy) :
    let heap1 := w6Heap cfg1 p k a b
    Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s t st cy ∧
    (∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      t.getMem (BitVec.ofNat 64 addr) = s.getMem (BitVec.ofNat 64 addr)) := by
  intro heap1
  have hS_le : w14TightS maxDim cfg1 a b ≤ S := hw.tightS_le
  have hfix_le := w6FixedSpaceBits_mono cfg1 (a := a) (b := b) hkp hp
  have hsub : RegionsSub (w6ExtRegs cfg1 p k (w14TightS maxDim cfg1 a b) a b) (w6ExtRegs cfg1 p k S a b) := by
    rw [w6ExtRegs_zero cfg1 hw.hoff0, w6ExtRegs_zero cfg1 hw.hoff0]
    intro addr width h
    simp only [dimensionRegions, MemoryRegions.permits, Bool.or_eq_true] at h ⊢
    rcases h with (h | h) | h
    · left; left; exact h
    · left; right; exact h
    · right
      simp only [regionContains, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, Nat.le_trans h.2 (by omega)⟩
  have hdata : (w6Image cfg1).data = [] := (w6Image_patched cfg1).data_empty
  obtain ⟨hcpsH, hframe⟩ := region_monotone_frame hdata hsub hcps
  refine ⟨hcpsH, fun addr hlo hhi => hframe (BitVec.ofNat 64 addr) ?_⟩
  rw [w6ExtRegs_zero cfg1 hw.hoff0]
  have hmax : maxDim ≤ 1024 := hw.hs1.maxDim_le
  have hin : inputLimbs maxDim ≤ 5 := (CellAbi64.widths maxDim hmax).2.1
  have hout : outputLimbs maxDim a b ≤ 9 := hw.hs1.outLimbs_le
  have hmm : maxDim * maxDim ≤ 1024 * 1024 := Nat.mul_le_mul hmax hmax
  have hdiff_in : inputBytes maxDim maxDim - inputBytes p k ≤ 41943040 := by
    unfold inputBytes
    have h1 : maxDim * maxDim * inputLimbs maxDim ≤ 1024 * 1024 * 5 := Nat.mul_le_mul hmm hin
    omega
  have hdiff_out : outputBytes maxDim maxDim a b - outputBytes p k a b ≤ 73728 := by
    unfold outputBytes
    have h1 : maxDim * outputLimbs maxDim a b ≤ 1024 * 9 := Nat.mul_le_mul hmax hout
    rw [Nat.mul_assoc 8 maxDim]; omega
  have hdiff_fix : fixedSpaceBits maxDim maxDim (w6Image cfg1) a b -
      fixedSpaceBits p k (w6Image cfg1) a b ≤ 8 * 42016768 := by
    unfold fixedSpaceBits
    omega
  have hscr_tight : (w14TightS maxDim cfg1 a b - fixedSpaceBits p k (w6Image cfg1) a b) / 8 ≤
      w6TotalScratchBytes + 42016769 := by
    unfold w14TightS; omega
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hlt64 : addr < 2 ^ 64 := by
    have hsp := hw.w14_space_lt hkp hp
    unfold caPtr at hhi
    unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp
    omega
  apply outsideRegions_of_above (bound := heap1 + (w14TightS maxDim cfg1 a b - fixedSpaceBits p k (w6Image cfg1) a b) / 8)
  · simp only [dimensionRegions]; rw [hheap_eq]; unfold riscvDimensionOutputBase; omega
  · simp only [dimensionRegions]; rw [hheap_eq]; omega
  · simp only [dimensionRegions]; rw [hheap_eq]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    have hlo' : heap1 + 297175005960 ≤ addr := by
      unfold caPtr at hlo; rw [ca_base_off_val] at hlo; exact hlo
    have hscr' : (w14TightS maxDim cfg1 a b - fixedSpaceBits p k (w6Image cfg1) a b) / 8 ≤ 297132359760 + 621240 + 42016769 := by
      unfold w6TotalScratchBytes at hscr_tight
      have hsc : CellLayout64.scratchBytes = 297132359760 := by decide
      rw [hsc, w6_extra_bytes_val] at hscr_tight
      exact hscr_tight
    exact Nat.le_of_lt (lt_of_le_of_lt (Nat.add_le_add_left hscr' heap1) (lt_of_lt_of_le (Nat.add_lt_add_left (by decide) heap1) hlo'))

/-- `W14ExtraPreservedCore heap s t []` + `slot[0..2]` preserved implies `W6FramePreserved heap sp s t`
for EVERY stack depth `sp ≤ 6`! -/
theorem W14ExtraPreservedCore.toFramePreserved {heap sp : Nat} {s t : State}
    (hsp : sp ≤ W6_STACK_FRAMES)
    (hslots : ∀ slot ∈ ([0, 1, 2] : List Nat), t.getMem (slotAddress heap slot) = s.getMem (slotAddress heap slot))
    (hcore : W14ExtraPreservedCore heap s t []) :
    W6FramePreserved heap sp s t := by
  refine ⟨hslots, fun off _ hmod hcase => hcore off ?_ hmod (fun _ hc => nomatch hc)⟩
  rcases hcase with h1 | h2 | h3
  · left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
    rcases h1 with rfl|rfl|rfl|rfl|rfl <;> decide
  · left
    have h1 : W6_LOGD_OFF = 1280 := rfl
    have h2' : W6_STACK_OFF = 512 := rfl
    have h3' : W6_FRAME_WORDS = 16 := rfl
    have h4' : W6_STACK_FRAMES = 6 := rfl
    rw [h2', h3'] at h2
    rw [h4'] at hsp
    rw [h1]
    omega
  · exact Or.inr h3

/-- `W14ExtraPreservedCore heap s t []` preserves `W6CEValid` for all `beta ≤ 180`! -/
theorem W14ExtraPreservedCore.ceValid {heap beta : Nat} {s t : State}
    (hcore : W14ExtraPreservedCore heap s t []) (hbeta : beta ≤ 180)
    (hce : W6CEValid s heap beta) : W6CEValid t heap beta := fun r hr1 hr2 => by
  unfold w6CEAddr
  have h1 := hcore (W6_CE_OFF + r * 8)
    (Or.inr ⟨by have : W6_CE_OFF = 9480 := rfl; omega, by have : W6_CE_OFF = 9480 := rfl; have : W6_B_OFF = 10928 := rfl; omega⟩)
    (by have : W6_CE_OFF = 9480 := rfl; omega)
    (fun _ hc => nomatch hc)
  exact h1.trans (hce r hr1 hr2)

/-! ## Section 3: `W6ApproxSVP` at `pos = 0` → Short Vector & Host State Restoration Bridges -/

/-- At `pos = 0, s = k'`, `projectedNormSq st.b 0 k' u` equals the exact Euclidean squared norm
`squaredNorm (u * st.b)`! -/
theorem projectedNormSq_zero_eq_squaredNorm {k' : Nat} {b : Hex.Matrix Int k' k'}
    (hind : b.independent) (hk1 : 1 ≤ k') (u : Fin k' → Int) :
    (projectedNormSq b 0 (0 + k') (fun i => u ⟨i.1, by have := i.isLt; omega⟩) : ℝ) =
      ((squaredNorm (fun col : Fin k' => ∑ r : Fin k', u r * (b.row r)[col]) : Int) : ℝ) := by
  let wVec : _root_.Vector Int k' := _root_.Vector.ofFn fun col : Fin k' => ∑ r : Fin k', u r * (b.row r)[col]
  let wRat : _root_.Vector Rat k' := Submission.W6.EuclidMath.castVec wVec
  have hwRat : ∀ col : Fin k', wRat[col] = ∑ r : Fin k', (u r : Rat) * (Submission.W6.EuclidMath.castRow b r)[col] := fun col => by
    simp only [wRat, wVec, Submission.W6.EuclidMath.castVec, Submission.W6.EuclidMath.castRow,
      Fin.getElem_fin, _root_.Vector.getElem_map, _root_.Vector.getElem_ofFn, Int.cast_sum, Int.cast_mul]
  have h1 : wRat.normSq = Submission.W6.EuclidMath.gsProjNormSq b 0 wRat :=
    Submission.W6.EuclidMath.normSq_eq_gsProjNormSq_zero hind (fun r => (u r : Rat)) wRat hwRat
  have h2 : Submission.W6.EuclidMath.gsProjNormSq b 0 wRat =
      projectedNormSq b 0 (0 + k') (fun i => u ⟨i.1, by have := i.isLt; omega⟩) :=
    Submission.W6.EuclidMath.gsProjNormSq_eq_projectedNormSq hind 0 k' hk1 (by omega) u wRat (by
      intro col; simpa only [Nat.zero_add] using hwRat col)
  have h3 : wRat.normSq = (squaredNorm (fun col : Fin k' => ∑ r : Fin k', u r * (b.row r)[col]) : Rat) := by
    rw [Submission.W6.EuclidMath.castVec_normSq]
    unfold squaredNorm
    rw [_root_.Vector.normSq, HexMatrixTheory.dotProduct_eq]
    simp only [dotProduct, HexMatrixTheory.vectorEquiv_apply, wVec, _root_.Vector.getElem_ofFn, Fin.getElem_fin, sq]
  have hq : projectedNormSq b 0 (0 + k') (fun i => u ⟨i.1, by have := i.isLt; omega⟩) =
      (squaredNorm (fun col : Fin k' => ∑ r : Fin k', u r * (b.row r)[col]) : Rat) :=
    h2.symm.trans (h1.symm.trans h3)
  exact_mod_cast hq

private theorem row0_memLattice {k' : Nat} (b : Hex.Matrix Int k' k') (hk1 : 1 ≤ k') :
    Hex.Matrix.memLattice b (b.row ⟨0, hk1⟩) := by
  let e0 : _root_.Vector Int k' := _root_.Vector.ofFn fun i : Fin k' => if i.1 = 0 then 1 else 0
  refine ⟨e0, ?_⟩
  apply _root_.Vector.ext
  intro col hcol
  change (e0 * b)[(⟨col, hcol⟩ : Fin k')] = (b.row ⟨0, hk1⟩)[col]
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq]
  change (∑ j : Fin k', HexMatrixTheory.vectorEquiv (b.col ⟨col, hcol⟩) j * HexMatrixTheory.vectorEquiv e0 j) = (b.row ⟨0, hk1⟩)[col]
  simp only [HexMatrixTheory.vectorEquiv_apply]
  rw [Finset.sum_eq_single ⟨0, hk1⟩]
  · simp only [e0, Fin.getElem_fin, _root_.Vector.getElem_ofFn, ↓reduceIte, mul_one]
    have h0 := Hex.Matrix.getElem_col b ⟨col, hcol⟩ ⟨0, hk1⟩
    have h1 := Hex.Matrix.getElem_row b ⟨0, hk1⟩ ⟨col, hcol⟩
    simpa only [Fin.getElem_fin] using h0.trans h1.symm
  · intro j _ hj; have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [e0, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem colComb_memLattice_fromBasis {k' : Nat} (Z : Basis k') (c : Fin k' → Int) :
    Hex.Matrix.memLattice (LLLInputBasis.fromBasis Z)
      (_root_.Vector.ofFn fun i : Fin k' => ∑ j : Fin k', Z i j * c j) := by
  refine ⟨_root_.Vector.ofFn c, ?_⟩
  apply _root_.Vector.ext
  intro i hi
  change ((_root_.Vector.ofFn c) * LLLInputBasis.fromBasis Z)[(⟨i, hi⟩ : Fin k')] =
    (_root_.Vector.ofFn fun i : Fin k' => ∑ j : Fin k', Z i j * c j)[i]
  rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq]
  change (∑ j : Fin k', HexMatrixTheory.vectorEquiv ((LLLInputBasis.fromBasis Z).col ⟨i, hi⟩) j * HexMatrixTheory.vectorEquiv (_root_.Vector.ofFn c) j) = _
  simp only [HexMatrixTheory.vectorEquiv_apply, _root_.Vector.getElem_ofFn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Hex.Matrix.getElem_col, ← HexMatrixTheory.matrixEquiv_apply, LLLInputBasis.matrix_fromBasis]
  simp only [Matrix.transpose_apply, _root_.Vector.getElem_ofFn, Fin.getElem_fin]

/-- Extract an exact `(1 + 1/16384)`-approximate shortest nonzero lattice vector `v = Z *ᵥ z`
and strict coordinate bound `|v_j| < 2^57` from `W6ApproxSVP stOut 0 k'`! -/
theorem w14_nested_approxSVP_to_short {k' : Nat} (hk1 : 1 ≤ k')
    (Z : Basis k') (hZdet : Z.det ≠ 0) (hZtri : Z.IsUpperTriangular)
    (hZbd : ∀ i j : Fin k', |Z i j| < (2 : Int) ^ 56)
    (stOut : Core.State k' k') (hbdry : TargetBounds.Boundary stOut)
    (hlat : ∀ w, Hex.Matrix.memLattice stOut.b w ↔ Hex.Matrix.memLattice (LLLInputBasis.fromBasis Z) w)
    (hsvp : W6ApproxSVP stOut 0 k') :
    let v : Fin k' → Int := fun i => (stOut.b.row ⟨0, hk1⟩)[i]
    (∃ z : Fin k' → Int, (∃ r : Fin k', z r ≠ 0) ∧ (∀ i : Fin k', v i = ∑ j : Fin k', Z i j * z j)) ∧
    (∀ c : Fin k' → Int, (∃ r : Fin k', c r ≠ 0) →
      ((squaredNorm v : Int) : ℝ) ≤
        (1 + (1 : ℝ) / 16384) * ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * c j) : Int) : ℝ)) ∧
    (∀ j : Fin k', |v j| < (2 : Int) ^ 57) := by
  intro v
  have hD0 : ((D stOut ⟨0, by omega⟩ : Int) : ℝ) = 1 := by
    rw [gramDet_zero_eq_one hbdry]; norm_num
  have hD1 : ((D stOut ⟨1, by omega⟩ : Int) : ℝ) = ((squaredNorm v : Int) : ℝ) :=
    (gramDet_one_eq_squaredNorm hbdry hk1).symm
  have hD1_pos : (0 : Int) < squaredNorm v := by
    have hp : (0 : ℝ) < ((D stOut ⟨1, by omega⟩ : Int) : ℝ) := by
      exact_mod_cast (hbdry.determinant ⟨1, by omega⟩).1
    rw [hD1] at hp; exact_mod_cast hp
  have hv_mem : InLattice Z v :=
    LLLInputBasis.memLattice_to_input Z (stOut.b.row ⟨0, hk1⟩) ((hlat _).mp (row0_memLattice stOut.b hk1))
  obtain ⟨z, hz_eq⟩ := hv_mem
  have hz_nz : ∃ r : Fin k', z r ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hv0 : ∀ i : Fin k', v i = 0 := fun i => by
      rw [hz_eq i]; exact Finset.sum_eq_zero fun j _ => by rw [hall j, mul_zero]
    have hsq0 : squaredNorm v = 0 := by
      unfold squaredNorm; exact Finset.sum_eq_zero fun i _ => by rw [hv0 i]; norm_num
    omega
  have hsvp_all : ∀ c : Fin k' → Int, (∃ r : Fin k', c r ≠ 0) →
      ((squaredNorm v : Int) : ℝ) ≤
        (1 + (1 : ℝ) / 16384) * ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * c j) : Int) : ℝ) := by
    intro c hc_nz
    let wVec : _root_.Vector Int k' := _root_.Vector.ofFn fun i : Fin k' => ∑ j : Fin k', Z i j * c j
    have hw_nz : ∃ i : Fin k', wVec[i] ≠ 0 := by
      by_contra hw0
      push_neg at hw0
      have hmul0 : Z.mulVec c = 0 := by
        funext i; change ∑ j : Fin k', Z i j * c j = 0
        have := hw0 i; simpa only [wVec, Fin.getElem_fin, _root_.Vector.getElem_ofFn] using this
      have hadj := congrArg (fun x => Z.adjugate.mulVec x) hmul0
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at hadj
      obtain ⟨r, hr⟩ := hc_nz
      have hrc := congrFun hadj r
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hrc
      exact absurd (mul_eq_zero.mp hrc) (by push_neg; exact ⟨hZdet, hr⟩)
    obtain ⟨uVec, hu_eq⟩ := (hlat wVec).mpr (colComb_memLattice_fromBasis Z c)
    have hu_nz : ∃ r : Fin k', uVec[r] ≠ 0 := by
      by_contra hu0
      push_neg at hu0
      obtain ⟨i, hi⟩ := hw_nz
      have hwi : wVec[i] = 0 := by
        have hwi_eq : (uVec * stOut.b)[i] = wVec[i] := congrArg (fun w : _root_.Vector Int k' => w[i]) hu_eq
        rw [← hwi_eq, Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq]
        exact Finset.sum_eq_zero fun j _ => by simp only [HexMatrixTheory.vectorEquiv_apply, hu0 j, mul_zero]
      exact hi hwi
    have hbound := hsvp (by omega) (fun r => uVec[r]) hu_nz
    rw [hD0, div_one, hD1, projectedNormSq_zero_eq_squaredNorm hbdry.independent hk1 (fun r => uVec[r])] at hbound
    have hcomb_eq : (fun col : Fin k' => ∑ r : Fin k', uVec[r] * (stOut.b.row r)[col]) =
        (fun i : Fin k' => ∑ j : Fin k', Z i j * c j) := by
      funext col
      have hci := congrArg (fun w : _root_.Vector Int k' => w[col]) hu_eq
      change (uVec * stOut.b)[col] = wVec[col] at hci
      rw [Hex.Matrix.getElem_vecMul, HexMatrixTheory.dotProduct_eq] at hci
      simp only [wVec, Fin.getElem_fin, _root_.Vector.getElem_ofFn] at hci
      change (∑ r : Fin k', HexMatrixTheory.vectorEquiv (stOut.b.col col) r * HexMatrixTheory.vectorEquiv uVec r) =
        ∑ j : Fin k', Z col j * c j at hci
      rw [← hci]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [HexMatrixTheory.vectorEquiv_apply, Hex.Matrix.getElem_row, Hex.Matrix.getElem_col, mul_comm]
    rw [hcomb_eq] at hbound
    exact hbound
  have hv_bd : ∀ j : Fin k', |v j| < (2 : Int) ^ 57 := by
    let e0 : Fin k' → Int := fun r => if r.1 = 0 then 1 else 0
    have he0_nz : ∃ r : Fin k', e0 r ≠ 0 := ⟨⟨0, hk1⟩, by simp [e0]⟩
    have hle := hsvp_all e0 he0_nz
    have hZe0 : ∀ i : Fin k', (∑ j : Fin k', Z i j * e0 j) = if i.1 = 0 then Z ⟨0, hk1⟩ ⟨0, hk1⟩ else 0 := fun i => by
      rw [Finset.sum_eq_single ⟨0, hk1⟩]
      · simp only [e0, ↓reduceIte, mul_one]
        by_cases hi0 : i.1 = 0
        · rw [if_pos hi0]; congr 1; exact Fin.ext hi0
        · rw [if_neg hi0]; exact hZtri (show (⟨0, hk1⟩ : Fin k') < i by exact Fin.mk_lt_mk.mpr (by omega))
      · intro j _ hj; have hne : j.1 ≠ 0 := fun h => hj (Fin.ext h); simp [e0, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsq_e0 : squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * e0 j) = (Z ⟨0, hk1⟩ ⟨0, hk1⟩) ^ 2 := by
      unfold squaredNorm
      rw [Finset.sum_eq_single ⟨0, hk1⟩]
      · dsimp only; rw [hZe0 ⟨0, hk1⟩, if_pos rfl]
      · intro i _ hi; have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h); dsimp only; rw [hZe0 i, if_neg hne]; norm_num
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsq_e0] at hle
    have hZ00 : |(Z ⟨0, hk1⟩ ⟨0, hk1⟩ : ℝ)| < (2 : ℝ) ^ (56 : Nat) := by
      exact_mod_cast hZbd ⟨0, hk1⟩ ⟨0, hk1⟩
    have hZ00_sq : ((Z ⟨0, hk1⟩ ⟨0, hk1⟩ : Int) : ℝ) ^ 2 < ((2 : ℝ) ^ (56 : Nat)) ^ 2 := by
      rw [← sq_abs]
      nlinarith [abs_nonneg ((Z ⟨0, hk1⟩ ⟨0, hk1⟩ : Int) : ℝ)]
    intro j
    have hsingle : (v j) ^ 2 ≤ squaredNorm v :=
      Finset.single_le_sum (fun i _ => sq_nonneg (v i)) (Finset.mem_univ j)
    have hsingleR : ((v j : Int) : ℝ) ^ 2 ≤ ((squaredNorm v : Int) : ℝ) := by exact_mod_cast hsingle
    have hvsq_lt : ((v j : Int) : ℝ) ^ 2 < ((2 : ℝ) ^ (57 : Nat)) ^ 2 := by
      have hcast : (((Z ⟨0, hk1⟩ ⟨0, hk1⟩) ^ 2 : Int) : ℝ) = ((Z ⟨0, hk1⟩ ⟨0, hk1⟩ : Int) : ℝ) ^ 2 := by push_cast; rfl
      rw [hcast] at hle
      have h1 : ((v j : Int) : ℝ) ^ 2 < (1 + (1 : ℝ) / 16384) * ((2 : ℝ) ^ (56 : Nat)) ^ 2 := by
        have hpos : (0 : ℝ) < 1 + (1 : ℝ) / 16384 := by norm_num
        nlinarith
      have h2 : (1 + (1 : ℝ) / 16384) * ((2 : ℝ) ^ (56 : Nat)) ^ 2 < ((2 : ℝ) ^ (57 : Nat)) ^ 2 := by norm_num
      linarith
    have hvabsR : |(v j : ℝ)| < (2 : ℝ) ^ (57 : Nat) := by
      rw [← sq_abs] at hvsq_lt
      nlinarith [abs_nonneg ((v j : Int) : ℝ)]
    exact_mod_cast hvabsR
  exact ⟨⟨z, hz_nz, hz_eq⟩, hsvp_all, hv_bd⟩

/-- `TargetBounds.Boundary st` transfers directly to `Core.initial st.b` (since both have identical
`b` and `d`!) — discharging `w6_initializer_safe_of_boundary` on host restoration! -/
theorem targetBounds_boundary_initial_of_boundary {n : Nat} {st : Core.State n n}
    (h : TargetBounds.Boundary st) : TargetBounds.Boundary (Core.initial st.b) := by
  have hd_eq : ∀ i : Nat, LLLBounds.dAt (Core.initial st.b) i = LLLBounds.dAt st i := fun i => by
    unfold LLLBounds.dAt
    split_ifs with hi
    · have h1 := (Core.initial_valid st.b).d_eq i hi
      have h2 := h.valid.d_eq i hi
      exact_mod_cast h1.trans h2.symm
    · rfl
  refine ⟨Core.initial_valid st.b, h.independent, ?_, h.rows⟩
  have hd_fun : LLLBounds.dAt (Core.initial st.b) = LLLBounds.dAt st := funext hd_eq
  rw [hd_fun]
  exact h.gram

/-- `Controller64.NativeView h (Core.initial st.b)` implies `Controller64.NativeView h st`
whenever `st.Valid` (recovering the EXACT same `st` after host `Init(n)` with ZERO ripple!). -/
theorem nativeView_of_initial {n : Nat} {h : Initializer64.Heap} {st : Core.State n n}
    (hval : st.Valid) (hv : Controller64.NativeView h (Core.initial st.b)) :
    Controller64.NativeView h st := by
  refine ⟨hv.basis, fun i j hji => ?_, fun i => ?_⟩
  · rw [hv.coefficient i j hji]
    exact ((Core.initial_valid st.b).ν_eq i.1 j.1 i.2 j.2 hji).trans (hval.ν_eq i.1 j.1 i.2 j.2 hji).symm
  · rw [hv.determinant i]
    exact_mod_cast ((Core.initial_valid st.b).d_eq i.1 i.2).trans (hval.d_eq i.1 i.2).symm

/-! ## Section 4: Entry Trampoline, Host Fast Path & Modular In-Place Nested Loop Specs -/

private theorem nested_pcAt_br (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(4096 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 4096) :
    pcAt a + signExtend13 (relBranchOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend13_rel hlo hhi

private theorem nested_pcAt_jl (base : Nat) {a fromIdx toIdx : Nat} (ha : a = base + fromIdx)
    (hlo : -(1048576 : Int) ≤ 4 * ((toIdx : Int) - (fromIdx : Int)))
    (hhi : 4 * ((toIdx : Int) - (fromIdx : Int)) < 1048576) :
    pcAt a + signExtend21 (relJalOff fromIdx toIdx) = pcAt (base + toIdx) := by
  rw [ha]; exact pcAt_add_signExtend21_rel hlo hhi

private theorem w14JalAbs_pc_eq {cur target : Nat} (hcur : cur ≤ 100000) (htgt : target ≤ 100000) :
    pcAt cur + signExtend21 (relJalOff cur target) = pcAt target := by
  have h1 := pcAt_add_signExtend21_rel (base := 0) (fromIdx := cur) (toIdx := target) (by omega) (by omega)
  simpa only [Nat.zero_add] using h1

private theorem ca_guard_extra_bv :
    (((BitVec.ofNat 20 10412).zeroExtend 32 <<< 12).signExtend 64) +
      signExtend12 (BitVec.ofInt 12 (-1352)) = BitVec.ofNat 64 (W6_EXTRA_BYTES + CA_GUARD_BYTES) := by
  rw [ca_guard_plus_extra_val]; decide

private theorem ca_host_save_bv :
    (((BitVec.ofNat 20 22472).zeroExtend 32 <<< 12).signExtend 64) =
      BitVec.ofNat 64 CA_HOST_SAVE_OFF := by
  unfold CA_HOST_SAVE_OFF; decide

private theorem ca_b_block_bv :
    (((BitVec.ofNat 20 1230).zeroExtend 32 <<< 12).signExtend 64) =
      BitVec.ofNat 64 CA_B_BLOCK_OFF := by
  unfold CA_B_BLOCK_OFF; decide

private theorem ca_yukon_in_bv :
    (((BitVec.ofNat 20 890).zeroExtend 32 <<< 12).signExtend 64) =
      BitVec.ofNat 64 CA_YUKON_IN_OFF := by
  unfold CA_YUKON_IN_OFF; decide

private theorem ca_comp_scr_bv :
    (((BitVec.ofNat 20 973).zeroExtend 32 <<< 12).signExtend 64) =
      BitVec.ofNat 64 CA_COMP_SCR_OFF := by
  unfold CA_COMP_SCR_OFF; decide

private theorem ca_yukon_out_bv :
    (((BitVec.ofNat 20 963).zeroExtend 32 <<< 12).signExtend 64) =
      BitVec.ofNat 64 CA_YUKON_OUT_OFF := by
  unfold CA_YUKON_OUT_OFF; decide

private theorem basis_base16_bv :
    (((BitVec.ofNat 20 105600).zeroExtend 32 <<< 12).signExtend 64) +
      signExtend12 (672 : BitVec 12) = BitVec.ofNat 64 (Kind.basis.base + 16) := by
  decide

/-- Execute the 1-instruction `w14TrampCode` at `entryBase → entryBase + w14OffEntryLoop` (`1` step). -/
theorem w14_tramp_at {regions : MemoryRegions} {image : Image} {entryBase : Nat} {s : State}
    (hsl : SliceAt image (entryBase + w14OffTramp) w14TrampCode)
    (hpc : s.pc = pcAt entryBase) :
    ∃ t : State,
      Cps image (some regions) s t 1 1 ∧
      t.pc = pcAt (entryBase + w14OffEntryLoop) ∧
      t.mem = s.mem ∧
      (∀ r, t.getReg r = s.getReg r) := by
  have hf := fetch_of_slice hsl (k := 0) (by decide) (by simpa only [w14OffTramp, Nat.add_zero] using hpc)
  obtain ⟨t, rt, hpt, hmt, hrt⟩ := step_j_ex (regions := regions) hf hpc
    (nested_pcAt_jl entryBase (fromIdx := w14OffTramp) (toIdx := w14OffEntryLoop)
      (by unfold w14OffTramp; omega) (by decide) (by decide))
  exact ⟨t, guardedRuns_to_cps rt, hpt, hmt, hrt⟩

private theorem nested_static_eq (e idx : Nat) (hidx : idx < 146)
    (h75 : idx ≠ 75) (h76 : idx ≠ 76) (h81 : idx ≠ 81) (h133 : idx ≠ 133) :
    (w14NestedHandlerCode e)[idx]'(by rw [w14NestedHandlerCode_length]; omega) =
      (w14NestedHandlerCode 0)[idx]'(by rw [w14NestedHandlerCode_length]; omega) :=
  w14NestedHandlerCode_getElem_static e idx hidx h75 h76 h81 h133

/-- Execute the host fast path of `w14NestedHandlerCode` when `CTRL_NESTED == 0` (`2` steps):
jumps cleanly to `entryBase + w14OffEntryLoop + 146` (`w14StagesCode`), preserving all memory and `x28, x29, x30`. -/
theorem w14_nested_handler_host_at {maxDim S a b p k : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hsl : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    {s : State}
    (hpc : s.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop))
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hnest0 : s.getMem (w6CtrlAddr (w6Heap cfg1 p k a b) CTRL_NESTED) = 0#64) :
    ∃ t : State,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s t 2 2 ∧
      t.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 146) ∧
      t.mem = s.mem ∧
      (∀ r, r ≠ .x2 → t.getReg r = s.getReg r) := by
  let heap1 := w6Heap cfg1 p k a b
  let regs := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  have hregs_eq : regs = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hbuf_ctrl : BufOk regs (w6Image cfg1) (heap1 + W6_BASE_OFF + 208) 1 false := by
    rw [hregs_eq]
    have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
      unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
    rw [hheap_eq, Nat.add_assoc]
    exact w14_scratch_bufOk (hw.w14_scratch_le hkp hp) (by decide)
      (by unfold W6_BASE_OFF w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_BASE_OFF CA_GUARD_BYTES COMP_ARENA_BYTES CellLayout64.scratchBytes; decide)
      (by rw [← hheap_eq]; exact hw.w14_space_lt hkp hp)
  have hf0 := fetch_of_slice hsl (k := 0) (by rw [w14NestedHandlerCode_length]; decide) (by simpa only [Nat.add_zero] using hpc)
  have hf0' : fetch (w6Image cfg1) s = some (.base (.LD .x2 .x28 (208 : BitVec 12))) := by
    rw [nested_static_eq (w14EntryBase cfg1) 0 (by decide) (by decide) (by decide) (by decide) (by decide)] at hf0; exact hf0
  obtain ⟨s1, r1, hp1, hm1, hx2_1, hr1⟩ := step_ld_buf_ex (regions := regs) hf0' hpc hbuf_ctrl (i := 0) (by decide)
    (by rw [hx28, Nat.mul_zero, Nat.add_zero]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hx2_zero : s1.getReg .x2 = 0#64 := by
    rw [hx2_1, Nat.mul_zero, Nat.add_zero]
    unfold rdW; rw [show BitVec.ofNat 64 (heap1 + W6_BASE_OFF + 208) = w6CtrlAddr heap1 CTRL_NESTED by
      rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_NESTED; rfl]
    exact hnest0
  have hf1 := fetch_of_slice hsl (k := 1) (by rw [w14NestedHandlerCode_length]; decide) hp1
  have hf1' : fetch (w6Image cfg1) s1 = some (.base (.BEQ .x2 .x0 (relBranchOff 1 146))) := by
    rw [nested_static_eq (w14EntryBase cfg1) 1 (by decide) (by decide) (by decide) (by decide) (by decide)] at hf1; exact hf1
  obtain ⟨t, r2, hpt, hmt, hrt⟩ := step_beq_taken_ex (regions := regs) hf1' hp1
    (by rw [hx2_zero, Compressor.Common.getReg_x0])
    (nested_pcAt_br base (fromIdx := 1) (toIdx := 146) rfl (by decide) (by decide))
  exact ⟨t, guardedRuns_to_cps (r1.thenDo r2), hpt, hmt.trans hm1, fun r hr => (hrt r).trans (hr1 r hr)⟩

/-- Generic 160-word (`1280 B`) copy loop spec covering BOTH `w14NestedHandlerCode[19..25]`
(`w6Base1 → saveBase`, `srcReg = x26, dstReg = x25`) and `w14NestedHandlerCode[113..119]`
(`saveBase → w6Base1`, `srcReg = x25, dstReg = x26`)! -/
private theorem w14_inplace_copy160_loop_at {regions : MemoryRegions} {image : Image}
    {base loopIdx srcPtr dstPtr : Nat} {srcReg dstReg : Reg} {s : State}
    (hsrc_ne : srcReg ≠ .x5 ∧ srcReg ≠ .x6 ∧ srcReg ≠ .x7 ∧ srcReg ≠ .x11)
    (hdst_ne : dstReg ≠ .x5 ∧ dstReg ≠ .x6 ∧ dstReg ≠ .x7 ∧ dstReg ≠ .x11)
    (hdisj : srcPtr + 1280 ≤ dstPtr ∨ dstPtr + 1280 ≤ srcPtr)
    (hsrcBuf : BufOk regions image srcPtr 160 false)
    (hdstBuf : BufOk regions image dstPtr 160 true)
    (hf0 : ∀ st, st.pc = pcAt (base + loopIdx) →
      fetch image st = some (.base (.BGEU .x5 .x6 (relBranchOff loopIdx (loopIdx + 7)))))
    (hf1 : ∀ st, st.pc = pcAt (base + (loopIdx + 1)) →
      fetch image st = some (.base (.ADD .x7 srcReg .x5)))
    (hf2 : ∀ st, st.pc = pcAt (base + (loopIdx + 2)) →
      fetch image st = some (.base (.LD .x11 .x7 (0 : BitVec 12))))
    (hf3 : ∀ st, st.pc = pcAt (base + (loopIdx + 3)) →
      fetch image st = some (.base (.ADD .x7 dstReg .x5)))
    (hf4 : ∀ st, st.pc = pcAt (base + (loopIdx + 4)) →
      fetch image st = some (.base (.SD .x7 .x11 (0 : BitVec 12))))
    (hf5 : ∀ st, st.pc = pcAt (base + (loopIdx + 5)) →
      fetch image st = some (.base (.ADDI .x5 .x5 (8 : BitVec 12))))
    (hf6 : ∀ st, st.pc = pcAt (base + (loopIdx + 6)) →
      fetch image st = some (.base (.JAL .x0 (relJalOff (loopIdx + 6) loopIdx))))
    (hpc : s.pc = pcAt (base + loopIdx))
    (hx5 : s.getReg .x5 = 0#64)
    (hx6 : s.getReg .x6 = BitVec.ofNat 64 1280)
    (hsrc : s.getReg srcReg = BitVec.ofNat 64 srcPtr)
    (hdst : s.getReg dstReg = BitVec.ofNat 64 dstPtr) :
    ∃ sf : State,
      GuardedRunsLe regions image s sf (160 * 7 + 1) (160 * 7 + 1) ∧
      sf.pc = pcAt (base + (loopIdx + 7)) ∧
      (∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x11 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf dstPtr (dstPtr + 1280) ∧
      (∀ i < 160, rdW sf (dstPtr + 8 * i) = rdW s (srcPtr + 8 * i)) := by
  have hloop : ∀ m ≤ 160,
      ∃ st : State,
        GuardedRunsLe regions image s st (m * 7) (m * 7) ∧
        st.pc = pcAt (base + loopIdx) ∧
        st.getReg .x5 = BitVec.ofNat 64 (8 * m) ∧
        (∀ r, r ≠ .x5 → r ≠ .x7 → r ≠ .x11 → st.getReg r = s.getReg r) ∧
        MemOnlyIn s st dstPtr (dstPtr + 8 * m) ∧
        (∀ i < m, rdW st (dstPtr + 8 * i) = rdW s (srcPtr + 8 * i)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨s, GuardedRunsLe.of_exact (by intro f; simp [Execution.charge]), hpc,
        hx5, fun _ _ _ _ => rfl, MemOnlyIn.of_mem_eq rfl _ _, fun i hi => by omega⟩
    | succ m' ih =>
      intro hm_le
      obtain ⟨st, rst, hpc_st, hx5_st, hreg_st, hm_st, hval_st⟩ := ih (by omega)
      have hlt_bv : (st.getReg .x5).toNat < (st.getReg .x6).toNat := by
        rw [hx5_st, hreg_st .x6 (by decide) (by decide) (by decide), hx6,
            bv64_toNat_eq (by omega), bv64_toNat_eq (by decide)]
        omega
      obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regions) (hf0 st hpc_st) hpc_st hlt_bv
      have hpa1' : a1.pc = pcAt (base + (loopIdx + 1)) := by simpa only [Nat.add_assoc] using hpa1
      obtain ⟨a2, ra2, hpa2, hma2, hx7_2, hra2⟩ := step_add_ex (regions := regions) (hf1 a1 hpa1') hpa1' (by decide)
      have hpa2' : a2.pc = pcAt (base + (loopIdx + 2)) := by simpa only [Nat.add_assoc] using hpa2
      have hx7_src : a2.getReg .x7 = BitVec.ofNat 64 (srcPtr + 8 * m') := by
        rw [hx7_2, hra1 srcReg, hreg_st srcReg hsrc_ne.1 hsrc_ne.2.2.1 hsrc_ne.2.2.2, hsrc, hra1 .x5, hx5_st, bv64_add]
      obtain ⟨a3, ra3, hpa3, hma3, hx11_3, hra3⟩ := step_ld_buf_ex (regions := regions) (hf2 a2 hpa2') hpa2'
        hsrcBuf (i := m') (by omega) (by rw [hx7_src, sext12_zero, BitVec.add_zero]) (by decide)
      have hpa3' : a3.pc = pcAt (base + (loopIdx + 3)) := by simpa only [Nat.add_assoc] using hpa3
      obtain ⟨a4, ra4, hpa4, hma4, hx7_4, hra4⟩ := step_add_ex (regions := regions) (hf3 a3 hpa3') hpa3' (by decide)
      have hpa4' : a4.pc = pcAt (base + (loopIdx + 4)) := by simpa only [Nat.add_assoc] using hpa4
      have hx7_dst : a4.getReg .x7 = BitVec.ofNat 64 (dstPtr + 8 * m') := by
        rw [hx7_4, hra3 dstReg hdst_ne.2.2.2, hra2 dstReg hdst_ne.2.2.1, hra1 dstReg,
            hreg_st dstReg hdst_ne.1 hdst_ne.2.2.1 hdst_ne.2.2.2, hdst,
            hra3 .x5 (by decide), hra2 .x5 (by decide), hra1 .x5, hx5_st, bv64_add]
      obtain ⟨a5, ra5, hpa5, hw5, hfm5, hra5⟩ := step_sd_buf_ex (regions := regions) (hf4 a4 hpa4') hpa4'
        hdstBuf (i := m') (by omega) (by rw [hx7_dst, sext12_zero, BitVec.add_zero])
      have hpa5' : a5.pc = pcAt (base + (loopIdx + 5)) := by simpa only [Nat.add_assoc] using hpa5
      obtain ⟨a6, ra6, hpa6, hma6, hx5_6, hra6⟩ := step_addi_nat_ex (regions := regions) (hf5 a5 hpa5') hpa5'
        (by decide) (by rw [hra5 .x5, hra4 .x5 (by decide), hra3 .x5 (by decide), hra2 .x5 (by decide), hra1 .x5, hx5_st]) (by decide)
      have hpa6' : a6.pc = pcAt (base + (loopIdx + 6)) := by simpa only [Nat.add_assoc] using hpa6
      obtain ⟨a7, ra7, hpa7, hma7, hra7⟩ := step_j_ex (regions := regions) (hf6 a6 hpa6') hpa6'
        (nested_pcAt_jl base (fromIdx := loopIdx + 6) (toIdx := loopIdx) rfl (by omega) (by omega))
      have hma4_st : a4.mem = st.mem := hma4.trans (hma3.trans (hma2.trans hma1))
      have hma7_a5 : a7.mem = a5.mem := hma7.trans hma6
      have hx11_val : a4.getReg .x11 = rdW s (srcPtr + 8 * m') := by
        rw [hra4 .x11 (by decide), hx11_3,
            show rdW a2 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma2, hma1]]
        exact hm_st.rdW_eq (by have := hsrcBuf.lt_pow64; omega) (by rcases hdisj with h | h <;> [left; right] <;> omega)
      have r_step := rst.thenDo (GuardedRunsLe.of_exact ((((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7))
      refine ⟨a7, r_step.mono (by omega) (by omega), hpa7,
        by rw [hra7 .x5, hx5_6]; exact congrArg (BitVec.ofNat 64) (by simp only [BitVec.toNat_ofNat]; try omega),
        fun r h5 h7 h11 => (hra7 r).trans ((hra6 r h5).trans ((hra5 r).trans ((hra4 r h7).trans
          ((hra3 r h11).trans ((hra2 r h7).trans ((hra1 r).trans (hreg_st r h5 h7 h11))))))),
        ?_, ?_⟩
      · intro addr ha hdisj'
        rw [show rdW a7 addr = rdW a5 addr by unfold rdW MachineState.getMem; rw [hma7_a5]]
        rw [hfm5 addr ha (by rcases hdisj' with h | h <;> omega)]
        rw [show rdW a4 addr = rdW st addr by unfold rdW MachineState.getMem; rw [hma4_st]]
        exact hm_st.rdW_eq ha (by rcases hdisj' with h | h <;> [left; right] <;> omega)
      · intro i hi
        rw [show rdW a7 _ = rdW a5 _ by unfold rdW MachineState.getMem; rw [hma7_a5]]
        by_cases him : i = m'
        · subst him; exact hw5.trans hx11_val
        · rw [hfm5 _ (by have := hdstBuf.lt_pow64; omega) (by omega),
              show rdW a4 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hma4_st]]
          exact hval_st i (by omega)
  obtain ⟨st, rloop, hpc_st, hx5_st, hreg_st, hm_st, hval_st⟩ := hloop 160 le_rfl
  obtain ⟨sf, rex, hpsf, hmsf, hrsf⟩ := step_bgeu_taken_ex (regions := regions) (hf0 st hpc_st) hpc_st
    (by rw [hx5_st, hreg_st .x6 (by decide) (by decide) (by decide), hx6])
    (nested_pcAt_br base (fromIdx := loopIdx) (toIdx := loopIdx + 7) rfl (by omega) (by omega))
  refine ⟨sf, (rloop.thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega), hpsf,
    fun r h5 h7 h11 => (hrsf r).trans (hreg_st r h5 h7 h11),
    hm_st.trans (MemOnlyIn.of_mem_eq hmsf _ _),
    fun i hi => by rw [show rdW sf _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmsf]]; exact hval_st i hi⟩

/-- Transpose loop `w14NestedHandlerCode[44..57] → 58`: copies `inMat[c * k' + r]` (`ca_yukon_in + 8`)
to `dst[r * k' + c]` (`ca_comp_scr`), modifying ONLY `[dst, dst + 8 * k' * k')`! -/
private theorem w14_inplace_transpose_at {maxDim S a b p k k' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hk' : k' ≤ W14_MAX_Q)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    {s : State}
    (hpc : s.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 44))
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_YUKON_IN_OFF + 8))
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_COMP_SCR_OFF))
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 k')
    (hx13 : s.getReg .x13 = 0#64) :
    let heap1 := w6Heap cfg1 p k a b
    let inMat := caPtr heap1 CA_YUKON_IN_OFF + 8
    let scrPtr := caPtr heap1 CA_COMP_SCR_OFF
    ∃ sf : State,
      GuardedRunsLe (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) s sf
        (k' * (5 + k' * 10) + 1) (k' * (5 + k' * 11) + 1) ∧
      sf.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 58) ∧
      (∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf scrPtr (scrPtr + 8 * (k' * k')) ∧
      (∀ r < k', ∀ c < k', rdW sf (scrPtr + 8 * (r * k' + c)) = rdW s (inMat + 8 * (c * k' + r))) := by
  intro heap1 inMat scrPtr
  let regs := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  have hregs_eq : regs = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hsp_lt := hw.w14_space_lt hkp hp
  have hscr_le := hw.w14_scratch_le hkp hp
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk' hk'
  have hinBuf : BufOk regs (w6Image cfg1) inMat (k' * k') false := by
    rw [hregs_eq]
    have heq : inMat = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) (CA_YUKON_IN_OFF + 8) := by
      unfold inMat caPtr; rw [← hheap_eq]; omega
    rw [heq]
    exact w14_arena_bufOk hscr_le (by decide) (by unfold CA_YUKON_IN_OFF COMP_ARENA_BYTES; omega) (by rw [← hheap_eq]; exact hsp_lt)
  have hscrBuf : BufOk regs (w6Image cfg1) scrPtr (k' * k') true := by
    rw [hregs_eq]
    have heq : scrPtr = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) CA_COMP_SCR_OFF := by
      unfold scrPtr; rw [← hheap_eq]
    rw [heq]
    exact w14_arena_bufOk hscr_le (by decide) (by unfold CA_COMP_SCR_OFF COMP_ARENA_BYTES; omega) (by rw [← hheap_eq]; exact hsp_lt)
  have hdisj_is : inMat + 8 * (k' * k') ≤ scrPtr := by
    unfold inMat scrPtr caPtr CA_YUKON_IN_OFF CA_COMP_SCR_OFF; omega
  have hf : ∀ idx (h1 : 44 ≤ idx) (h2 : idx ≤ 57) (st : State), st.pc = pcAt (base + idx) →
      fetch (w6Image cfg1) st = some ((w14NestedHandlerCode 0)[idx]'(by rw [w14NestedHandlerCode_length]; omega)) := fun idx h1 h2 st hp => by
    have h := fetch_of_slice hslNest (k := idx) (by rw [w14NestedHandlerCode_length]; omega) hp
    rw [nested_static_eq (w14EntryBase cfg1) idx (by omega) (by omega) (by omega) (by omega) (by omega)] at h
    exact h
  have hrow_loop : ∀ r ≤ k',
      ∃ st : State,
        GuardedRunsLe regs (w6Image cfg1) s st (r * (5 + k' * 10)) (r * (5 + k' * 11)) ∧
        st.pc = pcAt (base + 44) ∧
        st.getReg .x10 = BitVec.ofNat 64 inMat ∧
        st.getReg .x11 = BitVec.ofNat 64 (scrPtr + 8 * (r * k')) ∧
        st.getReg .x12 = BitVec.ofNat 64 k' ∧
        st.getReg .x13 = BitVec.ofNat 64 r ∧
        (∀ reg, reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27 → st.getReg reg = s.getReg reg) ∧
        MemOnlyIn s st scrPtr (scrPtr + 8 * (r * k')) ∧
        (∀ r' < r, ∀ c < k', rdW st (scrPtr + 8 * (r' * k' + c)) = rdW s (inMat + 8 * (c * k' + r'))) := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨s, GuardedRunsLe.of_exact (by intro f; simp [Execution.charge]), hpc,
        hx10, by simpa only [Nat.zero_mul, Nat.mul_zero, Nat.add_zero] using hx11, hx12, hx13,
        fun _ _ => rfl, MemOnlyIn.of_mem_eq rfl _ _, fun _ h => by omega⟩
    | succ r' ih =>
      intro hr_le
      obtain ⟨st, rst, hpc_st, hx10_st, hx11_st, hx12_st, hx13_st, hcs_st, hm_st, hval_st⟩ := ih (by omega)
      have hlt_r : (st.getReg .x13).toNat < (st.getReg .x12).toNat := by
        rw [hx13_st, hx12_st, bv64_toNat_eq (by unfold W14_MAX_Q at hk'; omega), bv64_toNat_eq (by unfold W14_MAX_Q at hk'; omega)]
        omega
      obtain ⟨c0, rc0, hpc0, hmc0, hrc0⟩ := step_bgeu_nt_ex (regions := regs) (hf 44 (by decide) (by decide) st hpc_st) hpc_st hlt_r
      obtain ⟨c1, rc1, hpc1, hmc1, hx14_1, hrc1⟩ := step_addi_nat_ex (regions := regs) (hf 45 (by decide) (by decide) c0 hpc0) hpc0 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
      have hmc1_st : c1.mem = st.mem := hmc1.trans hmc0
      -- Inner column loop `c = 0..k'` at `46..55`
      have hcol_loop : ∀ c ≤ k',
          ∃ u : State,
            GuardedRunsLe regs (w6Image cfg1) c1 u (c * 10) (c * 11) ∧
            u.pc = pcAt (base + 46) ∧
            u.getReg .x10 = BitVec.ofNat 64 inMat ∧
            u.getReg .x11 = BitVec.ofNat 64 (scrPtr + 8 * (r' * k' + c)) ∧
            u.getReg .x12 = BitVec.ofNat 64 k' ∧
            u.getReg .x13 = BitVec.ofNat 64 r' ∧
            u.getReg .x14 = BitVec.ofNat 64 c ∧
            (∀ reg, reg = .x24 ∨ reg = .x25 ∨ reg = .x26 ∨ reg = .x27 → u.getReg reg = s.getReg reg) ∧
            MemOnlyIn c1 u (scrPtr + 8 * (r' * k')) (scrPtr + 8 * (r' * k' + c)) ∧
            (∀ c' < c, rdW u (scrPtr + 8 * (r' * k' + c')) = rdW s (inMat + 8 * (c' * k' + r'))) := by
        intro c
        induction c with
        | zero =>
          intro _
          refine ⟨c1, GuardedRunsLe.of_exact (by intro f; simp [Execution.charge]), hpc1,
            (hrc1 .x10 (by decide)).trans ((hrc0 .x10).trans hx10_st),
            by rw [hrc1 .x11 (by decide), hrc0 .x11, hx11_st, Nat.add_zero],
            (hrc1 .x12 (by decide)).trans ((hrc0 .x12).trans hx12_st),
            (hrc1 .x13 (by decide)).trans ((hrc0 .x13).trans hx13_st),
            hx14_1,
            fun reg hr => (hrc1 reg (by rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans ((hrc0 reg).trans (hcs_st reg hr)),
            MemOnlyIn.of_mem_eq rfl _ _, fun _ h => by omega⟩
        | succ c' ihc =>
          intro hc_le
          obtain ⟨u, ru, hpu, hu10, hu11, hu12, hu13, hu14, hucs, hmu, huval⟩ := ihc (by omega)
          have hlt_c : (u.getReg .x14).toNat < (u.getReg .x12).toNat := by
            rw [hu14, hu12, bv64_toNat_eq (by unfold W14_MAX_Q at hk'; omega), bv64_toNat_eq (by unfold W14_MAX_Q at hk'; omega)]
            omega
          obtain ⟨b1, rb1, hpb1, hmb1, hrb1⟩ := step_bgeu_nt_ex (regions := regs) (hf 46 (by decide) (by decide) u hpu) hpu hlt_c
          obtain ⟨b2, rb2, hpb2, hmb2, hx5_2, hrb2⟩ := step_mul_ex (regions := regs) (hf 47 (by decide) (by decide) b1 hpb1) hpb1 (by decide)
          obtain ⟨b3, rb3, hpb3, hmb3, hx5_3, hrb3⟩ := step_add_ex (regions := regs) (hf 48 (by decide) (by decide) b2 hpb2) hpb2 (by decide)
          obtain ⟨b4, rb4, hpb4, hmb4, hx5_4, hrb4⟩ := step_slli_ex (regions := regs) (hf 49 (by decide) (by decide) b3 hpb3) hpb3 (by decide)
          obtain ⟨b5, rb5, hpb5, hmb5, hx5_5, hrb5⟩ := step_add_ex (regions := regs) (hf 50 (by decide) (by decide) b4 hpb4) hpb4 (by decide)
          have hidx_cr : c' * k' + r' < k' * k' := by
            have h1 := Nat.mul_le_mul_right k' (show c' + 1 ≤ k' by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hidx_rc : r' * k' + c' < k' * k' := by
            have h1 := Nat.mul_le_mul_right k' (show r' + 1 ≤ k' by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hx5_addr : b5.getReg .x5 = BitVec.ofNat 64 (inMat + 8 * (c' * k' + r')) := by
            rw [hx5_5, hrb4 .x10 (by decide), hrb3 .x10 (by decide), hrb2 .x10 (by decide), hrb1 .x10, hu10,
                hx5_4, hx5_3, hx5_2, hrb2 .x13 (by decide), hrb1 .x13, hu13, hrb1 .x14, hu14, hrb1 .x12, hu12,
                Compressor.Adapters.bv64_mul_nat, bv64_add]
            have hsh : BitVec.ofNat 64 (c' * k' + r') <<< (3#6).toNat = BitVec.ofNat 64 (8 * (c' * k' + r')) := by
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_shiftLeft, bv64_toNat_eq (by omega), bv64_toNat_eq (by omega)]
              change ((c' * k' + r') <<< 3) % 2 ^ 64 = 8 * (c' * k' + r')
              rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; ring
            rw [hsh, bv64_add]
          obtain ⟨b6, rb6, hpb6, hmb6, hx6_6, hrb6⟩ := step_ld_buf_ex (regions := regs) (hf 51 (by decide) (by decide) b5 hpb5) hpb5
            hinBuf (i := c' * k' + r') hidx_cr (by rw [hx5_addr, sext12_zero, BitVec.add_zero]) (by decide)
          have hb6_11 : b6.getReg .x11 = BitVec.ofNat 64 (scrPtr + 8 * (r' * k' + c')) :=
            (hrb6 .x11 (by decide)).trans ((hrb5 .x11 (by decide)).trans ((hrb4 .x11 (by decide)).trans
              ((hrb3 .x11 (by decide)).trans ((hrb2 .x11 (by decide)).trans ((hrb1 .x11).trans hu11)))))
          obtain ⟨b7, rb7, hpb7, hw7, hfm7, hrb7⟩ := step_sd_buf_ex (regions := regs) (hf 52 (by decide) (by decide) b6 hpb6) hpb6
            hscrBuf (i := r' * k' + c') hidx_rc (by rw [hb6_11, sext12_zero, BitVec.add_zero])
          obtain ⟨b8, rb8, hpb8, hmb8, hx11_8, hrb8⟩ := step_addi_nat_ex (regions := regs) (hf 53 (by decide) (by decide) b7 hpb7) hpb7
            (by decide) ((hrb7 .x11).trans hb6_11) (by decide)
          obtain ⟨b9, rb9, hpb9, hmb9, hx14_9, hrb9⟩ := step_addi_nat_ex (regions := regs) (hf 54 (by decide) (by decide) b8 hpb8) hpb8
            (by decide) ((hrb8 .x14 (by decide)).trans ((hrb7 .x14).trans ((hrb6 .x14 (by decide)).trans
              ((hrb5 .x14 (by decide)).trans ((hrb4 .x14 (by decide)).trans ((hrb3 .x14 (by decide)).trans
                ((hrb2 .x14 (by decide)).trans ((hrb1 .x14).trans hu14)))))))) (by decide)
          obtain ⟨b10, rb10, hpb10, hmb10, hrb10⟩ := step_j_ex (regions := regs) (hf 55 (by decide) (by decide) b9 hpb9) hpb9
            (nested_pcAt_jl base (fromIdx := 55) (toIdx := 46) rfl (by decide) (by decide))
          have hmb6_u : b6.mem = u.mem := hmb6.trans (hmb5.trans (hmb4.trans (hmb3.trans (hmb2.trans hmb1))))
          have hmb10_7 : b10.mem = b7.mem := hmb10.trans (hmb9.trans hmb8)
          have hkeep_b : ∀ reg, reg ≠ .x5 → reg ≠ .x6 → reg ≠ .x11 → reg ≠ .x14 → b10.getReg reg = u.getReg reg := fun reg h5 h6 h11 h14 =>
            (hrb10 reg).trans ((hrb9 reg h14).trans ((hrb8 reg h11).trans ((hrb7 reg).trans ((hrb6 reg h6).trans
              ((hrb5 reg h5).trans ((hrb4 reg h5).trans ((hrb3 reg h5).trans ((hrb2 reg h5).trans (hrb1 reg)))))))))
          have hx6_src : b6.getReg .x6 = rdW s (inMat + 8 * (c' * k' + r')) := by
            rw [hx6_6, show rdW b5 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hmb5, hmb4, hmb3, hmb2, hmb1]]
            rw [hmu.rdW_eq (by have := hinBuf.lt_pow64; omega) (Or.inl (by omega)),
                show rdW c1 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmc1_st]]
            exact hm_st.rdW_eq (by have := hinBuf.lt_pow64; omega) (Or.inl (by omega))
          have r_c := ru.thenDo (GuardedRunsLe.of_exact (((((((((rb1.thenDo rb2).thenDo rb3).thenDo rb4).thenDo rb5).thenDo rb6).thenDo rb7).thenDo rb8).thenDo rb9).thenDo rb10))
          refine ⟨b10, r_c.mono (by omega) (by omega), hpb10,
            (hkeep_b .x10 (by decide) (by decide) (by decide) (by decide)).trans hu10,
            by rw [hrb10 .x11, hrb9 .x11 (by decide), hx11_8]; exact congrArg (BitVec.ofNat 64) (by simp only [BitVec.toNat_ofNat]; try omega),
            (hkeep_b .x12 (by decide) (by decide) (by decide) (by decide)).trans hu12,
            (hkeep_b .x13 (by decide) (by decide) (by decide) (by decide)).trans hu13,
            (hrb10 .x14).trans hx14_9,
            fun reg hr => (hkeep_b reg (by rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl <;> decide) (by rcases hr with rfl|rfl|rfl|rfl <;> decide)
              (by rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans (hucs reg hr),
            ?_, ?_⟩
          · intro addr ha hd
            rw [show rdW b10 addr = rdW b7 addr by unfold rdW MachineState.getMem; rw [hmb10_7]]
            rw [hfm7 addr ha (by rcases hd with h | h <;> omega)]
            rw [show rdW b6 addr = rdW u addr by unfold rdW MachineState.getMem; rw [hmb6_u]]
            exact hmu.rdW_eq ha (by rcases hd with h | h <;> [left; right] <;> omega)
          · intro ci hci
            rw [show rdW b10 _ = rdW b7 _ by unfold rdW MachineState.getMem; rw [hmb10_7]]
            by_cases hic : ci = c'
            · subst hic; exact hw7.trans hx6_src
            · rw [hfm7 _ (by have := hscrBuf.lt_pow64; omega) (by omega),
                  show rdW b6 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hmb6_u]]
              exact huval ci (by omega)
      obtain ⟨u, rcol, hpu, hu10, hu11, hu12, hu13, hu14, hucs, hmu, huval⟩ := hcol_loop k' le_rfl
      obtain ⟨d1, rd1, hpd1, hmd1, hrd1⟩ := step_bgeu_taken_ex (regions := regs) (hf 46 (by decide) (by decide) u hpu) hpu
        (by rw [hu14, hu12]) (nested_pcAt_br base (fromIdx := 46) (toIdx := 56) rfl (by decide) (by decide))
      obtain ⟨d2, rd2, hpd2, hmd2, hx13_2, hrd2⟩ := step_addi_nat_ex (regions := regs) (hf 56 (by decide) (by decide) d1 hpd1) hpd1
        (by decide) ((hrd1 .x13).trans hu13) (by decide)
      obtain ⟨d3, rd3, hpd3, hmd3, hrd3⟩ := step_j_ex (regions := regs) (hf 57 (by decide) (by decide) d2 hpd2) hpd2
        (nested_pcAt_jl base (fromIdx := 57) (toIdx := 44) rfl (by decide) (by decide))
      have hmd3_u : d3.mem = u.mem := hmd3.trans (hmd2.trans hmd1)
      have r_tot := ((rst.thenDo (GuardedRunsLe.of_exact (rc0.thenDo rc1))).thenDo rcol).thenDo
        (GuardedRunsLe.of_exact ((rd1.thenDo rd2).thenDo rd3))
      refine ⟨d3, r_tot.mono (by rw [Nat.add_mul, Nat.one_mul]; omega) (by rw [Nat.add_mul, Nat.one_mul]; omega), hpd3,
        (hrd3 .x10).trans ((hrd2 .x10 (by decide)).trans ((hrd1 .x10).trans hu10)),
        by rw [hrd3 .x11, hrd2 .x11 (by decide), hrd1 .x11, hu11]; exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]),
        (hrd3 .x12).trans ((hrd2 .x12 (by decide)).trans ((hrd1 .x12).trans hu12)),
        (hrd3 .x13).trans hx13_2,
        fun reg hr => (hrd3 reg).trans ((hrd2 reg (by rcases hr with rfl|rfl|rfl|rfl <;> decide)).trans ((hrd1 reg).trans (hucs reg hr))),
        ?_, ?_⟩
      · intro addr ha hd
        rw [show rdW d3 addr = rdW u addr by unfold rdW MachineState.getMem; rw [hmd3_u]]
        rw [hmu.rdW_eq ha (by
          rcases hd with h | h
          · left; omega
          · right; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h; omega)]
        rw [show rdW c1 addr = rdW st addr by unfold rdW MachineState.getMem; rw [hmc1_st]]
        exact hm_st.rdW_eq ha (by
          rcases hd with h | h
          · left; omega
          · right; rw [Nat.add_mul, Nat.one_mul, Nat.mul_add] at h; omega)
      · intro ri hri ci hci
        rw [show rdW d3 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hmd3_u]]
        by_cases hir : ri = r'
        · subst hir; exact huval ci hci
        · have hmul_ri : (ri + 1) * k' ≤ r' * k' := Nat.mul_le_mul_right k' (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hmul_ri
          have hmul_rk : r' * k' ≤ k' * k' := Nat.mul_le_mul_right k' (by omega)
          rw [hmu.rdW_eq (by have := hscrBuf.lt_pow64; omega) (Or.inl (by omega)),
              show rdW c1 _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmc1_st]]
          exact hval_st ri (by omega) ci hci
  obtain ⟨st, rloop, hpc_st, _, _, hx12_st, hx13_st, hcs_st, hm_st, hval_st⟩ := hrow_loop k' le_rfl
  obtain ⟨sf, rex, hpsf, hmsf, hrsf⟩ := step_bgeu_taken_ex (regions := regs) (hf 44 (by decide) (by decide) st hpc_st) hpc_st
    (by rw [hx13_st, hx12_st]) (nested_pcAt_br base (fromIdx := 44) (toIdx := 58) rfl (by decide) (by decide))
  refine ⟨sf, (rloop.thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega), hpsf,
    fun r hr => (hrsf r).trans (hcs_st r hr),
    hm_st.trans (MemOnlyIn.of_mem_eq hmsf _ _),
    fun r hr c hc => by rw [show rdW sf _ = rdW st _ by unfold rdW MachineState.getMem; rw [hmsf]]; exact hval_st r hr c hc⟩

/-- Unpack row `0` loop `w14NestedHandlerCode[96..104] → 105`: unpacks `heap1.basis[0, 0..k'-1]`
(`|v_j| < 2^57`, `usedLength ≤ 8`) into `ca_yukon_out` (`L_out = 4`, `32 B`/entry),
modifying ONLY `[ca_yukon_out, ca_yukon_out + 32 * k')`! -/
private theorem w14_inplace_unpack_row0_at {maxDim S a b p k k' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hk' : k' ≤ W14_MAX_Q)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffUnpack) digit32UnpackCode)
    {s : State} {v : Nat → Int}
    (hpc : s.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 96))
    (hx19 : s.getReg .x19 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_YUKON_OUT_OFF))
    (hx20 : s.getReg .x20 = BitVec.ofNat 64 k')
    (hx21 : s.getReg .x21 = 0#64)
    (hx22 : s.getReg .x22 = BitVec.ofNat 64 (basisCellPtr (w6Heap cfg1 p k a b) 0 0))
    (hcells : ∀ j < k',
      Digit32CellValid s (basisCellPtr (w6Heap cfg1 p k a b) 0 j) 19 ∧
      cellUsedLen s (basisCellPtr (w6Heap cfg1 p k a b) 0 j) ≤ 8 ∧
      cellIntVal s (basisCellPtr (w6Heap cfg1 p k a b) 0 j) = v j ∧
      |v j| < (2 : Int) ^ 57) :
    let heap1 := w6Heap cfg1 p k a b
    let outPtr := caPtr heap1 CA_YUKON_OUT_OFF
    ∃ sf : State,
      GuardedRunsLe (w6ExtRegs cfg1 p k S a b) (w6Image cfg1) s sf
        (k' * (digit32UnpackCyc 4 + 10) + 1) (k' * (digit32UnpackCyc 4 + 10) + 1) ∧
      sf.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 105) ∧
      (∀ r, r = .x20 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → sf.getReg r = s.getReg r) ∧
      MemOnlyIn s sf outPtr (outPtr + 32 * k') ∧
      (∀ j < k', getS sf (outPtr + 32 * j) 4 = v j) := by
  intro heap1 outPtr
  let regs := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  have hregs_eq : regs = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hsp_lt := hw.w14_space_lt hkp hp
  have hscr_le := hw.w14_scratch_le hkp hp
  have hstr : Kind.basis.stride = 168 := by decide
  have hcell_ptr_step : ∀ j, basisCellPtr heap1 0 j = basisCellPtr heap1 0 0 + 168 * j := fun j => by
    unfold basisCellPtr; rw [hstr]; omega
  have hcode : ∀ idx (h1 : 96 ≤ idx) (h2 : idx ≤ 104),
      (w14NestedHandlerCode (w14EntryBase cfg1))[idx]'(by rw [w14NestedHandlerCode_length]; omega) =
        (w14NestedHandlerCode 0)[idx]'(by rw [w14NestedHandlerCode_length]; omega) := fun idx h1 h2 =>
    nested_static_eq (w14EntryBase cfg1) idx (by omega) (by omega) (by omega) (by omega) (by omega)
  have hloop : ∀ j, j ≤ k' →
      ∃ st : State,
        GuardedRunsLe regs (w6Image cfg1) s st (j * (digit32UnpackCyc 4 + 10)) (j * (digit32UnpackCyc 4 + 10)) ∧
        st.pc = pcAt (base + 96) ∧
        st.getReg .x19 = BitVec.ofNat 64 (outPtr + 32 * j) ∧
        st.getReg .x20 = BitVec.ofNat 64 k' ∧
        st.getReg .x21 = BitVec.ofNat 64 j ∧
        st.getReg .x22 = BitVec.ofNat 64 (basisCellPtr heap1 0 j) ∧
        (∀ r, r = .x20 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → st.getReg r = s.getReg r) ∧
        MemOnlyIn s st outPtr (outPtr + 32 * j) ∧
        (∀ i < j, getS st (outPtr + 32 * i) 4 = v i) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨s, GuardedRunsLe.of_exact (by intro f; simp [Execution.charge]), hpc,
        by rw [Nat.mul_zero, Nat.add_zero]; exact hx19, hx20, hx21, hx22,
        fun _ _ => rfl, MemOnlyIn.of_mem_eq rfl _ _, fun i hi => by omega⟩
    | succ j' ih =>
      intro hj_le
      obtain ⟨st, rst, hpc_st, hx19_st, hx20_st, hx21_st, hx22_st, hcs_st, hm_st, hvals_st⟩ := ih (by omega)
      have hj_lt : j' < k' := by omega
      have hlt_bv : (st.getReg .x21).toNat < (st.getReg .x20).toNat := by
        rw [hx21_st, hx20_st, bv64_toNat_eq (by unfold W14_MAX_Q at hk'; omega),
            bv64_toNat_eq (by unfold W14_MAX_Q at hk'; omega)]
        exact hj_lt
      have hf96 := fetch_of_slice hslNest (k := 96) (by rw [w14NestedHandlerCode_length]; decide) hpc_st
      rw [hcode 96 (by decide) (by decide)] at hf96
      obtain ⟨a1, ra1, hpa1, hma1, hra1⟩ := step_bgeu_nt_ex (regions := regs) hf96 hpc_st hlt_bv
      have hf97 := fetch_of_slice hslNest (k := 97) (by rw [w14NestedHandlerCode_length]; decide) hpa1
      rw [hcode 97 (by decide) (by decide)] at hf97
      obtain ⟨a2, ra2, hpa2, hma2, hx10_2, hra2⟩ := step_mv_ex (regions := regs) hf97 hpa1 (by decide)
      have hf98 := fetch_of_slice hslNest (k := 98) (by rw [w14NestedHandlerCode_length]; decide) hpa2
      rw [hcode 98 (by decide) (by decide)] at hf98
      obtain ⟨a3, ra3, hpa3, hma3, hx11_3, hra3⟩ := step_mv_ex (regions := regs) hf98 hpa2 (by decide)
      have hf99 := fetch_of_slice hslNest (k := 99) (by rw [w14NestedHandlerCode_length]; decide) hpa3
      rw [hcode 99 (by decide) (by decide)] at hf99
      obtain ⟨a4, ra4, hpa4, hma4, hx12_4, hra4⟩ := step_addi_nat_ex (regions := regs) hf99 hpa3 (by decide)
        (by rw [Compressor.Common.getReg_x0]) (by decide)
      have hf100 := fetch_of_slice hslNest (k := 100) (by rw [w14NestedHandlerCode_length]; decide) hpa4
      rw [hcode 100 (by decide) (by decide)] at hf100
      have hjl100 : pcAt (base + 100) + signExtend21 (relJalOff 3741 92) = pcAt (w14EntryBase cfg1 + w14OffLib + w14OffUnpack) := by
        have h1 : base + 100 = w14EntryBase cfg1 + 3741 := by unfold base w14OffEntryLoop; omega
        have h2 : w14EntryBase cfg1 + w14OffLib + w14OffUnpack = w14EntryBase cfg1 + 92 := by unfold w14OffLib w14OffUnpack; omega
        rw [h1, h2]; exact nested_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
      obtain ⟨a5, ra5, hpa5, hma5, hx1_5, hra5⟩ := step_jal_ex (regions := regs) hf100 hpa4 hjl100 (by decide)
      have hma5_st : a5.mem = st.mem := hma5.trans (hma4.trans (hma3.trans (hma2.trans hma1)))
      have hdst_ok : BufOk regs (w6Image cfg1) (outPtr + 32 * j') 4 true := by
        rw [hregs_eq]
        have heq : outPtr + 32 * j' = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) (CA_YUKON_OUT_OFF + 32 * j') := by
          unfold outPtr caPtr; rw [← hheap_eq]; omega
        rw [heq]
        exact w14_arena_bufOk hscr_le (by unfold CA_YUKON_OUT_OFF; omega)
          (by unfold CA_YUKON_OUT_OFF COMP_ARENA_BYTES; unfold W14_MAX_Q at hk'; omega)
          (by rw [← hheap_eq]; exact hsp_lt)
      have hsrc_ok : Digit32CellBufOk regs (w6Image cfg1) (basisCellPtr heap1 0 j') 19 := by
        rw [hregs_eq]
        have heq : basisCellPtr heap1 0 j' = basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + 0) 0 j' := by
          rw [Nat.add_zero, ← hheap_eq]
        rw [heq]
        exact basis_cellBufOk_of_scratch hscr_le (by rw [← hheap_eq]; exact hsp_lt) (by decide)
          (by have := w14TotalScratchBytes_val; have : CellLayout64.scratchBytes = 297132359760 := (by decide); omega)
          (by decide) (by unfold W14_MAX_Q at hk'; omega)
      have hdisj_un0 : basisCellPtr heap1 0 j' + 8 * 19 ≤ outPtr := by
        have h1 : Kind.basis.base = 432538256 := by decide
        have h2 : Kind.basis.stride = 168 := by decide
        have h3 := ca_base_off_val
        unfold basisCellPtr outPtr caPtr CA_YUKON_OUT_OFF
        rw [h1, h2, h3]; unfold W14_MAX_Q at hk'; omega
      have hdisj_un : basisCellPtr heap1 0 j' + 8 * 19 ≤ outPtr + 32 * j' := by omega
      have hcell_rd_eq : ∀ addr, basisCellPtr heap1 0 j' - 16 ≤ addr → addr < basisCellPtr heap1 0 j' + 8 * 19 →
          rdW a5 addr = rdW s addr := fun addr hlo hhi => by
        rw [show rdW a5 addr = rdW st addr by unfold rdW MachineState.getMem; rw [hma5_st]]
        exact hm_st.rdW_eq (by have := hsrc_ok.2.lt_pow64; omega) (Or.inl (by omega))
      have hc_orig := hcells j' hj_lt
      have hulen_a5 : cellUsedLen a5 (basisCellPtr heap1 0 j') = cellUsedLen s (basisCellPtr heap1 0 j') := by
        unfold cellUsedLen; exact congrArg BitVec.toNat (hcell_rd_eq _ le_rfl (by omega))
      have hsgn_a5 : rdW a5 (basisCellPtr heap1 0 j' - 8) = rdW s (basisCellPtr heap1 0 j' - 8) :=
        hcell_rd_eq _ (by omega) (by omega)
      have hdv_a5 : Digit32CellValid a5 (basisCellPtr heap1 0 j') 19 :=
        ⟨hc_orig.1.hptr_ge, hulen_a5 ▸ hc_orig.1.hlen_pos, hulen_a5 ▸ hc_orig.1.hlen_le,
         fun i hi => by
           rw [hulen_a5] at hi
           have hle19 : cellUsedLen s (basisCellPtr heap1 0 j') ≤ 19 := hc_orig.1.hlen_le
           rw [hcell_rd_eq (basisCellPtr heap1 0 j' + 8 * i) (by have := hc_orig.1.hptr_ge; omega) (by omega)]
           exact hc_orig.1.hdigits i hi,
         hsgn_a5 ▸ hc_orig.1.hsign_bit⟩
      have hint_a5 : cellIntVal a5 (basisCellPtr heap1 0 j') = v j' := by
        have hmag : digit32Mag a5 (basisCellPtr heap1 0 j') = digit32Mag s (basisCellPtr heap1 0 j') := by
          unfold digit32Mag; rw [hulen_a5]
          have hle19 : cellUsedLen s (basisCellPtr heap1 0 j') ≤ 19 := hc_orig.1.hlen_le
          have hpref : ∀ L ≤ cellUsedLen s (basisCellPtr heap1 0 j'),
              digit32PrefixMag a5 (basisCellPtr heap1 0 j') L = digit32PrefixMag s (basisCellPtr heap1 0 j') L := by
            intro L; induction L with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hm; rw [digit32PrefixMag_succ, digit32PrefixMag_succ, ihm (by omega),
                hcell_rd_eq (basisCellPtr heap1 0 j' + 8 * m) (by have := hc_orig.1.hptr_ge; omega) (by omega)]
          exact hpref _ le_rfl
        have hsgn_eq : cellSignNeg a5 (basisCellPtr heap1 0 j') = cellSignNeg s (basisCellPtr heap1 0 j') := by
          unfold cellSignNeg; rw [hsgn_a5]
        unfold cellIntVal; rw [hsgn_eq, hmag]; exact hc_orig.2.2.1
      have hv_bd := hc_orig.2.2.2
      have hv_lo : -(2 ^ (64 * 4 - 1) : Int) ≤ cellIntVal a5 (basisCellPtr heap1 0 j') := by
        rw [hint_a5]; have h57 := (abs_lt.mp hv_bd).1; norm_num at h57 ⊢; omega
      have hv_hi : cellIntVal a5 (basisCellPtr heap1 0 j') < (2 ^ (64 * 4 - 1) : Int) := by
        rw [hint_a5]; have h57 := (abs_lt.mp hv_bd).2; norm_num at h57 ⊢; omega
      obtain ⟨u, ru, hpu, _, hcs_u, hmu, hval_u⟩ := digit32Unpack_spec_pcAt hslUnpack hdst_ok hsrc_ok hdv_a5 (Or.inr hdisj_un)
        (by decide) (by decide) (hulen_a5.symm ▸ hc_orig.2.1) hv_lo hv_hi
        hpa5 (by rw [hx1_5])
        (by rw [hra5 .x10 (by decide), hra4 .x10 (by decide), hra3 .x10 (by decide), hx10_2, hra1 .x19, hx19_st])
        (by rw [hra5 .x11 (by decide), hra4 .x11 (by decide), hx11_3, hra2 .x22 (by decide), hra1 .x22, hx22_st])
        (by rw [hra5 .x12 (by decide), hx12_4])
      have ha5_keep : ∀ r, r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
          a5.getReg r = st.getReg r := fun r hr => by
        have hne : r ≠ .x1 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 := by
          rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        exact (hra5 r hne.1).trans ((hra4 r hne.2.2.2).trans ((hra3 r hne.2.2.1).trans ((hra2 r hne.2.1).trans (hra1 r))))
      have hu_keep : ∀ r, r = .x19 ∨ r = .x20 ∨ r = .x21 ∨ r = .x22 ∨ r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 →
          u.getReg r = st.getReg r := fun r hr =>
        (hcs_u r (by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide)).trans (ha5_keep r hr)
      have hpu' : u.pc = pcAt (base + 101) := by simpa only [Nat.add_assoc] using hpu
      have hf101 := fetch_of_slice hslNest (k := 101) (by rw [w14NestedHandlerCode_length]; decide) hpu'
      rw [hcode 101 (by decide) (by decide)] at hf101
      obtain ⟨b1, rb1, hpb1, hmb1, hx19_b1, hrb1⟩ := step_addi_nat_ex (regions := regs) hf101 hpu' (by decide)
        ((hu_keep .x19 (by simp)).trans hx19_st) (by decide)
      have hf102 := fetch_of_slice hslNest (k := 102) (by rw [w14NestedHandlerCode_length]; decide) hpb1
      rw [hcode 102 (by decide) (by decide)] at hf102
      obtain ⟨b2, rb2, hpb2, hmb2, hx22_b2, hrb2⟩ := step_addi_nat_ex (regions := regs) hf102 hpb1 (by decide)
        ((hrb1 .x22 (by decide)).trans ((hu_keep .x22 (by simp)).trans hx22_st)) (by decide)
      have hf103 := fetch_of_slice hslNest (k := 103) (by rw [w14NestedHandlerCode_length]; decide) hpb2
      rw [hcode 103 (by decide) (by decide)] at hf103
      obtain ⟨b3, rb3, hpb3, hmb3, hx21_b3, hrb3⟩ := step_addi_nat_ex (regions := regs) hf103 hpb2 (by decide)
        ((hrb2 .x21 (by decide)).trans ((hrb1 .x21 (by decide)).trans ((hu_keep .x21 (by simp)).trans hx21_st))) (by decide)
      have hf104 := fetch_of_slice hslNest (k := 104) (by rw [w14NestedHandlerCode_length]; decide) hpb3
      rw [hcode 104 (by decide) (by decide)] at hf104
      obtain ⟨b4, rb4, hpb4, hmb4, hrb4⟩ := step_j_ex (regions := regs) hf104 hpb3
        (nested_pcAt_jl base (fromIdx := 104) (toIdx := 96) rfl (by decide) (by decide))
      have hmb4_u : b4.mem = u.mem := hmb4.trans (hmb3.trans (hmb2.trans hmb1))
      have r_step := ((rst.thenDo (GuardedRunsLe.of_exact ((((ra1.thenDo ra2).thenDo ra3).thenDo ra4).thenDo ra5))).thenDo ru).thenDo
        (GuardedRunsLe.of_exact (((rb1.thenDo rb2).thenDo rb3).thenDo rb4))
      refine ⟨b4, r_step.mono (by ring_nf; omega) (by ring_nf; omega), hpb4,
        by rw [hrb4 .x19, hrb3 .x19 (by decide), hrb2 .x19 (by decide), hx19_b1]; exact congrArg (BitVec.ofNat 64) (by rw [Nat.mul_succ, ← Nat.add_assoc]),
        by rw [hrb4 .x20, hrb3 .x20 (by decide), hrb2 .x20 (by decide), hrb1 .x20 (by decide), hu_keep .x20 (by simp), hx20_st],
        by rw [hrb4 .x21, hx21_b3],
        by rw [hrb4 .x22, hrb3 .x22 (by decide), hx22_b2, hcell_ptr_step j', hcell_ptr_step (j' + 1)]; exact congrArg (BitVec.ofNat 64) (by rw [Nat.mul_succ, ← Nat.add_assoc]),
        fun r hr => by
          have hne : r ≠ .x19 ∧ r ≠ .x21 ∧ r ≠ .x22 := by rcases hr with rfl|rfl|rfl|rfl|rfl <;> decide
          exact (hrb4 r).trans ((hrb3 r hne.2.1).trans ((hrb2 r hne.2.2).trans ((hrb1 r hne.1).trans
            ((hu_keep r (by rcases hr with rfl|rfl|rfl|rfl|rfl <;> simp)).trans (hcs_st r hr))))),
        ?_, ?_⟩
      · intro addr ha hdisj
        rw [show rdW b4 addr = rdW u addr by unfold rdW MachineState.getMem; rw [hmb4_u]]
        rw [hmu.rdW_eq ha (by rcases hdisj with h | h <;> [left; right] <;> omega)]
        rw [show rdW a5 addr = rdW st addr by unfold rdW MachineState.getMem; rw [hma5_st]]
        exact hm_st.rdW_eq ha (by rcases hdisj with h | h <;> [left; right] <;> omega)
      · intro i hi
        by_cases hij : i = j'
        · subst hij
          exact (getS_congr (s' := b4) (s := u) fun _ _ => by unfold rdW MachineState.getMem; rw [hmb4_u]).trans (hval_u.trans hint_a5)
        · exact (getS_congr (s' := b4) (s := st) fun l hl => by
            rw [show rdW b4 _ = rdW u _ by unfold rdW MachineState.getMem; rw [hmb4_u]]
            rw [hmu.rdW_eq (by
              have : outPtr + 32 * k' ≤ heap1 + w14TotalScratchBytes := by
                unfold outPtr caPtr w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF CA_YUKON_OUT_OFF COMP_ARENA_BYTES
                unfold W14_MAX_Q at hk'; omega
              omega) (Or.inl (by omega))]
            unfold rdW MachineState.getMem; rw [hma5_st]).trans (hvals_st i (by omega))
  obtain ⟨st, rloop, hpc_st, _, hx20_st, hx21_st, _, hcs_st, hm_st, hvals_st⟩ := hloop k' le_rfl
  have hf96 := fetch_of_slice hslNest (k := 96) (by rw [w14NestedHandlerCode_length]; decide) hpc_st
  rw [hcode 96 (by decide) (by decide)] at hf96
  obtain ⟨sf, rex, hpsf, hmef, href⟩ := step_bgeu_taken_ex (regions := regs) hf96 hpc_st
    (by rw [hx21_st, hx20_st]) (nested_pcAt_br base (fromIdx := 96) (toIdx := 105) rfl (by decide) (by decide))
  refine ⟨sf, (rloop.thenDo (GuardedRunsLe.of_exact rex)).mono (by omega) (by omega), hpsf,
    fun r hr => (href r).trans (hcs_st r hr),
    hm_st.trans (MemOnlyIn.of_mem_eq hmef _ _),
    fun j hj => (getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmef]).trans (hvals_st j hj)⟩

/-! ## Section 5: Master Zero-`heap2` In-Place Nested Solver Theorem (`w14_inplace_nested_at`) -/

/-- Helper: `PackRowsMod` framing when `a + q ≤ n ≤ 1024` (passes `hn` explicitly for non-basis cell bound!). -/
private theorem packRowsMod_frame_cell' {s sf : State} {heap a q n regSave : Nat}
    (haq : a + q ≤ n) (hn : n ≤ 1024)
    (hmem : MemExcept s sf (PackRowsMod (basisCellPtr heap 0 0) regSave a q n))
    (hreg : heap + CellLayout64.scratchBytes ≤ regSave)
    (hspace : heap + CellLayout64.scratchBytes ≤ 2 ^ 64)
    {cell : Cell} (hpl : cell.placed)
    (hnot : ∀ r < q, ∀ c < n, cell ≠ Cell.mk .basis (1024 * (a + r) + c)) :
    CellHeap64.Frame s sf heap cell := fun idx hidx => by
  have hwa : cell.wordAddress heap idx = BitVec.ofNat 64 (heap + cell.offset + 8 * idx) := rfl
  rw [hwa]
  have hb := cell.bounds hpl
  unfold Cell.finish Kind.stride at hb
  have hlt_sc : heap + cell.offset + 8 * idx + 8 ≤ heap + CellLayout64.scratchBytes := by omega
  change rdW sf (heap + cell.offset + 8 * idx) = rdW s (heap + cell.offset + 8 * idx)
  apply hmem _ (by omega)
  rintro (⟨r, hr, c, hc, hrg⟩ | hrg)
  · unfold InRange basisEntryPtr basisCellPtr at hrg
    have hbas_base : Kind.basis.base = 432538256 := by decide
    have hbas_str : Kind.basis.stride = 168 := by decide
    cases hkind : cell.kind
    · have hidx_ne : cell.index ≠ 1024 * (a + r) + c := by
        intro heq; exact hnot r hr c hc (by cases cell; dsimp only at hkind heq; subst hkind heq; rfl)
      have hcell_off : cell.offset = Kind.basis.base + cell.index * Kind.basis.stride := by
        unfold Cell.offset; rw [hkind, Nat.mul_comm]
      have hcell_cap : cell.kind.capacity = 19 := by rw [hkind]; rfl
      rw [hcell_off] at hrg; rw [hcell_cap] at hidx
      rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt <;> (rw [hbas_base, hbas_str] at hrg; omega)
    all_goals
      have hcell_fin : cell.offset + 8 * idx + 8 ≤ cell.kind.base + cell.kind.count * cell.kind.stride := by
        have hpl' : cell.index < cell.kind.count := hpl
        have h1 : cell.index + 1 ≤ cell.kind.count := by omega
        have h2 := Nat.mul_le_mul_right cell.kind.stride h1
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm cell.index cell.kind.stride] at h2
        have hstep : 8 * idx + 8 ≤ cell.kind.stride := by unfold Kind.stride; omega
        unfold Cell.offset; omega
      have hcell_lo : cell.kind.base ≤ cell.offset := by unfold Cell.offset; omega
      have hdisj_k : cell.kind.base + cell.kind.count * cell.kind.stride ≤ Kind.basis.base ∨
          Kind.basis.base + Kind.basis.count * Kind.basis.stride ≤ cell.kind.base := by
        rw [hkind]; decide
      rcases hdisj_k with hlo_k | hhi_k
      · rw [hbas_base] at hrg hlo_k; rw [hbas_str] at hrg; omega
      · rw [hbas_base, hbas_str] at hrg
        have hidx_lt : 1024 * (a + r) + c < 1048576 := by omega
        have h1 : (1024 * (a + r) + c) * 168 + 168 ≤ 1048576 * 168 := by
          have := Nat.mul_le_mul_right 168 (show 1024 * (a + r) + c + 1 ≤ 1048576 by omega)
          simpa only [Nat.add_mul, Nat.one_mul] using this
        have h2 : Kind.basis.base + Kind.basis.count * Kind.basis.stride = 432538256 + 1048576 * 168 := by decide
        rw [h2] at hhi_k; omega
  · unfold InRange at hrg; omega

private theorem getS1_eq_of_rdW {s1 s2 : State} {p1 p2 : Nat} (h : rdW s1 p1 = rdW s2 p2) :
    getS s1 p1 1 = getS s2 p2 1 := by
  unfold getS getU
  simp only [Finset.sum_range_one, Nat.mul_zero, Nat.add_zero, h]

/-- Compact static-instruction fetch helper for `w14NestedHandlerCode` (1 `decide` instead of 5). -/
private theorem hf_nest_st {cfg1 : W6Config}
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (idx : Nat) (st : State) (hp : st.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + idx))
    (h : idx < 146 ∧ idx ≠ 75 ∧ idx ≠ 76 ∧ idx ≠ 81 ∧ idx ≠ 133 := by decide) :
    fetch (w6Image cfg1) st = some ((w14NestedHandlerCode 0)[idx]'(by rw [w14NestedHandlerCode_length]; exact h.1)) := by
  have h1 := fetch_of_slice hslNest (k := idx) (by rw [w14NestedHandlerCode_length]; exact h.1) hp
  rw [nested_static_eq (w14EntryBase cfg1) idx h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2] at h1
  exact h1

/-- **Phase A+B (`w14NestedHandlerCode[2..37]`):** saves `retPC, k', slot[0..2], w6Base1[0..1272]`
to `ca_host_save` and unpacks host `heap1.basis[0..n-1, 0..n-1]` (`L_B = 10`) to `ca_B_block`. -/
private theorem w14_inplace_phase_AB {maxDim S a b p k n k' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn1 : 1 ≤ n) (hn : n ≤ 1024)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffUnpack) digit32UnpackCode)
    (hslUnpackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State) (retPC : Word)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 2))
    (hx1 : s0.getReg .x1 = retPC)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 k')
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0) :
    let heap1 := w6Heap cfg1 p k a b
    let saveBase := caPtr heap1 CA_HOST_SAVE_OFF
    let bBlk := caPtr heap1 CA_B_BLOCK_OFF
    let regSave := caPtr heap1 CA_REGSAVE_OFF
    ∃ s37 stAB cyAB,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s0 s37 stAB cyAB ∧
      s37.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 37) ∧
      (s37.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
       s37.getReg .x25 = BitVec.ofNat 64 saveBase ∧
       s37.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
       s37.getReg .x27 = BitVec.ofNat 64 heap1) ∧
      (∀ i < 160, rdW s37 (saveBase + 8 * i) = rdW s0 (heap1 + W6_BASE_OFF + 8 * i)) ∧
      (rdW s37 (saveBase + 1280) = s0.getMem (slotAddress heap1 0) ∧
       rdW s37 (saveBase + 1288) = s0.getMem (slotAddress heap1 1) ∧
       rdW s37 (saveBase + 1296) = BitVec.ofNat 64 n ∧
       rdW s37 (saveBase + 1304) = retPC ∧
       rdW s37 (saveBase + 1312) = BitVec.ofNat 64 k') ∧
      (∀ r (hr : r < n), ∀ c (hc : c < n), getS s37 (bBlk + 8 * ((r * n + c) * 10)) 10 = (st0.b.row ⟨r, hr⟩)[c]'hc) ∧
      (∀ r (hr : r < n), ∀ c (hc : c < n), ((st0.b.row ⟨r, hr⟩)[c]'hc).natAbs < 2 ^ (32 * 19)) ∧
      Realizes s37 heap1 vals0 ∧
      (∀ addr, addr < 2 ^ 64 →
        (addr < saveBase ∨ saveBase + 1320 ≤ addr) →
        (addr < bBlk ∨ bBlk + 8 * (n * n * 10) ≤ addr) →
        (addr < regSave ∨ regSave + 72 ≤ addr) →
        rdW s37 addr = rdW s0 addr) ∧
      stAB ≤ 450002000 ∧ cyAB ≤ 450002000 := by
  intro heap1 saveBase bBlk regSave
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  let basis0 := basisCellPtr heap1 0 0
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hbase_lt : w14EntryBase cfg1 + 4000 ≤ 100000 := by unfold w14EntryBase LBL_w6_entry; omega
  have hsp_sc : heap1 + CellLayout64.scratchBytes ≤ 2 ^ 64 := (hw.hs1.layout_facts hkp hp).2.2.2.2
  have hsp_sc_lt : heap1 + CellLayout64.scratchBytes < 2 ^ 64 := by
    have := w14TotalScratchBytes_val
    have : CellLayout64.scratchBytes = 297132359760 := by decide
    omega
  have hSC : CellLayout64.scratchBytes = 297132359760 := by decide
  have hW6B : W6_BASE_OFF = 297132359760 := by decide
  have hW6E : W6_EXTRA_BYTES = 621240 := w6_extra_bytes_val
  have hCAB : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have hW14S : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  have hsp_w6_lt : heap1 + W6_BASE_OFF + W6_EXTRA_BYTES < 2 ^ 64 := by omega
  have hheap_lt : heap1 + 4096 < 2 ^ 64 := by omega
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hbuf_ca : ∀ off L (hal : off % 8 = 0) (hle : off + 8 * L ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) L w := fun off L hal hle w => by
    rw [hregs_eq, show caPtr heap1 off = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) off by rw [← hheap_eq]]
    exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_slot : BufOk regs1 (w6Image cfg1) heap1 3 true := by
    rw [hregs_eq, hheap_eq, show riscvDimensionOutputBase p k + outputBytes p k a b =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + 0 by omega]
    exact w14_scratch_bufOk hscr_le (by decide) (by rw [w14TotalScratchBytes_val]; decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_w6 : BufOk regs1 (w6Image cfg1) (heap1 + W6_BASE_OFF) 160 true := by
    rw [hregs_eq, hheap_eq]
    exact w14_scratch_bufOk hscr_le (by unfold W6_BASE_OFF; decide)
      (by unfold W6_BASE_OFF; rw [w14TotalScratchBytes_val]; decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_save : BufOk regs1 (w6Image cfg1) saveBase 165 true :=
    hbuf_ca CA_HOST_SAVE_OFF 165 (by decide) (by unfold CA_HOST_SAVE_OFF COMP_ARENA_BYTES; decide) true
  have hbuf_save160 : BufOk regs1 (w6Image cfg1) saveBase 160 true := hbuf_ca CA_HOST_SAVE_OFF 160 (by decide) (by unfold CA_HOST_SAVE_OFF COMP_ARENA_BYTES; decide) true
  have hbuf_bblk : BufOk regs1 (w6Image cfg1) bBlk (n * n * 10) true :=
    hbuf_ca CA_B_BLOCK_OFF (n * n * 10) (by decide) (by unfold CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega) true
  have hbuf_regSave : BufOk regs1 (w6Image cfg1) regSave 9 true :=
    hbuf_ca CA_REGSAVE_OFF 9 (by decide) (by decide) true
  have hca_ptr_add : BitVec.ofNat 64 (heap1 + W6_BASE_OFF) + BitVec.ofNat 64 (W6_EXTRA_BYTES + CA_GUARD_BYTES) =
      BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [bv64_add]; unfold caPtr CA_BASE_OFF; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hsave_ptr_add : BitVec.ofNat 64 (caPtr heap1 0) + BitVec.ofNat 64 CA_HOST_SAVE_OFF =
      BitVec.ofNat 64 saveBase := by
    rw [bv64_add]; unfold saveBase caPtr; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hbasis_ptr_add : BitVec.ofNat 64 heap1 + BitVec.ofNat 64 (Kind.basis.base + 16) =
      BitVec.ofNat 64 basis0 := by
    rw [bv64_add]; unfold basis0 basisCellPtr; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
    refine congrArg (BitVec.ofNat 64) ?_; omega
  have hslot_eq : ∀ sl : Nat, slotAddress heap1 sl = BitVec.ofNat 64 (heap1 + 8 * sl) := fun _ => rfl
  -- ── PHASE A (2..26): Setup bases, save retPC/k'/slot[0..2]/w6Base1[0..1272] → saveBase ──
  obtain ⟨a3, ra2, ha3, hma3, hx26_3, hra2⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 2 s0 hpc) hpc (by decide)
  obtain ⟨a4, ra3, ha4, hma4, hx27_4, hra3⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 3 a3 ha3) ha3 (by decide)
  obtain ⟨a5, ra4, ha5, hma5, hx5_5, hra4⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 4 a4 ha4) ha4 (by decide)
  obtain ⟨a6, ra5, ha6, hma6, hx5_6, hra5⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 5 a5 ha5) ha5 (by decide)
  obtain ⟨a7, ra6, ha7, hma7, hx24_7, hra6⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 6 a6 ha6) ha6 (by decide)
  obtain ⟨a8, ra7, ha8, hma8, hx5_8, hra7⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 7 a7 ha7) ha7 (by decide)
  obtain ⟨a9, ra8, ha9, hma9, hx25_9, hra8⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 8 a8 ha8) ha8 (by decide)
  have hma9_0 : a9.mem = s0.mem := hma9.trans (hma8.trans (hma7.trans (hma6.trans (hma5.trans (hma4.trans hma3)))))
  have ha9_26 : a9.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hra8 .x26 (by decide)).trans ((hra7 .x26 (by decide)).trans ((hra6 .x26 (by decide)).trans
      ((hra5 .x26 (by decide)).trans ((hra4 .x26 (by decide)).trans ((hra3 .x26 (by decide)).trans (hx26_3.trans hx28))))))
  have ha9_27 : a9.getReg .x27 = BitVec.ofNat 64 heap1 :=
    (hra8 .x27 (by decide)).trans ((hra7 .x27 (by decide)).trans ((hra6 .x27 (by decide)).trans
      ((hra5 .x27 (by decide)).trans ((hra4 .x27 (by decide)).trans (hx27_4.trans ((hra2 .x29 (by decide)).trans hx29))))))
  have ha9_24 : a9.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [hra8 .x24 (by decide), hra7 .x24 (by decide), hx24_7, hra5 .x26 (by decide), hra4 .x26 (by decide),
        hra3 .x26 (by decide), hx26_3, hx28, hx5_6, hx5_5, ca_guard_extra_bv, hca_ptr_add]
  have ha9_25 : a9.getReg .x25 = BitVec.ofNat 64 saveBase := by
    rw [hx25_9, hra7 .x24 (by decide), hx24_7, hra5 .x26 (by decide), hra4 .x26 (by decide),
        hra3 .x26 (by decide), hx26_3, hx28, hx5_6, hx5_5, ca_guard_extra_bv, hca_ptr_add, hx5_8, ca_host_save_bv, hsave_ptr_add]
  have ha9_1 : a9.getReg .x1 = retPC :=
    (hra8 .x1 (by decide)).trans ((hra7 .x1 (by decide)).trans ((hra6 .x1 (by decide)).trans
      ((hra5 .x1 (by decide)).trans ((hra4 .x1 (by decide)).trans ((hra3 .x1 (by decide)).trans ((hra2 .x1 (by decide)).trans hx1))))))
  have ha9_10 : a9.getReg .x10 = BitVec.ofNat 64 k' :=
    (hra8 .x10 (by decide)).trans ((hra7 .x10 (by decide)).trans ((hra6 .x10 (by decide)).trans
      ((hra5 .x10 (by decide)).trans ((hra4 .x10 (by decide)).trans ((hra3 .x10 (by decide)).trans ((hra2 .x10 (by decide)).trans hx10))))))
  -- `9..18`: save retPC(1304), k'(1312), slot[0..2](1280,1288,1296), setup off=0, lim=1280
  obtain ⟨a10, ra9, ha10, hw_ra, hfm_ra, hra9⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 9 a9 ha9) ha9 hbuf_save (i := 163) (by decide) (by rw [ha9_25]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a11, ra10, ha11, hw_kp, hfm_kp, hra10⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 10 a10 ha10) ha10 hbuf_save (i := 164) (by decide) (by rw [hra9 .x25, ha9_25]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a12, ra11, ha12, hma12, hx5_12, hra11⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 11 a11 ha11) ha11 hbuf_slot.toRead (i := 0) (by decide) (by rw [hra10 .x27, hra9 .x27, ha9_27, Nat.mul_zero, Nat.add_zero, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨a13, ra12, ha13, hw_s0, hfm_s0, hra12⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 12 a12 ha12) ha12 hbuf_save (i := 160) (by decide) (by rw [hra11 .x25 (by decide), hra10 .x25, hra9 .x25, ha9_25]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a14, ra13, ha14, hma14, hx5_14, hra13⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 13 a13 ha13) ha13 hbuf_slot.toRead (i := 1) (by decide) (by rw [hra12 .x27, hra11 .x27 (by decide), hra10 .x27, hra9 .x27, ha9_27]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a15, ra14, ha15, hw_s1, hfm_s1, hra14⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 14 a14 ha14) ha14 hbuf_save (i := 161) (by decide) (by rw [hra13 .x25 (by decide), hra12 .x25, hra11 .x25 (by decide), hra10 .x25, hra9 .x25, ha9_25]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a16, ra15, ha16, hma16, hx5_16, hra15⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 15 a15 ha15) ha15 hbuf_slot.toRead (i := 2) (by decide) (by rw [hra14 .x27, hra13 .x27 (by decide), hra12 .x27, hra11 .x27 (by decide), hra10 .x27, hra9 .x27, ha9_27]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨a17, ra16, ha17, hw_s2, hfm_s2, hra16⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 16 a16 ha16) ha16 hbuf_save (i := 162) (by decide) (by rw [hra15 .x25 (by decide), hra14 .x25, hra13 .x25 (by decide), hra12 .x25, hra11 .x25 (by decide), hra10 .x25, hra9 .x25, ha9_25]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨a18, ra17, ha18, hma18, hx5_18, hra17⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 17 a17 ha17) ha17 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  obtain ⟨a19, ra18, ha19, hma19, hx6_19, hra18⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 18 a18 ha18) ha18 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hkeep_a19 : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → a19.getReg r = a9.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hra18 r hne.2).trans ((hra17 r hne.1).trans ((hra16 r).trans ((hra15 r hne.1).trans ((hra14 r).trans
      ((hra13 r hne.1).trans ((hra12 r).trans ((hra11 r hne.1).trans ((hra10 r).trans (hra9 r)))))))))
  have hm_a19_0 : MemOnlyIn s0 a19 (saveBase + 1280) (saveBase + 1320) := by
    intro addr ha hdisj
    rw [show rdW a19 addr = rdW a17 addr by unfold rdW MachineState.getMem; rw [hma19, hma18]]
    rw [hfm_s2 addr ha (by rcases hdisj with h | h <;> omega),
        show rdW a16 addr = rdW a15 addr by unfold rdW MachineState.getMem; rw [hma16],
        hfm_s1 addr ha (by rcases hdisj with h | h <;> omega),
        show rdW a14 addr = rdW a13 addr by unfold rdW MachineState.getMem; rw [hma14],
        hfm_s0 addr ha (by rcases hdisj with h | h <;> omega),
        show rdW a12 addr = rdW a11 addr by unfold rdW MachineState.getMem; rw [hma12],
        hfm_kp addr ha (by rcases hdisj with h | h <;> omega),
        hfm_ra addr ha (by rcases hdisj with h | h <;> omega)]
    unfold rdW MachineState.getMem; rw [hma9_0]
  have hsave_meta_a19 :
      rdW a19 (saveBase + 1280) = s0.getMem (slotAddress heap1 0) ∧
      rdW a19 (saveBase + 1288) = s0.getMem (slotAddress heap1 1) ∧
      rdW a19 (saveBase + 1296) = BitVec.ofNat 64 n ∧
      rdW a19 (saveBase + 1304) = retPC ∧
      rdW a19 (saveBase + 1312) = BitVec.ofNat 64 k' := by
    have hltS : ∀ off < 1320, saveBase + off < 2 ^ 64 := fun off ho => by have := hbuf_save.lt_pow64; omega
    have hs0_eq : a12.getReg .x5 = s0.getMem (slotAddress heap1 0) := by
      rw [hx5_12, hslot_eq 0, show rdW a11 (heap1 + 8 * 0) = rdW s0 (heap1 + 8 * 0) by
        rw [hfm_kp _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
            hfm_ra _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega)]
        unfold rdW MachineState.getMem; rw [hma9_0]]
    have hs1_eq : a14.getReg .x5 = s0.getMem (slotAddress heap1 1) := by
      rw [hx5_14, hslot_eq 1, show rdW a13 (heap1 + 8 * 1) = rdW s0 (heap1 + 8 * 1) by
        rw [hfm_s0 _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
            show rdW a12 _ = rdW a11 _ by unfold rdW MachineState.getMem; rw [hma12],
            hfm_kp _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
            hfm_ra _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega)]
        unfold rdW MachineState.getMem; rw [hma9_0]]
    have hs2_eq : a16.getReg .x5 = BitVec.ofNat 64 n := by
      rw [hx5_16, show rdW a15 (heap1 + 8 * 2) = s0.getMem (slotAddress heap1 2) by
        rw [hfm_s1 _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
            show rdW a14 _ = rdW a13 _ by unfold rdW MachineState.getMem; rw [hma14],
            hfm_s0 _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
            show rdW a12 _ = rdW a11 _ by unfold rdW MachineState.getMem; rw [hma12],
            hfm_kp _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
            hfm_ra _ (by omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega)]
        unfold rdW MachineState.getMem; rw [hma9_0, hslot_eq 2]]
      exact hslot2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show rdW a19 _ = rdW a17 _ by unfold rdW MachineState.getMem; rw [hma19, hma18],
          hfm_s2 _ (hltS 1280 (by decide)) (by omega), show rdW a16 _ = rdW a15 _ by unfold rdW MachineState.getMem; rw [hma16],
          hfm_s1 _ (hltS 1280 (by decide)) (by omega), show rdW a14 _ = rdW a13 _ by unfold rdW MachineState.getMem; rw [hma14]]
      exact hw_s0.trans hs0_eq
    · rw [show rdW a19 _ = rdW a17 _ by unfold rdW MachineState.getMem; rw [hma19, hma18],
          hfm_s2 _ (hltS 1288 (by decide)) (by omega), show rdW a16 _ = rdW a15 _ by unfold rdW MachineState.getMem; rw [hma16]]
      exact hw_s1.trans hs1_eq
    · rw [show rdW a19 _ = rdW a17 _ by unfold rdW MachineState.getMem; rw [hma19, hma18]]
      exact hw_s2.trans hs2_eq
    · rw [show rdW a19 _ = rdW a17 _ by unfold rdW MachineState.getMem; rw [hma19, hma18],
          hfm_s2 _ (hltS 1304 (by decide)) (by omega), show rdW a16 _ = rdW a15 _ by unfold rdW MachineState.getMem; rw [hma16],
          hfm_s1 _ (hltS 1304 (by decide)) (by omega), show rdW a14 _ = rdW a13 _ by unfold rdW MachineState.getMem; rw [hma14],
          hfm_s0 _ (hltS 1304 (by decide)) (by omega), show rdW a12 _ = rdW a11 _ by unfold rdW MachineState.getMem; rw [hma12],
          hfm_kp _ (hltS 1304 (by decide)) (by omega)]
      exact hw_ra.trans ha9_1
    · rw [show rdW a19 _ = rdW a17 _ by unfold rdW MachineState.getMem; rw [hma19, hma18],
          hfm_s2 _ (hltS 1312 (by decide)) (by omega), show rdW a16 _ = rdW a15 _ by unfold rdW MachineState.getMem; rw [hma16],
          hfm_s1 _ (hltS 1312 (by decide)) (by omega), show rdW a14 _ = rdW a13 _ by unfold rdW MachineState.getMem; rw [hma14],
          hfm_s0 _ (hltS 1312 (by decide)) (by omega), show rdW a12 _ = rdW a11 _ by unfold rdW MachineState.getMem; rw [hma12]]
      exact hw_kp.trans ((hra9 .x10).trans ha9_10)
  -- `19..25 → 26`: save 160 words `w6Base1[0..1272] → saveBase[0..1272]`!
  obtain ⟨s26, rSave, hp26, hreg26, hm26_19, hsave_w6⟩ :=
    w14_inplace_copy160_loop_at (base := base) (loopIdx := 19)
      (srcPtr := heap1 + W6_BASE_OFF) (dstPtr := saveBase) (srcReg := .x26) (dstReg := .x25)
      (by decide) (by decide)
      (Or.inl (by unfold saveBase caPtr CA_HOST_SAVE_OFF CA_BASE_OFF CA_GUARD_BYTES W6_BASE_OFF; have := w6_extra_bytes_val; omega))
      hbuf_w6.toRead hbuf_save160
      (fun st hp => hf_nest_st hslNest 19 st hp)
      (fun st hp => hf_nest_st hslNest 20 st hp)
      (fun st hp => hf_nest_st hslNest 21 st hp)
      (fun st hp => hf_nest_st hslNest 22 st hp)
      (fun st hp => hf_nest_st hslNest 23 st hp)
      (fun st hp => hf_nest_st hslNest 24 st hp)
      (fun st hp => hf_nest_st hslNest 25 st hp)
      ha19 ((hra18 .x5 (by decide)).trans hx5_18) hx6_19
      ((hkeep_a19 .x26 (by simp)).trans ha9_26) ((hkeep_a19 .x25 (by simp)).trans ha9_25)
  have hm26_0 : MemOnlyIn s0 s26 saveBase (saveBase + 1320) :=
    (hm_a19_0.mono (by omega) le_rfl).trans (hm26_19.mono le_rfl (by omega))
  have hs26_regs : s26.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s26.getReg .x25 = BitVec.ofNat 64 saveBase ∧
      s26.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s26.getReg .x27 = BitVec.ofNat 64 heap1 :=
    ⟨(hreg26 .x24 (by decide) (by decide) (by decide)).trans ((hkeep_a19 .x24 (by simp)).trans ha9_24),
     (hreg26 .x25 (by decide) (by decide) (by decide)).trans ((hkeep_a19 .x25 (by simp)).trans ha9_25),
     (hreg26 .x26 (by decide) (by decide) (by decide)).trans ((hkeep_a19 .x26 (by simp)).trans ha9_26),
     (hreg26 .x27 (by decide) (by decide) (by decide)).trans ((hkeep_a19 .x27 (by simp)).trans ha9_27)⟩
  have hs26_saved_w6 : ∀ i < 160, rdW s26 (saveBase + 8 * i) = rdW s0 (heap1 + W6_BASE_OFF + 8 * i) := fun i hi => by
    rw [hsave_w6 i hi]
    exact hm_a19_0.rdW_eq (by have := hbuf_w6.lt_pow64; omega)
      (Or.inl (by unfold saveBase caPtr CA_HOST_SAVE_OFF CA_BASE_OFF CA_GUARD_BYTES W6_BASE_OFF; have := w6_extra_bytes_val; omega))
  have hs26_saved_meta :
      rdW s26 (saveBase + 1280) = s0.getMem (slotAddress heap1 0) ∧
      rdW s26 (saveBase + 1288) = s0.getMem (slotAddress heap1 1) ∧
      rdW s26 (saveBase + 1296) = BitVec.ofNat 64 n ∧
      rdW s26 (saveBase + 1304) = retPC ∧
      rdW s26 (saveBase + 1312) = BitVec.ofNat 64 k' := by
    have hke : ∀ off, 1280 ≤ off → off < 1320 → rdW s26 (saveBase + off) = rdW a19 (saveBase + off) := fun off h1 h2 =>
      hm26_19.rdW_eq (by have := hbuf_save.lt_pow64; omega) (Or.inr (by omega))
    exact ⟨(hke 1280 (by decide) (by decide)).trans hsave_meta_a19.1,
           (hke 1288 (by decide) (by decide)).trans hsave_meta_a19.2.1,
           (hke 1296 (by decide) (by decide)).trans hsave_meta_a19.2.2.1,
           (hke 1304 (by decide) (by decide)).trans hsave_meta_a19.2.2.2.1,
           (hke 1312 (by decide) (by decide)).trans hsave_meta_a19.2.2.2.2⟩
  -- ── PHASE B (26..37): Unpack host `heap1.basis[0..n-1, 0..n-1]` (`L_B = 10`) → `ca_B_block` ──
  obtain ⟨b27, rb26, hb27, hmb27, hx5_27, hrb26⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 26 s26 hp26) hp26 (by decide)
  obtain ⟨b28, rb27, hb28, hmb28, hx10_28, hrb27⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 27 b27 hb27) hb27 (by decide)
  obtain ⟨b29, rb28, hb29, hmb29, hx5_29, hrb28⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 28 b28 hb28) hb28 (by decide)
  obtain ⟨b30, rb29, hb30, hmb30, hx5_30, hrb29⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 29 b29 hb29) hb29 (by decide)
  obtain ⟨b31, rb30, hb31, hmb31, hx11_31, hrb30⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 30 b30 hb30) hb30 (by decide)
  obtain ⟨b32, rb31, hb32, hmb32, hx12_32, hrb31⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 31 b31 hb31) hb31 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hb32_25 : b32.getReg .x25 = BitVec.ofNat 64 saveBase :=
    (hrb31 .x25 (by decide)).trans ((hrb30 .x25 (by decide)).trans ((hrb29 .x25 (by decide)).trans
      ((hrb28 .x25 (by decide)).trans ((hrb27 .x25 (by decide)).trans ((hrb26 .x25 (by decide)).trans hs26_regs.2.1)))))
  obtain ⟨b33, rb32, hb33, hmb33, hx13_33, hrb32⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 32 b32 hb32) hb32
    hbuf_save.toRead (i := 162) (by decide) (by rw [hb32_25]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨b34, rb33, hb34, hmb34, hx14_34, hrb33⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 33 b33 hb33) hb33 (by decide)
  obtain ⟨b35, rb34, hb35, hmb35, hx15_35, hrb34⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 34 b34 hb34) hb34 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hb35_24 : b35.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) :=
    (hrb34 .x24 (by decide)).trans ((hrb33 .x24 (by decide)).trans ((hrb32 .x24 (by decide)).trans
      ((hrb31 .x24 (by decide)).trans ((hrb30 .x24 (by decide)).trans ((hrb29 .x24 (by decide)).trans
        ((hrb28 .x24 (by decide)).trans ((hrb27 .x24 (by decide)).trans ((hrb26 .x24 (by decide)).trans hs26_regs.1))))))))
  obtain ⟨b36, rb35, hb36, hmb36, hx16_36, hrb35⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 35 b35 hb35) hb35 (by decide) hb35_24 (by decide)
  have hjl36 : pcAt (base + 36) + signExtend21 (relJalOff 3677 2944) = pcAt (w14EntryBase cfg1 + w14OffUnpackRows) := by
    have h1 : base + 36 = w14EntryBase cfg1 + 3677 := by unfold base w14OffEntryLoop; omega
    have h2 : w14EntryBase cfg1 + w14OffUnpackRows = w14EntryBase cfg1 + 2944 := rfl
    rw [h1, h2]; exact nested_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨b37, rb36, hb37, hmb37, hx1_37, hrb36⟩ := step_jal_ex (regions := regs1) (hf_nest_st hslNest 36 b36 hb36) hb36 hjl36 (by decide)
  have hmb37_26 : b37.mem = s26.mem :=
    hmb37.trans (hmb36.trans (hmb35.trans (hmb34.trans (hmb33.trans (hmb32.trans (hmb31.trans (hmb30.trans (hmb29.trans (hmb28.trans hmb27)))))))))
  have hreal_b37 : Realizes b37 heap1 vals0 := by
    intro cell hpl
    have hfr : CellHeap64.Frame s0 b37 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW b37 _ = rdW s0 _
      rw [show rdW b37 _ = rdW s26 _ by unfold rdW MachineState.getMem; rw [hmb37_26]]
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      exact hm26_0.rdW_eq (by omega) (Or.inl (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega))
    have hold := hreal cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  have hret37_al : (pcAt (base + 37)).toNat % 4 = 0 := by
    unfold pcAt; rw [bv64_toNat_eq (by unfold base w14OffEntryLoop; omega)]; omega
  have hcells_b37_val : ∀ r (hr : r < n), ∀ c (hc : c < n), Digit32CellValid b37 (basisEntryPtr basis0 (0 + r) c) 19 ∧
      cellIntVal b37 (basisEntryPtr basis0 (0 + r) c) = (st0.b.row ⟨r, hr⟩)[c]'hc ∧
      cellUsedLen b37 (basisEntryPtr basis0 (0 + r) c) ≤ 20 := fun r hr c hc => by
    have heq : basisEntryPtr basis0 (0 + r) c = basisCellPtr heap1 r c := by
      unfold basisEntryPtr basis0 basisCellPtr; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
      have hstr : Kind.basis.stride = 168 := (by decide); rw [hstr]; try omega
    rw [heq]
    obtain ⟨hdv, hint, _⟩ := digit32CellValid_of_realizes_basis (r := r) (c := c) hreal_b37 (by omega) (by omega) hsp_sc
    refine ⟨hdv, hint.trans (hview.basis ⟨r, hr⟩ ⟨c, hc⟩), by have := hdv.hlen_le; omega⟩
  obtain ⟨s37, rUnpB, hp37, hcs37, hmem37_b37, hvals_bblk⟩ :=
    w14UnpackBlockRows_spec (regions := regs1) (entryBase := w14EntryBase cfg1)
      (bBlockPtr := bBlk) (basisBase := basis0) (a := 0) (q := n) (n := n) (L_B := 10) (regSave := regSave)
      hslUnpack hslUnpackRows hbuf_bblk hbuf_regSave
      (fun r hr c hc => by
        have heq : basisEntryPtr basis0 (0 + r) c = basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + 0) r c := by
          unfold basisEntryPtr basis0 basisCellPtr; rw [Nat.add_zero, ← hheap_eq]; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
          have hstr : Kind.basis.stride = 168 := (by decide); rw [hstr]; try omega
        rw [hregs_eq, heq]
        exact basis_cellBufOk_of_scratch hscr_le (by rw [← hheap_eq]; exact hsp_lt) (by decide)
          (by omega) (by omega) (by omega))
      (fun r hr c hc => (hcells_b37_val r hr c hc).1)
      (fun r hr c hc => by
        have hv := hcells_b37_val r hr c hc
        have h608 := digit32CellValid_abs_lt_pow608 hv.1
        exact ⟨hv.2.2, h608.2.1, h608.2.2⟩)
      (Or.inr (by unfold regSave bBlk caPtr CA_REGSAVE_OFF CA_B_BLOCK_OFF; omega))
      (fun r hr c hc => Or.inr (by
        unfold basisEntryPtr basis0 basisCellPtr bBlk caPtr CA_B_BLOCK_OFF
        have h1 : Kind.basis.base = 432538256 := by decide
        have h2 : Kind.basis.stride = 168 := by decide
        have h3 := ca_base_off_val
        rw [h1, h2]; omega))
      (fun r hr c hc => Or.inr (by
        unfold basisEntryPtr basis0 basisCellPtr regSave caPtr CA_REGSAVE_OFF
        have h1 : Kind.basis.base = 432538256 := by decide
        have h2 : Kind.basis.stride = 168 := by decide
        have h3 := ca_base_off_val
        rw [h1, h2]; omega))
      (by omega) hn (by decide) (by decide)
      (by unfold w14OffUnpackRows; omega) hret37_al hb37 hx1_37
      (by rw [hrb36 .x10 (by decide), hrb35 .x10 (by decide), hrb34 .x10 (by decide), hrb33 .x10 (by decide),
              hrb32 .x10 (by decide), hrb31 .x10 (by decide), hrb30 .x10 (by decide), hrb29 .x10 (by decide),
              hrb28 .x10 (by decide), hx10_28, hrb26 .x24 (by decide), hs26_regs.1, hx5_27, ca_b_block_bv, bv64_add]
          unfold bBlk caPtr; exact congrArg (BitVec.ofNat 64) (by omega))
      (by rw [hrb36 .x11 (by decide), hrb35 .x11 (by decide), hrb34 .x11 (by decide), hrb33 .x11 (by decide),
              hrb32 .x11 (by decide), hrb31 .x11 (by decide), hx11_31, hrb29 .x27 (by decide), hrb28 .x27 (by decide),
              hrb27 .x27 (by decide), hrb26 .x27 (by decide), hs26_regs.2.2.2, hx5_30, hx5_29, basis_base16_bv, hbasis_ptr_add])
      (by rw [hrb36 .x12 (by decide), hrb35 .x12 (by decide), hrb34 .x12 (by decide), hrb33 .x12 (by decide),
              hrb32 .x12 (by decide), hx12_32])
      (by rw [hrb36 .x13 (by decide), hrb35 .x13 (by decide), hrb34 .x13 (by decide), hrb33 .x13 (by decide),
              hx13_33, show rdW b32 _ = rdW s26 _ by unfold rdW MachineState.getMem; rw [hmb32, hmb31, hmb30, hmb29, hmb28, hmb27]]
          exact hs26_saved_meta.2.2.1)
      (by rw [hrb36 .x14 (by decide), hrb35 .x14 (by decide), hrb34 .x14 (by decide), hx14_34, hx13_33,
              show rdW b32 _ = rdW s26 _ by unfold rdW MachineState.getMem; rw [hmb32, hmb31, hmb30, hmb29, hmb28, hmb27]]
          exact hs26_saved_meta.2.2.1)
      (by rw [hrb36 .x15 (by decide), hrb35 .x15 (by decide), hx15_35])
      (by rw [hrb36 .x16 (by decide), hx16_36]; unfold regSave caPtr CA_REGSAVE_OFF; exact congrArg (BitVec.ofNat 64) (by simp only [BitVec.toNat_ofNat]; try omega))
  have hs37_regs : s37.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s37.getReg .x25 = BitVec.ofNat 64 saveBase ∧
      s37.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s37.getReg .x27 = BitVec.ofNat 64 heap1 := by
    have hke : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s37.getReg r = s26.getReg r := fun r hr => by
      have hcs : IsFullCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl <;> (right; simp [IsCalleeSaved])
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
        rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (hcs37 r hcs).trans ((hrb36 r hne.1).trans ((hrb35 r hne.2.2.2.2.2.2.2.2).trans
        ((hrb34 r hne.2.2.2.2.2.2.2.1).trans ((hrb33 r hne.2.2.2.2.2.2.1).trans ((hrb32 r hne.2.2.2.2.2.1).trans
          ((hrb31 r hne.2.2.2.2.1).trans ((hrb30 r hne.2.2.2.1).trans ((hrb29 r hne.2.1).trans
            ((hrb28 r hne.2.1).trans ((hrb27 r hne.2.2.1).trans (hrb26 r hne.2.1)))))))))))
    exact ⟨(hke .x24 (by simp)).trans hs26_regs.1, (hke .x25 (by simp)).trans hs26_regs.2.1,
           (hke .x26 (by simp)).trans hs26_regs.2.2.1, (hke .x27 (by simp)).trans hs26_regs.2.2.2⟩
  have hs37_bblk : ∀ r (hr : r < n), ∀ c (hc : c < n), getS s37 (bBlk + 8 * ((r * n + c) * 10)) 10 = (st0.b.row ⟨r, hr⟩)[c]'hc := fun r hr c hc =>
    (hvals_bblk r hr c hc).trans (hcells_b37_val r hr c hc).2.1
  have hs37_mem_out : ∀ addr, addr < 2 ^ 64 →
      (addr < bBlk ∨ bBlk + 8 * (n * n * 10) ≤ addr) →
      (addr < regSave ∨ regSave + 72 ≤ addr) →
      rdW s37 addr = rdW s26 addr := fun addr ha h1 h2 => by
    rw [hmem37_b37 addr ha (by rintro (h | h) <;> (unfold InRange at h; omega))]
    unfold rdW MachineState.getMem; rw [hmb37_26]

  have hs37_save_eq : ∀ off < 1320, rdW s37 (saveBase + off) = rdW s26 (saveBase + off) := fun off hoff =>
    hs37_mem_out _ (by have := hbuf_save.lt_pow64; omega)
      (Or.inr (by unfold saveBase bBlk caPtr CA_HOST_SAVE_OFF CA_B_BLOCK_OFF; omega))
      (Or.inr (by unfold saveBase regSave caPtr CA_HOST_SAVE_OFF CA_REGSAVE_OFF; omega))
  have hreal_s37 : Realizes s37 heap1 vals0 := by
    intro cell hpl
    have hfr : CellHeap64.Frame b37 s37 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW s37 _ = rdW b37 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      exact hmem37_b37 _ (by omega) (by
        rintro (h | h)
        · dsimp only [bBlk] at h; unfold InRange caPtr CA_B_BLOCK_OFF at h; omega
        · dsimp only [regSave] at h; unfold InRange caPtr CA_REGSAVE_OFF at h; omega)
    have hold := hreal_b37 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  have rA_pre := ((((((((((((((((ra2.thenDo ra3).thenDo ra4).thenDo ra5).thenDo ra6).thenDo ra7).thenDo ra8).thenDo ra9).thenDo ra10).thenDo ra11).thenDo ra12).thenDo ra13).thenDo ra14).thenDo ra15).thenDo ra16).thenDo ra17).thenDo ra18)
  have rB_pre := ((((((((((rb26.thenDo rb27).thenDo rb28).thenDo rb29).thenDo rb30).thenDo rb31).thenDo rb32).thenDo rb33).thenDo rb34).thenDo rb35).thenDo rb36)
  obtain ⟨stSv, cySv, cSv, hstSv, hcySv⟩ := guardedRunsLe_to_cps rSave
  obtain ⟨stUB, cyUB, cUB, hstUB, hcyUB⟩ := guardedRunsLe_to_cps rUnpB
  have hbud_ub : cyUB ≤ 450000000 := by
    have hdu : digit32UnpackCyc 10 = 309 := rfl
    rw [hdu] at hcyUB
    have h1 : n * (5 + n * (15 + 309)) ≤ 1024 * (5 + 1024 * (15 + 309)) :=
      Nat.mul_le_mul hn (by have := Nat.mul_le_mul_right 324 hn; omega)
    have h2 : n * (5 + n * (16 + 309)) ≤ 1024 * (5 + 1024 * (16 + 309)) :=
      Nat.mul_le_mul hn (by have := Nat.mul_le_mul_right 325 hn; omega)
    omega
  have hst_ub : stUB ≤ 450000000 := by
    have hdu : digit32UnpackCyc 10 = 309 := rfl
    rw [hdu] at hstUB
    have h1 : n * (5 + n * (14 + 309)) ≤ 1024 * (5 + 1024 * (14 + 309)) :=
      Nat.mul_le_mul hn (by have := Nat.mul_le_mul_right 323 hn; omega)
    omega
  exact ⟨s37, _, _, (((guardedRuns_to_cps rA_pre).trans cSv).trans (guardedRuns_to_cps rB_pre)).trans cUB,
    hp37, hs37_regs,
    fun i hi => (hs37_save_eq (8 * i) (by omega)).trans (hs26_saved_w6 i hi),
    ⟨(hs37_save_eq 1280 (by decide)).trans hs26_saved_meta.1,
     (hs37_save_eq 1288 (by decide)).trans hs26_saved_meta.2.1,
     (hs37_save_eq 1296 (by decide)).trans hs26_saved_meta.2.2.1,
     (hs37_save_eq 1304 (by decide)).trans hs26_saved_meta.2.2.2.1,
     (hs37_save_eq 1312 (by decide)).trans hs26_saved_meta.2.2.2.2⟩,
    hs37_bblk,
    fun r hr c hc => by
      rw [← (hcells_b37_val r hr c hc).2.1]
      exact (digit32CellValid_abs_lt_pow608 (hcells_b37_val r hr c hc).1).1,
    hreal_s37,
    fun addr ha hnsv hnb hnr => (hs37_mem_out addr ha hnb hnr).trans (hm26_0.rdW_eq ha hnsv),
    by omega, by omega⟩

/-- **Phase C+D (`w14NestedHandlerCode[37..69]`):** transposes `ca_yukon_in + 8` (`Z'[c, r]`) → `ca_comp_scr`
and packs `Z'ᵀ` (`L_B = 1`) into `heap1.basis[0..k'-1, 0..k'-1]`. -/
private theorem w14_inplace_phase_CD {maxDim S a b p k k' : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hk2 : 2 ≤ k') (hk'Q : k' ≤ W14_MAX_Q)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslPack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffPack) digit32PackCode)
    (hslPackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (Z : Basis k') (hZdet : Z.det ≠ 0) (hZbd : ∀ i j : Fin k', |Z i j| < (2 : Int) ^ 56)
    (vals0 : Heap) (s37 : State)
    (hp37 : s37.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 37))
    (hs37_regs :
      s37.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0) ∧
      s37.getReg .x25 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF) ∧
      s37.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) ∧
      s37.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hs37_kp : rdW s37 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 1312) = BitVec.ofNat 64 k')
    (hreal_s37 : Realizes s37 (w6Heap cfg1 p k a b) vals0)
    (hconst : CellLovasz64.Constants vals0)
    (hinZ_37 : ∀ i j : Fin k',
      getS s37 (yukonOutEntry (caPtr (w6Heap cfg1 p k a b) CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 = Z i j) :
    let heap1 := w6Heap cfg1 p k a b
    let saveBase := caPtr heap1 CA_HOST_SAVE_OFF
    let scrPtr := caPtr heap1 CA_COMP_SCR_OFF
    let regSave := caPtr heap1 CA_REGSAVE_OFF
    ∃ s69 stCD cyCD valsZ,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s37 s69 stCD cyCD ∧
      s69.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 69) ∧
      (s69.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
       s69.getReg .x25 = BitVec.ofNat 64 saveBase ∧
       s69.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
       s69.getReg .x27 = BitVec.ofNat 64 heap1) ∧
      Realizes s69 heap1 valsZ ∧
      CellLovasz64.Constants valsZ ∧
      Initializer64.StoresBasis (project valsZ) (LLLInputBasis.fromBasis Z) ∧
      TargetBounds.Boundary (Core.initial (LLLInputBasis.fromBasis Z)) ∧
      (∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
        (addr < regSave ∨ regSave + 72 ≤ addr) →
        (addr < scrPtr ∨ scrPtr + 8 * (k' * k') ≤ addr) →
        rdW s69 addr = rdW s37 addr) ∧
      (∀ off, off < W6_EXTRA_BYTES → off % 8 = 0 → s69.getMem (w6Addr heap1 off) = s37.getMem (w6Addr heap1 off)) ∧
      stCD ≤ 2500000 ∧ cyCD ≤ 2500000 := by
  intro heap1 saveBase scrPtr regSave
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  let inMat := caPtr heap1 CA_YUKON_IN_OFF + 8
  let basis0 := basisCellPtr heap1 0 0
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hbase_lt : w14EntryBase cfg1 + 4000 ≤ 100000 := by unfold w14EntryBase LBL_w6_entry; omega
  have hsp_sc : heap1 + CellLayout64.scratchBytes ≤ 2 ^ 64 := (hw.hs1.layout_facts hkp hp).2.2.2.2
  have hsp_sc_lt : heap1 + CellLayout64.scratchBytes < 2 ^ 64 := by
    have := w14TotalScratchBytes_val
    have : CellLayout64.scratchBytes = 297132359760 := by decide
    omega
  have hSC : CellLayout64.scratchBytes = 297132359760 := by decide
  have hW6B : W6_BASE_OFF = 297132359760 := by decide
  have hW6E : W6_EXTRA_BYTES = 621240 := w6_extra_bytes_val
  have hCAB : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have hW14S : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  have hsp_w6_lt : heap1 + W6_BASE_OFF + W6_EXTRA_BYTES < 2 ^ 64 := by omega
  have hheap_lt : heap1 + 4096 < 2 ^ 64 := by omega
  have hk1024 : k' ≤ 1024 := by unfold W14_MAX_Q at hk'Q; omega
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk'Q hk'Q
  have hbuf_ca : ∀ off L (hal : off % 8 = 0) (hle : off + 8 * L ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) L w := fun off L hal hle w => by
    rw [hregs_eq, show caPtr heap1 off = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) off by rw [← hheap_eq]]
    exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_save : BufOk regs1 (w6Image cfg1) saveBase 165 true :=
    hbuf_ca CA_HOST_SAVE_OFF 165 (by decide) (by unfold CA_HOST_SAVE_OFF COMP_ARENA_BYTES; decide) true
  have hbuf_regSave : BufOk regs1 (w6Image cfg1) regSave 9 true :=
    hbuf_ca CA_REGSAVE_OFF 9 (by decide) (by decide) true
  have hbuf_scr : BufOk regs1 (w6Image cfg1) scrPtr (k' * k' * 1) false :=
    hbuf_ca CA_COMP_SCR_OFF (k' * k' * 1) (by decide) (by unfold CA_COMP_SCR_OFF COMP_ARENA_BYTES; omega) false
  have hbasis_ptr_add : BitVec.ofNat 64 heap1 + BitVec.ofNat 64 (Kind.basis.base + 16) =
      BitVec.ofNat 64 basis0 := by
    rw [bv64_add]; unfold basis0 basisCellPtr; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
    refine congrArg (BitVec.ofNat 64) ?_; omega
  -- ── PHASE C (37..58): Transpose `ca_yukon_in + 8` (`Z'[c, r]`) → `ca_comp_scr` (`Z'ᵀ[r, c]`) ──
  obtain ⟨c38, rc37, hc38, hmc38, hx5_38, hrc37⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 37 s37 hp37) hp37 (by decide)
  obtain ⟨c39, rc38, hc39, hmc39, hx10_39, hrc38⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 38 c38 hc38) hc38 (by decide)
  obtain ⟨c40, rc39, hc40, hmc40, hx10_40, hrc39⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 39 c39 hc39) hc39 (by decide)
    (by rw [hx10_39, hrc37 .x24 (by decide), hs37_regs.1, hx5_38, ca_yukon_in_bv, bv64_add]; try unfold caPtr) (by decide)
  obtain ⟨c41, rc40, hc41, hmc41, hx5_41, hrc40⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 40 c40 hc40) hc40 (by decide)
  obtain ⟨c42, rc41, hc42, hmc42, hx11_42, hrc41⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 41 c41 hc41) hc41 (by decide)
  have hc42_25 : c42.getReg .x25 = BitVec.ofNat 64 saveBase :=
    (hrc41 .x25 (by decide)).trans ((hrc40 .x25 (by decide)).trans ((hrc39 .x25 (by decide)).trans
      ((hrc38 .x25 (by decide)).trans ((hrc37 .x25 (by decide)).trans hs37_regs.2.1))))
  obtain ⟨c43, rc42, hc43, hmc43, hx12_43, hrc42⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 42 c42 hc42) hc42
    hbuf_save.toRead (i := 164) (by decide) (by rw [hc42_25]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨c44, rc43, hc44, hmc44, hx13_44, hrc43⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 43 c43 hc43) hc43 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hmc44_37 : c44.mem = s37.mem := hmc44.trans (hmc43.trans (hmc42.trans (hmc41.trans (hmc40.trans (hmc39.trans hmc38)))))
  have hx12_44 : c44.getReg .x12 = BitVec.ofNat 64 k' := by
    rw [hrc43 .x12 (by decide), hx12_43,
        show rdW c42 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hmc42, hmc41, hmc40, hmc39, hmc38]]
    exact hs37_kp
  obtain ⟨s58, rTrans, hp58, hcs58, hm58_44, htrans_vals⟩ :=
    w14_inplace_transpose_at hw hkp hp hk'Q hslNest hc44
      (by rw [hrc43 .x10 (by decide), hrc42 .x10 (by decide), hrc41 .x10 (by decide), hrc40 .x10 (by decide), hx10_40]; rfl)
      (by rw [hrc43 .x11 (by decide), hrc42 .x11 (by decide), hx11_42,
              hrc40 .x24 (by decide), hrc39 .x24 (by decide), hrc38 .x24 (by decide), hrc37 .x24 (by decide), hs37_regs.1,
              hx5_41, ca_comp_scr_bv, bv64_add]; unfold caPtr; exact congrArg (BitVec.ofNat 64) (by omega))
      hx12_44 hx13_44
  have hs58_regs : s58.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s58.getReg .x25 = BitVec.ofNat 64 saveBase ∧
      s58.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s58.getReg .x27 = BitVec.ofNat 64 heap1 := by
    have hke : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s58.getReg r = s37.getReg r := fun r hr => by
      have hne : r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (hcs58 r hr).trans ((hrc43 r hne.2.2.2.2).trans ((hrc42 r hne.2.2.2.1).trans ((hrc41 r hne.2.2.1).trans
        ((hrc40 r hne.1).trans ((hrc39 r hne.2.1).trans ((hrc38 r hne.2.1).trans (hrc37 r hne.1)))))))
    exact ⟨(hke .x24 (by simp)).trans hs37_regs.1, (hke .x25 (by simp)).trans hs37_regs.2.1,
           (hke .x26 (by simp)).trans hs37_regs.2.2.1, (hke .x27 (by simp)).trans hs37_regs.2.2.2⟩
  have hs58_scr_Z : ∀ r (hr : r < k'), ∀ c (hc : c < k'), getS s58 (scrPtr + 8 * ((r * k' + c) * 1)) 1 = Z ⟨c, hc⟩ ⟨r, hr⟩ := fun r hr c hc => by
    rw [Nat.mul_one]
    have h1 : getS s58 (scrPtr + 8 * (r * k' + c)) 1 = getS s37 (yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 c r) 1 := by
      apply getS1_eq_of_rdW
      rw [htrans_vals r hr c hc, show rdW c44 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hmc44_37]]
      unfold yukonOutEntry; congr 1; ring
    exact h1.trans (hinZ_37 ⟨c, hc⟩ ⟨r, hr⟩)
  -- ── PHASE D (58..69): Pack `Z'ᵀ` (`ca_comp_scr`, `L_B = 1`) → `heap1.basis[0..k'-1, 0..k'-1]` ──
  obtain ⟨d59, rd58, hd59, hmd59, hx5_59, hrd58⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 58 s58 hp58) hp58 (by decide)
  obtain ⟨d60, rd59, hd60, hmd60, hx10_60, hrd59⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 59 d59 hd59) hd59 (by decide)
  obtain ⟨d61, rd60, hd61, hmd61, hx5_61, hrd60⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 60 d60 hd60) hd60 (by decide)
  obtain ⟨d62, rd61, hd62, hmd62, hx5_62, hrd61⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 61 d61 hd61) hd61 (by decide)
  obtain ⟨d63, rd62, hd63, hmd63, hx11_63, hrd62⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 62 d62 hd62) hd62 (by decide)
  obtain ⟨d64, rd63, hd64, hmd64, hx12_64, hrd63⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 63 d63 hd63) hd63 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hd64_25 : d64.getReg .x25 = BitVec.ofNat 64 saveBase :=
    (hrd63 .x25 (by decide)).trans ((hrd62 .x25 (by decide)).trans ((hrd61 .x25 (by decide)).trans
      ((hrd60 .x25 (by decide)).trans ((hrd59 .x25 (by decide)).trans ((hrd58 .x25 (by decide)).trans hs58_regs.2.1)))))
  obtain ⟨d65, rd64, hd65, hmd65, hx13_65, hrd64⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 64 d64 hd64) hd64
    hbuf_save.toRead (i := 164) (by decide) (by rw [hd64_25]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨d66, rd65, hd66, hmd66, hx14_66, hrd65⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 65 d65 hd65) hd65 (by decide)
  obtain ⟨d67, rd66, hd67, hmd67, hx15_67, hrd66⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 66 d66 hd66) hd66 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hd67_24 : d67.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) :=
    (hrd66 .x24 (by decide)).trans ((hrd65 .x24 (by decide)).trans ((hrd64 .x24 (by decide)).trans
      ((hrd63 .x24 (by decide)).trans ((hrd62 .x24 (by decide)).trans ((hrd61 .x24 (by decide)).trans
        ((hrd60 .x24 (by decide)).trans ((hrd59 .x24 (by decide)).trans ((hrd58 .x24 (by decide)).trans hs58_regs.1))))))))
  obtain ⟨d68, rd67, hd68, hmd68, hx16_68, hrd67⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 67 d67 hd67) hd67 (by decide) hd67_24 (by decide)
  have hjl68 : pcAt (base + 68) + signExtend21 (relJalOff 3709 2988) = pcAt (w14EntryBase cfg1 + w14OffPackRows) := by
    have h1 : base + 68 = w14EntryBase cfg1 + 3709 := by unfold base w14OffEntryLoop; omega
    have h2 : w14EntryBase cfg1 + w14OffPackRows = w14EntryBase cfg1 + 2988 := rfl
    rw [h1, h2]; exact nested_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨d69, rd68, hd69, hmd69, hx1_69, hrd68⟩ := step_jal_ex (regions := regs1) (hf_nest_st hslNest 68 d68 hd68) hd68 hjl68 (by decide)
  have hmd69_58 : d69.mem = s58.mem :=
    hmd69.trans (hmd68.trans (hmd67.trans (hmd66.trans (hmd65.trans (hmd64.trans (hmd63.trans (hmd62.trans (hmd61.trans (hmd60.trans hmd59)))))))))
  have hs58_kp : rdW s58 (saveBase + 1312) = BitVec.ofNat 64 k' := by
    rw [hm58_44.rdW_eq (by have := hbuf_save.lt_pow64; omega) (Or.inr (by dsimp only [saveBase, scrPtr]; unfold caPtr CA_HOST_SAVE_OFF CA_COMP_SCR_OFF; omega)),
        show rdW c44 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hmc44_37]]
    exact hs37_kp
  have hret69_al : (pcAt (base + 69)).toNat % 4 = 0 := by
    unfold pcAt; rw [bv64_toNat_eq (by unfold base w14OffEntryLoop; omega)]; omega
  obtain ⟨s69, rPackZ, hp69, hcs69, hmem69_d69, hpackZ_cells⟩ :=
    w14PackBlockRows_spec (regions := regs1) (entryBase := w14EntryBase cfg1)
      (bBlockPtr := scrPtr) (basisBase := basis0) (a := 0) (q := k') (n := k') (L_B := 1) (regSave := regSave)
      hslPack hslPackRows hbuf_scr hbuf_regSave
      (fun r hr c hc => by
        have heq : basisEntryPtr basis0 (0 + r) c = basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + 0) r c := by
          unfold basisEntryPtr basis0 basisCellPtr; rw [Nat.add_zero, ← hheap_eq]; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
          have hstr : Kind.basis.stride = 168 := (by decide); rw [hstr]; try omega
        rw [hregs_eq, heq]
        exact basis_cellWriteBufOk_of_scratch hscr_le (by rw [← hheap_eq]; exact hsp_lt) (by decide)
          (by omega) (by omega) (by omega))
      (fun r hr c hc => by
        rw [show getS d69 _ 1 = getS s58 _ 1 from getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd69_58], hs58_scr_Z r hr c hc]
        have h56 := hZbd ⟨c, hc⟩ ⟨r, hr⟩
        have hnat : (Z ⟨c, hc⟩ ⟨r, hr⟩).natAbs < 2 ^ 56 := by exact_mod_cast (Int.natCast_natAbs _ ▸ h56)
        exact lt_trans hnat (by decide))
      (Or.inr (by unfold regSave scrPtr caPtr CA_REGSAVE_OFF CA_COMP_SCR_OFF; omega))
      (fun r hr c hc => Or.inl (by
        unfold basisEntryPtr basis0 basisCellPtr scrPtr caPtr CA_COMP_SCR_OFF
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide)
        rw [h1, h2]; omega))
      (fun r hr c hc => Or.inl (by
        unfold basisEntryPtr basis0 basisCellPtr regSave caPtr CA_REGSAVE_OFF
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide)
        rw [h1, h2]; omega))
      (by omega) hk1024 (by decide) (by decide)
      (by unfold w14OffPackRows; omega) hret69_al hd69 hx1_69
      (by rw [hrd68 .x10 (by decide), hrd67 .x10 (by decide), hrd66 .x10 (by decide), hrd65 .x10 (by decide),
              hrd64 .x10 (by decide), hrd63 .x10 (by decide), hrd62 .x10 (by decide), hrd61 .x10 (by decide),
              hrd60 .x10 (by decide), hx10_60, hrd58 .x24 (by decide), hs58_regs.1, hx5_59, ca_comp_scr_bv, bv64_add]
          unfold scrPtr caPtr; exact congrArg (BitVec.ofNat 64) (by omega))
      (by rw [hrd68 .x11 (by decide), hrd67 .x11 (by decide), hrd66 .x11 (by decide), hrd65 .x11 (by decide),
              hrd64 .x11 (by decide), hrd63 .x11 (by decide), hx11_63, hrd61 .x27 (by decide), hrd60 .x27 (by decide),
              hrd59 .x27 (by decide), hrd58 .x27 (by decide), hs58_regs.2.2.2, hx5_62, hx5_61, basis_base16_bv, hbasis_ptr_add])
      (by rw [hrd68 .x12 (by decide), hrd67 .x12 (by decide), hrd66 .x12 (by decide), hrd65 .x12 (by decide),
              hrd64 .x12 (by decide), hx12_64])
      (by rw [hrd68 .x13 (by decide), hrd67 .x13 (by decide), hrd66 .x13 (by decide), hrd65 .x13 (by decide),
              hx13_65, show rdW d64 _ = rdW s58 _ by unfold rdW MachineState.getMem; rw [hmd64, hmd63, hmd62, hmd61, hmd60, hmd59]]
          exact hs58_kp)
      (by rw [hrd68 .x14 (by decide), hrd67 .x14 (by decide), hrd66 .x14 (by decide), hx14_66, hx13_65,
              show rdW d64 _ = rdW s58 _ by unfold rdW MachineState.getMem; rw [hmd64, hmd63, hmd62, hmd61, hmd60, hmd59]]
          exact hs58_kp)
      (by rw [hrd68 .x15 (by decide), hrd67 .x15 (by decide), hx15_67])
      (by rw [hrd68 .x16 (by decide), hx16_68]; unfold regSave caPtr CA_REGSAVE_OFF; exact congrArg (BitVec.ofNat 64) (by simp only [BitVec.toNat_ofNat]; try omega))
  -- Realizes `valsZ` storing `LLLInputBasis.fromBasis Z` on `heap1`, preserving `Constants`!
  have hreal_d69 : Realizes d69 heap1 vals0 := by
    intro cell hpl
    have hfr : CellHeap64.Frame s37 d69 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW d69 _ = rdW s37 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      rw [show rdW d69 _ = rdW s58 _ by unfold rdW MachineState.getMem; rw [hmd69_58],
          hm58_44.rdW_eq (by omega) (Or.inl (by unfold caPtr CA_COMP_SCR_OFF; omega)),
          show rdW c44 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hmc44_37]]
    have hold := hreal_s37 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  let valsZ : Heap := fun cell =>
    match cell.kind with
    | .basis =>
      let r0 := cell.index / 1024; let c0 := cell.index % 1024
      if _ : 0 ≤ r0 ∧ r0 < 0 + k' ∧ c0 < k' then Z ⟨c0, by omega⟩ ⟨r0 - 0, by omega⟩ else vals0 cell
    | _ => vals0 cell
  have hreal_s69 : Realizes s69 heap1 valsZ :=
    realizes_of_pack_basis_rows (newRow := fun r c => if h : r < k' ∧ c < k' then Z ⟨c, h.2⟩ ⟨r, h.1⟩ else 0)
      hreal_d69 hk1024 (by omega) hsp_sc_lt
      (fun r hr c hc => by
        have hp := hpackZ_cells r hr c hc
        have heq : basisEntryPtr basis0 (0 + r) c = basisCellPtr heap1 (0 + r) c := by
          unfold basisEntryPtr basis0 basisCellPtr; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
          have hstr : Kind.basis.stride = 168 := (by decide); rw [hstr]; try omega
        rw [heq] at hp
        refine ⟨hp.2.1, hp.2.2.trans ?_⟩
        rw [dif_pos ⟨hr, hc⟩, show getS d69 _ 1 = getS s58 _ 1 from getS_congr fun _ _ => by unfold rdW MachineState.getMem; rw [hmd69_58]]
        exact hs58_scr_Z r hr c hc)
      (fun cell hpl hnot => packRowsMod_frame_cell' (by omega) hk1024 hmem69_d69
        (by unfold regSave caPtr CA_REGSAVE_OFF; omega) hsp_sc hpl hnot) |> fun h => by
          intro cell hpl; have hr := h cell hpl
          refine ⟨hr.1, hr.2.trans ?_⟩
          cases hck : cell.kind <;> simp only [valsZ, hck]
          split_ifs <;> first | rfl | omega
  have hconst_valsZ : CellLovasz64.Constants valsZ := ⟨hconst.1, hconst.2⟩
  have hstored_Z : Initializer64.StoresBasis (project valsZ) (LLLInputBasis.fromBasis Z) := fun i j => by
    have hcell : CellStaging64.basis i.1 j.1 = Cell.mk .basis (1024 * i.1 + j.1) := rfl
    change valsZ (CellStaging64.basis i.1 j.1) = _
    rw [hcell, LLLInputBasis.entry_fromBasis]
    dsimp only [valsZ]
    have h1 : (1024 * i.1 + j.1) / 1024 = i.1 := by have := j.isLt; omega
    have h2 : (1024 * i.1 + j.1) % 1024 = j.1 := by have := j.isLt; omega
    simp only [h1, h2, Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and, i.isLt, j.isLt, ↓reduceDIte]
  have hZ_bd_entry : TargetBounds.EntryBound (LLLInputBasis.fromBasis Z) := fun i j => by
    rw [LLLInputBasis.entry_fromBasis]
    have h56 := hZbd j i
    have hnat : (Z j i).natAbs < 2 ^ 56 := by exact_mod_cast (Int.natCast_natAbs _ ▸ h56)
    exact lt_trans hnat (by decide : 2 ^ 56 < 2 ^ 544)
  have hZ_indep : (LLLInputBasis.fromBasis Z).independent := LLLInputBasis.fromBasis_independent Z hZdet
  have hZ_bdry : TargetBounds.Boundary (Core.initial (LLLInputBasis.fromBasis Z)) :=
    TargetBounds.Boundary.initial (LLLInputBasis.fromBasis Z) hk1024 hZ_bd_entry hZ_indep

  have hs69_regs : s69.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s69.getReg .x25 = BitVec.ofNat 64 saveBase ∧
      s69.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s69.getReg .x27 = BitVec.ofNat 64 heap1 := by
    have hke : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → s69.getReg r = s58.getReg r := fun r hr => by
      have hcs : IsFullCalleeSaved r := by rcases hr with rfl|rfl|rfl|rfl <;> (right; simp [IsCalleeSaved])
      have hne : r ≠ .x1 ∧ r ≠ .x5 ∧ r ≠ .x10 ∧ r ≠ .x11 ∧ r ≠ .x12 ∧ r ≠ .x13 ∧ r ≠ .x14 ∧ r ≠ .x15 ∧ r ≠ .x16 := by
        rcases hr with rfl|rfl|rfl|rfl <;> decide
      exact (hcs69 r hcs).trans ((hrd68 r hne.1).trans ((hrd67 r hne.2.2.2.2.2.2.2.2).trans
        ((hrd66 r hne.2.2.2.2.2.2.2.1).trans ((hrd65 r hne.2.2.2.2.2.2.1).trans ((hrd64 r hne.2.2.2.2.2.1).trans
          ((hrd63 r hne.2.2.2.2.1).trans ((hrd62 r hne.2.2.2.1).trans ((hrd61 r hne.2.1).trans
            ((hrd60 r hne.2.1).trans ((hrd59 r hne.2.2.1).trans (hrd58 r hne.2.1)))))))))))
    exact ⟨(hke .x24 (by simp)).trans hs58_regs.1, (hke .x25 (by simp)).trans hs58_regs.2.1,
           (hke .x26 (by simp)).trans hs58_regs.2.2.1, (hke .x27 (by simp)).trans hs58_regs.2.2.2⟩
  have hs69_out_mem : ∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      (addr < regSave ∨ regSave + 72 ≤ addr) → rdW s69 addr = rdW s58 addr := fun addr hlo hhi hnr => by
    rw [hmem69_d69 addr (by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega) (by
      rintro (⟨r, hr, c, hc, hrg⟩ | hrg)
      · unfold InRange basisEntryPtr basis0 basisCellPtr at hrg; unfold caPtr at hlo
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide)
        rw [h1, h2] at hrg; omega
      · unfold InRange at hrg; omega)]
    unfold rdW MachineState.getMem; rw [hmd69_58]
  have hs69_w6 : ∀ off, off < W6_EXTRA_BYTES → off % 8 = 0 → s69.getMem (w6Addr heap1 off) = s37.getMem (w6Addr heap1 off) := fun off hoff _ => by
    change rdW s69 (heap1 + W6_BASE_OFF + off) = rdW s37 (heap1 + W6_BASE_OFF + off)
    have hlt64 : heap1 + W6_BASE_OFF + off < 2 ^ 64 := by omega
    have hne_p : ¬PackRowsMod basis0 regSave 0 k' k' (heap1 + W6_BASE_OFF + off) := by
      rintro (⟨r, hr, c, hc, hrg⟩ | hrg)
      · unfold InRange basisEntryPtr basis0 basisCellPtr W6_BASE_OFF at hrg
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := by decide
        have h3 : CellLayout64.scratchBytes = 297132359760 := (by decide); rw [h1, h2, h3] at hrg; omega
      · dsimp only [regSave] at hrg; unfold InRange caPtr CA_REGSAVE_OFF at hrg
        have := w6_extra_bytes_val; omega
    rw [hmem69_d69 _ hlt64 hne_p, show rdW d69 _ = rdW s58 _ by unfold rdW MachineState.getMem; rw [hmd69_58],
        hm58_44.rdW_eq hlt64 (Or.inl (by unfold caPtr CA_COMP_SCR_OFF; omega)),
        show rdW c44 _ = rdW s37 _ by unfold rdW MachineState.getMem; rw [hmc44_37]]

  have rC_pre := ((((((rc37.thenDo rc38).thenDo rc39).thenDo rc40).thenDo rc41).thenDo rc42).thenDo rc43)
  have rD_pre := ((((((((((rd58.thenDo rd59).thenDo rd60).thenDo rd61).thenDo rd62).thenDo rd63).thenDo rd64).thenDo rd65).thenDo rd66).thenDo rd67).thenDo rd68)
  obtain ⟨stTr, cyTr, cTr, hstTr, hcyTr⟩ := guardedRunsLe_to_cps rTrans
  obtain ⟨stPZ, cyPZ, cPZ, hstPZ, hcyPZ⟩ := guardedRunsLe_to_cps rPackZ
  have hk180 : k' ≤ 180 := hk'Q
  have hbud_tr : cyTr ≤ 400000 := by
    have h1 : k' * (5 + k' * 11) ≤ 180 * (5 + 180 * 11) :=
      Nat.mul_le_mul hk180 (by have := Nat.mul_le_mul_right 11 hk180; omega)
    exact le_trans hcyTr (by omega)
  have hst_tr : stTr ≤ 400000 := by
    have h1 : k' * (5 + k' * 10) ≤ 180 * (5 + 180 * 10) :=
      Nat.mul_le_mul hk180 (by have := Nat.mul_le_mul_right 10 hk180; omega)
    exact le_trans hstTr (by omega)
  have hbud_pz : cyPZ ≤ 2000000 := by
    have h1 : k' * (5 + k' * (16 + (16 + 28 * 1))) ≤ 180 * (5 + 180 * 60) :=
      Nat.mul_le_mul hk180 (by have := Nat.mul_le_mul_right 60 hk180; omega)
    exact le_trans hcyPZ (by omega)
  have hst_pz : stPZ ≤ 2000000 := by
    have h1 : k' * (5 + k' * (15 + (16 + 28 * 1))) ≤ 180 * (5 + 180 * 59) :=
      Nat.mul_le_mul hk180 (by have := Nat.mul_le_mul_right 59 hk180; omega)
    exact le_trans hstPZ (by omega)
  exact ⟨s69, _, _, valsZ, (((guardedRuns_to_cps rC_pre).trans cTr).trans (guardedRuns_to_cps rD_pre)).trans cPZ,
    hp69, hs69_regs, hreal_s69, hconst_valsZ, hstored_Z, hZ_bdry,
    fun addr hlo hhi hnr hns => by
      have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
      rw [hs69_out_mem addr hlo hhi hnr, hm58_44.rdW_eq hlt64 hns]
      unfold rdW MachineState.getMem; rw [hmc44_37],
    hs69_w6, by omega, by omega⟩

/-- **Phase E+F (`w14NestedHandlerCode[69..105]`):** runs `Init(k') → HexLLL(k') → hChild(0, k', 0)`
at `w14TightS` (lifted via `w14_tight_lift_host`), and unpacks short vector `v = Z *ᵥ z` to `ca_yukon_out`. -/
private theorem w14_inplace_phase_EF {maxDim S a b p k k' bMax : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hk2 : 2 ≤ k') (hk'Max : k' ≤ bMax) (hk'Q : k' ≤ W14_MAX_Q) (hbMax : bMax ≤ cfg1.beta)
    (hChild : W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax cBound)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffUnpack) digit32UnpackCode)
    (Z : Basis k') (hZdet : Z.det ≠ 0) (hZtri : Z.IsUpperTriangular)
    (hZbd : ∀ i j : Fin k', |Z i j| < (2 : Int) ^ 56)
    (valsZ : Heap) (s69 : State)
    (hp69 : s69.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 69))
    (hs69_regs :
      s69.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0) ∧
      s69.getReg .x25 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF) ∧
      s69.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) ∧
      s69.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hs69_kp : rdW s69 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 1312) = BitVec.ofNat 64 k')
    (hreal_s69 : Realizes s69 (w6Heap cfg1 p k a b) valsZ)
    (hconst_valsZ : CellLovasz64.Constants valsZ)
    (hstored_Z : Initializer64.StoresBasis (project valsZ) (LLLInputBasis.fromBasis Z))
    (hZ_bdry : TargetBounds.Boundary (Core.initial (LLLInputBasis.fromBasis Z)))
    (hce69 : W6CEValid s69 (w6Heap cfg1 p k a b) cfg1.beta) :
    let heap1 := w6Heap cfg1 p k a b
    let outPtr := caPtr heap1 CA_YUKON_OUT_OFF
    let saveBase := caPtr heap1 CA_HOST_SAVE_OFF
    ∃ s105 stEF cyEF valsOut, ∃ z : Fin k' → Int,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s69 s105 stEF cyEF ∧
      s105.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 105) ∧
      (s105.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
       s105.getReg .x25 = BitVec.ofNat 64 saveBase ∧
       s105.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
       s105.getReg .x27 = BitVec.ofNat 64 heap1) ∧
      Realizes s105 heap1 valsOut ∧
      CellLovasz64.Constants valsOut ∧
      (∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
        (addr < outPtr ∨ outPtr + 32 * k' ≤ addr) → rdW s105 addr = rdW s69 addr) ∧
      (∀ off, W6_CE_OFF ≤ off → off < W6_B_OFF → off % 8 = 0 →
        rdW s105 (heap1 + W6_BASE_OFF + off) = rdW s69 (heap1 + W6_BASE_OFF + off)) ∧
      (∃ r : Fin k', z r ≠ 0) ∧
      (∀ i (hi : i < k'), getS s105 (outPtr + 32 * i) 4 = ∑ j : Fin k', Z ⟨i, hi⟩ j * z j) ∧
      (∀ c : Fin k' → Int, (∃ r : Fin k', c r ≠ 0) →
        ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * z j) : Int) : ℝ) ≤
          (1 + (1 : ℝ) / 16384) * ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * c j) : Int) : ℝ)) ∧
      stEF ≤ CapacityBudget.initCap + 12 * CellOuter64.nativeBudget + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100 ∧
      cyEF ≤ CapacityBudget.initCap + 12 * CellOuter64.nativeBudget + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 100 := by
  intro heap1 outPtr saveBase
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  let basis0 := basisCellPtr heap1 0 0
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hbase_lt : w14EntryBase cfg1 + 4000 ≤ 100000 := by unfold w14EntryBase LBL_w6_entry; omega
  have hsp_sc : heap1 + CellLayout64.scratchBytes ≤ 2 ^ 64 := (hw.hs1.layout_facts hkp hp).2.2.2.2
  have hsp_sc_lt : heap1 + CellLayout64.scratchBytes < 2 ^ 64 := by
    have := w14TotalScratchBytes_val
    have : CellLayout64.scratchBytes = 297132359760 := by decide
    omega
  have hSC : CellLayout64.scratchBytes = 297132359760 := by decide
  have hW6B : W6_BASE_OFF = 297132359760 := by decide
  have hW6E : W6_EXTRA_BYTES = 621240 := w6_extra_bytes_val
  have hCAB : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have hW14S : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  have hsp_w6_lt : heap1 + W6_BASE_OFF + W6_EXTRA_BYTES < 2 ^ 64 := by omega
  have hheap_lt : heap1 + 4096 < 2 ^ 64 := by omega
  have hk1024 : k' ≤ 1024 := by unfold W14_MAX_Q at hk'Q; omega
  have hbuf_ca : ∀ off L (hal : off % 8 = 0) (hle : off + 8 * L ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) L w := fun off L hal hle w => by
    rw [hregs_eq, show caPtr heap1 off = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) off by rw [← hheap_eq]]
    exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_slot : BufOk regs1 (w6Image cfg1) heap1 3 true := by
    rw [hregs_eq, hheap_eq, show riscvDimensionOutputBase p k + outputBytes p k a b =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + 0 by omega]
    exact w14_scratch_bufOk hscr_le (by decide) (by rw [w14TotalScratchBytes_val]; decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_w6 : BufOk regs1 (w6Image cfg1) (heap1 + W6_BASE_OFF) 160 true := by
    rw [hregs_eq, hheap_eq]
    exact w14_scratch_bufOk hscr_le (by unfold W6_BASE_OFF; decide)
      (by unfold W6_BASE_OFF; rw [w14TotalScratchBytes_val]; decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_save : BufOk regs1 (w6Image cfg1) saveBase 165 true :=
    hbuf_ca CA_HOST_SAVE_OFF 165 (by decide) (by unfold CA_HOST_SAVE_OFF COMP_ARENA_BYTES; decide) true
  have hca_ptr_add : BitVec.ofNat 64 (heap1 + W6_BASE_OFF) + BitVec.ofNat 64 (W6_EXTRA_BYTES + CA_GUARD_BYTES) =
      BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [bv64_add]; unfold caPtr CA_BASE_OFF; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hsave_ptr_add : BitVec.ofNat 64 (caPtr heap1 0) + BitVec.ofNat 64 CA_HOST_SAVE_OFF =
      BitVec.ofNat 64 saveBase := by
    rw [bv64_add]; unfold saveBase caPtr; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hbasis_ptr_add : BitVec.ofNat 64 heap1 + BitVec.ofNat 64 (Kind.basis.base + 16) =
      BitVec.ofNat 64 basis0 := by
    rw [bv64_add]; unfold basis0 basisCellPtr; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
    refine congrArg (BitVec.ofNat 64) ?_; omega
  have hslot_eq : ∀ sl : Nat, slotAddress heap1 sl = BitVec.ofNat 64 (heap1 + 8 * sl) := fun _ => rfl
  -- `69..75`: load `k'`, write `slot[2] = k'`, `CTRL_N = k'`, `CTRL_SP = 0`, `x28 = x26`, `x29 = x27`, `JAL x1, LBL_fn_call_init`
  obtain ⟨e70, re69, he70, hme70, hx5_70, hre69⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 69 s69 hp69) hp69 hbuf_save.toRead (i := 164) (by decide) (by rw [hs69_regs.2.1]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hx5_70_kp : e70.getReg .x5 = BitVec.ofNat 64 k' := by
    rw [hx5_70]; exact hs69_kp
  obtain ⟨e71, re70, he71, hw_ns2, hfm_ns2, hre70⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 70 e70 he70) he70 hbuf_slot (i := 2) (by decide) (by rw [hre69 .x27 (by decide), hs69_regs.2.2.2]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e72, re71, he72, hw_nN, hfm_nN, hre71⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 71 e71 he71) he71 hbuf_w6 (i := CTRL_N) (by decide) (by rw [hre70 .x26, hre69 .x26 (by decide), hs69_regs.2.2.1]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e73, re72, he73, hw_nSP, hfm_nSP, hre72⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 72 e72 he72) he72 hbuf_w6 (i := CTRL_SP) (by decide) (by rw [hre71 .x26, hre70 .x26, hre69 .x26 (by decide), hs69_regs.2.2.1]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e74, re73, he74, hme74, hx28_74, hre73⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 73 e73 he73) he73 (by decide)
  obtain ⟨e75, re74, he75, hme75, hx29_75, hre74⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 74 e74 he74) he74 (by decide)
  have hf75 : fetch (w6Image cfg1) e75 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3716) LBL_fn_call_init) := by
    have h := fetch_of_slice hslNest (k := 75) (by rw [w14NestedHandlerCode_length]; decide) he75
    rwa [w14NestedHandlerCode_getElem_75] at h
  have hjl75 : pcAt (base + 75) + signExtend21 (relJalOff (w14EntryBase cfg1 + 3716) LBL_fn_call_init) = pcAt LBL_fn_call_init := by
    rw [show base + 75 = w14EntryBase cfg1 + 3716 by unfold base w14OffEntryLoop; omega]
    exact w14JalAbs_pc_eq (by omega) (by decide)
  obtain ⟨eInit0, re75, heInit0, hmeInit0, hx1_Init0, hre75⟩ := step_jal_ex (regions := regs1) hf75 he75 hjl75 (by decide)
  have hmeInit0_73 : eInit0.mem = e73.mem := hmeInit0.trans (hme75.trans hme74)
  have heInit0_28 : eInit0.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hre75 .x28 (by decide)).trans ((hre74 .x28 (by decide)).trans (hx28_74.trans
      ((hre72 .x26).trans ((hre71 .x26).trans ((hre70 .x26).trans ((hre69 .x26 (by decide)).trans hs69_regs.2.2.1))))))
  have heInit0_29 : eInit0.getReg .x29 = BitVec.ofNat 64 heap1 :=
    (hre75 .x29 (by decide)).trans (hx29_75.trans ((hre73 .x27 (by decide)).trans
      ((hre72 .x27).trans ((hre71 .x27).trans ((hre70 .x27).trans ((hre69 .x27 (by decide)).trans hs69_regs.2.2.2))))))
  have heInit0_rd_ne : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + 16 → addr ≠ heap1 + W6_BASE_OFF + 48 →
      addr ≠ heap1 + W6_BASE_OFF + 40 → rdW eInit0 addr = rdW s69 addr := fun addr ha h1 h2 h3 => by
    rw [show rdW eInit0 addr = rdW e73 addr by unfold rdW MachineState.getMem; rw [hmeInit0_73],
        hfm_nSP addr ha (by unfold CTRL_SP; omega), hfm_nN addr ha (by unfold CTRL_N; omega),
        hfm_ns2 addr ha (by omega)]
    unfold rdW MachineState.getMem; rw [hme70]
  have heInit0_real : Realizes eInit0 heap1 valsZ := by
    intro cell hpl
    have hfr : CellHeap64.Frame s69 eInit0 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW eInit0 _ = rdW s69 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      have hlo_off : 512 ≤ cell.offset := by
        have : 512 ≤ cell.kind.base := (by cases cell.kind <;> decide); unfold Cell.offset; omega
      exact heInit0_rd_ne _ (by omega) (by omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega)
    have hold := hreal_s69 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  have heInit0_slot2 : eInit0.getMem (slotAddress heap1 2) = BitVec.ofNat 64 k' := by
    rw [hslot_eq 2]; change rdW eInit0 (heap1 + 8 * 2) = _
    rw [show rdW eInit0 _ = rdW e73 _ by unfold rdW MachineState.getMem; rw [hmeInit0_73],
        hfm_nSP _ (by omega) (by unfold W6_BASE_OFF CTRL_SP; omega),
        hfm_nN _ (by omega) (by unfold W6_BASE_OFF CTRL_N; omega)]
    exact hw_ns2.trans hx5_70_kp
  have heInit0_ctrlN : eInit0.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k' := by
    rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_N; change rdW eInit0 (heap1 + W6_BASE_OFF + 48) = _
    rw [show rdW eInit0 _ = rdW e73 _ by unfold rdW MachineState.getMem; rw [hmeInit0_73],
        hfm_nSP _ (by omega) (by unfold CTRL_SP; omega)]
    exact hw_nN.trans ((hre70 .x5).trans hx5_70_kp)
  have heInit0_ctrlSP : eInit0.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
    rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_SP; change rdW eInit0 (heap1 + W6_BASE_OFF + 40) = _
    rw [show rdW eInit0 _ = rdW e73 _ by unfold rdW MachineState.getMem; rw [hmeInit0_73]]
    exact hw_nSP.trans (Compressor.Common.getReg_x0 _)
  have heInit0_ce : W6CEValid eInit0 heap1 cfg1.beta := fun r hr1 hr2 => by
    unfold w6CEAddr w6Addr; change rdW eInit0 (heap1 + W6_BASE_OFF + (W6_CE_OFF + r * 8)) = _
    rw [heInit0_rd_ne _ (by have : W6_CE_OFF = 9480 := rfl; omega)
          (by have : W6_CE_OFF = 9480 := rfl; have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)]
    exact hce69 r hr1 hr2
  -- Call 1: `w6_call_init_at` at `w14TightS` on `k'`, lifted to host `S` via `w14_tight_lift_host`!
  obtain ⟨s76, stI1, cyI1, cI1_t, hp76, hx28_76, hx29_76, _, hreal_76, hslots_76, hext_76, hstI1, hcyI1⟩ :=
    w6_call_init_at hw.tight_spaceOk hkp hp k' valsZ eInit0 (pcAt (base + 76)) heInit0
      (by rw [hx1_Init0]; try (congr 1; unfold base; omega)) (pcAt_even _) heInit0_28 heInit0_29 hk1024
      heInit0_slot2 heInit0_real (w6_initializer_safe_of_boundary valsZ (LLLInputBasis.fromBasis Z) hk1024 hZ_bdry hstored_Z)
  obtain ⟨cI1, hI1_ca⟩ := w14_tight_lift_host hw hkp hp cI1_t
  let valsI1 := executeCalls ((Initializer64.plan k').map liftCall) valsZ
  have hview_76 : Controller64.NativeView (project valsI1) (Core.initial (LLLInputBasis.fromBasis Z)) :=
    CellPlan64.initializer_native valsZ hk1024 (LLLInputBasis.fromBasis Z) hstored_Z
  have hconst_76 : CellLovasz64.Constants valsI1 := HermiteSVP.W6.ExecEuclid.eu_init_constants valsZ hconst_valsZ
  -- `76`: `JAL x1, LBL_fn_call_hexlll`
  have hf76 : fetch (w6Image cfg1) s76 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3717) LBL_fn_call_hexlll) := by
    have h := fetch_of_slice hslNest (k := 76) (by rw [w14NestedHandlerCode_length]; decide) hp76
    rwa [w14NestedHandlerCode_getElem_76] at h
  have hjl76 : pcAt (base + 76) + signExtend21 (relJalOff (w14EntryBase cfg1 + 3717) LBL_fn_call_hexlll) = pcAt LBL_fn_call_hexlll := by
    rw [show base + 76 = w14EntryBase cfg1 + 3717 by unfold base w14OffEntryLoop; omega]
    exact w14JalAbs_pc_eq (by omega) (by decide)
  obtain ⟨eHex0, re76, heHex0, hmeHex0, hx1_Hex0, hre76⟩ := step_jal_ex (regions := regs1) hf76 hp76 hjl76 (by decide)
  -- Call 2: `w6_call_hexlll_at` at `w14TightS` on `k'`, lifted to host `S` via `w14_tight_lift_host`!
  obtain ⟨s77, stH, cyH, valsH, stH_lll, cHex_t, hp77, hx28_77, hx29_77, _, hreal_77, hview_77, hbdry_77, _, hconst_77,
          _, _, hlat_77, hslots_77, hext_77, hstH, hcyH⟩ :=
    w6_call_hexlll_at hw.tight_spaceOk hkp hp k' valsI1 (Core.initial (LLLInputBasis.fromBasis Z)) eHex0 (pcAt (base + 77))
      heHex0 (by rw [hx1_Hex0]; try (congr 1; unfold base; omega)) (pcAt_even _)
      ((hre76 .x28 (by decide)).trans hx28_76) ((hre76 .x29 (by decide)).trans hx29_76)
      (by omega) hk1024
      (by unfold MachineState.getMem; rw [hmeHex0]; exact (hslots_76 2 (by simp)).trans heInit0_slot2)
      (by unfold MachineState.getMem; rw [hmeHex0]
          exact (hext_76 (CTRL_N * 8) (by decide) (by decide) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> decide)).trans heInit0_ctrlN)
      (realizes_of_memory hreal_76 hmeHex0) hview_76 hZ_bdry hconst_76
  obtain ⟨cHex, hHex_ca⟩ := w14_tight_lift_host hw hkp hp cHex_t
  -- `77..81`: set `CTRL_CUR_POS = 0, CTRL_CUR_S = k', CTRL_CUR_IS_TOP = 0`, `JAL x1, LBL_fn_solve_block`
  have hs77_ctrlN : s77.getMem (w6CtrlAddr heap1 CTRL_N) = BitVec.ofNat 64 k' := by
    rw [w6CtrlAddr_eq]
    rw [hext_77 (CTRL_N * 8) (by decide) (by decide) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> decide)]
    unfold MachineState.getMem; rw [hmeHex0]
    exact (hext_76 (CTRL_N * 8) (by decide) (by decide) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> decide)).trans heInit0_ctrlN
  have hs77_ctrlSP : s77.getMem (w6CtrlAddr heap1 CTRL_SP) = 0#64 := by
    rw [w6CtrlAddr_eq]
    rw [hext_77 (CTRL_SP * 8) (by decide) (by decide) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> decide)]
    unfold MachineState.getMem; rw [hmeHex0]
    exact (hext_76 (CTRL_SP * 8) (by decide) (by decide) (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> decide)).trans heInit0_ctrlSP
  have hs77_ce : W6CEValid s77 heap1 cfg1.beta := fun r hr1 hr2 => by
    unfold w6CEAddr
    rw [hext_77 (W6_CE_OFF + r * 8) (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)
          (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; have : W6_CE_OFF = 9480 := rfl; rcases hc with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_PHASE]; omega))]
    unfold MachineState.getMem; rw [hmeHex0]
    exact (hext_76 (W6_CE_OFF + r * 8) (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)
          (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; have : W6_CE_OFF = 9480 := rfl; rcases hc with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega))).trans (heInit0_ce r hr1 hr2)
  obtain ⟨e78, re77, he78, hw_cp, hfm_cp, hre77⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 77 s77 hp77) hp77 hbuf_w6 (i := CTRL_CUR_POS) (by decide) (by rw [hx28_77]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e79, re78, he79, hme79, hx5_79, hre78⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 78 e78 he78) he78 hbuf_w6.toRead (i := CTRL_N) (by decide) (by rw [hre77 .x28, hx28_77]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hx5_79_kp : e79.getReg .x5 = BitVec.ofNat 64 k' := by
    rw [hx5_79, hfm_cp _ (by unfold CTRL_N; omega) (by unfold CTRL_N CTRL_CUR_POS; omega)]
    exact hs77_ctrlN
  obtain ⟨e80, re79, he80, hw_cs, hfm_cs, hre79⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 79 e79 he79) he79 hbuf_w6 (i := CTRL_CUR_S) (by decide) (by rw [hre78 .x28 (by decide), hre77 .x28, hx28_77]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨e81, re80, he81, hw_ct, hfm_ct, hre80⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 80 e80 he80) he80 hbuf_w6 (i := CTRL_CUR_IS_TOP) (by decide) (by rw [hre79 .x28, hre78 .x28 (by decide), hre77 .x28, hx28_77]; exact bv64_add_sext12_nat (by decide))
  have hf81 : fetch (w6Image cfg1) e81 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3722) LBL_fn_solve_block) := by
    have h := fetch_of_slice hslNest (k := 81) (by rw [w14NestedHandlerCode_length]; decide) he81
    rwa [w14NestedHandlerCode_getElem_81] at h
  have hjl81 : pcAt (base + 81) + signExtend21 (relJalOff (w14EntryBase cfg1 + 3722) LBL_fn_solve_block) = pcAt LBL_fn_solve_block := by
    rw [show base + 81 = w14EntryBase cfg1 + 3722 by unfold base w14OffEntryLoop; omega]
    exact w14JalAbs_pc_eq (by omega) (by decide)
  obtain ⟨eCh0, re81, heCh0, hmeCh0, hx1_Ch0, hre81⟩ := step_jal_ex (regions := regs1) hf81 he81 hjl81 (by decide)
  have heCh0_rd_ne : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF + 64 →
      addr ≠ heap1 + W6_BASE_OFF + 72 → addr ≠ heap1 + W6_BASE_OFF + 88 → rdW eCh0 addr = rdW s77 addr := fun addr ha h1 h2 h3 => by
    rw [show rdW eCh0 addr = rdW e81 addr by unfold rdW MachineState.getMem; rw [hmeCh0],
        hfm_ct addr ha (by unfold CTRL_CUR_IS_TOP; omega), hfm_cs addr ha (by unfold CTRL_CUR_S; omega),
        show rdW e79 addr = rdW e78 addr by unfold rdW MachineState.getMem; rw [hme79],
        hfm_cp addr ha (by unfold CTRL_CUR_POS; omega)]
  have heCh0_real : Realizes eCh0 heap1 valsH := by
    intro cell hpl
    have hfr : CellHeap64.Frame s77 eCh0 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW eCh0 _ = rdW s77 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      exact heCh0_rd_ne _ (by omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega)
    have hold := hreal_77 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  -- Call 3: `hChild.call 0 k'` at `w14TightS`, lifted to host `S` via `w14_tight_lift_host`!
  obtain ⟨s82, stC, cyC, valsOut, stOut, cCh_t, hp82, hx28_82, hx29_82, _, hreal_82, hview_82, hbdry_82, hconst_82,
          _, _, _, hlat_82, _, hsvp_82, _, _, hext_82, hstC, hcyC⟩ :=
    hChild.call 0 k' hk2 hk'Max (by omega) stH_lll valsH eCh0 (pcAt (base + 82)) heCh0
      (by rw [hx1_Ch0]; try (congr 1; unfold base; omega)) (pcAt_even _)
      ((hre81 .x28 (by decide)).trans ((hre80 .x28).trans ((hre79 .x28).trans ((hre78 .x28 (by decide)).trans ((hre77 .x28).trans hx28_77)))))
      ((hre81 .x29 (by decide)).trans ((hre80 .x29).trans ((hre79 .x29).trans ((hre78 .x29 (by decide)).trans ((hre77 .x29).trans hx29_77)))))
      (by rw [hslot_eq 2]; change rdW eCh0 (heap1 + 16) = _; rw [heCh0_rd_ne _ (by omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega)]
          exact (hslots_77 2 (by simp)).trans (by unfold MachineState.getMem; rw [hmeHex0]; exact (hslots_76 2 (by simp)).trans heInit0_slot2))
      (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_N; change rdW eCh0 (heap1 + W6_BASE_OFF + 48) = _
          rw [heCh0_rd_ne _ (by omega) (by omega) (by omega) (by omega)]; exact hs77_ctrlN)
      (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_SP; change rdW eCh0 (heap1 + W6_BASE_OFF + 40) = _
          rw [heCh0_rd_ne _ (by omega) (by omega) (by omega) (by omega)]; exact hs77_ctrlSP)
      (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_POS; change rdW eCh0 (heap1 + W6_BASE_OFF + 64) = 0#64
          rw [show rdW eCh0 _ = rdW e81 _ by unfold rdW MachineState.getMem; rw [hmeCh0],
              hfm_ct _ (by omega) (by unfold CTRL_CUR_IS_TOP; omega),
              hfm_cs _ (by omega) (by unfold CTRL_CUR_S; omega),
              show rdW e79 _ = rdW e78 _ by unfold rdW MachineState.getMem; rw [hme79]]
          exact hw_cp.trans (Compressor.Common.getReg_x0 _))
      (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_S; change rdW eCh0 (heap1 + W6_BASE_OFF + 72) = BitVec.ofNat 64 k'
          rw [show rdW eCh0 _ = rdW e81 _ by unfold rdW MachineState.getMem; rw [hmeCh0],
              hfm_ct _ (by omega) (by unfold CTRL_CUR_IS_TOP; omega)]
          exact hw_cs.trans hx5_79_kp)
      (by rw [w6CtrlAddr_eq]; unfold w6Addr CTRL_CUR_IS_TOP; change rdW eCh0 (heap1 + W6_BASE_OFF + 88) = 0#64
          rw [show rdW eCh0 _ = rdW e81 _ by unfold rdW MachineState.getMem; rw [hmeCh0]]
          exact hw_ct.trans (Compressor.Common.getReg_x0 _))
      heCh0_real hview_77 hbdry_77 hconst_77 (fun _ _ h => by omega)
      (fun r hr1 hr2 => by
        unfold w6CEAddr w6Addr; change rdW eCh0 (heap1 + W6_BASE_OFF + (W6_CE_OFF + r * 8)) = _
        rw [heCh0_rd_ne _ (by have : W6_CE_OFF = 9480 := rfl; omega)
              (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)]
        exact hs77_ce r hr1 (by omega))
  obtain ⟨cCh, hCh_ca⟩ := w14_tight_lift_host hw hkp hp cCh_t
  -- All of `compArena` is 100% preserved across `s69 → s82`!
  have hs82_ca_eq_s69 : ∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      rdW s82 addr = rdW s69 addr := fun addr hlo hhi => by
    have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
    have hgt_w6 : heap1 + W6_BASE_OFF + W6_EXTRA_BYTES ≤ addr := by
      unfold caPtr CA_BASE_OFF at hlo; omega
    have h1 : rdW s82 addr = rdW eCh0 addr := hCh_ca addr hlo hhi
    have h2 : rdW eCh0 addr = rdW s77 addr := heCh0_rd_ne addr hlt64 (by have := w6_extra_bytes_val; omega) (by have := w6_extra_bytes_val; omega) (by have := w6_extra_bytes_val; omega)
    have h3 : rdW s77 addr = rdW eHex0 addr := hHex_ca addr hlo hhi
    have h4 : rdW eHex0 addr = rdW s76 addr := by unfold rdW MachineState.getMem; rw [hmeHex0]
    have h5 : rdW s76 addr = rdW eInit0 addr := hI1_ca addr hlo hhi
    have h6 : rdW eInit0 addr = rdW s69 addr := heInit0_rd_ne addr hlt64 (by unfold W6_BASE_OFF at hgt_w6; omega) (by have := w6_extra_bytes_val; omega) (by have := w6_extra_bytes_val; omega)
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
  -- Extract short vector `v = Z *ᵥ z` and `< 2^57` coordinate bound!
  obtain ⟨⟨z, hz_nz, hz_eq⟩, hsvp_Z, hv_bd⟩ :=
    w14_nested_approxSVP_to_short (by omega) Z hZdet hZtri hZbd stOut hbdry_82
      (fun w => (hlat_82 w).trans (hlat_77 w)) hsvp_82
  -- ── PHASE F (82..105): Reload bases & unpack `heap1.basis[0, 0..k'-1]` → `ca_yukon_out` ──
  obtain ⟨f83, rf82, hf83, hmf83, hx26_83, hrf82⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 82 s82 hp82) hp82 (by decide)
  obtain ⟨f84, rf83, hf84, hmf84, hx27_84, hrf83⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 83 f83 hf83) hf83 (by decide)
  obtain ⟨f85, rf84, hf85, hmf85, hx5_85, hrf84⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 84 f84 hf84) hf84 (by decide)
  obtain ⟨f86, rf85, hf86, hmf86, hx5_86, hrf85⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 85 f85 hf85) hf85 (by decide)
  obtain ⟨f87, rf86, hf87, hmf87, hx24_87, hrf86⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 86 f86 hf86) hf86 (by decide)
  obtain ⟨f88, rf87, hf88, hmf88, hx5_88, hrf87⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 87 f87 hf87) hf87 (by decide)
  obtain ⟨f89, rf88, hf89, hmf89, hx25_89, hrf88⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 88 f88 hf88) hf88 (by decide)
  obtain ⟨f90, rf89, hf90, hmf90, hx5_90, hrf89⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 89 f89 hf89) hf89 (by decide)
  obtain ⟨f91, rf90, hf91, hmf91, hx19_91, hrf90⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 90 f90 hf90) hf90 (by decide)
  have hf89_24 : f89.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [hrf88 .x24 (by decide), hrf87 .x24 (by decide), hx24_87, hrf85 .x26 (by decide), hrf84 .x26 (by decide),
        hrf83 .x26 (by decide), hx26_83, hx28_82, hx5_86, hx5_85, ca_guard_extra_bv, hca_ptr_add]
  have hf89_25 : f89.getReg .x25 = BitVec.ofNat 64 saveBase := by
    rw [hx25_89, hrf87 .x24 (by decide), hx24_87, hrf85 .x26 (by decide), hrf84 .x26 (by decide),
        hrf83 .x26 (by decide), hx26_83, hx28_82, hx5_86, hx5_85, ca_guard_extra_bv, hca_ptr_add, hx5_88, ca_host_save_bv, hsave_ptr_add]
  have hf89_26 : f89.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hrf88 .x26 (by decide)).trans ((hrf87 .x26 (by decide)).trans ((hrf86 .x26 (by decide)).trans
      ((hrf85 .x26 (by decide)).trans ((hrf84 .x26 (by decide)).trans ((hrf83 .x26 (by decide)).trans (hx26_83.trans hx28_82))))))
  have hf89_27 : f89.getReg .x27 = BitVec.ofNat 64 heap1 :=
    (hrf88 .x27 (by decide)).trans ((hrf87 .x27 (by decide)).trans ((hrf86 .x27 (by decide)).trans
      ((hrf85 .x27 (by decide)).trans ((hrf84 .x27 (by decide)).trans (hx27_84.trans ((hrf82 .x29 (by decide)).trans hx29_82))))))
  obtain ⟨f92, rf91, hf92, hmf92, hx20_92, hrf91⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 91 f91 hf91) hf91
    hbuf_save.toRead (i := 164) (by decide) (by rw [hrf90 .x25 (by decide), hrf89 .x25 (by decide), hf89_25]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨f93, rf92, hf93, hmf93, hx21_93, hrf92⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 92 f92 hf92) hf92 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  obtain ⟨f94, rf93, hf94, hmf94, hx5_94, hrf93⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 93 f93 hf93) hf93 (by decide)
  obtain ⟨f95, rf94, hf95, hmf95, hx5_95, hrf94⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 94 f94 hf94) hf94 (by decide)
  obtain ⟨f96, rf95, hf96, hmf96, hx22_96, hrf95⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 95 f95 hf95) hf95 (by decide)
  have hmf96_82 : f96.mem = s82.mem :=
    hmf96.trans (hmf95.trans (hmf94.trans (hmf93.trans (hmf92.trans (hmf91.trans (hmf90.trans (hmf89.trans
      (hmf88.trans (hmf87.trans (hmf86.trans (hmf85.trans (hmf84.trans hmf83))))))))))))
  have hf96_keep : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → f96.getReg r = f89.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x19 ∧ r ≠ .x20 ∧ r ≠ .x21 ∧ r ≠ .x22 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hrf95 r hne.2.2.2.2).trans ((hrf94 r hne.1).trans ((hrf93 r hne.1).trans ((hrf92 r hne.2.2.2.1).trans
      ((hrf91 r hne.2.2.1).trans ((hrf90 r hne.2.1).trans (hrf89 r hne.1))))))
  let vFn : Nat → Int := fun j => if hj : j < k' then (stOut.b.row ⟨0, by omega⟩)[j]'hj else 0
  have hcells_f96 : ∀ j < k',
      Digit32CellValid f96 (basisCellPtr heap1 0 j) 19 ∧
      cellUsedLen f96 (basisCellPtr heap1 0 j) ≤ 8 ∧
      cellIntVal f96 (basisCellPtr heap1 0 j) = vFn j ∧
      |vFn j| < (2 : Int) ^ 57 := fun j hj => by
    have hreal_f96 : Realizes f96 heap1 valsOut := realizes_of_memory hreal_82 hmf96_82
    obtain ⟨hdv, hint, hulen⟩ := digit32CellValid_of_realizes_basis (r := 0) (c := j) hreal_f96 (by decide)
      (by unfold W14_MAX_Q at hk'Q; omega) hsp_sc
    have hveq : valsOut (CellStaging64.basis 0 j) = vFn j := by
      dsimp only [vFn]; rw [dif_pos hj]; exact hview_82.basis ⟨0, by omega⟩ ⟨j, hj⟩
    have hvj_bd : |vFn j| < (2 : Int) ^ 57 := by dsimp only [vFn]; rw [dif_pos hj]; exact hv_bd ⟨j, hj⟩
    have hpl : (Cell.mk .basis (1024 * 0 + j)).placed := by
      change 1024 * 0 + j < Kind.basis.count; have : Kind.basis.count = 1048576 := (by decide); unfold W14_MAX_Q at hk'Q; omega
    have hcv := (hreal_f96 (Cell.mk .basis (1024 * 0 + j)) hpl).1
    have hcval := (hreal_f96 (Cell.mk .basis (1024 * 0 + j)) hpl).2
    rw [← basisCellPtr_eq_cell_pointer] at hcv
    have hval_eq_v : Digit32Cell.value f96 (BitVec.ofNat 64 (basisCellPtr heap1 0 j)) = vFn j := by
      rw [basisCellPtr_eq_cell_pointer]; exact hcval.trans hveq
    exact ⟨hdv, by rw [hulen]; exact digit32_canonical_usedLen_le hcv (by decide) (by rw [hval_eq_v]; exact lt_trans hvj_bd (by norm_num)),
           hint.trans hveq, hvj_bd⟩
  obtain ⟨s105, rUnpV, hp105, hcs105, hm105_f96, hvals_v⟩ :=
    w14_inplace_unpack_row0_at hw hkp hp hk'Q hslNest hslUnpack hf96
      (by rw [hrf95 .x19 (by decide), hrf94 .x19 (by decide), hrf93 .x19 (by decide), hrf92 .x19 (by decide),
              hrf91 .x19 (by decide), hx19_91, hrf89 .x24 (by decide), hf89_24, hx5_90, ca_yukon_out_bv, bv64_add]
          unfold caPtr; exact congrArg (BitVec.ofNat 64) (by omega))
      (by rw [hrf95 .x20 (by decide), hrf94 .x20 (by decide), hrf93 .x20 (by decide), hrf92 .x20 (by decide), hx20_92,
              show rdW f91 _ = rdW s82 _ by unfold rdW MachineState.getMem; rw [hmf91, hmf90, hmf89, hmf88, hmf87, hmf86, hmf85, hmf84, hmf83],
              hs82_ca_eq_s69 _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)]
          exact hs69_kp)
      (by rw [hrf95 .x21 (by decide), hrf94 .x21 (by decide), hrf93 .x21 (by decide), hx21_93])
      (by rw [hx22_96, hrf94 .x27 (by decide), hrf93 .x27 (by decide), hrf92 .x27 (by decide), hrf91 .x27 (by decide),
              hrf90 .x27 (by decide), hrf89 .x27 (by decide), hf89_27, hx5_95, hx5_94, basis_base16_bv, hbasis_ptr_add])
      hcells_f96
  have hs105_regs : s105.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s105.getReg .x25 = BitVec.ofNat 64 saveBase ∧
      s105.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s105.getReg .x27 = BitVec.ofNat 64 heap1 :=
    ⟨(hcs105 .x24 (by simp)).trans ((hf96_keep .x24 (by simp)).trans hf89_24),
     (hcs105 .x25 (by simp)).trans ((hf96_keep .x25 (by simp)).trans hf89_25),
     (hcs105 .x26 (by simp)).trans ((hf96_keep .x26 (by simp)).trans hf89_26),
     (hcs105 .x27 (by simp)).trans ((hf96_keep .x27 (by simp)).trans hf89_27)⟩

  have hreal_105 : Realizes s105 heap1 valsOut := by
    intro cell hpl
    have hfr : CellHeap64.Frame s82 s105 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW s105 _ = rdW s82 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      rw [hm105_f96.rdW_eq (by omega) (Or.inl (by unfold caPtr CA_YUKON_OUT_OFF; omega))]
      unfold rdW MachineState.getMem; rw [hmf96_82]
    have hold := hreal_82 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  have rE_pre := ((((((re69.thenDo re70).thenDo re71).thenDo re72).thenDo re73).thenDo re74).thenDo re75)
  have rE_mid := ((((re77.thenDo re78).thenDo re79).thenDo re80).thenDo re81)
  have rF_pre := (((((((((((((rf82.thenDo rf83).thenDo rf84).thenDo rf85).thenDo rf86).thenDo rf87).thenDo rf88).thenDo rf89).thenDo rf90).thenDo rf91).thenDo rf92).thenDo rf93).thenDo rf94).thenDo rf95)
  obtain ⟨stUV, cyUV, cUV, hstUV, hcyUV⟩ := guardedRunsLe_to_cps rUnpV
  have cEF := (((((((guardedRuns_to_cps rE_pre).trans cI1).trans (guardedRuns_to_cps re76)).trans cHex).trans
    (guardedRuns_to_cps rE_mid)).trans cCh).trans (guardedRuns_to_cps rF_pre)).trans cUV
  refine ⟨s105, _, _, valsOut, z, cEF, hp105, hs105_regs, hreal_105, hconst_82, ?_, ?_, hz_nz, ?_, ?_, ?_, ?_⟩
  · intro addr hlo hhi hno
    have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
    rw [hm105_f96.rdW_eq hlt64 hno, show rdW f96 addr = rdW s82 addr by unfold rdW MachineState.getMem; rw [hmf96_82]]
    exact hs82_ca_eq_s69 addr hlo hhi
  · intro off hce1 hce2 hmod
    have hce_off : W6_CE_OFF = 9480 := rfl
    have hb_off : W6_B_OFF = 10928 := rfl
    have hlt_off : heap1 + W6_BASE_OFF + off < 2 ^ 64 := by omega
    rw [hm105_f96.rdW_eq hlt_off (Or.inl (by unfold caPtr CA_YUKON_OUT_OFF; omega)),
        show rdW f96 _ = rdW s82 _ by unfold rdW MachineState.getMem; rw [hmf96_82]]
    have hch_ce := hext_82 off (by omega) hmod (Or.inr (Or.inr ⟨hce1, hce2⟩))
    change rdW s82 _ = rdW eCh0 _ at hch_ce
    rw [hch_ce, heCh0_rd_ne _ hlt_off (by omega) (by omega) (by omega)]
    have hhex_ce := hext_77 off (by have := w6_extra_bytes_val; omega) hmod
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC, CTRL_PHASE]; omega))
    change rdW s77 _ = rdW eHex0 _ at hhex_ce
    rw [hhex_ce, show rdW eHex0 _ = rdW s76 _ by unfold rdW MachineState.getMem; rw [hmeHex0]]
    have hi1_ce := hext_76 off (by have := w6_extra_bytes_val; omega) hmod
      (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega))
    change rdW s76 _ = rdW eInit0 _ at hi1_ce
    rw [hi1_ce, heInit0_rd_ne _ hlt_off (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by omega) (by omega)]
  · intro i hi; rw [hvals_v i hi]; dsimp only [vFn]; rw [dif_pos hi]; exact hz_eq ⟨i, hi⟩
  · have hk0 : 0 < k' := Nat.lt_of_lt_of_le (by decide : 0 < 2) hk2
    have hvz : (fun i : Fin k' => (stOut.b.row ⟨0, hk0⟩)[i.1]'i.2) = (fun i : Fin k' => ∑ j : Fin k', Z i j * z j) := funext hz_eq
    rwa [← hvz]
  · omega
  · omega

/-- **Phase G (`w14NestedHandlerCode[105..145] → retPC`):** restores `slot[0..2]`, `w6Base1[0..1272]`,
packs host `basis` from `ca_B_block`, rebuilds host GSO via `Init(n)`, restores `CTRL_MODE`/`CTRL_RET_PC` +
`x30 := n`, and `JALR`s back to `retPC`. -/
private theorem w14_inplace_phase_G {maxDim S a b p k n : Nat} {cfg1 : W6Config}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn1 : 1 ≤ n) (hn : n ≤ 1024)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslPack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffPack) digit32PackCode)
    (hslPackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (st0 : Core.State n n) (hbdry : TargetBounds.Boundary st0)
    (s0 s105 : State) (valsOut : Heap) (retPC : Word)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hp105 : s105.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 105))
    (hs105_regs :
      s105.getReg .x24 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) 0) ∧
      s105.getReg .x25 = BitVec.ofNat 64 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF) ∧
      s105.getReg .x26 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF) ∧
      s105.getReg .x27 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hreal_105 : Realizes s105 (w6Heap cfg1 p k a b) valsOut)
    (hconst_105 : CellLovasz64.Constants valsOut)
    (hs105_save_w6 : ∀ i < 160, rdW s105 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 8 * i) =
      rdW s0 (w6Heap cfg1 p k a b + W6_BASE_OFF + 8 * i))
    (hs105_meta :
      rdW s105 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 1280) = s0.getMem (slotAddress (w6Heap cfg1 p k a b) 0) ∧
      rdW s105 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 1288) = s0.getMem (slotAddress (w6Heap cfg1 p k a b) 1) ∧
      rdW s105 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 1296) = BitVec.ofNat 64 n ∧
      rdW s105 (caPtr (w6Heap cfg1 p k a b) CA_HOST_SAVE_OFF + 1304) = retPC)
    (hs105_bblk : ∀ r (hr : r < n), ∀ c (hc : c < n), getS s105 (caPtr (w6Heap cfg1 p k a b) CA_B_BLOCK_OFF + 8 * ((r * n + c) * 10)) 10 =
      (st0.b.row ⟨r, hr⟩)[c]'hc)
    (hb_abs : ∀ r (hr : r < n), ∀ c (hc : c < n), ((st0.b.row ⟨r, hr⟩)[c]'hc).natAbs < 2 ^ (32 * 19))
    (hs105_ce : ∀ off, W6_CE_OFF ≤ off → off < W6_B_OFF → off % 8 = 0 →
      rdW s105 (w6Heap cfg1 p k a b + W6_BASE_OFF + off) = rdW s0 (w6Heap cfg1 p k a b + W6_BASE_OFF + off)) :
    let heap1 := w6Heap cfg1 p k a b
    let regSave := caPtr heap1 CA_REGSAVE_OFF
    ∃ sf stG cyG valsRest,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s105 sf stG cyG ∧
      sf.pc = retPC ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsRest ∧
      Controller64.NativeView (project valsRest) st0 ∧
      CellLovasz64.Constants valsRest ∧
      (∀ sl ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl)) ∧
      W14ExtraPreservedCore heap1 s0 sf [] ∧
      (∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
        (addr < regSave ∨ regSave + 72 ≤ addr) → rdW sf addr = rdW s105 addr) ∧
      stG ≤ 350002000 + CapacityBudget.initCap ∧ cyG ≤ 350002000 + CapacityBudget.initCap := by
  intro heap1 regSave
  let regs1 := w6ExtRegs cfg1 p k S a b
  let base := w14EntryBase cfg1 + w14OffEntryLoop
  let saveBase := caPtr heap1 CA_HOST_SAVE_OFF
  let bBlk := caPtr heap1 CA_B_BLOCK_OFF
  let basis0 := basisCellPtr heap1 0 0
  have hregs_eq : regs1 = dimensionRegions p k (w6Image cfg1) S a b := w6ExtRegs_zero cfg1 hw.hoff0 p k S a b
  have hheap_eq : heap1 = riscvDimensionOutputBase p k + outputBytes p k a b := by
    unfold heap1 w6Heap; rw [hw.hoff0, Nat.add_zero]
  have hscr_le := hw.w14_scratch_le hkp hp
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hbase_lt : w14EntryBase cfg1 + 4000 ≤ 100000 := by unfold w14EntryBase LBL_w6_entry; omega
  have hsp_sc : heap1 + CellLayout64.scratchBytes ≤ 2 ^ 64 := (hw.hs1.layout_facts hkp hp).2.2.2.2
  have hsp_sc_lt : heap1 + CellLayout64.scratchBytes < 2 ^ 64 := by
    have := w14TotalScratchBytes_val
    have : CellLayout64.scratchBytes = 297132359760 := by decide
    omega
  have hSC : CellLayout64.scratchBytes = 297132359760 := by decide
  have hW6B : W6_BASE_OFF = 297132359760 := by decide
  have hW6E : W6_EXTRA_BYTES = 621240 := w6_extra_bytes_val
  have hCAB : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have hW14S : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  have hsp_w6_lt : heap1 + W6_BASE_OFF + W6_EXTRA_BYTES < 2 ^ 64 := by omega
  have hheap_lt : heap1 + 4096 < 2 ^ 64 := by omega
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hbuf_ca : ∀ off L (hal : off % 8 = 0) (hle : off + 8 * L ≤ COMP_ARENA_BYTES) (w : Bool),
      BufOk regs1 (w6Image cfg1) (caPtr heap1 off) L w := fun off L hal hle w => by
    rw [hregs_eq, show caPtr heap1 off = caPtr (riscvDimensionOutputBase p k + outputBytes p k a b) off by rw [← hheap_eq]]
    exact w14_arena_bufOk hscr_le hal hle (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_slot : BufOk regs1 (w6Image cfg1) heap1 3 true := by
    rw [hregs_eq, hheap_eq, show riscvDimensionOutputBase p k + outputBytes p k a b =
        (riscvDimensionOutputBase p k + outputBytes p k a b) + 0 by omega]
    exact w14_scratch_bufOk hscr_le (by decide) (by rw [w14TotalScratchBytes_val]; decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_w6 : BufOk regs1 (w6Image cfg1) (heap1 + W6_BASE_OFF) 160 true := by
    rw [hregs_eq, hheap_eq]
    exact w14_scratch_bufOk hscr_le (by unfold W6_BASE_OFF; decide)
      (by unfold W6_BASE_OFF; rw [w14TotalScratchBytes_val]; decide) (by rw [← hheap_eq]; exact hsp_lt)
  have hbuf_save : BufOk regs1 (w6Image cfg1) saveBase 165 true :=
    hbuf_ca CA_HOST_SAVE_OFF 165 (by decide) (by unfold CA_HOST_SAVE_OFF COMP_ARENA_BYTES; decide) true
  have hbuf_save160 : BufOk regs1 (w6Image cfg1) saveBase 160 true := hbuf_ca CA_HOST_SAVE_OFF 160 (by decide) (by unfold CA_HOST_SAVE_OFF COMP_ARENA_BYTES; decide) true
  have hbuf_bblk : BufOk regs1 (w6Image cfg1) bBlk (n * n * 10) true :=
    hbuf_ca CA_B_BLOCK_OFF (n * n * 10) (by decide) (by unfold CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega) true
  have hbuf_regSave : BufOk regs1 (w6Image cfg1) regSave 9 true :=
    hbuf_ca CA_REGSAVE_OFF 9 (by decide) (by decide) true
  have hca_ptr_add : BitVec.ofNat 64 (heap1 + W6_BASE_OFF) + BitVec.ofNat 64 (W6_EXTRA_BYTES + CA_GUARD_BYTES) =
      BitVec.ofNat 64 (caPtr heap1 0) := by
    rw [bv64_add]; unfold caPtr CA_BASE_OFF; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hsave_ptr_add : BitVec.ofNat 64 (caPtr heap1 0) + BitVec.ofNat 64 CA_HOST_SAVE_OFF =
      BitVec.ofNat 64 saveBase := by
    rw [bv64_add]; unfold saveBase caPtr; refine congrArg (BitVec.ofNat 64) ?_; omega
  have hbasis_ptr_add : BitVec.ofNat 64 heap1 + BitVec.ofNat 64 (Kind.basis.base + 16) =
      BitVec.ofNat 64 basis0 := by
    rw [bv64_add]; unfold basis0 basisCellPtr; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
    refine congrArg (BitVec.ofNat 64) ?_; omega
  have hslot_eq : ∀ sl : Nat, slotAddress heap1 sl = BitVec.ofNat 64 (heap1 + 8 * sl) := fun _ => rfl
  -- ── PHASE G1 (105..133): Restore `slot[0..2]`, `w6Base1[0..1272]`, pack host `basis`, prep `Init(n)` ──
  obtain ⟨g106, rg105, hg106, hmg106, hx5_106, hrg105⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 105 s105 hp105) hp105 hbuf_save.toRead (i := 160) (by decide) (by rw [hs105_regs.2.1]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨g107, rg106, hg107, hw_rs0, hfm_rs0, hrg106⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 106 g106 hg106) hg106 hbuf_slot (i := 0) (by decide) (by rw [hrg105 .x27 (by decide), hs105_regs.2.2.2, Nat.mul_zero, Nat.add_zero, sext12_zero, BitVec.add_zero])
  obtain ⟨g108, rg107, hg108, hmg108, hx5_108, hrg107⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 107 g107 hg107) hg107 hbuf_save.toRead (i := 161) (by decide) (by rw [hrg106 .x25, hrg105 .x25 (by decide), hs105_regs.2.1]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨g109, rg108, hg109, hw_rs1, hfm_rs1, hrg108⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 108 g108 hg108) hg108 hbuf_slot (i := 1) (by decide) (by rw [hrg107 .x27 (by decide), hrg106 .x27, hrg105 .x27 (by decide), hs105_regs.2.2.2]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨g110, rg109, hg110, hmg110, hx5_110, hrg109⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 109 g109 hg109) hg109 hbuf_save.toRead (i := 162) (by decide) (by rw [hrg108 .x25, hrg107 .x25 (by decide), hrg106 .x25, hrg105 .x25 (by decide), hs105_regs.2.1]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨g111, rg110, hg111, hw_rs2, hfm_rs2, hrg110⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 110 g110 hg110) hg110 hbuf_slot (i := 2) (by decide) (by rw [hrg109 .x27 (by decide), hrg108 .x27, hrg107 .x27 (by decide), hrg106 .x27, hrg105 .x27 (by decide), hs105_regs.2.2.2]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨g112, rg111, hg112, hmg112, hx5_112, hrg111⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 111 g111 hg111) hg111 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  obtain ⟨g113, rg112, hg113, hmg113, hx6_113, hrg112⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 112 g112 hg112) hg112 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hg113_keep : ∀ r, r = .x24 ∨ r = .x25 ∨ r = .x26 ∨ r = .x27 → g113.getReg r = s105.getReg r := fun r hr => by
    have hne : r ≠ .x5 ∧ r ≠ .x6 := by rcases hr with rfl|rfl|rfl|rfl <;> decide
    exact (hrg112 r hne.2).trans ((hrg111 r hne.1).trans ((hrg110 r).trans ((hrg109 r hne.1).trans ((hrg108 r).trans
      ((hrg107 r hne.1).trans ((hrg106 r).trans (hrg105 r hne.1)))))))
  have hm_g113_105 : MemOnlyIn s105 g113 heap1 (heap1 + 24) := by
    intro addr ha hd
    rw [show rdW g113 addr = rdW g111 addr by unfold rdW MachineState.getMem; rw [hmg113, hmg112],
        hfm_rs2 addr ha (by rcases hd with h | h <;> omega),
        show rdW g110 addr = rdW g109 addr by unfold rdW MachineState.getMem; rw [hmg110],
        hfm_rs1 addr ha (by rcases hd with h | h <;> omega),
        show rdW g108 addr = rdW g107 addr by unfold rdW MachineState.getMem; rw [hmg108],
        hfm_rs0 addr ha (by rcases hd with h | h <;> omega)]
    unfold rdW MachineState.getMem; rw [hmg106]
  have hg113_slots : ∀ sl ∈ ([0, 1, 2] : List Nat), g113.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl) := fun sl hsl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    have hlt_sl : ∀ j < 3, heap1 + 8 * j < 2 ^ 64 := fun j hj => by omega
    have hlt_sv : ∀ off < 1320, saveBase + off < 2 ^ 64 := fun off ho => by have := hbuf_save.lt_pow64; omega
    rcases hsl with rfl | rfl | rfl
    · rw [hslot_eq 0]; change rdW g113 (heap1 + 8 * 0) = _
      rw [show rdW g113 _ = rdW g111 _ by unfold rdW MachineState.getMem; rw [hmg113, hmg112],
          hfm_rs2 _ (hlt_sl 0 (by decide)) (by omega), show rdW g110 _ = rdW g109 _ by unfold rdW MachineState.getMem; rw [hmg110],
          hfm_rs1 _ (hlt_sl 0 (by decide)) (by omega), show rdW g108 _ = rdW g107 _ by unfold rdW MachineState.getMem; rw [hmg108],
          hw_rs0, hx5_106]; exact hs105_meta.1
    · rw [hslot_eq 1]; change rdW g113 (heap1 + 8 * 1) = _
      rw [show rdW g113 _ = rdW g111 _ by unfold rdW MachineState.getMem; rw [hmg113, hmg112],
          hfm_rs2 _ (hlt_sl 1 (by decide)) (by omega), show rdW g110 _ = rdW g109 _ by unfold rdW MachineState.getMem; rw [hmg110],
          hw_rs1, hx5_108, hfm_rs0 _ (hlt_sv 1288 (by decide)) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
          show rdW g106 _ = rdW s105 _ by unfold rdW MachineState.getMem; rw [hmg106],
          ]; exact hs105_meta.2.1
    · rw [hslot_eq 2]; change rdW g113 (heap1 + 8 * 2) = _
      rw [show rdW g113 _ = rdW g111 _ by unfold rdW MachineState.getMem; rw [hmg113, hmg112],
          hw_rs2, hx5_110, hfm_rs1 _ (hlt_sv 1296 (by decide)) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
          show rdW g108 _ = rdW g107 _ by unfold rdW MachineState.getMem; rw [hmg108],
          hfm_rs0 _ (hlt_sv 1296 (by decide)) (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
          show rdW g106 _ = rdW s105 _ by unfold rdW MachineState.getMem; rw [hmg106],
          hs105_meta.2.2.1]; rw [← hslot_eq 2, hslot2]
  -- `113..119 → 120`: restore 160 words `saveBase[0..1272] → w6Base1[0..1272]`!
  obtain ⟨s120, rRest, hp120, hreg120, hm120_113, hrest_w6⟩ :=
    w14_inplace_copy160_loop_at (base := base) (loopIdx := 113)
      (srcPtr := saveBase) (dstPtr := heap1 + W6_BASE_OFF) (srcReg := .x25) (dstReg := .x26)
      (by decide) (by decide)
      (Or.inr (by unfold saveBase caPtr CA_HOST_SAVE_OFF CA_BASE_OFF CA_GUARD_BYTES W6_BASE_OFF; have := w6_extra_bytes_val; omega))
      hbuf_save160.toRead hbuf_w6
      (fun st hp => hf_nest_st hslNest 113 st hp)
      (fun st hp => hf_nest_st hslNest 114 st hp)
      (fun st hp => hf_nest_st hslNest 115 st hp)
      (fun st hp => hf_nest_st hslNest 116 st hp)
      (fun st hp => hf_nest_st hslNest 117 st hp)
      (fun st hp => hf_nest_st hslNest 118 st hp)
      (fun st hp => hf_nest_st hslNest 119 st hp)
      hg113 ((hrg112 .x5 (by decide)).trans hx5_112) hx6_113
      ((hg113_keep .x25 (by simp)).trans hs105_regs.2.1) ((hg113_keep .x26 (by simp)).trans hs105_regs.2.2.1)
  have hs120_regs : s120.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) ∧
      s120.getReg .x25 = BitVec.ofNat 64 saveBase ∧
      s120.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      s120.getReg .x27 = BitVec.ofNat 64 heap1 :=
    ⟨(hreg120 .x24 (by decide) (by decide) (by decide)).trans ((hg113_keep .x24 (by simp)).trans hs105_regs.1),
     (hreg120 .x25 (by decide) (by decide) (by decide)).trans ((hg113_keep .x25 (by simp)).trans hs105_regs.2.1),
     (hreg120 .x26 (by decide) (by decide) (by decide)).trans ((hg113_keep .x26 (by simp)).trans hs105_regs.2.2.1),
     (hreg120 .x27 (by decide) (by decide) (by decide)).trans ((hg113_keep .x27 (by simp)).trans hs105_regs.2.2.2)⟩
  -- `120..130`: pack host `basis[0..n-1, 0..n-1]` (`L_B = 10`) from `ca_B_block`!
  obtain ⟨p121, rp120, hp121, hmp121, hx5_121, hrp120⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 120 s120 hp120) hp120 (by decide)
  obtain ⟨p122, rp121, hp122, hmp122, hx10_122, hrp121⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 121 p121 hp121) hp121 (by decide)
  obtain ⟨p123, rp122, hp123, hmp123, hx5_123, hrp122⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 122 p122 hp122) hp122 (by decide)
  obtain ⟨p124, rp123, hp124, hmp124, hx5_124, hrp123⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 123 p123 hp123) hp123 (by decide)
  obtain ⟨p125, rp124, hp125, hmp125, hx11_125, hrp124⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 124 p124 hp124) hp124 (by decide)
  obtain ⟨p126, rp125, hp126, hmp126, hx12_126, hrp125⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 125 p125 hp125) hp125 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hp126_25 : p126.getReg .x25 = BitVec.ofNat 64 saveBase :=
    (hrp125 .x25 (by decide)).trans ((hrp124 .x25 (by decide)).trans ((hrp123 .x25 (by decide)).trans
      ((hrp122 .x25 (by decide)).trans ((hrp121 .x25 (by decide)).trans ((hrp120 .x25 (by decide)).trans hs120_regs.2.1)))))
  obtain ⟨p127, rp126, hp127, hmp127, hx13_127, hrp126⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 126 p126 hp126) hp126
    hbuf_save.toRead (i := 162) (by decide) (by rw [hp126_25]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨p128, rp127, hp128, hmp128, hx14_128, hrp127⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 127 p127 hp127) hp127 (by decide)
  obtain ⟨p129, rp128, hp129, hmp129, hx15_129, hrp128⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 128 p128 hp128) hp128 (by decide) (by rw [Compressor.Common.getReg_x0]) (by decide)
  have hp129_24 : p129.getReg .x24 = BitVec.ofNat 64 (caPtr heap1 0) :=
    (hrp128 .x24 (by decide)).trans ((hrp127 .x24 (by decide)).trans ((hrp126 .x24 (by decide)).trans
      ((hrp125 .x24 (by decide)).trans ((hrp124 .x24 (by decide)).trans ((hrp123 .x24 (by decide)).trans
        ((hrp122 .x24 (by decide)).trans ((hrp121 .x24 (by decide)).trans ((hrp120 .x24 (by decide)).trans hs120_regs.1))))))))
  obtain ⟨p130, rp129, hp130, hmp130, hx16_130, hrp129⟩ := step_addi_nat_ex (regions := regs1) (hf_nest_st hslNest 129 p129 hp129) hp129 (by decide) hp129_24 (by decide)
  have hjl130 : pcAt (base + 130) + signExtend21 (relJalOff 3771 2988) = pcAt (w14EntryBase cfg1 + w14OffPackRows) := by
    have h1 : base + 130 = w14EntryBase cfg1 + 3771 := by unfold base w14OffEntryLoop; omega
    have h2 : w14EntryBase cfg1 + w14OffPackRows = w14EntryBase cfg1 + 2988 := rfl
    rw [h1, h2]; exact nested_pcAt_jl (w14EntryBase cfg1) rfl (by decide) (by decide)
  obtain ⟨p131, rp130, hp131, hmp131, hx1_131, hrp130⟩ := step_jal_ex (regions := regs1) (hf_nest_st hslNest 130 p130 hp130) hp130 hjl130 (by decide)
  have hmp131_120 : p131.mem = s120.mem :=
    hmp131.trans (hmp130.trans (hmp129.trans (hmp128.trans (hmp127.trans (hmp126.trans (hmp125.trans (hmp124.trans (hmp123.trans (hmp122.trans hmp121)))))))))
  have hs120_ca_eq_s105 : ∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      rdW s120 addr = rdW s105 addr := fun addr hlo hhi => by
    have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
    rw [hm120_113.rdW_eq hlt64 (Or.inr (by unfold caPtr at hlo; omega)),
        hm_g113_105.rdW_eq hlt64 (Or.inr (by unfold caPtr at hlo; omega))]
  have hp131_bblk : ∀ r (hr : r < n), ∀ c (hc : c < n), getS p131 (bBlk + 8 * ((r * n + c) * 10)) 10 = (st0.b.row ⟨r, hr⟩)[c]'hc := fun r hr c hc => by
    have h1 : getS p131 (bBlk + 8 * ((r * n + c) * 10)) 10 = getS s105 (bBlk + 8 * ((r * n + c) * 10)) 10 := by
      apply getS_congr; intro l hl
      have hidx : (r * n + c) * 10 + l < n * n * 10 := by
        have hrc : r * n + c + 1 ≤ n * n := by
          have := Nat.mul_le_mul_right n (show r + 1 ≤ n by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        have := Nat.mul_le_mul_right 10 hrc; rw [Nat.add_mul, Nat.one_mul] at this; omega
      rw [show rdW p131 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp131_120]]
      have heq_a : bBlk + 8 * ((r * n + c) * 10) + 8 * l = bBlk + 8 * ((r * n + c) * 10 + l) := by ring
      rw [heq_a, hs120_ca_eq_s105 _ (by unfold bBlk caPtr CA_B_BLOCK_OFF; omega)
            (by unfold bBlk caPtr CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega)]
    exact h1.trans (hs105_bblk r hr c hc)
  have hret131_al : (pcAt (base + 131)).toNat % 4 = 0 := by
    unfold pcAt; rw [bv64_toNat_eq (by unfold base w14OffEntryLoop; omega)]; omega
  obtain ⟨s131, rPackH, hp131_ret, hcs131, hmem131_p131, hpackH_cells⟩ :=
    w14PackBlockRows_spec (regions := regs1) (entryBase := w14EntryBase cfg1)
      (bBlockPtr := bBlk) (basisBase := basis0) (a := 0) (q := n) (n := n) (L_B := 10) (regSave := regSave)
      hslPack hslPackRows hbuf_bblk.toRead hbuf_regSave
      (fun r hr c hc => by
        have heq : basisEntryPtr basis0 (0 + r) c = basisCellPtr ((riscvDimensionOutputBase p k + outputBytes p k a b) + 0) r c := by
          unfold basisEntryPtr basis0 basisCellPtr; rw [Nat.add_zero, ← hheap_eq]; simp only [Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
          have hstr : Kind.basis.stride = 168 := (by decide); rw [hstr]; try omega
        rw [hregs_eq, heq]
        exact basis_cellWriteBufOk_of_scratch hscr_le (by rw [← hheap_eq]; exact hsp_lt) (by decide)
          (by omega) (by omega) (by omega))
      (fun r hr c hc => by
        rw [hp131_bblk r hr c hc]; exact hb_abs r hr c hc)
      (Or.inr (by unfold regSave bBlk caPtr CA_REGSAVE_OFF CA_B_BLOCK_OFF; omega))
      (fun r hr c hc => Or.inl (by
        unfold basisEntryPtr basis0 basisCellPtr bBlk caPtr CA_B_BLOCK_OFF
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide)
        rw [h1, h2]; omega))
      (fun r hr c hc => Or.inl (by
        unfold basisEntryPtr basis0 basisCellPtr regSave caPtr CA_REGSAVE_OFF
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide)
        rw [h1, h2]; omega))
      (by omega) hn (by decide) (by decide)
      (by unfold w14OffPackRows; omega) hret131_al hp131 hx1_131
      (by rw [hrp130 .x10 (by decide), hrp129 .x10 (by decide), hrp128 .x10 (by decide), hrp127 .x10 (by decide),
              hrp126 .x10 (by decide), hrp125 .x10 (by decide), hrp124 .x10 (by decide), hrp123 .x10 (by decide),
              hrp122 .x10 (by decide), hx10_122, hrp120 .x24 (by decide), hs120_regs.1, hx5_121, ca_b_block_bv, bv64_add]
          unfold bBlk caPtr; exact congrArg (BitVec.ofNat 64) (by omega))
      (by rw [hrp130 .x11 (by decide), hrp129 .x11 (by decide), hrp128 .x11 (by decide), hrp127 .x11 (by decide),
              hrp126 .x11 (by decide), hrp125 .x11 (by decide), hx11_125, hrp123 .x27 (by decide), hrp122 .x27 (by decide),
              hrp121 .x27 (by decide), hrp120 .x27 (by decide), hs120_regs.2.2.2, hx5_124, hx5_123, basis_base16_bv, hbasis_ptr_add])
      (by rw [hrp130 .x12 (by decide), hrp129 .x12 (by decide), hrp128 .x12 (by decide), hrp127 .x12 (by decide),
              hrp126 .x12 (by decide), hx12_126])
      (by rw [hrp130 .x13 (by decide), hrp129 .x13 (by decide), hrp128 .x13 (by decide), hrp127 .x13 (by decide),
              hx13_127, show rdW p126 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp126, hmp125, hmp124, hmp123, hmp122, hmp121],
              hs120_ca_eq_s105 _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)]
          exact hs105_meta.2.2.1)
      (by rw [hrp130 .x14 (by decide), hrp129 .x14 (by decide), hrp128 .x14 (by decide), hx14_128, hx13_127,
              show rdW p126 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp126, hmp125, hmp124, hmp123, hmp122, hmp121],
              hs120_ca_eq_s105 _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)]
          exact hs105_meta.2.2.1)
      (by rw [hrp130 .x15 (by decide), hrp129 .x15 (by decide), hx15_129])
      (by rw [hrp130 .x16 (by decide), hx16_130]; unfold regSave caPtr CA_REGSAVE_OFF; exact congrArg (BitVec.ofNat 64) (by simp only [BitVec.toNat_ofNat]; try omega))
  -- Realizes `valsHRest` storing `st0.b` on `heap1`, preserving `Constants`!
  have hreal_p131 : Realizes p131 heap1 valsOut := by
    intro cell hpl
    have hfr : CellHeap64.Frame s105 p131 heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW p131 _ = rdW s105 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      have hlo_off : 512 ≤ cell.offset := by have : 512 ≤ cell.kind.base := (by cases cell.kind <;> decide); unfold Cell.offset; omega
      rw [show rdW p131 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp131_120],
          hm120_113.rdW_eq (by omega) (Or.inl (by have : W6_BASE_OFF = 297132359760 := (by decide); omega)),
          hm_g113_105.rdW_eq (by omega) (Or.inr (by omega))]
    have hold := hreal_105 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  let valsHRest : Heap := fun cell =>
    match cell.kind with
    | .basis =>
      let r0 := cell.index / 1024; let c0 := cell.index % 1024
      if h : 0 ≤ r0 ∧ r0 < 0 + n ∧ c0 < n then (st0.b.row ⟨r0 - 0, by omega⟩)[c0]'(by omega) else valsOut cell
    | _ => valsOut cell
  have hreal_s131 : Realizes s131 heap1 valsHRest :=
    realizes_of_pack_basis_rows (newRow := fun r c => if h : r < n ∧ c < n then (st0.b.row ⟨r, h.1⟩)[c]'h.2 else 0)
      hreal_p131 hn (by omega) hsp_sc_lt
      (fun r hr c hc => by
        have hp := hpackH_cells r hr c hc
        have heq : basisEntryPtr basis0 (0 + r) c = basisCellPtr heap1 (0 + r) c := by
          unfold basisEntryPtr basis0 basisCellPtr; simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_mul]
          have hstr : Kind.basis.stride = 168 := (by decide); rw [hstr]; try omega
        rw [heq] at hp
        refine ⟨hp.2.1, hp.2.2.trans ?_⟩
        rw [dif_pos ⟨hr, hc⟩]; exact hp131_bblk r hr c hc)
      (fun cell hpl hnot => packRowsMod_frame_cell' (by omega) hn hmem131_p131
        (by unfold regSave caPtr CA_REGSAVE_OFF; omega) hsp_sc hpl hnot) |> fun h => by
          intro cell hpl; have hr := h cell hpl
          refine ⟨hr.1, hr.2.trans ?_⟩
          cases hck : cell.kind <;> simp only [valsHRest, hck]
          split_ifs <;> first | rfl | omega
  have hstored_H : Initializer64.StoresBasis (project valsHRest) st0.b := fun i j => by
    have hcell : CellStaging64.basis i.1 j.1 = Cell.mk .basis (1024 * i.1 + j.1) := rfl
    change valsHRest (CellStaging64.basis i.1 j.1) = _
    rw [hcell]; dsimp only [valsHRest]
    have h1 : (1024 * i.1 + j.1) / 1024 = i.1 := by have := j.isLt; omega
    have h2 : (1024 * i.1 + j.1) % 1024 = j.1 := by have := j.isLt; omega
    simp only [h1, h2, Nat.zero_add, Nat.sub_zero, Nat.zero_le, true_and, i.isLt, j.isLt, ↓reduceDIte]
    rfl
  have hconst_valsHRest : CellLovasz64.Constants valsHRest := ⟨hconst_105.1, hconst_105.2⟩
  -- `131..133`: `x28 := x26`, `x29 := x27`, `JAL x1, LBL_fn_call_init`!
  have hs131_26 : s131.getReg .x26 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hcs131 .x26 (by right; simp [IsCalleeSaved])).trans ((hrp130 .x26 (by decide)).trans ((hrp129 .x26 (by decide)).trans
      ((hrp128 .x26 (by decide)).trans ((hrp127 .x26 (by decide)).trans ((hrp126 .x26 (by decide)).trans
        ((hrp125 .x26 (by decide)).trans ((hrp124 .x26 (by decide)).trans ((hrp123 .x26 (by decide)).trans
          ((hrp122 .x26 (by decide)).trans ((hrp121 .x26 (by decide)).trans ((hrp120 .x26 (by decide)).trans hs120_regs.2.2.1)))))))))))
  have hs131_27 : s131.getReg .x27 = BitVec.ofNat 64 heap1 :=
    (hcs131 .x27 (by right; simp [IsCalleeSaved])).trans ((hrp130 .x27 (by decide)).trans ((hrp129 .x27 (by decide)).trans
      ((hrp128 .x27 (by decide)).trans ((hrp127 .x27 (by decide)).trans ((hrp126 .x27 (by decide)).trans
        ((hrp125 .x27 (by decide)).trans ((hrp124 .x27 (by decide)).trans ((hrp123 .x27 (by decide)).trans
          ((hrp122 .x27 (by decide)).trans ((hrp121 .x27 (by decide)).trans ((hrp120 .x27 (by decide)).trans hs120_regs.2.2.2)))))))))))
  obtain ⟨r132, rr131, hr132, hmr132, hx28_132, hrr131⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 131 s131 hp131_ret) hp131_ret (by decide)
  obtain ⟨r133, rr132, hr133, hmr133, hx29_133, hrr132⟩ := step_mv_ex (regions := regs1) (hf_nest_st hslNest 132 r132 hr132) hr132 (by decide)
  have hf133 : fetch (w6Image cfg1) r133 = some (w14JalAbs .x1 (w14EntryBase cfg1 + 3774) LBL_fn_call_init) := by
    have h := fetch_of_slice hslNest (k := 133) (by rw [w14NestedHandlerCode_length]; decide) hr133
    rwa [w14NestedHandlerCode_getElem_133] at h
  have hjl133 : pcAt (base + 133) + signExtend21 (relJalOff (w14EntryBase cfg1 + 3774) LBL_fn_call_init) = pcAt LBL_fn_call_init := by
    rw [show base + 133 = w14EntryBase cfg1 + 3774 by unfold base w14OffEntryLoop; omega]
    exact w14JalAbs_pc_eq (by omega) (by decide)
  obtain ⟨eInitH, rr133, heInitH, hmeInitH, hx1_InitH, hrr133⟩ := step_jal_ex (regions := regs1) hf133 hr133 hjl133 (by decide)
  have hmeInitH_131 : eInitH.mem = s131.mem := hmeInitH.trans (hmr133.trans hmr132)
  have hs131_slots : ∀ sl ∈ ([0, 1, 2] : List Nat), s131.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl) := fun sl hsl => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl
    have hlt_sl : heap1 + 8 * sl < 2 ^ 64 := by rcases hsl with rfl|rfl|rfl <;> omega
    rw [hslot_eq sl]; change rdW s131 (heap1 + 8 * sl) = _
    rw [hmem131_p131 _ hlt_sl (by
          rintro (⟨r, hr, c, hc, hrg⟩ | hrg)
          · unfold InRange basisEntryPtr basis0 basisCellPtr at hrg
            have h1 : Kind.basis.base = 432538256 := (by decide); rw [h1] at hrg; rcases hsl with rfl|rfl|rfl <;> omega
          · unfold InRange regSave caPtr CA_REGSAVE_OFF CA_BASE_OFF W6_BASE_OFF at hrg; rcases hsl with rfl|rfl|rfl <;> omega),
        show rdW p131 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp131_120],
        hm120_113.rdW_eq hlt_sl (Or.inl (by unfold W6_BASE_OFF; rcases hsl with rfl|rfl|rfl <;> omega))]
    exact hg113_slots sl (by rcases hsl with rfl|rfl|rfl <;> simp)
  -- Call 4: Host `w6_call_init_at` at `w14TightS` on `n`, lifted to host `S` via `w14_tight_lift_host`!
  obtain ⟨s134, stI2, cyI2, cI2_t, hp134, hx28_134, hx29_134, _, hreal_134, hslots_134, hext_134, hstI2, hcyI2⟩ :=
    w6_call_init_at hw.tight_spaceOk hkp hp n valsHRest eInitH (pcAt (base + 134)) heInitH
      (by rw [hx1_InitH]; try (congr 1; unfold base; omega)) (pcAt_even _)
      ((hrr133 .x28 (by decide)).trans ((hrr132 .x28 (by decide)).trans (hx28_132.trans hs131_26)))
      ((hrr133 .x29 (by decide)).trans (hx29_133.trans ((hrr131 .x27 (by decide)).trans hs131_27)))
      hn (by unfold MachineState.getMem; rw [hmeInitH_131]; exact (hs131_slots 2 (by simp)).trans hslot2)
      (realizes_of_memory hreal_s131 hmeInitH_131)
      (w6_initializer_safe_of_boundary valsHRest st0.b hn (targetBounds_boundary_initial_of_boundary hbdry) hstored_H)
  obtain ⟨cI2, hI2_ca⟩ := w14_tight_lift_host hw hkp hp cI2_t
  let valsRest := executeCalls ((Initializer64.plan n).map liftCall) valsHRest
  have hview_rest : Controller64.NativeView (project valsRest) st0 :=
    nativeView_of_initial hbdry.valid (CellPlan64.initializer_native valsHRest hn st0.b hstored_H)
  have hconst_rest : CellLovasz64.Constants valsRest := HermiteSVP.W6.ExecEuclid.eu_init_constants valsHRest hconst_valsHRest
  -- Helper: `s134` still has all `compArena` outside `regSave` equal to `s120`!
  have hs134_ca_eq_s120 : ∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
      (addr < regSave ∨ regSave + 72 ≤ addr) → rdW s134 addr = rdW s120 addr := fun addr hlo hhi hnr => by
    have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
    rw [show rdW s134 addr = rdW eInitH addr from hI2_ca addr hlo hhi, show rdW eInitH addr = rdW s131 addr by unfold rdW MachineState.getMem; rw [hmeInitH_131]]
    rw [hmem131_p131 addr hlt64 (by
      rintro (⟨r, hr, c, hc, hrg⟩ | hrg)
      · unfold InRange basisEntryPtr basis0 basisCellPtr at hrg; unfold caPtr at hlo
        have h1 : Kind.basis.base = 432538256 := (by decide); have h2 : Kind.basis.stride = 168 := (by decide)
        rw [h1, h2] at hrg; omega
      · unfold InRange at hrg; omega)]
    unfold rdW MachineState.getMem; rw [hmp131_120]
  -- ── PHASE G2 (134..145): Restore `CTRL_MODE`/`CTRL_RET_PC`, `x30 := n`, `x2 := retPC`, `JALR x0, x2, 0`! ──
  obtain ⟨z135, rz134, hz135, hmz135, hx5_135, hrz134⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 134 s134 hp134) hp134 (by decide)
  obtain ⟨z136, rz135, hz136, hmz136, hx5_136, hrz135⟩ := step_addi_ex (regions := regs1) (hf_nest_st hslNest 135 z135 hz135) hz135 (by decide)
  obtain ⟨z137, rz136, hz137, hmz137, hx6_137, hrz136⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 136 z136 hz136) hz136 (by decide)
  obtain ⟨z138, rz137, hz138, hmz138, hx5_138, hrz137⟩ := step_lui_ex (regions := regs1) (hf_nest_st hslNest 137 z137 hz137) hz137 (by decide)
  obtain ⟨z139, rz138, hz139, hmz139, hx6_139, hrz138⟩ := step_add_ex (regions := regs1) (hf_nest_st hslNest 138 z138 hz138) hz138 (by decide)
  have hz139_6 : z139.getReg .x6 = BitVec.ofNat 64 saveBase := by
    rw [hx6_139, hrz137 .x6 (by decide), hx6_137, hrz135 .x28 (by decide), hrz134 .x28 (by decide), hx28_134,
        hx5_136, hx5_135, ca_guard_extra_bv, hca_ptr_add, hx5_138, ca_host_save_bv, hsave_ptr_add]
  have hz139_28 : z139.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hrz138 .x28 (by decide)).trans ((hrz137 .x28 (by decide)).trans ((hrz136 .x28 (by decide)).trans
      ((hrz135 .x28 (by decide)).trans ((hrz134 .x28 (by decide)).trans hx28_134))))
  have hmz139_134 : z139.mem = s134.mem := hmz139.trans (hmz138.trans (hmz137.trans (hmz136.trans hmz135)))
  obtain ⟨z140, rz139, hz140, hmz140, hx5_140, hrz139⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 139 z139 hz139) hz139 hbuf_save.toRead (i := 0) (by decide) (by rw [hz139_6, Nat.mul_zero, Nat.add_zero, sext12_zero, BitVec.add_zero]) (by decide)
  obtain ⟨z141, rz140, hz141, hw_cm, hfm_cm, hrz140⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 140 z140 hz140) hz140 hbuf_w6 (i := 0) (by decide) (by rw [hrz139 .x28 (by decide), hz139_28, Nat.mul_zero, Nat.add_zero, sext12_zero, BitVec.add_zero])
  obtain ⟨z142, rz141, hz142, hmz142, hx5_142, hrz141⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 141 z141 hz141) hz141 hbuf_save.toRead (i := 1) (by decide) (by rw [hrz140 .x6, hrz139 .x6 (by decide), hz139_6]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨z143, rz142, hz143, hw_cr, hfm_cr, hrz142⟩ := step_sd_buf_ex (regions := regs1) (hf_nest_st hslNest 142 z142 hz142) hz142 hbuf_w6 (i := 1) (by decide) (by rw [hrz141 .x28 (by decide), hrz140 .x28, hrz139 .x28 (by decide), hz139_28]; exact bv64_add_sext12_nat (by decide))
  obtain ⟨z144, rz143, hz144, hmz144, hx30_144, hrz143⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 143 z143 hz143) hz143 hbuf_save.toRead (i := 162) (by decide) (by rw [hrz142 .x6, hrz141 .x6 (by decide), hrz140 .x6, hrz139 .x6 (by decide), hz139_6]; exact bv64_add_sext12_nat (by decide)) (by decide)
  obtain ⟨z145, rz144, hz145, hmz145, hx2_145, hrz144⟩ := step_ld_buf_ex (regions := regs1) (hf_nest_st hslNest 144 z144 hz144) hz144 hbuf_save.toRead (i := 163) (by decide) (by rw [hrz143 .x6 (by decide), hrz142 .x6, hrz141 .x6 (by decide), hrz140 .x6, hrz139 .x6 (by decide), hz139_6]; exact bv64_add_sext12_nat (by decide)) (by decide)
  have hsave_z145 : ∀ off < 1320, rdW z144 (saveBase + off) = rdW s105 (saveBase + off) ∧
      rdW z143 (saveBase + off) = rdW s105 (saveBase + off) ∧
      rdW z141 (saveBase + off) = rdW s105 (saveBase + off) ∧
      rdW z139 (saveBase + off) = rdW s105 (saveBase + off) := fun off hoff => by
    have hlt : saveBase + off < 2 ^ 64 := by have := hbuf_save.lt_pow64; omega
    have h1 : rdW z139 (saveBase + off) = rdW s105 (saveBase + off) := by
      rw [show rdW z139 _ = rdW s134 _ by unfold rdW MachineState.getMem; rw [hmz139_134],
          hs134_ca_eq_s120 _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)
            (Or.inr (by unfold saveBase regSave caPtr CA_HOST_SAVE_OFF CA_REGSAVE_OFF; omega)),
          hs120_ca_eq_s105 _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega) (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)]
    have h2 : rdW z141 (saveBase + off) = rdW s105 (saveBase + off) := by
      rw [hfm_cm _ hlt (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
          show rdW z140 _ = rdW z139 _ by unfold rdW MachineState.getMem; rw [hmz140]]; exact h1
    have h3 : rdW z143 (saveBase + off) = rdW s105 (saveBase + off) := by
      rw [hfm_cr _ hlt (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega),
          show rdW z142 _ = rdW z141 _ by unfold rdW MachineState.getMem; rw [hmz142]]; exact h2
    have h4 : rdW z144 (saveBase + off) = rdW s105 (saveBase + off) := by
      rw [show rdW z144 _ = rdW z143 _ by unfold rdW MachineState.getMem; rw [hmz144]]; exact h3
    exact ⟨h4, h3, h2, h1⟩
  have hz145_2 : z145.getReg .x2 = retPC := by
    rw [hx2_145, (hsave_z145 1304 (by decide)).1]; exact hs105_meta.2.2.2
  have hz145_30 : z145.getReg .x30 = BitVec.ofNat 64 n := by
    rw [hrz144 .x30 (by decide), hx30_144, (hsave_z145 1296 (by decide)).2.1]; exact hs105_meta.2.2.1
  have hz145_28 : z145.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) :=
    (hrz144 .x28 (by decide)).trans ((hrz143 .x28 (by decide)).trans ((hrz142 .x28).trans
      ((hrz141 .x28 (by decide)).trans ((hrz140 .x28).trans ((hrz139 .x28 (by decide)).trans hz139_28)))))
  have hz145_29 : z145.getReg .x29 = BitVec.ofNat 64 heap1 :=
    (hrz144 .x29 (by decide)).trans ((hrz143 .x29 (by decide)).trans ((hrz142 .x29).trans
      ((hrz141 .x29 (by decide)).trans ((hrz140 .x29).trans ((hrz139 .x29 (by decide)).trans
        ((hrz138 .x29 (by decide)).trans ((hrz137 .x29 (by decide)).trans ((hrz136 .x29 (by decide)).trans
          ((hrz135 .x29 (by decide)).trans ((hrz134 .x29 (by decide)).trans hx29_134))))))))))
  -- Final `JALR .x0 .x2 0` at `145`!
  let sf := z145.setPC retPC
  have c145 : Cps (w6Image cfg1) (some regs1) z145 sf 1 1 := by
    intro fuel
    have h0 : fetch (w6Image cfg1) z145 = some (.base (.JALR .x0 .x2 (0 : BitVec 12))) :=
      hf_nest_st hslNest 145 z145 hz145
    rw [show 1 + fuel = fuel + 1 by omega]
    conv_lhs => unfold execute
    rw [h0]
    have hstep : ordinaryStep z145 (.base (.JALR .x0 .x2 (0 : BitVec 12))) = some sf := by
      unfold ordinaryStep execInstrBr
      simp only [hz145_2, show signExtend12 (0 : BitVec 12) = 0#64 by decide, BitVec.add_zero, hret_even, setReg_x0, memoryArgumentsValid]
      rfl
    simp only [instructionMemoryAllowed, hstep]; rfl

  have rG1_sl := (((((((rg105.thenDo rg106).thenDo rg107).thenDo rg108).thenDo rg109).thenDo rg110).thenDo rg111).thenDo rg112)
  have rG1_pk := ((((((((((rp120.thenDo rp121).thenDo rp122).thenDo rp123).thenDo rp124).thenDo rp125).thenDo rp126).thenDo rp127).thenDo rp128).thenDo rp129).thenDo rp130)
  have rG1_in := (rr131.thenDo rr132).thenDo rr133
  have rG2    := ((((((((((rz134.thenDo rz135).thenDo rz136).thenDo rz137).thenDo rz138).thenDo rz139).thenDo rz140).thenDo rz141).thenDo rz142).thenDo rz143).thenDo rz144)
  obtain ⟨stRs, cyRs, cRs, hstRs, hcyRs⟩ := guardedRunsLe_to_cps rRest
  obtain ⟨stPH, cyPH, cPH, hstPH, hcyPH⟩ := guardedRunsLe_to_cps rPackH
  have cG := ((((((guardedRuns_to_cps rG1_sl).trans cRs).trans (guardedRuns_to_cps rG1_pk)).trans cPH).trans
    (guardedRuns_to_cps rG1_in)).trans cI2).trans ((guardedRuns_to_cps rG2).trans c145)
  have hsf_rd_ne : ∀ addr, addr < 2 ^ 64 → addr ≠ heap1 + W6_BASE_OFF → addr ≠ heap1 + W6_BASE_OFF + 8 →
      rdW sf addr = rdW s134 addr := fun addr ha h0 h8 => by
    change rdW z145 addr = rdW s134 addr
    rw [show rdW z145 addr = rdW z143 addr by unfold rdW MachineState.getMem; rw [hmz145, hmz144],
        hfm_cr addr ha (by omega), show rdW z142 addr = rdW z141 addr by unfold rdW MachineState.getMem; rw [hmz142],
        hfm_cm addr ha (by omega), show rdW z140 addr = rdW z139 addr by unfold rdW MachineState.getMem; rw [hmz140]]
    unfold rdW MachineState.getMem; rw [hmz139_134]
  have hbud_ph : cyPH ≤ 350000000 := by
    have h1 : n * (5 + n * (16 + (16 + 28 * 10))) ≤ 1024 * (5 + 1024 * 312) :=
      Nat.mul_le_mul hn (by have := Nat.mul_le_mul_right 312 hn; omega)
    omega
  have hst_ph : stPH ≤ 350000000 := by
    have h1 : n * (5 + n * (15 + (16 + 28 * 10))) ≤ 1024 * (5 + 1024 * 311) :=
      Nat.mul_le_mul hn (by have := Nat.mul_le_mul_right 311 hn; omega)
    omega
  refine ⟨sf, _, _, valsRest, cG, rfl,
    by simpa [sf] using hz145_28, by simpa [sf] using hz145_29, by simpa [sf] using hz145_30,
    ?_, hview_rest, hconst_rest, ?_, ?_, ?_, by omega, by omega⟩
  · intro cell hpl
    have hfr : CellHeap64.Frame s134 sf heap1 cell := fun i hi => by
      have hwa : cell.wordAddress heap1 i = BitVec.ofNat 64 (heap1 + cell.offset + 8 * i) := rfl
      rw [hwa]; change rdW sf _ = rdW s134 _
      have hb := cell.bounds hpl; unfold Cell.finish Kind.stride at hb
      exact hsf_rd_ne _ (by omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega) (by have : W6_BASE_OFF = 297132359760 := (by decide); omega)
    have hold := hreal_134 cell hpl
    exact ⟨hfr.valid hold.1, (hfr.value hold.1).trans hold.2⟩
  · intro sl hsl
    have hlt_sl : heap1 + 8 * sl < 2 ^ 64 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> omega
    rw [hslot_eq sl]; change rdW sf (heap1 + 8 * sl) = _
    rw [hsf_rd_ne _ hlt_sl (by unfold W6_BASE_OFF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> omega)
          (by unfold W6_BASE_OFF; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsl; rcases hsl with rfl|rfl|rfl <;> omega)]
    rw [← hslot_eq sl]
    exact (hslots_134 sl hsl).trans (by unfold MachineState.getMem; rw [hmeInitH_131]; exact hs131_slots sl hsl)
  · intro off hrg hmod _
    unfold w6Addr; change rdW sf (heap1 + W6_BASE_OFF + off) = rdW s0 (heap1 + W6_BASE_OFF + off)
    have hlt_off : heap1 + W6_BASE_OFF + off < 2 ^ 64 := by
      have h1 : W6_LOGD_OFF = 1280 := rfl; have h2 : W6_B_OFF = 10928 := rfl
      have := w6_extra_bytes_val; unfold W6_BASE_OFF; omega
    rcases hrg with hlo | ⟨hce1, hce2⟩
    · by_cases ho0 : off = 0
      · subst ho0; change rdW z145 (heap1 + W6_BASE_OFF + 0) = _
        rw [show rdW z145 _ = rdW z143 _ by unfold rdW MachineState.getMem; rw [hmz145, hmz144],
            hfm_cr _ hlt_off (by omega), show rdW z142 _ = rdW z141 _ by unfold rdW MachineState.getMem; rw [hmz142],
            hw_cm, hx5_140, Nat.mul_zero, Nat.add_zero, ← Nat.add_zero saveBase, (hsave_z145 0 (by decide)).2.2.2]
        simpa only [Nat.mul_zero, Nat.add_zero] using hs105_save_w6 0 (by decide)
      · by_cases ho8 : off = 8
        · subst ho8; change rdW z145 (heap1 + W6_BASE_OFF + 8) = _
          rw [show rdW z145 _ = rdW z143 _ by unfold rdW MachineState.getMem; rw [hmz145, hmz144],
              hw_cr, hx5_142, (hsave_z145 8 (by decide)).2.2.1]
          simpa only [Nat.mul_one] using hs105_save_w6 1 (by decide)
        · rw [hsf_rd_ne _ hlt_off (by omega) (by omega)]
          have h1 := hext_134 off (by have : W6_LOGD_OFF = 1280 := rfl; have := w6_extra_bytes_val; omega) hmod
            (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega))
          change rdW s134 _ = rdW eInitH _ at h1
          rw [h1, show rdW eInitH _ = rdW s131 _ by unfold rdW MachineState.getMem; rw [hmeInitH_131]]
          rw [hmem131_p131 _ hlt_off (by
            rintro (⟨r, hr, c, hc, hrg'⟩ | hrg')
            · unfold InRange basisEntryPtr basis0 basisCellPtr W6_BASE_OFF at hrg'
              have h1' : Kind.basis.base = 432538256 := (by decide); have h2' : Kind.basis.stride = 168 := by decide
              have h3' : CellLayout64.scratchBytes = 297132359760 := (by decide); rw [h1', h2', h3'] at hrg'; omega
            · dsimp only [regSave] at hrg'; unfold InRange caPtr CA_REGSAVE_OFF at hrg'
              have : W6_LOGD_OFF = 1280 := rfl; have := w6_extra_bytes_val; omega)]
          rw [show rdW p131 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp131_120]]
          have hi : off / 8 < 160 := by have : W6_LOGD_OFF = 1280 := rfl; omega
          have heq8 : 8 * (off / 8) = off := by omega
          rw [← heq8, hrest_w6 (off / 8) hi,
              hm_g113_105.rdW_eq (by have := hbuf_save.lt_pow64; omega) (Or.inr (by unfold saveBase caPtr CA_HOST_SAVE_OFF; have := ca_base_off_val; have : W6_BASE_OFF = 297132359760 := (by decide); omega))]
          exact hs105_save_w6 (off / 8) hi
    · have hce_off : W6_CE_OFF = 9480 := rfl
      have hb_off : W6_B_OFF = 10928 := rfl
      rw [hsf_rd_ne _ hlt_off (by omega) (by omega)]
      have h1 := hext_134 off (by have := w6_extra_bytes_val; omega) hmod
        (by intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc; rcases hc with rfl|rfl <;> (dsimp only [CTRL_MODE, CTRL_RET_PC]; omega))
      change rdW s134 _ = rdW eInitH _ at h1
      rw [h1, show rdW eInitH _ = rdW s131 _ by unfold rdW MachineState.getMem; rw [hmeInitH_131]]
      rw [hmem131_p131 _ hlt_off (by
        rintro (⟨r, hr, c, hc, hrg'⟩ | hrg')
        · unfold InRange basisEntryPtr basis0 basisCellPtr W6_BASE_OFF at hrg'
          have h1' : Kind.basis.base = 432538256 := (by decide); have h2' : Kind.basis.stride = 168 := by decide
          have h3' : CellLayout64.scratchBytes = 297132359760 := (by decide); rw [h1', h2', h3'] at hrg'; omega
        · dsimp only [regSave] at hrg'; unfold InRange caPtr CA_REGSAVE_OFF at hrg'
          have := w6_extra_bytes_val; omega)]
      rw [show rdW p131 _ = rdW s120 _ by unfold rdW MachineState.getMem; rw [hmp131_120],
          hm120_113.rdW_eq hlt_off (Or.inr (by omega)),
          hm_g113_105.rdW_eq hlt_off (Or.inr (by have : W6_BASE_OFF = 297132359760 := (by decide); omega))]
      exact hs105_ce off hce1 hce2 hmod
  · intro addr hlo hhi hnr
    have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
    have hgt_w6 : heap1 + W6_BASE_OFF + W6_EXTRA_BYTES ≤ addr := by unfold caPtr CA_BASE_OFF at hlo; omega
    rw [hsf_rd_ne addr hlt64 (by have := w6_extra_bytes_val; omega) (by have := w6_extra_bytes_val; omega),
        hs134_ca_eq_s120 addr hlo hhi hnr, hs120_ca_eq_s105 addr hlo hhi]

/-- **Master Zero-`heap2` In-Place Nested Primal Solver Theorem (`w14NestedHandlerCode[2..145] → retPC`):**
Given an upper-triangular integer matrix `Z` (`2 ≤ k' ≤ bMax`, `k' ≤ W14_MAX_Q`, `det Z ≠ 0`, `|Z_{i,j}| < 2^56`)
written in Yukon input format at `ca_yukon_in` (`limbs = 1`), executes the entire nested primal solver
**IN-PLACE on host `heap1`** (ZERO `heap2`!), producing:
- `v = Z *ᵥ z` (`z ≠ 0`) unpacked in `ca_yukon_out` (`L_v = 4`) with `(1 + 1/16384)`-SVP guarantee,
- Full host `heap1` restoration (`Realizes sf heap1 valsRest`, `NativeView (project valsRest) st0`, `Constants valsRest`),
- Exact `slot[0..2]` + `W14ExtraPreservedCore heap1 s0 sf []` preservation,
- Exact preservation of all live `compArena` buffers (`ca_Z_prime`, `ca_U_h16`, `ca_yukon_in`, etc.),
- Identical step/cycle bound `≤ 12 * CellRiscv64.coreBudget + 12 * cfg1.beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 70`! -/
theorem w14_inplace_nested_at {maxDim S a b p k n k' bMax : Nat} {cfg1 : W6Config}
    {cBound : Nat → Nat}
    (hw : W14SpaceOk maxDim cfg1 S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (hn1 : 1 ≤ n) (hn : n ≤ 1024)
    (hk2 : 2 ≤ k') (hk'Max : k' ≤ bMax) (hk'Q : k' ≤ W14_MAX_Q) (hbMax : bMax ≤ cfg1.beta)
    (hChild : W6ChildSpec cfg1 maxDim (w14TightS maxDim cfg1 a b) a b p k k' 0 bMax cBound)
    (hslNest : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffEntryLoop) (w14NestedHandlerCode (w14EntryBase cfg1)))
    (hslUnpack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffUnpack) digit32UnpackCode)
    (hslPack : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffLib + w14OffPack) digit32PackCode)
    (hslUnpackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffUnpackRows) w14UnpackBlockRowsCode)
    (hslPackRows : SliceAt (w6Image cfg1) (w14EntryBase cfg1 + w14OffPackRows) w14PackBlockRowsCode)
    (Z : Basis k') (hZdet : Z.det ≠ 0) (hZtri : Z.IsUpperTriangular)
    (hZbd : ∀ i j : Fin k', |Z i j| < (2 : Int) ^ 56)
    (st0 : Core.State n n) (vals0 : Heap) (s0 : State) (retPC : Word)
    (hret_even : retPC &&& ~~~1#64 = retPC)
    (hpc : s0.pc = pcAt (w14EntryBase cfg1 + w14OffEntryLoop + 2))
    (hx1 : s0.getReg .x1 = retPC)
    (hx10 : s0.getReg .x10 = BitVec.ofNat 64 k')
    (hx28 : s0.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg1 p k a b + W6_BASE_OFF))
    (hx29 : s0.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg1 p k a b))
    (hslot2 : s0.getMem (slotAddress (w6Heap cfg1 p k a b) 2) = BitVec.ofNat 64 n)
    (hreal : Realizes s0 (w6Heap cfg1 p k a b) vals0)
    (hview : Controller64.NativeView (project vals0) st0)
    (hbdry : TargetBounds.Boundary st0)
    (hconst : CellLovasz64.Constants vals0)
    (hce : W6CEValid s0 (w6Heap cfg1 p k a b) cfg1.beta)
    (hinZ : ∀ i j : Fin k',
      getS s0 (yukonOutEntry (caPtr (w6Heap cfg1 p k a b) CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 = Z i j) :
    let heap1 := w6Heap cfg1 p k a b
    let outPtr := caPtr heap1 CA_YUKON_OUT_OFF
    ∃ sf st cy valsRest,
      Cps (w6Image cfg1) (some (w6ExtRegs cfg1 p k S a b)) s0 sf st cy ∧
      sf.pc = retPC ∧
      sf.getReg .x28 = BitVec.ofNat 64 (heap1 + W6_BASE_OFF) ∧
      sf.getReg .x29 = BitVec.ofNat 64 heap1 ∧
      sf.getReg .x30 = BitVec.ofNat 64 n ∧
      Realizes sf heap1 valsRest ∧
      Controller64.NativeView (project valsRest) st0 ∧
      CellLovasz64.Constants valsRest ∧
      (∀ sl ∈ ([0, 1, 2] : List Nat), sf.getMem (slotAddress heap1 sl) = s0.getMem (slotAddress heap1 sl)) ∧
      W14ExtraPreservedCore heap1 s0 sf [] ∧
      (∀ addr, caPtr heap1 0 ≤ addr → addr < caPtr heap1 COMP_ARENA_BYTES →
        (addr < caPtr heap1 CA_REGSAVE_OFF ∨ caPtr heap1 CA_REGSAVE_OFF + 72 ≤ addr) →
        (addr < outPtr ∨ outPtr + 32 * k' ≤ addr) →
        (addr < caPtr heap1 CA_COMP_SCR_OFF ∨ caPtr heap1 CA_COMP_SCR_OFF + 8 * (k' * k') ≤ addr) →
        (addr < caPtr heap1 CA_B_BLOCK_OFF ∨ caPtr heap1 CA_B_BLOCK_OFF + 8 * (n * n * W14_L_B) ≤ addr) →
        (addr < caPtr heap1 CA_HOST_SAVE_OFF ∨ caPtr heap1 CA_HOST_SAVE_OFF + 1320 ≤ addr) →
        sf.getMem (BitVec.ofNat 64 addr) = s0.getMem (BitVec.ofNat 64 addr)) ∧
      (∃ z : Fin k' → Int, (∃ r : Fin k', z r ≠ 0) ∧
        (∀ i (hi : i < k'), getS sf (outPtr + 32 * i) 4 = ∑ j : Fin k', Z ⟨i, hi⟩ j * z j) ∧
        (∀ c : Fin k' → Int, (∃ r : Fin k', c r ≠ 0) →
          ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * z j) : Int) : ℝ) ≤
            (1 + (1 : ℝ) / 16384) * ((squaredNorm (fun i : Fin k' => ∑ j : Fin k', Z i j * c j) : Int) : ℝ))) ∧
      st ≤ 12 * CellRiscv64.coreBudget + 12 * cfg1.beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 70 ∧
      cy ≤ 12 * CellRiscv64.coreBudget + 12 * cfg1.beta + cBound k' + k' * (digit32UnpackCyc 4 + 10) + 70 := by
  intro heap1 outPtr
  let saveBase := caPtr heap1 CA_HOST_SAVE_OFF
  let bBlk := caPtr heap1 CA_B_BLOCK_OFF
  let scrPtr := caPtr heap1 CA_COMP_SCR_OFF
  let regSave := caPtr heap1 CA_REGSAVE_OFF
  have hsp_lt := hw.w14_space_lt hkp hp
  have hbeta180 : cfg1.beta ≤ 180 := hw.hs1.cfg_valid.2.2.2.2.2.2.1
  have hnn : n * n ≤ 1024 * 1024 := Nat.mul_le_mul hn hn
  have hkk : k' * k' ≤ 180 * 180 := Nat.mul_le_mul hk'Q hk'Q
  have hW6B : W6_BASE_OFF = 297132359760 := by decide
  have hW6E : W6_EXTRA_BYTES = 621240 := w6_extra_bytes_val
  have hCAB : CA_BASE_OFF = 297175005960 := ca_base_off_val
  have hW14S : w14TotalScratchBytes = 297267280648 := w14TotalScratchBytes_val
  -- Phase A+B (`2 → 37`):
  obtain ⟨s37, stAB, cyAB, cAB, hp37, hs37_regs, hs37_w6, hs37_meta, hs37_bblk, hb_abs, hreal_s37, hs37_mem, hstAB, hcyAB⟩ :=
    w14_inplace_phase_AB hw hkp hp hn1 hn hslNest hslUnpack hslUnpackRows st0 vals0 s0 retPC hpc hx1 hx10 hx28 hx29 hslot2 hreal hview
  -- Transfer `hinZ` to `s37`:
  have hinZ_37 : ∀ i j : Fin k', getS s37 (yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 = Z i j := fun i j => by
    have h1 : getS s37 (yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 =
        getS s0 (yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 i.val j.val) 1 := by
      apply getS_congr; intro l hl
      have hl0 : l = 0 := by omega
      subst hl0; rw [Nat.mul_zero, Nat.add_zero]
      have hmul : i.1 * k' + j.1 < k' * k' := by
        have := Nat.mul_le_mul_right k' (show i.1 + 1 ≤ k' by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hlt64 : yukonOutEntry (caPtr heap1 CA_YUKON_IN_OFF) k' 1 i.1 j.1 < 2 ^ 64 := by
        unfold yukonOutEntry caPtr CA_YUKON_IN_OFF; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF COMP_ARENA_BYTES at hsp_lt; omega
      exact hs37_mem _ hlt64
        (Or.inl (by unfold yukonOutEntry caPtr CA_YUKON_IN_OFF CA_HOST_SAVE_OFF; omega))
        (Or.inl (by unfold yukonOutEntry caPtr CA_YUKON_IN_OFF CA_B_BLOCK_OFF; omega))
        (Or.inr (by unfold yukonOutEntry caPtr CA_YUKON_IN_OFF CA_REGSAVE_OFF; omega))
    exact h1.trans (hinZ i j)
  -- Phase C+D (`37 → 69`):
  obtain ⟨s69, stCD, cyCD, valsZ, cCD, hp69, hs69_regs, hreal_s69, hconst_valsZ, hstored_Z, hZ_bdry, hs69_ca, hs69_w6, hstCD, hcyCD⟩ :=
    w14_inplace_phase_CD hw hkp hp hk2 hk'Q hslNest hslPack hslPackRows Z hZdet hZbd vals0 s37 hp37 hs37_regs hs37_meta.2.2.2.2 hreal_s37 hconst hinZ_37
  have hs69_save_eq : ∀ off < 1320, rdW s69 (saveBase + off) = rdW s37 (saveBase + off) := fun off hoff =>
    hs69_ca _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega)
      (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)
      (Or.inr (by unfold saveBase caPtr CA_HOST_SAVE_OFF CA_REGSAVE_OFF; omega))
      (Or.inr (by unfold saveBase caPtr CA_HOST_SAVE_OFF CA_COMP_SCR_OFF; omega))
  have hs69_w6_s0 : ∀ off, off < W6_EXTRA_BYTES → off % 8 = 0 → rdW s69 (heap1 + W6_BASE_OFF + off) = rdW s0 (heap1 + W6_BASE_OFF + off) := fun off hoff hmod => by
    have hlt : heap1 + W6_BASE_OFF + off < 2 ^ 64 := by omega
    exact (hs69_w6 off hoff hmod).trans (hs37_mem _ hlt
      (Or.inl (by unfold caPtr CA_HOST_SAVE_OFF CA_BASE_OFF CA_GUARD_BYTES W6_BASE_OFF; have := w6_extra_bytes_val; omega))
      (Or.inl (by unfold caPtr CA_B_BLOCK_OFF CA_BASE_OFF CA_GUARD_BYTES W6_BASE_OFF; have := w6_extra_bytes_val; omega))
      (Or.inl (by unfold caPtr CA_REGSAVE_OFF CA_BASE_OFF CA_GUARD_BYTES W6_BASE_OFF; have := w6_extra_bytes_val; omega)))
  have hce69 : W6CEValid s69 heap1 cfg1.beta := fun r hr1 hr2 => by
    unfold w6CEAddr w6Addr; change rdW s69 (heap1 + W6_BASE_OFF + (W6_CE_OFF + r * 8)) = _
    rw [hs69_w6_s0 (W6_CE_OFF + r * 8) (by have : W6_CE_OFF = 9480 := rfl; have := w6_extra_bytes_val; omega) (by have : W6_CE_OFF = 9480 := rfl; omega)]
    exact hce r hr1 hr2
  -- Phase E+F (`69 → 105`):
  obtain ⟨s105, stEF, cyEF, valsOut, z, cEF, hp105, hs105_regs, hreal_105, hconst_105, hs105_ca, hs105_ce69, hz_nz, hv_105, hsvp_Z, hstEF, hcyEF⟩ :=
    w14_inplace_phase_EF hw hkp hp hk2 hk'Max hk'Q hbMax hChild hslNest hslUnpack Z hZdet hZtri hZbd valsZ s69 hp69 hs69_regs
      ((hs69_save_eq 1312 (by decide)).trans hs37_meta.2.2.2.2) hreal_s69 hconst_valsZ hstored_Z hZ_bdry hce69
  have hs105_save_eq : ∀ off < 1320, rdW s105 (saveBase + off) = rdW s37 (saveBase + off) := fun off hoff =>
    (hs105_ca _ (by unfold saveBase caPtr CA_HOST_SAVE_OFF; omega)
      (by unfold saveBase caPtr CA_HOST_SAVE_OFF COMP_ARENA_BYTES; omega)
      (Or.inr (by unfold saveBase caPtr CA_HOST_SAVE_OFF CA_YUKON_OUT_OFF; unfold W14_MAX_Q at hk'Q; omega))).trans (hs69_save_eq off hoff)
  have hs105_bblk : ∀ r (hr : r < n), ∀ c (hc : c < n), getS s105 (bBlk + 8 * ((r * n + c) * 10)) 10 = (st0.b.row ⟨r, hr⟩)[c]'hc := fun r hr c hc => by
    have h1 : getS s105 (bBlk + 8 * ((r * n + c) * 10)) 10 = getS s37 (bBlk + 8 * ((r * n + c) * 10)) 10 := by
      apply getS_congr; intro l hl
      have hidx : (r * n + c) * 10 + l < n * n * 10 := by
        have hrc : r * n + c + 1 ≤ n * n := by
          have := Nat.mul_le_mul_right n (show r + 1 ≤ n by omega); rw [Nat.add_mul, Nat.one_mul] at this; omega
        have := Nat.mul_le_mul_right 10 hrc; rw [Nat.add_mul, Nat.one_mul] at this; omega
      have hlo_b : caPtr heap1 0 ≤ bBlk + 8 * ((r * n + c) * 10) + 8 * l := by unfold bBlk caPtr CA_B_BLOCK_OFF; omega
      have hhi_b : bBlk + 8 * ((r * n + c) * 10) + 8 * l < caPtr heap1 COMP_ARENA_BYTES := by
        unfold bBlk caPtr CA_B_BLOCK_OFF COMP_ARENA_BYTES; omega
      rw [hs105_ca _ hlo_b hhi_b (Or.inr (by unfold bBlk caPtr CA_B_BLOCK_OFF CA_YUKON_OUT_OFF; unfold W14_MAX_Q at hk'Q; omega)),
          hs69_ca _ hlo_b hhi_b (Or.inr (by unfold bBlk caPtr CA_B_BLOCK_OFF CA_REGSAVE_OFF; omega))
            (Or.inr (by unfold bBlk caPtr CA_B_BLOCK_OFF CA_COMP_SCR_OFF; omega))]
    exact h1.trans (hs37_bblk r hr c hc)
  have hs105_ce : ∀ off, W6_CE_OFF ≤ off → off < W6_B_OFF → off % 8 = 0 → rdW s105 (heap1 + W6_BASE_OFF + off) = rdW s0 (heap1 + W6_BASE_OFF + off) :=
    fun off h1 h2 hmod => (hs105_ce69 off h1 h2 hmod).trans (hs69_w6_s0 off (by have : W6_B_OFF = 10928 := rfl; omega) hmod)
  -- Phase G (`105 → retPC`):
  obtain ⟨sf, stG, cyG, valsRest, cG, hpsf, hx28f, hx29f, hx30f, hrealf, hviewf, hconstf, hslotsf, hextraf, hsf_ca, hstG, hcyG⟩ :=
    w14_inplace_phase_G hw hkp hp hn1 hn hslNest hslPack hslPackRows st0 hbdry s0 s105 valsOut retPC hret_even hslot2 hp105 hs105_regs hreal_105 hconst_105
      (fun i hi => (hs105_save_eq (8 * i) (by omega)).trans (hs37_w6 i hi))
      ⟨(hs105_save_eq 1280 (by decide)).trans hs37_meta.1,
       (hs105_save_eq 1288 (by decide)).trans hs37_meta.2.1,
       (hs105_save_eq 1296 (by decide)).trans hs37_meta.2.2.1,
       (hs105_save_eq 1304 (by decide)).trans hs37_meta.2.2.2.1⟩
      hs105_bblk hb_abs hs105_ce
  refine ⟨sf, _, _, valsRest, ((cAB.trans cCD).trans cEF).trans cG, hpsf, hx28f, hx29f, hx30f,
    hrealf, hviewf, hconstf, hslotsf, hextraf, ?_, ?_, ?_, ?_⟩
  · intro addr hlo hhi hnr hno hns hnb hnsv
    have hlt64 : addr < 2 ^ 64 := by unfold caPtr at hhi; unfold w14TotalScratchBytes W6_BASE2_OFF HEAP2_OFF at hsp_lt; omega
    change rdW sf addr = rdW s0 addr
    rw [hsf_ca addr hlo hhi hnr, hs105_ca addr hlo hhi hno, hs69_ca addr hlo hhi hnr hns,
        hs37_mem addr hlt64 hnsv (by simpa only [W14_L_B] using hnb) hnr]
  · refine ⟨z, hz_nz, fun i hi => ?_, hsvp_Z⟩
    have hget : getS sf (outPtr + 32 * i) 4 = getS s105 (outPtr + 32 * i) 4 := by
      apply getS_congr; intro l hl
      exact hsf_ca _ (by unfold outPtr caPtr CA_YUKON_OUT_OFF; omega)
        (by unfold outPtr caPtr CA_YUKON_OUT_OFF COMP_ARENA_BYTES; unfold W14_MAX_Q at hk'Q; omega)
        (Or.inr (by unfold outPtr caPtr CA_YUKON_OUT_OFF CA_REGSAVE_OFF; omega))
    rw [hget]; exact hv_105 i hi
  · unfold CellRiscv64.coreBudget; omega
  · unfold CellRiscv64.coreBudget; omega

#print axioms digit32CellValid_of_realizes_basis
#print axioms digit32CellValid_abs_lt_pow608
#print axioms digit32_canonical_usedLen_le
#print axioms w14_tight_lift_host
#print axioms projectedNormSq_zero_eq_squaredNorm
#print axioms w14_nested_approxSVP_to_short
#print axioms targetBounds_boundary_initial_of_boundary
#print axioms nativeView_of_initial
#print axioms w14_tramp_at
#print axioms w14_nested_handler_host_at
#print axioms w14_inplace_nested_at

end HermiteSVP.W14.DualExecNested
