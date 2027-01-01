import Submission.W6.W6ExecEuclidA

/-!
# Wave-6 Step-Reduced Euclid Insertion — Part B: `fn_reduce_row_with_z` (`W6ExecEuclidB`)

Certifies Section 5 of `blkEuclid128` (`5426..6068`):
- Section 5A: Exact 128-bit signed arithmetic (`s128_eq_of_mod`, `s128_neg_exact`,
  `s128_mul_pos64_exact`, `s128_add_exact`, `limb32_pair_or`) + `w6_eu_floor` (Patch 1:
  `LEAF_FLOOR` → `wide 3` without `loadW6Base`, followed by `LEAF_COPY` → `quotient` +
  `loadW6Base`) + canonical 1..4-limb 128-bit quotient decoder.
- Section 5B: Complete execution proof `w6_reduce_row_with_z_at` (`5426..6068`):
  1. Stage `basis[row, 0..n-1] → activeBasis[0..n-1]` (`5448..5484`) and
     `nu[row, 0..k_lim-1] → activeNu[0..k_lim-1]` (`5485..5529`).
  2. Backward reduction loop `j = k_lim - 1` down to `0` (`5530..5977`):
     exact nearest-integer quotient `q = (2*activeNu[j] + D[j+1]).fdiv (2*D[j+1])`,
     conditional signed 128-bit `z[j - pos] += g_val * q` when `g_val ≠ 0 ∧ pos ≤ j`,
     updates `activeBasis -= q * basis[j]`, `activeNu[0..j-1] -= q * nu[j]`,
     and pivot `activeNu[j] -= q * D[j+1]`.
  3. Commit `activeBasis → basis[row]` (`5978..6018`) and `activeNu → nu[row]` (`6019..6063`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2800000

namespace HermiteSVP.W6.ExecEuclid

open RiscvZkvm.Rv64 RiscvZkvm.Interpreter HermiteSVP HermiteSVP.Riscv HermiteSVP.RiscvCandidate
open HermiteSVP.Lll CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellStaging64
open CellPlan64 CellInitializerSafety64 CellReduction64 LLLBounds
open HermiteSVP.Bkz.Transport
open HermiteSVP.W6.Layout HermiteSVP.W6.Transport HermiteSVP.W6.Program
open HermiteSVP.W6.ExecBase HermiteSVP.W6.CellSafety HermiteSVP.W6.ExecCell HermiteSVP.W6.ExecLocal
open NormalizedQuotientSafety (ReadWrite)

/-! ## Section 5A: Exact 128-Bit Signed Arithmetic, `w6_eu_floor`, & Quotient Decode -/

/-- Exact signed 128-bit value mod `2^128` equivalence: if `x = hi * 2^64 + lo` mod `2^128` and `|x| < 2^127`, then `s128 hi lo = x`. -/
theorem s128_eq_of_mod {hi lo : Word} {x : Int}
    (hx : -(2 : Int) ^ 127 ≤ x ∧ x < 2 ^ 127)
    (hmod : ((hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) - x) % (2 ^ 128 : Int) = 0) :
    AluFast.s128 hi lo = x := by
  unfold AluFast.s128
  rw [BitVec.toInt_eq_toNat_cond]
  have hhi := hi.isLt; have hlo := lo.isLt
  have hdvd : (2 ^ 128 : Int) ∣ ((hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) - x) :=
    Int.dvd_of_emod_eq_zero hmod
  rcases hdvd with ⟨k, hk⟩
  split_ifs with hlt
  · have hsum : 0 ≤ (hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) ∧
        (hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) < 2 ^ 127 := by omega
    have hk0 : k = 0 := by omega
    omega
  · have hsum : 2 ^ 127 ≤ (hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) ∧
        (hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) < 2 ^ 128 := by omega
    have hk1 : k = 1 := by omega
    omega

/-- Helper: `hi.toNat * 2^64 + lo.toNat ≡ s128 hi lo (mod 2^128)`. -/
private theorem s128_mod_eq_zero (hi lo : Word) :
    ((hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) - AluFast.s128 hi lo) % (2 ^ 128 : Int) = 0 := by
  unfold AluFast.s128; rw [BitVec.toInt_eq_toNat_cond]; split_ifs
  · rw [sub_self]; exact Int.zero_emod _
  · have hrew : (hi.toNat : Int) * 2 ^ 64 + (lo.toNat : Int) -
        (((hi.toNat : Int) - ((2 ^ 64 : Nat) : Int)) * 2 ^ 64 + (lo.toNat : Int)) = (2 ^ 128 : Int) * 1 := by
      push_cast; ring
    rw [hrew]; exact Int.mul_emod_right _ _

/-- Exact 128-bit two's-complement negation: `SLTU c, 0, lo; SUB lo', 0, lo; SUB hi', 0, hi; SUB hi'', hi', c`. -/
theorem s128_neg_exact {hi lo : Word} (hbd : |AluFast.s128 hi lo| < 2 ^ 127) :
    let c : Word := if BitVec.ult 0#64 lo then 1#64 else 0#64
    let lo' := 0#64 - lo
    let hi' := (0#64 - hi) - c
    AluFast.s128 hi' lo' = -AluFast.s128 hi lo := by
  intro c lo' hi'
  have hbd' := abs_lt.mp hbd
  apply s128_eq_of_mod (by omega)
  have hlo_lt := lo.isLt; have hhi_lt := hi.isLt
  have hc_val : c.toNat = if lo.toNat = 0 then 0 else 1 := by
    dsimp only [c]; by_cases h0 : lo.toNat = 0
    · have hult : BitVec.ult 0#64 lo = false := by simp [BitVec.ult, h0]
      simp [hult, h0]
    · have hult : BitVec.ult 0#64 lo = true := by simp [BitVec.ult, show 0 < lo.toNat by omega]
      simp [hult, h0]
  have hlo'_val : lo'.toNat = if lo.toNat = 0 then 0 else 2 ^ 64 - lo.toNat := by
    dsimp only [lo']; rw [BitVec.toNat_sub, BitVec.toNat_zero]
    by_cases h0 : lo.toNat = 0
    · simp [h0]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h0), Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
  have hhi'_mod : ((hi'.toNat : Int) + (hi.toNat : Int) + (c.toNat : Int)) % (2 ^ 64 : Int) = 0 := by
    dsimp only [hi']
    have h1 : (0#64 - hi - c) + hi + c = 0#64 := by rw [add_assoc, add_comm hi c, ← add_assoc, sub_add_cancel, sub_add_cancel]
    have h2 := congrArg BitVec.toNat h1
    simp only [BitVec.toNat_add, BitVec.toNat_zero] at h2
    have h3 : (((0#64 - hi - c).toNat + hi.toNat + c.toNat) : Nat) % 2 ^ 64 = 0 := by
      simpa [Nat.add_mod] using h2
    exact_mod_cast h3
  rcases Int.dvd_of_emod_eq_zero hhi'_mod with ⟨k, hk⟩
  rcases Int.dvd_of_emod_eq_zero (s128_mod_eq_zero hi lo) with ⟨m, hm⟩
  have hsum : (hi'.toNat : Int) * 2 ^ 64 + (lo'.toNat : Int) - (-AluFast.s128 hi lo) =
      2 ^ 128 * (k - m) := by
    rw [hlo'_val, hc_val] at *
    by_cases h0 : lo.toNat = 0
    · simp only [h0, ↓reduceIte, Nat.cast_zero] at *; linarith only [hk, hm]
    · simp only [h0, ↓reduceIte, Nat.cast_one] at *
      have hsub : ((2 ^ 64 - lo.toNat : Nat) : Int) = 2 ^ 64 - (lo.toNat : Int) := by
        rw [Int.ofNat_sub (by omega)]; push_cast; rfl
      rw [hsub]; linarith only [hk, hm]
  rw [hsum]; exact Int.mul_emod_right _ _

/-- Exact 128-bit multiplication by positive 64-bit `g`: `p_lo = q_lo * g`, `p_hi = MULHU(q_lo, g) + q_hi * g`. -/
theorem s128_mul_pos64_exact {q_hi q_lo g : Word} (_hg_lt : g.toNat < 2 ^ 63)
    (hprod : |AluFast.s128 q_hi q_lo * (g.toNat : Int)| < 2 ^ 127) :
    let p_lo := q_lo * g
    let p_hi := rv64_mulhu q_lo g + q_hi * g
    AluFast.s128 p_hi p_lo = AluFast.s128 q_hi q_lo * (g.toNat : Int) := by
  intro p_lo p_hi
  have hbd := abs_lt.mp hprod
  apply s128_eq_of_mod (by omega)
  have hlo_lt := q_lo.isLt; have hhi_lt := q_hi.isLt; have hg_is := g.isLt
  have hmulhu := AluFast.rv64_mulhu_toNat q_lo g
  have hplo_val : p_lo.toNat = (q_lo.toNat * g.toNat) % 2 ^ 64 := BitVec.toNat_mul q_lo g
  have hlo_full : (rv64_mulhu q_lo g).toNat * 2 ^ 64 + p_lo.toNat = q_lo.toNat * g.toNat := by
    rw [hmulhu, hplo_val]; exact Nat.div_add_mod' (q_lo.toNat * g.toNat) (2 ^ 64)
  have hphi_mod : ((p_hi.toNat : Int) - ((rv64_mulhu q_lo g).toNat : Int) - (q_hi.toNat : Int) * (g.toNat : Int)) % (2 ^ 64 : Int) = 0 := by
    dsimp only [p_hi]
    have h1 : p_hi.toNat = ((rv64_mulhu q_lo g).toNat + (q_hi.toNat * g.toNat) % 2 ^ 64) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_mul]
    have h2 : (p_hi.toNat : Int) % (2 ^ 64 : Int) = (((rv64_mulhu q_lo g).toNat : Int) + (q_hi.toNat : Int) * (g.toNat : Int)) % (2 ^ 64 : Int) := by
      have : p_hi.toNat % 2 ^ 64 = ((rv64_mulhu q_lo g).toNat + q_hi.toNat * g.toNat) % 2 ^ 64 := by
        rw [h1, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact_mod_cast this
    have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2
    rw [← sub_sub] at hsub; exact hsub
  rcases Int.dvd_of_emod_eq_zero hphi_mod with ⟨k, hk⟩
  rcases Int.dvd_of_emod_eq_zero (s128_mod_eq_zero q_hi q_lo) with ⟨m, hm⟩
  have hlo_full_i : ((rv64_mulhu q_lo g).toNat : Int) * 2 ^ 64 + (p_lo.toNat : Int) = (q_lo.toNat : Int) * (g.toNat : Int) := by
    exact_mod_cast hlo_full
  have hsum : (p_hi.toNat : Int) * 2 ^ 64 + (p_lo.toNat : Int) - AluFast.s128 q_hi q_lo * (g.toNat : Int) =
      2 ^ 128 * (k + m * (g.toNat : Int)) := by
    linear_combination (2 ^ 64 : Int) * hk + (g.toNat : Int) * hm + hlo_full_i
  rw [hsum]; exact Int.mul_emod_right _ _

/-- Exact 128-bit signed addition: `lo' = a_lo + b_lo; c = SLTU lo' b_lo; hi' = a_hi + b_hi + c`. -/
theorem s128_add_exact {a_hi a_lo b_hi b_lo : Word}
    (hsum : |AluFast.s128 a_hi a_lo + AluFast.s128 b_hi b_lo| < 2 ^ 127) :
    let lo' := a_lo + b_lo
    let c : Word := if BitVec.ult lo' b_lo then 1#64 else 0#64
    let hi' := (a_hi + b_hi) + c
    AluFast.s128 hi' lo' = AluFast.s128 a_hi a_lo + AluFast.s128 b_hi b_lo := by
  intro lo' c hi'
  have hbd := abs_lt.mp hsum
  apply s128_eq_of_mod (by omega)
  have hwc := AluFast.word_add_carry a_lo b_lo
  have hc_toNat : c.toNat = if BitVec.ult lo' b_lo then 1 else 0 := by
    dsimp only [c, lo']; split_ifs <;> rfl
  have hlo_eq : (lo'.toNat : Int) + (c.toNat : Int) * 2 ^ 64 = (a_lo.toNat : Int) + (b_lo.toNat : Int) := by
    rw [hc_toNat]; exact_mod_cast hwc
  have hhi_mod : ((hi'.toNat : Int) - (a_hi.toNat : Int) - (b_hi.toNat : Int) - (c.toNat : Int)) % (2 ^ 64 : Int) = 0 := by
    dsimp only [hi']
    have h1 : hi'.toNat % 2 ^ 64 = (a_hi.toNat + b_hi.toNat + c.toNat) % 2 ^ 64 := by
      rw [BitVec.toNat_add, BitVec.toNat_add, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h2 : (hi'.toNat : Int) % (2 ^ 64 : Int) = ((a_hi.toNat : Int) + (b_hi.toNat : Int) + (c.toNat : Int)) % (2 ^ 64 : Int) := by
      exact_mod_cast h1
    have hsub := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp h2
    rw [← sub_sub, ← sub_sub] at hsub; exact hsub
  rcases Int.dvd_of_emod_eq_zero hhi_mod with ⟨k, hk⟩
  rcases Int.dvd_of_emod_eq_zero (s128_mod_eq_zero a_hi a_lo) with ⟨ma, hma⟩
  rcases Int.dvd_of_emod_eq_zero (s128_mod_eq_zero b_hi b_lo) with ⟨mb, hmb⟩
  have htot : (hi'.toNat : Int) * 2 ^ 64 + (lo'.toNat : Int) - (AluFast.s128 a_hi a_lo + AluFast.s128 b_hi b_lo) =
      2 ^ 128 * (k + ma + mb) := by linarith only [hk, hma, hmb, hlo_eq]
  rw [htot]; exact Int.mul_emod_right _ _

/-- Combining two 32-bit limbs `(d0, d1)` via `d0 ||| (d1 <<< 32)` equals `d0 + d1 * 2^32`. -/
theorem limb32_pair_or {d0 d1 : Word} (h0 : d0.toNat < 2 ^ 32) (h1 : d1.toNat < 2 ^ 32) :
    (d0 ||| (d1 <<< 32)).toNat = d0.toNat + d1.toNat * 2 ^ 32 := by
  have hsh : (d1 <<< 32).toNat = d1.toNat * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hand : d0 &&& (d1 <<< 32) = 0#64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero]
    by_cases h32 : i < 32
    · rw [BitVec.getLsbD_shiftLeft]; simp [show ¬ 32 ≤ i by omega]
    · have h0b : d0.getLsbD i = false := by
        change d0.toNat.testBit i = false
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le h0 (Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 32 ≤ i)))
      rw [h0b]; simp
  rw [AluFast.word_or_disjoint_toNat hand, hsh]

/-- Lifted `CellInvoke64.floor` (`LEAF_FLOOR = 3241`) WITHOUT trailing `loadW6Base` (used by Patch 1: `LEAF_FLOOR → wide 3`, then `LEAF_COPY → quotient`, then `loadW6Base`). -/
theorem w6_eu_floor {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (caller : Nat) (off : BitVec 21) (s : State) (vals : Heap) (ca cb ct : Cell) (na mb : Nat)
    (hcb : caller + 1 < 2 ^ 40)
    (hcw : ((w6Image cfg).code[caller]?).bind decodeInstruction = some (.base (.JAL .x1 off)))
    (hpc : s.pc = pcAt caller)
    (hlands : pcAt caller + signExtend21 off = pcAt 3241)
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hpa : ca.placed) (hpb : cb.placed) (hpt : ct.placed) (hda : ct ≠ ca) (hdb : ct ≠ cb)
    (h18 : s.getReg .x18 = ca.pointer (w6Heap cfg p k a b))
    (h19 : s.getReg .x19 = cb.pointer (w6Heap cfg p k a b))
    (h20 : s.getReg .x20 = ct.pointer (w6Heap cfg p k a b))
    (h17 : s.getReg .x17 = BitVec.ofNat 64 (w6Heap cfg p k a b + 512))
    (hna : Digit32Cell.usedLength s (ca.pointer (w6Heap cfg p k a b)) = na)
    (hmb : Digit32Cell.usedLength s (cb.pointer (w6Heap cfg p k a b)) = mb)
    (hfits : na ≤ ct.kind.capacity) (hpos : 0 < vals cb) :
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (caller + 1) ∧
      Realizes t (w6Heap cfg p k a b) (CellHeap64.assign vals ct ((vals ca).fdiv (vals cb))) ∧
      ControlFrame s t (w6Heap cfg p k a b) ∧
      t.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b) ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (∀ target, OutsideRegions (w6TightRegs cfg p k a b) target → t.getMem target = s.getMem target) ∧
      st ≤ Digit32Floor.budget na mb + 2 ∧ cy ≤ Digit32Floor.budget na mb + 2 := by
  let heap := w6Heap cfg p k a b
  let tregs := some (w6TightRegs cfg p k a b)
  have hf := hs.layout_facts hkp hp
  obtain ⟨v, sv, cv, hres, hsb, hcbnd⟩ := CellInvoke64.floor (w6Image cfg) tregs caller 3241 heap
    (by omega) (by decide) off hcw (w6_leaf_floor_return cfg) (w6_leaf_floor_placed cfg) s hpc hlands
    vals hreal hf.2.2.2.2 (w6_ports_tight hs hkp hp) ca cb ct hpa hpb hpt hda hdb h18 h19 h20 h17 na mb hna hmb hfits hpos
  obtain ⟨cF, hFr⟩ := w6_lift_regions_cps (hs.tightRegions_sub hkp hp) hres.execution
  exact ⟨v, sv, cv, cF, hres.pc, hres.realizes, hres.controls,
    (hres.registers .x29 (Or.inl rfl)).trans hx29, hres.registers .x30 (Or.inr rfl), hFr, by omega, by omega⟩

/-- Convenience wrappers for W6 Euclid scratch bounds & `Realizes` preservation. -/
theorem rrz_eu_scr_ok {d : Nat} (hd : d ≤ 200) : W6_EU_SCR + d + 8 ≤ W6_EXTRA_BYTES := by
  have := w6_eu_scr_val; have := w6_extra_bytes_val; omega

theorem rrz_eu_z_ok {idx w : Nat} (hidx : idx < 192) (hw : w < 2) :
    W6_EUCLID_OFF + idx * 16 + w * 8 + 8 ≤ W6_EXTRA_BYTES ∧
    (W6_EUCLID_OFF + idx * 16 + w * 8) % 8 = 0 := by
  have h1 : W6_EUCLID_OFF = 617656 := rfl
  have h2 := w6_extra_bytes_val
  omega

theorem rrz_realizes_of_setMem_euScr {heap : Nat} (es : Nat) {s : State} {v : Word} {vals : Heap}
    (hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64) (hes : es ≤ 200) (hreal : Realizes s heap vals) :
    Realizes (s.setMem (w6EuScrAddr heap es) v) heap vals :=
  realizes_of_setMem_w6Addr hsp (rrz_eu_scr_ok hes) hreal

theorem rrz_getMem_of_mem_eq {s1 s2 : State} (h : s1.mem = s2.mem) (a : Word) :
    s1.getMem a = s2.getMem a := by simp only [MachineState.getMem, h]

/-- Canonical read-access for `CellReduction64.quotient` under `Realizes`:
exposes exact header words (`len` at `ptr - 16`, `sign` at `ptr - 8`), limb words (`ptr + 8*i`),
`ReadWrite` on `tightRegions` / `w6ExtRegs`, zero characterization, and 1..4-limb value reconstruction. -/
theorem quot_cell_read_facts {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    {s : State} {vals : Heap} (hreal : Realizes s (w6Heap cfg p k a b) vals) :
    let heap := w6Heap cfg p k a b
    let regs := some (w6ExtRegs cfg p k S a b)
    let ptr := CellReduction64.quotient.pointer heap
    let len := Digit32Cell.usedLength s ptr
    let ws := Digit32Cell.words s ptr
    let q := vals CellReduction64.quotient
    (∀ idx < 6, ReadWrite (w6Image cfg) regs (CellReduction64.quotient.wordAddress heap idx)) ∧
    ptr + signExtend12 (BitVec.ofNat 12 4080) = CellReduction64.quotient.wordAddress heap 0 ∧
    ptr + signExtend12 (BitVec.ofNat 12 4088) = CellReduction64.quotient.wordAddress heap 1 ∧
    ptr + signExtend12 (BitVec.ofNat 12 0) = CellReduction64.quotient.wordAddress heap 2 ∧
    ptr + signExtend12 (BitVec.ofNat 12 8) = CellReduction64.quotient.wordAddress heap 3 ∧
    ptr + signExtend12 (BitVec.ofNat 12 16) = CellReduction64.quotient.wordAddress heap 4 ∧
    ptr + signExtend12 (BitVec.ofNat 12 24) = CellReduction64.quotient.wordAddress heap 5 ∧
    1 ≤ len ∧ len ≤ 17601 ∧
    s.getMem (CellReduction64.quotient.wordAddress heap 0) = BitVec.ofNat 64 len ∧
    (s.getMem (CellReduction64.quotient.wordAddress heap 1) = 0#64 ∨
     s.getMem (CellReduction64.quotient.wordAddress heap 1) = 1#64) ∧
    (Digit32Cell.sign s ptr = false ↔ s.getMem (CellReduction64.quotient.wordAddress heap 1) = 0#64) ∧
    ws.length = len ∧
    (∀ i (hi : i < len), s.getMem (CellReduction64.quotient.wordAddress heap (i + 2)) =
      ws[i]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; exact hi) ∧
      (ws[i]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; exact hi)).toNat < 2 ^ 32) ∧
    (q = 0 ↔ len = 1 ∧ s.getMem (CellReduction64.quotient.wordAddress heap 2) = 0#64) ∧
    q = (if Digit32Cell.sign s ptr then -(Digit32.value ws : Int) else (Digit32.value ws : Int)) := by
  intro heap regs ptr len ws q
  have hpl : CellReduction64.quotient.placed := by change 0 < 1; decide
  have hcell := hreal CellReduction64.quotient hpl
  have hf := hs.layout_facts hkp hp
  have hports := hs.ext_ports hkp hp
  have haddr0 : ptr + signExtend12 (BitVec.ofNat 12 4080) = CellReduction64.quotient.wordAddress heap 0 := by
    have hm16 : signExtend12 (BitVec.ofNat 12 4080) = -(16 : Word) := by decide
    rw [hm16, ← sub_eq_add_neg]; unfold ptr Cell.pointer Cell.wordAddress
    have h16 : heap + CellReduction64.quotient.offset + 16 = (heap + CellReduction64.quotient.offset + 8 * 0) + 16 := by omega
    rw [h16, BitVec.ofNat_add, show BitVec.ofNat 64 16 = (16 : Word) from rfl, add_sub_cancel_right]
  have haddr1 : ptr + signExtend12 (BitVec.ofNat 12 4088) = CellReduction64.quotient.wordAddress heap 1 := by
    have hm8 : signExtend12 (BitVec.ofNat 12 4088) = -(8 : Word) := by decide
    rw [hm8, ← sub_eq_add_neg]; unfold ptr Cell.pointer Cell.wordAddress
    have h8 : heap + CellReduction64.quotient.offset + 16 = (heap + CellReduction64.quotient.offset + 8 * 1) + 8 := by omega
    rw [h8, BitVec.ofNat_add, show BitVec.ofNat 64 8 = (8 : Word) from rfl, add_sub_cancel_right]
  have haddr_d : ∀ i, i < 4 → ptr + signExtend12 (BitVec.ofNat 12 (8 * i)) = CellReduction64.quotient.wordAddress heap (i + 2) := by
    intro i hi
    rw [signExtend12_ofNat_small (by omega)]
    unfold ptr Cell.pointer Cell.wordAddress
    rw [← BitVec.ofNat_add]; congr 1; omega
  have hrw : ∀ idx < 6, ReadWrite (w6Image cfg) regs (CellReduction64.quotient.wordAddress heap idx) := by
    intro idx hidx
    rcases (show idx = 0 ∨ idx = 1 ∨ (2 ≤ idx ∧ idx < 6) by omega) with rfl | rfl | ⟨h2, h6⟩
    · have h := hports.length CellReduction64.quotient hpl
      have ha : ptr - 16 = CellReduction64.quotient.wordAddress heap 0 := by
        rw [← haddr0, show signExtend12 (BitVec.ofNat 12 4080) = -(16 : Word) by decide, sub_eq_add_neg]
      rw [← ha]; exact ⟨h.1, h.2.1, h.2.2⟩
    · have h := hports.sign CellReduction64.quotient hpl
      have ha : ptr - 8 = CellReduction64.quotient.wordAddress heap 1 := by
        rw [← haddr1, show signExtend12 (BitVec.ofNat 12 4088) = -(8 : Word) by decide, sub_eq_add_neg]
      rw [← ha]; exact ⟨h.1, h.2.1, h.2.2⟩
    · have h := hports.digit CellReduction64.quotient hpl (idx - 2) (by change idx - 2 < 17601; omega)
      have ha : Digit32MemorySplice.atOffset ptr (idx - 2) = CellReduction64.quotient.wordAddress heap idx := by
        unfold Digit32MemorySplice.atOffset ptr Cell.pointer Cell.wordAddress
        rw [← BitVec.ofNat_add]; congr 1; omega
      rw [← ha]; exact ⟨h.1, h.2.1, h.2.2⟩
  have hlen1 : 1 ≤ len := hcell.1.positive
  have hlen64 : len ≤ 17601 := hcell.1.fits
  have hmem0 : s.getMem (CellReduction64.quotient.wordAddress heap 0) = BitVec.ofNat 64 len := by
    have h0 : ptr - 16 = CellReduction64.quotient.wordAddress heap 0 := by
      have hm16 : signExtend12 (BitVec.ofNat 12 4080) = -(16 : Word) := by decide
      rw [← haddr0, hm16, sub_eq_add_neg]
    rw [← h0]; simp [len, Digit32Cell.usedLength]
  have hmem1_eq : ptr - 8 = CellReduction64.quotient.wordAddress heap 1 := by
    have hm8 : signExtend12 (BitVec.ofNat 12 4088) = -(8 : Word) := by decide
    rw [← haddr1, hm8, sub_eq_add_neg]
  have hsgnBit : s.getMem (CellReduction64.quotient.wordAddress heap 1) = 0#64 ∨
      s.getMem (CellReduction64.quotient.wordAddress heap 1) = 1#64 := by
    rw [← hmem1_eq]; exact hcell.1.signBit
  have hsgn_iff : Digit32Cell.sign s ptr = false ↔ s.getMem (CellReduction64.quotient.wordAddress heap 1) = 0#64 := by
    rw [← hmem1_eq]; unfold Digit32Cell.sign; simp
  have hws_len : ws.length = len := LimbMemory.readWords_length s ptr len
  have hread_ith : ∀ (cnt bo : Nat) (i : Nat) (hi : i < cnt),
      (s.readWords (ptr + BitVec.ofNat 64 (8 * bo)) cnt)[i]'(by rw [LimbMemory.readWords_length]; exact hi) =
        s.getMem (CellReduction64.quotient.wordAddress heap (bo + i + 2)) := by
    intro cnt; induction cnt with
    | zero => intro _ _ hi; omega
    | succ cnt ih =>
      intro bo i hi
      cases i with
      | zero =>
        simp only [MachineState.readWords, List.getElem_cons_zero]
        apply congrArg s.getMem; unfold ptr Cell.pointer Cell.wordAddress; rw [← BitVec.ofNat_add]; congr 1; omega
      | succ i' =>
        simp only [MachineState.readWords, List.getElem_cons_succ]
        have hnxt : ptr + BitVec.ofNat 64 (8 * bo) + 8 = ptr + BitVec.ofNat 64 (8 * (bo + 1)) := by
          rw [BitVec.add_assoc, show (8 : Word) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, show 8 * bo + 8 = 8 * (bo + 1) by omega]
        have hrec := ih (bo + 1) i' (by omega)
        simpa only [hnxt, show bo + 1 + i' + 2 = bo + (i' + 1) + 2 by omega] using hrec
  have hlimbs : ∀ i (hi : i < len), s.getMem (CellReduction64.quotient.wordAddress heap (i + 2)) =
      ws[i]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; exact hi) ∧
      (ws[i]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; exact hi)).toNat < 2 ^ 32 := by
    intro i hi
    have heq : ws[i]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; exact hi) = s.getMem (CellReduction64.quotient.wordAddress heap (i + 2)) := by
      have h0 := hread_ith len 0 i hi
      simpa only [ws, Digit32Cell.words, Nat.mul_zero, BitVec.add_zero, Nat.zero_add] using h0
    refine ⟨heq.symm, ?_⟩
    have hmem_w : ws[i]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; exact hi) ∈ ws := List.getElem_mem _
    exact hcell.1.digits _ hmem_w
  have hq_val : q = (if Digit32Cell.sign s ptr then -(Digit32.value ws : Int) else (Digit32.value ws : Int)) := by
    dsimp only [q, ptr, ws]; rw [← hcell.2]; unfold CellHeap64.value Digit32Cell.value Digit32Cell.signedValue; rfl
  have hq_zero : q = 0 ↔ len = 1 ∧ s.getMem (CellReduction64.quotient.wordAddress heap 2) = 0#64 := by
    constructor
    · intro hq0
      rw [hq_val] at hq0
      have hv0 : Digit32.value ws = 0 := by split_ifs at hq0 <;> omega
      rcases hcell.1.canonical with hcan | ⟨_, hlast⟩
      · have hcan' : ws = [0#64] := hcan
        have hl1 : len = 1 := by rw [← hws_len, hcan']; rfl
        have hd0 : ws[0]'(by dsimp only [ws, Digit32Cell.words]; rw [LimbMemory.readWords_length]; omega) = 0#64 := by simp [hcan']
        exact ⟨hl1, (hlimbs 0 (by omega)).1.trans hd0⟩
      · exfalso
        have hne_nil : ws ≠ [] := by intro h; rw [h] at hws_len; simp at hws_len; omega
        have hlow := Digit32CompareMath.nonzero_last_lower ws hne_nil hlast
        have hpos : 0 < Digit32.base ^ (ws.length - 1) := Nat.pow_pos (by decide)
        omega
    · rintro ⟨hl1, hd0⟩
      have hws1 : ws = [0#64] := by
        cases hws_eq : ws with
        | nil => rw [hws_eq] at hws_len; simp at hws_len; omega
        | cons w rest =>
          rw [hws_eq] at hws_len; simp at hws_len
          have hrnil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hw0 : w = 0#64 := by
            have := (hlimbs 0 (by omega)).1; rw [hd0] at this; simpa [hws_eq] using this.symm
          rw [hw0, hrnil]
      rw [hq_val, hws1]; simp [Digit32.value]
  exact ⟨hrw, haddr0, haddr1, haddr_d 0 (by decide), haddr_d 1 (by decide), haddr_d 2 (by decide), haddr_d 3 (by decide),
    hlen1, hlen64, hmem0, hsgnBit, hsgn_iff, hws_len, hlimbs, hq_zero, hq_val⟩

/-! ## Section 5B.0: Pure Functional Spec & Pure-ALU Slices of `fn_reduce_row_with_z` (`5426..6068`) -/

/-- Exact nearest-integer quotient computed by `fn_reduce_row_with_z`: `floor((2*activeNu[j] + D[j+1]) / (2*D[j+1]))`. -/
def rrzQuot (vals : Heap) (j : Nat) : Int :=
  (2 * vals (CellStaging64.activeNu j) + vals (CellReduction64.determinant (j + 1))).fdiv
    (2 * vals (CellReduction64.determinant (j + 1)))

/-- Pure functional effect of updating `activeBasis[c..n-1] -= q * basis[j, c]`. -/
def rrzUpdBasisFrom (vals : Heap) (j n c : Nat) (q : Int) : Heap :=
  fun cell => match cell with
    | ⟨.activeBasis, idx⟩ => if c ≤ idx ∧ idx < n then vals cell - q * vals (CellStaging64.basis j idx) else vals cell
    | _ => vals cell

/-- Pure functional effect of updating `activeNu[r..j-1] -= q * nu[j, r]`. -/
def rrzUpdNuFrom (vals : Heap) (j r : Nat) (q : Int) : Heap :=
  fun cell => match cell with
    | ⟨.activeNu, idx⟩ => if r ≤ idx ∧ idx < j then vals cell - q * vals (CellStaging64.nu j idx) else vals cell
    | _ => vals cell

/-- Pure functional effect of ONE iteration `j` of `rrz_j_loop` on `(activeBasis, activeNu)` (ignoring `wide`/`quotient`). -/
def rrzStepHeap (vals : Heap) (j n : Nat) : Heap :=
  let q := rrzQuot vals j
  if q = 0 then vals
  else
    let v1 := rrzUpdBasisFrom vals j n 0 q
    let v2 := rrzUpdNuFrom v1 j 0 q
    CellHeap64.assign v2 (CellStaging64.activeNu j) (v2 (CellStaging64.activeNu j) - q * v2 (CellReduction64.determinant (j + 1)))

/-- Pure functional effect of `rrz_j_loop` for `j = count - 1` down to `0` on `(activeBasis, activeNu)` and `z : Nat → Int`. -/
def rrzLoopState (n pos g_val : Nat) : Nat → Heap × (Nat → Int) → Heap × (Nat → Int)
  | 0, st => st
  | j + 1, (vals, z) =>
    let q := rrzQuot vals j
    let z' : Nat → Int :=
      if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
    rrzLoopState n pos g_val j (rrzStepHeap vals j n, z')

/-- Exact safety invariants required across `j = count - 1 .. 0` of `rrz_j_loop`. -/
def RrzLoopSafe (n pos g_val : Nat) : Nat → Heap → (Nat → Int) → Prop
  | 0, _, _ => True
  | j + 1, vals, z =>
    let q := rrzQuot vals j
    let z' : Nat → Int :=
      if q ≠ 0 ∧ g_val ≠ 0 ∧ pos ≤ j then Function.update z (j - pos) (z (j - pos) + (g_val : Int) * q) else z
    0 < vals (CellReduction64.determinant (j + 1)) ∧
    |vals (CellStaging64.activeNu j)| < (2 : Int) ^ (32 * 52737) ∧
    |vals (CellReduction64.determinant (j + 1))| < (2 : Int) ^ (32 * 35137) ∧
    |q| < (2 : Int) ^ (32 * 64) ∧
    (q ≠ 0 →
      (g_val ≠ 0 → pos ≤ j →
        j - pos < 192 ∧ |q| < 2 ^ 126 ∧ |q * (g_val : Int)| < 2 ^ 127 ∧
        |z (j - pos) + (g_val : Int) * q| < 2 ^ 127) ∧
      (∀ c < n, |vals (CellStaging64.activeBasis c)| < (2 : Int) ^ (32 * 17618) ∧
        |vals (CellStaging64.basis j c)| < (2 : Int) ^ (32 * 19) ∧
        |vals (CellStaging64.activeBasis c) - q * vals (CellStaging64.basis j c)| < (2 : Int) ^ (32 * 17618)) ∧
      (∀ r < j, |vals (CellStaging64.activeNu r)| < (2 : Int) ^ (32 * 52737) ∧
        |vals (CellStaging64.nu j r)| < (2 : Int) ^ (32 * 35137) ∧
        |vals (CellStaging64.activeNu r) - q * vals (CellStaging64.nu j r)| < (2 : Int) ^ (32 * 52737)) ∧
      |vals (CellStaging64.activeNu j) - q * vals (CellReduction64.determinant (j + 1))| < (2 : Int) ^ (32 * 52737)) ∧
    RrzLoopSafe n pos g_val j (rrzStepHeap vals j n) z'

/-- Two heaps agree on all non-scratch cells (`basis`, `nu`, `determinant`, `activeBasis`, `activeNu`). -/
def RrzHeapEq (h1 h2 : Heap) : Prop :=
  ∀ c : Cell, c.kind ≠ .wide → c.kind ≠ .quotient → h1 c = h2 c

theorem rrzQuot_congr {h1 h2 : Heap} (heq : RrzHeapEq h1 h2) (j : Nat) :
    rrzQuot h1 j = rrzQuot h2 j := by
  unfold rrzQuot
  rw [heq (CellStaging64.activeNu j) (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu]),
    heq (CellReduction64.determinant (j + 1)) (by simp [CellReduction64.determinant]) (by simp [CellReduction64.determinant])]

theorem rrzStepHeap_congr {h1 h2 : Heap} (heq : RrzHeapEq h1 h2) (j n : Nat) :
    RrzHeapEq (rrzStepHeap h1 j n) (rrzStepHeap h2 j n) := by
  intro c hw hq
  unfold rrzStepHeap
  rw [rrzQuot_congr heq j]
  split_ifs
  · exact heq c hw hq
  · dsimp only; unfold CellHeap64.assign
    split_ifs
    · simp only [rrzUpdNuFrom, rrzUpdBasisFrom, CellStaging64.activeNu, CellReduction64.determinant,
        lt_irrefl, and_false, ↓reduceIte]
      rw [heq ⟨.activeNu, j⟩ (by simp) (by simp),
        heq ⟨.determinant, j + 1⟩ (by simp) (by simp)]
    · unfold rrzUpdNuFrom rrzUpdBasisFrom
      cases c with
      | mk k idx =>
        cases k <;> simp only []
        · exact heq _ hw hq
        · exact heq _ hw hq
        · exact heq _ hw hq
        · exact heq _ hw hq
        · split_ifs
          · rw [heq ⟨.activeBasis, idx⟩ hw hq, heq (CellStaging64.basis j idx) (by simp [CellStaging64.basis]) (by simp [CellStaging64.basis])]
          · exact heq _ hw hq
        · split_ifs
          · simp only [CellStaging64.nu]
            rw [heq ⟨.activeNu, idx⟩ hw hq, heq ⟨.nu, 1024 * j + idx⟩ (by simp) (by simp)]
          · exact heq _ hw hq
        · exact absurd rfl hw
        · exact absurd rfl hq
        · exact heq _ hw hq
        · exact heq _ hw hq

theorem rrzLoopState_congr {n pos g_val cnt : Nat} {h1 h2 : Heap} {z : Nat → Int}
    (heq : RrzHeapEq h1 h2) :
    RrzHeapEq (rrzLoopState n pos g_val cnt (h1, z)).1 (rrzLoopState n pos g_val cnt (h2, z)).1 ∧
    (rrzLoopState n pos g_val cnt (h1, z)).2 = (rrzLoopState n pos g_val cnt (h2, z)).2 := by
  induction cnt generalizing h1 h2 z with
  | zero => exact ⟨heq, rfl⟩
  | succ j ih =>
    simp only [rrzLoopState, rrzQuot_congr heq j]
    exact ih (rrzStepHeap_congr heq j n)

theorem rrzLoopSafe_congr {n pos g_val cnt : Nat} {h1 h2 : Heap} {z : Nat → Int}
    (heq : RrzHeapEq h1 h2) (hs : RrzLoopSafe n pos g_val cnt h1 z) :
    RrzLoopSafe n pos g_val cnt h2 z := by
  induction cnt generalizing h1 h2 z with
  | zero => trivial
  | succ j ih =>
    simp only [RrzLoopSafe] at hs ⊢
    rw [← rrzQuot_congr heq j]
    rw [← heq (CellReduction64.determinant (j + 1)) (by simp [CellReduction64.determinant]) (by simp [CellReduction64.determinant]),
      ← heq (CellStaging64.activeNu j) (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu])]
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1, ?_, ih (rrzStepHeap_congr heq j n) hs.2.2.2.2.2⟩
    intro hne
    have hq := hs.2.2.2.2.1 hne
    refine ⟨hq.1, fun c hc => ?_, fun r hr => ?_, hq.2.2.2⟩
    · rw [← heq (CellStaging64.activeBasis c) (by simp [CellStaging64.activeBasis]) (by simp [CellStaging64.activeBasis]),
        ← heq (CellStaging64.basis j c) (by simp [CellStaging64.basis]) (by simp [CellStaging64.basis])]
      exact hq.2.1 c hc
    · rw [← heq (CellStaging64.activeNu r) (by simp [CellStaging64.activeNu]) (by simp [CellStaging64.activeNu]),
        ← heq (CellStaging64.nu j r) (by simp [CellStaging64.nu]) (by simp [CellStaging64.nu])]
      exact hq.2.2.1 r hr

theorem rrzLoopState_congr_z {n pos g_val cnt : Nat} {h : Heap} {z1 z2 : Nat → Int}
    (hz : ∀ idx < 192, z1 idx = z2 idx) :
    (rrzLoopState n pos g_val cnt (h, z1)).1 = (rrzLoopState n pos g_val cnt (h, z2)).1 ∧
    (∀ idx < 192, (rrzLoopState n pos g_val cnt (h, z1)).2 idx = (rrzLoopState n pos g_val cnt (h, z2)).2 idx) := by
  induction cnt generalizing h z1 z2 with
  | zero => exact ⟨rfl, hz⟩
  | succ m' ihm =>
    simp only [rrzLoopState]
    apply ihm; intro idx hidx; split_ifs
    · by_cases hi : idx = m' - pos
      · rw [hi, Function.update_self, Function.update_self, hz (m' - pos) (by omega)]
      · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hz idx hidx
    · exact hz idx hidx

theorem rrzLoopSafe_congr_z {n pos g_val cnt : Nat} {h : Heap} {z1 z2 : Nat → Int}
    (hz : ∀ idx < 192, z1 idx = z2 idx) (hs1 : RrzLoopSafe n pos g_val cnt h z1) :
    RrzLoopSafe n pos g_val cnt h z2 := by
  induction cnt generalizing h z1 z2 with
  | zero => trivial
  | succ m' ihm =>
    simp only [RrzLoopSafe] at hs1 ⊢
    refine ⟨hs1.1, hs1.2.1, hs1.2.2.1, hs1.2.2.2.1, fun hne => ?_, ?_⟩
    · have hq1 := hs1.2.2.2.2.1 hne
      refine ⟨fun hg hle => ?_, hq1.2.1, hq1.2.2.1, hq1.2.2.2⟩
      obtain ⟨h1, h2, h3, h4⟩ := hq1.1 hg hle
      rw [← hz (m' - pos) h1]; exact ⟨h1, h2, h3, h4⟩
    · apply ihm _ hs1.2.2.2.2.2
      intro idx hidx; split_ifs
      · by_cases hi : idx = m' - pos
        · rw [hi, Function.update_self, Function.update_self, hz (m' - pos) (by omega)]
        · rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact hz idx hidx
      · exact hz idx hidx

/-! ### Fast O(1) 2-level code-lookup table for `blkEuclid128[801..1010]` -/

private def euB1Blk0 : Nat → Instr
  | 0 => .LUI .x2 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x2 .x28 .x2
  | 3 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 4 => .LD .x3 .x28 (BitVec.ofNat 12 48)
  | 5 => .BGE .x2 .x3 (BitVec.ofNat 13 128)
  | 6 => .LUI .x4 (BitVec.ofNat 20 152)
  | 7 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 8 => .ADD .x4 .x28 .x4
  | 9 => .LD .x4 .x4 (BitVec.ofNat 12 64)
  | 10 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 11 => .ADD .x4 .x4 .x2
  | 12 => .ADDI .x5 .x0 (BitVec.ofNat 12 168)
  | 13 => .MUL .x4 .x4 .x5
  | 14 => .LUI .x6 (BitVec.ofNat 20 105600)
  | 15 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk1 : Nat → Instr
  | 0 => .ADD .x18 .x29 .x6
  | 1 => .ADD .x18 .x18 .x4
  | 2 => .LUI .x5 (BitVec.ofNat 20 34)
  | 3 => .ADDI .x5 .x5 (BitVec.ofNat 12 1696)
  | 4 => .MUL .x4 .x2 .x5
  | 5 => .LUI .x6 (BitVec.ofNat 20 17642)
  | 6 => .ADDI .x6 .x6 (BitVec.ofNat 12 2048)
  | 7 => .SLLI .x6 .x6 (BitVec.ofNat 6 12)
  | 8 => .ADD .x20 .x29 .x6
  | 9 => .ADD .x20 .x20 .x4
  | 10 => .JAL .x1 (BitVec.ofNat 21 2087464)
  | 11 => .LUI .x2 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x2 .x28 .x2
  | 14 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 15 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk2 : Nat → Instr
  | 0 => .LUI .x31 (BitVec.ofNat 20 152)
  | 1 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 2 => .ADD .x31 .x28 .x31
  | 3 => .SD .x31 .x2 (BitVec.ofNat 12 96)
  | 4 => .JAL .x0 (BitVec.ofNat 21 2097008)
  | 5 => .LUI .x31 (BitVec.ofNat 20 152)
  | 6 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 7 => .ADD .x31 .x28 .x31
  | 8 => .SD .x31 .x0 (BitVec.ofNat 12 96)
  | 9 => .LUI .x2 (BitVec.ofNat 20 152)
  | 10 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 11 => .ADD .x2 .x28 .x2
  | 12 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 13 => .LUI .x3 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x3 .x3 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x3 .x28 .x3
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk3 : Nat → Instr
  | 0 => .LD .x3 .x3 (BitVec.ofNat 12 72)
  | 1 => .BGE .x2 .x3 (BitVec.ofNat 13 132)
  | 2 => .LUI .x4 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x4 .x4 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x4 .x28 .x4
  | 5 => .LD .x4 .x4 (BitVec.ofNat 12 64)
  | 6 => .SLLI .x4 .x4 (BitVec.ofNat 6 10)
  | 7 => .ADD .x4 .x4 .x2
  | 8 => .LUI .x5 (BitVec.ofNat 20 69)
  | 9 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 10 => .MUL .x4 .x4 .x5
  | 11 => .LUI .x6 (BitVec.ofNat 20 148608)
  | 12 => .ADDI .x6 .x6 (BitVec.ofNat 12 672)
  | 13 => .ADD .x18 .x29 .x6
  | 14 => .ADD .x18 .x18 .x4
  | 15 => .LUI .x5 (BitVec.ofNat 20 103)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk4 : Nat → Instr
  | 0 => .ADDI .x5 .x5 (BitVec.ofNat 12 24)
  | 1 => .MUL .x4 .x2 .x5
  | 2 => .LUI .x6 (BitVec.ofNat 20 17650)
  | 3 => .ADDI .x6 .x6 (BitVec.ofNat 12 512)
  | 4 => .SLLI .x6 .x6 (BitVec.ofNat 6 12)
  | 5 => .ADD .x20 .x29 .x6
  | 6 => .ADD .x20 .x20 .x4
  | 7 => .JAL .x1 (BitVec.ofNat 21 2087284)
  | 8 => .LUI .x2 (BitVec.ofNat 20 152)
  | 9 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 10 => .ADD .x2 .x28 .x2
  | 11 => .LD .x2 .x2 (BitVec.ofNat 12 96)
  | 12 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 13 => .LUI .x31 (BitVec.ofNat 20 152)
  | 14 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 15 => .ADD .x31 .x28 .x31
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk5 : Nat → Instr
  | 0 => .SD .x31 .x2 (BitVec.ofNat 12 96)
  | 1 => .JAL .x0 (BitVec.ofNat 21 2096992)
  | 2 => .LUI .x2 (BitVec.ofNat 20 152)
  | 3 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 4 => .ADD .x2 .x28 .x2
  | 5 => .LD .x2 .x2 (BitVec.ofNat 12 72)
  | 6 => .ADDI .x2 .x2 (BitVec.ofNat 12 4095)
  | 7 => .LUI .x31 (BitVec.ofNat 20 152)
  | 8 => .ADDI .x31 .x31 (BitVec.ofNat 12 2232)
  | 9 => .ADD .x31 .x28 .x31
  | 10 => .SD .x31 .x2 (BitVec.ofNat 12 88)
  | 11 => .LUI .x2 (BitVec.ofNat 20 152)
  | 12 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 13 => .ADD .x2 .x28 .x2
  | 14 => .LD .x2 .x2 (BitVec.ofNat 12 88)
  | 15 => .BLT .x2 .x0 (BitVec.ofNat 13 1740)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk6 : Nat → Instr
  | 0 => .LUI .x5 (BitVec.ofNat 20 103)
  | 1 => .ADDI .x5 .x5 (BitVec.ofNat 12 24)
  | 2 => .MUL .x4 .x2 .x5
  | 3 => .LUI .x6 (BitVec.ofNat 20 17650)
  | 4 => .ADDI .x6 .x6 (BitVec.ofNat 12 512)
  | 5 => .SLLI .x6 .x6 (BitVec.ofNat 6 12)
  | 6 => .ADD .x18 .x29 .x6
  | 7 => .ADD .x18 .x18 .x4
  | 8 => .ADDI .x19 .x18 (BitVec.ofNat 12 0)
  | 9 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 10 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 11 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 12 => .ADD .x20 .x29 .x7
  | 13 => .JAL .x1 (BitVec.ofNat 21 2087400)
  | 14 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 15 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk7 : Nat → Instr
  | 0 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 1 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 2 => .ADD .x28 .x29 .x28
  | 3 => .LUI .x2 (BitVec.ofNat 20 152)
  | 4 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 5 => .ADD .x2 .x28 .x2
  | 6 => .LD .x2 .x2 (BitVec.ofNat 12 88)
  | 7 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 8 => .LUI .x5 (BitVec.ofNat 20 69)
  | 9 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 10 => .MUL .x4 .x2 .x5
  | 11 => .LUI .x6 (BitVec.ofNat 20 17606)
  | 12 => .ADDI .x6 .x6 (BitVec.ofNat 12 3328)
  | 13 => .SLLI .x6 .x6 (BitVec.ofNat 6 12)
  | 14 => .ADD .x19 .x29 .x6
  | 15 => .ADD .x19 .x19 .x4
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk8 : Nat → Instr
  | 0 => .LUI .x7 (BitVec.ofNat 20 17676)
  | 1 => .ADDI .x7 .x7 (BitVec.ofNat 12 3712)
  | 2 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 3 => .ADD .x18 .x29 .x7
  | 4 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 5 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 6 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 7 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 8 => .ADD .x20 .x29 .x7
  | 9 => .JAL .x1 (BitVec.ofNat 21 2087288)
  | 10 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 11 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 12 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 13 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 14 => .ADD .x28 .x29 .x28
  | 15 => .LUI .x2 (BitVec.ofNat 20 152)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk9 : Nat → Instr
  | 0 => .ADDI .x2 .x2 (BitVec.ofNat 12 2232)
  | 1 => .ADD .x2 .x28 .x2
  | 2 => .LD .x2 .x2 (BitVec.ofNat 12 88)
  | 3 => .ADDI .x2 .x2 (BitVec.ofNat 12 1)
  | 4 => .LUI .x5 (BitVec.ofNat 20 69)
  | 5 => .ADDI .x5 .x5 (BitVec.ofNat 12 2584)
  | 6 => .MUL .x4 .x2 .x5
  | 7 => .LUI .x6 (BitVec.ofNat 20 17606)
  | 8 => .ADDI .x6 .x6 (BitVec.ofNat 12 3328)
  | 9 => .SLLI .x6 .x6 (BitVec.ofNat 6 12)
  | 10 => .ADD .x18 .x29 .x6
  | 11 => .ADD .x18 .x18 .x4
  | 12 => .ADDI .x19 .x18 (BitVec.ofNat 12 0)
  | 13 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 15 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk10 : Nat → Instr
  | 0 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 1 => .ADD .x20 .x29 .x7
  | 2 => .JAL .x1 (BitVec.ofNat 21 2087188)
  | 3 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 4 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 5 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 6 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 7 => .ADD .x28 .x29 .x28
  | 8 => .LUI .x7 (BitVec.ofNat 20 17685)
  | 9 => .ADDI .x7 .x7 (BitVec.ofNat 12 2048)
  | 10 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 11 => .ADDI .x7 .x7 (BitVec.ofNat 12 16)
  | 12 => .ADD .x18 .x29 .x7
  | 13 => .LUI .x7 (BitVec.ofNat 20 17693)
  | 14 => .ADDI .x7 .x7 (BitVec.ofNat 12 384)
  | 15 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk11 : Nat → Instr
  | 0 => .ADDI .x7 .x7 (BitVec.ofNat 12 32)
  | 1 => .ADD .x19 .x29 .x7
  | 2 => .LUI .x7 (BitVec.ofNat 20 17702)
  | 3 => .ADDI .x7 .x7 (BitVec.ofNat 12 2816)
  | 4 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 5 => .ADDI .x7 .x7 (BitVec.ofNat 12 48)
  | 6 => .ADD .x20 .x29 .x7
  | 7 => .ADDI .x17 .x29 (BitVec.ofNat 12 512)
  | 8 => .JAL .x1 (BitVec.ofNat 21 2087588)
  | 9 => .LUI .x7 (BitVec.ofNat 20 17702)
  | 10 => .ADDI .x7 .x7 (BitVec.ofNat 12 2816)
  | 11 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 12 => .ADDI .x7 .x7 (BitVec.ofNat 12 48)
  | 13 => .ADD .x18 .x29 .x7
  | 14 => .LUI .x7 (BitVec.ofNat 20 17710)
  | 15 => .ADDI .x7 .x7 (BitVec.ofNat 12 1280)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk12 : Nat → Instr
  | 0 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 1 => .ADD .x20 .x29 .x7
  | 2 => .JAL .x1 (BitVec.ofNat 21 2086792)
  | 3 => .LUI .x28 (BitVec.ofNat 20 17710)
  | 4 => .ADDI .x28 .x28 (BitVec.ofNat 12 1920)
  | 5 => .SLLI .x28 .x28 (BitVec.ofNat 6 12)
  | 6 => .ADDI .x28 .x28 (BitVec.ofNat 12 80)
  | 7 => .ADD .x28 .x29 .x28
  | 8 => .LUI .x7 (BitVec.ofNat 20 17710)
  | 9 => .ADDI .x7 .x7 (BitVec.ofNat 12 1280)
  | 10 => .SLLI .x7 .x7 (BitVec.ofNat 6 12)
  | 11 => .ADD .x7 .x29 .x7
  | 12 => .LD .x3 .x7 (BitVec.ofNat 12 4080)
  | 13 => .BEQ .x3 .x0 (BitVec.ofNat 13 1260)
  | 14 => .ADDI .x4 .x3 (BitVec.ofNat 12 4095)
  | 15 => .LD .x5 .x7 (BitVec.ofNat 12 0)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Blk13 : Nat → Instr
  | 0 => .OR .x4 .x4 .x5
  | 1 => .BEQ .x4 .x0 (BitVec.ofNat 13 1244)
  | _ => .ADDI .x0 .x0 0#12

private def euB1Instr (k : Nat) : Instr :=
  match k / 16 with
  | 0 => euB1Blk0 (k % 16)
  | 1 => euB1Blk1 (k % 16)
  | 2 => euB1Blk2 (k % 16)
  | 3 => euB1Blk3 (k % 16)
  | 4 => euB1Blk4 (k % 16)
  | 5 => euB1Blk5 (k % 16)
  | 6 => euB1Blk6 (k % 16)
  | 7 => euB1Blk7 (k % 16)
  | 8 => euB1Blk8 (k % 16)
  | 9 => euB1Blk9 (k % 16)
  | 10 => euB1Blk10 (k % 16)
  | 11 => euB1Blk11 (k % 16)
  | 12 => euB1Blk12 (k % 16)
  | 13 => euB1Blk13 (k % 16)
  | _ => .ADDI .x0 .x0 0#12

private theorem euB1_blkLen : blkEuclid128.length = 1587 := rfl

private theorem euB1_slice_eq :
    (blkEuclid128.drop 801).take 210 = List.ofFn (fun i : Fin 210 => euB1Instr i.1) := rfl

private theorem euB1_code_at (cfg : W6Config) (idx k : Nat) (hidx : idx = 5448 + k)
    (hk : k < 210) (op : Instr) (hop : euB1Instr k = op) :
    ((w6Image cfg).code[idx]?).bind decodeInstruction = some (.base op) := by
  have hk2 : 801 + k < blkEuclid128.length := by rw [euB1_blkLen]; omega
  refine w6_code_euclid128_at cfg idx (801 + k) (by omega) hk2 op ?_
  have hdrop := congrArg (fun l => l[k]?) euB1_slice_eq
  rw [List.getElem?_take_of_lt hk, List.getElem?_drop, List.getElem?_eq_getElem hk2,
      List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hk), List.getElem_ofFn] at hdrop
  exact (Option.some.inj hdrop).trans hop

private theorem euB1_code_slice (cfg : W6Config) (k len : Nat) (hlen : k + len ≤ 210)
    (ops : List Instr) (hops : List.ofFn (fun i : Fin len => euB1Instr (k + i.1)) = ops) :
    ∀ j (hj : j < ops.length),
      ((w6Image cfg).code[(5448 + k) + j]?).bind decodeInstruction = some (.base ops[j]) := by
  intro j hj
  subst hops
  have hj' : j < len := by simpa only [List.length_ofFn] using hj
  simpa only [List.getElem_ofFn] using
    euB1_code_at cfg ((5448 + k) + j) (k + j) (by omega) (by omega) (euB1Instr (k + j)) rfl

/-- Pure-ALU slices for `rrz_sb_loop`, `rrz_sn_loop`, and `rrz_quot`. -/
private def rrz_sb_ptrs : List Instr := [.SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .ADDI .x5 .x0 (BitVec.ofNat 12 168), .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 105600), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .LUI .x5 (BitVec.ofNat 20 34), .ADDI .x5 .x5 (BitVec.ofNat 12 1696), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17642), .ADDI .x6 .x6 (BitVec.ofNat 12 2048), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem rrz_sb_ptrs_eq : List.ofFn (fun i : Fin 16 => euB1Instr (10 + i.1)) = rrz_sb_ptrs := rfl
private def rrz_sn_ptrs : List Instr := [.SLLI .x4 .x4 (BitVec.ofNat 6 10), .ADD .x4 .x4 .x2, .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x4 .x5, .LUI .x6 (BitVec.ofNat 20 148608), .ADDI .x6 .x6 (BitVec.ofNat 12 672), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x6, .ADD .x20 .x20 .x4]
private theorem rrz_sn_ptrs_eq : List.ofFn (fun i : Fin 17 => euB1Instr (54 + i.1)) = rrz_sn_ptrs := rfl
private def rrz_q_p0 : List Instr := [.LUI .x5 (BitVec.ofNat 20 103), .ADDI .x5 .x5 (BitVec.ofNat 12 24), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17650), .ADDI .x6 .x6 (BitVec.ofNat 12 512), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .ADDI .x19 .x18 (BitVec.ofNat 12 0), .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x7]
private theorem rrz_q_p0_eq : List.ofFn (fun i : Fin 13 => euB1Instr (96 + i.1)) = rrz_q_p0 := rfl
private def rrz_q_p1 : List Instr := [.ADDI .x2 .x2 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17606), .ADDI .x6 .x6 (BitVec.ofNat 12 3328), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x19 .x29 .x6, .ADD .x19 .x19 .x4, .LUI .x7 (BitVec.ofNat 20 17676), .ADDI .x7 .x7 (BitVec.ofNat 12 3712), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x20 .x29 .x7]
private theorem rrz_q_p1_eq : List.ofFn (fun i : Fin 18 => euB1Instr (119 + i.1)) = rrz_q_p1 := rfl
private def rrz_q_p2 : List Instr := [.ADDI .x2 .x2 (BitVec.ofNat 12 1), .LUI .x5 (BitVec.ofNat 20 69), .ADDI .x5 .x5 (BitVec.ofNat 12 2584), .MUL .x4 .x2 .x5, .LUI .x6 (BitVec.ofNat 20 17606), .ADDI .x6 .x6 (BitVec.ofNat 12 3328), .SLLI .x6 .x6 (BitVec.ofNat 6 12), .ADD .x18 .x29 .x6, .ADD .x18 .x18 .x4, .ADDI .x19 .x18 (BitVec.ofNat 12 0), .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x20 .x29 .x7]
private theorem rrz_q_p2_eq : List.ofFn (fun i : Fin 15 => euB1Instr (147 + i.1)) = rrz_q_p2 := rfl
private def rrz_q_p3 : List Instr := [.LUI .x7 (BitVec.ofNat 20 17685), .ADDI .x7 .x7 (BitVec.ofNat 12 2048), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 16), .ADD .x18 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17693), .ADDI .x7 .x7 (BitVec.ofNat 12 384), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 32), .ADD .x19 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17702), .ADDI .x7 .x7 (BitVec.ofNat 12 2816), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 48), .ADD .x20 .x29 .x7, .ADDI .x17 .x29 (BitVec.ofNat 12 512)]
private theorem rrz_q_p3_eq : List.ofFn (fun i : Fin 16 => euB1Instr (168 + i.1)) = rrz_q_p3 := rfl
private def rrz_q_p4 : List Instr := [.LUI .x7 (BitVec.ofNat 20 17702), .ADDI .x7 .x7 (BitVec.ofNat 12 2816), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADDI .x7 .x7 (BitVec.ofNat 12 48), .ADD .x18 .x29 .x7, .LUI .x7 (BitVec.ofNat 20 17710), .ADDI .x7 .x7 (BitVec.ofNat 12 1280), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x20 .x29 .x7]
private theorem rrz_q_p4_eq : List.ofFn (fun i : Fin 9 => euB1Instr (185 + i.1)) = rrz_q_p4 := rfl
private def rrz_q_ptr : List Instr := [.LUI .x7 (BitVec.ofNat 20 17710), .ADDI .x7 .x7 (BitVec.ofNat 12 1280), .SLLI .x7 .x7 (BitVec.ofNat 6 12), .ADD .x7 .x29 .x7]
private theorem rrz_q_ptr_eq : List.ofFn (fun i : Fin 4 => euB1Instr (200 + i.1)) = rrz_q_ptr := rfl


theorem rrz_slt_small {a b : Nat} (ha : a < 2 ^ 63) (hb : b < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.slt_iff_toInt_lt, decide_eq_true_iff, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    ite_eq_left_iff.mpr (fun h => absurd (by omega) h), ite_eq_left_iff.mpr (fun h => absurd (by omega) h)]
  exact Nat.cast_lt

theorem rrz_add1_bv {x : Nat} (_hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofNat 12 1) = BitVec.ofNat 64 (x + 1) := by
  rw [signExtend12_ofNat_small (by decide), ← BitVec.ofNat_add]

theorem rrz_sub1_bv {x : Nat} (hx : x < 2 ^ 63) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofInt 64 ((x : Int) - 1) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_add, BitVec.toInt_ofInt, show (signExtend12 (BitVec.ofNat 12 4095)).toInt = -1 by decide,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ite_eq_left_iff.mpr (fun h => absurd (by omega) h),
    Int.bmod_eq_of_le_mul_two (by omega) (by omega), Int.bmod_eq_of_le_mul_two (by omega) (by omega)]
  omega

/-! ## Section 5B.1: Stage Loops (`rrz_sb_loop` `5448..5485`, `rrz_sn_loop` `5489..5530`) -/

/-- `rrz_sb_loop` (`5448 → 5485`): copies `basis[row, c..n-1] → activeBasis[c..n-1]`. -/
theorem rrz_sb_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (row n c : Nat) (hrow : row < n) (hn : n ≤ 1024) (hc : c ≤ n)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5448)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hctrlN : s.getMem (w6CtrlAddr (w6Heap cfg p k a b) CTRL_N) = BitVec.ofNat 64 n)
    (hRow : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_ROW) = BitVec.ofNat 64 row)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 c) :
    let heap := w6Heap cfg p k a b
    let vals' : Heap := fun cell => match cell with
      | ⟨.activeBasis, idx⟩ => if c ≤ idx ∧ idx < n then vals (CellStaging64.basis row idx) else vals cell
      | _ => vals cell
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5485 ∧
      Realizes t heap vals' ∧
      ControlFrame s t heap ∧
      (∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → t.getReg r = s.getReg r) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 200 * (n - c) + 6 ∧ cy ≤ 200 * (n - c) + 6 := by
  intro heap vals'
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  generalize hrem : n - c = rem
  induction rem generalizing c s vals with
  | zero =>
    have hcn : c = n := by omega
    have cK := w6_eu_ld_es hs hkp hp 5448 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5448 0 rfl (by decide) _ rfl) (euB1_code_at cfg 5449 1 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5450 2 rfl (by decide) _ rfl) (euB1_code_at cfg 5451 3 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 c) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5452)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (euB1_code_at cfg 5452 4 rfl (by decide) _ rfl) u1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hctrlN)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 5453)
    have cBr := w6_step_bge_ge (regions := regs) (target := 5485) (by decide) .x2 .x3 _
      (euB1_code_at cfg 5453 5 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by decide)
    have hveq : vals' = vals := by
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [vals']; split_ifs <;> omega
    refine ⟨u2.setPC (pcAt 5485), 6, 6, (cK.trans cN).trans cBr, rfl,
      by rw [hveq]; exact realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]),
      fun slot _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun r hr => by rcases hr with rfl|rfl|rfl <;> simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hclt : c < n := by omega
    have cK := w6_eu_ld_es hs hkp hp 5448 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5448 0 rfl (by decide) _ rfl) (euB1_code_at cfg 5449 1 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5450 2 rfl (by decide) _ rfl) (euB1_code_at cfg 5451 3 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 c) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5452)
    have cN := w6_step_ld (regions := regs) (by decide) .x3 .x28 _
      (euB1_code_at cfg 5452 4 rfl (by decide) _ rfl) u1 rfl
      (addr := w6CtrlAddr heap CTRL_N) (val := BitVec.ofNat 64 n)
      (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]; exact w6_ctrl_addr_eq heap CTRL_N (by decide))
      (hs.w6_rw hkp hp (off := CTRL_N * 8) (by decide) (by decide)) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hctrlN)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 n)).setPC (pcAt 5453)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (euB1_code_at cfg 5453 5 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hclt)
    have cR := w6_eu_ld_es hs hkp hp 5454 ES_ROW .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5454 6 rfl (by decide) _ rfl) (euB1_code_at cfg 5455 7 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5456 8 rfl (by decide) _ rfl) (euB1_code_at cfg 5457 9 rfl (by decide) _ rfl)
      (u2.setPC (pcAt 5454)) rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 row) (by simp only [u2, u1, getMem_setPC, getMem_setReg]; exact hRow)
    let u3 := ((u2.setPC (pcAt 5454)).setReg .x4 (BitVec.ofNat 64 row)).setPC (pcAt 5458)
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5458)
      rrz_sb_ptrs (by decide) (euB1_code_slice cfg 10 16 (by decide) _ rrz_sb_ptrs_eq) (by decide) u3 rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3 rrz_sb_ptrs).setPC (pcAt 5474) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3 rrz_sb_ptrs).setPC (pcAt 5474)) _ _ at cPtr; rw [← hu4_def] at cPtr
    have hu3_mem : u3.mem = s.mem := by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq]
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList, hu3_mem]
    have hu3_2 : u3.getReg .x2 = BitVec.ofNat 64 c := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_4 : u3.getReg .x4 = BitVec.ofNat 64 row := by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
    have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu4_18 : u4.getReg .x18 = (CellStaging64.basis row c).pointer heap := by
      rw [hu4_def]; simp only [rrz_sb_ptrs, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        getReg_x0, BitVec.zero_add, reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 168 < 2048), basis_base_const, hu3_29, hu3_4, hu3_2]
      rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl]; exact eu_ptr_basis_bv heap row c (by omega) (by omega)
    have hu4_20 : u4.getReg .x20 = (CellStaging64.activeBasis c).pointer heap := by
      rw [hu4_def]; simp only [rrz_sb_ptrs, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_basis_stride_const, act_basis_base_const, hu3_29, hu3_2]
      exact eu_ptr_act_basis_bv heap c
    have hu4_keep : ∀ r, r = .x28 ∨ r = .x29 ∨ r = .x30 → u4.getReg r = u3.getReg r := fun r hr => by
      rw [hu4_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ r (by rcases hr with rfl|rfl|rfl <;> decide)
    have hb_pl : (CellStaging64.basis row c).placed := by change 1024 * row + c < 1024 * 1024; omega
    have ha_pl : (CellStaging64.activeBasis c).placed := by change c < 1024; omega
    have hu4_real : Realizes u4 heap vals := realizes_of_memory hreal hu4_mem
    have hlen_le : Digit32Cell.usedLength u4 ((CellStaging64.basis row c).pointer heap) ≤ 19 := (hu4_real _ hb_pl).1.fits
    obtain ⟨u5, stCp, cyCp, cCp, hu5_pc, hu5_real, hu5_ctrl, hu5_reg, hu5_fr, hstCp, hcyCp⟩ :=
      w6_eu_copy hs hkp hp 5474 (BitVec.ofNat 21 2087464) u4 vals (CellStaging64.basis row c) (CellStaging64.activeBasis c)
        (by decide) (euB1_code_at cfg 5474 26 rfl (by decide) _ rfl) (by rw [hu4_def, pc_setPC]) (by decide)
        hu4_real hb_pl ha_pl hu4_18 hu4_20 (le_trans hlen_le (by change 19 ≤ 17618; decide))
    have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu5_reg .x28 (Or.inl rfl)).trans ((hu4_keep .x28 (Or.inl rfl)).trans hu3_28)
    have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := (hu5_reg .x29 (Or.inr (Or.inl rfl))).trans ((hu4_keep .x29 (Or.inr (Or.inl rfl))).trans hu3_29)
    have hu5_30 : u5.getReg .x30 = s.getReg .x30 := (hu5_reg .x30 (Or.inr (Or.inr rfl))).trans ((hu4_keep .x30 (Or.inr (Or.inr rfl))).trans hu3_30)
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu4_mem _)
    have cK2 := w6_eu_ld_es hs hkp hp 5475 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5475 27 rfl (by decide) _ rfl) (euB1_code_at cfg 5476 28 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5477 29 rfl (by decide) _ rfl) (euB1_code_at cfg 5478 30 rfl (by decide) _ rfl)
      u5 hu5_pc hu5_28 (BitVec.ofNat 64 c) ((hu5_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u6 := (u5.setReg .x2 (BitVec.ofNat 64 c)).setPC (pcAt 5479)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (euB1_code_at cfg 5479 31 rfl (by decide) _ rfl) u6 rfl
      (val := BitVec.ofNat 64 (c + 1)) (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u7 := (u6.setReg .x2 (BitVec.ofNat 64 (c + 1))).setPC (pcAt 5480)
    have cSd := w6_eu_sd_es hs hkp hp 5480 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5480 32 rfl (by decide) _ rfl) (euB1_code_at cfg 5481 33 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5482 34 rfl (by decide) _ rfl) (euB1_code_at cfg 5483 35 rfl (by decide) _ rfl)
      u7 rfl (by simp only [u7, u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
      (BitVec.ofNat 64 (c + 1)) (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let u8 := ((u7.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (c + 1))).setPC (pcAt 5484)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 5448) (by decide) (BitVec.ofNat 21 2097008)
      (euB1_code_at cfg 5484 36 rfl (by decide) _ rfl) u8 rfl (by decide)
    let uNext := u8.setPC (pcAt 5448)
    let vals1 := CellHeap64.assign vals (CellStaging64.activeBasis c) (vals (CellStaging64.basis row c))
    have huN_real : Realizes uNext heap vals1 :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u7.setReg .x31 baseAddr) (v := BitVec.ofNat 64 (c + 1)) ES_K2 hsp (by decide)
        (realizes_of_memory hu5_real (by simp only [u7, u6, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u8, mem_setPC])
    have huN_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [u7, u6, getMem_setPC, getMem_setReg]; exact hu5_w6 off hoff
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_real, ht_ctrl, ht_reg, ht_w6, hstR, hcyR⟩ :=
      ih (c + 1) (by omega) uNext vals1 rfl
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap])
        huN_real
        ((huN_w6 (CTRL_N * 8) (by decide) (by have := w6_eu_scr_val; unfold CTRL_N ES_K2; omega)).trans hctrlN)
        ((huN_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans hRow)
        (by simp only [uNext, u8, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq) (by omega)
    have hveq : (fun cell => match cell with
        | ⟨.activeBasis, idx⟩ => if c + 1 ≤ idx ∧ idx < n then vals1 (CellStaging64.basis row idx) else vals1 cell
        | _ => vals1 cell) = vals' := by
      funext cell; cases cell with
      | mk kd idx =>
        cases kd <;> simp only [vals', vals1, CellHeap64.assign, CellStaging64.activeBasis, CellStaging64.basis,
          Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
        · split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    have hcy_ptr : AluFast.aluCycles rrz_sb_ptrs = 18 := by decide
    have hlen_ptr : rrz_sb_ptrs.length = 16 := rfl
    dsimp only [heap] at hlen_le
    refine ⟨t, _, _, ((((((((cK.trans cN).trans cBr).trans cR).trans cPtr).trans cCp).trans cK2).trans cInc).trans (cSd.trans cJ)).trans cRest,
      ht_pc, by rwa [hveq] at ht_real,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [u7, u6, getMem_setPC, getMem_setReg]; exact (hu5_ctrl slot hsl).trans (rrz_getMem_of_mem_eq hu4_mem _)),
      fun r hr => (ht_reg r hr).trans (by
        rcases hr with rfl|rfl|rfl <;> simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact hu5_28.trans hx28.symm
        · exact hu5_29.trans hx29.symm
        · exact hu5_30),
      fun off hoff hne => (ht_w6 off hoff hne).trans (huN_w6 off hoff hne),
      by omega, by omega⟩

/-- `rrz_sn_loop` (`5489 → 5530`): copies `nu[row, r..k_lim-1] → activeNu[r..k_lim-1]`. -/
theorem rrz_sn_loop_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (row k_lim r : Nat) (hrow : row < 1024) (hk : k_lim ≤ row) (hr : r ≤ k_lim)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5489)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hRow : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_ROW) = BitVec.ofNat 64 row)
    (hKlim : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_KLIM) = BitVec.ofNat 64 k_lim)
    (hK2 : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_K2) = BitVec.ofNat 64 r) :
    let heap := w6Heap cfg p k a b
    let vals' : Heap := fun cell => match cell with
      | ⟨.activeNu, idx⟩ => if r ≤ idx ∧ idx < k_lim then vals (CellStaging64.nu row idx) else vals cell
      | _ => vals cell
    ∃ t st cy,
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt 5530 ∧
      Realizes t heap vals' ∧
      ControlFrame s t heap ∧
      (∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → t.getReg reg = s.getReg reg) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 220000 * (k_lim - r) + 9 ∧ cy ≤ 220000 * (k_lim - r) + 9 := by
  intro heap vals'
  let regs := some (w6ExtRegs cfg p k S a b)
  have hf := hs.layout_facts hkp hp
  have hsp : heap + w6TotalScratchBytes ≤ 2 ^ 64 := hf.2.2.2.1
  generalize hrem : k_lim - r = rem
  induction rem generalizing r s vals with
  | zero =>
    have hrk : r = k_lim := by omega
    have cK := w6_eu_ld_es hs hkp hp 5489 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5489 41 rfl (by decide) _ rfl) (euB1_code_at cfg 5490 42 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5491 43 rfl (by decide) _ rfl) (euB1_code_at cfg 5492 44 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 r) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5493)
    have cKl := w6_eu_ld_es hs hkp hp 5493 ES_KLIM .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5493 45 rfl (by decide) _ rfl) (euB1_code_at cfg 5494 46 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5495 47 rfl (by decide) _ rfl) (euB1_code_at cfg 5496 48 rfl (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 k_lim) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hKlim)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k_lim)).setPC (pcAt 5497)
    have cBr := w6_step_bge_ge (regions := regs) (target := 5530) (by decide) .x2 .x3 _
      (euB1_code_at cfg 5497 49 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_false (by omega))
      (by decide)
    have hveq : vals' = vals := by
      funext cell; cases cell with
      | mk kd idx => cases kd <;> simp only [vals']; split_ifs <;> omega
    refine ⟨u2.setPC (pcAt 5530), 9, 9, (cK.trans cKl).trans cBr, rfl,
      by rw [hveq]; exact realizes_of_memory hreal (by simp only [u2, u1, mem_setPC, mem_setReg_eq]),
      fun slot _ => by simp only [u2, u1, getMem_setPC, getMem_setReg],
      fun reg hreg => by rcases hreg with rfl|rfl|rfl <;> simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte],
      fun off _ _ => by simp only [u2, u1, getMem_setPC, getMem_setReg], le_rfl, le_rfl⟩
  | succ rem' ih =>
    have hrlt : r < k_lim := by omega
    have cK := w6_eu_ld_es hs hkp hp 5489 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5489 41 rfl (by decide) _ rfl) (euB1_code_at cfg 5490 42 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5491 43 rfl (by decide) _ rfl) (euB1_code_at cfg 5492 44 rfl (by decide) _ rfl)
      s hpc hx28 (BitVec.ofNat 64 r) hK2
    let u1 := (s.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5493)
    have cKl := w6_eu_ld_es hs hkp hp 5493 ES_KLIM .x3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5493 45 rfl (by decide) _ rfl) (euB1_code_at cfg 5494 46 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5495 47 rfl (by decide) _ rfl) (euB1_code_at cfg 5496 48 rfl (by decide) _ rfl)
      u1 rfl (by simp only [u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 k_lim) (by simp only [u1, getMem_setPC, getMem_setReg]; exact hKlim)
    let u2 := (u1.setReg .x3 (BitVec.ofNat 64 k_lim)).setPC (pcAt 5497)
    have cBr := w6_step_bge_lt (regions := regs) (by decide) .x2 .x3 _
      (euB1_code_at cfg 5497 49 rfl (by decide) _ rfl) u2 rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; rw [rrz_slt_small (by omega) (by omega)]; exact decide_eq_true hrlt)
    have cR := w6_eu_ld_es hs hkp hp 5498 ES_ROW .x4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5498 50 rfl (by decide) _ rfl) (euB1_code_at cfg 5499 51 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5500 52 rfl (by decide) _ rfl) (euB1_code_at cfg 5501 53 rfl (by decide) _ rfl)
      (u2.setPC (pcAt 5498)) rfl
      (by simp only [u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap])
      (BitVec.ofNat 64 row) (by simp only [u2, u1, getMem_setPC, getMem_setReg]; exact hRow)
    let u3 := ((u2.setPC (pcAt 5498)).setReg .x4 (BitVec.ofNat 64 row)).setPC (pcAt 5502)
    have cPtr := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5502)
      rrz_sn_ptrs (by decide) (euB1_code_slice cfg 54 17 (by decide) _ rrz_sn_ptrs_eq) (by decide) u3 rfl
    obtain ⟨u4, hu4_def⟩ : ∃ u4 : State, u4 = (AluFast.execAluList u3 rrz_sn_ptrs).setPC (pcAt 5519) := ⟨_, rfl⟩
    change Cps _ _ _ ((AluFast.execAluList u3 rrz_sn_ptrs).setPC (pcAt 5519)) _ _ at cPtr; rw [← hu4_def] at cPtr
    have hu3_mem : u3.mem = s.mem := by simp only [u3, u2, u1, mem_setPC, mem_setReg_eq]
    have hu4_mem : u4.mem = s.mem := by rw [hu4_def, mem_setPC, AluFast.mem_execAluList, hu3_mem]
    have hu3_2 : u3.getReg .x2 = BitVec.ofNat 64 r := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_4 : u3.getReg .x4 = BitVec.ofNat 64 row := by simp only [u3, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu3_28 : u3.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx28, heap]
    have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hx29, heap]
    have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by simp only [u3, u2, u1, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
    have hu4_18 : u4.getReg .x18 = (CellStaging64.nu row r).pointer heap := by
      rw [hu4_def]; simp only [rrz_sn_ptrs, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, det_stride_const, nu_base_const, hu3_29, hu3_4, hu3_2]
      rw [show (BitVec.ofNat 6 10).toNat = 10 from rfl]; exact eu_ptr_nu_bv heap row r (by omega) (by omega)
    have hu4_20 : u4.getReg .x20 = (CellStaging64.activeNu r).pointer heap := by
      rw [hu4_def]; simp only [rrz_sn_ptrs, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
        reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hu3_29, hu3_2]
      exact eu_ptr_act_nu_bv heap r
    have hu4_keep : ∀ reg, reg = .x28 ∨ reg = .x29 ∨ reg = .x30 → u4.getReg reg = u3.getReg reg := fun reg hreg => by
      rw [hu4_def, getReg_setPC]; exact AluFast.getReg_execAluList_not_mem _ _ reg (by rcases hreg with rfl|rfl|rfl <;> decide)
    have hn_pl : (CellStaging64.nu row r).placed := by change 1024 * row + r < 1024 * 1024; omega
    have ha_pl : (CellStaging64.activeNu r).placed := by change r < 1024; omega
    have hu4_real : Realizes u4 heap vals := realizes_of_memory hreal hu4_mem
    have hlen_le : Digit32Cell.usedLength u4 ((CellStaging64.nu row r).pointer heap) ≤ 35137 := (hu4_real _ hn_pl).1.fits
    obtain ⟨u5, stCp, cyCp, cCp, hu5_pc, hu5_real, hu5_ctrl, hu5_reg, hu5_fr, hstCp, hcyCp⟩ :=
      w6_eu_copy hs hkp hp 5519 (BitVec.ofNat 21 2087284) u4 vals (CellStaging64.nu row r) (CellStaging64.activeNu r)
        (by decide) (euB1_code_at cfg 5519 71 rfl (by decide) _ rfl) (by rw [hu4_def, pc_setPC]) (by decide)
        hu4_real hn_pl ha_pl hu4_18 hu4_20 (le_trans hlen_le (by change 35137 ≤ 52737; decide))
    have hu5_28 : u5.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := (hu5_reg .x28 (Or.inl rfl)).trans ((hu4_keep .x28 (Or.inl rfl)).trans hu3_28)
    have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := (hu5_reg .x29 (Or.inr (Or.inl rfl))).trans ((hu4_keep .x29 (Or.inr (Or.inl rfl))).trans hu3_29)
    have hu5_30 : u5.getReg .x30 = s.getReg .x30 := (hu5_reg .x30 (Or.inr (Or.inr rfl))).trans ((hu4_keep .x30 (Or.inr (Or.inr rfl))).trans hu3_30)
    have hu5_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u5.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
      (hu5_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu4_mem _)
    have cK2 := w6_eu_ld_es hs hkp hp 5520 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5520 72 rfl (by decide) _ rfl) (euB1_code_at cfg 5521 73 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5522 74 rfl (by decide) _ rfl) (euB1_code_at cfg 5523 75 rfl (by decide) _ rfl)
      u5 hu5_pc hu5_28 (BitVec.ofNat 64 r) ((hu5_w6 (W6_EU_SCR + ES_K2) (rrz_eu_scr_ok (by decide))).trans hK2)
    let u6 := (u5.setReg .x2 (BitVec.ofNat 64 r)).setPC (pcAt 5524)
    have cInc := w6_step_addi (regions := regs) (by decide) .x2 .x2 _
      (euB1_code_at cfg 5524 76 rfl (by decide) _ rfl) u6 rfl
      (val := BitVec.ofNat 64 (r + 1)) (by simp only [u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_add1_bv (by omega))
    let u7 := (u6.setReg .x2 (BitVec.ofNat 64 (r + 1))).setPC (pcAt 5525)
    have cSd := w6_eu_sd_es hs hkp hp 5525 ES_K2 .x2 (by decide) (by decide) (by decide) (by decide)
      (euB1_code_at cfg 5525 77 rfl (by decide) _ rfl) (euB1_code_at cfg 5526 78 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5527 79 rfl (by decide) _ rfl) (euB1_code_at cfg 5528 80 rfl (by decide) _ rfl)
      u7 rfl (by simp only [u7, u6, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
      (BitVec.ofNat 64 (r + 1)) (by simp only [u7, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
    let baseAddr : Word := BitVec.ofNat 64 (heap + W6_BASE_OFF) + BitVec.ofNat 64 W6_EU_SCR
    let u8 := ((u7.setReg .x31 baseAddr).setMem (w6EuScrAddr heap ES_K2) (BitVec.ofNat 64 (r + 1))).setPC (pcAt 5529)
    have cJ := w6_step_jal_x0 (regions := regs) (target := 5489) (by decide) (BitVec.ofNat 21 2096992)
      (euB1_code_at cfg 5529 81 rfl (by decide) _ rfl) u8 rfl (by decide)
    let uNext := u8.setPC (pcAt 5489)
    let vals1 := CellHeap64.assign vals (CellStaging64.activeNu r) (vals (CellStaging64.nu row r))
    have huN_real : Realizes uNext heap vals1 :=
      realizes_of_memory (rrz_realizes_of_setMem_euScr (s := u7.setReg .x31 baseAddr) (v := BitVec.ofNat 64 (r + 1)) ES_K2 hsp (by decide)
        (realizes_of_memory hu5_real (by simp only [u7, u6, mem_setPC, mem_setReg_eq]))) (by simp only [uNext, u8, mem_setPC])
    have huN_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → off ≠ W6_EU_SCR + ES_K2 → uNext.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff hne => by
      simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
      rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_of_ne hsp hoff (rrz_eu_scr_ok (by decide)) hne), getMem_setReg]
      simp only [u7, u6, getMem_setPC, getMem_setReg]; exact hu5_w6 off hoff
    obtain ⟨t, stR, cyR, cRest, ht_pc, ht_real, ht_ctrl, ht_reg, ht_w6, hstR, hcyR⟩ :=
      ih (r + 1) (by omega) uNext vals1 rfl
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_28, heap])
        (by simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu5_29, heap])
        huN_real
        ((huN_w6 (W6_EU_SCR + ES_ROW) (rrz_eu_scr_ok (by decide)) (by unfold ES_ROW ES_K2; omega)).trans hRow)
        ((huN_w6 (W6_EU_SCR + ES_KLIM) (rrz_eu_scr_ok (by decide)) (by unfold ES_KLIM ES_K2; omega)).trans hKlim)
        (by simp only [uNext, u8, getMem_setPC, w6EuScrAddr]; exact MachineState.getMem_setMem_eq) (by omega)
    have hveq : (fun cell => match cell with
        | ⟨.activeNu, idx⟩ => if r + 1 ≤ idx ∧ idx < k_lim then vals1 (CellStaging64.nu row idx) else vals1 cell
        | _ => vals1 cell) = vals' := by
      funext cell; cases cell with
      | mk kd idx =>
        cases kd <;> simp only [vals', vals1, CellHeap64.assign, CellStaging64.activeNu, CellStaging64.nu,
          Cell.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
        · split_ifs <;> first | rfl | omega | (subst_vars; rfl)
    have hcy_ptr : AluFast.aluCycles rrz_sn_ptrs = 19 := by decide
    have hlen_ptr : rrz_sn_ptrs.length = 17 := rfl
    dsimp only [heap] at hlen_le
    refine ⟨t, _, _, ((((((((cK.trans cKl).trans cBr).trans cR).trans cPtr).trans cCp).trans cK2).trans cInc).trans (cSd.trans cJ)).trans cRest,
      ht_pc, by rwa [hveq] at ht_real,
      fun slot hsl => (ht_ctrl slot hsl).trans (by
        simp only [uNext, u8, getMem_setPC, w6EuScrAddr]
        rw [getMem_setMem_ne _ _ _ _ (w6Addr_ne_slot hsp (rrz_eu_scr_ok (by decide)) hsl), getMem_setReg]
        simp only [u7, u6, getMem_setPC, getMem_setReg]; exact (hu5_ctrl slot hsl).trans (rrz_getMem_of_mem_eq hu4_mem _)),
      fun reg hreg => (ht_reg reg hreg).trans (by
        rcases hreg with rfl|rfl|rfl <;> simp only [uNext, u8, u7, u6, getReg_setPC, getReg_setMem, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
        · exact hu5_28.trans hx28.symm
        · exact hu5_29.trans hx29.symm
        · exact hu5_30),
      fun off hoff hne => (ht_w6 off hoff hne).trans (huN_w6 off hoff hne),
      by omega, by omega⟩


/-! ## Section 5B.2: Exact Quotient Computation (`rrz_quot_at`, `5544..5657`) -/

theorem bv_or_eq_zero_iff (a b : Word) : (a ||| b = 0#64) ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 := congrArg (fun x => x.getLsbD i) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi0
      rw [BitVec.getLsbD_zero]; cases ha : a.getLsbD i <;> simp [ha] at hi0 ⊢
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hi0 := congrArg (fun x => x.getLsbD i) h
      rw [BitVec.getLsbD_or, BitVec.getLsbD_zero] at hi0
      rw [BitVec.getLsbD_zero]; cases hb : b.getLsbD i <;> simp [hb] at hi0 ⊢
  · rintro ⟨rfl, rfl⟩; decide

theorem rrz_floor_budget_le {na mb : Nat} (hna : na ≤ 52739) (hmb : mb ≤ 35138) :
    Digit32Floor.budget na mb + 2 ≤ 60000000000 := by
  unfold Digit32Floor.budget
  have h1 : na - mb + 1 ≤ 52740 := by omega
  have h2 : 30 * mb + 87 ≤ 1054227 := by omega
  have h3 := Nat.mul_le_mul h1 h2
  omega

theorem rrz_sub1_nat {x : Nat} (hx1 : 1 ≤ x) (hx2 : x < 2 ^ 63) :
    BitVec.ofNat 64 x + signExtend12 (BitVec.ofNat 12 4095) = BitVec.ofNat 64 (x - 1) := by
  rw [rrz_sub1_bv (by omega)]
  have hcast : ((x : Int) - 1) = ((x - 1 : Nat) : Int) := by omega
  rw [hcast, BitVec.ofInt_natCast]

theorem rrz_heap_eq_assign_wide {vals : Heap} (k : Nat) (v : Int) :
    RrzHeapEq (CellHeap64.assign vals (CellReduction64.wide k) v) vals := fun c hw _ => by
  unfold CellHeap64.assign CellReduction64.wide
  split_ifs with h
  · exfalso; exact hw (congrArg Cell.kind h)
  · rfl

theorem rrz_heap_eq_assign_quot {vals : Heap} (v : Int) :
    RrzHeapEq (CellHeap64.assign vals CellReduction64.quotient v) vals := fun c _ hq => by
  unfold CellHeap64.assign CellReduction64.quotient
  split_ifs with h
  · exfalso; exact hq (congrArg Cell.kind h)
  · rfl

theorem rrz_heap_eq_trans {h1 h2 h3 : Heap} (h12 : RrzHeapEq h1 h2) (h23 : RrzHeapEq h2 h3) :
    RrzHeapEq h1 h3 := fun c hw hq => (h12 c hw hq).trans (h23 c hw hq)

theorem rrz_quot_at {maxDim S a b p k : Nat} {cfg : W6Config}
    (hs : W6SpaceOk maxDim cfg S a b) (hkp : k ≤ p) (hp : p ≤ maxDim)
    (j : Nat) (hj : j < 1024)
    (s : State) (vals : Heap) (hpc : s.pc = pcAt 5544)
    (hx2 : s.getReg .x2 = BitVec.ofNat 64 j)
    (hx28 : s.getReg .x28 = BitVec.ofNat 64 (w6Heap cfg p k a b + W6_BASE_OFF))
    (hx29 : s.getReg .x29 = BitVec.ofNat 64 (w6Heap cfg p k a b))
    (hreal : Realizes s (w6Heap cfg p k a b) vals)
    (hJ : s.getMem (w6EuScrAddr (w6Heap cfg p k a b) ES_J) = BitVec.ofNat 64 j)
    (hDpos : 0 < vals (CellReduction64.determinant (j + 1)))
    (hnu_bd : |vals (CellStaging64.activeNu j)| < (2 : Int) ^ (32 * 52737))
    (hD_bd : |vals (CellReduction64.determinant (j + 1))| < (2 : Int) ^ (32 * 35137))
    (hq_bd : |rrzQuot vals j| < (2 : Int) ^ (32 * 64)) :
    let heap := w6Heap cfg p k a b
    let q := rrzQuot vals j
    ∃ t st cy vals',
      Cps (w6Image cfg) (some (w6ExtRegs cfg p k S a b)) s t st cy ∧
      t.pc = pcAt (if q = 0 then 5968 else 5658) ∧
      Realizes t heap vals' ∧
      RrzHeapEq vals' vals ∧
      vals' CellReduction64.quotient = q ∧
      ControlFrame s t heap ∧
      t.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) ∧
      t.getReg .x29 = BitVec.ofNat 64 heap ∧
      t.getReg .x30 = s.getReg .x30 ∧
      (q ≠ 0 →
        t.getReg .x7 = CellReduction64.quotient.pointer heap ∧
        t.getReg .x3 = BitVec.ofNat 64 (Digit32Cell.usedLength t (CellReduction64.quotient.pointer heap)) ∧
        t.getReg .x5 = t.getMem (CellReduction64.quotient.wordAddress heap 2)) ∧
      (∀ off, off + 8 ≤ W6_EXTRA_BYTES → t.getMem (w6Addr heap off) = s.getMem (w6Addr heap off)) ∧
      st ≤ 60010000000 ∧ cy ≤ 60010000000 := by
  intro heap q
  let regs := some (w6ExtRegs cfg p k S a b)
  have hpl_an : (CellStaging64.activeNu j).placed := by change j < 1024; omega
  have hpl_det : (CellReduction64.determinant (j + 1)).placed := by change j + 1 < 1025; omega
  have hpl_w0 : (CellReduction64.wide 0).placed := by change 0 < 4; decide
  have hpl_w1 : (CellReduction64.wide 1).placed := by change 1 < 4; decide
  have hpl_w2 : (CellReduction64.wide 2).placed := by change 2 < 4; decide
  have hpl_w3 : (CellReduction64.wide 3).placed := by change 3 < 4; decide
  have hpl_q : CellReduction64.quotient.placed := by change 0 < 1; decide
  -- Step 1: wide 0 := 2 * activeNu[j] (5544..5562)
  have cP0 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5544)
    rrz_q_p0 (by decide) (euB1_code_slice cfg 96 13 (by decide) _ rrz_q_p0_eq) (by decide) s hpc
  obtain ⟨u1, hu1_def⟩ : ∃ u1 : State, u1 = (AluFast.execAluList s rrz_q_p0).setPC (pcAt 5557) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList s rrz_q_p0).setPC (pcAt 5557)) _ _ at cP0; rw [← hu1_def] at cP0
  have hu1_mem : u1.mem = s.mem := by rw [hu1_def, mem_setPC, AluFast.mem_execAluList]
  have hu1_18 : u1.getReg .x18 = (CellStaging64.activeNu j).pointer heap := by
    rw [hu1_def]; simp only [rrz_q_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hx29, hx2, heap]
    exact eu_ptr_act_nu_bv heap j
  have hu1_19 : u1.getReg .x19 = (CellStaging64.activeNu j).pointer heap := by
    rw [hu1_def]; simp only [rrz_q_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, act_nu_stride_const, act_nu_base_const, hx29, hx2, heap,
      signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact eu_ptr_act_nu_bv heap j
  have hu1_20 : u1.getReg .x20 = (CellReduction64.wide 0).pointer heap := by
    rw [hu1_def]; simp only [rrz_q_p0, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const, hx29, heap]
    exact eu_ptr_wide_bv heap 0
  have hu1_29 : u1.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hx29
  have hu1_30 : u1.getReg .x30 = s.getReg .x30 := by
    rw [hu1_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
  have hu1_real : Realizes u1 heap vals := realizes_of_memory hreal hu1_mem
  obtain ⟨u2, st1, cy1, cA1, hu2_pc, hu2_real, hu2_ctrl, hu2_28, hu2_29, hu2_30, hu2_fr, hst1, hcy1⟩ :=
    w6_eu_addsub_base hs hkp hp 5557 (BitVec.ofNat 21 2087400) false u1 vals
      (CellStaging64.activeNu j) (CellStaging64.activeNu j) (CellReduction64.wide 0) 52737
      (by decide) (euB1_code_at cfg 5557 109 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5558 110 rfl (by decide) _ rfl) (euB1_code_at cfg 5559 111 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5560 112 rfl (by decide) _ rfl) (euB1_code_at cfg 5561 113 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5562 114 rfl (by decide) _ rfl)
      (by rw [hu1_def, pc_setPC]) (by decide) hu1_29 hu1_real hpl_an hpl_an hpl_w0
      (fun h => by cases congrArg Cell.kind h) (fun h => by cases congrArg Cell.kind h)
      hu1_18 hu1_19 hu1_20 (hu1_real _ hpl_an).1.fits (hu1_real _ hpl_an).1.fits (by decide)
  have hu2_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u2.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu2_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans (rrz_getMem_of_mem_eq hu1_mem _)
  let v1 := CellHeap64.assign vals (CellReduction64.wide 0) (vals (CellStaging64.activeNu j) + vals (CellStaging64.activeNu j))
  have hv1_eq : RrzHeapEq v1 vals := rrz_heap_eq_assign_wide 0 _
  -- Step 2: wide 1 := wide 0 + D[j+1] (5563..5590)
  have cJ1 := w6_eu_ld_es hs hkp hp 5563 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (euB1_code_at cfg 5563 115 rfl (by decide) _ rfl) (euB1_code_at cfg 5564 116 rfl (by decide) _ rfl)
    (euB1_code_at cfg 5565 117 rfl (by decide) _ rfl) (euB1_code_at cfg 5566 118 rfl (by decide) _ rfl)
    u2 hu2_pc hu2_28 (BitVec.ofNat 64 j) ((hu2_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide))).trans hJ)
  let u2b := (u2.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5567)
  have cP1 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5567)
    rrz_q_p1 (by decide) (euB1_code_slice cfg 119 18 (by decide) _ rrz_q_p1_eq) (by decide) u2b rfl
  obtain ⟨u3, hu3_def⟩ : ∃ u3 : State, u3 = (AluFast.execAluList u2b rrz_q_p1).setPC (pcAt 5585) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u2b rrz_q_p1).setPC (pcAt 5585)) _ _ at cP1; rw [← hu3_def] at cP1
  have hu3_mem : u3.mem = u2.mem := by rw [hu3_def, mem_setPC, AluFast.mem_execAluList]; simp only [u2b, mem_setPC, mem_setReg_eq]
  have hu2b_2 : u2b.getReg .x2 = BitVec.ofNat 64 j := by simp only [u2b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu2b_29 : u2b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u2b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu2_29, heap]
  have hu3_18 : u3.getReg .x18 = (CellReduction64.wide 0).pointer heap := by
    rw [hu3_def]; simp only [rrz_q_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide0_const, hu2b_29]
    exact eu_ptr_wide_bv heap 0
  have hu3_19 : u3.getReg .x19 = (CellReduction64.determinant (j + 1)).pointer heap := by
    rw [hu3_def]; simp only [rrz_q_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, signExtend12_ofNat_small (by decide : 1 < 2048),
      det_stride_const, det_base_const, hu2b_29, hu2b_2]
    exact eu_ptr_det_bv heap j
  have hu3_20 : u3.getReg .x20 = (CellReduction64.wide 1).pointer heap := by
    rw [hu3_def]; simp only [rrz_q_p1, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu2b_29]
    exact eu_ptr_wide_bv heap 1
  have hu3_29 : u3.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu2b_29
  have hu3_30 : u3.getReg .x30 = s.getReg .x30 := by
    rw [hu3_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
    simp only [u2b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu2_30.trans hu1_30
  have hu3_real : Realizes u3 heap v1 := realizes_of_memory (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu2_real) hu3_mem
  have hw0_abs : |v1 (CellReduction64.wide 0)| < (2 : Int) ^ (32 * 52738) := by
    have hv0 : v1 (CellReduction64.wide 0) = vals (CellStaging64.activeNu j) + vals (CellStaging64.activeNu j) := by
      simp only [v1, CellHeap64.assign, ↓reduceIte]
    rw [hv0]
    have hpow : (2 : Int) * (2 : Int) ^ (32 * 52737) ≤ (2 : Int) ^ (32 * 52738) := by
      rw [show 32 * 52738 = 32 + 32 * 52737 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : Int) ≤ 2 ^ 32) (pow_nonneg (by norm_num : (0 : Int) ≤ 2) _)
    calc |vals (CellStaging64.activeNu j) + vals (CellStaging64.activeNu j)|
        ≤ |vals (CellStaging64.activeNu j)| + |vals (CellStaging64.activeNu j)| := abs_add_le _ _
      _ < (2 : Int) ^ (32 * 52737) + (2 : Int) ^ (32 * 52737) := add_lt_add hnu_bd hnu_bd
      _ = 2 * (2 : Int) ^ (32 * 52737) := (two_mul _).symm
      _ ≤ (2 : Int) ^ (32 * 52738) := hpow
  have hw0_len : Digit32Cell.usedLength u3 ((CellReduction64.wide 0).pointer heap) ≤ 52738 :=
    eu_usedLength_le_of_abs hu3_real hpl_w0 (by decide) hw0_abs
  have hdet_len : Digit32Cell.usedLength u3 ((CellReduction64.determinant (j + 1)).pointer heap) ≤ 52738 :=
    le_trans (hu3_real _ hpl_det).1.fits (by change 35137 ≤ 52738; decide)
  obtain ⟨u4, st2, cy2, cA2, hu4_pc, hu4_real, hu4_ctrl, hu4_28, hu4_29, hu4_30, hu4_fr, hst2, hcy2⟩ :=
    w6_eu_addsub_base hs hkp hp 5585 (BitVec.ofNat 21 2087288) false u3 v1
      (CellReduction64.wide 0) (CellReduction64.determinant (j + 1)) (CellReduction64.wide 1) 52738
      (by decide) (euB1_code_at cfg 5585 137 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5586 138 rfl (by decide) _ rfl) (euB1_code_at cfg 5587 139 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5588 140 rfl (by decide) _ rfl) (euB1_code_at cfg 5589 141 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5590 142 rfl (by decide) _ rfl)
      (by rw [hu3_def, pc_setPC]) (by decide) hu3_29 hu3_real hpl_w0 hpl_det hpl_w1 (by decide) (fun h => by cases congrArg Cell.kind h)
      hu3_18 hu3_19 hu3_20 hw0_len hdet_len (by decide)
  have hu4_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u4.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu4_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu3_mem _).trans (hu2_w6 off hoff))
  let v2 := CellHeap64.assign v1 (CellReduction64.wide 1) (v1 (CellReduction64.wide 0) + v1 (CellReduction64.determinant (j + 1)))
  have hv2_eq : RrzHeapEq v2 vals := rrz_heap_eq_trans (rrz_heap_eq_assign_wide 1 _) hv1_eq
  -- Step 3: wide 2 := 2 * D[j+1] (5591..5615)
  have cJ2 := w6_eu_ld_es hs hkp hp 5591 ES_J .x2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (euB1_code_at cfg 5591 143 rfl (by decide) _ rfl) (euB1_code_at cfg 5592 144 rfl (by decide) _ rfl)
    (euB1_code_at cfg 5593 145 rfl (by decide) _ rfl) (euB1_code_at cfg 5594 146 rfl (by decide) _ rfl)
    u4 hu4_pc hu4_28 (BitVec.ofNat 64 j) ((hu4_w6 (W6_EU_SCR + ES_J) (rrz_eu_scr_ok (by decide))).trans hJ)
  let u4b := (u4.setReg .x2 (BitVec.ofNat 64 j)).setPC (pcAt 5595)
  have cP2 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5595)
    rrz_q_p2 (by decide) (euB1_code_slice cfg 147 15 (by decide) _ rrz_q_p2_eq) (by decide) u4b rfl
  obtain ⟨u5, hu5_def⟩ : ∃ u5 : State, u5 = (AluFast.execAluList u4b rrz_q_p2).setPC (pcAt 5610) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u4b rrz_q_p2).setPC (pcAt 5610)) _ _ at cP2; rw [← hu5_def] at cP2
  have hu5_mem : u5.mem = u4.mem := by rw [hu5_def, mem_setPC, AluFast.mem_execAluList]; simp only [u4b, mem_setPC, mem_setReg_eq]
  have hu4b_2 : u4b.getReg .x2 = BitVec.ofNat 64 j := by simp only [u4b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu4b_29 : u4b.getReg .x29 = BitVec.ofNat 64 heap := by simp only [u4b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu4_29, heap]
  have hu5_18 : u5.getReg .x18 = (CellReduction64.determinant (j + 1)).pointer heap := by
    rw [hu5_def]; simp only [rrz_q_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, signExtend12_ofNat_small (by decide : 1 < 2048),
      det_stride_const, det_base_const, hu4b_29, hu4b_2]
    exact eu_ptr_det_bv heap j
  have hu5_19 : u5.getReg .x19 = (CellReduction64.determinant (j + 1)).pointer heap := by
    rw [hu5_def]; simp only [rrz_q_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, signExtend12_ofNat_small (by decide : 1 < 2048),
      signExtend12_ofNat_small (by decide : 0 < 2048), show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      det_stride_const, det_base_const, hu4b_29, hu4b_2]
    exact eu_ptr_det_bv heap j
  have hu5_20 : u5.getReg .x20 = (CellReduction64.wide 2).pointer heap := by
    rw [hu5_def]; simp only [rrz_q_p2, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu4b_29]
    exact eu_ptr_wide_bv heap 2
  have hu5_29 : u5.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu5_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu4b_29
  have hu5_30 : u5.getReg .x30 = s.getReg .x30 := by
    rw [hu5_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
    simp only [u4b, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact hu4_30.trans hu3_30
  have hu5_real : Realizes u5 heap v2 := realizes_of_memory (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu4_real) hu5_mem
  obtain ⟨u6, st3, cy3, cA3, hu6_pc, hu6_real, hu6_ctrl, hu6_28, hu6_29, hu6_30, hu6_fr, hst3, hcy3⟩ :=
    w6_eu_addsub_base hs hkp hp 5610 (BitVec.ofNat 21 2087188) false u5 v2
      (CellReduction64.determinant (j + 1)) (CellReduction64.determinant (j + 1)) (CellReduction64.wide 2) 35137
      (by decide) (euB1_code_at cfg 5610 162 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5611 163 rfl (by decide) _ rfl) (euB1_code_at cfg 5612 164 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5613 165 rfl (by decide) _ rfl) (euB1_code_at cfg 5614 166 rfl (by decide) _ rfl)
      (euB1_code_at cfg 5615 167 rfl (by decide) _ rfl)
      (by rw [hu5_def, pc_setPC]) (by decide) hu5_29 hu5_real hpl_det hpl_det hpl_w2
      (fun h => by cases congrArg Cell.kind h) (fun h => by cases congrArg Cell.kind h)
      hu5_18 hu5_19 hu5_20 (hu5_real _ hpl_det).1.fits (hu5_real _ hpl_det).1.fits (by decide)
  have hu6_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u6.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu6_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu5_mem _).trans (hu4_w6 off hoff))
  let v3 := CellHeap64.assign v2 (CellReduction64.wide 2) (v2 (CellReduction64.determinant (j + 1)) + v2 (CellReduction64.determinant (j + 1)))
  have hv3_eq : RrzHeapEq v3 vals := rrz_heap_eq_trans (rrz_heap_eq_assign_wide 2 _) hv2_eq
  -- Step 4: wide 3 := floor(wide 1, wide 2) (5616..5632, Patch 1)
  have cP3 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5616)
    rrz_q_p3 (by decide) (euB1_code_slice cfg 168 16 (by decide) _ rrz_q_p3_eq) (by decide) u6 hu6_pc
  obtain ⟨u7, hu7_def⟩ : ∃ u7 : State, u7 = (AluFast.execAluList u6 rrz_q_p3).setPC (pcAt 5632) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u6 rrz_q_p3).setPC (pcAt 5632)) _ _ at cP3; rw [← hu7_def] at cP3
  have hu7_mem : u7.mem = u6.mem := by rw [hu7_def, mem_setPC, AluFast.mem_execAluList]
  have hu7_18 : u7.getReg .x18 = (CellReduction64.wide 1).pointer heap := by
    rw [hu7_def]; simp only [rrz_q_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide1_const, hu6_29, heap]
    exact eu_ptr_wide_bv heap 1
  have hu7_19 : u7.getReg .x19 = (CellReduction64.wide 2).pointer heap := by
    rw [hu7_def]; simp only [rrz_q_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide2_const, hu6_29, heap]
    exact eu_ptr_wide_bv heap 2
  have hu7_20 : u7.getReg .x20 = (CellReduction64.wide 3).pointer heap := by
    rw [hu7_def]; simp only [rrz_q_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide3_const, hu6_29, heap]
    exact eu_ptr_wide_bv heap 3
  have hu7_17 : u7.getReg .x17 = BitVec.ofNat 64 (heap + 512) := by
    rw [hu7_def]; simp only [rrz_q_p3, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, signExtend12_ofNat_small (by decide : 512 < 2048), hu6_29, heap, ← BitVec.ofNat_add]
  have hu7_29 : u7.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu7_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu6_29
  have hu7_30 : u7.getReg .x30 = s.getReg .x30 := by
    rw [hu7_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; exact hu6_30.trans hu5_30
  have hu7_real : Realizes u7 heap v3 := realizes_of_memory (by simpa only [Bool.false_eq_true, ↓reduceIte] using hu6_real) hu7_mem
  have hv3_w1 : v3 (CellReduction64.wide 1) = 2 * vals (CellStaging64.activeNu j) + vals (CellReduction64.determinant (j + 1)) := by
    have h1 : CellReduction64.wide 1 ≠ CellReduction64.wide 2 := by decide
    have h2 : CellReduction64.determinant (j + 1) ≠ CellReduction64.wide 0 := fun h => by cases congrArg Cell.kind h
    simp only [v3, v2, v1, CellHeap64.assign, if_neg h1, ↓reduceIte, if_neg h2]; ring
  have hv3_w2 : v3 (CellReduction64.wide 2) = 2 * vals (CellReduction64.determinant (j + 1)) := by
    have h1 : CellReduction64.determinant (j + 1) ≠ CellReduction64.wide 1 := fun h => by cases congrArg Cell.kind h
    have h2 : CellReduction64.determinant (j + 1) ≠ CellReduction64.wide 0 := fun h => by cases congrArg Cell.kind h
    simp only [v3, v2, v1, CellHeap64.assign, ↓reduceIte, if_neg h1, if_neg h2]; ring
  have hw1_len : Digit32Cell.usedLength u7 ((CellReduction64.wide 1).pointer heap) ≤ 52739 := by
    apply eu_usedLength_le_of_abs hu7_real hpl_w1 (by decide)
    rw [hv3_w1]
    have hpow1 : (2 : Int) ^ (32 * 35137) ≤ (2 : Int) ^ (32 * 52737) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hpow2 : (3 : Int) * (2 : Int) ^ (32 * 52737) ≤ (2 : Int) ^ (32 * 52739) := by
      rw [show 32 * 52739 = 64 + 32 * 52737 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num : (3 : Int) ≤ 2 ^ 64) (pow_nonneg (by norm_num : (0 : Int) ≤ 2) _)
    have h2n : |2 * vals (CellStaging64.activeNu j)| < 2 * (2 : Int) ^ (32 * 52737) := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
      exact mul_lt_mul_of_pos_left hnu_bd (by norm_num)
    have hD2 : |vals (CellReduction64.determinant (j + 1))| < (2 : Int) ^ (32 * 52737) :=
      lt_of_lt_of_le hD_bd hpow1
    calc |2 * vals (CellStaging64.activeNu j) + vals (CellReduction64.determinant (j + 1))|
        ≤ |2 * vals (CellStaging64.activeNu j)| + |vals (CellReduction64.determinant (j + 1))| := abs_add_le _ _
      _ < 2 * (2 : Int) ^ (32 * 52737) + (2 : Int) ^ (32 * 52737) := add_lt_add h2n hD2
      _ = 3 * (2 : Int) ^ (32 * 52737) := by ring
      _ ≤ (2 : Int) ^ (32 * 52739) := hpow2
  have hw2_len : Digit32Cell.usedLength u7 ((CellReduction64.wide 2).pointer heap) ≤ 35138 := by
    apply eu_usedLength_le_of_abs hu7_real hpl_w2 (by decide)
    rw [hv3_w2]
    have hpow : (2 : Int) * (2 : Int) ^ (32 * 35137) ≤ (2 : Int) ^ (32 * 35138) := by
      rw [show 32 * 35138 = 32 + 32 * 35137 by omega, pow_add]
      exact mul_le_mul_of_nonneg_right (by norm_num : (2 : Int) ≤ 2 ^ 32) (pow_nonneg (by norm_num : (0 : Int) ≤ 2) _)
    calc |2 * vals (CellReduction64.determinant (j + 1))|
        = 2 * |vals (CellReduction64.determinant (j + 1))| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : Int) < 2)]
      _ < 2 * (2 : Int) ^ (32 * 35137) := mul_lt_mul_of_pos_left hD_bd (by norm_num)
      _ ≤ (2 : Int) ^ (32 * 35138) := hpow
  obtain ⟨u8, stF, cyF, cFl, hu8_pc, hu8_real, hu8_ctrl, hu8_29, hu8_30, hu8_fr, hstF, hcyF⟩ :=
    w6_eu_floor hs hkp hp 5632 (BitVec.ofNat 21 2087588) u7 v3
      (CellReduction64.wide 1) (CellReduction64.wide 2) (CellReduction64.wide 3)
      (Digit32Cell.usedLength u7 ((CellReduction64.wide 1).pointer heap))
      (Digit32Cell.usedLength u7 ((CellReduction64.wide 2).pointer heap))
      (by decide) (euB1_code_at cfg 5632 184 rfl (by decide) _ rfl)
      (by rw [hu7_def, pc_setPC]) (by decide) hu7_29 hu7_real hpl_w1 hpl_w2 hpl_w3 (by decide) (by decide)
      hu7_18 hu7_19 hu7_20 hu7_17 rfl rfl (le_trans hw1_len (by change 52739 ≤ 18022400; decide)) (by rw [hv3_w2]; omega)
  have hFl_bd : Digit32Floor.budget (Digit32Cell.usedLength u7 ((CellReduction64.wide 1).pointer heap))
      (Digit32Cell.usedLength u7 ((CellReduction64.wide 2).pointer heap)) + 2 ≤ 60000000000 :=
    rrz_floor_budget_le hw1_len hw2_len
  have hu8_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u8.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu8_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu7_mem _).trans (hu6_w6 off hoff))
  let v4 := CellHeap64.assign v3 (CellReduction64.wide 3) q
  have hv4_real : Realizes u8 heap v4 := by
    have hqv : (v3 (CellReduction64.wide 1)).fdiv (v3 (CellReduction64.wide 2)) = q := by
      rw [hv3_w1, hv3_w2]; rfl
    rwa [hqv] at hu8_real
  have hv4_eq : RrzHeapEq v4 vals := rrz_heap_eq_trans (rrz_heap_eq_assign_wide 3 _) hv3_eq
  -- Step 5: quotient := wide 3 (5633..5642) + loadW6Base (5643..5647)
  have cP4 := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5633)
    rrz_q_p4 (by decide) (euB1_code_slice cfg 185 9 (by decide) _ rrz_q_p4_eq) (by decide) u8 hu8_pc
  obtain ⟨u9, hu9_def⟩ : ∃ u9 : State, u9 = (AluFast.execAluList u8 rrz_q_p4).setPC (pcAt 5642) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u8 rrz_q_p4).setPC (pcAt 5642)) _ _ at cP4; rw [← hu9_def] at cP4
  have hu9_mem : u9.mem = u8.mem := by rw [hu9_def, mem_setPC, AluFast.mem_execAluList]
  have hu9_18 : u9.getReg .x18 = (CellReduction64.wide 3).pointer heap := by
    rw [hu9_def]; simp only [rrz_q_p4, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, wide3_const, hu8_29, heap]
    exact eu_ptr_wide_bv heap 3
  have hu9_20 : u9.getReg .x20 = CellReduction64.quotient.pointer heap := by
    rw [hu9_def]; simp only [rrz_q_p4, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, quot_const, hu8_29, heap]
    exact eu_ptr_quot_bv heap
  have hu9_29 : u9.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu9_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]; exact hu8_29
  have hu9_30 : u9.getReg .x30 = s.getReg .x30 := by
    rw [hu9_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]; exact hu8_30.trans hu7_30
  have hu9_real : Realizes u9 heap v4 := realizes_of_memory hv4_real hu9_mem
  have hw3_len : Digit32Cell.usedLength u9 ((CellReduction64.wide 3).pointer heap) ≤ 64 :=
    eu_usedLength_le_of_abs hu9_real hpl_w3 (by decide) (by simpa only [v4, CellHeap64.assign, ↓reduceIte] using hq_bd)
  obtain ⟨u10, stCp, cyCp, cCp, hu10_pc, hu10_real, hu10_ctrl, hu10_reg, hu10_fr, hstCp, hcyCp⟩ :=
    w6_eu_copy hs hkp hp 5642 (BitVec.ofNat 21 2086792) u9 v4 (CellReduction64.wide 3) CellReduction64.quotient
      (by decide) (euB1_code_at cfg 5642 194 rfl (by decide) _ rfl) (by rw [hu9_def, pc_setPC]) (by decide)
      hu9_real hpl_w3 hpl_q hu9_18 hu9_20 (le_trans hw3_len (by change 64 ≤ 17601; decide))
  have hu10_29 : u10.getReg .x29 = BitVec.ofNat 64 heap := (hu10_reg .x29 (Or.inr (Or.inl rfl))).trans hu9_29
  have hu10_30 : u10.getReg .x30 = s.getReg .x30 := (hu10_reg .x30 (Or.inr (Or.inr rfl))).trans hu9_30
  have hu10_w6 : ∀ off, off + 8 ≤ W6_EXTRA_BYTES → u10.getMem (w6Addr heap off) = s.getMem (w6Addr heap off) := fun off hoff =>
    (hu10_fr _ (w6Addr_outside_tightRegions hs hkp hp hoff)).trans ((rrz_getMem_of_mem_eq hu9_mem _).trans (hu8_w6 off hoff))
  let v5 := CellHeap64.assign v4 CellReduction64.quotient q
  have hv5_real : Realizes u10 heap v5 := by
    have : v4 (CellReduction64.wide 3) = q := by simp only [v4, CellHeap64.assign, ↓reduceIte]
    rwa [this] at hu10_real
  have hv5_eq : RrzHeapEq v5 vals := rrz_heap_eq_trans (rrz_heap_eq_assign_quot _) hv4_eq
  have hv5_q : v5 CellReduction64.quotient = q := by simp only [v5, CellHeap64.assign, ↓reduceIte]
  -- Step 6: loadW6Base (5643..5647) + rrz_q_ptr (5648..5651) + zero check (5652..5657)
  have cB := w6_loadW6Base_at (whole := w6Image cfg) (regions := regs) (idx := 5643) (heap := heap) (rd := .x28)
    (by decide) (by decide) (by decide)
    (euB1_code_at cfg 5643 195 rfl (by decide) _ rfl) (euB1_code_at cfg 5644 196 rfl (by decide) _ rfl)
    (euB1_code_at cfg 5645 197 rfl (by decide) _ rfl) (euB1_code_at cfg 5646 198 rfl (by decide) _ rfl)
    (euB1_code_at cfg 5647 199 rfl (by decide) _ rfl) u10 hu10_pc hu10_29
  let u11 := (u10.setReg .x28 (BitVec.ofNat 64 (heap + W6_BASE_OFF))).setPC (pcAt 5648)
  have cQp := AluFast.w6_cps_alu_slice (whole := w6Image cfg) (regions := regs) (idx := 5648)
    rrz_q_ptr (by decide) (euB1_code_slice cfg 200 4 (by decide) _ rrz_q_ptr_eq) (by decide) u11 rfl
  obtain ⟨u12, hu12_def⟩ : ∃ u12 : State, u12 = (AluFast.execAluList u11 rrz_q_ptr).setPC (pcAt 5652) := ⟨_, rfl⟩
  change Cps _ _ _ ((AluFast.execAluList u11 rrz_q_ptr).setPC (pcAt 5652)) _ _ at cQp; rw [← hu12_def] at cQp
  have hu12_mem : u12.mem = u10.mem := by rw [hu12_def, mem_setPC, AluFast.mem_execAluList]; simp only [u11, mem_setPC, mem_setReg_eq]
  have hu12_real : Realizes u12 heap v5 := realizes_of_memory hv5_real hu12_mem
  have hu12_7 : u12.getReg .x7 = CellReduction64.quotient.pointer heap := by
    rw [hu12_def]; simp only [rrz_q_ptr, AluFast.execAluList, getReg_setPC, AluFast.getReg_execAlu1_ite, AluFast.aluDestReg, AluFast.aluVal,
      reduceCtorEq, ↓reduceIte, show (BitVec.ofNat 6 12).toNat = 12 from rfl, quot_const,
      show u11.getReg .x29 = BitVec.ofNat 64 heap from by simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu10_29, heap]]
    exact eu_ptr_quot_bv heap
  have hu12_28 : u12.getReg .x28 = BitVec.ofNat 64 (heap + W6_BASE_OFF) := by
    rw [hu12_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x28 (by decide)]
    simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
  have hu12_29 : u12.getReg .x29 = BitVec.ofNat 64 heap := by
    rw [hu12_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x29 (by decide)]
    simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu10_29]
  have hu12_30 : u12.getReg .x30 = s.getReg .x30 := by
    rw [hu12_def, getReg_setPC, AluFast.getReg_execAluList_not_mem _ _ .x30 (by decide)]
    simp only [u11, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu10_30]
  have hqf := quot_cell_read_facts hs hkp hp hu12_real
  obtain ⟨hrw_q, ha0, _, ha2, _, _, _, hlen1, hlenMax, hmem0, _, _, _, _, hq_zero, _⟩ := hqf
  set qlen := Digit32Cell.usedLength u12 (CellReduction64.quotient.pointer heap)
  set qd0 := u12.getMem (CellReduction64.quotient.wordAddress heap 2)
  have cLdL := w6_step_ld (regions := regs) (by decide) .x3 .x7 _
    (euB1_code_at cfg 5652 204 rfl (by decide) _ rfl) u12 (by rw [hu12_def, pc_setPC])
    (addr := CellReduction64.quotient.wordAddress heap 0) (val := BitVec.ofNat 64 qlen)
    (by rw [hu12_7]; exact ha0) (hrw_q 0 (by decide)) hmem0
  let u13 := (u12.setReg .x3 (BitVec.ofNat 64 qlen)).setPC (pcAt 5653)
  have hqlen_ne : BitVec.ofNat 64 qlen ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at this; omega
  have cB0 := w6_step_beq_ne (regions := regs) (by decide) .x3 .x0 _
    (euB1_code_at cfg 5653 205 rfl (by decide) _ rfl) u13 rfl
    (by simp only [u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact hqlen_ne)
  have cSub := w6_step_addi (regions := regs) (by decide) .x4 .x3 _
    (euB1_code_at cfg 5654 206 rfl (by decide) _ rfl) (u13.setPC (pcAt 5654)) rfl
    (val := BitVec.ofNat 64 (qlen - 1))
    (by simp only [u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]; exact rrz_sub1_nat hlen1 (by omega))
  let u14 := ((u13.setPC (pcAt 5654)).setReg .x4 (BitVec.ofNat 64 (qlen - 1))).setPC (pcAt 5655)
  have cLdD := w6_step_ld (regions := regs) (by decide) .x5 .x7 _
    (euB1_code_at cfg 5655 207 rfl (by decide) _ rfl) u14 rfl
    (addr := CellReduction64.quotient.wordAddress heap 2) (val := qd0)
    (by simp only [u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_7]; exact ha2)
    (hrw_q 2 (by decide)) (by simp only [u14, u13, getMem_setPC, getMem_setReg]; rfl)
  let u15 := (u14.setReg .x5 qd0).setPC (pcAt 5656)
  have cOr := w6_step_or (regions := regs) (by decide) .x4 .x4 .x5
    (euB1_code_at cfg 5656 208 rfl (by decide) _ rfl) u15 rfl
    (val := BitVec.ofNat 64 (qlen - 1) ||| qd0)
    (by simp only [u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte])
  let u16 := (u15.setReg .x4 (BitVec.ofNat 64 (qlen - 1) ||| qd0)).setPC (pcAt 5657)
  have h16_mem : u16.mem = u10.mem := by simp only [u16, u15, u14, u13, mem_setPC, mem_setReg_eq, hu12_mem]
  have hor_iff : (BitVec.ofNat 64 (qlen - 1) ||| qd0 = 0#64) ↔ q = 0 := by
    rw [bv_or_eq_zero_iff, ← hv5_q, hq_zero]
    constructor
    · rintro ⟨h1, h2⟩
      have ht := congrArg BitVec.toNat h1
      rw [BitVec.toNat_ofNat, BitVec.toNat_zero, Nat.mod_eq_of_lt (by omega)] at ht
      exact ⟨by omega, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1], h2⟩
  have cPre := (((((((((((cP0.trans cA1).trans cJ1).trans cP1).trans cA2).trans cJ2).trans cP2).trans cA3).trans
    (cP3.trans cFl)).trans (cP4.trans cCp)).trans (cB.trans cQp)).trans
    ((((cLdL.trans cB0).trans cSub).trans cLdD).trans cOr))
  have hctrl_all : ControlFrame s u16 heap := fun slot hsl => by
    rw [rrz_getMem_of_mem_eq h16_mem, hu10_ctrl slot hsl, rrz_getMem_of_mem_eq hu9_mem, hu8_ctrl slot hsl,
      rrz_getMem_of_mem_eq hu7_mem, hu6_ctrl slot hsl, rrz_getMem_of_mem_eq hu5_mem, hu4_ctrl slot hsl,
      rrz_getMem_of_mem_eq hu3_mem, hu2_ctrl slot hsl, rrz_getMem_of_mem_eq hu1_mem]
  have hcy_p0 : AluFast.aluCycles rrz_q_p0 = 14 := by decide
  have hcy_p1 : AluFast.aluCycles rrz_q_p1 = 19 := by decide
  have hcy_p2 : AluFast.aluCycles rrz_q_p2 = 16 := by decide
  have hcy_p3 : AluFast.aluCycles rrz_q_p3 = 16 := by decide
  have hcy_p4 : AluFast.aluCycles rrz_q_p4 = 9 := by decide
  have hcy_qp : AluFast.aluCycles rrz_q_ptr = 4 := by decide
  have hlen_all : rrz_q_p0.length = 13 ∧ rrz_q_p1.length = 18 ∧ rrz_q_p2.length = 15 ∧
      rrz_q_p3.length = 16 ∧ rrz_q_p4.length = 9 ∧ rrz_q_ptr.length = 4 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [heap] at hw3_len
  by_cases hqz : q = 0
  · have cBr := w6_step_beq_eq (regions := regs) (target := 5968) (by decide) .x4 .x0 _
      (euB1_code_at cfg 5657 209 rfl (by decide) _ rfl) u16 rfl
      (by simp only [u16, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact hor_iff.mpr hqz)
      (by decide)
    refine ⟨u16.setPC (pcAt 5968), _, _, v5, cPre.trans cBr, by rw [if_pos hqz]; rfl,
      realizes_of_memory hv5_real (by rw [mem_setPC, h16_mem]), hv5_eq, hv5_q,
      fun slot hsl => by rw [getMem_setPC]; exact hctrl_all slot hsl,
      by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_28],
      by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_29],
      by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_30],
      fun hne => absurd hqz hne,
      fun off hoff => by rw [getMem_setPC, rrz_getMem_of_mem_eq h16_mem]; exact hu10_w6 off hoff,
      by omega, by omega⟩
  · have cBr := w6_step_beq_ne (regions := regs) (by decide) .x4 .x0 _
      (euB1_code_at cfg 5657 209 rfl (by decide) _ rfl) u16 rfl
      (by simp only [u16, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, getReg_x0]; exact mt hor_iff.mp hqz)
    have hfin_mem : (u16.setPC (pcAt 5658)).mem = u12.mem := by rw [mem_setPC, h16_mem, hu12_mem]
    refine ⟨u16.setPC (pcAt 5658), _, _, v5, cPre.trans cBr, by rw [if_neg hqz]; rfl,
      realizes_of_memory hv5_real (by rw [mem_setPC, h16_mem]), hv5_eq, hv5_q,
      fun slot hsl => by rw [getMem_setPC]; exact hctrl_all slot hsl,
      by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_28],
      by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_29],
      by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_30],
      fun _ => ⟨by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte, hu12_7],
        by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
           congr 1,
        by simp only [u16, u15, u14, u13, getReg_setPC, getReg_setReg_ite, reduceCtorEq, ↓reduceIte]
           exact (rrz_getMem_of_mem_eq hfin_mem _).symm⟩,
      fun off hoff => by rw [getMem_setPC, rrz_getMem_of_mem_eq h16_mem]; exact hu10_w6 off hoff,
      by omega, by omega⟩


end HermiteSVP.W6.ExecEuclid
